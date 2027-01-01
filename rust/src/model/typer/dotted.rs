use super::{Typer, Value};
use crate::base::HashSet;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Path, StmtId, StmtKind, TypeNode};
use crate::model::types::{Number, TyKind};
use crate::model::words::{Op, Symbol};

static TYPE_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a type, not an object; write `{name}::{name2}`",
    live: &[Live::Always],
    silent: None,
};
static SPACE_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a namespace; write `{name}::{name2}`",
    live: &[Live::Always],
    silent: None,
};
static OVERLOAD_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` names more than one function, not an object with a member `{name2}`",
    live: &[Live::Always],
    silent: None,
};
static TEMPLATE_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a function template, not an object; it has no `{name2}`",
    live: &[Live::Always],
    silent: None,
};
static FUNCTION_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a function here, not an object, so it has no `{name2}`; call it, or declare the variable without `()`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn refuse_dot(&mut self, base: ExprId, path: Path) -> bool {
        let ExprKind::Name { path: owner, .. } = self.program.expr_kind(base) else { return false };
        let (Some(&own), Some(&part)) = (self.program.path(owner).last(), self.program.path(path).last()) else {
            return false;
        };
        let kind = match self.program.found(base, &self.library) {
            Found::Decl(id) => match self.program.decl(id).kind {
                DeclKind::Class | DeclKind::Enum => &TYPE_BEFORE_DOT,
                DeclKind::Namespace => &SPACE_BEFORE_DOT,
                DeclKind::Alias if self.program.decl(id).templates.is_empty() => &TYPE_BEFORE_DOT,
                _ => return false,
            },
            Found::Library(LibraryName::Type(_)) => &TYPE_BEFORE_DOT,
            Found::Functions(list) if list.iter().all(|&id| self.is_written_in_code(id)) => &FUNCTION_BEFORE_DOT,
            Found::Functions(list)
                if part.args.is_none()
                    && self.program.path(path).len() == 1
                    && self.program.tokens.is(self.program.tokens.at_offset(own.at) + 1, Op::Dot) =>
            {
                let Some(kind) = self.bare_functions(base, &list) else { return false };
                kind
            }
            _ => return false,
        };
        let parts = Parts { names: [own.name, part.name], ..Parts::default() };
        self.report(own.at, Problem::Other { kind, parts }, &[])
    }

    pub(super) fn member_on_function(&mut self, object: Value, path: Path, called: Option<ExprId>) -> bool {
        let TyKind::Functions(index) = self.types.kind(object.ty.id) else { return false };
        let set = self.types.set(index);
        let ([one], true) = (&set.list[..], set.complete) else { return false };
        let Some(id) = one.decl.filter(|_| !one.on_object && one.templates == 0) else { return false };
        let Some(base) = object.expr else { return false };
        let program = &self.program;
        let ExprKind::Name { path: owner, scope } = program.expr_kind(base) else { return false };
        let (&[name], &[field]) = (program.path(owner), program.path(path)) else { return false };
        let decl = program.decl(id);
        let signature = self.types.signature(one.signature);
        let context = self.context;
        let Some(function) = context.function else { return false };
        let caller = program.decl(function);
        let Some(body) = caller.body else { return false };
        let span = program.stmts[body.0 as usize].1;
        let after = program.tokens.at_offset(field.at) + 1;
        if program.extent != Extent::Whole
            || context.live != Live::Always
            || context.arguments.is_some()
            || context.lambda.is_some()
            || caller.kind != DeclKind::Function
            || caller.flags.has(Flags::FRIEND)
            || caller.flags.has(Flags::SPECIALIZED)
            || !caller.templates.is_empty()
            || !(span.start..span.end).contains(&name.at)
            || owner.global
            || name.args.is_some()
            || field.args.is_some()
            || program.tokens.is(after, Op::OpenParen) != called.is_some()
            || program.tokens.is(after, Op::Less)
            || !matches!(program.found(base, &self.library), Found::Functions(list) if list.as_slice() == [id])
            || decl.kind != DeclKind::Function
            || decl.name != name.name
            || decl.scope != Program::FILE
            || decl.body.is_none()
            || decl.at >= name.at
            || decl.flags.has(Flags::FRIEND)
            || decl.constraint.is_some()
            || self.returns_several(id)
            || self.is_open(signature.result)
            || signature.params.iter().any(|&ty| self.is_open(ty))
        {
            return false;
        }
        let mut next = Some(scope);
        while let Some(at) = next {
            let here = program.scope_of(at);
            if here.unsure || !here.opened.is_empty() {
                return false;
            }
            if called.is_some()
                && (here.named(Symbol::STD).next().is_some()
                    || at != Program::FILE && here.named(name.name).next().is_some())
            {
                return false;
            }
            next = here.parent;
        }
        if let Some(member) = called {
            let tokens = &program.tokens;
            let word = tokens.at_offset(name.at);
            if path.global
                || tokens.name(word) != Some(name.name)
                || !tokens.is(word + 1, Op::Dot)
                || after != word + 3
                || tokens.name(word + 2) != Some(field.name)
                || signature.variadic
                || decl.live != Live::Always
                || decl.arguments.is_some()
                || decl.flags.has(Flags::SPECIALIZED.with(Flags::DELETED))
                || !program.scope_of(Program::FILE).named(name.name).eq([id])
                || self.library.is_known_somewhere(tokens.names.text(name.name))
                || !self.receiver_caller(base, function)
            {
                return false;
            }
            let sites = self.direct_receivers.entry(function).or_insert_with(|| direct_receivers(program, body));
            if !sites.contains(&member) {
                return false;
            }
        }
        let parts = Parts { names: [name.name, field.name], ..Parts::default() };
        self.report(name.at, Problem::Other { kind: &FUNCTION_BEFORE_DOT, parts }, &[object])
    }

    fn receiver_caller(&self, base: ExprId, function: DeclId) -> bool {
        let p = &self.program;
        let caller = p.decl(function);
        if self.context.behind_return
            || self.instances.querying
            || self.asked != 0
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
            || caller.live != Live::Always
            || caller.arguments.is_some()
            || caller.constraint.is_some()
            || !self.bodies.contains_key(&function)
        {
            return false;
        }
        let Some(class) = self.context.class else { return self.checked_call(base) };
        let record = p.decl(class);
        let scope = p.scope_of(caller.scope);
        let file = p.scope_of(Program::FILE);
        self.context.this.is_some()
            && caller.flags == Flags::default()
            && scope.kind == ScopeKind::Class
            && scope.owner == Some(class)
            && scope.named(caller.name).eq([function])
            && record.inner == Some(caller.scope)
            && record.kind == DeclKind::Class
            && record.scope == Program::FILE
            && record.live == Live::Always
            && record.flags == Flags::default()
            && record.templates.is_empty()
            && record.arguments.is_none()
            && record.constraint.is_none()
            && p.bases_of(class).is_empty()
            && file.named(record.name).eq([class])
            && file.named(Symbol::MAIN).any(|id| {
                let entry = p.decl(id);
                entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
            })
    }

    fn bare_functions(&self, base: ExprId, list: &[DeclId]) -> Option<&'static Kind> {
        let p = &self.program;
        let first = p.decl(*list.first()?);
        let number = |id| {
            let decl = p.decl(id);
            if !decl.templates.is_empty() || decl.params.len() != 1 || decl.flags.has(Flags::VARIADIC) {
                return None;
            }
            let param = p.decl(p.list(decl.params).next()?);
            let TypeNode::Named { path, .. } = p.node(param.ty?) else { return None };
            let [part] = p.path(path) else { return None };
            Number::named(p.tokens.names.text(part.name))
        };
        let kind = match *list {
            [_] if !first.templates.is_empty() => &TEMPLATE_BEFORE_DOT,
            [a, b] if number(a)? != number(b)? => &OVERLOAD_BEFORE_DOT,
            _ => return None,
        };
        let caller = p.decl(self.context.function?);
        let span = p.stmts[caller.body?.0 as usize].1;
        let at = self.start(base);
        let defined = |&id| {
            let decl = p.decl(id);
            decl.kind == DeclKind::Function
                && decl.scope == Program::FILE
                && decl.name == first.name
                && decl.constraint.is_none()
                && !decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
                && decl.body.is_some()
                && decl.at < at
        };
        (list.iter().all(defined)
            && p.scope_of(Program::FILE).named(first.name).count() == list.len()
            && !self.library.is_known_somewhere(p.tokens.names.text(first.name))
            && p.stuck.is_empty()
            && !self.context.behind_return
            && (span.start..span.end).contains(&at)
            && self.checked_call(base))
        .then_some(kind)
    }

    fn is_written_in_code(&self, function: DeclId) -> bool {
        let scope = self.program.decl(function).scope;
        matches!(self.program.scope_of(scope).kind, ScopeKind::Function | ScopeKind::Block)
    }
}

fn direct_receivers(p: &Program, body: StmtId) -> HashSet<ExprId> {
    let mut sites = HashSet::default();
    let StmtKind::Block(list) = p.stmt_kind(body) else { return sites };
    for stmt in p.list(list) {
        let mut expr = match p.stmt_kind(stmt) {
            StmtKind::Local(_) => continue,
            StmtKind::Expr(expr) => expr,
            _ => break,
        };
        while let ExprKind::Call { callee, .. } = p.expr_kind(expr) {
            let ExprKind::Member { base, arrow: false, .. } = p.expr_kind(callee) else { break };
            if matches!(p.expr_kind(base), ExprKind::Name { .. }) {
                sites.insert(callee);
                break;
            }
            expr = base;
        }
    }
    sites
}

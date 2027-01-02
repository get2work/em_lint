mod deferred;

use super::member::CONST_OBJECT;
use super::overload::{LINEAR, MOST};
use super::{Answer, Member, Place, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::library::LibraryName;
use crate::model::problem::{AccessUse, Kind, Parts, Problem};
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, Part, Path, StmtKind};
use crate::model::types::{Overloads, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};
use crate::model::REPEATED;

pub(super) static NOT_IN_SCOPE: Kind =
    Kind { rule: "undeclared", text: "`{name}` declares no member `{name2}`", live: &[Live::Always], silent: None };
const EVERYWHERE: &[Live] = &[Live::Always, Live::Discarded, Live::WhenInstantiated];
static TWO_SPACES: Kind = Kind {
    rule: "undeclared",
    text: "`{name}` is a variable of more than one namespace opened here; write its namespace in front",
    live: &[Live::Always],
    silent: None,
};
static NO_OBJECT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a field, and a static method has no object for it",
    live: &[Live::Always],
    silent: None,
};
static NO_THIS: Kind = Kind {
    rule: "member",
    text: "`{name}` belongs to an object, and this lambda captures none; write `[this]`",
    live: &[Live::Always],
    silent: None,
};
static METHOD_VALUE: Kind = Kind {
    rule: "member",
    text: "`{name}` is a method and no value; call it with `()` or write a lambda with `[this]`",
    live: &[Live::Always],
    silent: None,
};
pub(super) static NO_CALLED_OBJECT: Kind = Kind {
    rule: "member",
    text: "`{name}` of `{name2}` needs an object; it is not static",
    live: &[Live::Always],
    silent: None,
};
static NEVER_DEFINED: Kind = Kind {
    rule: "class",
    text: "the static field `{name}` is declared but never defined; write `inline` or define it outside of the class",
    live: &[Live::Always],
    silent: None,
};
static READ_ONLY: Kind = Kind {
    rule: "const",
    text: "the property `{name}` has no `set`, so nothing can be assigned to it",
    live: &[Live::Always],
    silent: None,
};
static UNDECLARED: Kind = Kind { rule: "undeclared", text: "`{name}` is not declared", live: EVERYWHERE, silent: None };

static ENUM_ASSIGNMENT: Kind = Kind {
    rule: "undeclared",
    text: "`{name}` names an enumerator, not a variable; it cannot be assigned to",
    live: EVERYWHERE,
    silent: None,
};

impl Problem {
    pub(in crate::model) fn undeclared_name(&self) -> Option<Symbol> {
        match self {
            Problem::Other { kind, parts } if **kind == UNDECLARED || **kind == ENUM_ASSIGNMENT => Some(parts.names[0]),
            _ => None,
        }
    }
}

impl Program {
    fn is_constant_copy(&self, variable: DeclId, from: ScopeId) -> bool {
        let decl = self.decl(variable);
        if !matches!(self.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function)
            || decl.flags.has(Flags::STATIC)
        {
            return false;
        }
        let mut next = Some(from);
        while let Some(scope) = next {
            let here = self.scope_of(scope);
            if let Some(owner) = here.owner.filter(|_| here.kind == ScopeKind::Function) {
                let lambda = self.decl(owner);
                let own = scope == decl.scope;
                let captures = lambda.kind == DeclKind::Lambda && !(own && decl.kind == DeclKind::Parameter);
                if captures && self.copies(lambda.inits, decl.name, own) {
                    return !lambda.flags.has(Flags::MUTABLE);
                }
            }
            if scope == decl.scope {
                return false;
            }
            next = here.parent;
        }
        false
    }

    fn copies(&self, captures: crate::model::syntax::List, name: Symbol, own: bool) -> bool {
        let mut by_default = false;
        for capture in self.list(captures) {
            let ExprKind::Capture { name: captured, by_reference, value } = self.expr_kind(capture) else { continue };
            if captured == Some(name) && value.is_some() == own {
                return !by_reference;
            }
            by_default |= captured.is_none() && !by_reference;
        }
        by_default && !own
    }
}

impl Typer {
    pub(super) fn name_value(&mut self, expr: ExprId, path: Path, usage: Use) -> Value {
        let ExprKind::Name { scope, .. } = self.program.expr_kind(expr) else { return Value::UNKNOWN };
        let found = self.program.found(expr, &self.library);
        if self.names_an_instance(path) {
            #[cfg(all(feature = "names", feature = "decl"))]
            self.check_limit_member(path, usage);
            return match found {
                Found::Decl(id) => self.value_in_instance(id),
                Found::Functions(list) => self.function_in_instance(expr, path, scope, &list),
                Found::Unknown => {
                    self.refuse_static_name(path, scope, usage);
                    Value::UNKNOWN
                }
                _ => Value::UNKNOWN,
            };
        }
        if let (Found::Decl(id), true) = (&found, self.program.path(path).len() > 1) {
            let decl = *self.program.decl(*id);
            let owner = self.program.scope_of(decl.scope).owner.filter(|_| decl.flags.has(Flags::STATIC));
            let data = matches!(decl.kind, DeclKind::Variable | DeclKind::Field) && decl.access != Access::Public;
            if let Some(class) = owner.filter(|_| data && !(usage.called || usage.address || usage.written)) {
                let through = self.class_written_before(path, scope).filter(|&through| !self.is_open(through));
                let generic = !self.program.decl(class).templates.is_empty();
                if through.is_some_and(|through| !generic && self.accessible(*id, through).is_no()) {
                    let problem = Problem::Private { class, name: decl.name, access: AccessUse::Read };
                    self.report(self.start(expr), problem, &[]);
                    return Value::UNKNOWN;
                }
            }
        }
        match found {
            Found::Decl(id) => self.declared_value(expr, id, scope, usage),
            Found::Functions(list) => self.function_value(expr, path, &list, usage),
            Found::Library(LibraryName::Function(k)) => {
                let mut set = self.library.functions(k, &mut self.types);
                self.open_for_arguments(&mut set, path, None, usage);
                self.value_of_functions(set)
            }
            Found::Library(name @ (LibraryName::Constant(_) | LibraryName::Enumerator(..))) => {
                Value::temporary(self.library.constant(name, &mut self.types), Shape::Name)
            }
            Found::Nothing => match self.program.path(path) {
                [part] if part.name == Symbol::NULL => Value::temporary(TyId::NULL.plain(), Shape::Literal),
                [.., owner, part] if !self.program.tokens.names.text(part.name).starts_with("__") => {
                    let parts = Parts { names: [owner.name, part.name], ..Parts::default() };
                    let at = part.at;
                    self.report(at, Problem::Other { kind: &NOT_IN_SCOPE, parts }, &[]);
                    Value::UNKNOWN
                }
                &[part] => {
                    let name = self.program.tokens.names.text(part.name);
                    let is_enumerator = |decl: &Decl| decl.kind == DeclKind::Enumerator && decl.name == part.name;
                    let is_hidden = || {
                        self.context.live != Live::Always
                            && (self.library.is_known_somewhere(name) || self.program.decls.iter().any(is_enumerator))
                    };
                    if !usage.called && self.is_undeclared(expr) && !is_hidden() {
                        self.report_unknown_value(part, &UNDECLARED);
                    }
                    Value::UNKNOWN
                }
                _ => Value::UNKNOWN,
            },
            Found::Unknown => {
                if self.refuse_static_name(path, scope, usage) {
                    return Value::UNKNOWN;
                }
                if let &[part] = self.program.path(path) {
                    if self.program.is_in_two_spaces(part.name, scope, part.at, &self.library) {
                        let parts = Parts { names: [part.name; 2], ..Parts::default() };
                        let checked = self.direct_name_return(expr);
                        self.report_body(part.at, Problem::Other { kind: &TWO_SPACES, parts }, &[], checked);
                    }
                }
                Value::UNKNOWN
            }
            _ => Value::UNKNOWN,
        }
    }

    #[cfg(all(feature = "names", feature = "decl"))]
    fn check_limit_member(&mut self, path: Path, usage: Use) {
        if self.context.arguments.is_none()
            && !self.context.function.is_some_and(|id| self.program.decl(id).kind == DeclKind::Constructor)
        {
            return;
        }
        if let Some((at, problem)) = self.limit_problem(path, usage.called) {
            self.report(at, problem, &[]);
        }
    }

    #[cfg(all(feature = "names", feature = "decl"))]
    pub(super) fn limit_problem(&mut self, path: Path, called: bool) -> Option<(u32, Problem)> {
        static MISSING: Kind = Kind {
            rule: "undeclared",
            text: "`std::numeric_limits` has no member `{name}` for {type}",
            live: &[Live::Always],
            silent: None,
        };
        let &[space, owner, member] = self.program.path(path) else { return None };
        if space.name != Symbol::STD
            || self.program.tokens.names.text(owner.name) != "numeric_limits"
            || self.program.extent != Extent::Whole
            || self.context.live != Live::Always
            || self.program.scope_of(Program::FILE).named(Symbol::STD).next().is_some()
            || member.args.is_some()
        {
            return None;
        }
        let args = owner.args.filter(|args| args.len() == 1)?;
        let node = self.program.list(args).next()?;
        let ty = self.resolve(node);
        let TyKind::Number(number) = self.types.kind(ty.id) else { return None };
        let name = self.program.tokens.names.text(member.name);
        let called = called.then(|| format!("{name}()"));
        if !ty.constant && crate::names::is_absent("numeric_limits", called.as_deref().unwrap_or(name), number.text()) {
            let parts = Parts { names: [member.name; 2], types: [Some(ty), None], ..Parts::default() };
            return Some((member.at, Problem::Other { kind: &MISSING, parts }));
        }
        None
    }

    fn report_unknown_value(&mut self, part: Part, kind: &'static Kind) {
        let seen = |report: &crate::model::problem::Report| report.problem.undeclared_name() == Some(part.name);
        if !self.reports.iter().rev().take(REPEATED).any(seen) {
            self.report_name(part, kind);
        }
    }

    fn report_undeclared(&mut self, part: Part) {
        self.report_name(part, &UNDECLARED);
    }

    fn report_name(&mut self, part: Part, kind: &'static Kind) {
        let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
        self.report(part.at, Problem::Other { kind, parts }, &[]);
    }

    /// `Box<int32>::make(1)`
    fn function_in_instance(&mut self, expr: ExprId, path: Path, scope: ScopeId, list: &[DeclId]) -> Value {
        let (&[id], &[owner, name]) = (list, self.program.path(path)) else { return Value::UNKNOWN };
        let decl = *self.program.decl(id);
        let around = self.program.scope_of(decl.scope);
        let class = around.owner.filter(|_| around.kind == ScopeKind::Class);
        let Some(class) = class.filter(|_| decl.flags.has(Flags::STATIC) && name.args.is_none()) else {
            return Value::UNKNOWN;
        };
        if self.program.decl(class).name != owner.name || self.program.is_specialised(class) {
            return Value::UNKNOWN;
        }
        let ty = self.script_class(class, owner.args, scope, 0);
        let ty = self.for_instance(ty);
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return Value::UNKNOWN };
        if self.is_open(ty) {
            return Value::UNKNOWN;
        }
        let args = self.types.args(args).clone();
        self.objects.insert(expr, Value::temporary(ty, Shape::Computed));
        let set = self.candidates(&[id], &args);
        self.value_of_functions(set)
    }

    fn names_an_instance(&self, path: Path) -> bool {
        self.program.path(path).split_last().is_some_and(|(_, front)| front.iter().any(|part| part.args.is_some()))
    }

    fn value_in_instance(&mut self, id: DeclId) -> Value {
        let decl = *self.program.decl(id);
        let owner = self.program.scope_of(decl.scope).owner;
        let data = matches!(decl.kind, DeclKind::Variable | DeclKind::Field);
        if !data || owner.is_none_or(|owner| self.program.is_specialised(owner)) {
            return Value::UNKNOWN;
        }
        let ty = self.declared(id);
        if self.types.is_generic(ty) {
            return Value::UNKNOWN;
        }
        let (ty, _) = self.types.referred(ty);
        Value::object(ty, Shape::Name)
    }

    fn is_without_object(&self, field: &Decl) -> bool {
        let is_static = |id: DeclId| self.program.decl(id).flags.has(Flags::STATIC);
        let owner = self.program.scope_of(field.scope).owner;
        !field.flags.has(Flags::STATIC)
            && self.context.lambda.is_none()
            && self.context.this.is_none()
            && self.context.function.is_some_and(is_static)
            && owner.is_some()
            && owner == self.context.class
    }

    fn is_plain_field(&mut self, id: DeclId) -> bool {
        let ty = self.declared(id);
        matches!(
            self.types.kind(ty.id),
            TyKind::Number(_) | TyKind::Array(..) | TyKind::Pointer(_) | TyKind::Class(Owner::Library(_), _)
        )
    }

    pub(super) fn check_static_source(&mut self, local: &Decl, expr: ExprId) {
        let Some((id, at)) = self.static_source(local, expr) else { return };
        let field = *self.program.decl(id);
        if !self.is_never_defined(&field) {
            return;
        }
        let ty = self.declared(id);
        if matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Pointer(_)) && !self.is_open(ty) {
            let parts = Parts { names: [field.name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &NEVER_DEFINED, parts }, &[]);
        }
    }

    fn static_source(&self, local: &Decl, expr: ExprId) -> Option<(DeclId, u32)> {
        use crate::model::syntax::TypeNode;

        let p = &self.program;
        if self.instances.querying || self.context.behind_return || local.live != Live::Always || !p.stuck.is_empty() {
            return None;
        }
        let (owner, name, read) = match p.expr_kind(expr) {
            ExprKind::Member { base, path, arrow: false } if !path.global => {
                let &[part] = p.path(path) else { return None };
                if part.args.is_some() || !matches!(p.node(local.ty?), TypeNode::Named { .. }) {
                    return None;
                }
                let Found::Decl(id) = p.found(base, &self.library) else { return None };
                let object = p.decl(id);
                if object.kind != DeclKind::Variable || object.scope != local.scope || object.init != Init::None {
                    return None;
                }
                let TypeNode::Named { path, scope } = p.node(object.ty?) else { return None };
                let Found::Decl(class) = p.find_path(path, scope, &self.library) else { return None };
                (class, part, None)
            }
            ExprKind::Call { callee, args } if args.is_empty() && matches!(p.node(local.ty?), TypeNode::Auto) => {
                let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
                let [owner, part] = p.path(path) else { return None };
                if path.global || owner.args.is_some() || part.args.is_some() {
                    return None;
                }
                let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let method = p.decl(id);
                let scope = p.scope_of(method.scope);
                let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class)?;
                if method.kind != DeclKind::Function
                    || method.flags != Flags::STATIC
                    || method.live != Live::Always
                    || !method.params.is_empty()
                    || !method.templates.is_empty()
                    || method.constraint.is_some()
                    || method.at >= local.at
                    || p.decl(class).name != owner.name
                    || !scope.named(part.name).eq([id])
                {
                    return None;
                }
                let StmtKind::Block(body) = p.stmt_kind(method.body?) else { return None };
                let StmtKind::Return(Some(value)) = p.stmt_kind(p.list(body).next()?) else { return None };
                let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
                let &[field] = p.path(path) else { return None };
                if path.global || field.args.is_some() || p.scope_of(Program::FILE).named(field.name).next().is_some() {
                    return None;
                }
                (class, field, Some(value))
            }
            _ => return None,
        };
        let class = p.decl(owner);
        let inner = class.inner?;
        let scope = p.scope_of(inner);
        let id = scope.named(name.name).next()?;
        let field = p.decl(id);
        if field.flags != Flags::STATIC
            || field.live != Live::Always
            || field.scope != inner
            || !scope.named(name.name).eq([id])
            || scope.unsure
            || !scope.opened.is_empty()
            || class.kind != DeclKind::Class
            || class.live != Live::Always
            || class.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::INCOMPLETE))
            || class.scope != Program::FILE
            || !class.templates.is_empty()
            || class.arguments.is_some()
            || !p.bases_of(owner).is_empty()
            || !p.scope_of(Program::FILE).named(class.name).eq([owner])
            || read.is_some_and(|expr| p.found(expr, &self.library) != Found::Decl(id))
            || p.scope_of(local.scope).kind != ScopeKind::Block
            || !self.checked_caller(local.scope, local.at)
        {
            return None;
        }
        Some((id, name.at))
    }

    fn is_never_defined(&self, field: &Decl) -> bool {
        let words = [Flags::INLINE, Flags::CONST, Flags::CONSTEXPR];
        if !field.flags.has(Flags::STATIC)
            || words.iter().any(|&word| field.flags.has(word))
            || field.init != Init::None
            || !matches!(field.kind, DeclKind::Variable | DeclKind::Field)
            || self.program.extent != Extent::Whole
            || !self.is_run_by_main()
        {
            return false;
        }
        let around = self.program.scope_of(field.scope);
        let is_plain = around.kind == ScopeKind::Class
            && around.owner.is_some_and(|owner| {
                let class = self.program.decl(owner);
                let scope = self.program.scope_of(class.scope).kind;
                class.templates.is_empty() && matches!(scope, ScopeKind::File | ScopeKind::Namespace)
            });
        is_plain && !self.defined_outside(field.name)
    }

    pub(crate) fn defined_outside(&self, name: Symbol) -> bool {
        self.static_members.get_or_init(|| self.names_defined_outside()).contains(&name)
    }

    fn names_defined_outside(&self) -> HashSet<Symbol> {
        let bodies = self.program.decls.iter().filter_map(|decl| decl.body);
        let mut bodies: Vec<_> = bodies.map(|body| self.program.stmts[body.0 as usize].1).collect();
        bodies.sort_unstable_by_key(|span| span.start);
        let (mut bodies, mut end) = (bodies.into_iter().peekable(), 0);
        let tokens = &self.program.tokens;
        let mut names = HashSet::default();
        for k in (1..tokens.len()).filter(|&k| tokens.is(k - 1, Op::Scope)) {
            let at = tokens.get(k).at;
            while let Some(span) = bodies.next_if(|span| span.start <= at) {
                end = end.max(span.end);
            }
            names.extend(tokens.name(k).filter(|_| at >= end));
        }
        names
    }

    /// The compiler looks for a definition only in code it runs through: free functions, and methods that are called.
    fn is_run_by_main(&self) -> bool {
        let Some(function) = self.context.function.filter(|_| self.context.lambda.is_none()) else { return false };
        let function = self.program.decl(function);
        let is_free = matches!(self.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        is_free && self.context.class.is_none() && function.live == Live::Always && function.templates.is_empty()
            || self.is_main(function)
            || self.called_by_main.get_or_init(|| self.names_called_by_main()).contains(&function.name)
    }

    fn is_main(&self, decl: &Decl) -> bool {
        decl.kind == DeclKind::Function
            && self.program.scope_of(decl.scope).kind == ScopeKind::File
            && self.program.tokens.names.text(decl.name) == "main"
    }

    fn names_called_by_main(&self) -> HashSet<Symbol> {
        let main = self.program.decls.iter().find(|decl| self.is_main(decl));
        let Some(body) = main.and_then(|decl| decl.body) else { return HashSet::default() };
        let (tokens, span) = (&self.program.tokens, self.program.stmts[body.0 as usize].1);
        let body = tokens.at_offset(span.start)..tokens.at_offset(span.end);
        body.filter(|&k| tokens.is(k + 1, Op::OpenParen)).filter_map(|k| tokens.name(k)).collect()
    }

    fn is_in_closed_lambda(&self, from: ScopeId) -> bool {
        let mut next = Some(from);
        while let Some(scope) = next {
            let here = self.program.scope_of(scope);
            if here.kind == ScopeKind::Class {
                return false;
            }
            if let Some(owner) = here.owner.filter(|_| here.kind == ScopeKind::Function) {
                let lambda = self.program.decl(owner);
                let takes = |capture: ExprId| {
                    matches!(self.program.expr_kind(capture), ExprKind::Capture { name: None | Some(Symbol::THIS), .. })
                };
                let tokens = &self.program.tokens;
                let is_written = tokens.is(tokens.at_offset(lambda.at), Op::OpenBracket);
                if lambda.kind == DeclKind::Lambda && is_written && !self.program.list(lambda.inits).any(takes) {
                    return true;
                }
            }
            next = here.parent;
        }
        false
    }

    fn is_called_from_outside(&mut self, class: DeclId) -> bool {
        if !self.program.decl(class).templates.is_empty() || self.context.function.is_none() {
            return false;
        }
        match self.context.this {
            None => self.context.class.is_none(),
            Some(this) => {
                let owner = self.types.class(Owner::Script(class), &[]).plain();
                self.relation(this, owner).is_no()
            }
        }
    }

    fn captures_receiver(&self, property: &Decl) -> bool {
        let (Some(lambda), Some(method)) = (self.context.lambda, self.context.function) else { return false };
        let method = self.program.decl(method);
        let lambda = self.program.decl(lambda);
        method.kind == DeclKind::Function
            && self.program.extent == Extent::Whole
            && self.program.stuck.is_empty()
            && method.scope == property.scope
            && method.flags.has(Flags::CONST)
            && method.templates.is_empty()
            && self.context.live == Live::Always
            && self.context.arguments.is_none()
            && !self.context.behind_return
            && lambda.templates.is_empty()
            && lambda.params.is_empty()
            && lambda.inits.len() == 1
            && self.program.list(lambda.inits).any(|capture| {
                matches!(
                    self.program.expr_kind(capture),
                    ExprKind::Capture { name: Some(Symbol::THIS), by_reference: true, value: None }
                )
            })
    }

    fn local_prototype(&self, decl: &Decl, expr: ExprId, scope: ScopeId) -> Option<Part> {
        use crate::model::syntax::TypeNode;
        use crate::model::types::Number;

        let Init::Paren(list) = decl.init else { return None };
        let p = &self.program;
        if list.len() != 1 || p.scope_of(decl.scope).kind != ScopeKind::Block {
            return None;
        }
        let TypeNode::Named { path: declared, .. } = p.node(decl.ty?) else { return None };
        let [result] = p.path(declared) else { return None };
        let arg = p.list(list).next()?;
        let ExprKind::Construct { ty, args, braces: false } = p.expr_kind(arg) else { return None };
        let TypeNode::Named { path, .. } = p.node(ty) else { return None };
        let [cast] = p.path(path) else { return None };
        let tokens = &p.tokens;
        let i = tokens.at_offset(decl.at);
        if args.len() != 1
            || path.global
            || cast.args.is_some()
            || !tokens.is(i + 1, Op::OpenParen)
            || tokens.get(i + 2).at != cast.at
            || !tokens.is(i + 3, Op::OpenParen)
            || tokens.partner(i + 3)? + 1 != tokens.partner(i + 1)?
            || !tokens.is(tokens.partner(i + 1)? + 1, Op::Semicolon)
            || Number::named(tokens.names.text(result.name)).is_none()
            || Number::named(tokens.names.text(cast.name)).is_none()
        {
            return None;
        }
        let inner = p.list(args).next()?;
        let base = match p.expr_kind(inner) {
            ExprKind::Call { callee, args } if args.is_empty() => callee,
            ExprKind::Index { base, args } if args.len() == 1 && tokens.partner(i + 5) == Some(i + 7) => base,
            ExprKind::Name { .. } => inner,
            _ => return None,
        };
        let ExprKind::Name { path, .. } = p.expr_kind(base) else { return None };
        let [name] = p.path(path) else { return None };
        let ExprKind::Name { path: read, .. } = p.expr_kind(expr) else { return None };
        let &[part] = p.path(read) else { return None };
        (!read.global
            && !path.global
            && name.args.is_none()
            && tokens.get(i + 4).at == name.at
            && !tokens.is(i + 5, Op::Scope)
            && self.checked_caller(scope, part.at)
            && p.find(&[decl.name], false, decl.scope, decl.at, &self.library) == Found::Nothing)
            .then_some(part)
    }

    fn declared_value(&mut self, expr: ExprId, id: DeclId, scope: ScopeId, usage: Use) -> Value {
        let decl = *self.program.decl(id);
        if decl.kind == DeclKind::Variable && !usage.called {
            if let Some(part) = self.local_prototype(&decl, expr, scope) {
                let name = self.program.tokens.names.text(part.name);
                let key = usage.assigned
                    && !self.context.behind_return
                    && matches!(self.library.find(&format!("vk::{name}")), Some(LibraryName::Enumerator(..)));
                self.report_unknown_value(part, if key { &ENUM_ASSIGNMENT } else { &UNDECLARED });
            }
        }
        if self.is_never_defined(&decl) && self.is_plain_field(id) {
            let parts = Parts { names: [decl.name; 2], ..Parts::default() };
            self.report(self.start(expr), Problem::Other { kind: &NEVER_DEFINED, parts }, &[]);
            return Value::UNKNOWN;
        }
        match decl.kind {
            DeclKind::Variable if self.is_field_of_friend(&decl) => Value::UNKNOWN,
            DeclKind::Variable | DeclKind::Parameter | DeclKind::Binding => {
                let ty = self.declared(id);
                let (ty, _) = self.types.referred(ty);
                let copied = self.program.is_constant_copy(id, scope);
                Value::object(ty.with_const(copied), Shape::Name)
            }
            DeclKind::Enumerator if scope == decl.scope => Value::temporary(self.number_of_enum(scope), Shape::Name),
            DeclKind::Enumerator => Value::temporary(self.declared(id), Shape::Name),
            DeclKind::Field => {
                let names_member = usage.address
                    && matches!(self.program.expr_kind(expr), ExprKind::Name { path, .. } if self.program.path(path).len() > 1);
                if names_member && self.is_without_object(&decl) {
                    return Value::UNKNOWN;
                }
                if self.is_without_object(&decl) {
                    let parts = Parts { names: [decl.name; 2], ..Parts::default() };
                    self.report(self.start(expr), Problem::Other { kind: &NO_OBJECT, parts }, &[]);
                    return Value::UNKNOWN;
                }
                let owner = self.program.scope_of(decl.scope).owner.filter(|_| !decl.flags.has(Flags::STATIC));
                if !usage.address && owner.is_some() && self.is_in_closed_lambda(scope) {
                    let parts = Parts { names: [decl.name; 2], ..Parts::default() };
                    self.report(self.start(expr), Problem::Other { kind: &NO_THIS, parts }, &[]);
                    return Value::UNKNOWN;
                }
                if usage.wanted.is_some_and(|to| matches!(self.types.kind(to.id), TyKind::Number(_)))
                    && self.context.this.is_some_and(|this| {
                        owner.is_some()
                            && owner != self.context.class
                            && self.restricted_base(id, this, self.start(expr))
                    })
                {
                    return Value::UNKNOWN;
                }
                if !self.may_use_name(expr, id, usage) {
                    return Value::UNKNOWN;
                }
                self.field_of_this(id)
            }
            DeclKind::Property if usage.written && decl.flags.has(Flags::READ_ONLY) => {
                let parts = Parts { names: [decl.name; 2], ..Parts::default() };
                self.report(self.start(expr), Problem::Other { kind: &READ_ONLY, parts }, &[]);
                Value::UNKNOWN
            }
            DeclKind::Property
                if usage.written
                    && self.context.lambda.is_none()
                    && self.context.this.is_some_and(|this| this.constant) =>
            {
                self.report(self.start(expr), Problem::ConstWrite { name: decl.name }, &[]);
                Value::UNKNOWN
            }
            DeclKind::Property
                if !usage.written
                    && decl.flags.has(Flags::PLAIN_GETTER)
                    && self.context.this.is_some_and(|this| this.constant)
                    && (self.context.lambda.is_none()
                        || !usage.address && !usage.called && self.captures_receiver(&decl)) =>
            {
                let parts = Parts { names: [decl.name; 2], ..Parts::default() };
                self.report(self.start(expr), Problem::Other { kind: &CONST_OBJECT, parts }, &[]);
                Value::UNKNOWN
            }
            _ => Value::UNKNOWN,
        }
    }

    /// In a friend function the compiler takes such a name for the global or for the static field, depending on the place.
    fn is_field_of_friend(&self, variable: &Decl) -> bool {
        let kind = self.program.scope_of(variable.scope).kind;
        let function = self.context.function.map(|function| self.program.decl(function));
        let Some(function) = function.filter(|function| function.flags.has(Flags::FRIEND)) else { return false };
        let has_field = |mark: &Decl| {
            let class = self.program.scope_of(mark.scope);
            class.named(variable.name).next().is_some()
                || class.owner.is_some_and(|class| !self.program.bases_of(class).is_empty())
        };
        matches!(kind, ScopeKind::File | ScopeKind::Namespace)
            && self.program.decls.iter().any(|mark| {
                mark.at == function.at
                    && mark.flags.has(Flags::FRIEND)
                    && mark.flags.has(Flags::FORWARD)
                    && has_field(mark)
            })
    }

    fn number_of_enum(&mut self, scope: ScopeId) -> QTy {
        let Some(owner) = self.program.scope_of(scope).owner else { return QTy::UNKNOWN };
        let decl = *self.program.decl(owner);
        match decl.ty {
            Some(ty) => self.resolve(ty),
            None if decl.flags.has(Flags::SCOPED) => QTy::INT32,
            None => QTy::UNKNOWN,
        }
    }

    fn field_of_this(&mut self, id: DeclId) -> Value {
        let decl = *self.program.decl(id);
        let is_static = decl.flags.has(Flags::STATIC);
        let this = self.context.this.filter(|_| !is_static);
        let owner = self.program.scope_of(decl.scope).owner;
        let generic = owner.is_some_and(|owner| !self.program.decl(owner).templates.is_empty());
        let declared = match this {
            Some(this) if generic => {
                let object = Value::object(this, Shape::This);
                match self.member(&object, decl.name, false) {
                    Answer::Yes(Member::Field { ty, .. }) => ty,
                    _ => return Value::UNKNOWN,
                }
            }
            _ => self.declared(id),
        };
        let (ty, reference) = self.types.referred(declared);
        let constant = reference.is_none() && !decl.flags.has(Flags::MUTABLE) && this.is_some_and(|this| this.constant);
        Value::object(ty.with_const(constant), Shape::Name)
    }

    pub(super) fn class_written_before(&mut self, path: Path, scope: ScopeId) -> Option<QTy> {
        let Found::Decl(id) = self.program.find_path(Path { end: path.end - 1, ..path }, scope, &self.library) else {
            return None;
        };
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Class if decl.templates.is_empty() => Some(self.types.class(Owner::Script(id), &[]).plain()),
            DeclKind::Alias if decl.templates.is_empty() => decl.ty.map(|node| self.resolve(node)),
            _ => None,
        }
    }

    fn direct_name_return(&self, expr: ExprId) -> bool {
        let p = &self.program;
        let Some(id) = self.context.function.filter(|_| self.context.lambda.is_none()) else { return false };
        let method = p.decl(id);
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return false };
        let [part] = p.path(path) else { return false };
        let Some(StmtKind::Block(stmts)) = method.body.map(|body| p.stmt_kind(body)) else { return false };
        method.kind == DeclKind::Function
            && method.live == Live::Always
            && !method.flags.has(Flags::FRIEND.with(Flags::STATIC))
            && method.params.is_empty()
            && !path.global
            && part.args.is_none()
            && p.list(stmts).next().is_some_and(|stmt| p.stmt_kind(stmt) == StmtKind::Return(Some(expr)))
    }

    fn may_use_name(&mut self, expr: ExprId, id: DeclId, usage: Use) -> bool {
        let decl = *self.program.decl(id);
        let Some(class) = self.program.scope_of(decl.scope).owner else { return true };
        if decl.access == Access::Public || Some(class) == self.context.class {
            return true;
        }
        let Some(through) = self.context.this else { return true };
        if !self.accessible(id, through).is_no() {
            return true;
        }
        let access = match usage {
            Use { address: true, .. } => AccessUse::Address,
            Use { written: true, .. } => AccessUse::PlainWrite,
            Use { called: true, .. } => AccessUse::Call,
            _ => AccessUse::Read,
        };
        let problem = Problem::Private { class, name: decl.name, access };
        let checked = decl.kind == DeclKind::Field
            && decl.access == Access::Private
            && !decl.flags.has(Flags::STATIC)
            && self.direct_name_return(expr)
            && self.program.decl(class).scope == Program::FILE
            && self.program.decl(class).templates.is_empty()
            && !self.has_friends(class);
        !self.report_body(self.start(expr), problem, &[Value::object(through, Shape::This)], checked)
    }

    fn function_value(&mut self, expr: ExprId, path: Path, list: &[DeclId], usage: Use) -> Value {
        let Some(&first) = list.first() else { return Value::UNKNOWN };
        let scope = self.program.decl(first).scope;
        if self.program.scope_of(scope).kind == ScopeKind::Class {
            return self.method_of_this(expr, first, list, usage);
        }
        if list.len() > MOST {
            return Value::UNKNOWN;
        }
        let mut set = self.functions(list);
        if !usage.called {
            self.add_functions_below(&mut set, scope, first);
        }
        self.open_for_arguments(&mut set, path, Some(scope), usage);
        if scope == Program::FILE {
            self.add_library_functions(&mut set, first);
        }
        self.value_of_functions(set)
    }

    fn method_of_this(&mut self, expr: ExprId, first: DeclId, list: &[DeclId], usage: Use) -> Value {
        if list.len() == 1 && !self.may_use_name(expr, first, usage) {
            return Value::UNKNOWN;
        }
        let decl = *self.program.decl(first);
        let owner = self.program.scope_of(decl.scope).owner;
        let generic = owner.is_some_and(|owner| !self.program.decl(owner).templates.is_empty());
        let is_static = |&id: &DeclId| {
            self.program.decl(id).flags.has(Flags::STATIC) || self.program.decl(id).kind != DeclKind::Function
        };
        let needs_object = !list.iter().any(is_static);
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return Value::UNKNOWN };
        if let Some(class) = owner.filter(|_| usage.called && needs_object && !self.is_unchecked(first)) {
            let is_lost = self.is_in_closed_lambda(scope);
            let is_outside = self.program.path(path).len() > 1 && self.is_called_from_outside(class);
            if is_lost || is_outside {
                let parts = Parts { names: [decl.name, self.program.decl(class).name], ..Parts::default() };
                let kind = if is_lost { &NO_THIS } else { &NO_CALLED_OBJECT };
                self.report(self.start(expr), Problem::Other { kind, parts }, &[]);
                return Value::UNKNOWN;
            }
        }
        let is_read = !(usage.called || usage.written || usage.address && self.program.path(path).len() > 1);
        if is_read && needs_object && !generic {
            let parts = Parts { names: [decl.name; 2], ..Parts::default() };
            self.report(self.start(expr), Problem::Other { kind: &METHOD_VALUE, parts }, &[]);
            return Value::UNKNOWN;
        }
        let object = self.context.this.map(|this| Value::object(this, Shape::This));
        let set = match object {
            Some(object) if generic => match self.member(&object, decl.name, false) {
                Answer::Yes(Member::Methods(set)) => set,
                _ => return Value::UNKNOWN,
            },
            _ => self.functions(list),
        };
        if let Some(object) = object {
            self.objects.insert(expr, object);
        }
        self.value_of_functions(set)
    }

    fn open_for_arguments(&self, set: &mut Overloads, path: Path, scope: Option<ScopeId>, usage: Use) {
        if let (true, [part]) = (usage.called, self.program.path(path)) {
            set.complete &= !self.program.may_find_by_argument(part.name, scope);
        }
        let own_in_part = scope == Some(Program::FILE) && self.program.extent == Extent::Part;
        if self.program.scope_of(scope.unwrap_or(Program::FILE)).unsure && !own_in_part {
            set.complete = false;
        }
    }

    fn add_functions_below(&mut self, set: &mut Overloads, scope: ScopeId, first: DeclId) {
        let name = self.program.decl(first).name;
        let known: HashSet<DeclId> = set.list.iter().skip(LINEAR).filter_map(|one| one.decl).collect();
        let below: Vec<DeclId> = self
            .program
            .scope_of(scope)
            .named(name)
            .filter(|&id| {
                let decl = self.program.decl(id);
                decl.kind == DeclKind::Function
                    && !decl.flags.has(Flags::SPECIALIZED)
                    && !known.contains(&id)
                    && !set.list.iter().take(LINEAR).any(|one| one.decl == Some(id))
            })
            .collect();
        for one in self.candidates(&below, &[]).list.iter() {
            if !set.list.iter().any(|own| self.is_same_function(own, one)) {
                *set = Overloads { list: set.list.iter().chain([one]).copied().collect(), complete: false };
            }
        }
    }

    fn add_library_functions(&mut self, set: &mut Overloads, first: DeclId) {
        let name = self.program.tokens.names.text(self.program.decl(first).name);
        let Some(LibraryName::Function(k)) = self.library.find(name) else { return };
        let more = self.library.functions(k, &mut self.types);
        let mut list = set.list.to_vec();
        for one in more.list.iter() {
            if !set.list.iter().any(|own| self.is_same_function(own, one)) {
                list.push(*one);
            }
        }
        *set = Overloads { list: list.into(), complete: set.complete && more.complete };
    }

    fn value_of_functions(&mut self, set: Overloads) -> Value {
        let ty = self.types.functions(set).plain();
        Value { place: Place::Temporary, ..Value::object(ty, Shape::Name) }
    }
}

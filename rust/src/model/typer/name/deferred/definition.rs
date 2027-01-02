use super::{
    Decl, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, HashMap, HashSet, Init, Literal, Live, LocalCheck, Number,
    Op, Part, Program, ScopeKind, StmtKind, Symbol, TokenKind, TypeNode, Typer, ARGUMENT_DEPENDENT,
};
use crate::model::library::LibraryName;
use crate::model::problem::Kind;
use crate::model::program::ScopeId;
use crate::model::syntax::StmtId;

impl Typer {
    pub(super) fn definition_names(
        &mut self,
        missing: &mut Vec<(Part, Option<LocalCheck>)>,
        suffixes: &mut Vec<(u32, String)>,
    ) -> HashMap<u32, LocalCheck> {
        let mut checks = HashMap::default();
        if self.program.decls.iter().any(|decl| decl.kind == DeclKind::Import) {
            return checks;
        }
        let mut names = None;
        for index in 0..self.program.decls.len() {
            let id = DeclId(index as u32);
            let p = &self.program;
            let function = *p.decl(id);
            if function.kind != DeclKind::Function
                || function.live != Live::WhenInstantiated
                || function.constraint.is_some()
                || function.arguments.is_some()
                || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::VARIADIC))
            {
                continue;
            }
            let Some(StmtKind::Block(list)) = function.body.map(|body| p.stmt_kind(body)) else { continue };
            let Some(open) = function.tokens.and_then(|(_, end)| p.tokens.partner(end)) else { continue };
            let home = p.scope_of(function.scope);
            if !p.tokens.is(open, Op::OpenBrace) || !home.named(function.name).eq([id]) {
                continue;
            }
            let partial = home.kind == ScopeKind::Class;
            if partial {
                if !self.pointer_partial(&function) {
                    continue;
                }
            } else if function.scope != Program::FILE
                || function.templates.is_empty()
                || p.list(function.templates).any(|param| {
                    let decl = p.decl(param);
                    decl.kind != DeclKind::TypeParameter || decl.flags.has(Flags::PACK) || decl.constraint.is_some()
                })
                || !self.checks_definition(id)
            {
                continue;
            }
            let declared = names.get_or_insert_with(|| p.decls.iter().map(|d| d.name).collect::<HashSet<_>>());
            let body = p.tokens.get(open).at;
            for k in list.start..list.end {
                let p = &self.program;
                let stmt = p.stmt_kind(p.lists[k as usize].into());
                match stmt {
                    StmtKind::Local(locals) if !partial && k == list.start && locals.len() == 1 => {
                        let Some(local) = p.list(locals).next() else { continue };
                        if let Some((part, kind)) = self.missing_local_type(p.decl(local), declared) {
                            self.report_name(part, kind);
                        }
                    }
                    StmtKind::Return(Some(expr)) if !partial => {
                        let site = self.start(expr);
                        if let Some(part) = self.returned_lookup(expr, declared) {
                            missing.push((part, Some(LocalCheck::DefinitionLookup { body, site, at: part.at })));
                        }
                        break;
                    }
                    StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                    StmtKind::If { constant: true, first: None, test: Some(test), yes, .. } if !partial => {
                        let Some((only, site)) = self.definition_arm(yes) else { continue };
                        let token = p.tokens.at_offset(self.start(test));
                        let literal = p.tokens.name(token) == Some(Symbol::FALSE)
                            && p.tokens.get(token).end == p.expr_span(test).end;
                        if literal {
                            if let Some((at, suffix)) = self.local_suffix(only) {
                                suffixes.push((at, suffix));
                                checks.insert(at, LocalCheck::DefinitionLookup { body, site, at });
                            }
                        } else if self.parameter_size(test, &function) {
                            if let Some(part) = self.namespace_statement(only, declared) {
                                missing.push((part, Some(LocalCheck::DefinitionLookup { body, site, at: part.at })));
                            }
                        }
                    }
                    _ if partial => {
                        if let Some(part) = self.namespace_statement(stmt, declared) {
                            missing.push((part, Some(LocalCheck::DefinitionLookup { body, site: body, at: part.at })));
                        }
                        if let Some((at, _)) = self.local_suffix(stmt) {
                            checks.insert(at, LocalCheck::DefinitionLookup { body, site: body, at });
                        }
                    }
                    _ => {}
                }
            }
        }
        checks
    }

    fn pointer_partial(&self, method: &Decl) -> bool {
        let p = &self.program;
        let Some(id) = p.scope_of(method.scope).owner else { return false };
        let owner = p.decl(id);
        let Some(args) = owner.arguments.filter(|args| args.len() == 1) else { return false };
        let Some(param) = p.list(owner.templates).next() else { return false };
        let Some(TypeNode::Pointer(inner)) = p.list(args).next().map(|node| p.node(node)) else { return false };
        let TypeNode::Named { path, scope } = p.node(inner) else { return false };
        owner.scope == Program::FILE
            && owner.kind == DeclKind::Class
            && owner.inner == Some(method.scope)
            && owner.flags.has(Flags::SPECIALIZED)
            && !owner.flags.has(Flags::UNION.with(Flags::INCOMPLETE))
            && owner.constraint.is_none()
            && p.bases_of(id).is_empty()
            && owner.templates.len() == 1
            && p.decl(param).kind == DeclKind::TypeParameter
            && !p.decl(param).flags.has(Flags::PACK)
            && p.decl(param).constraint.is_none()
            && p.find_path(path, scope, &self.library) == Found::Decl(param)
            && method.templates.is_empty()
            && !method.flags.has(Flags::STATIC)
            && method.params.is_empty()
            && p.scope_of(Program::FILE).named(owner.name).any(|primary| {
                let class = p.decl(primary);
                class.kind == DeclKind::Class
                    && class.arguments.is_none()
                    && class.templates.len() == 1
                    && class.at < owner.at
                    && class.constraint.is_none()
            })
    }

    fn definition_arm(&self, yes: StmtId) -> Option<(StmtKind, u32)> {
        let p = &self.program;
        let StmtKind::Block(list) = p.stmt_kind(yes) else { return None };
        let site = p.stmts[yes.0 as usize].1.start;
        if list.len() != 1 || !p.tokens.is(p.tokens.at_offset(site), Op::OpenBrace) {
            return None;
        }
        Some((p.stmt_kind(p.list(list).next()?), site))
    }

    fn parameter_size(&self, test: ExprId, function: &Decl) -> bool {
        let p = &self.program;
        let ExprKind::Binary { op: Op::Equal, left, right } = p.expr_kind(test) else { return false };
        let Some(&scope) = p.homes.get(&left) else { return false };
        let t = &p.tokens;
        let k = t.at_offset(self.start(left));
        let Some(name) = t.name(k + 2) else { return false };
        let Found::Decl(param) = p.find(&[name], false, scope, self.start(left), &self.library) else { return false };
        p.expr_kind(left) == ExprKind::SizeOf
            && t.name(k) == Some(Symbol::SIZEOF)
            && t.is(k + 1, Op::OpenParen)
            && t.partner(k + 1) == Some(k + 3)
            && matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(_, Some(_))))
            && p.list(function.templates).any(|id: DeclId| id == param)
    }

    fn local_suffix(&self, stmt: StmtKind) -> Option<(u32, String)> {
        let p = &self.program;
        let StmtKind::Local(list) = stmt else { return None };
        let local = p.decl(p.list(list).next()?);
        let Init::Value(expr) = local.init else { return None };
        let TypeNode::Named { path, .. } = p.node(local.ty?) else { return None };
        let [ty] = p.path(path) else { return None };
        if list.len() != 1
            || local.kind != DeclKind::Variable
            || local.flags.has(Flags::STATIC)
            || Number::named(p.tokens.names.text(ty.name)).is_none()
            || !self.clear_lookup(local.scope)
        {
            return None;
        }
        let (at, suffix) = self.missing_suffix(expr)?;
        let tail = &suffix[1..];
        (tail.starts_with(|c: char| c.is_ascii_alphabetic()) || tail.bytes().all(|c| c.is_ascii_digit()))
            .then_some((at, suffix))
    }

    fn missing_local_type(&self, local: &Decl, declared: &HashSet<Symbol>) -> Option<(Part, &'static Kind)> {
        static KEY: Kind =
            Kind { rule: "undeclared", text: "unknown type `{name}`", live: &[Live::Always], silent: None };
        static GLOBAL: Kind =
            Kind { rule: "undeclared", text: "unknown type `::{name}`", live: &[Live::Always], silent: None };
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(local.ty?) else { return None };
        let &[part] = p.path(path) else { return None };
        let k = p.tokens.at_offset(part.at);
        if local.kind != DeclKind::Variable
            || local.init != Init::None
            || local.flags != Flags::default()
            || local.live != Live::WhenInstantiated
            || scope != local.scope
            || p.scope_of(scope).kind != ScopeKind::Block
            || p.tokens.name(k.wrapping_sub(1)).is_some()
            || part.name.is_reserved()
            || part.args.is_some()
            || declared.contains(&part.name)
            || !self.clear_lookup(scope)
            || p.tokens.get(k + 1).at != local.at
            || !p.tokens.is(k + 2, Op::Semicolon)
            || p.find_path(path, scope, &self.library) != Found::Nothing
        {
            return None;
        }
        let text = p.tokens.names.text(part.name);
        if path.global {
            self.only_in_std(text).then_some((part, &GLOBAL))
        } else {
            (crate::api::is_key_name(text)
                && matches!(self.library.find(&format!("vk::{text}")), Some(LibraryName::Enumerator(..))))
            .then_some((part, &KEY))
        }
    }

    pub(in crate::model) fn checks_definition(&self, id: DeclId) -> bool {
        self.instances.definition_calls.contains_key(&id)
    }

    pub(in crate::model) fn only_in_std(&self, text: &str) -> bool {
        self.program.scope_of(Program::FILE).named(Symbol::STD).next().is_none()
            && !crate::api::is_global_name(text)
            && self.library.find(text).is_none()
            && matches!(self.library.find(&format!("std::{text}")), Some(ty @ LibraryName::Type(_)) if self.library.is_complete(ty))
    }

    pub(in crate::model) fn clear_lookup(&self, scope: ScopeId) -> bool {
        let p = &self.program;
        std::iter::successors(Some(scope), |&id| p.scope_of(id).parent).all(|id| {
            let here = p.scope_of(id);
            !here.unsure && here.opened.iter().all(|&(_, at)| at == ARGUMENT_DEPENDENT)
        })
    }

    fn namespace_statement(&self, stmt: StmtKind, declared: &HashSet<Symbol>) -> Option<Part> {
        let StmtKind::Expr(expr) = stmt else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return None };
        (self.program.path(path).len() == 2).then(|| self.absent_path(expr, declared))?
    }

    fn absent_path(&self, expr: ExprId, declared: &HashSet<Symbol>) -> Option<Part> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let parts = p.path(path);
        if path.global
            || parts.iter().any(|part| part.args.is_some() || part.name.is_reserved())
            || !self.clear_lookup(scope)
            || p.found(expr, &self.library) != Found::Nothing
        {
            return None;
        }
        let part = match parts {
            [one] if self.is_undeclared(expr) => *one,
            [first, last] => {
                let Found::Decl(id) = p.find(&[first.name], false, scope, first.at, &self.library) else { return None };
                let space = p.decl(id);
                let inner = p.scope_of(space.inner?);
                if space.kind != DeclKind::Namespace
                    || space.scope != Program::FILE
                    || space.at >= first.at
                    || space.flags.has(Flags::INLINE)
                    || !p.scope_of(Program::FILE).named(first.name).eq([id])
                    || inner.unsure
                    || !inner.opened.is_empty()
                    || inner.named(last.name).next().is_some()
                {
                    return None;
                }
                *last
            }
            _ => return None,
        };
        self.absent_word(part, declared)
    }

    fn absent_word(&self, part: Part, declared: &HashSet<Symbol>) -> Option<Part> {
        let text = self.program.tokens.names.text(part.name);
        (text.starts_with(|c: char| c.is_ascii_lowercase())
            && !part.name.is_reserved()
            && !declared.contains(&part.name)
            && !self.program.may_find_by_argument(part.name, None)
            && !self.is_unlisted_call(part.name)
            && !self.known_name(text))
        .then_some(part)
    }

    fn returned_lookup(&mut self, expr: ExprId, declared: &HashSet<Symbol>) -> Option<Part> {
        let p = &self.program;
        let scope = *p.homes.get(&expr)?;
        let t = &p.tokens;
        let k = t.at_offset(self.start(expr));
        let close = t.partner(k + 1)?;
        if p.expr_kind(expr) != ExprKind::SizeOf
            || t.name(k) != Some(Symbol::SIZEOF)
            || !t.is(k + 1, Op::OpenParen)
            || t.get(close).end != p.expr_span(expr).end
            || close > k + 32
            || !(k + 2..close).all(|n| match t.get(n).kind {
                TokenKind::Number | TokenKind::Name(Symbol::SIZEOF | Symbol::TRUE | Symbol::FALSE) => true,
                TokenKind::Name(name) => !name.is_reserved(),
                TokenKind::Op(Op::OpenParen | Op::CloseParen | Op::Scope | Op::Comma) => true,
                TokenKind::Op(Op::Plus | Op::Not | Op::And | Op::Less | Op::Equal) => true,
                _ => false,
            })
        {
            return None;
        }
        self.read_more(
            k + 2,
            close,
            scope,
            |parser| Some(parser.expression()),
            |typer, value| typer.query_lookup(value, declared),
        )?
    }

    fn query_lookup(&self, value: ExprId, declared: &HashSet<Symbol>) -> Option<Part> {
        let p = &self.program;
        let literal = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(_))));
        let call = match p.expr_kind(value) {
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
                let [one] = p.path(path) else { return None };
                let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let wrapper = p.decl(id);
                if path.global
                    || one.args.is_some()
                    || wrapper.scope != Program::FILE
                    || wrapper.at >= one.at
                    || wrapper.body.is_none()
                    || wrapper.params.len() != 1
                    || !wrapper.templates.is_empty()
                    || wrapper.constraint.is_some()
                    || wrapper.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
                    || !p.scope_of(Program::FILE).named(one.name).eq([id])
                {
                    return None;
                }
                p.list(args).next()?
            }
            ExprKind::Binary { op: Op::Plus, left, right } if literal(left) => right,
            ExprKind::Binary { op: Op::And, left, right }
                if p.tokens.name(p.tokens.at_offset(self.start(left))) == Some(Symbol::TRUE) && literal(left) =>
            {
                right
            }
            ExprKind::Binary { op: Op::Less, left, right } if literal(right) => left,
            ExprKind::Unary { op: Op::Not, value, postfix: false } => value,
            ExprKind::Binary { op: Op::Equal, left, right }
                if literal(right) && p.expr_kind(left) == ExprKind::SizeOf =>
            {
                let scope = *p.homes.get(&left)?;
                let t = &p.tokens;
                let k = t.at_offset(self.start(left));
                let name = t.name(k + 2)?;
                let at = t.get(k + 2).at;
                if t.name(k) != Some(Symbol::SIZEOF)
                    || !t.is(k + 1, Op::OpenParen)
                    || t.partner(k + 1) != Some(k + 3)
                    || !self.clear_lookup(scope)
                    || p.find(&[name], false, scope, at, &self.library) != Found::Nothing
                {
                    return None;
                }
                return self.absent_word(Part { name, at, args: None }, declared);
            }
            _ => return None,
        };
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        if args.is_empty() || !p.list(args).all(literal) {
            return None;
        }
        self.absent_path(callee, declared)
    }
}

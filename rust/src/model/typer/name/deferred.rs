mod definition;

use super::super::call::UNKNOWN_FUNCTION;
use super::super::Known;
use super::{
    Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Init, Live, Op, Owner, Part, Problem, Program,
    ScopeKind, Symbol, TyKind, Typer,
};
use crate::api::{is_global_name, is_host_enumerator, is_key_name};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::syntax::{Literal, StmtKind, TypeNode};
use crate::model::tokens::TokenKind;
use crate::model::types::Number;

impl Typer {
    pub(in crate::model::typer) fn deferred_names(&mut self) {
        let program = &self.program;
        let file = program.scope_of(Program::FILE);
        let entry = |id| {
            let decl = program.decl(id);
            self.is_main(decl) && decl.body.is_some() && decl.templates.is_empty()
        };
        if program.extent != Extent::Whole
            || !program.unread.is_empty()
            || !program.stuck.is_empty()
            || !program.tokens.names.find("main").is_some_and(|name| file.named(name).any(entry))
        {
            return;
        }
        let mut made = None;
        let mut records = None;
        let mut checked = HashMap::default();
        let mut missing = Vec::new();
        let mut suffixes = Vec::new();
        for member in &program.decls {
            if !matches!(member.kind, DeclKind::Field | DeclKind::Function) {
                continue;
            }
            let scope = program.scope_of(member.scope);
            if member.kind == DeclKind::Function && member.live == Live::WhenInstantiated && member.body.is_some() {
                self.early_body_names(member, &mut missing, &mut suffixes);
            } else if member.kind == DeclKind::Function
                && member.scope == Program::FILE
                && member.live == Live::Always
                && member.templates.is_empty()
                && !member.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
            {
                self.discarded_paths(member, &mut missing);
            }
            let Some(id) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { continue };
            let class = program.decl(id);
            let local = program.scope_of(class.scope).kind == ScopeKind::Block;
            if !local && (member.kind != DeclKind::Field || class.templates.is_empty()) {
                continue;
            }
            let Some((expr, body, dependent)) = self.direct_member_call(member, class) else { continue };
            let Some(part) = self.independent_name(expr) else { continue };
            if class.flags.has(Flags::UNION.with(Flags::ANONYMOUS).with(Flags::SPECIALIZED))
                || class.arguments.is_some()
                || class.constraint.is_some()
                || class.inner != Some(member.scope)
                || body.is_none() && scope.named(Symbol::CONSTRUCTOR).next().is_some()
            {
                continue;
            }
            if !local {
                let objects = if dependent { &mut records } else { &mut made };
                if class.scope == Program::FILE
                    && class.live == Live::WhenInstantiated
                    && file.named(class.name).eq([id])
                    && objects.get_or_insert_with(|| self.default_objects(dependent)).contains(&id)
                {
                    missing.push((part, None));
                }
                continue;
            }
            if !class.templates.is_empty() || class.live != member.live || !self.local_call_owner(class, body.is_some())
            {
                continue;
            }
            let open = program.tokens.at_offset(class.at) + 1;
            if !program.tokens.is(open, Op::OpenBrace) {
                continue;
            }
            let check = LocalCheck::IndependentCall { class: program.tokens.get(open).at, body };
            match member.live {
                Live::Always => {
                    checked.insert(part.at, check);
                }
                Live::WhenInstantiated if body.is_some() => missing.push((part, Some(check))),
                _ => {}
            }
        }
        let definitions = self.definition_names(&mut missing, &mut suffixes);
        for (at, suffix) in suffixes {
            let name = self.program.tokens.names.add(&suffix);
            missing.push((Part { name, at, args: None }, definitions.get(&at).copied()));
        }
        if !checked.is_empty() {
            for report in &mut self.reports {
                if report.local.is_none()
                    && matches!(report.problem, Problem::Other { kind, .. } if *kind == UNKNOWN_FUNCTION)
                {
                    report.local = checked.get(&report.at).copied();
                }
            }
        }
        for (part, local) in missing {
            let before = self.reports.len();
            self.report_undeclared(part);
            if let Some(report) = self.reports.get_mut(before) {
                report.local = local;
            }
        }
    }

    fn discarded_paths(&self, function: &Decl, missing: &mut Vec<(Part, Option<LocalCheck>)>) {
        let p = &self.program;
        let Some(StmtKind::Block(body)) = function.body.map(|id| p.stmt_kind(id)) else { return };
        for stmt in p.list(body) {
            let StmtKind::If { constant: true, first: None, test: Some(test), yes, .. } = p.stmt_kind(stmt) else {
                continue;
            };
            let span = p.expr_span(test);
            let token = p.tokens.at_offset(span.start);
            if p.tokens.name(token) != Some(Symbol::FALSE) || p.tokens.get(token).end != span.end {
                continue;
            }
            let StmtKind::Block(stmts) = p.stmt_kind(yes) else { continue };
            for id in p.list(stmts) {
                let expr = match p.stmt_kind(id) {
                    StmtKind::Expr(expr) => expr,
                    StmtKind::Local(list) if list.len() == 1 => {
                        let Some(id) = p.list(list).next() else { continue };
                        let Init::Value(expr) = p.decl(id).init else { continue };
                        expr
                    }
                    _ => continue,
                };
                let name = match p.expr_kind(expr) {
                    ExprKind::Call { callee, .. } => callee,
                    _ => expr,
                };
                if matches!(p.expr_kind(name), ExprKind::Name { path, .. } if p.path(path).len() > 1) {
                    missing.extend(self.early_expression(expr).map(|part| (part, None)));
                }
            }
        }
    }

    fn early_body_names(
        &self,
        function: &Decl,
        missing: &mut Vec<(Part, Option<LocalCheck>)>,
        suffixes: &mut Vec<(u32, String)>,
    ) {
        let p = &self.program;
        let home = p.scope_of(function.scope);
        let template = match home.kind {
            ScopeKind::File | ScopeKind::Namespace => !function.templates.is_empty(),
            ScopeKind::Class => home.owner.is_some_and(|id| {
                let class = p.decl(id);
                class.scope == Program::FILE
                    && !class.templates.is_empty()
                    && class.constraint.is_none()
                    && p.bases_of(id).is_empty()
            }),
            _ => false,
        };
        if !template
            || function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
        {
            return;
        }
        let Some(StmtKind::Block(stmts)) = function.body.map(|id| p.stmt_kind(id)) else { return };
        if home.kind == ScopeKind::Class && function.templates.is_empty() && function.params.is_empty() {
            if let Some(StmtKind::Expr(expr)) = p.list(stmts).next().map(|stmt| p.stmt_kind(stmt)) {
                missing.extend(self.missing_field_call(function, expr).map(|part| (part, None)));
            }
        }
        let mut check = |expr| {
            if let Some(part) = self.early_expression(expr) {
                missing.push((part, None));
            }
            match p.expr_kind(expr) {
                ExprKind::Binary { left, right, .. } => {
                    suffixes.extend(self.missing_suffix(left));
                    suffixes.extend(self.missing_suffix(right));
                }
                _ => suffixes.extend(self.missing_suffix(expr)),
            }
        };
        for stmt in p.list(stmts) {
            match p.stmt_kind(stmt) {
                StmtKind::Local(list) => {
                    for id in p.list(list) {
                        let local = p.decl(id);
                        if local.kind == DeclKind::Variable && !local.flags.has(Flags::STATIC) {
                            if let Init::Value(expr) = local.init {
                                check(expr);
                            }
                        }
                    }
                }
                StmtKind::Expr(expr) | StmtKind::Assert(expr) => check(expr),
                StmtKind::Return(Some(expr)) => {
                    check(expr);
                    break;
                }
                StmtKind::Return(None) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                _ => {}
            }
        }
    }

    fn missing_field_call(&self, method: &Decl, expr: ExprId) -> Option<Part> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let written = part.args?;
        let home = p.scope_of(method.scope);
        let owner = home.owner?;
        let class = p.decl(owner);
        let file = p.scope_of(Program::FILE);
        if path.global
            || args.len() != 1
            || written.len() != 1
            || class.templates.len() != 1
            || class.arguments.is_some()
            || home.unsure
            || !home.opened.is_empty()
            || file.unsure
            || !file.opened.is_empty()
            || !file.named(class.name).eq([owner])
            || file.named(part.name).next().is_some()
            || home.named(part.name).next().is_some()
            || method.flags.has(Flags::STATIC)
            || p.tokens.names.text(part.name).starts_with('_')
            || !self.is_undeclared(callee)
            || self.is_unlisted_call(part.name)
            || self.known_name(p.tokens.names.text(part.name))
        {
            return None;
        }
        let param = p.list(class.templates).next()?;
        let template = p.decl(param);
        let names_param = |ty| {
            let TypeNode::Named { path, scope } = p.node(ty) else { return false };
            !path.global
                && matches!(p.path(path), [one] if one.args.is_none() && one.name == template.name)
                && p.find_path(path, scope, &self.library) == Found::Decl(param)
        };
        let arg = p.list(args).next()?;
        let ExprKind::Name { path, .. } = p.expr_kind(arg) else { return None };
        let Found::Decl(id) = p.found(arg, &self.library) else { return None };
        let field = p.decl(id);
        (template.kind == DeclKind::TypeParameter
            && !template.flags.has(Flags::PACK)
            && template.constraint.is_none()
            && names_param(p.list(written).next()?)
            && !path.global
            && p.path(path).len() == 1
            && field.kind == DeclKind::Field
            && field.scope == method.scope
            && field.at < method.at
            && !field.flags.has(Flags::STATIC)
            && names_param(field.ty?))
        .then_some(part)
    }

    fn missing_suffix(&self, expr: ExprId) -> Option<(u32, String)> {
        let p = &self.program;
        if !matches!(p.expr_kind(expr), ExprKind::Opaque) {
            return None;
        }
        let span = p.expr_span(expr);
        let token = p.tokens.get(p.tokens.at_offset(span.start));
        if token.kind != TokenKind::Number || token.end != span.end {
            return None;
        }
        let text = p.tokens.source.get(span.start as usize..span.end as usize)?;
        let (number, suffix) = text.split_at(text.find('_')?);
        if !number.bytes().all(|c| c.is_ascii_digit())
            || !suffix[1..].bytes().all(|c| c.is_ascii_alphanumeric())
            || suffix.len() < 2
            || p.tokens.names.find(suffix).is_some()
            || self.known_name(suffix)
        {
            return None;
        }
        Some((span.start, suffix.to_owned()))
    }

    fn known_name(&self, text: &str) -> bool {
        is_global_name(text) || is_key_name(text) || is_host_enumerator(text) || self.library.is_known_somewhere(text)
    }

    fn early_expression(&self, expr: ExprId) -> Option<Part> {
        let p = &self.program;
        let numeric = |arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..)));
        let (name, called) = match p.expr_kind(expr) {
            ExprKind::Call { callee, args } if p.list(args).all(numeric) => (callee, true),
            ExprKind::Name { .. } => (expr, false),
            _ => return None,
        };
        let ExprKind::Name { path, scope } = p.expr_kind(name) else { return None };
        let parts = p.path(path);
        let first = *parts.first()?;
        if path.global || first.name.is_reserved() || parts.iter().any(|part| part.args.is_some()) {
            return None;
        }
        let file = p.scope_of(Program::FILE);
        let missing = if parts.len() == 1 {
            if !called || file.named(first.name).next().is_some() {
                return None;
            }
            let Found::Functions(ids) = p.found(name, &self.library) else { return None };
            let &[id] = ids.as_slice() else { return None };
            let later = p.decl(id);
            let home = p.scope_of(later.scope);
            if later.at <= first.at || home.kind != ScopeKind::Namespace || !home.named(first.name).eq([id]) {
                return None;
            }
            first
        } else {
            let Found::Decl(id) = p.find(&[first.name], false, scope, first.at, &self.library) else { return None };
            let space = p.decl(id);
            if space.kind != DeclKind::Namespace
                || space.scope != Program::FILE
                || space.flags.has(Flags::INLINE)
                || !file.named(first.name).eq([id])
            {
                return None;
            }
            if space.at > first.at {
                first
            } else {
                let [_, alias, _, ..] = parts else { return None };
                let inner = p.scope_of(space.inner?);
                let mut own = inner.named(alias.name);
                let decl = p.decl(own.next()?);
                if decl.kind != DeclKind::NamespaceAlias
                    || decl.at >= first.at
                    || own.next().is_some()
                    || inner.unsure
                    || !inner.opened.is_empty()
                    || file.named(alias.name).next().is_some()
                {
                    return None;
                }
                *alias
            }
        };
        let text = p.tokens.names.text(missing.name);
        if text.starts_with("__") || self.known_name(text) || self.is_unlisted_call(missing.name) {
            return None;
        }
        for id in std::iter::successors(Some(scope), |&id| p.scope_of(id).parent) {
            let here = p.scope_of(id);
            if here.unsure || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT) {
                return None;
            }
        }
        Some(missing)
    }

    fn direct_member_call(&self, member: &Decl, class: &Decl) -> Option<(ExprId, Option<u32>, bool)> {
        let p = &self.program;
        if !member.templates.is_empty()
            || member.arguments.is_some()
            || member.constraint.is_some()
            || member.flags.has(Flags::FRIEND.with(Flags::STATIC).with(Flags::SPECIALIZED))
        {
            return None;
        }
        let TypeNode::Named { path, scope } = p.node(member.ty?) else { return None };
        let [ty] = p.path(path) else { return None };
        if ty.args.is_some() {
            return None;
        }
        let dependent = Number::named(p.tokens.names.text(ty.name)).is_none();
        if dependent {
            let Init::Value(expr) = member.init else { return None };
            let ExprKind::Call { args, .. } = p.expr_kind(expr) else { return None };
            let param = p.list::<DeclId>(class.templates).next()?;
            if class.scope != Program::FILE
                || class.templates.len() != 1
                || !args.is_empty()
                || member.kind != DeclKind::Field
                || path.global
                || p.decl(param).kind != DeclKind::TypeParameter
                || p.decl(param).flags.has(Flags::PACK)
                || p.decl(param).constraint.is_some()
                || p.find_path(path, scope, &self.library) != Found::Decl(param)
            {
                return None;
            }
        }
        match member.kind {
            DeclKind::Field => {
                let Init::Value(expr) = member.init else { return None };
                Some((expr, None, dependent))
            }
            DeclKind::Function => {
                let body = member.body?;
                let StmtKind::Block(stmts) = p.stmt_kind(body) else { return None };
                let StmtKind::Return(Some(expr)) = p.stmt_kind(p.list(stmts).next()?) else { return None };
                let open = p.tokens.partner(member.tokens?.1)?;
                Some((expr, Some(p.tokens.get(open).at), false))
            }
            _ => None,
        }
    }

    fn independent_name(&self, expr: ExprId) -> Option<Part> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let text = p.tokens.names.text(part.name);
        let numeric = |arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..)));
        if path.global
            || part.args.is_some()
            || !text.starts_with(|c: char| c.is_ascii_lowercase())
            || !p.list(args).all(numeric)
            || self.is_unlisted_call(part.name)
            || !self.is_undeclared(callee)
            || p.found(callee, &self.library) != Found::Nothing
            || self.known_name(text)
        {
            return None;
        }
        for id in std::iter::successors(Some(scope), |&id| p.scope_of(id).parent) {
            let here = p.scope_of(id);
            if here.unsure
                || !here.opened.is_empty()
                || here.named(part.name).next().is_some()
                || here.kind == ScopeKind::Class && !p.bases_of(here.owner?).is_empty()
            {
                return None;
            }
        }
        Some(part)
    }

    fn local_call_owner(&self, class: &Decl, method: bool) -> bool {
        let p = &self.program;
        let mut outer = p.scope_of(class.scope);
        while outer.kind == ScopeKind::Block {
            let Some(parent) = outer.parent else { return false };
            outer = p.scope_of(parent);
        }
        let Some(id) = outer.owner.filter(|_| outer.kind == ScopeKind::Function) else { return false };
        let function = p.decl(id);
        if function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
        {
            return false;
        }
        match function.kind {
            DeclKind::Lambda => {
                let block = p.scope_of(function.scope);
                let enclosing = block.parent.map(|id| p.scope_of(id));
                let caller = enclosing.filter(|s| s.kind == ScopeKind::Function).and_then(|s| s.owner);
                class.live == Live::Always
                    && function.live == Live::WhenInstantiated
                    && function.templates.is_empty()
                    && !self.has_captures(id)
                    && p.tokens.is(p.tokens.at_offset(function.at), Op::OpenBracket)
                    && caller.is_some_and(|id| {
                        let caller = p.decl(id);
                        caller.kind == DeclKind::Function
                            && caller.live == Live::Always
                            && caller.scope == Program::FILE
                            && caller.templates.is_empty()
                            && !caller.flags.has(Flags::SPECIALIZED)
                    })
            }
            DeclKind::Function if function.scope == Program::FILE => {
                class.live == function.live
                    && (function.templates.is_empty() && function.live == Live::Always
                        || method && !function.templates.is_empty() && function.live == Live::WhenInstantiated)
            }
            DeclKind::Function
                if method && function.live == Live::WhenInstantiated && function.templates.is_empty() =>
            {
                let owner = p.scope_of(function.scope);
                owner.kind == ScopeKind::Class
                    && owner.owner.is_some_and(|id| {
                        let decl = p.decl(id);
                        decl.scope == Program::FILE && !decl.templates.is_empty() && decl.constraint.is_none()
                    })
            }
            _ => false,
        }
    }

    #[cfg(all(feature = "names", feature = "decl"))]
    pub(crate) fn default_field_types(&self) -> HashSet<usize> {
        let p = &self.program;
        let mut sites = HashSet::default();
        if p.extent != Extent::Whole || !p.unread.is_empty() || !p.stuck.is_empty() {
            return sites;
        }
        for id in self.default_objects(false) {
            let class = p.decl(id);
            if class.scope != Program::FILE
                || class.templates.is_empty()
                || class.constraint.is_some()
                || class.arguments.is_some()
                || !p.scope_of(Program::FILE).named(class.name).eq([id])
            {
                continue;
            }
            let Some(scope) = class.inner else { continue };
            for member in p.scope_of(scope).decls() {
                let field = p.decl(member);
                if !matches!(field.kind, DeclKind::Field | DeclKind::Alias) || field.flags.has(Flags::STATIC) {
                    continue;
                }
                let Some(TypeNode::Named { path, .. }) = field.ty.map(|node| p.node(node)) else { continue };
                if let [root, name] = p.path(path) {
                    if !path.global && root.args.is_none() && name.args.is_none() {
                        sites.insert(root.at as usize);
                    }
                }
            }
        }
        sites
    }

    fn default_objects(&self, records: bool) -> HashSet<DeclId> {
        let p = &self.program;
        let mut made = HashSet::default();
        for caller in &p.decls {
            if caller.kind != DeclKind::Function
                || caller.scope != Program::FILE
                || caller.live != Live::Always
                || !caller.templates.is_empty()
                || caller.flags.has(Flags::SPECIALIZED)
                || caller.constraint.is_some()
            {
                continue;
            }
            let Some(StmtKind::Block(stmts)) = caller.body.map(|body| p.stmt_kind(body)) else { continue };
            for stmt in p.list(stmts) {
                match p.stmt_kind(stmt) {
                    StmtKind::Local(locals) => {
                        for id in p.list::<DeclId>(locals) {
                            made.extend(self.default_object(id, records));
                        }
                    }
                    StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                    _ => {}
                }
            }
        }
        made
    }

    fn default_object(&self, id: DeclId, records: bool) -> Option<DeclId> {
        let p = &self.program;
        let local = p.decl(id);
        let Known::Yes(ty) = self.declared.get(id.0 as usize).copied()? else { return None };
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(ty.id) else { return None };
        let TypeNode::Named { path, .. } = p.node(local.ty?) else { return None };
        let [name] = p.path(path) else { return None };
        let owner = p.decl(class);
        let args = self.types.args(args);
        if records {
            let [arg] = &**args else { return None };
            let TyKind::Class(Owner::Script(record), _) = self.types.kind(arg.id) else { return None };
            let decl = p.decl(record);
            if decl.scope != Program::FILE
                || !decl.templates.is_empty()
                || decl.arguments.is_some()
                || decl.flags.has(Flags::UNION.with(Flags::INCOMPLETE))
                || p.scope_of(decl.inner?).unsure
                || p.is_specialised(class)
            {
                return None;
            }
        }
        (local.kind == DeclKind::Variable
            && local.init == Init::None
            && local.live == Live::Always
            && !local.flags.has(Flags::EXTERN)
            && !self.inactive_locals.contains(&id)
            && !p.scope_of(local.scope).unsure
            && local.at > owner.at
            && !self.is_open(ty)
            && name.name == owner.name
            && name.args?.len() == args.len()
            && args.len() == owner.templates.len()
            && (records || args.iter().all(|arg| matches!(self.types.kind(arg.id), TyKind::Number(_)))))
        .then_some(class)
    }
}

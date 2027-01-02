use super::{
    kinds, named, Decl, DeclId, DeclKind, ExprKind, Extent, Flags, Found, Init, LibraryName, Literal, Live, Number, Op,
    Part, Parts, Program, ScopeKind, StmtKind, Symbol, TypeNode, Typer, ARGUMENT_DEPENDENT,
};
use crate::model::library::TypeForm;
use crate::model::parse::CONCEPTS;
use crate::model::problem::Kind;
use crate::model::program::ScopeId;
use crate::model::syntax::{ExprId, List, Path, TypeNodeId};

kinds! {
    UNKNOWN_STD "undeclared", "unknown name `std::{name}`";
    UNKNOWN_STD_TYPE "undeclared", "unknown type `std::{name}`";
    NOT_GLOBAL "undeclared", "unknown type `::{name}`";
    NOT_VISIBLE "undeclared", "`{name}` is not declared";
    NOT_TYPE "undeclared", "`{name}` names a value here, not a type";
    HOST_FUNCTION "undeclared", "`{name}` is a host function, not a type";
    CONCEPT_TYPE "undeclared", "`std::{name}` is a concept, not a type";
    NOT_SCOPE "undeclared", "`std::{name}` does not name a scope for `{name2}`";
    NOT_CALLABLE "undeclared", "`std::{name}` is a constant, not a function";
    NOT_NAMESPACE "undeclared", "`{name}` is a function, not a namespace";
    FRIEND_ONLY "undeclared", "`{name}` is only declared as a friend and is not visible for these arguments";
    NOT_VALUE "undeclared", "`std::{name}` names a type, not a value";
    NEED_ARGUMENTS "undeclared", "`std::{name}` needs template arguments";
    HIDDEN_ALIAS "undeclared", "`{name2}::{name}` is not declared";
    HIDDEN_CALL "undeclared", "`{name}` is not visible here - it is declared in namespace `{name2}`";
    AMBIGUOUS_CALL "undeclared", "`{name}` names both a global object and a host function here";
}

type Refusal = (u32, &'static Kind, Parts);

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole
        || file.unsure
        || !p.stuck.is_empty()
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some() && p.decl(id).templates.is_empty())
    {
        return;
    }
    let mut refused = Vec::new();
    let mut deferred = Vec::new();
    let mut constraints = Vec::new();
    let mut constants = Vec::new();
    for owner in typer.all_decls() {
        let decl = p.decl(owner);
        if decl.kind == DeclKind::Variable && p.unread.is_empty() {
            refused.extend(global_type(typer, decl));
            continue;
        }
        let function = decl;
        if function.kind != DeclKind::Function
            || function.arguments.is_some()
            || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || typer.is_qualified(function)
        {
            continue;
        }
        let Some(StmtKind::Block(body)) = function.body.map(|id| p.stmt_kind(id)) else { continue };
        if !p.unread.is_empty() {
            refused.extend(grouped_call(typer, function, body));
            continue;
        }
        if let Some(test) = function.constraint {
            if function.live == Live::WhenInstantiated {
                constraint(typer, function, test, &mut constraints);
            }
            continue;
        }
        if function.scope != Program::FILE || function.live == Live::WhenInstantiated && function.templates.is_empty() {
            continue;
        }
        if function.live == Live::Always && function.templates.is_empty() {
            refused.extend(alias_call(typer, body));
        }
        for stmt in p.list(body) {
            let kind = p.stmt_kind(stmt);
            let expr = match kind {
                StmtKind::Local(locals) if locals.len() == 1 => {
                    let Some(id) = p.list(locals).next() else { break };
                    let local = p.decl(id);
                    if local.kind != DeclKind::Variable
                        || local.flags != Flags::default()
                        || local.live != function.live
                    {
                        continue;
                    }
                    if local.live == Live::Always {
                        refused.extend(local_type(typer, local));
                    } else if typer.checks_definition(owner) {
                        deferred.extend(local_type(typer, local).map(|issue| (stmt, issue)));
                    }
                    let Init::Value(expr) = local.init else { continue };
                    if function.live == Live::WhenInstantiated && !function.templates.is_empty() {
                        refused.extend(before_directive(typer, expr));
                    }
                    expr
                }
                StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => expr,
                StmtKind::Assert(_) if function.live == Live::Always => continue,
                _ => break,
            };
            if function.live == Live::Always && function.templates.is_empty() {
                match p.expr_kind(expr) {
                    ExprKind::Name { path, scope } if matches!(kind, StmtKind::Local(_)) => {
                        refused.extend(std_value(typer, path, scope));
                    }
                    ExprKind::Construct { ty, args, braces: false } if reached(typer, expr) => {
                        if let TypeNode::Named { path, scope } = p.node(ty) {
                            refused.extend(trait_call(typer, path, scope, args));
                        }
                    }
                    ExprKind::Call { callee, args } => {
                        refused.extend(call(typer, callee, args));
                        if reached(typer, expr) {
                            if let ExprKind::Name { path, scope } = p.expr_kind(callee) {
                                refused.extend(trait_call(typer, path, scope, args));
                            }
                            constants.extend(constant_call(typer, callee, args));
                            for arg in p.list(args) {
                                refused.extend(indirect_call(typer, arg));
                            }
                        }
                    }
                    _ => {}
                }
            }
            if function.live == Live::WhenInstantiated && typer.checks_definition(owner) {
                deferred.extend(function_scope(typer, expr).map(|issue| (stmt, issue)));
            }
            if matches!(kind, StmtKind::Return(_)) {
                break;
            }
        }
    }
    for (stmt, (at, kind, parts)) in deferred {
        typer.defer_lookup(stmt, at, kind, parts);
    }
    for (part, constant) in constants {
        use crate::model::types::{Owner, TyKind};
        let ty = typer.library.constant(constant, &mut typer.types);
        let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) else { continue };
        if typer.types.args(args).is_empty()
            && typer.library.is_complete(LibraryName::Type(k))
            && typer.library.member(k, &[], "operator()", &mut typer.types).is_no()
        {
            refused.push((part.at, &NOT_CALLABLE, named(part.name)));
        }
    }
    for (body, at, name) in constraints {
        let before = typer.reports.len();
        typer.refuse_name(at, &UNKNOWN_STD, name);
        if let Some(report) = typer.reports.get_mut(before) {
            report.local = Some(crate::base::LocalCheck::ConstraintName { body, at });
        }
    }
    for (at, kind, parts) in refused {
        let before = typer.reports.len();
        typer.refuse(at, kind, parts);
        if let Some(report) = typer.reports.get_mut(before) {
            report.local = Some(crate::base::LocalCheck::Lookup);
        }
    }
}

fn std_root(typer: &Typer, first: Part, scope: ScopeId) -> bool {
    let p = &typer.program;
    first.name == Symbol::STD
        && first.args.is_none()
        && typer.clear_lookup(scope)
        && p.scope_of(Program::FILE).named(first.name).next().is_none()
        && matches!(
            p.find(&[first.name], false, scope, first.at, &typer.library),
            Found::Library(LibraryName::Namespace(_))
        )
}

fn constraint(typer: &Typer, function: &Decl, test: ExprId, out: &mut Vec<(u32, u32, Symbol)>) {
    let p = &typer.program;
    let home = p.scope_of(function.scope);
    let Some(open) = function.tokens.and_then(|(_, end)| p.tokens.partner(end)) else { return };
    let mut params = function.templates;
    if home.kind == ScopeKind::Class {
        let Some(id) = home.owner else { return };
        let class = p.decl(id);
        if class.scope != Program::FILE
            || class.arguments.is_some()
            || class.constraint.is_some()
            || !p.bases_of(id).is_empty()
        {
            return;
        }
        if params.is_empty() {
            params = class.templates;
        }
    } else if function.scope != Program::FILE {
        return;
    }
    if params.is_empty() {
        return;
    }
    let mut pending = vec![test];
    while let Some(expr) = pending.pop() {
        let (path, scope) = match p.expr_kind(expr) {
            ExprKind::Binary { op: Op::And, left, right } => {
                pending.extend([right, left]);
                continue;
            }
            ExprKind::Unary { op: Op::Not, value, .. } => {
                pending.push(value);
                continue;
            }
            ExprKind::Name { path, scope } => (path, scope),
            _ => continue,
        };
        let &[first, item] = p.path(path) else { continue };
        let Some(args) = item.args.filter(|args| args.len() == 1) else { continue };
        let text = p.tokens.names.text(item.name);
        if path.global
            || item.name.is_reserved()
            || !std_root(typer, first, scope)
            || !crate::names::absent_from_std(text)
            || typer.decls_named(item.name).next().is_some()
            || typer.library.is_known_somewhere(text)
        {
            continue;
        }
        let Some(TypeNode::Named { path, scope }) = p.list(args).next().map(|node| p.node(node)) else { continue };
        let Found::Decl(param) = p.find_path(path, scope, &typer.library) else { continue };
        if !path.global
            && matches!(p.path(path), [part] if part.args.is_none())
            && p.decl(param).kind == DeclKind::TypeParameter
            && p.list::<DeclId>(params).any(|id| id == param)
        {
            out.push((p.tokens.get(open).at, first.at, item.name));
        }
    }
}

fn numeric(typer: &Typer, node: TypeNodeId) -> bool {
    let p = &typer.program;
    let TypeNode::Named { path, .. } = p.node(node) else { return false };
    let [part] = p.path(path) else { return false };
    !path.global
        && part.args.is_none()
        && part.name.is_reserved()
        && Number::named(p.tokens.names.text(part.name)).is_some()
}

fn std_value(typer: &Typer, path: Path, scope: ScopeId) -> Option<Refusal> {
    let p = &typer.program;
    let &[first, item, ref rest @ ..] = p.path(path) else { return None };
    if path.global || !std_root(typer, first, scope) {
        return None;
    }
    let text = p.tokens.names.text(item.name);
    let Found::Library(found) = p.find(&[first.name, item.name], false, scope, first.at, &typer.library) else {
        return None;
    };
    if let Some(args) = item.args {
        if args.len() != 1 || !numeric(typer, p.list(args).next()?) {
            return None;
        }
        let concept = CONCEPTS.contains(&text);
        match rest {
            [member] if member.args.is_none() && (concept || matches!(found, LibraryName::Function(_))) => {
                let parts = Parts { names: [item.name, member.name], ..Parts::default() };
                return Some((item.at, &NOT_SCOPE, parts));
            }
            [] if !concept && matches!(found, LibraryName::Type(k) if typer.library.form(k) == TypeForm::Other) => {
                return Some((item.at, &NOT_VALUE, named(item.name)))
            }
            _ => {}
        }
    } else if let Some(owner) = text.strip_suffix("_v") {
        if rest.is_empty()
            && matches!(found, LibraryName::Constant(_))
            && matches!(typer.library.find(&format!("std::{owner}")), Some(LibraryName::Type(_)))
        {
            return Some((item.at, &NEED_ARGUMENTS, named(item.name)));
        }
    }
    None
}

fn trait_template(typer: &Typer, k: u16) -> bool {
    let name = typer.library.type_name(k);
    typer.library.form(k) == TypeForm::Other
        && (name == "std::numeric_limits"
            || name.starts_with("std::is_")
                && matches!(typer.library.find(&format!("{name}_v")), Some(LibraryName::Constant(_))))
}

fn trait_call(typer: &Typer, path: Path, scope: ScopeId, args: List) -> Option<Refusal> {
    let p = &typer.program;
    let &[root, item] = p.path(path) else { return None };
    if path.global
        || item.args.is_some()
        || args.len() != 1
        || !std_root(typer, root, scope)
        || !matches!(p.expr_kind(p.list(args).next()?), ExprKind::Literal(Literal::Number(_, Some(_))))
    {
        return None;
    }
    let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else { return None };
    (trait_template(typer, k) || CONCEPTS.contains(&p.tokens.names.text(item.name))).then_some((
        item.at,
        &NEED_ARGUMENTS,
        named(item.name),
    ))
}

fn local_type(typer: &Typer, local: &Decl) -> Option<Refusal> {
    let p = &typer.program;
    let node = local.ty?;
    let plain = match p.node(node) {
        TypeNode::Pointer(inner) => inner,
        _ => node,
    };
    let TypeNode::Named { path, scope } = p.node(plain) else { return None };
    if path.global || scope != local.scope || p.scope_of(scope).unsure {
        return None;
    }
    let t = &p.tokens;
    let file = p.scope_of(Program::FILE);
    match p.path(path) {
        &[root, item] if node != plain && local.live == Live::Always && std_root(typer, root, scope) => {
            let Init::Value(value) = local.init else { return None };
            let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else { return None };
            if !matches!(p.expr_kind(value), ExprKind::Literal(Literal::Null)) {
                return None;
            }
            if item.args.is_none()
                && trait_template(typer, k)
                && !crate::base::in_span(typer.after_exits(), item.at as usize)
            {
                return Some((item.at, &NEED_ARGUMENTS, named(item.name)));
            }
            (CONCEPTS.contains(&t.names.text(item.name))
                && item.args.is_none_or(|args| args.len() == 1 && p.list(args).all(|id| numeric(typer, id))))
            .then_some((item.at, &CONCEPT_TYPE, named(item.name)))
        }
        &[first, alias, last] if node == plain && local.live == Live::WhenInstantiated && typer.clear_lookup(scope) => {
            if local.init != Init::None
                || p.path(path).iter().any(|part| part.args.is_some() || part.name.is_reserved())
                || file.named(alias.name).next().is_some()
                || typer.library.is_known_somewhere(t.names.text(first.name))
            {
                return None;
            }
            let Found::Decl(id) = p.find(&[first.name], false, scope, first.at, &typer.library) else { return None };
            let space = p.decl(id);
            let inner = p.scope_of(space.inner?);
            let binding = inner.named(alias.name).next()?;
            let Found::Decl(target) = p.find_path(path, scope, &typer.library) else { return None };
            (space.kind == DeclKind::Namespace
                && space.scope == Program::FILE
                && !space.flags.has(Flags::INLINE)
                && file.named(first.name).eq([id])
                && !inner.unsure
                && inner.opened.is_empty()
                && inner.named(alias.name).eq([binding])
                && p.decl(binding).kind == DeclKind::NamespaceAlias
                && p.decl(binding).at < first.at
                && p.decl(target).at < first.at
                && p.decl(target).name == last.name
                && typer.is_plain_class(target))
            .then_some((alias.at, &HIDDEN_ALIAS, Parts { names: [alias.name, first.name], ..Parts::default() }))
        }
        &[one] if node == plain && local.live == Live::Always && one.args.is_none() && !one.name.is_reserved() => {
            let k = t.at_offset(one.at);
            if t.get(k + 1).at != local.at || t.name(k.checked_sub(1)?).is_some() {
                return None;
            }
            let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
            let source = p.decl(id);
            if source.at >= one.at {
                return None;
            }
            if source.kind == DeclKind::Alias
                && source.scope == Program::FILE
                && source.templates.is_empty()
                && local.init == Init::None
                && file.named(one.name).eq([id])
                && typer.clear_lookup(scope)
            {
                let TypeNode::Named { path, scope } = p.node(source.ty?) else { return None };
                let &[root, item] = p.path(path) else { return None };
                let name = t.names.text(item.name);
                return (!path.global
                    && item.args.is_none()
                    && std_root(typer, root, scope)
                    && typer.library.is_refused(&format!("std::{name}"))
                    && !typer.is_named_outside(item.name))
                .then_some((one.at, &UNKNOWN_STD_TYPE, named(item.name)));
            }
            let hidden = match source.kind {
                DeclKind::Variable if source.scope == scope && typer.clear_lookup(scope) => {
                    let class = file.named(one.name).next()?;
                    file.named(one.name).eq([class])
                        && typer.is_plain_class(class)
                        && p.decl(class).at < source.at
                        && numeric(typer, source.ty?)
                }
                DeclKind::Enumerator => {
                    let owner = p.decl(p.scope_of(source.scope).owner?);
                    let space = p.scope_of(owner.scope);
                    !owner.flags.has(Flags::SCOPED)
                        && space.kind == ScopeKind::Namespace
                        && space.parent == Some(Program::FILE)
                        && !space.unsure
                        && space.opened.is_empty()
                        && !p.is_merged(owner.scope)
                        && file.opened.iter().any(|&(s, at)| s == owner.scope && at < one.at)
                        && typer.decls_named(one.name).all(|decl| {
                            decl.at == source.at && matches!(decl.kind, DeclKind::Using | DeclKind::Enumerator)
                        })
                }
                _ => false,
            };
            (hidden && !typer.library.is_known_somewhere(t.names.text(one.name))).then_some((
                one.at,
                &NOT_TYPE,
                named(one.name),
            ))
        }
        _ => None,
    }
}

fn reached(typer: &Typer, expr: ExprId) -> bool {
    !crate::base::in_span(typer.after_exits(), typer.start(expr) as usize)
}

fn alias_call(typer: &Typer, body: List) -> Option<Refusal> {
    let p = &typer.program;
    let mut stmts = p.list(body);
    let StmtKind::Quiet = p.stmt_kind(stmts.next()?) else { return None };
    let StmtKind::Expr(expr) = p.stmt_kind(stmts.next()?) else { return None };
    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let &[alias, _] = p.path(path) else { return None };
    if path.global || !args.is_empty() || p.scope_of(scope).opened.is_empty() {
        return None;
    }
    let Found::Functions(ids) = p.found(callee, &typer.library) else { return None };
    let [id] = ids[..] else { return None };
    super::opened_alias(typer, scope, p.path(path), Some(id)).then_some((
        alias.at,
        &super::HIDDEN_FUNCTION,
        named(alias.name),
    ))
}

fn literal_arguments(p: &Program, args: List) -> bool {
    !args.is_empty() && p.list(args).all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
}

fn constant_call(typer: &Typer, callee: ExprId, args: List) -> Option<(Part, LibraryName)> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let &[root, item] = p.path(path) else { return None };
    if path.global || item.args.is_some() || !literal_arguments(p, args) || !std_root(typer, root, scope) {
        return None;
    }
    let Found::Library(value @ LibraryName::Constant(_)) = p.found(callee, &typer.library) else { return None };
    Some((item, value))
}

fn indirect_call(typer: &Typer, expr: ExprId) -> Option<Refusal> {
    let p = &typer.program;
    let ExprKind::Unary { op: Op::Star, value, postfix: false } = p.expr_kind(expr) else { return None };
    let ExprKind::Call { callee, .. } = p.expr_kind(value) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let &[root, item] = p.path(path) else { return None };
    let text = p.tokens.names.text(item.name);
    (!path.global
        && item.args.is_none()
        && std_root(typer, root, scope)
        && crate::names::refused_std(text)
        && typer.decls_named(item.name).next().is_none()
        && !typer.library.is_known_somewhere(text))
    .then_some((item.at, &UNKNOWN_STD, named(item.name)))
}

fn function_scope(typer: &Typer, expr: ExprId) -> Option<Refusal> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let &[root, item] = p.path(path) else { return None };
    if path.global
        || root.args.is_some()
        || item.args.is_some()
        || !typer.clear_lookup(scope)
        || !p.list(args).all(|expr| matches!(p.expr_kind(expr), ExprKind::Literal(_)))
        || typer.decls_named(root.name).next().is_some()
    {
        return None;
    }
    let Found::Library(LibraryName::Function(k)) = p.find(&[root.name], false, scope, root.at, &typer.library) else {
        return None;
    };
    let text = p.tokens.names.text(root.name);
    (typer.library.function_name(k) == text && crate::api::function(text).is_some()).then_some((
        root.at,
        &NOT_NAMESPACE,
        Parts { names: [root.name; 2], ..Parts::default() },
    ))
}

fn call(typer: &Typer, callee: ExprId, args: List) -> Option<Refusal> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let &[part] = p.path(path) else { return None };
    if part.args.is_some() || part.name.is_reserved() {
        return None;
    }
    if path.global {
        if !typer.clear_lookup(scope)
            || !reached(typer, callee)
            || !p.may_find_by_argument(part.name, None)
            || p.found(callee, &typer.library) != Found::Nothing
        {
            return None;
        }
        return hidden_function(typer, part, Program::FILE);
    }
    let text = p.tokens.names.text(part.name);
    if !typer.clear_lookup(scope) {
        if !crate::model::ONLY_IN_RENDER.contains(&text) || p.may_find_by_argument(part.name, None) {
            return None;
        }
        return before_directive(typer, callee);
    }
    let file = p.scope_of(Program::FILE);
    if let Some(id) = file.named(part.name).next() {
        let object = p.decl(id);
        if object.kind == DeclKind::Function && object.flags.has(Flags::FRIEND) {
            return (object.body.is_some()
                && object.live == Live::Always
                && object.at < part.at
                && object.templates.is_empty()
                && object.constraint.is_none()
                && !object.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
                && file.named(part.name).eq([id])
                && literal_arguments(p, args)
                && reached(typer, callee)
                && p.may_find_by_argument(part.name, None)
                && !p.may_find_by_argument(part.name, Some(Program::FILE))
                && !typer.library.is_known_somewhere(text)
                && !crate::api::is_global_name(text)
                && p.found(callee, &typer.library) == Found::Functions(vec![id]))
            .then_some((part.at, &FRIEND_ONLY, named(part.name)));
        }
        if object.kind != DeclKind::Variable
            || object.at >= part.at
            || !file.named(part.name).eq([id])
            || !typer.library.has_function(text)
            || p.found(callee, &typer.library) != Found::Decl(id)
            || !crate::api::function(text)?.ranges.iter().all(|&(_, high)| high.is_some_and(|max| max < args.len()))
            || !p.list(args).all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
        {
            return None;
        }
        let class = record(typer, object)?;
        let members = p.scope_of(p.decl(class).inner?);
        let name = Symbol::operator(Op::Call);
        let operator = members.named(name).next()?;
        let method = p.decl(operator);
        return (method.kind == DeclKind::Operator(Op::Call)
            && method.body.is_some()
            && method.templates.is_empty()
            && method.constraint.is_none()
            && method.params.len() == args.len()
            && method.flags.has(Flags::CONST)
            && members.named(name).eq([operator]))
        .then_some((part.at, &AMBIGUOUS_CALL, Parts { names: [part.name; 2], ..Parts::default() }));
    }
    if args.len() != 1 || !p.may_find_by_argument(part.name, None) || !unrelated(typer, p.list(args).next()?, scope) {
        return None;
    }
    hidden_function(typer, part, scope)
}

fn hidden_function(typer: &Typer, part: Part, scope: ScopeId) -> Option<Refusal> {
    let p = &typer.program;
    let text = p.tokens.names.text(part.name);
    let file = p.scope_of(Program::FILE);
    if p.find(&[part.name], false, scope, part.at, &typer.library) != Found::Nothing
        || p.find(&[part.name], false, scope, u32::MAX, &typer.library) != Found::Nothing
    {
        return None;
    }
    let mut names = typer.decls_named(part.name).filter(|d| {
        !(d.kind == DeclKind::Unsure && d.inner.is_some() && file.opened.contains(&(d.scope, ARGUMENT_DEPENDENT)))
    });
    let supplier = names.next()?;
    let home = p.scope_of(supplier.scope);
    if names.next().is_some()
        || supplier.kind != DeclKind::Function
        || supplier.body.is_none()
        || supplier.at >= part.at
        || supplier.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
        || home.kind != ScopeKind::Namespace
        || home.parent != Some(Program::FILE)
        || home.unsure
        || p.is_merged(supplier.scope)
        || !home.opened.is_empty()
        || typer.library.is_known_somewhere(text)
        || crate::api::is_global_name(text)
        || crate::api::is_key_name(text)
        || crate::api::is_host_enumerator(text)
    {
        return None;
    }
    let space = p.decl(home.owner?);
    (space.kind == DeclKind::Namespace && !space.flags.has(Flags::INLINE)).then_some((
        part.at,
        &HIDDEN_CALL,
        Parts { names: [part.name, space.name], ..Parts::default() },
    ))
}

fn record(typer: &Typer, object: &Decl) -> Option<DeclId> {
    let p = &typer.program;
    let TypeNode::Named { path, scope } = p.node(object.ty?) else { return None };
    let [part] = p.path(path) else { return None };
    let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
    (object.init == Init::None
        && object.flags == Flags::default()
        && part.args.is_none()
        && typer.is_plain_class(id)
        && p.decl(id).scope == Program::FILE
        && p.decl(id).at < object.at
        && p.bases_of(id).is_empty()
        && p.scope_of(Program::FILE).named(part.name).eq([id]))
    .then_some(id)
}

fn unrelated(typer: &Typer, arg: ExprId, scope: ScopeId) -> bool {
    let p = &typer.program;
    match p.expr_kind(arg) {
        ExprKind::Name { path, .. } if !path.global && p.path(path).len() == 1 => {
            let Found::Decl(id) = p.found(arg, &typer.library) else { return false };
            let local = p.decl(id);
            if local.scope != scope || local.kind != DeclKind::Variable || local.at >= p.expr_span(arg).start {
                return false;
            }
            let closure = matches!(local.init, Init::Value(init) if matches!(p.expr_kind(init), ExprKind::Lambda(_)))
                && local.ty.is_some_and(|ty| p.node(ty) == TypeNode::Auto);
            closure || record(typer, local).is_some()
        }
        ExprKind::Braces { items, designated: false } if items.len() == 1 => p.list(items).all(|expr| {
            let ExprKind::Construct { ty, args, .. } = p.expr_kind(expr) else { return false };
            let TypeNode::Named { path, scope } = p.node(ty) else { return false };
            matches!(p.path(path), [part] if part.args.is_none())
                && matches!(p.find_path(path,scope,&typer.library), Found::Library(LibraryName::Type(k)) if !typer.library.type_name(k).contains("::"))
                && p.list(args).all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
        }),
        ExprKind::Unary { op: Op::Amp, value, .. } => {
            let ExprKind::Name { path, .. } = p.expr_kind(value) else { return false };
            let Found::Decl(id) = p.found(value, &typer.library) else { return false };
            let field = p.decl(id);
            p.path(path).len() == 3 && p.path(path).iter().all(|part| part.args.is_none())
                && field.kind == DeclKind::Field && !field.flags.has(Flags::STATIC)
                && field.ty.is_some_and(|ty| numeric(typer, ty))
        }
        _ => false,
    }
}

fn grouped_call(typer: &Typer, caller: &Decl, body: List) -> Option<Refusal> {
    let p = &typer.program;
    let t = &p.tokens;
    let &[(open, end)] = p.unread.as_slice() else { return None };
    if caller.scope != Program::FILE
        || caller.live != Live::Always
        || !caller.templates.is_empty()
        || caller.constraint.is_some()
        || end != open + 6
        || !t.is(open, Op::OpenParen)
        || t.partner(open) != Some(open + 2)
        || !t.is(open + 3, Op::OpenParen)
        || t.partner(open + 3) != Some(open + 5)
        || !t.is(end, Op::Semicolon)
    {
        return None;
    }
    let name = t.name(open + 1)?;
    let arg = t.name(open + 4)?;
    let mut prefix = p.list(body);
    let StmtKind::Local(locals) = p.stmt_kind(prefix.next()?) else { return None };
    let StmtKind::Expr(expr) = p.stmt_kind(prefix.next()?) else { return None };
    let id = p.list(locals).next()?;
    let local = p.decl(id);
    let span = p.expr_span(expr);
    let part = Part { name, args: None, at: t.get(open + 1).at };
    if locals.len() != 1
        || local.name != arg
        || local.kind != DeclKind::Variable
        || local.init != Init::None
        || name.is_reserved()
        || p.expr_kind(expr) != ExprKind::Opaque
        || span.start != t.get(open).at
        || span.end != t.get(end - 1).end
        || !typer.clear_lookup(local.scope)
        || !p.may_find_by_argument(name, None)
        || p.find(&[arg], false, local.scope, part.at, &typer.library) != Found::Decl(id)
    {
        return None;
    }
    hidden_function(typer, part, local.scope)
}

fn before_directive(typer: &Typer, expr: ExprId) -> Option<Refusal> {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let &[(space, at)] = file.opened.as_slice() else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
    let &[item] = p.path(path) else { return None };
    let inner = p.scope_of(space);
    let k = p.tokens.at_offset(at);
    if at == ARGUMENT_DEPENDENT
        || item.at >= at
        || path.global
        || item.args.is_some()
        || item.name.is_reserved()
        || p.tokens.name(k) != Some(Symbol::USING)
        || p.tokens.name(k + 1) != Some(Symbol::NAMESPACE)
        || inner.kind != ScopeKind::Namespace
        || inner.parent != Some(Program::FILE)
        || inner.unsure
        || !inner.opened.is_empty()
        || p.is_merged(space)
        || p.found(expr, &typer.library) != Found::Nothing
    {
        return None;
    }
    let text = p.tokens.names.text(item.name);
    let later = p.find(&[item.name], false, scope, u32::MAX, &typer.library);
    if let Found::Library(LibraryName::Function(f)) = later {
        let root = p.decl(inner.owner?).name;
        return (crate::model::ONLY_IN_RENDER.contains(&text)
            && typer.decls_named(item.name).next().is_none()
            && typer.library.function_name(f) == format!("{}::{text}", p.tokens.names.text(root)))
        .then_some((item.at, &HIDDEN_CALL, Parts { names: [item.name, root], ..Parts::default() }));
    }
    let id = inner.named(item.name).next()?;
    let supplier = p.decl(id);
    (later == Found::Decl(id)
        && supplier.kind == DeclKind::Variable
        && supplier.at < item.at
        && numeric(typer, supplier.ty?)
        && typer.decls_named(item.name).count() == 1
        && !typer.library.is_known_somewhere(text))
    .then_some((item.at, &NOT_VISIBLE, named(item.name)))
}

fn global_type(typer: &Typer, object: &Decl) -> Option<Refusal> {
    let p = &typer.program;
    let t = &p.tokens;
    let home = p.scope_of(object.scope);
    if !matches!(home.kind, ScopeKind::File | ScopeKind::Namespace)
        || object.live != Live::Always
        || object.flags != Flags::default()
        || !object.templates.is_empty()
        || object.arguments.is_some()
        || !typer.clear_lookup(object.scope)
        || typer.is_qualified(object)
    {
        return None;
    }
    let node = object.ty?;
    let plain = match p.node(node) {
        TypeNode::Pointer(inner) => inner,
        _ => node,
    };
    let TypeNode::Named { path, scope } = p.node(plain) else { return None };
    if scope != object.scope {
        return None;
    }
    match p.path(path) {
        &[part] if part.args.is_none() && !part.name.is_reserved() => {
            let name = t.names.text(part.name);
            let k = t.at_offset(part.at);
            if typer.decls_named(part.name).next().is_some() || Number::named(name).is_some() {
                return None;
            }
            if node != plain {
                let Init::Value(value) = object.init else { return None };
                return (matches!(p.expr_kind(value), ExprKind::New { .. })
                    && !p.type_names.contains(&part.name)
                    && matches!(p.find_path(path, scope, &typer.library), Found::Library(LibraryName::Function(_))))
                .then_some((part.at, &HOST_FUNCTION, Parts { names: [part.name; 2], ..Parts::default() }));
            }
            if p.find_path(path, scope, &typer.library) != Found::Nothing {
                return None;
            }
            if path.global {
                return (object.init == Init::None && home.kind == ScopeKind::Namespace && typer.only_in_std(name))
                    .then_some((part.at, &NOT_GLOBAL, named(part.name)));
            }
            let Init::Braces(expr) = object.init else { return None };
            (matches!(t.name(k.checked_sub(1)?), Some(Symbol::STRUCT | Symbol::CLASS))
                && t.is(k + 1, Op::OpenParen)
                && t.get(k + 2).at == object.at
                && t.partner(k + 1) == Some(k + 3)
                && matches!(p.expr_kind(expr), ExprKind::Braces { items, designated:false } if items.is_empty())
                && home.named(object.name).any(|id| p.decl(id).at < object.at && typer.is_plain_class(id))
                && !typer.library.is_known_somewhere(name)
                && !name.starts_with("__")
                && !crate::api::is_host_enumerator(name)
                && !crate::api::is_global_name(name)
                && !crate::api::is_key_name(name))
            .then_some((part.at, &super::super::templates::UNKNOWN_FIELD, named(part.name)))
        }
        &[root, outer]
            if node == plain && !path.global && object.init == Init::None && std_root(typer, root, scope) =>
        {
            let args = outer.args.filter(|list| list.len() == 1)?;
            let TypeNode::Named { path: inner, scope: here } = p.node(p.list(args).next()?) else { return None };
            let &[item] = p.path(inner) else { return None };
            let args = item.args.filter(|list| list.len() == 1)?;
            let Found::Library(ty @ LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else {
                return None;
            };
            (!inner.global
                && item.name == outer.name
                && typer.library.is_complete(ty)
                && typer.library.parameter_count(k) == (1, Some(1))
                && numeric(typer, p.list(args).next()?)
                && typer.decls_named(item.name).next().is_none()
                && p.find_path(inner, here, &typer.library) == Found::Nothing)
                .then_some((item.at, &HIDDEN_CALL, Parts { names: [item.name, Symbol::STD], ..Parts::default() }))
        }
        _ => None,
    }
}

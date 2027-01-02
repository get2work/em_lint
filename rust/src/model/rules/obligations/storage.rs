use super::{
    emit, Decl, DeclId, DeclKind, ExprKind, Flags, Found, HashMap, HashSet, Init, Live, Obligation, Op, Program,
    StmtKind, Symbol, TypeNode, Typer, CAPTURE,
};
use crate::base::in_span;
use crate::model::syntax::{ExprId, List, StmtId};
use crate::model::types::Binding;

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    if !p.decls.iter().any(|d| d.kind == DeclKind::Lambda && d.inits.is_empty()) {
        return;
    }
    let mut seen = HashSet::default();
    let mut missing = Vec::new();
    for id in p.scope_of(Program::FILE).decls() {
        let caller = p.decl(id);
        if caller.kind != DeclKind::Function || !ordinary(caller) || !typer.bodies.contains_key(&id) {
            continue;
        }
        let Some(StmtKind::Block(list)) = caller.body.map(|body| p.stmt_kind(body)) else { continue };
        for stmt in p.list(list) {
            let kind = p.stmt_kind(stmt);
            let call = match kind {
                StmtKind::Expr(expr) => expr,
                StmtKind::Return(Some(expr)) => match p.expr_kind(expr) {
                    ExprKind::Binary { op: Op::Plus, left, .. } => left,
                    _ => expr,
                },
                StmtKind::Local(_) => continue,
                _ => break,
            };
            if let Some(site) = called(typer, caller, call, &mut seen) {
                missing.push(site);
            }
            if matches!(kind, StmtKind::Return(_)) {
                break;
            }
        }
    }
    for (owner, target, at, name) in missing {
        emit(typer, Obligation::LocalCapture, owner, target, at, &CAPTURE, super::super::named(name));
    }
}

fn ordinary(d: &Decl) -> bool {
    d.live == Live::Always
        && d.templates.is_empty()
        && d.arguments.is_none()
        && d.constraint.is_none()
        && !d.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::VARIADIC))
}

fn called(typer: &Typer, caller: &Decl, call: ExprId, seen: &mut HashSet<DeclId>) -> Option<(u32, u32, u32, Symbol)> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let [part] = p.path(path) else { return None };
    if !args.is_empty() || path.global || part.args.is_some() || part.at != typer.start(call) {
        return None;
    }
    let Found::Decl(local) = p.found(callee, &typer.library) else { return None };
    let stored = p.decl(local);
    let Init::Value(init) = stored.init else { return None };
    let ExprKind::Lambda(id) = p.expr_kind(init) else { return None };
    let lambda = p.decl(id);
    let open = p.tokens.partner(caller.tokens?.1)?;
    let start = typer.token_of(lambda);
    if stored.scope != scope
        || stored.at >= part.at
        || stored.kind != DeclKind::Variable
        || !ordinary(stored)
        || stored.flags != Flags::default()
        || p.node(stored.ty?) != TypeNode::Auto
        || p.scope_of(scope).parent != caller.inner
        || !p.scope_of(scope).named(part.name).eq([local])
        || !typer.clear_lookup(scope)
        || in_span(typer.after_exits(), part.at as usize)
        || !ordinary(lambda)
        || lambda.scope != scope
        || !lambda.inits.is_empty()
        || !typer.bodies.contains_key(&id)
        || !p.tokens.is(start, Op::OpenBracket)
        || !p.tokens.is(start + 1, Op::CloseBracket)
        || !seen.insert(id)
    {
        return None;
    }
    let (at, name) = missing(typer, lambda)?;
    Some((p.tokens.get(open).at, part.at, at, name))
}

fn one(p: &Program, list: List) -> Option<&Decl> {
    Some(p.decl(p.list(list).next().filter(|_| list.len() == 1)?))
}

fn missing(typer: &Typer, lambda: &Decl) -> Option<(u32, Symbol)> {
    let p = &typer.program;
    if !lambda.params.is_empty() {
        let parameter = one(p, lambda.params)?;
        let Init::Value(expr) = parameter.init else { return None };
        if parameter.scope != lambda.inner?
            || p.tokens.name(typer.token_of(parameter).checked_sub(1)?) != Some(Symbol::INT32)
        {
            return None;
        }
        return storage(typer, lambda, expr, Use::Default);
    }
    let StmtKind::Block(list) = p.stmt_kind(lambda.body?) else { return None };
    let mut expired = HashMap::default();
    for stmt in p.list::<StmtId>(list) {
        match p.stmt_kind(stmt) {
            StmtKind::Local(locals) => {
                let local = one(p, locals)?;
                let Init::Value(init) = local.init else { return None };
                if let ExprKind::Unary { op: Op::Amp, value, postfix: false } = p.expr_kind(init) {
                    return storage(typer, lambda, value, Use::Address);
                }
                typer.number_at(p.tokens.at_offset(typer.start(init)))?;
            }
            StmtKind::Block(inner) => {
                let StmtKind::Local(locals) = p.stmt_kind(p.list(inner).next().filter(|_| inner.len() == 1)?) else {
                    return None;
                };
                let id = p.list(locals).next().filter(|_| locals.len() == 1)?;
                let shadow = p.decl(id);
                if !integer_local(typer, shadow) || !p.scope_of(shadow.scope).named(shadow.name).eq([id]) {
                    return None;
                }
                expired.insert(shadow.name, id);
            }
            StmtKind::Quiet
                if p.tokens.name(p.tokens.at_offset(p.stmts[stmt.0 as usize].1.start)) == Some(Symbol::ENUM) => {}
            StmtKind::Expr(expr) => {
                let ExprKind::Assign { op: Op::PlusAssign, value, .. } = p.expr_kind(expr) else { return None };
                return storage(typer, lambda, value, Use::Read(&expired));
            }
            StmtKind::Return(Some(read)) => return storage(typer, lambda, read, Use::Read(&expired)),
            _ => break,
        }
    }
    None
}

enum Use<'a> {
    Default,
    Address,
    Read(&'a HashMap<Symbol, DeclId>),
}

fn storage(typer: &Typer, lambda: &Decl, expr: ExprId, usage: Use) -> Option<(u32, Symbol)> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
    let [part] = p.path(path) else { return None };
    let name = part.name;
    let outer = p.scope_of(lambda.scope);
    let Found::Decl(id) = p.find(&[name], false, lambda.scope, lambda.at, &typer.library) else { return None };
    let Found::Decl(bound) = p.found(expr, &typer.library) else { return None };
    let local = p.decl(id);
    if path.global
        || part.args.is_some()
        || local.scope != lambda.scope
        || !typer.clear_lookup(scope)
        || !outer.named(name).eq([id])
        || local.at >= lambda.at
        || local.kind != DeclKind::Variable
        || !ordinary(local)
        || typer.is_thread_local(local)
        || typer.inactive_locals.contains(&id)
        || p.scope_of(Program::FILE).named(name).next().is_some()
    {
        return None;
    }
    let mutable = integer_local(typer, local) && p.tokens.name(typer.head_of(local)) == Some(Symbol::INT32);
    let needs = match usage {
        Use::Default => scope == lambda.inner? && id == bound && mutable,
        Use::Address => {
            id == bound && integer_local(typer, local) && p.tokens.name(typer.head_of(local)) == Some(Symbol::CONST)
        }
        Use::Read(expired) if id == bound => {
            mutable && expired.get(&name).is_some_and(|&id| p.scope_of(p.decl(id).scope).parent == Some(scope))
                || mutable_reference(typer, local)
        }
        Use::Read(_) => {
            let item = p.decl(bound);
            let owner = p.decl(p.scope_of(item.scope).owner?);
            let mut names = p.scope_of(scope).named(name);
            let imported = p.decl(names.next()?);
            names.next().is_none()
                && imported.kind == DeclKind::Using
                && imported.inner == Some(item.scope)
                && imported.at == item.at
                && item.kind == DeclKind::Enumerator
                && owner.kind == DeclKind::Enum
                && owner.scope == scope
                && p.scope_of(scope).parent == lambda.inner
                && owner.flags.has(Flags::ANONYMOUS)
                && !owner.flags.has(Flags::SCOPED)
                && item.at < part.at
                && mutable
        }
    };
    needs.then_some((part.at, name))
}

fn integer_local(typer: &Typer, local: &Decl) -> bool {
    let p = &typer.program;
    let head = typer.head_of(local);
    let constant = p.tokens.name(head) == Some(Symbol::CONST);
    let name = typer.token_of(local);
    local.flags == Flags::default()
        && name == head + 1 + u32::from(constant)
        && p.tokens.name(name - 1) == Some(Symbol::INT32)
        && p.tokens.is(name + 1, Op::Assign)
        && typer.number_at(name + 2).is_some()
        && p.tokens.is(name + 3, Op::Semicolon)
}

fn mutable_reference(typer: &Typer, local: &Decl) -> bool {
    let p = &typer.program;
    let Some(TypeNode::Reference(_, Binding::Lvalue)) = local.ty.map(|ty| p.node(ty)) else { return false };
    let Init::Value(init) = local.init else { return false };
    let ExprKind::Name { path, scope } = p.expr_kind(init) else { return false };
    if path.global || scope != local.scope || !matches!(p.path(path), [part] if part.args.is_none()) {
        return false;
    }
    let Found::Decl(id) = p.found(init, &typer.library) else { return false };
    let target = p.decl(id);
    let head = typer.head_of(local);
    local.flags == Flags::CONSTEXPR
        && p.tokens.name(head) == Some(Symbol::CONSTEXPR)
        && matches!(p.tokens.name(head + 1), Some(Symbol::INT32 | Symbol::AUTO))
        && typer.token_of(local) == head + 3
        && target.scope == Program::FILE
        && target.kind == DeclKind::Variable
        && target.at < local.at
        && p.scope_of(Program::FILE).named(target.name).eq([id])
        && integer_local(typer, target)
        && p.tokens.name(typer.head_of(target)) == Some(Symbol::INT32)
}

use super::{default_locals, default_owner, function, integer, local, numeric, ordinary, Operation, Site, Trigger};
use crate::base::{in_span, HashMap, HashSet, LocalCheck};
use crate::model::problem::{Callee, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode};
use crate::model::typer::{specialization, Init as How, Known, Typer};
use crate::model::types::{Number, Owner, TyKind};
use crate::model::words::{Op, Symbol};

fn parameter(p: &Program, class: &Decl) -> Option<DeclId> {
    let param = p.list(class.templates).next()?;
    let t = p.decl(param);
    (class.kind == DeclKind::Class
        && class.scope == Program::FILE
        && class.templates.len() == 1
        && class.arguments.is_none()
        && class.constraint.is_none()
        && class.flags == Flags::default()
        && t.kind == DeclKind::TypeParameter
        && t.templates.is_empty()
        && t.flags == Flags::default()
        && t.constraint.is_none()
        && t.ty.is_none())
    .then_some(param)
}

fn payload(typer: &Typer, primary: DeclId) -> Option<DeclId> {
    let p = &typer.program;
    let class = p.decl(primary);
    let param = parameter(p, class)?;
    let inner = p.scope_of(class.inner?);
    if !p.bases_of(primary).is_empty()
        || inner.unsure
        || !inner.opened.is_empty()
        || inner.named(Symbol::CONSTRUCTOR).next().is_some()
        || inner.named(Symbol::DESTRUCTOR).next().is_some()
    {
        return None;
    }
    inner.decls().find(|&id| {
        let field = p.decl(id);
        let Some(TypeNode::Named { path, scope }) = field.ty.map(|ty| p.node(ty)) else { return false };
        field.kind == DeclKind::Field
            && field.live == Live::WhenInstantiated
            && field.flags == Flags::default()
            && field.init == Init::None
            && inner.named(field.name).eq([id])
            && !path.global
            && matches!(p.path(path), [one] if one.name == p.decl(param).name && one.args.is_none())
            && p.find_path(path, scope, &typer.library) == Found::Decl(param)
    })
}

fn held(typer: &Typer, var: DeclId, holders: &mut HashMap<DeclId, Option<DeclId>>) -> Option<DeclId> {
    let p = &typer.program;
    let object = p.decl(var);
    let Known::Yes(ty) = typer.declared[var.0 as usize] else { return None };
    let TyKind::Class(Owner::Script(primary), args) = typer.types.kind(ty.id) else { return None };
    let [item] = typer.types.args(args)[..] else { return None };
    let TyKind::Class(Owner::Script(id), _) = typer.types.kind(item.id) else { return None };
    let selected = p.decl(id);
    let TypeNode::Named { path, scope } = p.node(object.ty?) else { return None };
    let [outer] = p.path(path) else { return None };
    let node = p.list(outer.args.filter(|list| list.len() == 1)?).next()?;
    let TypeNode::Named { path: nested, .. } = p.node(node) else { return None };
    let [inner] = p.path(nested) else { return None };
    let arg = p.list(inner.args.filter(|list| list.len() == 1)?).next()?;
    let given = p.list(selected.arguments.filter(|list| list.len() == 1)?).next()?;
    if path.global
        || nested.global
        || scope != object.scope
        || typer.is_open(ty)
        || outer.name != p.decl(primary).name
        || p.decl(primary).at >= outer.at
        || p.completed.contains_key(&primary)
        || p.completed.contains_key(&id)
        || p.find_path(path, scope, &typer.library) != Found::Decl(primary)
        || selected.scope != Program::FILE
        || selected.flags != Flags::SPECIALIZED
        || selected.name != inner.name
        || selected.at >= inner.at
        || numeric(p, arg)? != numeric(p, given)?
    {
        return None;
    }
    (*holders.entry(primary).or_insert_with(|| payload(typer, primary)))?;
    Some(id)
}

pub(in crate::model::typer) fn nested_defaults(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole
        || file.unsure
        || !file.opened.is_empty()
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || !typer.reports.iter().any(|r| matches!(r.problem, Problem::Count { callee: Callee::Script(_), .. }))
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some() && ordinary(p.decl(id)))
        || p.decls.iter().any(|d| d.kind == DeclKind::Import)
    {
        return;
    }
    let mut reached = HashMap::default();
    let mut holders = HashMap::default();
    let mut visit = |var| {
        let Some(owner) = held(typer, var, &mut holders) else { return };
        let at = p.decl(var).at;
        let first = reached.entry(owner).or_insert(at);
        *first = (*first).min(at);
    };
    default_locals(typer, &mut visit);
    for var in file.decls() {
        let d = p.decl(var);
        if d.kind == DeclKind::Variable
            && ordinary(d)
            && d.flags == Flags::default()
            && file.named(d.name).eq([var])
            && typer.uses_default_fields(d)
        {
            visit(var);
        }
    }
    if reached.is_empty() {
        return;
    }
    let mut calls = HashMap::default();
    for (k, field) in p.decls.iter().enumerate() {
        if field.kind != DeclKind::Field {
            continue;
        }
        let Init::Value(expr) = field.init else { continue };
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { continue };
        let Some(owner) = default_owner(typer, DeclId(k as u32)) else { continue };
        let Some(&object) = reached.get(&owner) else { continue };
        let Some(primary) = file.named(p.decl(owner).name).next() else { continue };
        if parameter(p, p.decl(primary)).is_none() || p.scope_of(field.scope).named(Symbol::DESTRUCTOR).next().is_some()
        {
            continue;
        }
        let Some(id) = function(typer, callee) else { continue };
        let at = typer.start(callee);
        if args.len() > p.decl(id).params.len() && p.list(args).all(|arg| integer(p, arg).is_some()) {
            calls.insert(at, (id, args.len(), p.decl(owner).at, object));
        }
    }
    for report in &mut typer.reports {
        let Problem::Count { callee: Callee::Script(id), given, most: Some(max), .. } = report.problem else {
            continue;
        };
        let Some(&(target, count, class, object)) = calls.get(&report.at) else { continue };
        if report.live == Live::Always
            && !report.in_instance
            && report.local.is_none()
            && id == target
            && given as usize == count
            && given > max
            && max as usize == p.decl(id).params.len()
        {
            report.local = Some(LocalCheck::NestedDefault { class, object, at: report.at });
            typer.statement_sites.insert((report.at, "arity"), object);
        }
    }
}

fn actual_capture(typer: &Typer, lambda: &Decl) -> Option<u32> {
    let p = &typer.program;
    let mut seen = HashSet::default();
    for item in p.list(lambda.inits) {
        let ExprKind::Capture { name: Some(name), value: None, .. } = p.expr_kind(item) else { return None };
        if !seen.insert(name) {
            let Found::Decl(id) = p.find(&[name], false, lambda.scope, lambda.at, &typer.library) else { return None };
            let captured = local(p, id)?;
            numeric(p, captured.ty?)?;
            return (captured.at < lambda.at && !typer.inactive_locals.contains(&id)).then_some(typer.start(item));
        }
    }
    None
}

fn returned(typer: &Typer, lambda: &Decl, list: List) -> Option<u32> {
    let p = &typer.program;
    let mut stmts = p.list(list).take(list.len().saturating_sub(1));
    let StmtKind::Return(Some(value)) = p.stmt_kind(p.list(list).last()?) else { return None };
    let at = typer.start(value);
    if in_span(typer.after_exits(), at as usize) {
        return None;
    }
    match p.expr_kind(value) {
        ExprKind::Braces { items, designated: false } if items.is_empty() => {
            let TypeNode::Named { path, .. } = p.node(lambda.ty?) else { return None };
            (matches!(p.path(path), [name] if name.name == Symbol::VOID)
                && stmts.all(|s| matches!(p.stmt_kind(s), StmtKind::Expr(_) | StmtKind::Local(_))))
            .then_some(at)
        }
        ExprKind::Literal(Literal::Number(_, Some(_))) if list.len() == 2 => {
            let StmtKind::If { first: None, test: Some(test), yes, no: None, constant: false } =
                p.stmt_kind(stmts.next()?)
            else {
                return None;
            };
            if !specialization::conditional_return(typer, lambda, test, yes) {
                return None;
            }
            let StmtKind::Return(Some(other)) = p.stmt_kind(yes) else { return None };
            let source = match p.expr_kind(other) {
                ExprKind::Name { .. } => {
                    let Found::Decl(id) = p.found(other, &typer.library) else { return None };
                    p.list::<DeclId>(lambda.params).any(|param| param == id)
                }
                ExprKind::Literal(Literal::Number(_, Some(_))) => true,
                _ => false,
            };
            (source && p.node(lambda.ty?) == TypeNode::Auto).then_some(at)
        }
        ExprKind::Lambda(id) if list.len() == 2 && p.node(lambda.ty?) == TypeNode::Auto => {
            let StmtKind::Local(vars) = p.stmt_kind(stmts.next()?) else { return None };
            let var = p.list(vars).next().filter(|_| vars.len() == 1)?;
            let source = local(p, var)?;
            numeric(p, source.ty?)?;
            let closure = p.decl(id);
            let capture = p.list(closure.inits).next().filter(|_| closure.inits.len() == 1)?;
            let ExprKind::Capture { name, by_reference: true, value: None } = p.expr_kind(capture) else { return None };
            let StmtKind::Block(body) = p.stmt_kind(closure.body?) else { return None };
            let StmtKind::Return(Some(read)) = p.stmt_kind(p.list(body).next()?) else { return None };
            (ordinary(closure)
                && closure.scope == source.scope
                && closure.params.is_empty()
                && name.is_none_or(|s| s == source.name)
                && p.found(read, &typer.library) == Found::Decl(var))
            .then_some(typer.start(capture))
        }
        _ => None,
    }
}

fn stored(typer: &Typer, stmt: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    let StmtKind::Local(vars) = p.stmt_kind(stmt) else { return None };
    let var = p.list(vars).next().filter(|_| vars.len() == 1)?;
    let d = local(p, var)?;
    let Init::Value(expr) = d.init else { return None };
    let ExprKind::Lambda(id) = p.expr_kind(expr) else { return None };
    let lambda = p.decl(id);
    if lambda.scope != d.scope
        || !ordinary(lambda)
        || lambda.flags.has(Flags::VARIADIC)
        || typer.inactive_locals.contains(&var)
        || in_span(typer.after_exits(), d.at as usize)
        || !typer.bodies.contains_key(&id)
    {
        return None;
    }
    if let Some(at) = actual_capture(typer, lambda) {
        return Some((at, Operation::Capture));
    }
    if p.node(d.ty?) != TypeNode::Auto
        || !p.list(lambda.params).all(|id| p.decl(id).ty.and_then(|ty| numeric(p, ty)).is_some())
    {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(lambda.body?) else { return None };
    let at = returned(typer, lambda, list)?;
    Some((at, Operation::NestedReturn { block: typer.visited_body(id, at)? }))
}

pub(super) fn operation(typer: &Typer, stmt: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    match p.stmt_kind(stmt) {
        StmtKind::Block(list) if list.len() == 1 => stored(typer, p.list(list).next()?),
        StmtKind::Local(_) => stored(typer, stmt),
        StmtKind::Return(Some(value)) => {
            let ExprKind::Lambda(id) = p.expr_kind(value) else { return None };
            let lambda = p.decl(id);
            let capture = p.list(lambda.inits).next().filter(|_| lambda.inits.len() == 1)?;
            let ExprKind::Capture { name: Some(name), by_reference: true, value: None } = p.expr_kind(capture) else {
                return None;
            };
            let Found::Decl(source) = p.find(&[name], false, lambda.scope, lambda.at, &typer.library) else {
                return None;
            };
            let d = p.decl(source);
            numeric(p, d.ty?)?;
            (d.scope == lambda.scope
                && d.kind == DeclKind::Variable
                && d.at < lambda.at
                && d.flags == Flags::STATIC
                && ordinary(d)
                && ordinary(lambda)
                && lambda.params.is_empty())
            .then_some((typer.start(value), Operation::Closure))
        }
        _ => None,
    }
}

pub(super) fn plain(typer: &Typer, stmt: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    match p.stmt_kind(stmt) {
        StmtKind::Assert(test) => {
            let ExprKind::Binary { op: Op::Equal, left, right } = p.expr_kind(test) else { return None };
            integer(p, right)?;
            if integer(p, left).is_none() {
                let Found::Decl(id) = p.found(left, &typer.library) else { return None };
                let source = local(p, id)?;
                numeric(p, source.ty?)?;
                if source.init != Init::None || source.at >= typer.start(left) {
                    return None;
                }
            }
            Some((typer.start(test), Operation::Assertion))
        }
        StmtKind::Local(vars) if vars.len() == 1 => {
            let d = local(p, p.list(vars).next()?)?;
            let Init::Value(expr) = d.init else { return None };
            let ExprKind::Conditional { test, yes, no } = p.expr_kind(expr) else { return None };
            let Found::Decl(id) = p.found(yes, &typer.library) else { return None };
            let source = local(p, id)?;
            let TyKind::Class(Owner::Script(owner), _) = typer.types.kind(typer.values[yes.0 as usize]?.ty.id) else {
                return None;
            };
            let class = p.decl(owner);
            let scope = p.scope_of(class.inner?);
            (p.node(d.ty?) == TypeNode::Auto
                && source.scope == d.scope
                && source.at < d.at
                && source.init == Init::None
                && matches!(p.expr_kind(test), ExprKind::Literal(Literal::Number(Number::Bool, _)))
                && integer(p, no)? > 0
                && ordinary(class)
                && class.flags == Flags::default()
                && class.scope == Program::FILE
                && p.scope_of(Program::FILE).named(class.name).eq([owner])
                && p.bases_of(owner).is_empty()
                && !scope.unsure
                && scope.opened.is_empty()
                && scope.named(Symbol::CONSTRUCTOR).next().is_none()
                && scope.named(Symbol::CONVERSION).next().is_none())
            .then_some((typer.start(yes), Operation::Choice))
        }
        _ => None,
    }
}

pub(super) fn instantiations(typer: &Typer, sites: &mut HashMap<u32, Site>) {
    if !typer.reports.iter().any(|r| matches!(r.problem, Problem::Convert { how: How::Return, .. })) {
        return;
    }
    let p = &typer.program;
    let t = &p.tokens;
    let file = p.scope_of(Program::FILE);
    let mut requests = HashMap::default();
    for k in 0..t.len().saturating_sub(6) {
        if t.name(k) != Some(Symbol::TEMPLATE)
            || !matches!(t.name(k + 1), Some(Symbol::STRUCT | Symbol::CLASS))
            || !t.is(k + 3, Op::Less)
            || !t.is(k + 5, Op::Greater)
            || !t.is(k + 6, Op::Semicolon)
            || k > 0 && !t.is(k - 1, Op::Semicolon) && !t.is(k - 1, Op::CloseBrace)
        {
            continue;
        }
        if let (Some(name), Some(arg)) = (t.name(k + 2), t.name(k + 4)) {
            requests.insert((name, arg), t.get(k).at);
        }
    }
    if requests.is_empty() {
        return;
    }
    for class in file.decls() {
        let d = p.decl(class);
        let Some(args) = d.arguments.filter(|args| args.len() == 1) else { continue };
        let Some(inner) = d.inner else { continue };
        let Some(arg) = p.list(args).next() else { continue };
        let TypeNode::Named { path, .. } = p.node(arg) else { continue };
        let [part] = p.path(path) else { continue };
        let Some(&at) = requests.get(&(d.name, part.name)) else { continue };
        let scope = p.scope_of(inner);
        let mut family = file.named(d.name);
        let Some(primary) = family.next() else { continue };
        let first = p.decl(primary);
        if d.kind != DeclKind::Class
            || d.live != Live::Always
            || d.flags != Flags::SPECIALIZED
            || !d.templates.is_empty()
            || d.constraint.is_some()
            || d.at >= at
            || first.at >= d.at
            || !family.eq([class])
            || parameter(p, first).is_none()
            || numeric(p, arg).is_none()
            || scope.unsure
            || !scope.opened.is_empty()
            || !p.bases_of(class).is_empty()
        {
            continue;
        }
        for id in scope.decls() {
            let method = p.decl(id);
            if method.kind != DeclKind::Function
                || method.flags != Flags::default()
                || !ordinary(method)
                || !method.params.is_empty()
                || !scope.named(method.name).eq([id])
                || !typer.bodies.contains_key(&id)
                || method.ty.and_then(|ty| numeric(p, ty)).is_none_or(|n| n == Number::Bool)
            {
                continue;
            }
            let Some(StmtKind::Block(list)) = method.body.map(|body| p.stmt_kind(body)) else { continue };
            let Some(StmtKind::Return(Some(value))) = p.list(list).next().map(|s| p.stmt_kind(s)) else { continue };
            let Some(open) = method.tokens.and_then(|(_, close)| t.partner(close)) else { continue };
            if matches!(p.expr_kind(value), ExprKind::Literal(Literal::Text { .. })) {
                sites.insert(
                    typer.start(value),
                    Site {
                        body: t.get(open).at,
                        trigger: Trigger::Instantiation { at },
                        operation: Operation::TextReturn,
                    },
                );
            }
        }
    }
}

pub(in crate::model::typer) fn selected_method(typer: &mut Typer, expr: ExprId, callee: ExprId, id: DeclId) {
    let p = &typer.program;
    let f = p.decl(id);
    let scope = p.scope_of(f.scope);
    let Some(owner) = scope.owner else { return };
    let class = p.decl(owner);
    if class.flags != Flags::SPECIALIZED
        || class.scope != Program::FILE
        || !class.templates.is_empty()
        || class.live != Live::Always
        || class.constraint.is_some()
        || class.inner != Some(f.scope)
        || !p.bases_of(owner).is_empty()
        || scope.unsure
        || !scope.opened.is_empty()
        || !ordinary(f)
        || f.kind != DeclKind::Function
        || f.flags != Flags::default()
        || f.access != Access::Public
        || f.body.is_none()
        || !scope.named(f.name).eq([id])
        || typer.context.after_exit
        || !typer.context.in_body_prefix
        || typer.instances.querying
        || typer.asked != 0
    {
        return;
    }
    let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return };
    let [part] = p.path(path) else { return };
    let Some(body) = typer.context.function.and_then(|caller| p.decl(caller).body) else { return };
    let Found::Decl(var) = p.found(base, &typer.library) else { return };
    let Some(source) = local(p, var) else { return };
    let Known::Yes(ty) = typer.declared[var.0 as usize] else { return };
    if source.init == Init::None
        && class.at < source.at
        && source.at < part.at
        && part.args.is_none()
        && f.name == part.name
        && typer.checked_call(base)
        && !typer.inactive_locals.contains(&var)
        && !typer.is_open(ty)
        && !typer.context.behind_return
        && matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Script(class), _) if class == owner)
        && matches!(typer.direct_statement(body, source.at), Some(StmtKind::Local(_)))
        && typer.direct_statement(body, part.at) == Some(StmtKind::Expr(expr))
    {
        typer.instances.full_methods.entry(id).or_insert(part.at);
    }
}

pub(super) fn method_operation(typer: &Typer, method: &Decl, stmt: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    if let StmtKind::Return(Some(value)) = p.stmt_kind(stmt) {
        let ExprKind::Unary { op: Op::Amp, value: base, postfix: false } = p.expr_kind(value) else { return None };
        let Found::Decl(id) = p.found(base, &typer.library) else { return None };
        let d = local(p, id)?;
        let Known::Yes(ty) = typer.declared[id.0 as usize] else { return None };
        let TyKind::Class(Owner::Script(class), _) = typer.types.kind(ty.id) else { return None };
        let TypeNode::Pointer(result) = p.node(method.ty?) else { return None };
        let TypeNode::Named { path, scope } = p.node(result) else { return None };
        return (d.init == Init::None
            && d.at < typer.start(base)
            && p.scope_of(d.scope).parent == method.inner
            && p.find_path(path, scope, &typer.library) == Found::Decl(class)
            && ordinary(p.decl(class))
            && p.decl(class).scope == Program::FILE
            && p.bases_of(class).is_empty())
        .then_some((typer.start(value), Operation::LocalAddress));
    }
    plain(typer, stmt).filter(|(_, operation)| matches!(operation, Operation::Choice))
}

use super::{classes, code, copies, method, templates};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::problem::{Kind, Problem, Report};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Literal, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Typer, ARRAYS, DELETED, DELETED_OVERLOAD, FUNCTION_TARGET, NO_COPY, NO_GETTER};
use crate::model::types::TyKind;
use crate::model::words::{Op, Symbol};

/// The compiler refuses these mistakes in the default of a field only when a constructor or an object uses it.
pub(super) fn drop_unused(typer: &mut Typer) {
    if !typer.reports.iter().any(|report| is_late(typer, report)) {
        return;
    }
    let (used, operands) = classes_in_use(typer);
    let is_default = |decl: &&Decl| {
        decl.kind == DeclKind::Field
            && !decl.flags.has(Flags::STATIC)
            && decl.init != Init::None
            && (!used.contains(&decl.scope) || !operands.contains(&decl.scope))
    };
    let defaults: Vec<_> =
        typer.program.decls.iter().filter(is_default).map(|decl| (typer.reach(decl), decl.scope)).collect();
    let bodies = typer.program.decls.iter().filter(|decl| decl.kind == DeclKind::Lambda).filter_map(|decl| decl.body);
    let bodies: Vec<_> = bodies.map(|body| typer.program.stmts[body.0 as usize].1).collect();
    let mut reports = std::mem::take(&mut typer.reports);
    reports.retain(|report| {
        let active = if typer.late_operands.get(&report.at) == Some(&report.problem) { &operands } else { &used };
        !is_late(typer, report)
            || !defaults
                .iter()
                .any(|&((start, end), scope)| start <= report.at && report.at < end && !active.contains(&scope))
            || bodies.iter().any(|body| body.start <= report.at && report.at < body.end)
    });
    typer.reports = reports;
}

fn is_late(typer: &Typer, report: &Report) -> bool {
    if typer.late_operands.get(&report.at) == Some(&report.problem) {
        return true;
    }
    match report.problem {
        Problem::NoDefault { .. } => true,
        Problem::Operand { op: Op::Equal | Op::NotEqual, left, right: Some(right) } => {
            [left, right].iter().all(|ty| matches!(typer.types.kind(ty.id), TyKind::Class(..)))
        }
        Problem::Other { kind, .. } => {
            let late = [&copies::COPIED, &copies::FILLED, &code::DELETED_CALLED, &DELETED, &DELETED_OVERLOAD, &NO_COPY];
            late.contains(&kind) || kind.rule != "undeclared" && is_made_in_place(typer, report.at)
        }
        _ => is_made_in_place(typer, report.at),
    }
}

/// `std::make_unique<T>(...)` hands its arguments on, and is itself compiled later.
fn is_made_in_place(typer: &Typer, at: u32) -> bool {
    let tokens = &typer.program.tokens;
    let at = tokens.at_offset(at);
    let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| tokens.is(k, op));
    let makes =
        |k: &u32| tokens.name(*k).is_some_and(|name| matches!(tokens.names.text(name), "make_unique" | "make_shared"));
    let mut calls = (0..at).rev().take_while(|&k| !ends(k)).filter(makes);
    calls.any(|k| {
        let open = (k..at).find(|&k| tokens.is(k, Op::OpenParen) && tokens.is(k - 1, Op::Greater));
        open.and_then(|open| tokens.partner(open)).is_some_and(|close| at < close)
    })
}

fn classes_in_use(typer: &mut Typer) -> (HashSet<ScopeId>, HashSet<ScopeId>) {
    let builds =
        |decl: &&Decl| decl.kind == DeclKind::Constructor && (decl.body.is_some() || decl.flags.has(Flags::DEFAULTED));
    let mut used: HashSet<ScopeId> = typer.program.decls.iter().filter(builds).map(|decl| decl.scope).collect();
    let mut operands = used.clone();
    let mut open = Vec::new();
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let is_object = decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && decl.templates.is_empty()
            && !decl.flags.has(Flags::EXTERN);
        if !is_object {
            continue;
        }
        let (usual, late) = reached(typer, id);
        if usual || late {
            open.extend(class_made_empty(typer, id).map(|scope| (scope, usual, late)));
        }
    }
    while let Some((scope, usual, late)) = open.pop() {
        let usual = usual && used.insert(scope);
        let late = late && operands.insert(scope);
        if !usual && !late {
            continue;
        }
        let members: Vec<DeclId> = typer.program.scope_of(scope).decls().collect();
        if members.iter().any(|&id| typer.program.decl(id).kind == DeclKind::Constructor) {
            continue;
        }
        for id in members {
            let decl = typer.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) {
                open.extend(class_made_empty(typer, id).map(|scope| (scope, usual, late)));
            }
        }
    }
    (used, operands)
}

/// `S s{3};` can replace the default in question.
fn class_made_empty(typer: &mut Typer, object: DeclId) -> Option<ScopeId> {
    let ty = typer.declared(object);
    let class = typer.plain_class(ty)?;
    let is_empty = match typer.program.decl(object).init {
        Init::None => true,
        Init::Value(value) | Init::Braces(value) => match typer.program.expr_kind(value) {
            ExprKind::Braces { items, .. } => items.is_empty(),
            ExprKind::Construct { args, .. } => args.is_empty() && typer.quiet(value).ty.id == ty.id,
            _ => false,
        },
        _ => false,
    };
    typer.program.decl(class).inner.filter(|_| is_empty)
}

/// Behind a `return` the compiler looks at little.
fn reached(typer: &Typer, id: DeclId) -> (bool, bool) {
    let object = typer.program.decl(id);
    let live = !typer.inactive_locals.contains(&id);
    if typer.program.scope_of(object.scope).kind != ScopeKind::Block {
        return (true, live);
    }
    let owner = std::iter::successors(Some(object.scope), |&scope| typer.program.scope_of(scope).parent)
        .find_map(|scope| typer.program.scope_of(scope).owner)
        .map(|owner| typer.program.decl(owner));
    let Some(owner) = owner.filter(|decl| decl.kind == DeclKind::Function) else {
        return (false, false);
    };
    let leaves = [Symbol::RETURN, Symbol::THROW, Symbol::BREAK, Symbol::CONTINUE, Symbol::GOTO, Symbol::DEFER];
    let tokens = &typer.program.tokens;
    let exit = (typer.token_of(owner)..typer.token_of(object))
        .find(|&k| tokens.name(k).is_some_and(|word| leaves.contains(&word)));
    let Some(first) = exit else { return (true, live) };
    let guarded = live && !typer.late_operands.is_empty() && typer.local_guards.get(&id) == Some(&tokens.get(first).at);
    (false, guarded)
}

impl Typer {
    fn reach(&self, field: &Decl) -> (u32, u32) {
        let end = match field.init {
            Init::Value(value) | Init::Braces(value) => self.program.expr_span(value).end,
            _ => field.at,
        };
        (field.at, end + 1)
    }

    pub(crate) fn field_result(&self, lambda: DeclId, stmt: StmtId) -> Option<u32> {
        let p = &self.program;
        let StmtKind::Local(list) = p.stmt_kind(stmt) else { return None };
        let decl = self.field_variable(lambda, p.decl(p.list(list).next()?).at)?;
        let Init::Value(value) = decl.init else { return None };
        let ExprKind::Lambda(id) = p.expr_kind(value) else { return None };
        let closure = p.decl(id);
        method::number(p, closure.ty?)?;
        let StmtKind::Block(stmts) = p.stmt_kind(closure.body?) else { return None };
        let update = |stmt| {
            let StmtKind::Expr(expr) = p.stmt_kind(stmt) else { return false };
            matches!(p.expr_kind(expr), ExprKind::Unary { op: Op::Increment | Op::Decrement, .. })
        };
        (p.node(decl.ty?) == TypeNode::Auto
            && closure.live == Live::Always
            && closure.inits.is_empty()
            && closure.templates.is_empty()
            && closure.constraint.is_none()
            && self.bodies.contains_key(&id)
            && p.list(closure.params).all(|param| p.decl(param).ty.and_then(|ty| method::number(p, ty)).is_some())
            && p.list(stmts).all(update))
        .then_some(closure.at)
    }
}

fn nested(typer: &Typer, lambda: DeclId, expr: ExprId) -> Option<(u32, u32, &'static Kind)> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
    let ExprKind::Lambda(id) = p.expr_kind(callee) else { return None };
    let inner = p.decl(id);
    if !args.is_empty() || !inner.params.is_empty() || inner.inits.len() != 1 {
        return None;
    }
    let capture = p.list(inner.inits).next()?;
    if !matches!(p.expr_kind(capture), ExprKind::Capture { name: None, by_reference: true, value: None }) {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(inner.body?) else { return None };
    let stmt = p.list(list).next()?;
    let source = |value| {
        let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
        let Found::Decl(id) = p.found(value, &typer.library) else { return None };
        let decl = p.decl(id);
        let local = typer.field_variable(lambda, decl.at)?;
        (decl.at < inner.at && decl.at == local.at && !path.global && p.path(path).len() == 1).then_some(local)
    };
    let (at, expected) = match p.stmt_kind(stmt) {
        StmtKind::Expr(value) => {
            let ExprKind::Assign { op: Op::Assign, target, value: right } = p.expr_kind(value) else { return None };
            if !matches!(p.expr_kind(target), ExprKind::Name { .. })
                || !matches!(p.expr_kind(right), ExprKind::Name { .. })
            {
                return None;
            }
            let kind = if let Some(local) = source(target) {
                let TypeNode::Array(ty, Some(_)) = p.node(local.ty?) else { return None };
                method::number(p, ty)?;
                let TypeNode::Array(ty, Some(_)) = p.node(source(right)?.ty?) else { return None };
                method::number(p, ty)?;
                &ARRAYS
            } else {
                typer.single_function(target)?;
                typer.single_function(right)?;
                &FUNCTION_TARGET
            };
            (typer.start(value), kind)
        }
        StmtKind::Local(locals) if locals.len() == 1 => {
            let decl = p.decl(p.list(locals).next()?);
            if decl.kind != DeclKind::Variable
                || decl.live != Live::Always
                || p.scope_of(decl.scope).unsure
                || decl.flags != Flags::default()
            {
                return None;
            }
            match decl.init {
                Init::None => {
                    let (at, matches) = method::argument(typer, p.node(decl.ty?))?;
                    matches(&templates::VALUE_WHOLE).then_some((at, &templates::VALUE_WHOLE))?
                }
                Init::Value(value) => {
                    let ExprKind::Member { base, path, arrow: false } = p.expr_kind(value) else { return None };
                    let [part] = p.path(path) else { return None };
                    method::number(p, decl.ty?)?;
                    let TypeNode::Named { path, scope } = p.node(source(base)?.ty?) else { return None };
                    let Found::Decl(owner) = p.find_path(path, scope, &typer.library) else { return None };
                    (typer.is_plain_class(owner)
                        && p.decl(owner).scope == Program::FILE
                        && p.bases_of(owner).is_empty())
                    .then_some((part.at, &NO_GETTER))?
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    Some((at, typer.visited_body(id, at)?, expected))
}

fn deferred_base(typer: &Typer, inner: StmtId) -> Option<(u32, u32, &'static Kind)> {
    let p = &typer.program;
    let StmtKind::Block(list) = p.stmt_kind(inner) else { return None };
    let StmtKind::Local(locals) = p.stmt_kind(p.list(list).next()?) else { return None };
    let decl = p.decl(p.list(locals).next()?);
    if locals.len() != 1
        || decl.kind != DeclKind::Variable
        || decl.live != Live::Always
        || decl.flags != Flags::default()
        || p.scope_of(decl.scope).unsure
    {
        return None;
    }
    let Init::Braces(expr) = decl.init else { return None };
    let ExprKind::Braces { items, designated: false } = p.expr_kind(expr) else { return None };
    let first = p.list(items).next()?;
    matches!(p.expr_kind(first), ExprKind::Literal(Literal::Number(_, Some(_)))).then_some((
        typer.start(first),
        p.stmts[inner.0 as usize].1.start,
        &classes::EMPTY_BASE,
    ))
}

pub(super) fn operations(typer: &mut Typer) {
    let p = &typer.program;
    let supported = [&ARRAYS, &FUNCTION_TARGET, &NO_GETTER, &templates::VALUE_WHOLE, &classes::EMPTY_BASE];
    if p.extent != Extent::Whole
        || !p.unread.is_empty()
        || !p.stuck.is_empty()
        || !typer.reports.iter().any(|r| matches!(r.problem, Problem::Other { kind, .. } if supported.contains(&kind)))
    {
        return;
    }
    let mut sites = HashMap::default();
    for &id in typer.bodies.keys() {
        let lambda = p.decl(id);
        if lambda.kind != DeclKind::Lambda || p.scope_of(lambda.scope).kind != ScopeKind::Class {
            continue;
        }
        let Some(body) = lambda.body else { continue };
        let StmtKind::Block(list) = p.stmt_kind(body) else { continue };
        let body = p.stmts[body.0 as usize].1.start;
        for stmt in p.list(list) {
            let kind = p.stmt_kind(stmt);
            let site = match kind {
                StmtKind::Expr(value) => nested(typer, id, value),
                StmtKind::Defer(inner) => deferred_base(typer, inner),
                StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque | StmtKind::Quiet => break,
                _ => None,
            };
            let Some((at, block, expected)) = site else { continue };
            if typer.field_statement(id, at) == Some(kind) {
                let proof = if matches!(kind, StmtKind::Defer(_)) {
                    LocalCheck::DeferredField { body, block }
                } else {
                    LocalCheck::NestedField { body, block }
                };
                sites.insert(at, (expected, proof));
            }
        }
    }
    if sites.is_empty() {
        return;
    }
    for report in &mut typer.reports {
        let Some(&(expected, proof)) = sites.get(&report.at) else { continue };
        if report.live == Live::Always
            && report.local.is_none()
            && !report.in_instance
            && matches!(report.problem, Problem::Other { kind, .. } if kind == expected)
        {
            report.local = Some(proof);
        }
    }
}

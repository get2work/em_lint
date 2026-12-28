use super::{code, copies};
use crate::base::HashSet;
use crate::model::problem::{Problem, Report};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Init, Live, ScopeId, ScopeKind};
use crate::model::syntax::ExprKind;
use crate::model::typer::{Typer, DELETED, DELETED_OVERLOAD, NO_COPY};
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
}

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
    let used = classes_in_use(typer);
    let is_default = |decl: &&Decl| {
        decl.kind == DeclKind::Field
            && !decl.flags.has(Flags::STATIC)
            && decl.init != Init::None
            && !used.contains(&decl.scope)
    };
    let defaults: Vec<(u32, u32)> =
        typer.program.decls.iter().filter(is_default).map(|decl| typer.reach(decl)).collect();
    let bodies = typer.program.decls.iter().filter(|decl| decl.kind == DeclKind::Lambda).filter_map(|decl| decl.body);
    let bodies: Vec<_> = bodies.map(|body| typer.program.stmts[body.0 as usize].1).collect();
    let mut reports = std::mem::take(&mut typer.reports);
    reports.retain(|report| {
        !is_late(typer, report)
            || !defaults.iter().any(|&(start, end)| start <= report.at && report.at < end)
            || bodies.iter().any(|body| body.start <= report.at && report.at < body.end)
    });
    typer.reports = reports;
}

fn is_late(typer: &Typer, report: &Report) -> bool {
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

fn classes_in_use(typer: &mut Typer) -> HashSet<ScopeId> {
    let builds =
        |decl: &&Decl| decl.kind == DeclKind::Constructor && (decl.body.is_some() || decl.flags.has(Flags::DEFAULTED));
    let mut used: HashSet<ScopeId> = typer.program.decls.iter().filter(builds).map(|decl| decl.scope).collect();
    let mut open = Vec::new();
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let is_object = decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && decl.templates.is_empty()
            && !decl.flags.has(Flags::EXTERN);
        if is_object && is_reached(typer, &decl) {
            open.extend(class_made_empty(typer, id));
        }
    }
    while let Some(scope) = open.pop() {
        if !used.insert(scope) {
            continue;
        }
        let members: Vec<DeclId> = typer.program.scope_of(scope).decls().collect();
        if members.iter().any(|&id| typer.program.decl(id).kind == DeclKind::Constructor) {
            continue;
        }
        for id in members {
            let decl = typer.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) {
                open.extend(class_made_empty(typer, id));
            }
        }
    }
    used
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
fn is_reached(typer: &Typer, object: &Decl) -> bool {
    if typer.program.scope_of(object.scope).kind != ScopeKind::Block {
        return true;
    }
    let owner = std::iter::successors(Some(object.scope), |&scope| typer.program.scope_of(scope).parent)
        .find_map(|scope| typer.program.scope_of(scope).owner);
    let Some(owner) = owner.map(|owner| typer.program.decl(owner)) else { return false };
    let leaves = [Symbol::RETURN, Symbol::THROW, Symbol::BREAK, Symbol::CONTINUE, Symbol::GOTO, Symbol::DEFER];
    owner.kind == DeclKind::Function
        && !(typer.token_of(owner)..typer.token_of(object))
            .any(|k| typer.program.tokens.name(k).is_some_and(|word| leaves.contains(&word)))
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

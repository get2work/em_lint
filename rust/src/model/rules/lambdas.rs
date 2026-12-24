use super::{kinds, lifetime, DECLARATION};
use crate::model::program::{DeclId, DeclKind, Flags, Found, Init, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, TypeNode};
use crate::model::typer::{Place, Typer};
use crate::model::types::TyKind;
use crate::model::words::{Op, Symbol};

kinds! {
    TWICE "scope", "`{name}` is captured twice";
    OWN_NAME DECLARATION, "this crashes the compiler: `{name}` is used inside its own `auto` initializer; use a named function";
    REPEATS "scope", "`{name}` is already captured by the `=` before it";
    REPEATS_REFERENCE "scope", "`{name}` is already captured by the `&` before it";
    ALL_LATER "scope", "`=` or `&` for all names must be the first capture";
    STATIC_CAPTURED "scope", "`{name}` is static and needs no capture; the compiler refuses it here";
    PARAMETER "scope", "`{name}` is captured, so no parameter can have this name";
    VALUE_BY_REFERENCE "scope", "`{name}` cannot be a reference to a value; capture it by copy";
}

/// Seen twice: the compiler crashes on `auto f = [&](int64 n) { return n > 0 ? f(n - 1) : 0; };`.
pub(super) fn own_name(typer: &mut Typer, variable: DeclId) {
    let decl = *typer.program.decl(variable);
    let Init::Value(value) = decl.init else { return };
    let ExprKind::Lambda(id) = typer.program.expr_kind(value) else { return };
    let lambda = *typer.program.decl(id);
    let captures: Vec<ExprId> = typer.program.list(lambda.inits).collect();
    let all = matches!(captures[..], [one] if typer.program.expr_kind(one)
        == ExprKind::Capture { name: None, by_reference: true, value: None });
    let deduced = lambda.ty.is_none_or(|ty| typer.program.node(ty) == TypeNode::Auto);
    let Some(body) = lambda.body.filter(|_| all && deduced && lambda.templates.is_empty()) else { return };
    let mut returns = Vec::new();
    lifetime::collect(typer, body, &mut returns);
    for k in 0..typer.program.exprs.len() {
        let (ExprKind::Call { callee, .. }, span) = typer.program.exprs[k] else { continue };
        let returned = returns.iter().any(|&value| {
            let around = typer.program.expr_span(value);
            around.start <= span.start && span.end <= around.end
        });
        let ExprKind::Name { scope, .. } = typer.program.expr_kind(callee) else { continue };
        let own = returned && typer.program.found(callee, &typer.library) == Found::Decl(variable);
        if own && functions_between(typer, scope, decl.scope) == 1 {
            typer.refuse_name(typer.start(callee), &OWN_NAME, decl.name);
            return;
        }
    }
}

fn functions_between(typer: &Typer, from: ScopeId, to: ScopeId) -> usize {
    let mut count = 0;
    let mut next = Some(from);
    while let Some(scope) = next.filter(|&scope| scope != to) {
        let here = typer.program.scope_of(scope);
        count += usize::from(here.kind == ScopeKind::Function);
        next = here.parent;
    }
    count
}

pub(super) fn check(typer: &mut Typer) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.kind != DeclKind::Lambda || decl.live != Live::Always {
            continue;
        }
        let captures: Vec<ExprId> = typer.program.list(decl.inits).collect();
        let mut own: Vec<Symbol> = Vec::new();
        let mut all_by_copy = None;
        for (k, &capture) in captures.iter().enumerate() {
            let ExprKind::Capture { name, by_reference, value } = typer.program.expr_kind(capture) else { break };
            let at = typer.start(capture);
            let Some(name) = name else {
                if k > 0 {
                    typer.refuse_name(at, &ALL_LATER, Symbol::NONE);
                    break;
                }
                all_by_copy = Some(!by_reference);
                continue;
            };
            if name == Symbol::THIS {
                continue;
            }
            if own.contains(&name) && value.is_none() {
                typer.refuse_name(at, &TWICE, name);
                break;
            }
            if all_by_copy == Some(!by_reference) && value.is_none() {
                typer.refuse_name(at, if by_reference { &REPEATS_REFERENCE } else { &REPEATS }, name);
                break;
            }
            if value.is_none() {
                if let Found::Decl(id) = typer.program.find(&[name], false, decl.scope, at, &typer.library) {
                    let captured = typer.program.decl(id);
                    let kind = typer.program.scope_of(captured.scope).kind;
                    let of_block = kind == ScopeKind::Block && captured.flags.has(Flags::STATIC);
                    let global = by_reference && kind == ScopeKind::File && captured.kind == DeclKind::Variable;
                    if of_block || global {
                        typer.refuse_name(at, &STATIC_CAPTURED, name);
                        break;
                    }
                }
            }
            let literal = value.is_some_and(|value| match typer.program.expr_kind(value) {
                ExprKind::Literal(_) | ExprKind::Construct { .. } => true,
                ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash, .. } => {
                    let ty = typer.quiet(value).ty;
                    matches!(typer.types.kind(ty.id), TyKind::Number(_))
                }
                ExprKind::Call { .. } => {
                    let value = typer.quiet(value);
                    value.place == Place::Temporary && matches!(typer.types.kind(value.ty.id), TyKind::Number(_))
                }
                _ => false,
            });
            if by_reference && literal && !typer.reported_in(at, typer.program.expr_span(capture).end) {
                typer.refuse_name(at, &VALUE_BY_REFERENCE, name);
                break;
            }
            if value.is_none() {
                own.push(name);
            }
        }
        for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
            let param = typer.program.decl(param);
            if own.contains(&param.name) {
                typer.refuse_name(param.at, &PARAMETER, param.name);
                break;
            }
        }
    }
}

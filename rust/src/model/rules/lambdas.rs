use super::{kinds, lifetime, DECLARATION};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Part, Span, TypeNode, TypeNodeId};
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
    LOST "scope", "`{name}` is not found: a lambda with an `auto` parameter loses what it captures in a template method of another class; write the type of the parameter";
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

pub(super) fn handed_over(typer: &mut Typer, callee: ExprId, args: List) {
    let (ExprKind::Member { path, .. } | ExprKind::Name { path, .. }) = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let is_generic = |&(_, id): &(usize, DeclId)| {
        let lambda = typer.program.decl(id);
        let mut params = typer.program.list::<DeclId>(lambda.params).map(|id| typer.program.decl(id).ty);
        lambda.templates.is_empty() && params.any(|ty| ty.is_some_and(|ty| is_auto(typer, ty)))
    };
    let lambdas = args.iter().enumerate().filter_map(|(k, &arg)| match typer.program.expr_kind(arg) {
        ExprKind::Lambda(id) => Some((k, id)),
        _ => None,
    });
    let lambdas: Vec<(usize, DeclId)> = lambdas.filter(is_generic).collect();
    if lambdas.is_empty() || part.args.is_some() {
        return;
    }
    let Some((class, method)) = called_method(typer, callee, part.name) else { return };
    for (k, id) in lambdas {
        let lambda = *typer.program.decl(id);
        let is_own = scopes_around(typer, lambda.scope).any(|scope| typer.program.scope_of(scope).owner == Some(class));
        if is_own || !calls_its_parameter(typer, method, k) {
            continue;
        }
        if let Some(name) = lost_name(typer, &lambda) {
            return typer.refuse_name(typer.start(args[k]), &LOST, name);
        }
    }
}

fn called_method(typer: &mut Typer, callee: ExprId, name: Symbol) -> Option<(DeclId, DeclId)> {
    let ExprKind::Member { base, arrow, .. } = typer.program.expr_kind(callee) else {
        let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return None };
        let [method] = list[..] else { return None };
        let class = typer.program.scope_of(typer.program.decl(method).scope).owner?;
        return typer.is_plain_class(class).then_some((class, method));
    };
    let object = typer.quiet(base).ty;
    let mut object = typer.types.referred(object).0;
    if arrow {
        let TyKind::Pointer(to) = typer.types.kind(object.id) else { return None };
        object = to;
    }
    let class = typer.plain_class(object).filter(|&class| typer.is_plain_class(class))?;
    let found = |class: DeclId| match typer.members_named(class, name)[..] {
        [method] => Some((class, method)),
        _ => None,
    };
    if !typer.members_named(class, name).is_empty() {
        return found(class);
    }
    let [base] = typer.program.bases_of(class) else { return None };
    let TypeNode::Named { path, scope } = typer.program.node(base.ty) else { return None };
    match typer.program.find_path(path, scope, &typer.library) {
        Found::Decl(base) if typer.is_plain_class(base) => found(base),
        _ => None,
    }
}

fn is_auto(typer: &Typer, ty: TypeNodeId) -> bool {
    match typer.program.node(ty) {
        TypeNode::Auto => true,
        TypeNode::Const(inner) | TypeNode::Reference(inner, _) => is_auto(typer, inner),
        _ => false,
    }
}

fn scopes_around(typer: &Typer, scope: ScopeId) -> impl Iterator<Item = ScopeId> + '_ {
    std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent)
}

fn calls_its_parameter(typer: &Typer, method: DeclId, k: usize) -> bool {
    let method = typer.program.decl(method);
    let Some(body) = method.body.filter(|_| method.kind == DeclKind::Function) else { return false };
    let Some(param) = typer.program.list::<DeclId>(method.params).nth(k) else { return false };
    let mut ty = typer.program.decl(param).ty;
    while let Some(TypeNode::Const(inner) | TypeNode::Reference(inner, _)) = ty.map(|ty| typer.program.node(ty)) {
        ty = Some(inner);
    }
    let Some(TypeNode::Named { path, .. }) = ty.map(|ty| typer.program.node(ty)) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    let mut own = typer.program.list::<DeclId>(method.templates).map(|id| typer.program.decl(id));
    let is_deduced = own.any(|own| own.kind == DeclKind::TypeParameter && own.name == part.name);
    let body = typer.program.stmts[body.0 as usize].1;
    is_deduced
        && typer.exprs_within(body).any(|(kind, _)| match kind {
            ExprKind::Call { callee, .. } => {
                matches!(typer.program.expr_kind(callee), ExprKind::Name { .. })
                    && typer.program.found(callee, &typer.library) == Found::Decl(param)
            }
            _ => false,
        })
}

/// Seen for names the lambda itself uses, not one inside of it, and for fields that are numbers.
fn lost_name(typer: &mut Typer, lambda: &Decl) -> Option<Symbol> {
    let body = typer.program.stmts[lambda.body?.0 as usize].1;
    let mut all = false;
    let mut named = Vec::new();
    for capture in typer.program.list::<ExprId>(lambda.inits) {
        match typer.program.expr_kind(capture) {
            ExprKind::Capture { name: None, value: None, .. } => all = true,
            ExprKind::Capture { name: Some(name), value: None, .. } => named.push(name),
            _ => return None,
        }
    }
    let used = |(kind, _): (ExprKind, Span)| match kind {
        ExprKind::Name { path, scope } => {
            let &[part] = typer.program.path(path) else { return None };
            let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) else { return None };
            Some((id, part, scope))
        }
        _ => None,
    };
    let used: Vec<(DeclId, Part, ScopeId)> = typer.exprs_within(body).filter_map(used).collect();
    for (id, part, scope) in used {
        let decl = *typer.program.decl(id);
        let is_captured = match decl.kind {
            DeclKind::Variable | DeclKind::Parameter => all || named.contains(&decl.name),
            DeclKind::Field => all || named.contains(&Symbol::THIS),
            _ => false,
        };
        let is_direct = functions_between(typer, scope, decl.scope) == if decl.kind == DeclKind::Field { 2 } else { 1 };
        let is_field = decl.kind == DeclKind::Field;
        let is_own = lambda.at <= decl.at && decl.at < body.end;
        let ty = typer.declared(id);
        let is_asked = !is_field || matches!(typer.types.kind(ty.id), TyKind::Number(_));
        let is_kept = is_field && decl.flags.has(Flags::STATIC)
            || matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        if !is_own
            && is_captured
            && is_direct
            && is_asked
            && !is_kept
            && !lifetime::is_unevaluated(typer, body.start, part.at)
        {
            return Some(decl.name);
        }
    }
    None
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

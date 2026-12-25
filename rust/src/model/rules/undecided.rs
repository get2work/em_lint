use super::{kinds, named};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List};
use crate::model::typer::Typer;

kinds! {
    UNDECIDED "call-type", "`{name}` cannot be called: the compiler does not check `{name2}.` in a `requires` without parameters; write `requires(T {name2}) { ... }`";
}

/// `template<typename T> int64 f(T a) requires requires { a.size(); }` compiles until it is called.
pub(super) fn call(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return };
    let &[id] = &list[..] else { return };
    let decl = *typer.program.decl(id);
    let test = decl.constraint.map(|test| typer.program.expr_kind(test));
    let Some(ExprKind::Requires { params, items }) = test else { return };
    let around = typer.program.scope_of(decl.scope);
    let is_only = around.named(decl.name).count() == 1 && !typer.program.may_find_by_argument(part.name, None);
    let is_free = decl.kind == DeclKind::Function && matches!(around.kind, ScopeKind::File | ScopeKind::Namespace);
    let is_pack = |param: DeclId| typer.program.decl(param).flags.has(Flags::PACK);
    let is_plain = decl.params.len() == args.len() && !typer.program.list(decl.params).any(is_pack);
    if !params.is_empty() || !is_only || !is_plain || !is_free {
        return;
    }
    let items: Vec<ExprId> = typer.program.list(items).collect();
    if let Some(param) = items.into_iter().find_map(|item| member_of_parameter(typer, &decl, item)) {
        let mut parts = named(part.name);
        parts.names[1] = param.name;
        typer.refuse(part.at, &UNDECIDED, parts);
    }
}

fn member_of_parameter(typer: &mut Typer, function: &Decl, item: ExprId) -> Option<Decl> {
    let member = match typer.program.expr_kind(item) {
        ExprKind::Call { callee, .. } => callee,
        _ => item,
    };
    let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(member) else { return None };
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return None };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return None };
    let is_own = typer.program.list::<DeclId>(function.params).any(|param| param == id);
    let ty = typer.declared(id);
    (is_own && typer.is_open(ty)).then(|| *typer.program.decl(id))
}

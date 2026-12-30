use super::{kinds, named};
use crate::model::problem::Parts;
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Part, Path, StmtKind, TypeNodeId};
use crate::model::typer::{Member, Shape, Typer, Value};
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    PROTECTED_STATIC "access", "`{name}` is protected in {type} and cannot be read here";
    PROTECTED "access", "`{name}` is protected and cannot be reached through the base {type} here";
}

pub(super) fn field(typer: &mut Typer, within: Option<DeclId>, expr: ExprId, path: Path) {
    let &[qualifier, last] = typer.program.path(path) else { return };
    let Some(id) = within else { return };
    let mut method = *typer.program.decl(id);
    if method.kind == DeclKind::Lambda {
        let Some(outer) = capturing_method(typer, id, expr) else { return };
        method = outer;
    }
    if path.global
        || last.args.is_some()
        || method.kind != DeclKind::Function
        || method.live != Live::Always
        || method.flags.has(Flags::STATIC)
        || method.flags.has(Flags::FRIEND)
        || typer.is_qualified(&method)
    {
        return;
    }
    let scope = typer.program.scope_of(method.scope);
    let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return };
    if !typer.is_plain_class(class)
        || typer.program.decl(class).name == qualifier.name
        || !matches!(
            typer.program.scope_of(typer.program.decl(class).scope).kind,
            ScopeKind::File | ScopeKind::Namespace
        )
    {
        return;
    }
    let object = typer.type_of_class(class);
    let bare = match typer.program.expr_kind(expr) {
        ExprKind::Member { base, arrow, .. } => {
            let ty = typer.quiet(base).ty;
            let receiver = match typer.types.kind(ty.id) {
                TyKind::Pointer(to) if arrow => to,
                _ if !arrow => ty,
                _ => return,
            };
            if receiver.id != object.id {
                return;
            }
            None
        }
        ExprKind::Name { .. } => match typer.program.found(expr, &typer.library) {
            Found::Decl(id) if typer.program.decl(id).kind == DeclKind::Field => Some(id),
            _ => return,
        },
        _ => return,
    };
    if let Some(id) = bare.filter(|&id| typer.program.decl(id).flags.has(Flags::STATIC)) {
        inherited_static(typer, class, &method, id, expr, qualifier, last);
        return;
    }
    let Some(base) = named_base(typer, object, qualifier) else { return };
    let value = Value::object(base, Shape::Name);
    let Some(Member::Field { decl: Some(field), .. }) = typer.member(&value, last.name, false).yes() else { return };
    let decl = *typer.program.decl(field);
    let Some(owner) = typer.program.scope_of(decl.scope).owner else { return };
    if bare.is_some_and(|id| id != field)
        || decl.kind != DeclKind::Field
        || decl.access != Access::Protected
        || decl.flags.has(Flags::STATIC)
        || decl.flags.has(Flags::BIT_FIELD)
        || typer.has_friends(owner)
        || typer.reported_in(qualifier.at, last.at)
    {
        return;
    }
    let parts = Parts { types: [Some(base), None], ..named(last.name) };
    typer.refuse(last.at, &PROTECTED, parts);
}

fn first_return(typer: &Typer, function: &Decl) -> Option<ExprId> {
    let StmtKind::Block(body) = typer.program.stmt_kind(function.body?) else { return None };
    let first = typer.program.list(body).next()?;
    let StmtKind::Return(value) = typer.program.stmt_kind(first) else { return None };
    value
}

fn capturing_method(typer: &Typer, id: DeclId, expr: ExprId) -> Option<Decl> {
    let lambda = typer.program.decl(id);
    if lambda.live != Live::Always
        || !lambda.params.is_empty()
        || !lambda.templates.is_empty()
        || lambda.inits.len() != 1
        || !matches!(typer.program.expr_kind(expr), ExprKind::Name { .. })
        || first_return(typer, lambda) != Some(expr)
        || typer.program.extent != Extent::Whole
    {
        return None;
    }
    let capture = typer.program.list(lambda.inits).next()?;
    let ExprKind::Capture { name: Some(Symbol::THIS), value: None, .. } = typer.program.expr_kind(capture) else {
        return None;
    };
    let block = typer.program.scope_of(lambda.scope);
    let function = typer.program.scope_of(block.parent?);
    if block.kind != ScopeKind::Block || block.unsure || function.kind != ScopeKind::Function || function.unsure {
        return None;
    }
    let method = typer.program.decl(function.owner?);
    let StmtKind::Block(stmts) = typer.program.stmt_kind(method.body?) else { return None };
    let last = typer.program.list(stmts).last()?;
    let StmtKind::Return(Some(call)) = typer.program.stmt_kind(last) else { return None };
    let ExprKind::Call { callee, args } = typer.program.expr_kind(call) else { return None };
    let Found::Decl(local) = typer.program.found(callee, &typer.library) else { return None };
    let Init::Value(value) = typer.program.decl(local).init else { return None };
    (args.is_empty() && typer.program.expr_kind(value) == ExprKind::Lambda(id)).then_some(*method)
}

fn inherited_static(
    typer: &mut Typer,
    current: DeclId,
    method: &Decl,
    field: DeclId,
    expr: ExprId,
    qualifier: Part,
    last: Part,
) {
    let decl = *typer.program.decl(field);
    if decl.access != Access::Protected || qualifier.args.is_some() || typer.program.extent != Extent::Whole {
        return;
    }
    let Some(value) = first_return(typer, method) else { return };
    let ExprKind::Binary { op: Op::Plus, left, right } = typer.program.expr_kind(value) else { return };
    if ![left, right].contains(&expr) || typer.reported_in(qualifier.at, last.at) {
        return;
    }
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(expr) else { return };
    let Found::Decl(through) = typer.program.find(&[qualifier.name], false, scope, qualifier.at, &typer.library) else {
        return;
    };
    let Some(owner) = typer.program.scope_of(decl.scope).owner else { return };
    if current == owner
        || current == through
        || [current, through, owner]
            .iter()
            .any(|&id| !typer.is_plain_class(id) || typer.program.decl(id).scope != Program::FILE)
        || !typer.members_named(through, last.name).is_empty()
        || typer.has_friends(through)
    {
        return;
    }
    let written = typer.type_of_class(through);
    let base = typer.type_of_class(owner);
    let caller = typer.type_of_class(current);
    let direct = [(base, Access::Public, false)];
    if !typer.bases(written).yes().is_some_and(|bases| bases == direct)
        || !typer.bases(caller).yes().is_some_and(|bases| bases.is_empty() || bases == direct)
    {
        return;
    }
    let ty = typer.declared(field);
    if matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
        let parts = Parts { types: [Some(written), None], ..named(last.name) };
        typer.refuse(last.at, &PROTECTED_STATIC, parts);
    }
}

fn named_base(typer: &mut Typer, object: QTy, written: Part) -> Option<QTy> {
    let mut current = object;
    loop {
        let [(base, access, false)] = typer.bases(current).yes()?[..] else { return None };
        let TyKind::Class(Owner::Script(id), args) = typer.types.kind(base.id) else { return None };
        let decl = *typer.program.decl(id);
        if decl.flags.has(Flags::SPECIALIZED)
            || decl.flags.has(Flags::INCOMPLETE)
            || current != object && access != Access::Public
            || typer.has_friends(id)
        {
            return None;
        }
        if decl.name == written.name {
            let nodes: Vec<TypeNodeId> = typer.program.list(written.args.unwrap_or_default()).collect();
            let given: Vec<QTy> = nodes.into_iter().map(|node| typer.resolve(node)).collect();
            return (given.as_slice() == typer.types.args(args).as_ref()).then_some(base);
        }
        current = base;
    }
}

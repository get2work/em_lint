use super::{kinds, named};
use crate::model::problem::Parts;
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Part, Path, TypeNodeId};
use crate::model::typer::{Member, Shape, Typer, Value};
use crate::model::types::{Owner, QTy, TyKind};

kinds! {
    PROTECTED "access", "`{name}` is protected and cannot be reached through the base {type} here";
}

pub(super) fn field(typer: &mut Typer, within: Option<DeclId>, expr: ExprId, path: Path) {
    let &[qualifier, last] = typer.program.path(path) else { return };
    let Some(method) = within.map(|id| *typer.program.decl(id)) else { return };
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

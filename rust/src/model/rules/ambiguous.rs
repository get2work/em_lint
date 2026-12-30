use super::{kinds, named};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Part, TypeNodeId};
use crate::model::typer::{Answer, Typer};
use crate::model::types::{Owner, QTy, TyKind};

kinds! {
    ERASED_LIST "overload", "`erase({...})` is ambiguous here: the braces fit a key and an iterator; write the type of the key in front of them";
    OWN_POINTER "overload", "`{name}()` is ambiguous in a class with a second base; write `this->{name}()`";
    GIVEN_POINTER "overload", "`{name}()` is ambiguous as the argument of a constructor; write `this->{name}()`";
}

const DEPTH: u32 = 8;

pub(super) fn call(typer: &mut Typer, callee: ExprId, args: List) {
    match typer.program.expr_kind(callee) {
        ExprKind::Member { base, path, .. } => {
            let &[part] = typer.program.path(path) else { return };
            match typer.program.tokens.names.text(part.name) {
                "erase" => {
                    if erases_list(typer, base, args) {
                        typer.refuse(part.at, &ERASED_LIST, named(part.name));
                    }
                }
                "push_back" if part.args.is_none() && args.len() == 1 => {
                    let Some(arg) = typer.program.list(args).next() else { return };
                    let Some(items) = listed_arguments(typer, arg) else { return };
                    let ty = typer.quiet(base).ty;
                    let ty = typer.types.referred(ty).0;
                    let TyKind::Class(Owner::Library(k), list) = typer.types.kind(ty.id) else { return };
                    if typer.library.type_name(k) == "std::vector" {
                        if let [element] = typer.types.args(list)[..] {
                            listed_constructor(typer, element, items);
                        }
                    }
                }
                _ => {}
            }
        }
        ExprKind::Name { .. } if args.is_empty() => own_pointer(typer, callee),
        ExprKind::Name { .. } => {
            let is_plain_call =
                |arg: ExprId| matches!(typer.program.expr_kind(arg), ExprKind::Call { args, .. } if args.is_empty());
            if !typer.program.list(args).any(is_plain_call) {
                return;
            }
            let Found::Decl(id) = typer.program.found(callee, &typer.library) else { return };
            if typer.is_plain_class(id) {
                let ty = typer.type_of_class(id);
                constructed(typer, ty, args);
            }
        }
        _ => {}
    }
}

fn erases_list(typer: &mut Typer, base: ExprId, args: List) -> bool {
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let [one] = args[..] else { return false };
    if !matches!(typer.program.expr_kind(one), ExprKind::Braces { designated: false, .. }) {
        return false;
    }
    let ty = typer.quiet(base).ty;
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(typer.types.referred(ty).0.id) else { return false };
    let Some(&key) = typer.types.args(args).first() else { return false };
    let of_class = matches!(typer.types.kind(key.id), TyKind::Class(..));
    let of_text = typer.is_of(key, "std::string");
    match typer.library.type_name(k) {
        "std::map" | "std::unordered_map" => of_class,
        "std::set" | "std::unordered_set" => of_text,
        _ => false,
    }
}

fn is_own_pointer(typer: &Typer, callee: ExprId) -> Option<(DeclId, Part)> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(callee) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let name = typer.program.tokens.names.text(part.name);
    if path.global || part.args.is_some() || !matches!(name, "shared_from_this" | "weak_from_this") {
        return None;
    }
    if matches!(typer.program.found(callee, &typer.library), Found::Decl(_) | Found::Functions(_)) {
        return None;
    }
    let here = typer.program.scope_of(scope);
    if here.kind == ScopeKind::Class && typer.program.extent == Extent::Whole {
        let class = here.owner?;
        if typer.program.decl(class).scope == Program::FILE && typer.is_plain_class(class) {
            return Some((class, part));
        }
    }
    let scopes = std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent);
    let owners = scopes.map(|scope| typer.program.scope_of(scope)).filter(|scope| scope.kind == ScopeKind::Function);
    let mut functions = owners.filter_map(|scope| scope.owner).map(|owner| *typer.program.decl(owner));
    let method = functions.find(|decl| decl.kind != DeclKind::Lambda)?;
    let around = typer.program.scope_of(method.scope);
    let class = around.owner.filter(|&class| around.kind == ScopeKind::Class && typer.is_plain_class(class))?;
    (method.kind == DeclKind::Function && method.live == Live::Always).then_some((class, part))
}

pub(super) fn captured(typer: &mut Typer, lambda: &Decl) {
    if typer.program.extent != Extent::Whole || !lambda.templates.is_empty() {
        return;
    }
    for capture in typer.program.list::<ExprId>(lambda.inits).collect::<Vec<_>>() {
        let ExprKind::Capture { value: Some(value), by_reference: false, .. } = typer.program.expr_kind(capture) else {
            continue;
        };
        if let ExprKind::Call { callee, args } = typer.program.expr_kind(value) {
            if args.is_empty() {
                own_pointer(typer, callee);
            }
        }
    }
}

fn listed_arguments(typer: &Typer, value: ExprId) -> Option<List> {
    let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(value) else { return None };
    let inner = |expr| matches!(typer.program.expr_kind(expr), ExprKind::Call { args, .. } if args.is_empty());
    (typer.program.extent == Extent::Whole && typer.program.list(items).any(inner)).then_some(items)
}

pub(super) fn returned(typer: &mut Typer, function: DeclId, value: ExprId) {
    let Some(items) = listed_arguments(typer, value) else { return };
    let decl = typer.program.decl(function);
    if decl.kind == DeclKind::Function && decl.live == Live::Always && decl.templates.is_empty() {
        let ty = typer.declared(function);
        listed_constructor(typer, ty, items);
    }
}

fn listed_constructor(typer: &mut Typer, ty: QTy, items: List) {
    let Some(class) = typer.plain_class(ty) else { return };
    let constructors = typer.constructors(ty);
    if typer.is_plain_class(class)
        && constructors.complete
        && constructors.list.iter().any(|one| {
            let sig = typer.types.signature(one.signature);
            one.templates == 0 && !sig.variadic && sig.params.len() == items.len()
        })
    {
        constructed(typer, ty, items);
    }
}

fn own_pointer(typer: &mut Typer, callee: ExprId) {
    let Some((class, part)) = is_own_pointer(typer, callee) else { return };
    if is_shared_with(typer, class, 0) == Some(true) {
        typer.refuse(part.at, &OWN_POINTER, named(part.name));
    }
}

/// None without `std::enable_shared_from_this`; `Some(true)` if it is not the first base or another one is virtual.
fn is_shared_with(typer: &mut Typer, class: DeclId, depth: u32) -> Option<bool> {
    let nodes: Vec<TypeNodeId> = typer.program.bases_of(class).iter().map(|base| base.ty).collect();
    let bases: Vec<QTy> = nodes.into_iter().map(|base| typer.resolve(base)).collect();
    let (at, is_above) = bases.iter().enumerate().find_map(|(k, &base)| {
        if typer.is_of(base, "std::enable_shared_from_this") {
            return Some((k, false));
        }
        let base = typer.plain_class(base).filter(|_| depth < DEPTH)?;
        Some((k, is_shared_with(typer, base, depth + 1)?))
    })?;
    Some(is_above || at > 0 || bases[1..].iter().any(|&base| is_virtual(typer, base, depth)))
}

fn is_virtual(typer: &mut Typer, class: QTy, depth: u32) -> bool {
    if matches!(typer.is_virtual(class), Answer::Yes(true)) {
        return true;
    }
    let Some(class) = typer.plain_class(class).filter(|_| depth < DEPTH) else { return false };
    let bases: Vec<TypeNodeId> = typer.program.bases_of(class).iter().map(|base| base.ty).collect();
    typer.program.decl(class).flags.has(Flags::INTERFACE)
        || bases.into_iter().any(|base| {
            let base = typer.resolve(base);
            is_virtual(typer, base, depth + 1)
        })
}

pub(super) fn initialized(typer: &mut Typer, ty: QTy, init: Init) {
    match init {
        Init::Paren(args) => constructed(typer, ty, args),
        Init::Braces(value) => {
            if let ExprKind::Braces { items, .. } = typer.program.expr_kind(value) {
                constructed(typer, ty, items);
            }
        }
        _ => {}
    }
}

/// `Handle(shared_from_this(), 1)`: the compiler chooses the constructor before the pointer.
pub(super) fn constructed(typer: &mut Typer, ty: QTy, args: List) {
    let is_known = match typer.types.kind(ty.id) {
        TyKind::Class(Owner::Script(_), _) => typer.plain_class(ty).is_some(),
        TyKind::Class(Owner::Library(k), _) => {
            matches!(typer.library.type_name(k), "std::pair" | "std::weak_ptr")
                || typer.program.extent == Extent::Whole && typer.library.type_name(k) == "std::shared_ptr"
        }
        _ => false,
    };
    if !is_known {
        return;
    }
    for arg in typer.program.list::<ExprId>(args).collect::<Vec<_>>() {
        let ExprKind::Call { callee, args } = typer.program.expr_kind(arg) else { continue };
        let Some((class, part)) = is_own_pointer(typer, callee).filter(|_| args.is_empty()) else { continue };
        if is_shared_with(typer, class, 0) == Some(false) {
            typer.refuse(part.at, &GIVEN_POINTER, named(part.name));
        }
    }
}

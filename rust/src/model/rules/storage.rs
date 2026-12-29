use super::{declarations, kinds, lifetime, named, typed};
use crate::model::library::LibraryName;
use crate::model::problem::Kind;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Call, Choice, Init as How, Typer};
use crate::model::types::{Binding, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    LOOP_OVER_ARRAY "return", "the compiler cannot return `{name}` as a reference, because the loop runs over a fixed array; loop with an index";
    LOOP_OVER_STATIC "return", "the compiler cannot return `{name}` as a reference, because the loop runs over a `static` local; move it out of the function";
    PART_OF_STATIC "return", "the compiler cannot return a part of the `static` local `{name}` as a reference; move it out of the function";
    PART_OF_PARAMETER "return", "the compiler cannot return an element of the array `{name}` as a reference; pass a `std::vector` or a pointer";
    PART_OF_ITERATOR "return", "`{name}` is a parameter by value, so `*{name}` cannot be returned as a reference";
    INNER_ELEMENT "return", "the compiler cannot return an element of an inner list as a reference; bind the inner list to a reference first";
    PASSED_TEXT "return", "the compiler takes the result of `{name}` for a reference to this text, which ends with this function; call it first and write `return *this;`";
    LAMBDA_KEPT "convert", "`{name}` keeps the type of its lambda, so nothing else can be assigned to it; start it with `+[]` or `nullptr`";
}

pub(super) fn returned(typer: &mut Typer, id: DeclId, body: StmtId) {
    let decl = *typer.program.decl(id);
    let is_reference =
        decl.ty.is_some_and(|ty| matches!(typer.program.node(ty), TypeNode::Reference(_, Binding::Lvalue)));
    if decl.kind != DeclKind::Function || !decl.templates.is_empty() || !is_reference {
        return;
    }
    let mut returns = Vec::new();
    lifetime::collect(typer, body, &mut returns);
    for value in returns {
        let span = typer.program.expr_span(value);
        if typer.reported_in(span.start, span.end) {
            continue;
        }
        if let Some((kind, name)) = problem(typer, &decl, value) {
            typer.refuse(span.start, kind, named(name));
        }
    }
}

fn problem(typer: &mut Typer, function: &Decl, value: ExprId) -> Option<(&'static Kind, Symbol)> {
    match typer.program.expr_kind(value) {
        ExprKind::Name { .. } => loop_variable(typer, value),
        ExprKind::Index { base, .. } => {
            if let ExprKind::Index { base: outer, .. } = typer.program.expr_kind(base) {
                let is_shown = matches!(typer.program.expr_kind(outer), ExprKind::Name { .. });
                let (outer, inner) = (object(typer, outer), object(typer, base));
                let of_array =
                    is_array_of_objects(typer, inner) && matches!(typer.types.kind(outer.id), TyKind::Array(..));
                let of_vector = is_vector_of_objects(typer, inner) && is_library(typer, outer, "std::vector");
                return (is_shown && (of_array || of_vector)).then_some((&INNER_ELEMENT, Symbol::NONE));
            }
            let (decl, ty) = variable(typer, base)?;
            if decl.kind == DeclKind::Parameter {
                let to_array = typer.types.referred(ty).1 == Some(Binding::Lvalue);
                let of = object(typer, base);
                return (to_array && is_array_of_objects(typer, of)).then_some((&PART_OF_PARAMETER, decl.name));
            }
            let of_map =
                is_library(typer, ty, "std::map") && map_value(typer, ty).is_some_and(|of| is_object(typer, of));
            let known = of_map || is_array_of_objects(typer, ty) || is_vector_of_objects(typer, ty);
            (is_static_local(typer, &decl) && known).then_some((&PART_OF_STATIC, decl.name))
        }
        ExprKind::Unary { op: Op::Star, value, .. } => {
            let (decl, ty) = variable(typer, value)?;
            if decl.kind != DeclKind::Parameter {
                return None;
            }
            let result = typer.resolve(function.ty?);
            let object_type = typer.types.referred(result).0;
            let by_value = is_library(typer, ty, "std::vector_iterator")
                || declarations::container_alias(typer, decl.ty?).is_some_and(|(_, ty)| {
                    is_library(typer, ty, "std::vector_iterator") && is_object(typer, object_type)
                });
            by_value.then_some((&PART_OF_ITERATOR, decl.name))
        }
        ExprKind::Call { callee, args } => passed_text(typer, function, callee, args),
        _ => None,
    }
}

fn loop_variable(typer: &mut Typer, value: ExprId) -> Option<(&'static Kind, Symbol)> {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(value) else { return None };
    let Found::Decl(id) = typer.program.found(value, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let is_local = decl.kind == DeclKind::Variable && decl.init == Init::None;
    let is_reference =
        decl.ty.is_some_and(|ty| matches!(typer.program.node(ty), TypeNode::Reference(_, Binding::Lvalue)));
    if !is_local || !is_reference || typer.crosses(scope, decl.scope, |kind| kind == ScopeKind::Function) {
        return None;
    }
    let range = typer.program.stmts.iter().find_map(|&(stmt, _)| match stmt {
        StmtKind::Each { locals, bindings: false, range, .. } => {
            typer.program.list::<DeclId>(locals).any(|local| local == id).then_some(range)
        }
        _ => None,
    })?;
    let is_shown = match typer.program.expr_kind(range) {
        ExprKind::Name { .. } => true,
        ExprKind::Member { base, arrow: false, .. } => {
            matches!(typer.program.expr_kind(base), ExprKind::Name { .. })
        }
        _ => false,
    };
    let of = object(typer, range);
    if is_shown && is_array_of_objects(typer, of) {
        return Some((&LOOP_OVER_ARRAY, decl.name));
    }
    let (over, ty) = variable(typer, range)?;
    let refused = is_static_local(typer, &over) && is_vector_of_objects(typer, ty);
    refused.then_some((&LOOP_OVER_STATIC, decl.name))
}

fn passed_text(typer: &mut Typer, function: &Decl, callee: ExprId, args: List) -> Option<(&'static Kind, Symbol)> {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return None };
    let id = match &list[..] {
        &[id] => id,
        _ if args.len() == 1 && part.args.is_none() => {
            let target = typer.quiet(callee);
            let set = typer.callable(&target).yes().filter(|set| set.complete)?;
            let arg = typer.program.list::<ExprId>(args).next()?;
            let args = [typer.quiet(arg)];
            let object = typer.objects.get(&callee).copied();
            let call = Call { object: object.as_ref(), explicit: &[], args: &args, how: How::Argument };
            let Choice::One { candidate, .. } = typer.choose(&set, call) else { return None };
            candidate.decl?
        }
        _ => return None,
    };
    let called = *typer.program.decl(id);
    let owner = typer.program.scope_of(called.scope);
    let is_own = owner.kind == ScopeKind::Class && called.scope == function.scope && called.params.len() == 1;
    let plain = called.templates.is_empty() && part.args.is_none() && !path.global && args.len() == 1;
    let of_object = !called.flags.has(Flags::STATIC) && !function.flags.has(Flags::STATIC);
    let same = called.ty.is_some_and(|ty| matches!(typer.program.node(ty), TypeNode::Reference(_, Binding::Lvalue)));
    if !is_own || !plain || !of_object || !same {
        return None;
    }
    let param = typer.program.list::<DeclId>(called.params).next()?;
    let param = typer.declared(param);
    let (of, binding) = typer.types.referred(param);
    if binding != Some(Binding::Lvalue) || !of.constant || !is_library(typer, of, "std::string") {
        return None;
    }
    let arg = typer.program.list::<ExprId>(args).next()?;
    let ends = match typer.program.expr_kind(arg) {
        ExprKind::Call { callee, .. } => {
            matches!(typer.program.found(callee, &typer.library), Found::Library(LibraryName::Function(k))
                if matches!(typer.library.function_name(k), "std::to_string" | "std::format"))
        }
        ExprKind::Name { .. } => variable(typer, arg).is_some_and(|(decl, ty)| {
            let is_block = typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
            let kept = decl.flags.has(Flags::STATIC) || decl.flags.has(Flags::EXTERN) || typer.is_thread_local(&decl);
            decl.kind == DeclKind::Variable && is_block && !kept && is_library(typer, ty, "std::string")
        }),
        _ => false,
    };
    ends.then_some((&PASSED_TEXT, called.name))
}

pub(super) fn assigned(typer: &mut Typer, target: ExprId, value: ExprId) {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(target) else { return };
    let Some((decl, ty)) = variable(typer, target) else { return };
    let start = match decl.init {
        Init::Value(value) => value,
        Init::Braces(list) => {
            let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(list) else { return };
            let Some(one) = typer.program.list::<ExprId>(items).next().filter(|_| items.len() == 1) else { return };
            one
        }
        _ => return,
    };
    let is_written = match decl.ty.map(|ty| typer.program.node(ty)) {
        Some(TypeNode::Pointer(to)) => matches!(typer.program.node(to), TypeNode::Function { .. }),
        Some(TypeNode::Auto) => typer.quiet(value).ty.id == crate::model::types::TyId::NULL,
        _ => false,
    };
    let is_block = decl.kind == DeclKind::Variable && typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    let is_lambda = matches!(typer.program.expr_kind(start), ExprKind::Lambda(_));
    let kept = [Flags::STATIC, Flags::EXTERN].iter().any(|&flag| decl.flags.has(flag)) || typer.is_thread_local(&decl);
    let at = typer.start(target);
    if is_written
        && is_block
        && is_lambda
        && !kept
        && !may_keep_lambda(typer, value)
        && !ty.constant
        && !typer.crosses(scope, decl.scope, |kind| kind == ScopeKind::Function)
        && !typer.reported_in(at, typer.program.expr_span(value).end)
    {
        typer.refuse(at, &LAMBDA_KEPT, typed(ty, decl.name));
    }
}

/// `p = p;` compiles, and so may `auto q = p; p = q;`.
fn may_keep_lambda(typer: &mut Typer, value: ExprId) -> bool {
    match typer.program.expr_kind(value) {
        ExprKind::Conditional { yes, no, .. } => {
            let arms = (typer.single_function(yes), typer.single_function(no));
            !matches!(arms, (Some(a), Some(b)) if a == b)
        }
        ExprKind::Name { .. } => match typer.program.found(value, &typer.library) {
            Found::Decl(id) if typer.program.decl(id).kind == DeclKind::Parameter => {
                let ty = typer.declared(id);
                let TyKind::Pointer(of) = typer.types.kind(ty.id) else { return true };
                !matches!(typer.types.kind(of.id), TyKind::Function(sig) if typer.fixed_signature(sig))
            }
            Found::Decl(id) => match typer.program.decl(id).init {
                Init::Value(start) => !matches!(typer.program.found(start, &typer.library), Found::Functions(_)),
                _ => true,
            },
            _ => false,
        },
        _ => false,
    }
}

fn variable(typer: &mut Typer, expr: ExprId) -> Option<(Decl, QTy)> {
    let ExprKind::Name { .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter).then_some((decl, ty))
}

fn object(typer: &mut Typer, expr: ExprId) -> QTy {
    let ty = typer.quiet(expr).ty;
    typer.types.referred(ty).0
}

fn is_static_local(typer: &Typer, decl: &Decl) -> bool {
    let is_block = typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    decl.kind == DeclKind::Variable && is_block && decl.flags.has(Flags::STATIC)
}

fn is_object(typer: &Typer, ty: QTy) -> bool {
    typer.plain_class(ty).is_some()
}

fn is_array_of_objects(typer: &Typer, ty: QTy) -> bool {
    matches!(typer.types.kind(ty.id), TyKind::Array(of, Some(_)) if is_object(typer, of))
}

fn is_vector_of_objects(typer: &Typer, ty: QTy) -> bool {
    let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return false };
    is_library(typer, ty, "std::vector") && typer.types.args(args).first().is_some_and(|&of| is_object(typer, of))
}

fn map_value(typer: &Typer, ty: QTy) -> Option<QTy> {
    let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return None };
    typer.types.args(args).get(1).copied()
}

fn is_library(typer: &Typer, ty: QTy, name: &str) -> bool {
    matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == name)
}

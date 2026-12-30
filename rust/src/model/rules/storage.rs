use super::{declarations, forwarded, kinds, lifetime, named, typed};
use crate::model::library::LibraryName;
use crate::model::problem::Kind;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Call, Choice, Init as How, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    INDEX_AFTER_LOOP "return", "the compiler cannot return an element of `{name}` by reference after returning a loop reference; loop with an index";
    NESTED_VECTOR "return", "the compiler cannot return a struct from a nested vector by reference; return a copy instead";
    BACK_AFTER_LOOP "return", "the compiler cannot return `back()` by reference after returning a loop reference into `{name}`; use an index instead";
    MOVED_ELEMENT "convert", "this integer belongs to its container; bind it to a reference before moving it, or copy it";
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
    let whole = lifetime::collect(typer, body, &mut returns);
    let fallback = whole.then(|| after_loop(typer, &decl, &returns)).flatten();
    for value in returns {
        let span = typer.program.expr_span(value);
        if typer.reported_in(span.start, span.end) {
            continue;
        }
        if let Some((_, kind, name)) = fallback.filter(|&(expr, _, _)| expr == value) {
            typer.refuse(span.start, kind, named(name));
        } else if let Some((kind, name)) = problem(typer, &decl, value) {
            typer.refuse(span.start, kind, named(name));
        }
    }
}

pub(super) fn back_receiver(typer: &Typer, expr: ExprId) -> Option<ExprId> {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) else { return None };
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    (args.is_empty() && part.args.is_none() && typer.program.tokens.names.text(part.name) == "back").then_some(base)
}

fn after_loop(typer: &mut Typer, function: &Decl, returns: &[ExprId]) -> Option<(ExprId, &'static Kind, Symbol)> {
    let &[first, last] = returns else { return None };
    if function.live != Live::Always || typer.program.extent != Extent::Whole {
        return None;
    }
    let (base, kind) = match typer.program.expr_kind(last) {
        ExprKind::Index { base, args } if args.len() == 1 => {
            let index = typer.program.list(args).next()?;
            if !matches!(typer.program.expr_kind(index), ExprKind::Literal(Literal::Number(n, _)) if !n.is_float()) {
                return None;
            }
            (base, &INDEX_AFTER_LOOP)
        }
        _ => (back_receiver(typer, last)?, &BACK_AFTER_LOOP),
    };
    let Found::Decl(container) = typer.program.found(base, &typer.library) else { return None };
    let Found::Decl(local) = typer.program.found(first, &typer.library) else { return None };
    let range = forwarded::loop_range(typer, local)?;
    let from = typer.program.found(range, &typer.library);
    let decl = *typer.program.decl(container);
    let parameter = typer.program.list::<DeclId>(function.params).any(|id| id == container);
    let alias = kind == &INDEX_AFTER_LOOP
        && decl.kind == DeclKind::Variable
        && matches!(decl.init, Init::Value(init)
            if matches!(typer.program.expr_kind(init), ExprKind::Member { arrow: false, .. }));
    let shadow = kind == &INDEX_AFTER_LOOP && parameter && shadows_file_array(typer, decl.name);
    let allowed = if kind == &INDEX_AFTER_LOOP { shadow || alias } else { parameter };
    if !matches!(from, Found::Decl(id) if id == container)
        || !allowed
        || typer.program.decl(local).kind != DeclKind::Variable
    {
        return None;
    }
    let ty = typer.declared(container);
    let TyKind::Reference(vector, Binding::Lvalue) = typer.types.kind(ty.id) else { return None };
    if vector.constant || !is_vector_of_objects(typer, vector) {
        return None;
    }
    let TyKind::Class(_, args) = typer.types.kind(vector.id) else { return None };
    let &[element] = typer.types.args(args).as_ref() else { return None };
    let result = typer.resolve(function.ty?);
    let same = typer.types.referred(result) == (element, Some(Binding::Lvalue)) && typer.declared(local) == result;
    same.then_some((last, kind, decl.name))
}

pub(super) fn moved_element(typer: &mut Typer, within: Option<DeclId>, value: ExprId, target: Option<QTy>) {
    let Some(source) = typer.moved(value) else { return };
    let ExprKind::Index { base, args } = typer.program.expr_kind(source) else { return };
    let Some(index) = typer.program.list::<ExprId>(args).next().filter(|_| args.len() == 1) else { return };
    let Some(id) = within else { return };
    let function = typer.program.decl(id);
    if function.kind != DeclKind::Function
        || function.live != Live::Always
        || !function.templates.is_empty()
        || typer.program.scope_of(function.scope).kind != ScopeKind::File
        || typer.program.extent != Extent::Whole
        || !matches!(typer.program.expr_kind(index), ExprKind::Literal(Literal::Number(n, _)) if !n.is_float())
    {
        return;
    }
    let ExprKind::Call { callee, .. } = typer.program.expr_kind(value) else { return };
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    if !matches!(typer.program.path(path), [space, part] if space.name == Symbol::STD && part.args.is_none()) {
        return;
    }
    let named = match typer.program.expr_kind(base) {
        ExprKind::Name { .. } => base,
        ExprKind::Member { base, arrow: false, .. } => base,
        _ => return,
    };
    let Some((decl, of)) = variable(typer, named) else { return };
    let plain = match decl.kind {
        DeclKind::Parameter => typer.plain_class(of).is_some_and(|id| typer.is_plain_class(id)),
        _ => typer.program.scope_of(decl.scope).kind == ScopeKind::File,
    };
    let ty = target.unwrap_or_else(|| typer.declared(id));
    let TyKind::Number(number) = typer.types.kind(ty.id) else { return };
    if !plain || number.is_float() || matches!(number, Number::Bool | Number::Char | Number::Wchar) {
        return;
    }
    let container = typer.quiet(base).ty;
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(container.id) else { return };
    let from = match (typer.library.type_name(k), typer.types.args(args).as_ref()) {
        ("std::vector", &[element]) => element,
        ("std::map", &[key, element]) if matches!(typer.types.kind(key.id), TyKind::Number(_)) => element,
        _ => return,
    };
    let span = typer.program.expr_span(value);
    if from == ty && !container.constant && !typer.is_open(container) && !typer.reported_in(span.start, span.end) {
        typer.refuse(typer.start(source), &MOVED_ELEMENT, Default::default());
    }
}

fn own_array_element(typer: &mut Typer, function: &Decl, expr: ExprId, nested: bool) -> Option<QTy> {
    let ExprKind::Member { base, path, arrow: true } = typer.program.expr_kind(expr) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let scope = typer.program.scope_of(function.scope);
    let owner = scope.owner?;
    if part.args.is_some()
        || !matches!(typer.program.expr_kind(base), ExprKind::This)
        || function.live != Live::Always
        || function.flags.has(Flags::STATIC)
        || scope.kind != ScopeKind::Class
        || !typer.is_plain_class(owner)
    {
        return None;
    }
    let [id] = typer.members_named(owner, part.name)[..] else { return None };
    let field = typer.program.decl(id);
    if field.kind != DeclKind::Field || field.flags.has(Flags::STATIC) {
        return None;
    }
    let ty = typer.declared(id);
    let TyKind::Array(item, Some(_)) = typer.types.kind(ty.id) else { return None };
    let element = if nested {
        let TyKind::Array(element, Some(_)) = typer.types.kind(item.id) else { return None };
        element
    } else {
        item
    };
    let result = typer.resolve(function.ty?);
    (is_object(typer, element) && typer.types.referred(result).0.id == element.id).then_some(element)
}

fn problem(typer: &mut Typer, function: &Decl, value: ExprId) -> Option<(&'static Kind, Symbol)> {
    match typer.program.expr_kind(value) {
        ExprKind::Name { .. } => loop_variable(typer, function, value),
        ExprKind::Index { base, .. } => {
            if let ExprKind::Index { base: outer, .. } = typer.program.expr_kind(base) {
                if own_array_element(typer, function, outer, true).is_some() {
                    return Some((&INNER_ELEMENT, Symbol::NONE));
                }
                let is_shown = matches!(typer.program.expr_kind(outer), ExprKind::Name { .. });
                let (outer, inner) = (object(typer, outer), object(typer, base));
                let of_array =
                    is_array_of_objects(typer, inner) && matches!(typer.types.kind(outer.id), TyKind::Array(..));
                let vector = is_vector_of_objects(typer, inner);
                if is_shown
                    && vector
                    && is_library(typer, outer, "std::map")
                    && map_value(typer, outer) == Some(inner)
                    && returns_element(typer, function, inner)
                {
                    return Some((&NESTED_VECTOR, Symbol::NONE));
                }
                let of_vector = vector && is_library(typer, outer, "std::vector");
                return (is_shown && (of_array || of_vector)).then_some((&INNER_ELEMENT, Symbol::NONE));
            }
            let (decl, ty) = variable(typer, base)?;
            if decl.kind == DeclKind::Parameter {
                let to_array = typer.types.referred(ty).1 == Some(Binding::Lvalue);
                let of = object(typer, base);
                return (to_array && is_array_of_objects(typer, of)).then_some((&PART_OF_PARAMETER, decl.name));
            }
            if let (TyKind::Reference(row, Binding::Lvalue), Init::Value(init)) = (typer.types.kind(ty.id), decl.init) {
                let ExprKind::Index { base: table, .. } = typer.program.expr_kind(init) else { return None };
                let outer = object(typer, table);
                if matches!(typer.program.expr_kind(table), ExprKind::Name { .. })
                    && is_vector_of_objects(typer, row)
                    && is_library(typer, outer, "std::vector")
                    && returns_element(typer, function, row)
                {
                    return Some((&NESTED_VECTOR, Symbol::NONE));
                }
            }
            let of_map =
                is_library(typer, ty, "std::map") && map_value(typer, ty).is_some_and(|of| is_object(typer, of));
            let text = matches!(typer.types.kind(ty.id), TyKind::Array(of, Some(_))
                if is_library(typer, of, "std::string") && returns_element(typer, function, ty));
            let known = of_map || text || is_array_of_objects(typer, ty) || is_vector_of_objects(typer, ty);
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

fn loop_variable(typer: &mut Typer, function: &Decl, value: ExprId) -> Option<(&'static Kind, Symbol)> {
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
    if let Some(element) = own_array_element(typer, function, range, false) {
        let local = typer.declared(id);
        return (typer.types.referred(local).0.id == element.id).then_some((&LOOP_OVER_ARRAY, decl.name));
    }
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

fn shadows_file_array(typer: &Typer, name: Symbol) -> bool {
    (0..typer.program.decls.len() as u32).map(DeclId).any(|id| {
        let other = typer.program.decl(id);
        other.name == name
            && other.kind == DeclKind::Variable
            && typer.program.scope_of(other.scope).kind == ScopeKind::File
            && other.ty.is_some_and(|ty| matches!(typer.program.node(ty), TypeNode::Array(..)))
    })
}

fn returns_element(typer: &mut Typer, function: &Decl, container: QTy) -> bool {
    let Some(node) = function.ty else { return false };
    if function.live != Live::Always || typer.program.extent != Extent::Whole {
        return false;
    }
    let result = typer.resolve(node);
    let (element, binding) = typer.types.referred(result);
    binding == Some(Binding::Lvalue)
        && match typer.types.kind(container.id) {
            TyKind::Array(of, _) => element.constant && element.id == of.id,
            TyKind::Class(_, args) => typer.types.args(args).as_ref() == [element],
            _ => false,
        }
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

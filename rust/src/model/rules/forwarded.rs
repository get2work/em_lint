use std::rc::Rc;

use super::{kinds, operators};
use crate::base::HashSet;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtKind, TypeNode};
use crate::model::typer::{Call, Choice, Init as How, Member, Place, Shape, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    PROPERTY_RESULT "convert", "`std::format` deduces `int32` for `{name}` but the property makes the result `float64`; write the type of `{name}`";
    ALIAS_RESULT "call-type", "`std::format` cannot deduce the type of `{name}` from a template alias; write the type of `{name}`";
    MAP_BINDING "call-type", "`std::format` cannot take `{name}` from a loop over a map declared through an alias; copy it to a variable with a written type first";
    MATH_RESULT "call-type", "`std::format` cannot deduce the type of `std::{name}(...)` applied to a binding from a function with several results; store the calculation in a typed variable first";
    BELOW "convert", "`{name}` is declared below this method, so a `T&&` parameter cannot take it here; declare it above or write `this->{name}`";
    EARLY_ELEMENT "convert", "`{name}` is declared below this method, so the compiler does not know this element yet; declare `{name}` above or write `this->{name}`";
    OF_BASE "convert", "`{name}` belongs to a base class, so a `T&&` parameter cannot take it here; write `this->{name}`";
    OUTSIDE "convert", "a method defined outside of its class cannot pass its field `{name}` to a `T&&` parameter; write `this->{name}`";
    WITH_CLASS "convert", "a `T&&` parameter cannot take a field written with its class; write `this->{name}`";
    CONSTANT_OF_CLASS "convert", "a `T&&` parameter cannot take the constant `{name}` of a class; copy it to a variable first or write `{name} + 0`";
    CONST_INSIDE "convert", "a `T&&` parameter cannot take this value, because it belongs to a const object here; copy it to a variable first";
    NAMED_OBJECT "convert", "a `T&&` parameter cannot take this named object here; pass a temporary instead";
    BELOW_DEFAULT "convert", "`{name}` is declared below this initializer, so a `T&&` parameter cannot take it here; declare it above";
    OTHER_SPACE "convert", "`{name}` comes from another namespace, so a `T&&` parameter cannot take it here; write `{name2}`";
}

const FUNCTIONS: &[&str] = &["std::format", "std::make_pair", "std::make_tuple", "std::move"];
const MAKERS: &[&str] = &["std::make_shared", "std::make_unique"];
const METHODS: &[(&str, &str)] = &[
    ("std::deque", "emplace_front"),
    ("std::map", "emplace"),
    ("std::map", "insert_or_assign"),
    ("std::map", "try_emplace"),
    ("std::optional", "emplace"),
    ("std::queue", "emplace"),
    ("std::set", "emplace"),
    ("std::vector", "emplace_back"),
];
const READERS: &[(&str, &str)] = &[
    ("std::array", "back"),
    ("std::array", "front"),
    ("std::deque", "back"),
    ("std::deque", "front"),
    ("std::map", "at"),
    ("std::stack", "top"),
    ("std::vector", "at"),
    ("std::vector", "back"),
    ("std::vector", "front"),
];

/// The type of `T&&` depends on what a bare name means, and the compiler asks before it has read all declarations.
pub(super) fn check(typer: &mut Typer, callee: ExprId, args: List) {
    let library = match typer.program.found(callee, &typer.library) {
        Found::Library(LibraryName::Function(k)) => typer.library.function_name(k),
        _ => "",
    };
    let is_format = library == "std::format";
    let takes_object = matches!((library, args.len()), ("std::move", 1) | ("std::make_pair", 2));
    for (k, arg) in typer.program.list::<ExprId>(args).collect::<Vec<_>>().into_iter().enumerate() {
        if operators::bit_argument(typer, callee, k, arg) {
            return;
        }
        let key = takes_object
            && own_method(typer, arg, true)
                .is_some_and(|method| !method.flags.has(Flags::CONST) && method.templates.is_empty());
        let of_class =
            written_with_class(typer, arg).filter(|(kind, _)| is_format || !std::ptr::eq(*kind, &WITH_CLASS));
        let found = of_class
            .or_else(|| {
                let name = key.then(|| operators::is_key_field(typer, arg)).flatten()?;
                Some((&operators::KEY_BOUND, super::named(name)))
            })
            .or_else(|| if is_format && k > 0 { formatted_auto(typer, arg) } else { None })
            .or_else(|| unknown_name(typer, arg, is_format && k == 1 && args.len() == 2))
            .or_else(|| {
                if is_format && k > 0 && typer.program.extent == Extent::Whole {
                    named_object(typer, arg)
                } else {
                    None
                }
            })
            .or_else(|| early_argument(typer, callee, arg).map(|name| (&EARLY_ELEMENT, super::named(name))))
            .or_else(|| is_const_inside(typer, arg, is_format).then(|| (&CONST_INSIDE, Parts::default())));
        let Some((kind, parts)) = found else { continue };
        let (kind, parts) = if forwards(typer, callee, k, args) {
            (kind, parts)
        } else if std::ptr::eq(kind, &PROPERTY_RESULT) && args.len() == 2 && fixed_format(typer, callee, arg) {
            (&NAMED_OBJECT, Parts::default())
        } else {
            continue;
        };
        let span = typer.program.expr_span(arg);
        if !typer.reported_in(span.start, span.end) {
            typer.refuse(span.start, kind, parts);
            return;
        }
    }
}

pub(super) fn constructor(typer: &mut Typer, ty: QTy, args: List) {
    let Some(arg) = typer.program.list::<ExprId>(args).next().filter(|_| args.len() == 1) else { return };
    if ty.constant || typer.program.extent != Extent::Whole || own_method(typer, arg, false).is_none() {
        return;
    }
    let Some((name, field)) = later_field(typer, arg) else { return };
    let Some(class) = typer.plain_class(ty) else { return };
    if !typer.is_plain_class(class)
        || !typer.program.bases_of(class).is_empty()
        || !matches!(typer.types.kind(field.id), TyKind::Number(_))
    {
        return;
    }
    let [id] = typer.members_named(class, Symbol::CONSTRUCTOR)[..] else { return };
    let ctor = typer.program.decl(id);
    let Some(param) = typer.program.list(ctor.params).next() else { return };
    let span = typer.program.expr_span(arg);
    if ctor.kind == DeclKind::Constructor
        && ctor.body.is_some()
        && ctor.templates.len() == 1
        && ctor.params.len() == 1
        && ctor.constraint.is_none()
        && is_deduced(typer, ctor, typer.program.decl(param))
        && !typer.reported_in(span.start, span.end)
    {
        typer.refuse_name(span.start, &BELOW, name);
    }
}

fn direct_local(typer: &Typer, arg: ExprId, kind: DeclKind) -> Option<DeclId> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(arg) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    let decl = typer.program.decl(id);
    let local = decl.kind == kind && typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    if !local || path.global || part.args.is_some() || typer.crosses(scope, decl.scope, |kind| kind != ScopeKind::Block)
    {
        return None;
    }
    Some(id)
}

fn fixed_format(typer: &mut Typer, callee: ExprId, arg: ExprId) -> bool {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return false };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return false };
    let Some(node) = typer.program.list(args).next().filter(|_| args.len() == 1) else { return false };
    let value = typer.quiet(arg);
    value.place == Place::Object && !value.ty.constant && !typer.is_open(value.ty) && typer.resolve(node) == value.ty
}

fn formatted_auto(typer: &mut Typer, arg: ExprId) -> Option<(&'static Kind, Parts)> {
    if let Some(found) = formatted_binding(typer, arg) {
        return Some(found);
    }
    let decl = *typer.program.decl(direct_local(typer, arg, DeclKind::Variable)?);
    if decl.live != Live::Always || decl.flags.has(Flags::STATIC) || decl.flags.has(Flags::CONSTEXPR) {
        return None;
    }
    let TypeNode::Auto = typer.program.node(decl.ty?) else { return None };
    let Init::Value(init) = decl.init else { return None };
    if let Some(found) = formatted_binding(typer, init) {
        return Some(found);
    }
    let kind = match typer.program.expr_kind(init) {
        ExprKind::Binary { op: Op::Plus | Op::Star, left, right } => {
            let ExprKind::Literal(Literal::Number(Number::Int32, _)) = typer.program.expr_kind(left) else {
                return None;
            };
            let ExprKind::Member { arrow: false, .. } = typer.program.expr_kind(right) else { return None };
            let value = typer.quiet(right);
            if value.shape != Shape::Call || value.ty.id != QTy::number(Number::Float64).id {
                return None;
            }
            &PROPERTY_RESULT
        }
        ExprKind::Call { callee, args } => alias_result(typer, callee, args)?,
        _ => return None,
    };
    Some((kind, super::named(decl.name)))
}

fn named_object(typer: &mut Typer, arg: ExprId) -> Option<(&'static Kind, Parts)> {
    let program = &typer.program;
    if let ExprKind::Member { base, path, arrow: true } = program.expr_kind(arg) {
        let &[part] = program.path(path) else { return None };
        if part.args.is_some() || !matches!(program.expr_kind(base), ExprKind::This { .. }) {
            return None;
        }
        let object = typer.quiet(base);
        let TyKind::Pointer(to) = typer.types.kind(object.ty.id) else { return None };
        let class = typer.plain_class(to)?;
        let Member::Field { decl: Some(id), ty } = typer.member(&object, part.name, true).yes()? else { return None };
        let field = typer.program.decl(id);
        let inherited = typer.program.decl(class).inner != Some(field.scope);
        return (inherited
            && field.flags.has(Flags::STATIC)
            && field.flags.has(Flags::CONSTEXPR)
            && matches!(typer.types.kind(ty.id), TyKind::Number(_)))
        .then_some((&CONST_INSIDE, Parts::default()));
    }
    if let ExprKind::Index { base, args } = program.expr_kind(arg) {
        let key = program.list(args).next()?;
        let id = direct_local(typer, base, DeclKind::Variable)?;
        if args.len() != 1 || !matches!(program.expr_kind(key), ExprKind::Literal(Literal::Text { wide: false, .. })) {
            return None;
        }
        let ty = typer.declared(id);
        if ty.constant || !typer.is_of(ty, "json_value") {
            return None;
        }
        let value = typer.quiet(arg);
        return (value.ty == ty && value.place == Place::Object).then_some((&NAMED_OBJECT, Parts::default()));
    }
    let ExprKind::Name { path, scope } = program.expr_kind(arg) else { return None };
    if path.global {
        return None;
    }
    if let &[space, owner, member] = program.path(path) {
        let text = |name| program.tokens.names.text(name);
        if space.name != Symbol::STD
            || space.args.is_some()
            || text(owner.name) != "numeric_limits"
            || member.args.is_some()
            || text(member.name) != "is_signed"
            || typer.decls_named(Symbol::STD).next().is_some()
        {
            return None;
        }
        let node = program.list(owner.args.filter(|args| args.len() == 1)?).next()?;
        let ty = typer.resolve(node);
        return matches!(typer.types.kind(ty.id), TyKind::Number(n) if !n.is_float() && !ty.constant)
            .then_some((&CONST_INSIDE, Parts::default()));
    }
    let &[part] = program.path(path) else { return None };
    let Found::Decl(id) = program.found(arg, &typer.library) else { return None };
    let decl = *program.decl(id);
    if let Some(args) = part.args {
        if decl.kind != DeclKind::Variable
            || decl.scope != Program::FILE
            || decl.templates.len() != 1
            || args.len() != 1
            || decl.constraint.is_some()
            || decl.arguments.is_some()
            || !matches!(decl.init, Init::Value(_))
            || program.scope_of(decl.scope).named(decl.name).count() != 1
        {
            return None;
        }
        let param = program.decl(program.list(decl.templates).next()?);
        if param.kind != DeclKind::TypeParameter || param.flags.has(Flags::PACK) {
            return None;
        }
        let node = program.list(args).next()?;
        let argument = typer.resolve(node);
        let ty = typer.declared(id);
        return (matches!(typer.types.kind(argument.id), TyKind::Number(_))
            && matches!(typer.types.kind(ty.id), TyKind::Number(_)))
        .then_some((&NAMED_OBJECT, Parts::default()));
    }
    later_number(typer, &decl, scope, part.at)
}

fn later_number(typer: &mut Typer, decl: &Decl, scope: ScopeId, at: u32) -> Option<(&'static Kind, Parts)> {
    if decl.kind != DeclKind::Field || decl.at <= at || typer.is_enumerator_or_outside(decl.name) {
        return None;
    }
    let class = typer.program.scope_of(decl.scope).owner?;
    if !typer.is_plain_class(class) || decl.flags.has(Flags::STATIC) {
        return None;
    }
    let ty = typer.resolve(decl.ty?);
    if !matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
        return None;
    }
    if scope == decl.scope {
        let class_scope = typer.program.scope_of(scope);
        if class_scope.decls().any(|id| typer.program.decl(id).kind == DeclKind::Constructor) {
            return None;
        }
        let own = class_scope.decls().any(|id| {
            let field = typer.program.decl(id);
            let Init::Value(value) = field.init else { return false };
            let ExprKind::Call { args, .. } = typer.program.expr_kind(value) else { return false };
            field.kind == DeclKind::Field
                && !field.flags.has(Flags::STATIC)
                && typer.program.list::<ExprId>(args).any(|arg| typer.start(arg) == at)
        });
        return own.then_some((&BELOW_DEFAULT, super::named(decl.name)));
    }
    let mut functions = above(typer, scope, ScopeKind::Function);
    let inner = functions.next()?;
    if inner.kind == DeclKind::Lambda && inner.live == Live::WhenInstantiated {
        let method = functions.next()?;
        if method.kind == DeclKind::Function && method.live == Live::Always && method.scope == decl.scope {
            return Some((&BELOW, super::named(decl.name)));
        }
    }
    if decl.flags.has(Flags::BIT_FIELD) {
        field_problem(typer, decl, scope, at)?;
        return Some((&operators::BIT_ADDRESS, super::named(decl.name)));
    }
    None
}

fn captured_binding(typer: &Typer, expr: ExprId) -> Option<DeclId> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
    let [part] = p.path(path) else { return None };
    let Found::Decl(id) = p.found(expr, &typer.library) else { return None };
    let binding = p.decl(id);
    if binding.kind != DeclKind::Binding || path.global || part.args.is_some() {
        return None;
    }
    let TypeNode::Reference(inner, Binding::Lvalue) = p.node(binding.ty?) else { return None };
    let TypeNode::Const(_) = p.node(inner) else { return None };
    let block = p.scope_of(scope);
    let function = p.scope_of(block.parent?);
    let lambda = p.decl(function.owner?);
    if block.kind != ScopeKind::Block
        || function.kind != ScopeKind::Function
        || lambda.kind != DeclKind::Lambda
        || !lambda.params.is_empty()
        || !lambda.templates.is_empty()
        || lambda.inits.len() != 1
        || typer.crosses(lambda.scope, binding.scope, |kind| kind != ScopeKind::Block)
    {
        return None;
    }
    let capture = p.list::<ExprId>(lambda.inits).next()?;
    matches!(p.expr_kind(capture), ExprKind::Capture { name: None, value: None, by_reference: false }).then_some(id)
}

fn formatted_binding(typer: &mut Typer, expr: ExprId) -> Option<(&'static Kind, Parts)> {
    if typer.program.extent == Extent::Part {
        return None;
    }
    if let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) {
        return math_on_results(typer, callee, args).map(|name| (&MATH_RESULT, super::named(name)));
    }
    let id = direct_local(typer, expr, DeclKind::Binding).or_else(|| captured_binding(typer, expr))?;
    let range = loop_range(typer, id)?;
    let binding = *typer.program.decl(id);
    let mut node = binding.ty?;
    if let TypeNode::Reference(inner, Binding::Lvalue) = typer.program.node(node) {
        node = inner;
    }
    if let TypeNode::Const(inner) = typer.program.node(node) {
        node = inner;
    }
    if binding.live != Live::Always || typer.program.node(node) != TypeNode::Auto {
        return None;
    }
    let ExprKind::Name { path, .. } = typer.program.expr_kind(range) else { return None };
    let Found::Decl(object) = typer.program.found(range, &typer.library) else { return None };
    let decl = typer.program.decl(object);
    let local = matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function);
    if !local || typer.program.path(path).len() != 1 || !matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter) {
        return None;
    }
    let TypeNode::Named { path, scope } = typer.program.node(decl.ty?) else { return None };
    let Found::Decl(alias) = typer.program.find_path(path, scope, &typer.library) else { return None };
    let alias = typer.program.decl(alias);
    if alias.kind != DeclKind::Alias || !alias.templates.is_empty() {
        return None;
    }
    let ty = typer.declared(object);
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) else { return None };
    let plain = |&ty: &QTy| typer.is_of(ty, "std::string") || matches!(typer.types.kind(ty.id), TyKind::Number(_));
    let args = typer.types.args(args);
    if !matches!(typer.library.type_name(k), "std::map" | "std::unordered_map")
        || args.len() != 2
        || !args.iter().all(plain)
    {
        return None;
    }
    Some((&MAP_BINDING, super::named(binding.name)))
}

fn is_const_pair_part(typer: &mut Typer, expr: ExprId) -> bool {
    let Some(id) = direct_local(typer, expr, DeclKind::Binding) else { return false };
    let Some(range) = loop_range(typer, id) else { return false };
    let decl = typer.program.decl(id);
    let Some(TypeNode::Reference(inner, Binding::Lvalue)) = decl.ty.map(|node| typer.program.node(node)) else {
        return false;
    };
    if decl.live != Live::Always || !matches!(typer.program.node(inner), TypeNode::Const(_)) {
        return false;
    }
    let Some(id) = direct_local(typer, range, DeclKind::Variable) else { return false };
    let ty = typer.declared(id);
    let item = match typer.types.kind(ty.id) {
        TyKind::Array(item, _) => item,
        TyKind::Class(_, args) if typer.is_of(ty, "std::vector") => {
            let [item] = typer.types.args(args)[..] else { return false };
            item
        }
        _ => return false,
    };
    typer.is_of(item, "std::pair") && !typer.is_open(item)
}

fn math_on_results(typer: &Typer, callee: ExprId, args: List) -> Option<Symbol> {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return None };
    let &[space, part] = typer.program.path(path) else { return None };
    let Found::Library(LibraryName::Function(k)) = typer.program.found(callee, &typer.library) else { return None };
    let name = typer.library.function_name(k);
    if space.name != Symbol::STD
        || part.args.is_some()
        || !matches!((name, args.len()), ("atan2" | "hypot" | "pow" | "fmod", 2) | ("sqrt" | "sin" | "cos" | "abs", 1))
    {
        return None;
    }
    let mut bound = false;
    let mut kind = None;
    for arg in typer.program.list(args) {
        let number = match typer.program.expr_kind(arg) {
            ExprKind::Literal(Literal::Number(Number::Float64, _)) if name == "atan2" => Number::Float64,
            _ => {
                let id = direct_local(typer, arg, DeclKind::Binding)?;
                bound = true;
                typer.number_from_results(id)?
            }
        };
        if kind.replace(number).is_some_and(|prior| prior != number) {
            return None;
        }
    }
    let known =
        kind == Some(Number::Float64) || name == "atan2" && matches!(kind, Some(Number::Float32 | Number::Int64));
    (bound && known).then_some(part.name)
}

fn alias_result(typer: &Typer, callee: ExprId, args: List) -> Option<&'static Kind> {
    let program = &typer.program;
    let Found::Functions(list) = program.found(callee, &typer.library) else { return None };
    let &[id] = &list[..] else { return None };
    let function = program.decl(id);
    if function.kind != DeclKind::Function
        || program.scope_of(function.scope).kind != ScopeKind::File
        || function.templates.len() != 1
        || function.params.len() != args.len()
        || args.is_empty()
        || program.may_find_by_argument(function.name, None)
    {
        return None;
    }
    let param = program.decl(program.list(function.templates).next()?);
    if param.kind != DeclKind::TypeParameter || param.flags.has(Flags::PACK) {
        return None;
    }
    let TypeNode::Named { path, scope } = program.node(function.ty?) else { return None };
    let &[part] = program.path(path) else { return None };
    let written = part.args?;
    let is_param = |node| {
        matches!(program.node(node), TypeNode::Named { path, .. } if !path.global
            && matches!(program.path(path), [one] if one.name == param.name && one.args.is_none()))
    };
    if written.len() != 1 || !is_param(program.list(written).next()?) {
        return None;
    }
    for id in program.list::<DeclId>(function.params) {
        let arg = program.decl(id);
        if arg.flags.has(Flags::PACK) || !is_param(arg.ty?) {
            return None;
        }
    }
    let Found::Decl(id) = program.find_path(path, scope, &typer.library) else { return None };
    let alias = program.decl(id);
    if alias.kind != DeclKind::Alias || alias.templates.len() != 1 {
        return None;
    }
    let TypeNode::Named { path, .. } = program.node(alias.ty?) else { return None };
    let text = |name| program.tokens.names.text(name);
    match program.path(path) {
        [one] if Number::named(text(one.name)).is_some() => Some(&ALIAS_RESULT),
        [space, one] if space.name == Symbol::STD && text(one.name) == "conditional_t" => Some(&ALIAS_RESULT),
        _ => None,
    }
}

fn unknown_name(typer: &mut Typer, arg: ExprId, formatted: bool) -> Option<(&'static Kind, Parts)> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(arg) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    if path.global || part.args.is_some() || !is_asked(typer, ty) {
        return None;
    }
    let around = typer.program.scope_of(decl.scope);
    match decl.kind {
        DeclKind::Field => {
            let kind = field_problem(typer, &decl, scope, part.at)?;
            let hidden = typer.is_enumerator_or_outside(decl.name);
            if hidden
                && (!matches!(typer.types.kind(ty.id), TyKind::Number(_))
                    || decl.flags.has(Flags::STATIC)
                    || !unrelated_names(typer, decl.name, part.at, scope))
            {
                return None;
            }
            Some((kind, super::named(decl.name)))
        }
        DeclKind::Variable if around.kind == ScopeKind::Namespace => {
            let is_named = around.owner.is_some_and(|owner| typer.program.decl(owner).name != Symbol::NONE);
            let is_part = typer.program.extent == Extent::Part;
            let fixed = formatted
                && matches!(typer.types.kind(ty.id), TyKind::Number(_))
                && decl.templates.is_empty()
                && decl.live == Live::Always
                && typer.program.extent == Extent::Whole;
            let outside =
                fixed && around.owner.is_none() && above(typer, decl.scope, ScopeKind::Namespace).next().is_some();
            let instantiated = fixed
                && above(typer, scope, ScopeKind::Function).next().is_some_and(|function| {
                    function.kind == DeclKind::Function
                        && function.live == Live::WhenInstantiated
                        && function.scope == Program::FILE
                        && !function.templates.is_empty()
                });
            if is_part
                || !is_named && !outside
                || is_near(typer, decl.scope, scope)
                || !is_read_once(typer, scope) && !instantiated
            {
                return None;
            }
            if typer.library.has_enumerator(typer.program.tokens.names.text(decl.name)) {
                return None;
            }
            let full = typer.program.full_name(id);
            let names = [decl.name, typer.program.tokens.names.add(&full)];
            Some((&OTHER_SPACE, Parts { names, ..Parts::default() }))
        }
        _ => None,
    }
}

fn unrelated_names(typer: &Typer, name: Symbol, at: u32, scope: ScopeId) -> bool {
    if typer.program.extent == Extent::Part || typer.library.has_enumerator(typer.program.tokens.names.text(name)) {
        return false;
    }
    let mut others = typer.decls_named(name).enumerate();
    others.all(|(k, other)| {
        k < 32
            && match other.kind {
                DeclKind::Enumerator | DeclKind::Using | DeclKind::Unsure => false,
                DeclKind::Variable if typer.program.scope_of(other.scope).kind == ScopeKind::File => other.at > at,
                DeclKind::Variable if typer.program.scope_of(other.scope).kind == ScopeKind::Namespace => {
                    typer.program.scope_of(other.scope).owner.is_some_and(|owner| {
                        let space = typer.program.decl(owner);
                        space.name != Symbol::NONE
                            && !space.flags.has(Flags::INLINE)
                            && typer.program.scope_of(other.scope).opened_by.is_empty()
                            && !is_near(typer, other.scope, scope)
                    })
                }
                DeclKind::Function | DeclKind::Class | DeclKind::Field | DeclKind::Parameter => true,
                _ => !matches!(typer.program.scope_of(other.scope).kind, ScopeKind::File | ScopeKind::Namespace),
            }
    })
}

pub(super) fn deduced_from_element(typer: &mut Typer, init: Init) {
    let Init::Value(value) = init else { return };
    let ExprKind::Call { callee, args } = typer.program.expr_kind(value) else { return };
    let Found::Library(LibraryName::Function(k)) = typer.program.found(callee, &typer.library) else { return };
    let Some(arg) = typer.program.list::<ExprId>(args).next() else { return };
    let indirect = match typer.program.expr_kind(arg) {
        ExprKind::Unary { op: Op::Star, value, .. } => Some(value),
        _ => None,
    };
    let takes_element = match (typer.library.function_name(k), args.len()) {
        ("std::move", 1) => true,
        ("std::make_pair", 2) => indirect.is_some(),
        _ => false,
    };
    if !takes_element || !forwards(typer, callee, 0, args) {
        return;
    }
    let Some(base) = super::storage::back_receiver(typer, indirect.unwrap_or(arg)) else { return };
    let Some(method) = own_method(typer, base, false) else { return };
    if method.flags.has(Flags::CONST) || method.flags.has(Flags::STATIC) {
        return;
    }
    let Some((name, ty)) = later_field(typer, base) else { return };
    let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return };
    let &[element] = typer.types.args(args).as_ref() else { return };
    let TyKind::Class(Owner::Library(k), inner) = typer.types.kind(element.id) else { return };
    let known = match typer.library.type_name(k) {
        "std::unique_ptr" => true,
        "std::map" | "std::set" | "std::optional" => indirect.is_none(),
        _ => false,
    };
    let numeric = |ty: &QTy| matches!(typer.types.kind(ty.id), TyKind::Number(n) if !n.is_float());
    let types = typer.types.args(inner);
    let span = typer.program.expr_span(value);
    if known
        && typer.is_of(ty, "std::vector")
        && !types.is_empty()
        && types.iter().all(numeric)
        && !typer.reported_in(span.start, span.end)
    {
        typer.refuse(typer.start(arg), &EARLY_ELEMENT, super::named(name));
    }
}

fn early_argument(typer: &mut Typer, callee: ExprId, arg: ExprId) -> Option<Symbol> {
    let mut first = arg;
    while let ExprKind::Member { base, .. } | ExprKind::Call { callee: base, .. } = typer.program.expr_kind(first) {
        first = base;
    }
    if !is_below_early_field(typer, first) {
        return None;
    }
    let library = match typer.program.found(callee, &typer.library) {
        Found::Library(LibraryName::Function(k)) => typer.library.function_name(k),
        _ => "",
    };
    let is_local = matches!(typer.program.found(first, &typer.library), Found::Decl(id)
        if typer.program.decl(id).kind == DeclKind::Variable);
    let is_moved = matches!(library, "std::move" | "std::make_pair");
    (is_local || is_moved).then(|| early_element(typer, arg)).flatten()
}

/// `owners.back()` and `lanes[0]` above `std::vector<std::unique_ptr<T>> owners;`: the class of the element is not made yet.
fn early_element(typer: &mut Typer, expr: ExprId) -> Option<Symbol> {
    match typer.program.expr_kind(expr) {
        ExprKind::Member { base, .. } => early_element(typer, base),
        ExprKind::Unary { op: Op::Star, value, .. } => early_element(typer, value),
        ExprKind::Call { callee, .. } => {
            let ExprKind::Member { base, path, arrow } = typer.program.expr_kind(callee) else { return None };
            let &[method] = typer.program.path(path) else { return None };
            let name = typer.program.tokens.names.text(method.name).to_string();
            let own = (!arrow).then(|| early_field(typer, base)).flatten().filter(|&(_, ty)| {
                let ty = typer.types.kind(ty.id);
                matches!(ty, TyKind::Class(Owner::Library(k), _) if READERS.contains(&(typer.library.type_name(k), &name)))
            });
            match own {
                Some((field, _)) => Some(field),
                None => early_element(typer, base),
            }
        }
        ExprKind::Name { .. } => early_local(typer, expr),
        _ => None,
    }
}

pub(super) fn loop_range(typer: &Typer, id: DeclId) -> Option<ExprId> {
    let ranges = typer.loop_ranges.get_or_init(|| {
        let loops = typer.program.stmts.iter().filter_map(|&(stmt, _)| match stmt {
            StmtKind::Each { locals, range, .. } => Some((locals, range)),
            _ => None,
        });
        loops.flat_map(|(locals, range)| typer.program.list(locals).map(move |local| (local, range))).collect()
    });
    ranges.get(&id).copied()
}

fn early_local(typer: &mut Typer, name: ExprId) -> Option<Symbol> {
    let id = direct_local(typer, name, DeclKind::Variable)?;
    let decl = *typer.program.decl(id);
    let node = typer.program.node(decl.ty?);
    let TypeNode::Reference(inner, Binding::Lvalue) = node else {
        let Init::Value(value) = decl.init else { return None };
        let is_read = matches!(typer.program.expr_kind(value), ExprKind::Call { callee, .. }
            if matches!(typer.program.expr_kind(callee), ExprKind::Member { base, .. }
                if matches!(typer.program.expr_kind(base), ExprKind::Name { .. })));
        return (matches!(node, TypeNode::Auto) && !is_read).then(|| early_element(typer, value)).flatten();
    };
    if !matches!(typer.program.node(inner), TypeNode::Auto) {
        return None;
    }
    let of_array = match decl.init {
        Init::Value(value) => match typer.program.expr_kind(value) {
            ExprKind::Index { base, .. } => base,
            _ => return early_element(typer, value),
        },
        _ => {
            let mut range = loop_range(typer, id)?;
            let mut before = decl.at;
            while let Some(outer) = direct_local(typer, range, DeclKind::Variable) {
                let row = typer.program.decl(outer);
                let TypeNode::Reference(inner, Binding::Lvalue) = typer.program.node(row.ty?) else { return None };
                if row.at >= before || typer.program.node(inner) != TypeNode::Auto {
                    return None;
                }
                before = row.at;
                range = loop_range(typer, outer)?;
            }
            range
        }
    };
    let (field, ty) = early_field(typer, of_array)?;
    matches!(typer.types.kind(ty.id), TyKind::Array(..)).then_some(field)
}

/// A field declared below the method, whose elements are of a template the library cannot have used itself.
fn early_field(typer: &mut Typer, expr: ExprId) -> Option<(Symbol, QTy)> {
    later_field(typer, expr).filter(|&(_, ty)| has_new_elements(typer, ty))
}

fn later_field(typer: &mut Typer, expr: ExprId) -> Option<(Symbol, QTy)> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(expr) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let field = *typer.program.decl(id);
    if path.global || field.kind != DeclKind::Field || typer.is_enumerator_or_outside(field.name) {
        return None;
    }
    let is_plain = typer.program.scope_of(field.scope).owner.is_some_and(|class| typer.is_plain_class(class));
    if !is_plain || !std::ptr::eq(field_problem(typer, &field, scope, part.at)?, &BELOW) {
        return None;
    }
    Some((field.name, typer.declared(id)))
}

fn has_new_elements(typer: &Typer, ty: QTy) -> bool {
    let elements = match typer.types.kind(ty.id) {
        TyKind::Array(of, _) => vec![of],
        TyKind::Class(Owner::Library(_), args) => typer.types.args(args).to_vec(),
        _ => return false,
    };
    let is_new =
        |&of: &QTy| matches!(typer.types.kind(of.id), TyKind::Class(_, args) if !typer.types.args(args).is_empty());
    elements.iter().any(|of| is_new(of) && names_own_class(typer, *of))
}

fn is_below_early_field(typer: &mut Typer, name: ExprId) -> bool {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(name) else { return false };
    let classes = match &typer.early_classes {
        Some(known) => Rc::clone(known),
        None => {
            let mut classes = HashSet::default();
            for id in typer.all_decls() {
                let decl = *typer.program.decl(id);
                if decl.kind == DeclKind::Field && !classes.contains(&decl.scope) {
                    let ty = typer.declared(id);
                    if has_new_elements(typer, ty) {
                        classes.insert(decl.scope);
                    }
                }
            }
            Rc::clone(typer.early_classes.insert(Rc::new(classes)))
        }
    };
    !classes.is_empty()
        && std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent)
            .any(|scope| classes.contains(&scope))
}

fn names_own_class(typer: &Typer, ty: QTy) -> bool {
    match typer.types.kind(ty.id) {
        TyKind::Class(Owner::Script(_), _) => true,
        TyKind::Class(_, args) => typer.types.args(args).iter().any(|&of| names_own_class(typer, of)),
        TyKind::Pointer(to) => names_own_class(typer, to),
        _ => false,
    }
}

fn is_asked(typer: &Typer, ty: QTy) -> bool {
    match typer.types.kind(typer.types.referred(ty).0.id) {
        TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Parameter(_) => true,
        kind => matches!(kind, TyKind::Array(..) | TyKind::Class(..)),
    }
}

fn forwards(typer: &mut Typer, callee: ExprId, k: usize, args: List) -> bool {
    match typer.program.expr_kind(callee) {
        ExprKind::Member { base, path, arrow: false } => {
            let ty = typer.quiet(base).ty;
            if matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Script(_), _)) && args.len() == 1 {
                let Some(id) = typer.local_template_method(callee) else { return false };
                let function = typer.program.decl(id);
                let param = typer.program.list::<DeclId>(function.params).next();
                return param.is_some_and(|id| is_deduced(typer, function, typer.program.decl(id)));
            }
            let TyKind::Class(Owner::Library(class), _) = typer.types.kind(ty.id) else { return false };
            let &[part] = typer.program.path(path) else { return false };
            METHODS.contains(&(typer.library.type_name(class), typer.program.tokens.names.text(part.name)))
        }
        ExprKind::Name { path, .. } => {
            let explicit = typer.program.path(path).last().is_some_and(|part| part.args.is_some());
            match typer.program.found(callee, &typer.library) {
                Found::Library(LibraryName::Function(k)) => {
                    let names = if explicit { MAKERS } else { FUNCTIONS };
                    names.contains(&typer.library.function_name(k))
                }
                Found::Functions(list) if !explicit => {
                    let id = match list[..] {
                        [one] => one,
                        [_, _] if args.len() == 1 => {
                            let Some(arg) = typer.program.list(args).next() else { return false };
                            let Some(id) = chosen_reference(typer, &list, arg) else { return false };
                            id
                        }
                        _ => return false,
                    };
                    let function = typer.program.decl(id);
                    let param = typer.program.list::<DeclId>(function.params).nth(k);
                    param.is_some_and(|param| is_deduced(typer, function, typer.program.decl(param)))
                        || k == 0 && args.len() > 1 && forwarded_pack(typer, id, args)
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn forwarded_pack(typer: &mut Typer, id: DeclId, args: List) -> bool {
    let function = *typer.program.decl(id);
    if function.params.len() != 1 || function.templates.len() != 1 || typer.program.extent != Extent::Whole {
        return false;
    }
    let Some(arg) = typer.program.list(args).next() else { return false };
    if own_method(typer, arg, false).is_none() {
        return false;
    }
    let value = typer.quiet(arg);
    if value.place != Place::Object || !matches!(typer.types.kind(value.ty.id), TyKind::Number(_)) {
        return false;
    }
    let program = &typer.program;
    let Some(param) = program.list(function.params).next().map(|id| program.decl(id)) else { return false };
    let Some(template) = program.list(function.templates).next() else { return false };
    let Some(node) = param.ty.and_then(|node| program.expanded.get(&node)) else { return false };
    let TypeNode::Reference(inner, Binding::Rvalue) = program.node(*node) else { return false };
    let TypeNode::Named { path, scope } = program.node(inner) else { return false };
    function.scope == Program::FILE
        && function.body.is_some()
        && function.constraint.is_none()
        && !function.flags.has(Flags::SPECIALIZED)
        && !typer.returns_several(id)
        && !program.may_find_by_argument(function.name, None)
        && !typer.library.has_function(program.tokens.names.text(function.name))
        && program.scope_of(function.scope).named(function.name).count() == 1
        && program.decl(template).kind == DeclKind::TypeParameter
        && program.decl(template).flags.has(Flags::PACK)
        && param.flags.has(Flags::PACK)
        && program.find_path(path, scope, &typer.library) == Found::Decl(template)
        && program.list(args).skip(1).all(|arg| matches!(program.expr_kind(arg), ExprKind::Literal(_)))
}

fn chosen_reference(typer: &mut Typer, list: &[DeclId], arg: ExprId) -> Option<DeclId> {
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    if typer.program.decl(id).kind != DeclKind::Field {
        return None;
    }
    let value = typer.quiet(arg);
    if value.place != Place::Object || value.ty.constant || !matches!(typer.types.kind(value.ty.id), TyKind::Number(_))
    {
        return None;
    }
    for &id in list {
        let function = typer.program.decl(id);
        if function.templates.len() != 1
            || function.params.len() != 1
            || function.constraint.is_some()
            || function.body.is_none()
            || !matches!(typer.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            || typer.library.has_function(typer.program.tokens.names.text(function.name))
        {
            return None;
        }
        let param = typer.program.decl(typer.program.list(function.params).next()?);
        if !matches!(typer.program.node(param.ty?), TypeNode::Reference(..)) {
            return None;
        }
    }
    let set = typer.candidates(list, &[]);
    let call = Call { object: None, explicit: &[], args: &[value], how: How::Argument };
    let Choice::One { candidate, .. } = typer.choose(&set, call) else { return None };
    candidate.decl.filter(|_| set.complete)
}

fn is_deduced(typer: &Typer, function: &Decl, param: &Decl) -> bool {
    let Some(TypeNode::Reference(inner, Binding::Rvalue)) = param.ty.map(|ty| typer.program.node(ty)) else {
        return false;
    };
    match typer.program.node(inner) {
        TypeNode::Auto => true,
        TypeNode::Named { path, .. } => {
            let &[part] = typer.program.path(path) else { return false };
            let mut own = typer.program.list::<DeclId>(function.templates).map(|id| typer.program.decl(id));
            part.args.is_none() && own.any(|own| own.kind == DeclKind::TypeParameter && own.name == part.name)
        }
        _ => false,
    }
}

fn above(typer: &Typer, scope: ScopeId, kind: ScopeKind) -> impl Iterator<Item = Decl> + '_ {
    let scopes = std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent);
    let of_kind = scopes.map(|scope| typer.program.scope_of(scope)).filter(move |scope| scope.kind == kind);
    of_kind.filter_map(|scope| scope.owner).map(|owner| *typer.program.decl(owner))
}

fn is_near(typer: &Typer, space: ScopeId, from: ScopeId) -> bool {
    let names = |scope| {
        above(typer, scope, ScopeKind::Namespace)
            .filter_map(|space| (space.name != Symbol::NONE).then_some(space.name))
            .collect::<Vec<_>>()
    };
    names(from).ends_with(&names(space))
}

fn is_read_once(typer: &Typer, scope: ScopeId) -> bool {
    above(typer, scope, ScopeKind::Function).all(|decl| decl.live == Live::Always && decl.templates.is_empty())
}

fn field_problem(typer: &Typer, field: &Decl, scope: ScopeId, at: u32) -> Option<&'static Kind> {
    let mut lambdas = Vec::new();
    let method = above(typer, scope, ScopeKind::Function).find(|decl| {
        let is_lambda = decl.kind == DeclKind::Lambda;
        lambdas.extend(is_lambda.then_some(decl.live));
        !is_lambda
    })?;
    let in_body = method.body.is_some_and(|body| typer.program.stmts[body.0 as usize].1.start <= at);
    if !in_body || lambdas.iter().any(|&live| live != method.live) {
        return None;
    }
    if !method.templates.is_empty() && (typer.is_qualified(&method) || method.scope == field.scope) {
        return None;
    }
    if typer.is_qualified(&method) {
        let class = typer.program.scope_of(method.scope).owner.map(|class| typer.program.decl(class).scope);
        if class.is_some_and(|around| typer.program.scope_of(around).kind == ScopeKind::Class) {
            return None;
        }
        let mut inside = typer.program.scope_of(field.scope).named(method.name).map(|id| typer.program.decl(id));
        let is_own = inside.any(|decl| decl.flags.has(Flags::FORWARD));
        return (is_own || !field.flags.has(Flags::STATIC)).then_some(&OUTSIDE);
    }
    if method.scope == field.scope {
        return (field.at > at).then_some(&BELOW);
    }
    let mut around = std::iter::successors(Some(method.scope), |&scope| typer.program.scope_of(scope).parent);
    let class = typer.program.scope_of(method.scope).owner.map(|class| typer.program.decl(class));
    let is_method = class.is_some_and(|class| class.kind == DeclKind::Class);
    (is_method && !around.any(|scope| scope == field.scope)).then_some(&OF_BASE)
}

fn written_with_class(typer: &mut Typer, arg: ExprId) -> Option<(&'static Kind, Parts)> {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(arg) else { return None };
    let &[_, .., part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    if decl.kind != DeclKind::Field || part.args.is_some() || !is_asked(typer, ty) {
        return None;
    }
    let is_number = matches!(typer.types.kind(typer.types.referred(ty).0.id), TyKind::Number(_) | TyKind::Enum(_));
    let is_constant = ty.constant || decl.flags.has(Flags::CONSTEXPR);
    match decl.flags.has(Flags::STATIC) {
        false => Some((&WITH_CLASS, super::named(decl.name))),
        true if is_constant && is_number => Some((&CONSTANT_OF_CLASS, super::named(decl.name))),
        true => None,
    }
}

/// Which ways to a const value count as const for a `T&&` parameter follows no rule; these are the refused ones.
fn is_const_inside(typer: &mut Typer, arg: ExprId, is_format: bool) -> bool {
    let value = typer.quiet(arg);
    let of = typer.types.referred(value.ty).0;
    if value.place == Place::Object
        && of.constant
        && matches!(typer.types.kind(of.id), TyKind::Class(Owner::Library(_), args) if !typer.types.args(args).is_empty())
    {
        return is_read_from_own(typer, arg, false);
    }
    let is_text = matches!(typer.types.kind(of.id), TyKind::Class(Owner::Library(k), _)
        if typer.library.type_name(k) == "std::string");
    let is_pointer = is_text_pointer(typer, of);
    if !is_text && !is_pointer && !matches!(typer.types.kind(of.id), TyKind::Number(_)) {
        return false;
    }
    let ExprKind::Member { base, path, arrow } = typer.program.expr_kind(arg) else {
        if is_pointer {
            return is_format && (is_text_of_table(typer, arg) || of.constant && is_const_pair_part(typer, arg));
        }
        return is_format
            && (is_read_from_own(typer, arg, true)
                || is_const_index(typer, arg)
                || is_array_of_const_index(typer, arg)
                || of.constant && value.place == Place::Object && is_shared_array_element(typer, arg));
    };
    if path.end != path.start + 1 {
        return false;
    }
    if is_pointer {
        return is_format && !arrow && is_const_index(typer, base);
    }
    if !arrow {
        return is_format
            && (is_read_from_own(typer, base, true)
                || is_const_index(typer, base)
                || of.constant && value.shape == Shape::Field && is_const_base_field(typer, base));
    }
    let object = typer.quiet(base);
    let holder = typer.types.referred(object.ty).0;
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(holder.id) else { return false };
    let Some(&held) = typer.types.args(args).first().filter(|&&held| typer.plain_class(held).is_some()) else {
        return false;
    };
    if let ExprKind::Member { base: owner, arrow: false, .. } = typer.program.expr_kind(base) {
        return is_format
            && holder.constant
            && object.shape == Shape::Field
            && of.constant
            && typer.library.type_name(k) == "std::optional"
            && matches!(typer.program.found(owner, &typer.library), Found::Decl(id) if typer.program.decl(id).kind == DeclKind::Parameter)
            && typer.quiet(owner).ty.constant;
    }
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return false };
    let kind = typer.program.decl(id).kind;
    let is_local = matches!(kind, DeclKind::Parameter | DeclKind::Variable);
    match typer.library.type_name(k) {
        "std::optional" if is_local => holder.constant,
        "std::optional" => is_format && is_own_in_const(typer, base),
        "std::shared_ptr" if held.constant => {
            let named = is_local && loop_range(typer, id).is_none() || is_own_in_const(typer, base);
            is_local && !holder.constant || is_format && named && of.constant && value.shape == Shape::Field
        }
        _ => false,
    }
}

fn is_const_base_field(typer: &mut Typer, base: ExprId) -> bool {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return false };
    if typer.program.decl(id).flags.has(Flags::STATIC.with(Flags::MUTABLE))
        || !unknown_name(typer, base, false).is_some_and(|(kind, _)| std::ptr::eq(kind, &OF_BASE))
        || !above(typer, scope, ScopeKind::Function).next().is_some_and(|method| {
            method.kind == DeclKind::Function
                && method.live == Live::Always
                && method.flags.has(Flags::CONST)
                && method.templates.is_empty()
        })
    {
        return false;
    }
    let object = typer.quiet(base);
    object.ty.constant && typer.plain_class(object.ty).is_some()
}

fn is_shared_array_element(typer: &mut Typer, arg: ExprId) -> bool {
    let ExprKind::Index { base, args } = typer.program.expr_kind(arg) else { return false };
    let ExprKind::Member { base: owner, arrow: true, .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(owner, &typer.library) else { return false };
    let array = typer.quiet(base);
    let holder = typer.quiet(owner).ty;
    let TyKind::Class(_, parts) = typer.types.kind(holder.id) else { return false };
    args.len() == 1
        && array.shape == Shape::Field
        && array.ty.constant
        && typer.is_of(array.ty, "std::array")
        && typer.is_of(holder, "std::shared_ptr")
        && matches!(typer.types.args(parts)[..], [held] if held.constant && typer.plain_class(held).is_some())
        && matches!(typer.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter)
        && loop_range(typer, id).is_none()
}

fn is_text_pointer(typer: &Typer, ty: QTy) -> bool {
    matches!(typer.types.kind(ty.id), TyKind::Pointer(to)
        if to.constant && to.id == QTy::number(Number::Char).id)
}

fn is_text_of_table(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Index { base, .. } = typer.program.expr_kind(expr) else { return false };
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return false };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    let of = typer.types.referred(ty).0;
    match typer.types.kind(of.id) {
        TyKind::Array(..) => decl.kind == DeclKind::Variable && decl.flags.has(Flags::CONSTEXPR),
        TyKind::Class(Owner::Library(k), _) => {
            decl.kind == DeclKind::Parameter && of.constant && typer.library.type_name(k) == "std::vector"
        }
        _ => false,
    }
}

fn is_read_from_own(typer: &mut Typer, expr: ExprId, earlier: bool) -> bool {
    let ExprKind::Call { callee, .. } = typer.program.expr_kind(expr) else { return false };
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    let ty = typer.quiet(base).ty;
    let TyKind::Class(Owner::Library(k), _) = typer.types.kind(typer.types.referred(ty).0.id) else { return false };
    let reads = matches!(
        (typer.library.type_name(k), typer.program.tokens.names.text(part.name)),
        ("std::vector", "at" | "back" | "front") | ("std::map", "at")
    );
    reads && own_method(typer, base, earlier).is_some_and(|method| method.flags.has(Flags::CONST))
}

pub(super) fn is_own_in_const(typer: &Typer, expr: ExprId) -> bool {
    own_method(typer, expr, true).is_some_and(|method| method.flags.has(Flags::CONST))
}

pub(super) fn own_method(typer: &Typer, expr: ExprId, earlier: bool) -> Option<Decl> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let field = typer.program.decl(id);
    let method = above(typer, scope, ScopeKind::Function).next()?;
    let is_plain = typer.program.path(path).len() == 1
        && field.kind == DeclKind::Field
        && !field.flags.has(Flags::STATIC)
        && !field.flags.has(Flags::MUTABLE)
        && (!earlier || field.at < method.at);
    (is_plain
        && method.kind == DeclKind::Function
        && method.live == Live::Always
        && method.scope == field.scope
        && !typer.is_qualified(&method))
    .then_some(method)
}

fn is_array_of_const_index(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Index { base, .. } = typer.program.expr_kind(expr) else { return false };
    let ExprKind::Member { base: row, arrow: false, .. } = typer.program.expr_kind(base) else { return false };
    if !is_const_index(typer, row) {
        return false;
    }
    let array = typer.quiet(base);
    let element = typer.quiet(expr);
    matches!(typer.types.kind(array.ty.id), TyKind::Array(..)) && element.place == Place::Object && element.ty.constant
}

fn is_const_index(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Index { base, .. } = typer.program.expr_kind(expr) else { return false };
    let is_plain = match typer.program.expr_kind(base) {
        ExprKind::Name { .. } => matches!(typer.program.found(base, &typer.library), Found::Decl(id)
            if matches!(typer.program.decl(id).kind, DeclKind::Parameter | DeclKind::Variable)),
        ExprKind::Unary { op: Op::Star, value, .. } => matches!(typer.program.expr_kind(value), ExprKind::This { .. }),
        _ => false,
    };
    if !is_plain {
        return false;
    }
    let ty = typer.quiet(base).ty;
    let of = typer.types.referred(ty).0;
    if of.constant {
        return false;
    }
    let TyKind::Class(Owner::Script(class), args) = typer.types.kind(of.id) else { return false };
    let generic = !typer.types.args(args).is_empty();
    if !generic {
        if !typer.is_plain_class(class) {
            return false;
        }
    } else {
        let decl = typer.program.decl(class);
        if decl.templates.is_empty()
            || decl.arguments.is_some()
            || typer.is_open(of)
            || decl.inner.is_none_or(|scope| typer.program.scope_of(scope).unsure)
            || typer.program.scope_of(decl.scope).named(decl.name).count() != 1
        {
            return false;
        }
    }
    let mut own = typer.members_of(class);
    own.retain(|&id| typer.program.decl(id).kind == DeclKind::Operator(Op::Index));
    let &[one] = &own[..] else { return false };
    let decl = typer.program.decl(one);
    if !decl.templates.is_empty() || !decl.flags.has(Flags::CONST) || !typer.program.bases_of(class).is_empty() {
        return false;
    }
    if generic {
        let element = typer.quiet(expr);
        return element.ty.constant
            && element.place == Place::Object
            && matches!(typer.types.kind(element.ty.id), TyKind::Number(_));
    }
    let result = typer.declared(one);
    let (result, binding) = typer.types.referred(result);
    binding == Some(Binding::Lvalue) && result.constant
}

use super::{kinds, operators};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    BELOW "convert", "`{name}` is declared below this method, so a `T&&` parameter cannot take it here; declare it above or write `this->{name}`";
    OF_BASE "convert", "`{name}` belongs to a base class, so a `T&&` parameter cannot take it here; write `this->{name}`";
    OUTSIDE "convert", "a method defined outside of its class cannot pass its field `{name}` to a `T&&` parameter; write `this->{name}`";
    WITH_CLASS "convert", "a `T&&` parameter cannot take a field written with its class; write `this->{name}`";
    CONSTANT_OF_CLASS "convert", "a `T&&` parameter cannot take the constant `{name}` of a class; copy it to a variable first or write `{name} + 0`";
    CONST_INSIDE "convert", "a `T&&` parameter cannot take this value, because it belongs to a const object here; copy it to a variable first";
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

/// The type of `T&&` depends on what a bare name means, and the compiler asks before it has read all declarations.
pub(super) fn check(typer: &mut Typer, callee: ExprId, args: List) {
    for (k, arg) in typer.program.list::<ExprId>(args).collect::<Vec<_>>().into_iter().enumerate() {
        if operators::bit_argument(typer, callee, k, arg) {
            return;
        }
        let is_format = matches!(typer.program.found(callee, &typer.library), Found::Library(LibraryName::Function(k))
            if typer.library.function_name(k) == "std::format");
        let of_class =
            written_with_class(typer, arg).filter(|(kind, _)| is_format || !std::ptr::eq(*kind, &WITH_CLASS));
        let found = of_class
            .or_else(|| unknown_name(typer, arg))
            .or_else(|| is_const_inside(typer, arg, is_format).then(|| (&CONST_INSIDE, Parts::default())));
        let Some((kind, parts)) = found.filter(|_| forwards(typer, callee, k)) else { continue };
        let span = typer.program.expr_span(arg);
        if !typer.reported_in(span.start, span.end) {
            typer.refuse(span.start, kind, parts);
            return;
        }
    }
}

fn unknown_name(typer: &mut Typer, arg: ExprId) -> Option<(&'static Kind, Parts)> {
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
            (!typer.is_enumerator_or_outside(decl.name)).then(|| (kind, super::named(decl.name)))
        }
        DeclKind::Variable if around.kind == ScopeKind::Namespace => {
            let is_named = around.owner.is_some_and(|owner| typer.program.decl(owner).name != Symbol::NONE);
            let is_part = typer.program.extent == Extent::Part;
            if is_part || !is_named || is_near(typer, decl.scope, scope) || !is_read_once(typer, scope) {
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

fn is_asked(typer: &Typer, ty: QTy) -> bool {
    match typer.types.kind(typer.types.referred(ty).0.id) {
        TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Parameter(_) => true,
        kind => matches!(kind, TyKind::Array(..) | TyKind::Class(..)),
    }
}

fn forwards(typer: &mut Typer, callee: ExprId, k: usize) -> bool {
    match typer.program.expr_kind(callee) {
        ExprKind::Member { base, path, arrow: false } => {
            let ty = typer.quiet(base).ty;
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
                Found::Functions(list) if list.len() == 1 && !explicit => {
                    let function = typer.program.decl(list[0]);
                    let param = typer.program.list::<DeclId>(function.params).nth(k);
                    param.is_some_and(|param| is_deduced(typer, function, typer.program.decl(param)))
                }
                _ => false,
            }
        }
        _ => false,
    }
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
    let first = |scope| above(typer, scope, ScopeKind::Namespace).last().map(|space| space.name);
    first(space) == first(from)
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
    let ty = typer.quiet(arg).ty;
    let of = typer.types.referred(ty).0;
    let is_text = matches!(typer.types.kind(of.id), TyKind::Class(Owner::Library(k), _)
        if typer.library.type_name(k) == "std::string");
    let is_pointer = is_text_pointer(typer, of);
    if !is_text && !is_pointer && !matches!(typer.types.kind(of.id), TyKind::Number(_)) {
        return false;
    }
    let ExprKind::Member { base, path, arrow } = typer.program.expr_kind(arg) else {
        if is_pointer {
            return is_format && is_text_of_table(typer, arg);
        }
        return is_format && (is_read_from_own(typer, arg) || is_const_index(typer, arg));
    };
    if path.end != path.start + 1 {
        return false;
    }
    if is_pointer {
        return is_format && !arrow && is_const_index(typer, base);
    }
    if !arrow {
        return is_format && (is_read_from_own(typer, base) || is_const_index(typer, base));
    }
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return false };
    let kind = typer.program.decl(id).kind;
    let ty = typer.quiet(base).ty;
    let holder = typer.types.referred(ty).0;
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(holder.id) else { return false };
    let Some(&held) = typer.types.args(args).first().filter(|&&held| typer.plain_class(held).is_some()) else {
        return false;
    };
    let is_local = matches!(kind, DeclKind::Parameter | DeclKind::Variable);
    match typer.library.type_name(k) {
        "std::optional" if is_local => holder.constant,
        "std::optional" => is_format && is_own_in_const(typer, base),
        "std::shared_ptr" => is_local && held.constant && !holder.constant,
        _ => false,
    }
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

fn is_read_from_own(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Call { callee, .. } = typer.program.expr_kind(expr) else { return false };
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    let ty = typer.quiet(base).ty;
    let TyKind::Class(Owner::Library(k), _) = typer.types.kind(typer.types.referred(ty).0.id) else { return false };
    let reads = matches!(
        (typer.library.type_name(k), typer.program.tokens.names.text(part.name)),
        ("std::vector", "at" | "back" | "front") | ("std::map", "at")
    );
    reads && is_own_in_const(typer, base)
}

pub(super) fn is_own_in_const(typer: &Typer, expr: ExprId) -> bool {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(expr) else { return false };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return false };
    let field = typer.program.decl(id);
    let Some(method) = above(typer, scope, ScopeKind::Function).next() else { return false };
    let is_plain = typer.program.path(path).len() == 1
        && field.kind == DeclKind::Field
        && !field.flags.has(Flags::STATIC)
        && !field.flags.has(Flags::MUTABLE)
        && field.at < method.at;
    is_plain
        && method.kind == DeclKind::Function
        && method.flags.has(Flags::CONST)
        && method.live == Live::Always
        && method.scope == field.scope
        && !typer.is_qualified(&method)
}

fn is_const_index(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Index { base, .. } = typer.program.expr_kind(expr) else { return false };
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return false };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return false };
    if !matches!(typer.program.decl(id).kind, DeclKind::Parameter | DeclKind::Variable) {
        return false;
    }
    let ty = typer.quiet(base).ty;
    let of = typer.types.referred(ty).0;
    let Some(class) = typer.plain_class(of).filter(|&class| !of.constant && typer.is_plain_class(class)) else {
        return false;
    };
    let mut own = typer.members_of(class);
    own.retain(|&id| typer.program.decl(id).kind == DeclKind::Operator(Op::Index));
    let &[one] = &own[..] else { return false };
    let result = typer.declared(one);
    let (result, binding) = typer.types.referred(result);
    let decl = typer.program.decl(one);
    decl.templates.is_empty()
        && decl.flags.has(Flags::CONST)
        && binding == Some(Binding::Lvalue)
        && result.constant
        && typer.program.bases_of(class).is_empty()
}

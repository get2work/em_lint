use super::{kinds, typed, CONSTANT, DECLARATION};
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Binding, Number, Owner, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    DEFAULT_MISSING DECLARATION, "the template parameter `{name}` needs a default, because the one before it has one";
    PACK_FIRST DECLARATION, "the parameter pack `{name}` must be the last template parameter";
    CONCEPT_IN_CLASS DECLARATION, "the concept `{name}` cannot be declared inside a class";
    CONSTRAINT_ALONE DECLARATION, "`{name}` is no template, so `requires` has nothing to apply to";
    REQUIRES_NOTHING DECLARATION, "this `requires` has an empty body and asks for nothing";
    REQUIRES_NOT DECLARATION, "`!` after `requires` needs parentheses around the condition";
    NO_PRIMARY DECLARATION, "`{name}` is specialized here, but no template of this name is declared above";
    VALUE_RANGE CONSTANT, "the template argument {number} does not fit `{name}`, which is {type}";
    VALUE_WHOLE CONSTANT, "the template parameter `{name}` needs a whole number";
    ELEMENT DECLARATION, "the elements of a `std::vector` cannot be {type}";
    ELEMENT_REFERENCE DECLARATION, "`{name}` cannot hold the reference {type}";
    ELEMENT_CONST DECLARATION, "the elements of a `std::vector` cannot be `const`";
    TYPE_FOR_VALUE DECLARATION, "the template parameter `{name}` needs a value, not the type {type}";
    BARE_MEMBER DECLARATION, "the type of `{name}` lacks its template arguments, so it has no members here; write `{name2}<...>`";
    BARE DECLARATION, "class template `{name}` needs its template arguments";
    NO_TEMPLATE DECLARATION, "`{name}` is no template, so `<...>` cannot stand behind it";
    DELEGATE_ELEMENT DECLARATION, "the delegate `{name}` of a class cannot be an element here; declare it outside of the class";
}

pub(super) fn check(typer: &mut Typer) {
    for k in 0..typer.program.tokens.len() {
        let tokens = &typer.program.tokens;
        if tokens.name(k) != Some(Symbol::REQUIRES) {
            continue;
        }
        let at = tokens.get(k).at;
        if tokens.is(k + 1, Op::OpenBrace) && tokens.is(k + 2, Op::CloseBrace) {
            typer.refuse_name(at, &REQUIRES_NOTHING, Symbol::NONE);
        } else if tokens.is(k + 1, Op::Not) && k > 0 && tokens.is(k - 1, Op::Greater) {
            typer.refuse_name(at, &REQUIRES_NOT, Symbol::NONE);
        }
    }
    let is_template = |decl: &&Decl| decl.kind == DeclKind::Class && !decl.templates.is_empty();
    let templates: Vec<Symbol> = typer.program.decls.iter().filter(is_template).map(|decl| decl.name).collect();
    let mut bare: Vec<(DeclId, Symbol)> = Vec::new();
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.flags.has(Flags::SPECIALIZED) {
            primary(typer, id, &decl);
        }
        match decl.kind {
            DeclKind::Class if !decl.templates.is_empty() && !decl.flags.has(Flags::SPECIALIZED) => {
                parameters(typer, &decl);
            }
            DeclKind::Concept
                if typer.program.scope_of(decl.scope).kind == ScopeKind::Class && !is_in_template(typer, &decl) =>
            {
                typer.refuse_name(decl.at, &CONCEPT_IN_CLASS, decl.name);
            }
            DeclKind::Function if decl.templates.is_empty() && is_constrained(typer, &decl) => {
                let scope = typer.program.scope_of(decl.scope).kind;
                let free = matches!(scope, ScopeKind::File | ScopeKind::Namespace) && !typer.is_qualified(&decl);
                if free && decl.live == Live::Always && !decl.flags.has(Flags::SPECIALIZED) {
                    typer.refuse_name(decl.at, &CONSTRAINT_ALONE, decl.name);
                }
            }
            DeclKind::Variable | DeclKind::Field | DeclKind::Parameter | DeclKind::Function
                if decl.live == Live::Always && decl.templates.is_empty() =>
            {
                if let Some(ty) = decl.ty {
                    arguments(typer, ty);
                    delegates(typer, ty, false);
                }
            }
            DeclKind::Alias if decl.live == Live::Always && decl.templates.is_empty() => {
                if let Some(ty) = decl.ty {
                    delegates(typer, ty, false);
                }
            }
            DeclKind::Field => {
                let owner = typer.program.scope_of(decl.scope).owner;
                let of_template = owner.is_some_and(|owner| !typer.program.decl(owner).templates.is_empty());
                if let Some(ty) = decl.ty.filter(|_| of_template) {
                    delegates(typer, ty, false);
                }
            }
            _ => {}
        }
        if matches!(decl.kind, DeclKind::Variable | DeclKind::Field | DeclKind::Parameter | DeclKind::Function)
            && decl.live == Live::Always
            && decl.templates.is_empty()
        {
            if let Some(ty) = decl.ty.filter(|_| !templates.is_empty()) {
                if let Some((name, at)) = bare_name(typer, &templates, ty, decl.kind == DeclKind::Function) {
                    typer.refuse_name(at, &BARE, name);
                }
                bare.extend(
                    (decl.kind == DeclKind::Parameter).then(|| bare_parameter(typer, &templates, id)).flatten(),
                );
            }
        }
    }
    for k in 0..if bare.is_empty() { 0 } else { typer.program.exprs.len() } {
        let (ExprKind::Member { base, .. }, span) = typer.program.exprs[k] else { continue };
        let ExprKind::Name { .. } = typer.program.expr_kind(base) else { continue };
        let Found::Decl(id) = typer.program.found(base, &typer.library) else { continue };
        if let Some(&(_, name)) = bare.iter().find(|&&(param, _)| param == id) {
            let names = [typer.program.decl(id).name, name];
            typer.refuse(span.start, &BARE_MEMBER, Parts { names, ..Parts::default() });
        }
    }
}

fn bare_template(typer: &Typer, templates: &[Symbol], node: TypeNodeId) -> Option<(Symbol, u32)> {
    let TypeNode::Named { path, scope } = typer.program.node(node) else { return None };
    let last = *typer.program.path(path).last()?;
    if typer.program.extent == Extent::Part || last.args.is_some() || !templates.contains(&last.name) {
        return None;
    }
    let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) else { return None };
    let decl = typer.program.decl(id);
    let mut params = typer.program.list::<DeclId>(decl.templates).map(|id| typer.program.decl(id)).peekable();
    let is_whole = params.peek().is_some()
        && params
            .all(|param| param.ty.is_none_or(|_| param.kind != DeclKind::TypeParameter) && param.init == Init::None);
    let mut around = std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent);
    let is_inside = around.any(|scope| {
        typer.program.scope_of(scope).owner.is_some_and(|owner| {
            let around = typer.program.decl(owner);
            around.name == decl.name || around.flags.has(Flags::FRIEND) || !typer.program.bases_of(owner).is_empty()
        })
    });
    (decl.kind == DeclKind::Class && is_whole && !is_inside).then_some((decl.name, last.at))
}

fn bare_parameter(typer: &Typer, templates: &[Symbol], id: DeclId) -> Option<(DeclId, Symbol)> {
    let param = typer.program.decl(id);
    let mut ty = param.ty?;
    while let TypeNode::Const(inner) | TypeNode::Reference(inner, _) | TypeNode::Pointer(inner) = typer.program.node(ty)
    {
        ty = inner;
    }
    let owner = typer.program.decl(typer.program.scope_of(param.scope).owner?);
    let is_plain = owner.kind == DeclKind::Function && owner.templates.is_empty();
    bare_template(typer, templates, ty).filter(|_| is_plain).map(|(name, _)| (id, name))
}

fn bare_name(typer: &Typer, templates: &[Symbol], node: TypeNodeId, needs_whole: bool) -> Option<(Symbol, u32)> {
    match typer.program.node(node) {
        TypeNode::Const(inner) | TypeNode::Reference(inner, _) => bare_name(typer, templates, inner, false),
        TypeNode::Named { path, scope } => {
            let Some(args) = typer.program.path(path).last()?.args else {
                return bare_template(typer, templates, node).filter(|_| needs_whole);
            };
            let mut args = typer.program.list::<TypeNodeId>(args);
            let name = args.find_map(|arg| bare_name(typer, templates, arg, true))?;
            let found = typer.program.find_path(path, scope, &typer.library);
            let holds = |k| HOLDERS.contains(&typer.library.type_name(k));
            matches!(found, Found::Library(LibraryName::Type(k)) if holds(k)).then_some(name)
        }
        _ => None,
    }
}

/// Seen where the result is bound to a reference.
pub(super) fn bound_result(typer: &mut Typer, decl: &Decl) {
    let is_reference = decl.ty.map(|ty| typer.program.node(ty)).is_some_and(|ty| {
        matches!(ty, TypeNode::Reference(to, Binding::Lvalue) if !matches!(typer.program.node(to), TypeNode::Const(_)))
    });
    let Init::Value(value) = decl.init else { return };
    let ExprKind::Call { callee, .. } = typer.program.expr_kind(value) else { return };
    let ExprKind::Member { base, path, .. } = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    if !is_reference || part.args.is_none() {
        return;
    }
    let object = typer.quiet(base).ty;
    let TyKind::Class(Owner::Script(class), _) = typer.types.kind(typer.types.referred(object).0.id) else { return };
    let methods = typer.members_named(class, part.name);
    let is_plain = |&id: &DeclId| {
        let method = typer.program.decl(id);
        method.kind == DeclKind::Function && method.templates.is_empty()
    };
    if !methods.is_empty() && methods.iter().all(is_plain) {
        typer.refuse_name(part.at, &NO_TEMPLATE, part.name);
    }
}

const HOLDERS: &[&str] = &[
    "std::array",
    "std::deque",
    "std::list",
    "std::map",
    "std::optional",
    "std::pair",
    "std::queue",
    "std::shared_ptr",
    "std::stack",
    "std::tuple",
    "std::unique_ptr",
    "std::unordered_map",
    "std::variant",
    "std::vector",
];

/// The library looks for the type of its elements from the file and does not find a delegate of the class around it.
fn delegates(typer: &mut Typer, node: TypeNodeId, held: bool) {
    let (path, scope) = match typer.program.node(node) {
        TypeNode::Named { path, scope } => (path, scope),
        TypeNode::Const(inner) | TypeNode::Reference(inner, _) | TypeNode::Array(inner, _) => {
            return delegates(typer, inner, held);
        }
        TypeNode::Pointer(inner) if held => return delegates(typer, inner, held),
        _ => return,
    };
    let parts = typer.program.path(path).to_vec();
    if !held && parts.last().is_none_or(|part| part.args.is_none()) {
        return;
    }
    let found = typer.program.find_path(path, scope, &typer.library);
    match found {
        Found::Decl(id) if held => {
            let decl = *typer.program.decl(id);
            let above = std::iter::successors(Some(decl.scope), |&scope| typer.program.scope_of(scope).parent);
            let classes = above.filter(|&scope| typer.program.scope_of(scope).kind == ScopeKind::Class).count();
            let is_short = parts.len() <= classes && !typer.is_named_outside(parts[0].name);
            if decl.kind == DeclKind::Delegate && is_short {
                typer.refuse_name(parts[0].at, &DELEGATE_ELEMENT, decl.name);
            }
        }
        Found::Library(LibraryName::Type(k)) if HOLDERS.contains(&typer.library.type_name(k)) => {
            let Some(args) = parts.last().and_then(|part| part.args) else { return };
            for arg in typer.program.list::<TypeNodeId>(args).collect::<Vec<_>>() {
                delegates(typer, arg, true);
            }
        }
        _ => {}
    }
}

fn is_in_template(typer: &Typer, decl: &Decl) -> bool {
    let mut next = Some(decl.scope);
    while let Some(scope) = next {
        let here = typer.program.scope_of(scope);
        if here.owner.is_some_and(|owner| !typer.program.decl(owner).templates.is_empty()) {
            return true;
        }
        next = here.parent;
    }
    false
}

fn is_constrained(typer: &Typer, decl: &Decl) -> bool {
    let tail = typer.tail_of(decl);
    tail.is_some_and(|(start, end)| (start..end).any(|k| typer.program.tokens.name(k) == Some(Symbol::REQUIRES)))
}

fn primary(typer: &mut Typer, id: DeclId, decl: &Decl) {
    if decl.kind != DeclKind::Class || typer.is_qualified(decl) {
        return;
    }
    let scope = typer.program.scope_of(decl.scope);
    if scope.kind != ScopeKind::File || scope.unsure {
        return;
    }
    let known = scope.named(decl.name).any(|other| {
        let other_decl = typer.program.decl(other);
        other != id
            && (!other_decl.templates.is_empty() || other_decl.kind != DeclKind::Class)
            && !other_decl.flags.has(Flags::SPECIALIZED)
    });
    if !known && typer.is_whole() && !is_function_template(typer, decl) && !is_opened_template(typer, decl) {
        typer.refuse_name(decl.at, &NO_PRIMARY, decl.name);
    }
}

/// The compiler takes a function template from an inline namespace as the primary template.
fn is_function_template(typer: &Typer, decl: &Decl) -> bool {
    typer.all_decls().any(|id| {
        let other = typer.program.decl(id);
        other.kind == DeclKind::Function && other.name == decl.name && !other.templates.is_empty()
    })
}

/// A partial specialization needs the template in its own namespace, a full one does not.
fn is_opened_template(typer: &Typer, decl: &Decl) -> bool {
    let found = typer.program.find(&[decl.name], false, Program::FILE, decl.at, &typer.library);
    decl.templates.is_empty()
        && match found {
            Found::Nothing => false,
            Found::Decl(id) => typer.program.decl(id).scope != Program::FILE,
            _ => true,
        }
}

fn is_declared_before(typer: &Typer, class: &Decl) -> bool {
    let tokens = &typer.program.tokens;
    (1..tokens.len()).any(|k| {
        matches!(tokens.name(k), Some(Symbol::STRUCT | Symbol::CLASS))
            && tokens.name(k + 1) == Some(class.name)
            && tokens.is(k + 2, Op::Semicolon)
            && tokens.is(k - 1, Op::Greater)
    })
}

fn parameters(typer: &mut Typer, class: &Decl) {
    let params: Vec<Decl> = typer.program.list::<DeclId>(class.templates).map(|id| *typer.program.decl(id)).collect();
    let is_given = |param: &Decl| match param.kind {
        DeclKind::TypeParameter => param.ty.is_some(),
        _ => param.init != Init::None || param.tokens.is_some(),
    };
    for (k, param) in params.iter().enumerate() {
        if param.flags.has(Flags::PACK) {
            if k + 1 < params.len() {
                typer.refuse_name(param.at, &PACK_FIRST, param.name);
            }
            return;
        }
        if k > 0 && is_given(&params[k - 1]) && !is_given(param) && param.name != Symbol::NONE {
            if typer.program.extent != Extent::Part && !is_declared_before(typer, class) {
                typer.refuse_name(param.at, &DEFAULT_MISSING, param.name);
            }
            return;
        }
    }
}

fn arguments(typer: &mut Typer, node: TypeNodeId) {
    let path = match typer.program.node(node) {
        TypeNode::Named { path, .. } => path,
        TypeNode::Const(inner)
        | TypeNode::Pointer(inner)
        | TypeNode::Reference(inner, _)
        | TypeNode::Array(inner, _) => return arguments(typer, inner),
        _ => return,
    };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    let ty = typer.resolve(node);
    let class = match typer.types.kind(ty.id) {
        TyKind::Class(Owner::Script(class), _) => class,
        TyKind::Class(Owner::Library(k), given)
            if matches!(typer.library.type_name(k), "std::optional" | "std::unique_ptr") =>
        {
            let name = typer.library.type_name(k);
            let Some(element) = typer.types.args(given).first().copied() else { return };
            if matches!(typer.types.kind(element.id), TyKind::Reference(..)) {
                let name = typer.program.tokens.names.add(name);
                typer.refuse(typer.first_part(node).unwrap_or(0), &ELEMENT_REFERENCE, typed(element, name));
            }
            return;
        }
        TyKind::Class(Owner::Library(k), given) if typer.library.type_name(k) == "std::vector" => {
            let Some(element) = typer.types.args(given).first().copied() else { return };
            let at = typer.first_part(node).unwrap_or(0);
            if element.constant {
                typer.refuse_name(at, &ELEMENT_CONST, Symbol::NONE);
            } else if matches!(typer.types.kind(element.id), TyKind::Void | TyKind::Reference(..)) {
                typer.refuse(at, &ELEMENT, typed(element, Symbol::NONE));
            }
            return;
        }
        _ => return,
    };
    let params: Vec<DeclId> = typer.program.list(typer.program.decl(class).templates).collect();
    let args: Vec<TypeNodeId> = typer.program.list(args).collect();
    for (param, arg) in params.into_iter().zip(args) {
        let param = *typer.program.decl(param);
        if param.flags.has(Flags::PACK) {
            return;
        }
        if let TypeNode::Value(value) = typer.program.node(arg) {
            value_range(typer, param, value);
            continue;
        }
        if param.kind != DeclKind::ValueParameter {
            continue;
        }
        let given = typer.resolve(arg);
        if let (TyKind::Number(_), Some(at)) = (typer.types.kind(given.id), typer.first_part(arg)) {
            typer.refuse(at, &TYPE_FOR_VALUE, typed(given, param.name));
            return;
        }
    }
}

pub(super) fn called(typer: &mut Typer, function: DeclId, callee: ExprId) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    let params: Vec<DeclId> = typer.program.list(typer.program.decl(function).templates).collect();
    let args: Vec<TypeNodeId> = typer.program.list(args).collect();
    for (param, arg) in params.into_iter().zip(args) {
        let param = *typer.program.decl(param);
        if param.flags.has(Flags::PACK) {
            return;
        }
        if let TypeNode::Value(value) = typer.program.node(arg) {
            value_range(typer, param, value);
        }
    }
}

fn value_range(typer: &mut Typer, param: Decl, value: ExprId) {
    let Some(ty) = param.ty.filter(|_| param.kind == DeclKind::ValueParameter).map(|ty| typer.resolve(ty)) else {
        return;
    };
    let TyKind::Number(number) = typer.types.kind(ty.id) else { return };
    let values = if number == Number::Bool { Some((0, 1)) } else { range(number) };
    let Some((low, high)) = values else { return };
    let given = match typer.constant(value) {
        Some(Constant::Int(given)) => given,
        Some(Constant::Float(_)) => return typer.refuse_name(typer.start(value), &VALUE_WHOLE, param.name),
        None => return,
    };
    if given < low || given > high {
        let shown = given.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
        let parts = Parts { numbers: [shown, 0], ..typed(ty, param.name) };
        typer.refuse(typer.start(value), &VALUE_RANGE, parts);
    }
}

pub(super) fn range(number: Number) -> Option<(i128, i128)> {
    if number.is_float() || number == Number::Bool {
        return None;
    }
    let bits = number.bits();
    let signed = number.is_signed() || number == Number::Char;
    Some(if signed { (-(1 << (bits - 1)), (1 << (bits - 1)) - 1) } else { (0, (1 << bits) - 1) })
}

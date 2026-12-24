use super::{kinds, typed, CONSTANT, DECLARATION};
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Number, Owner, TyKind};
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
                }
            }
            _ => {}
        }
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

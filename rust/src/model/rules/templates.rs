use std::rc::Rc;

use super::code::is_true;
use super::{kinds, typed, CONSTANT, DECLARATION};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, Part, Path, TypeNode, TypeNodeId};
use crate::model::typer::{Fault, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    DEFAULT_MISSING DECLARATION, "the template parameter `{name}` needs a default, because the one before it has one";
    PARAMETER_TWICE DECLARATION, "the template has two parameters `{name}`";
    PACK_FIRST DECLARATION, "the parameter pack `{name}` must be the last template parameter";
    CONCEPT_IN_CLASS DECLARATION, "the concept `{name}` cannot be declared inside a class";
    CONSTRAINT_ALONE DECLARATION, "`{name}` is no template, so `requires` has nothing to apply to";
    REQUIRES_NOTHING DECLARATION, "this `requires` has an empty body and asks for nothing";
    REQUIRES_NOT DECLARATION, "`!` after `requires` needs parentheses around the condition";
    NO_PRIMARY DECLARATION, "`{name}` is specialized here, but no template of this name is declared above";
    VALUE_RANGE CONSTANT, "the template argument {number} does not fit `{name}`, which is {type}";
    VALUE_WHOLE CONSTANT, "the template parameter `{name}` needs a whole number";
    PACK_CONSTANT CONSTANT, "the template parameter pack `{name}` needs a constant of type {type} here";
    ELEMENT DECLARATION, "the elements of a `std::vector` cannot be {type}";
    ELEMENT_REFERENCE DECLARATION, "`{name}` cannot hold the reference {type}";
    ELEMENT_CONST DECLARATION, "the elements of a `std::vector` cannot be `const`";
    TYPE_FOR_VALUE DECLARATION, "the template parameter `{name}` needs a value, not the type {type}";
    BARE_MEMBER DECLARATION, "the type of `{name}` lacks its template arguments, so it has no members here; write `{name2}<...>`";
    BARE DECLARATION, "class template `{name}` needs its template arguments";
    NO_TEMPLATE DECLARATION, "`{name}` is no template, so `<...>` cannot stand behind it";
    ASSERT_FOR CONSTANT, "this `static_assert` is false for {type}";
    UNFULFILLED DECLARATION, "the constraint of the class template `{name}` does not take the arguments of {type}";
    ONLY_DECLARED DECLARATION, "the class template `{name}` is only declared, and no specialization fits these arguments";
    DELEGATE_ELEMENT DECLARATION, "the delegate `{name}` of a class cannot be an element here; declare it outside of the class";
}

impl Typer {
    fn asserts_in(&self, scope: ScopeId) -> Vec<ExprId> {
        let all = self.asserts.get_or_init(|| {
            let mut all: HashMap<ScopeId, Vec<ExprId>> = HashMap::default();
            for decl in self.program.decls.iter().filter(|decl| decl.kind == DeclKind::Assert) {
                all.entry(decl.scope).or_default().extend(decl.constraint);
            }
            Rc::new(all)
        });
        all.get(&scope).cloned().unwrap_or_default()
    }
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
        same_names(typer, &decl);
        match decl.kind {
            DeclKind::Class if decl.templates.is_empty() && decl.live == Live::Always => {
                for base in typer.program.bases_of(id).to_vec() {
                    made(typer, base.ty);
                }
            }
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
                    if decl.kind == DeclKind::Variable {
                        pack_arguments(typer, ty);
                    }
                    let container = match (decl.kind, typer.program.node(ty)) {
                        (DeclKind::Parameter | DeclKind::Function, TypeNode::Pointer(inner)) => inner,
                        _ => ty,
                    };
                    delegates(typer, container, false);
                }
            }
            DeclKind::Alias if decl.live == Live::Always && decl.templates.is_empty() => {
                if let Some(ty) = decl.ty {
                    arguments(typer, ty);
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
    "std::weak_ptr",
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
            let (decl, written) = if decl.kind == DeclKind::Alias && decl.templates.is_empty() {
                let Some(TypeNode::Named { path, scope }) = decl.ty.map(|ty| typer.program.node(ty)) else { return };
                let Found::Decl(target) = typer.program.find_path(path, scope, &typer.library) else { return };
                (*typer.program.decl(target), typer.program.path(path))
            } else {
                (decl, parts.as_slice())
            };
            if decl.kind != DeclKind::Delegate || typer.program.scope_of(decl.scope).kind != ScopeKind::Class {
                return;
            }
            let Some(first) = written.first() else { return };
            let above = std::iter::successors(Some(decl.scope), |&scope| typer.program.scope_of(scope).parent);
            let mut classes = 0;
            let mut namespaces = 0;
            for scope in above {
                let here = typer.program.scope_of(scope);
                match here.kind {
                    ScopeKind::Class => classes += 1,
                    ScopeKind::Namespace if here.owner.is_some() => namespaces += 1,
                    _ => {}
                }
            }
            let short = written.len() <= classes && !typer.is_named_outside(first.name);
            let partial = written.len() > classes
                && written.len() <= classes + namespaces
                && typer.program.extent == Extent::Whole
                && typer.program.scope_of(Program::FILE).named(first.name).next().is_none();
            if short || partial {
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

fn same_names(typer: &mut Typer, template: &Decl) {
    let program = &typer.program;
    let params = program.list::<DeclId>(template.templates).map(|id| program.decl(id));
    let params: Vec<(u32, Symbol)> = params.map(|param| (param.at, param.name)).collect();
    let is_met = |&(k, &(_, name)): &(usize, &(u32, Symbol))| {
        name != Symbol::NONE && params[..k].iter().any(|&(_, before)| before == name)
    };
    if let Some((_, &(at, name))) = params.iter().enumerate().find(is_met) {
        typer.refuse_name(at, &PARAMETER_TWICE, name);
    }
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
    if let TypeNode::Named { path, .. } = typer.program.node(node) {
        let given = typer.program.path(path).last().and_then(|part| part.args);
        for inner in given.map_or(Vec::new(), |args| typer.program.list::<TypeNodeId>(args).collect()) {
            arguments(typer, inner);
        }
    }
    let path = match typer.program.node(node) {
        TypeNode::Named { path, .. } => path,
        TypeNode::Const(inner)
        | TypeNode::Pointer(inner)
        | TypeNode::Reference(inner, _)
        | TypeNode::Array(inner, _) => return arguments(typer, inner),
        _ => return,
    };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    if let Some(part) = plain_library_type(typer, path) {
        return typer.refuse_name(part.at, &NO_TEMPLATE, part.name);
    }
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
        TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == "std::array" => {
            let Some(count) = typer.program.list::<TypeNodeId>(args).nth(1) else { return };
            let given = typer.resolve(count);
            let is_type = matches!(typer.types.kind(given.id), TyKind::Number(_) | TyKind::Class(..));
            if let Some(at) = typer.first_part(count).filter(|_| is_type) {
                let name = typer.program.tokens.names.add("N");
                typer.refuse(at, &TYPE_FOR_VALUE, typed(given, name));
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
    asserted(typer, class, (ty, node));
    constrained(typer, class, (ty, node));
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

const PLAIN_TYPES: &[&str] = &[
    "std::any",
    "std::exception",
    "std::filesystem::file_t",
    "std::runtime_error",
    "std::string",
    "std::string_view",
    "std::thread",
];

fn plain_library_type(typer: &Typer, path: Path) -> Option<Part> {
    let parts = typer.program.path(path);
    let last = *parts.last()?;
    let names: Vec<&str> = parts.iter().map(|part| typer.program.tokens.names.text(part.name)).collect();
    let full = names.join("::");
    let Some(name @ LibraryName::Type(k)) = typer.library.find(&full) else { return None };
    let is_asked = !full.contains("::") && typer.library.is_complete(name) || PLAIN_TYPES.contains(&full.as_str());
    let is_own = || typer.program.decls.iter().any(|decl| decl.name == last.name);
    (is_asked && typer.library.parameter_count(k) == (0, Some(0)) && !is_own()).then_some(last)
}

/// `Ring<6>* next;` compiles as a field.
fn is_field_of_pointers(typer: &Typer, node: TypeNodeId) -> bool {
    let points = |field: &Decl| {
        let (mut ty, mut is_pointer) = (field.ty, false);
        while let Some(id) = ty.filter(|&id| id != node) {
            ty = match typer.program.node(id) {
                TypeNode::Pointer(inner) | TypeNode::Reference(inner, _) => {
                    is_pointer = true;
                    Some(inner)
                }
                TypeNode::Const(inner) | TypeNode::Array(inner, _) => Some(inner),
                _ => None,
            };
        }
        is_pointer && ty.is_some()
    };
    typer.program.decls.iter().any(|decl| decl.kind == DeclKind::Field && points(decl))
}

fn asserted(typer: &mut Typer, class: DeclId, (ty, node): (QTy, TypeNodeId)) {
    let decl = *typer.program.decl(class);
    let Some(scope) = decl.inner.filter(|_| !decl.flags.has(Flags::SPECIALIZED) && !typer.is_open(ty)) else { return };
    for test in typer.asserts_in(scope) {
        let is_false = typer.constant_for(ty, test).is_some_and(|value| !is_true(value));
        if is_false && !is_field_of_pointers(typer, node) {
            typer.refuse(typer.start(test), &ASSERT_FOR, typed(ty.without_const(), Symbol::NONE));
        }
    }
}

pub(super) fn given(typer: &mut Typer, callee: ExprId) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    for node in typer.program.list::<TypeNodeId>(args).collect::<Vec<_>>() {
        made(typer, node);
    }
}

pub(super) fn made(typer: &mut Typer, node: TypeNodeId) {
    let mut of = node;
    while let TypeNode::Const(inner)
    | TypeNode::Pointer(inner)
    | TypeNode::Reference(inner, _)
    | TypeNode::Array(inner, _) = typer.program.node(of)
    {
        of = inner;
    }
    if !matches!(typer.program.node(of), TypeNode::Named { path, .. }
        if typer.program.path(path).last().is_some_and(|part| part.args.is_some()))
    {
        return;
    }
    delegates(typer, of, false);
    let ty = typer.resolve(of);
    if of == node && ty == QTy::UNKNOWN {
        pack_arguments(typer, node);
    }
    if let TyKind::Class(Owner::Script(class), _) = typer.types.kind(ty.id) {
        asserted(typer, class, (ty, of));
        constrained(typer, class, (ty, of));
    }
}

/// `Box<std::string>` with `template<Number T> struct Box`
fn constrained(typer: &mut Typer, class: DeclId, (ty, node): (QTy, TypeNodeId)) {
    let decl = *typer.program.decl(class);
    if decl.flags.has(Flags::SPECIALIZED) || typer.is_open(ty) || typer.program.is_specialised(class) {
        return;
    }
    if typer.fulfills(ty, &decl) == Some(false) && !is_field_of_pointers(typer, node) {
        let at = typer.first_part(node).unwrap_or(decl.at);
        typer.refuse(at, &UNFULFILLED, typed(ty.without_const(), decl.name));
    }
}

/// `Codec<bool>::encode(true)` with `template<typename T> struct Codec;` and a specialization for `int64`
pub(super) fn only_declared(typer: &mut Typer, path: Path, scope: ScopeId) {
    let whole = typer.program.extent == Extent::Whole && typer.program.unread.is_empty();
    let &[class, _] = typer.program.path(path) else { return };
    let Some(given) = class.args.filter(|_| whole && !path.global) else { return };
    let named: Vec<Decl> = typer.decls_named(class.name).copied().collect();
    let is_class = |decl: &Decl| decl.kind == DeclKind::Class && !decl.templates.is_empty() | decl.arguments.is_some();
    let is_primary = |decl: &Decl| !decl.flags.has(Flags::SPECIALIZED) && decl.arguments.is_none();
    if !named.iter().all(is_class)
        || !named.iter().any(is_primary)
        || named.iter().any(|decl| is_primary(decl) && decl.inner.is_some())
        || named.iter().any(|decl| decl.scope != named[0].scope)
        || typer.program.scope_of(named[0].scope).kind == ScopeKind::Class
        || is_open_place(typer, scope)
    {
        return;
    }
    let given: Vec<TypeNodeId> = typer.program.list(given).collect();
    let given: Vec<QTy> = given.into_iter().map(|node| typer.resolve(node)).collect();
    let is_plain = |typer: &Typer, ty: QTy| {
        let is_known = matches!(typer.types.kind(ty.id), TyKind::Number(_) | TyKind::Class(..) | TyKind::Pointer(_));
        is_known && !typer.is_open(ty)
    };
    if !given.iter().all(|&ty| is_plain(typer, ty)) {
        return;
    }
    let special: Vec<Decl> = named.iter().filter(|decl| !is_primary(decl)).copied().collect();
    if special.iter().all(|decl| differs(typer, decl, &given)) {
        typer.refuse_name(class.at, &ONLY_DECLARED, class.name);
    }
}

fn is_open_place(typer: &Typer, scope: ScopeId) -> bool {
    let mut scopes = std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent);
    scopes.any(|scope| {
        let owner = typer.program.scope_of(scope).owner.map(|owner| typer.program.decl(owner));
        owner.is_some_and(|owner| !owner.templates.is_empty() || owner.arguments.is_some())
    })
}

fn differs(typer: &mut Typer, special: &Decl, given: &[QTy]) -> bool {
    let Some(args) = special.arguments else { return false };
    let own: Vec<Symbol> =
        typer.program.list::<DeclId>(special.templates).map(|param| typer.program.decl(param).name).collect();
    let args: Vec<TypeNodeId> = typer.program.list(args).collect();
    args.len() == given.len()
        && args.into_iter().zip(given).any(|(node, given)| {
            if let TypeNode::Named { path, .. } = typer.program.node(node) {
                if matches!(typer.program.path(path), [part] if own.contains(&part.name)) {
                    return false;
                }
            }
            let ty = typer.resolve(node);
            match (typer.types.kind(ty.id), typer.types.kind(given.id)) {
                (TyKind::Class(one, _), TyKind::Class(other, _)) => one != other,
                (TyKind::Number(_), TyKind::Number(_)) => ty.id != given.id,
                (TyKind::Pointer(_), TyKind::Pointer(_)) => false,
                (TyKind::Number(_) | TyKind::Class(..) | TyKind::Pointer(_), _) => true,
                _ => false,
            }
        })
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

fn pack_arguments(typer: &mut Typer, node: TypeNodeId) {
    let TypeNode::Named { path, scope } = typer.program.node(node) else { return };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    let Found::Decl(class) = typer.program.find_path(path, scope, &typer.library) else { return };
    let decl = typer.program.decl(class);
    if decl.kind != DeclKind::Class || decl.inner.is_none() || decl.flags.has(Flags::SPECIALIZED) {
        return;
    }
    let Some(last) = typer.program.list::<DeclId>(decl.templates).last() else { return };
    let pack = *typer.program.decl(last);
    if pack.kind != DeclKind::ValueParameter || !pack.flags.has(Flags::PACK) || pack.name == Symbol::NONE {
        return;
    }
    if typer.program.is_specialised(class) || is_open_place(typer, scope) || is_in_template(typer, decl) {
        return;
    }
    let first = decl.templates.len() - 1;
    let Some(ty) = pack.ty.map(|node| typer.resolve(node)) else { return };
    if !matches!(typer.types.kind(ty.id), TyKind::Number(number) if !number.is_float()) {
        return;
    }
    let given: Vec<TypeNodeId> = typer.program.list(args).skip(first).collect();
    for arg in given {
        match typer.program.node(arg) {
            TypeNode::Named { path, .. } => {
                let &[part] = typer.program.path(path) else { continue };
                let text = typer.program.tokens.names.text(part.name);
                if let Some(number) = Number::named(text).filter(|n| n.text() == text && part.args.is_none()) {
                    return typer.refuse(part.at, &TYPE_FOR_VALUE, typed(QTy::number(number), pack.name));
                }
            }
            TypeNode::Value(value)
                if invalid_pack_constant(typer, value)
                    || ty == QTy::number(Number::Int64) && runtime_pack_argument(typer, value) =>
            {
                return typer.refuse(typer.start(value), &PACK_CONSTANT, typed(ty, pack.name));
            }
            _ => {}
        }
    }
}

fn runtime_pack_argument(typer: &Typer, expr: ExprId) -> bool {
    if typer.program.extent != Extent::Whole {
        return false;
    }
    match typer.program.expr_kind(expr) {
        ExprKind::Literal(Literal::Number(_, Some(Constant::Float(_)))) => true,
        ExprKind::Call { callee, args } if args.is_empty() => {
            let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return false };
            let &[id] = list.as_slice() else { return false };
            let decl = typer.program.decl(id);
            decl.scope == Program::FILE
                && !decl.flags.has(Flags::CONSTEXPR)
                && decl.body.is_some()
                && decl.templates.is_empty()
                && decl.params.is_empty()
                && decl.live == Live::Always
                && typer.program.scope_of(decl.scope).named(decl.name).count() == 1
        }
        _ => false,
    }
}

fn pack_global(typer: &Typer, expr: ExprId) -> Option<DeclId> {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = typer.program.decl(id);
    let global = decl.kind == DeclKind::Variable && decl.scope == Program::FILE;
    (global && part.args.is_none() && decl.flags.has(Flags::CONSTEXPR)).then_some(id)
}

fn pack_operand(typer: &Typer, expr: ExprId) -> bool {
    matches!(typer.program.expr_kind(expr), ExprKind::Literal(_)) || pack_global(typer, expr).is_some()
}

fn pack_array_element(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Index { base, .. } = typer.program.expr_kind(expr) else { return false };
    let Some(id) = pack_global(typer, base) else { return false };
    let ty = typer.declared(id);
    let TyKind::Array(element, _) = typer.types.kind(ty.id) else { return false };
    matches!(typer.types.kind(element.id), TyKind::Number(number) if !matches!(number, Number::Char | Number::Wchar))
}

fn invalid_pack_constant(typer: &mut Typer, mut expr: ExprId) -> bool {
    while let ExprKind::Cast { ty, value, .. } = typer.program.expr_kind(expr) {
        let ty = typer.resolve(ty);
        let TyKind::Number(number) = typer.types.kind(ty.id) else { return false };
        let (literal, sign) = match typer.program.expr_kind(value) {
            ExprKind::Unary { op: Op::Minus, value, .. } => (value, -1.0),
            _ => (value, 1.0),
        };
        if let ExprKind::Literal(Literal::Number(_, Some(Constant::Float(f)))) = typer.program.expr_kind(literal) {
            let Some((low, high)) = range(number) else { return false };
            return !matches!(number, Number::Char | Number::Wchar)
                && !(low..=high).contains(&((sign * f).trunc() as i128));
        }
        expr = value;
    }
    let checked = match typer.program.expr_kind(expr) {
        ExprKind::Conditional { test, yes, no } => {
            let ExprKind::Literal(Literal::Number(Number::Bool, Some(value))) = typer.program.expr_kind(test) else {
                return false;
            };
            let (chosen, other) = if is_true(value) { (yes, no) } else { (no, yes) };
            let ExprKind::Call { args, .. } = typer.program.expr_kind(chosen) else { return false };
            let literal = |id| matches!(typer.program.expr_kind(id), ExprKind::Literal(Literal::Number(_, Some(_))));
            if !literal(other) || !typer.program.list(args).all(literal) {
                return false;
            }
            chosen
        }
        _ => expr,
    };
    match typer.program.expr_kind(checked) {
        ExprKind::Call { callee, args } => {
            let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return false };
            let &[only] = list.as_slice() else { return false };
            let function = typer.program.decl(only);
            if !matches!(typer.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace)
                || !function.templates.is_empty()
                || !function.flags.has(Flags::CONSTEXPR)
                || function.params.len() != args.len()
            {
                return false;
            }
            if !typer.program.list(args).all(|arg| pack_operand(typer, arg)) {
                return false;
            }
        }
        ExprKind::Binary {
            op: Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent | Op::ShiftLeft | Op::ShiftRight,
            left,
            right,
        } => {
            if !pack_operand(typer, left) || !pack_operand(typer, right) {
                return matches!(typer.program.expr_kind(right), ExprKind::Literal(Literal::Number(..)))
                    && pack_array_element(typer, left)
                    || matches!(typer.program.expr_kind(left), ExprKind::Literal(Literal::Number(..)))
                        && pack_array_element(typer, right);
            }
        }
        ExprKind::Index { .. } => return pack_array_element(typer, expr),
        _ => return false,
    }
    matches!(typer.fault(expr), Some(Fault::Overflow(_) | Fault::Shift(..) | Fault::Zero | Fault::Range))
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

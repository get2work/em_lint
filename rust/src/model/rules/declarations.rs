use std::rc::Rc;

use super::{attributes, kinds, typed, DECLARATION};
use crate::base::{HashMap, HashSet};
use crate::model::library::{LibraryMember, LibraryName};
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprKind, List, Part, Path, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::typer::{Answer, Typer};
use crate::model::types::{Number, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    POINTER_TO_REFERENCE DECLARATION, "`{name}` names a reference, so it cannot be the target of a pointer";
    REQUIRED_AFTER_DEFAULT DECLARATION, "`{name}` needs a default value, because the parameter before it has one";
    DEFAULT_AGAIN DECLARATION, "`{name}` already has a default value in the declaration above";
    DEFAULT_OUTSIDE DECLARATION, "the default value of `{name}` belongs to the declaration in the class";
    MAIN_PARAMETERS DECLARATION, "`main` takes no parameters";
    MAIN_WORD DECLARATION, "`main` cannot be `static`, `constexpr` or deleted";
    FREE_CONST DECLARATION, "`{name}` is no member function and cannot be `const`";
    FREE_OVERRIDE DECLARATION, "`{name}` is no member function and cannot be `override`";
    FREE_FINAL DECLARATION, "`{name}` is no member function and cannot be `final`";
    FREE_VIRTUAL DECLARATION, "`{name}` is no member function and cannot be `virtual`";
    FREE_LVALUE DECLARATION, "`{name}` is no member function and cannot be `&`";
    FREE_RVALUE DECLARATION, "`{name}` is no member function and cannot be `&&`";
    CONSTINIT_AND_CONSTEXPR DECLARATION, "`constinit` and `constexpr` cannot stand in one declaration";
    VOID_FIELD DECLARATION, "`{name}` cannot have the type `void`";
    ENUM_REFERENCE DECLARATION, "the type of `{name}` must be an integer, not a reference";
    ENUM_SCOPE "redeclared", "`{name}` is declared once as `enum class` and once as `enum`";
    VARIABLE_STATIC_ADDED "redeclared", "`{name}` is declared above without `static`";
    ALIGNED_MORE DECLARATION, "`{name}` asks for an alignment of {number}, but 4096 is the largest";
    ALIGNED_POWER DECLARATION, "an alignment must be a power of two, not {number}";
    NOT_STATIC_MEMBER DECLARATION, "`{name}` is not declared in {type}";
    WORD_TWICE DECLARATION, "`{name}` appears twice in this declaration";
    CONSTEVAL_OBJECT DECLARATION, "`{name}` is no function; `consteval` applies to functions only";
    CONSTINIT_LOCAL DECLARATION, "`{name}` is a local; `constinit` needs `static` here";
    MUTABLE_LOCAL DECLARATION, "`{name}` is a local and cannot be `mutable`";
    ENUM_TYPE DECLARATION, "the type of `{name}` must be an integer, not {type}";
    VOID_PARAMETER DECLARATION, "`{name}` cannot be a parameter of type `void`";
    HOST_NAMESPACE "redeclared", "`{name}` is a namespace of the host, so nothing else can have this global name";
    HOST_ALIAS "redeclared", "`{name}` is already a global type alias";
    HOST_NAME "redeclared", "`{name}` is a function or type of the host, so this cannot have the same global name";
    OWN_NAMESPACE "redeclared", "`{name}` is already a namespace here, so nothing else can have this name";
    NAMESPACE_LATE "redeclared", "`{name}` is already a variable or function here, so no namespace can have this name";
    ENUMERATOR_NAME "redeclared", "`{name}` is also a function or type here, so no enumerator can have this name";
    HOST_ENUMERATOR "redeclared", "`{name}` is an enumerator of the host, so nothing else can have this global name";
    STATIC_ADDED "redeclared", "`{name}` is declared above without `static`";
    DELETED_LATE "redeclared", "`{name}` is declared above, so it can no longer be deleted";
    NOEXCEPT_DIFFERS "redeclared", "`{name}` is declared above with `noexcept`";
    NOEXCEPT_ADDED "redeclared", "`{name}` is declared above without `noexcept`";
    CONSTEXPR_AND_CONSTEVAL DECLARATION, "`constexpr` and `consteval` cannot stand in one declaration";
    TEMPLATE_DEFAULT_AGAIN DECLARATION, "a template parameter of `{name}` already has a default in the declaration above";
    LOCAL_TWICE "redeclared", "redefinition of {name}";
    DESTRUCTOR_DEFINED_TWICE "redeclared", "the destructor of `{name}` is defined twice";
    DEFINED_TWICE "redeclared", "`{name}` has two definitions with the same signature";
    TEMPLATE_TWICE "redeclared", "the template `{name}` is defined twice";
    TEMPLATE_DEFAULT_LATE DECLARATION, "default argument for `{name}` added after its first declaration";
    NAMESPACE_LOCAL DECLARATION, "the namespace `{name}` cannot be defined inside a function";
    NAMESPACE_IN_CLASS DECLARATION, "the namespace `{name}` cannot be defined inside a class";
    ENUM_WIDTH DECLARATION, "`{name}` has no enumerators to determine its width; specify an underlying integer type";
    ENUM_POINTER DECLARATION, "the type of `{name}` must be an integer, not a pointer";
    ENUM_DIFFERS "redeclared", "`{name}` is declared above with the type {type2}, not {type}";
    ALIAS_DIFFERS "redeclared", "`{name}` is declared above as {type2}, not {type}";
    KIND_DIFFERS "redeclared", "`{name}` is declared above as another kind: a union is no struct or class";
    PARAMETER_REUSED DECLARATION, "`{name}` is already the name of a template parameter here";
    ALIGNED_FUNCTION DECLARATION, "`{name}` is a function, so `alignas` has nothing to apply to";
    ALIGNED_LESS DECLARATION, "`{name}` needs an alignment of at least {number}, but `alignas` asks for {number2}";
    NOT_IN_NAMESPACE DECLARATION, "`{name}` is not declared in the namespace `{name2}`";
    DEFAULT_PARAMETER DECLARATION, "the default value of `{name}` cannot use the parameter `{name2}`";
}

const SPACES: usize = 256;
const FEW: usize = 8;
/// Only names the compiler refuses.
const HOST_NAMESPACES: &[&str] = &["kernel", "render", "std", "vk"];
const HOST_ENUMERATORS: &[&str] = &[
    "above_normal",
    "below_normal",
    "far",
    "highest",
    "legacy_16",
    "legacy_32",
    "long_64",
    "long_compat_16",
    "long_compat_32",
    "lowest",
    "near",
    "none",
    "normal",
    "real_16",
    "short_",
    "w16",
    "w32",
    "w64",
    "w8",
    "width_none",
];
const HOST_FUNCTIONS: &[&str] = &["hex_encode", "key_down", "print", "println"];
const HOST_TYPES: &[&str] = &["button_t", "color", "mutex", "proc_t", "ui_align", "vec2", "vec3", "vec4"];
const BEFORE: &[Symbol] = &[
    Symbol::INLINE,
    Symbol::CONSTEXPR,
    Symbol::CONSTEVAL,
    Symbol::CONSTINIT,
    Symbol::STATIC,
    Symbol::CONST,
    Symbol::VIRTUAL,
    Symbol::EXPLICIT,
];

type Twins = HashMap<(usize, bool, Rc<[QTy]>), Vec<DeclId>>;

#[derive(Default)]
struct Earlier {
    twins: HashMap<(ScopeId, Symbol), Option<Twins>>,
    spaces: HashSet<Symbol>,
    definitions: HashMap<(ScopeId, Symbol), Vec<DeclId>>,
}

pub(super) fn check(typer: &mut Typer) {
    forwards(typer);
    template_defaults(typer);
    head_conflicts(typer);
    let spaces = typer.program.decls.iter().filter(|decl| decl.kind == DeclKind::Namespace).map(|decl| decl.name);
    let mut earlier = Earlier { spaces: spaces.collect(), ..Earlier::default() };
    let mut whole = None;
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.live == Live::Always
            && matches!(decl.kind, DeclKind::Variable | DeclKind::Field)
            && typer.program.extent == Extent::Whole
            && *whole.get_or_insert_with(|| typer.is_whole())
        {
            if let Some(alias) = reference_under_pointer(typer, &decl) {
                typer.refuse_name(alias.at, &POINTER_TO_REFERENCE, alias.name);
            }
        }
        host_enumerator(typer, &decl);
        taken(typer, &decl, &earlier.spaces);
        if decl.body.is_some() && decl.live == Live::Always {
            defined_twice(typer, id, &decl, &mut earlier);
        }
        match decl.kind {
            DeclKind::Function => {
                default_order(typer, id, &decl);
                default_parameter(typer, &decl);
                parameters_reused(typer, &decl, decl.params);
                repeated_words(typer, &decl);
                template_twice(typer, id, &decl);
                if decl.live == Live::Always {
                    function(typer, id, &decl, &mut earlier);
                }
                defaults_outside(typer, &decl);
            }
            DeclKind::Constructor => {
                default_order(typer, id, &decl);
                repeated_words(typer, &decl);
            }
            DeclKind::Class => {
                template_twice(typer, id, &decl);
                fields_reused(typer, id, &decl);
            }
            DeclKind::Alias if decl.templates.is_empty() => alias_differs(typer, id, &decl),
            DeclKind::Variable => {
                repeated_words(typer, &decl);
                if decl.live == Live::Always {
                    variable(typer, id, &decl);
                } else if decl.live == Live::WhenInstantiated && template_constinit(typer, &decl) {
                    typer.refuse_name(decl.at, &CONSTINIT_LOCAL, decl.name);
                }
                parameter_reused(typer, &decl);
            }
            DeclKind::Field if decl.live == Live::Always => {
                aligned_less(typer, id, &decl);
                let head = typer.head_of(&decl);
                let tokens = &typer.program.tokens;
                if [head, head + 1].iter().all(|&k| tokens.name(k) == Some(Symbol::CONST)) {
                    typer.refuse_name(tokens.get(head + 1).at, &WORD_TWICE, Symbol::CONST);
                }
                let ty = typer.declared(id);
                if decl.name != Symbol::NONE && matches!(typer.types.kind(ty.id), TyKind::Void) {
                    typer.refuse_member_name(&decl, &VOID_FIELD);
                }
            }
            DeclKind::Enum if decl.live == Live::Always => enum_type(typer, &decl, &mut whole),
            DeclKind::Namespace => {
                let around = typer.program.scope_of(decl.scope);
                if around.kind == ScopeKind::Block {
                    typer.refuse_name(decl.at, &NAMESPACE_LOCAL, decl.name);
                } else if around.kind == ScopeKind::Class {
                    typer.refuse_name(decl.at, &NAMESPACE_IN_CLASS, decl.name);
                }
            }
            _ => {}
        }
    }
}

fn reference_under_pointer(typer: &mut Typer, decl: &Decl) -> Option<Part> {
    let TypeNode::Pointer(inner) = typer.program.node(decl.ty?) else { return None };
    let (part, ty) = container_alias(typer, inner)?;
    matches!(typer.types.kind(ty.id), TyKind::Reference(..)).then_some(part)
}

pub(super) fn container_alias(typer: &mut Typer, node: TypeNodeId) -> Option<(Part, QTy)> {
    let TypeNode::Named { path, scope } = typer.program.node(node) else { return None };
    let &[space, owner, member] = typer.program.path(path) else { return None };
    if space.name != Symbol::STD || space.args.is_some() || member.args.is_some() {
        return None;
    }
    let names = &typer.program.tokens.names;
    let alias = names.text(member.name);
    #[cfg(all(feature = "names", feature = "decl"))]
    if crate::names::is_absent(names.text(owner.name), alias, "") {
        return None;
    }
    let (method, constant) = match alias {
        "reference" => ("front", false),
        "const_reference" => ("front", true),
        "iterator" => ("begin", false),
        _ => return None,
    };
    let outer = Path { end: path.end - 1, ..path };
    let Found::Library(LibraryName::Type(k)) = typer.program.find_path(outer, scope, &typer.library) else {
        return None;
    };
    let written: Vec<_> = owner.args.into_iter().flat_map(|args| typer.program.list(args)).collect();
    let args: Vec<_> = written.into_iter().map(|arg| typer.resolve(arg)).collect();
    if args.len() != typer.library.parameter_count(k).0 || args.iter().any(|&ty| typer.is_open(ty)) {
        return None;
    }
    let Answer::Yes(LibraryMember::Methods(set)) = typer.library.member(k, &args, method, &mut typer.types) else {
        return None;
    };
    if !set.complete || set.list.iter().any(|one| one.templates != 0 || !one.on_object) {
        return None;
    }
    let choices = set.list.iter().map(|candidate| typer.types.signature(candidate.signature));
    let mut matches = choices.filter(|s| s.params.is_empty() && s.constant == constant);
    let result = matches.next()?.result;
    (matches.next().is_none() && !typer.is_open(result)).then_some((member, result))
}

fn default_order(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let params: Vec<Decl> = typer.program.list::<DeclId>(decl.params).map(|id| *typer.program.decl(id)).collect();
    let is_given = |param: &Decl| param.init != Init::None || param.tokens.is_some();
    if !decl.templates.is_empty() || decl.live != Live::Always {
        return;
    }
    let Some(first) = params.iter().position(is_given) else { return };
    let missing = params[first..].iter().find(|param| !is_given(param) && !param.flags.has(Flags::PACK));
    let Some(missing) = missing.filter(|param| param.name != Symbol::NONE) else { return };
    let scope = typer.program.scope_of(decl.scope);
    let in_class = scope.kind == ScopeKind::Class;
    if scope.kind == ScopeKind::Block || !in_class && typer.program.extent == Extent::Part {
        return;
    }
    let others = scope.named(decl.name).any(|other| {
        let other_decl = typer.program.decl(other);
        other != id && !(in_class && other_decl.params.len() != decl.params.len())
    });
    if !others && !typer.is_qualified(decl) {
        typer.refuse_member(decl, missing.at, &REQUIRED_AFTER_DEFAULT, super::named(missing.name));
    }
}

fn default_parameter(typer: &mut Typer, decl: &Decl) {
    if !decl.templates.is_empty() || decl.live != Live::Always {
        return;
    }
    let params: Vec<DeclId> = typer.program.list(decl.params).collect();
    for (k, &id) in params.iter().enumerate() {
        let param = *typer.program.decl(id);
        let Init::Value(value) = param.init else { continue };
        let read = match typer.program.expr_kind(value) {
            ExprKind::Name { .. } => value,
            ExprKind::Call { callee, args }
                if args.len() == 1
                    && decl.scope == Program::FILE
                    && decl.kind == DeclKind::Function
                    && decl.body.is_some()
                    && decl.constraint.is_none()
                    && decl.arguments.is_none()
                    && !decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED).with(Flags::VARIADIC))
                    && typer.program.extent == Extent::Whole
                    && typer.program.stuck.is_empty()
                    && typer.program.unread.is_empty() =>
            {
                let p = &typer.program;
                let ExprKind::Name { path, scope } = p.expr_kind(callee) else { continue };
                let [part] = p.path(path) else { continue };
                let Some(arg) = p.list(args).next() else { continue };
                if path.global
                    || part.args.is_some()
                    || part.name.is_reserved()
                    || !typer.clear_lookup(scope)
                    || Some(scope) != decl.inner
                    || !matches!(p.expr_kind(arg), ExprKind::Name { path, scope: inner } if !path.global
                        && scope == inner && matches!(p.path(path), [name] if name.args.is_none()))
                {
                    continue;
                }
                arg
            }
            _ => continue,
        };
        let Found::Decl(used) = typer.program.found(read, &typer.library) else { continue };
        if params[..k].contains(&used) && param.name != Symbol::NONE {
            let parts = Parts { names: [param.name, typer.program.decl(used).name], ..Parts::default() };
            let before = typer.reports.len();
            typer.refuse_member(decl, param.at, &DEFAULT_PARAMETER, parts);
            if read != value {
                typer.mark_statement(before, decl.at);
            }
            return;
        }
    }
}

fn repeated_words(typer: &mut Typer, decl: &Decl) {
    let tokens = &typer.program.tokens;
    let mut seen: Vec<Symbol> = Vec::new();
    let mut k = typer.head_of(decl);
    while let Some(word) = tokens.name(k).filter(|word| BEFORE.contains(word)) {
        let at = tokens.get(k).at;
        let twice = seen.contains(&word);
        seen.push(word);
        let both = |other| seen.contains(&Symbol::CONSTEXPR) && seen.contains(&other);
        let kind = if twice {
            &WORD_TWICE
        } else if both(Symbol::CONSTEVAL) {
            &CONSTEXPR_AND_CONSTEVAL
        } else if both(Symbol::CONSTINIT) {
            &CONSTINIT_AND_CONSTEXPR
        } else {
            k += 1;
            continue;
        };
        if !typer.reported_in(at, at) {
            typer.refuse_name(at, kind, word);
        }
        return;
    }
    if decl.kind != DeclKind::Function || !decl.flags.has(Flags::OVERRIDE) && !decl.flags.has(Flags::FINAL) {
        return;
    }
    let Some((start, end)) = typer.tail_of(decl) else { return };
    for word in [Symbol::OVERRIDE, Symbol::FINAL] {
        let tokens = &typer.program.tokens;
        if let Some(second) = (start..end).filter(|&k| tokens.name(k) == Some(word)).nth(1) {
            typer.refuse_name(tokens.get(second).at, &WORD_TWICE, word);
        }
    }
}

fn function(typer: &mut Typer, id: DeclId, decl: &Decl, earlier: &mut Earlier) {
    let has = |flag| decl.flags.has(flag);
    let scope = typer.program.scope_of(decl.scope);
    let (kind, owner) = (scope.kind, scope.owner);
    let outside = typer.is_qualified(decl);
    for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
        let one = *typer.program.decl(param);
        let ty = typer.declared(param);
        if one.name != Symbol::NONE && matches!(typer.types.kind(ty.id), TyKind::Void) {
            typer.refuse_member(decl, one.at, &VOID_PARAMETER, super::named(one.name));
        }
    }
    if aligned(typer, decl).is_some_and(|number| number > 0) {
        typer.refuse_member_name(decl, &ALIGNED_FUNCTION);
    }
    if !matches!(kind, ScopeKind::File | ScopeKind::Namespace) {
        return;
    }
    if decl.kind != DeclKind::Function || has(Flags::FRIEND) {
        return;
    }
    if outside {
        let missing = kind == ScopeKind::Namespace && !scope_has(typer, decl) && typer.is_whole();
        if let Some(space) = owner.filter(|_| missing && decl.templates.is_empty()) {
            let parts = Parts { names: [decl.name, typer.program.decl(space).name], ..Parts::default() };
            typer.refuse(decl.at, &NOT_IN_NAMESPACE, parts);
        }
        return;
    }
    if decl.name == Symbol::MAIN && decl.scope == Program::FILE && decl.templates.is_empty() {
        if !decl.params.is_empty() {
            typer.refuse_name(decl.at, &MAIN_PARAMETERS, decl.name);
        } else if has(Flags::STATIC) || has(Flags::CONSTEXPR) || has(Flags::DELETED) {
            typer.refuse_name(decl.at, &MAIN_WORD, decl.name);
        }
    }
    let words = [
        (Flags::CONST, &FREE_CONST),
        (Flags::OVERRIDE, &FREE_OVERRIDE),
        (Flags::FINAL, &FREE_FINAL),
        (Flags::VIRTUAL, &FREE_VIRTUAL),
        (Flags::LVALUE_ONLY, &FREE_LVALUE),
        (Flags::RVALUE_ONLY, &FREE_RVALUE),
    ];
    if let Some((_, wrong)) = words.iter().find(|(flag, _)| has(*flag)) {
        typer.refuse_name(decl.at, wrong, decl.name);
    }
    if decl.templates.is_empty() {
        against_earlier(typer, id, decl, earlier);
    }
}

fn scope_has(typer: &Typer, decl: &Decl) -> bool {
    let (mut open, mut met) = (vec![decl.scope], HashSet::default());
    while let Some(scope) = open.pop().filter(|_| met.len() < SPACES) {
        let here = typer.program.scope_of(scope);
        if here.named(decl.name).next().is_some() {
            return true;
        }
        open.extend(here.opened.iter().map(|&(inner, _)| inner).filter(|&inner| met.insert(inner)));
    }
    let tokens = &typer.program.tokens;
    let space = typer.program.scope_of(decl.scope).owner.map(|owner| typer.program.decl(owner).name);
    let is_written = |k: u32| {
        let body = tokens.name(k) == space && tokens.is(k + 1, Op::OpenBrace);
        let close = tokens.partner(k + 1).filter(|_| body);
        close.is_some_and(|close| typer.is_written_in((k + 1, close), decl.name))
    };
    met.len() >= SPACES || space.is_some() && (0..tokens.len()).any(is_written)
}

fn known_parameters(typer: &mut Typer, id: DeclId) -> Option<(usize, bool, Rc<[QTy]>)> {
    let Answer::Yes(signature) = typer.signature(id) else { return None };
    let signature = typer.types.signature(signature);
    let is_closed = signature.params.iter().all(|&param| !typer.is_open(param));
    let params = signature.params.iter().map(|param| param.without_const()).collect();
    is_closed.then(|| (typer.program.decl(id).params.len(), signature.variadic, params))
}

fn twins_of(typer: &mut Typer, scope: ScopeId, name: Symbol) -> Option<Twins> {
    let mut all: Vec<DeclId> = typer.program.scope_of(scope).named(name).collect();
    if all.len() <= FEW {
        return None;
    }
    all.retain(|&id| typer.program.decl(id).kind == DeclKind::Function);
    let mut twins = Twins::default();
    for id in all {
        if let Some(key) = known_parameters(typer, id) {
            if key.0 != key.2.len() {
                return None;
            }
            twins.entry(key).or_default().push(id);
        }
    }
    Some(twins)
}

fn against_earlier(typer: &mut Typer, id: DeclId, decl: &Decl, known: &mut Earlier) {
    let place = (decl.scope, decl.name);
    if !known.twins.contains_key(&place) {
        let twins = twins_of(typer, decl.scope, decl.name);
        known.twins.insert(place, twins);
    }
    let earlier: Vec<DeclId> = match &known.twins[&place] {
        Some(twins) => {
            let same = known_parameters(typer, id).and_then(|key| twins.get(&key));
            same.into_iter().flatten().copied().filter(|&other| other < id).collect()
        }
        None => typer.program.scope_of(decl.scope).named(decl.name).filter(|&other| other < id).collect(),
    };
    for other in earlier {
        let before = *typer.program.decl(other);
        let compares = before.kind == DeclKind::Function
            && before.at < decl.at
            && before.templates.is_empty()
            && !before.flags.has(Flags::FRIEND);
        if !compares || typer.same_parameters(id, other) != Some(true) {
            continue;
        }
        if decl.flags.has(Flags::STATIC) && !before.flags.has(Flags::STATIC) {
            typer.refuse_name(decl.at, &STATIC_ADDED, decl.name);
        } else if decl.flags.has(Flags::DELETED) {
            typer.refuse_name(decl.at, &DELETED_LATE, decl.name);
        } else if typer.noexcept(&before) == Some(true) && typer.noexcept(decl) == Some(false) {
            typer.refuse_name(decl.at, &NOEXCEPT_DIFFERS, decl.name);
        } else if typer.noexcept(&before) == Some(false) && typer.noexcept(decl) == Some(true) {
            typer.refuse_name(decl.at, &NOEXCEPT_ADDED, decl.name);
        } else {
            default_again(typer, &before, decl);
        }
        return;
    }
}

pub(super) fn default_again(typer: &mut Typer, before: &Decl, decl: &Decl) {
    let params: Vec<(DeclId, DeclId)> =
        typer.program.list(before.params).zip(typer.program.list(decl.params)).collect();
    for (old, new) in params {
        let (old, new) = (*typer.program.decl(old), *typer.program.decl(new));
        if old.init != Init::None && new.init != Init::None {
            typer.refuse_name(new.at, &DEFAULT_AGAIN, new.name);
            return;
        }
    }
}

fn defaults_outside(typer: &mut Typer, decl: &Decl) {
    let scope = typer.program.scope_of(decl.scope);
    let of_template = scope.kind == ScopeKind::Class
        && scope.owner.is_some_and(|class| !typer.program.decl(class).templates.is_empty());
    if !of_template || !typer.is_qualified(decl) || !scope_has(typer, decl) {
        return;
    }
    let given = typer.program.list::<DeclId>(decl.params).find(|&id| typer.program.decl(id).init != Init::None);
    if let Some(param) = given {
        let param = *typer.program.decl(param);
        typer.refuse_name(param.at, &DEFAULT_OUTSIDE, param.name);
    }
}

fn defined_twice(typer: &mut Typer, id: DeclId, decl: &Decl, earlier: &mut Earlier) {
    if !decl.templates.is_empty()
        || decl.constraint.is_some()
        || decl.flags.has(Flags::SPECIALIZED)
        || decl.flags.has(Flags::FRIEND)
    {
        return;
    }
    let scope = typer.program.scope_of(decl.scope);
    let name = if decl.scope == Program::FILE
        && matches!(decl.kind, DeclKind::Operator(_))
        && !typer.is_qualified(decl)
        && typer.program.extent == Extent::Whole
        && scope.named(Symbol::MAIN).next().is_some()
    {
        decl.name
    } else {
        let Some(owner) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return };
        if !typer.is_plain_class(owner) || typer.program.decl(owner).scope != Program::FILE {
            return;
        }
        match decl.kind {
            DeclKind::Constructor if !decl.params.is_empty() => typer.program.decl(owner).name,
            DeclKind::Destructor => typer.program.decl(owner).name,
            DeclKind::Function if typer.is_qualified(decl) => decl.name,
            DeclKind::Operator(_) => decl.name,
            _ => return,
        }
    };
    let group = earlier.definitions.entry((decl.scope, decl.name)).or_default();
    for &other in group.iter() {
        let before = *typer.program.decl(other);
        if before.kind != decl.kind || before.at >= decl.at {
            continue;
        }
        if decl.kind == DeclKind::Destructor {
            if typer.is_qualified(decl) {
                typer.refuse_name(decl.at, &DESTRUCTOR_DEFINED_TWICE, name);
            }
            return;
        }
        if same_head(typer, &before, decl) && typer.same_parameters(id, other) == Some(true) {
            typer.refuse_name(decl.at, &DEFINED_TWICE, name);
            return;
        }
    }
    if group.len() < FEW {
        group.push(id);
    }
}

fn template_twice(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let is_defined = |decl: &Decl| match decl.kind {
        DeclKind::Class => decl.inner.is_some() && !decl.flags.has(Flags::INCOMPLETE),
        _ => decl.body.is_some(),
    };
    let free = matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
    let special = decl.flags.has(Flags::SPECIALIZED);
    if decl.templates.is_empty() || !is_defined(decl) || special || !free || typer.is_qualified(decl) {
        return;
    }
    let earlier: Vec<DeclId> =
        typer.program.scope_of(decl.scope).named(decl.name).filter(|&other| other < id).collect();
    for other in earlier {
        let before = *typer.program.decl(other);
        let compares = before.kind == decl.kind
            && !before.templates.is_empty()
            && is_defined(&before)
            && !before.flags.has(Flags::SPECIALIZED);
        if compares && same_head(typer, &before, decl) {
            typer.refuse_name(decl.at, &TEMPLATE_TWICE, decl.name);
            return;
        }
        if decl.kind == DeclKind::Function
            && before.kind == decl.kind
            && before.flags.has(Flags::FORWARD)
            && added_default(typer, other, id)
        {
            typer.refuse_name(decl.at, &TEMPLATE_DEFAULT_LATE, decl.name);
            return;
        }
    }
}

fn added_default(typer: &mut Typer, first: DeclId, next: DeclId) -> bool {
    let (a, b) = (*typer.program.decl(first), *typer.program.decl(next));
    let plain = |decl: &Decl| {
        decl.constraint.is_none()
            && !decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            && typer.program.list(decl.templates).all(|id| {
                let param = typer.program.decl(id);
                param.kind == DeclKind::TypeParameter
                    && param.constraint.is_none()
                    && param.templates.is_empty()
                    && !param.flags.has(Flags::PACK)
            })
    };
    if a.templates.len() != b.templates.len() || a.params.len() != b.params.len() || !plain(&a) || !plain(&b) {
        return false;
    }
    let (Answer::Yes(left), Answer::Yes(right)) = (typer.signature(first), typer.signature(next)) else {
        return false;
    };
    let (left, right) = (typer.types.signature(left), typer.types.signature(right));
    let known = |ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Parameter(_) | TyKind::Number(_) | TyKind::Void);
    left.required > right.required
        && left.params == right.params
        && left.result == right.result
        && !left.variadic
        && !right.variadic
        && known(left.result)
        && left.params.iter().copied().all(known)
}

fn same_head(typer: &Typer, left: &Decl, right: &Decl) -> bool {
    let tokens = &typer.program.tokens;
    if left.templates.len() != right.templates.len() || left.params.len() != right.params.len() {
        return false;
    }
    let of = |decl: &Decl| -> Vec<Symbol> {
        let own = typer.program.list::<DeclId>(decl.templates).chain(typer.program.list(decl.params));
        own.map(|id| typer.program.decl(id).name).collect()
    };
    let renamed: Vec<(Symbol, Symbol)> = of(left).into_iter().zip(of(right)).collect();
    let (mut a, mut b) = (typer.head_of(left), typer.head_of(right));
    // Behind `requires(T a) { ... }` the head begins too late to show what the two require.
    let is_whole = |decl: &Decl, head: u32| decl.constraint.is_none() || tokens.name(head) == Some(Symbol::TEMPLATE);
    if !is_whole(left, a) || !is_whole(right, b) {
        return false;
    }
    let opens_body = |decl: &Decl, k| {
        decl.kind == DeclKind::Class || decl.tokens.is_some_and(|(_, close)| tokens.partner(k) == Some(close))
    };
    loop {
        let (one, two) = (tokens.get(a).kind, tokens.get(b).kind);
        let equal = match (one, two) {
            (TokenKind::Name(a), TokenKind::Name(b)) => match renamed.iter().find(|(old, _)| *old == a) {
                Some(&(_, new)) => new == b,
                None => a == b && !renamed.iter().any(|&(_, new)| new == b),
            },
            _ => one == two && (matches!(one, TokenKind::Op(_)) || typer.text_of(a) == typer.text_of(b)),
        };
        if !equal || one == TokenKind::End {
            return false;
        }
        if matches!(one, TokenKind::Op(Op::OpenBrace)) {
            let (body_a, body_b) = (opens_body(left, a), opens_body(right, b));
            if body_a || body_b {
                return body_a && body_b;
            }
        }
        (a, b) = (a + 1, b + 1);
    }
}

fn aligned(typer: &Typer, decl: &Decl) -> Option<i64> {
    let head = typer.head_of(decl);
    let tokens = &typer.program.tokens;
    let starts =
        typer.text_of(head) == "alignas" && tokens.is(head + 1, Op::OpenParen) && tokens.is(head + 3, Op::CloseParen);
    typer.number_at(head + 2).filter(|_| starts)
}

fn alias_differs(typer: &mut Typer, id: DeclId, decl: &Decl) {
    if decl.name == Symbol::NONE || typer.program.scope_of(decl.scope).kind == ScopeKind::Class {
        return;
    }
    let earlier = typer.program.scope_of(decl.scope).named(decl.name).find(|&other| {
        let other_decl = typer.program.decl(other);
        other < id && other_decl.kind == decl.kind && other_decl.templates.is_empty()
    });
    let Some(before) = earlier.and_then(|other| typer.program.decl(other).ty) else { return };
    let Some(own) = decl.ty else { return };
    const BODIES: [Symbol; 5] = [Symbol::IF, Symbol::ELSE, Symbol::FOR, Symbol::WHILE, Symbol::DO];
    if typer.program.tokens.name(typer.head_of(decl)).is_some_and(|word| BODIES.contains(&word)) {
        return;
    }
    let (before, own) = (typer.resolve(before), typer.resolve(own));
    if !typer.is_open(before) && !typer.is_open(own) && before != own {
        let parts = Parts { types: [Some(own), Some(before)], ..super::named(decl.name) };
        refuse_local_declaration(typer, decl, &ALIAS_DIFFERS, parts);
    }
}

fn parameters_reused(typer: &mut Typer, decl: &Decl, params: List) {
    let mut own: Vec<Symbol> =
        typer.program.list::<DeclId>(decl.templates).map(|id| typer.program.decl(id).name).collect();
    let scope = typer.program.scope_of(decl.scope);
    if let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) {
        let class = *typer.program.decl(class);
        let around: Vec<Symbol> =
            typer.program.list::<DeclId>(class.templates).map(|id| typer.program.decl(id).name).collect();
        for param in typer.program.list::<DeclId>(decl.templates).collect::<Vec<_>>() {
            let param = *typer.program.decl(param);
            if param.name != Symbol::NONE && around.contains(&param.name) && !typer.is_qualified(decl) {
                typer.refuse_name(param.at, &PARAMETER_REUSED, param.name);
            }
        }
        if !typer.is_qualified(decl) {
            own.extend(around);
        }
    }
    for param in typer.program.list::<DeclId>(params).collect::<Vec<_>>() {
        let param = *typer.program.decl(param);
        if param.name != Symbol::NONE && own.contains(&param.name) {
            typer.refuse_name(param.at, &PARAMETER_REUSED, param.name);
        }
    }
}

fn fields_reused(typer: &mut Typer, id: DeclId, decl: &Decl) {
    for param in typer.program.list::<DeclId>(decl.templates).collect::<Vec<_>>() {
        let name = typer.program.decl(param).name;
        for member in typer.members_named(id, name) {
            let member = *typer.program.decl(member);
            let hides = matches!(member.kind, DeclKind::Field | DeclKind::Class | DeclKind::Alias | DeclKind::Enum);
            if hides && name != Symbol::NONE {
                typer.refuse_name(member.at, &PARAMETER_REUSED, name);
            }
        }
    }
}

fn parameter_reused(typer: &mut Typer, decl: &Decl) {
    if typer.program.scope_of(decl.scope).kind != ScopeKind::Block || decl.name == Symbol::NONE {
        return;
    }
    let mut next = Some(decl.scope);
    while let Some(scope) = next {
        let scope = typer.program.scope_of(scope);
        let is_parameter = scope
            .named(decl.name)
            .any(|id| matches!(typer.program.decl(id).kind, DeclKind::TypeParameter | DeclKind::ValueParameter));
        if is_parameter {
            typer.refuse_name(decl.at, &PARAMETER_REUSED, decl.name);
            return;
        }
        next = scope.parent;
    }
}

fn host_enumerator(typer: &mut Typer, decl: &Decl) {
    let defines = match decl.kind {
        DeclKind::Function => decl.templates.is_empty() && (decl.body.is_some() || !decl.flags.has(Flags::EXTERN)),
        DeclKind::Variable => decl.templates.is_empty(),
        DeclKind::Alias => decl.templates.is_empty(),
        DeclKind::Enum => decl.flags.has(Flags::SCOPED),
        DeclKind::Class => is_global_definition(decl),
        _ => false,
    };
    let global = decl.scope == Program::FILE && !typer.is_qualified(decl) && !decl.flags.has(Flags::FRIEND);
    if defines && global && HOST_ENUMERATORS.contains(&typer.program.tokens.names.text(decl.name)) {
        typer.refuse_name(decl.at, &HOST_ENUMERATOR, decl.name);
    }
}

fn taken(typer: &mut Typer, decl: &Decl, spaces: &HashSet<Symbol>) {
    let owner = typer.program.scope_of(decl.scope).owner.map(|owner| *typer.program.decl(owner));
    let of_plain_enum = decl.kind == DeclKind::Enumerator && owner.is_some_and(|owner| !owner.flags.has(Flags::SCOPED));
    if decl.flags.has(Flags::FRIEND) || decl.flags.has(Flags::EXTERN) || typer.is_qualified(decl) {
        return;
    }
    let around = match owner.filter(|_| decl.kind == DeclKind::Enumerator) {
        Some(owner) if of_plain_enum => owner.scope,
        Some(_) => return,
        None => decl.scope,
    };
    if around != Program::FILE {
        return own_name_taken(typer, decl, around);
    }
    let text = typer.program.tokens.names.text(decl.name);
    let function = HOST_FUNCTIONS.contains(&text);
    let of_host = function || HOST_TYPES.contains(&text);
    let gui_type = matches!(text, "list_t" | "table_t");
    let own_enum = typer.program.scope_of(decl.scope).owner;
    let same = |fits: fn(&Decl) -> bool, before: bool| {
        typer.program.scope_of(Program::FILE).named(decl.name).any(|id| {
            let other = typer.program.decl(id);
            fits(other) && own_enum != Some(id) && !typer.is_qualified(other) && (!before || other.at < decl.at)
        })
    };
    let kind = match decl.kind {
        DeclKind::Enumerator if HOST_ENUMERATORS.contains(&text) => &HOST_ENUMERATOR,
        DeclKind::Enumerator | DeclKind::Namespace if of_host => &HOST_NAME,
        DeclKind::Enumerator if same(collides_with_enumerator, false) => &ENUMERATOR_NAME,
        DeclKind::Enumerator
            if owner.is_some_and(|defined| {
                let k = typer.token_of(&defined);
                defined.name == decl.name
                    && typer.program.tokens.is(k + 1, Op::Colon)
                    && typer.program.tokens.is(k + 3, Op::Semicolon)
            }) =>
        {
            &ENUMERATOR_NAME
        }
        DeclKind::Namespace if same(|other| other.kind == DeclKind::Variable || is_plain_function(other), true) => {
            &NAMESPACE_LATE
        }
        DeclKind::Alias if of_host || gui_type => &HOST_NAME,
        DeclKind::Class if is_global_definition(decl) && text == "nullptr_t" => &HOST_ALIAS,
        DeclKind::Class if is_global_definition(decl) && (HOST_TYPES.contains(&text) || gui_type) => &HOST_NAME,
        DeclKind::Alias if HOST_NAMESPACES.contains(&text) => &HOST_NAMESPACE,
        DeclKind::Function if HOST_NAMESPACES.contains(&text) => &HOST_NAMESPACE,
        DeclKind::Enum if decl.flags.has(Flags::SCOPED) && HOST_NAMESPACES.contains(&text) => &HOST_NAMESPACE,
        _ if is_global_definition(decl) && HOST_NAMESPACES.contains(&text) => &HOST_NAMESPACE,
        _ if spaces.contains(&decl.name)
            && (is_named_object(decl) || is_function_template(decl))
            && same(|other| other.kind == DeclKind::Namespace, true) =>
        {
            &OWN_NAMESPACE
        }
        _ => return,
    };
    if !typer.reported_in(decl.at, decl.at) {
        typer.refuse_name(decl.at, kind, decl.name);
    }
}

fn own_name_taken(typer: &mut Typer, decl: &Decl, around: ScopeId) {
    let scope = typer.program.scope_of(around);
    let kind = match (scope.kind, decl.kind) {
        (ScopeKind::Namespace | ScopeKind::Class, DeclKind::Enumerator) => {
            let taken = scope.named(decl.name).any(|id| {
                let other = typer.program.decl(id);
                is_plain_function(other) && !typer.is_qualified(other)
            });
            taken.then_some(&ENUMERATOR_NAME)
        }
        (ScopeKind::Namespace, DeclKind::Variable) => {
            let taken = scope.named(decl.name).any(|id| {
                let other = typer.program.decl(id);
                other.kind == DeclKind::Namespace && other.at < decl.at
            });
            taken.then_some(&OWN_NAMESPACE)
        }
        _ => None,
    };
    if let Some(kind) = kind.filter(|_| !typer.reported_in(decl.at, decl.at)) {
        typer.refuse_member_name(decl, kind);
    }
}

fn is_plain_function(decl: &Decl) -> bool {
    let free = !decl.flags.has(Flags::SPECIALIZED) && !decl.flags.has(Flags::FRIEND);
    decl.kind == DeclKind::Function && decl.templates.is_empty() && free
}

fn is_function_template(decl: &Decl) -> bool {
    let free = !decl.flags.has(Flags::SPECIALIZED) && !decl.flags.has(Flags::FRIEND);
    decl.kind == DeclKind::Function && !decl.templates.is_empty() && decl.body.is_some() && free
}

fn collides_with_enumerator(decl: &Decl) -> bool {
    is_plain_function(decl)
        || decl.kind == DeclKind::Alias && decl.templates.is_empty()
        || decl.kind == DeclKind::Enum
        || decl.kind == DeclKind::Class && is_global_definition(decl)
}

fn is_named_object(decl: &Decl) -> bool {
    is_global_definition(decl)
        || decl.kind == DeclKind::Alias && decl.templates.is_empty()
        || decl.kind == DeclKind::Enum && decl.flags.has(Flags::SCOPED)
}

fn is_global_definition(decl: &Decl) -> bool {
    let plain = decl.templates.is_empty() && !decl.flags.has(Flags::SPECIALIZED) && !decl.flags.has(Flags::FRIEND);
    plain
        && match decl.kind {
            DeclKind::Variable => !decl.flags.has(Flags::EXTERN),
            DeclKind::Function => decl.body.is_some(),
            DeclKind::Class => decl.inner.is_some() && !decl.flags.has(Flags::INCOMPLETE),
            _ => false,
        }
}

fn refuse_local_declaration(typer: &mut Typer, decl: &Decl, kind: &'static super::Kind, parts: Parts) {
    let before = typer.reports.len();
    typer.refuse(decl.at, kind, parts);
    let scope = typer.program.scope_of(decl.scope);
    if scope.kind == ScopeKind::Block && !scope.unsure && scope.opened.is_empty() && decl.live == Live::Always {
        if let Some(report) = typer.reports.get_mut(before) {
            report.local = Some(crate::base::LocalCheck::FieldLocal);
        }
    }
}

fn aligned_less(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let Some(number) = aligned(typer, decl).filter(|&number| number > 0) else { return };
    let ty = typer.declared(id);
    let ty = match typer.types.kind(ty.id) {
        TyKind::Array(of, _) if decl.scope == Program::FILE => of,
        TyKind::Array(..) => return,
        _ => ty,
    };
    if typer.is_open(ty) {
        return;
    }
    let Some((_, least)) = attributes::layout(typer, ty, 0) else { return };
    if number < least {
        let parts = Parts { numbers: [least, number], ..super::named(decl.name) };
        let before = typer.reports.len();
        refuse_local_declaration(typer, decl, &ALIGNED_LESS, parts);
        if let Some(check) = attributes::specialized_field(typer, decl).filter(|_| {
            typer.token_of(decl) == typer.head_of(decl) + 5 && matches!(typer.types.kind(ty.id), TyKind::Number(_))
        }) {
            if number & (number - 1) != 0 {
                typer.refuse(decl.at, &ALIGNED_POWER, Parts { numbers: [number, 0], ..super::named(decl.name) });
            } else if let Some(report) = typer.reports.get_mut(before) {
                report.local = Some(check);
            }
        }
    } else if number > 4096 {
        let parts = Parts { numbers: [number, 0], ..super::named(decl.name) };
        typer.refuse(decl.at, &ALIGNED_MORE, parts);
    }
}

fn direct_body(program: &Program, scope: ScopeId) -> bool {
    let block = program.scope_of(scope);
    let Some(parent) = block.parent.map(|id| program.scope_of(id)) else { return false };
    block.kind == ScopeKind::Block
        && !block.unsure
        && block.opened.is_empty()
        && parent.kind == ScopeKind::Function
        && !parent.unsure
        && parent.owner.is_some_and(|id| {
            let function = program.decl(id);
            function.kind == DeclKind::Function
                && function.scope == Program::FILE
                && function.templates.is_empty()
                && function.arguments.is_none()
        })
}

fn head_conflict(program: &Program, first: StmtId, body: StmtId) -> Option<Decl> {
    let StmtKind::Local(locals) = program.stmt_kind(first) else { return None };
    let StmtKind::Block(statements) = program.stmt_kind(body) else { return None };
    let mut heads = program.list::<DeclId>(locals);
    let head = program.decl(heads.next()?);
    if heads.next().is_some()
        || head.name == Symbol::NONE
        || head.kind != DeclKind::Variable
        || head.live != Live::Always
        || program.scope_of(head.scope).unsure
        || !direct_body(program, program.scope_of(head.scope).parent?)
        || head.ty.is_none_or(|id| !matches!(program.node(id), TypeNode::Named { .. }))
    {
        return None;
    }
    for stmt in program.list::<StmtId>(statements) {
        let StmtKind::Local(list) = program.stmt_kind(stmt) else { continue };
        for id in program.list::<DeclId>(list) {
            let local = program.decl(id);
            let block = program.scope_of(local.scope);
            if local.name == head.name
                && local.at > head.at
                && local.kind == DeclKind::Variable
                && local.live == Live::Always
                && !local.flags.has(Flags::EXTERN)
                && !block.unsure
                && block.parent == Some(head.scope)
                && local.ty.is_some_and(|id| matches!(program.node(id), TypeNode::Named { .. }))
            {
                return Some(*local);
            }
        }
    }
    None
}

fn head_conflicts(typer: &mut Typer) {
    let program = &typer.program;
    if program.extent != Extent::Whole || !program.stuck.is_empty() {
        return;
    }
    let mut conflicts = Vec::new();
    for &(kind, _) in &program.stmts {
        match kind {
            StmtKind::If { first: Some(first), yes: body, constant: false, .. }
            | StmtKind::For { first: Some(first), body, .. } => conflicts.extend(head_conflict(program, first, body)),
            StmtKind::Try { handlers, .. } => {
                for handler in program.list::<StmtId>(handlers) {
                    let StmtKind::Block(list) = program.stmt_kind(handler) else { continue };
                    let mut parts = program.list::<StmtId>(list);
                    if let (Some(first), Some(body)) = (parts.next(), parts.next()) {
                        conflicts.extend(head_conflict(program, first, body));
                    }
                }
            }
            _ => {}
        }
    }
    for local in conflicts {
        typer.refuse_name(local.at, &LOCAL_TWICE, local.name);
    }
}

fn pointer_repeated(typer: &mut Typer, id: DeclId, decl: &Decl) -> bool {
    let program = &typer.program;
    let scope = program.scope_of(decl.scope);
    let tokens = &program.tokens;
    let k = typer.token_of(decl);
    if k < 3
        || !tokens.is(k - 1, Op::Star)
        || !tokens.is(k - 2, Op::OpenParen)
        || !tokens.is(k + 1, Op::CloseParen)
        || !tokens.is(k + 2, Op::Semicolon)
        || typer.head_of(decl) != k - 3
        || !direct_body(program, decl.scope)
        || program.extent != Extent::Whole
        || !program.stuck.is_empty()
    {
        return false;
    }
    let Some(before) = scope.named(decl.name).find(|&other| other < id) else { return false };
    let first = program.decl(before);
    if first.kind != DeclKind::Variable || first.live != Live::Always || first.at >= decl.at {
        return false;
    }
    let ty = typer.declared(id);
    let TyKind::Pointer(to) = typer.types.kind(ty.id) else { return false };
    typer.plain_class(to).is_some_and(|class| typer.is_plain_class(class)) && typer.declared(before) == ty
}

fn template_constinit(typer: &Typer, decl: &Decl) -> bool {
    let program = &typer.program;
    let head = typer.head_of(decl);
    if program.tokens.name(head) != Some(Symbol::CONSTINIT)
        || head + 2 != typer.token_of(decl)
        || Number::named(typer.text_of(head + 1)).is_none()
        || decl.flags.has(Flags::STATIC)
        || !matches!(decl.init, Init::Value(_) | Init::Paren(_))
        || program.extent != Extent::Whole
    {
        return false;
    }
    let block = program.scope_of(decl.scope);
    let Some(parent) = block.parent.map(|id| program.scope_of(id)) else { return false };
    block.kind == ScopeKind::Block
        && !block.unsure
        && parent.kind == ScopeKind::Function
        && !parent.unsure
        && parent.owner.is_some_and(|id| {
            let function = program.decl(id);
            function.kind == DeclKind::Function && function.scope == Program::FILE && !function.templates.is_empty()
        })
}

fn variable(typer: &mut Typer, id: DeclId, decl: &Decl) {
    if pointer_repeated(typer, id, decl) {
        typer.refuse_name(decl.at, &LOCAL_TWICE, decl.name);
    }
    let scope = typer.program.scope_of(decl.scope);
    if let (ScopeKind::Namespace, Some(space)) = (scope.kind, scope.owner) {
        if typer.is_qualified(decl) && !scope_has(typer, decl) && typer.is_whole() {
            let parts = Parts { names: [decl.name, typer.program.decl(space).name], ..Parts::default() };
            typer.refuse(decl.at, &NOT_IN_NAMESPACE, parts);
        }
    }
    let scope = typer.program.scope_of(decl.scope);
    if let (ScopeKind::Class, Some(class)) = (scope.kind, scope.owner) {
        let declared = scope.named(decl.name).any(|other| other != id);
        if typer.is_qualified(decl) && !declared && typer.is_plain_class(class) {
            let of_class = typer.type_of_class(class);
            typer.refuse(decl.at, &NOT_STATIC_MEMBER, typed(of_class, decl.name));
        }
    } else if decl.flags.has(Flags::STATIC) && !typer.is_qualified(decl) {
        let earlier = typer.program.scope_of(decl.scope).named(decl.name).find(|&other| other < id);
        let before = earlier.map(|other| *typer.program.decl(other)).filter(|other| other.kind == DeclKind::Variable);
        if before.is_some_and(|before| before.flags.has(Flags::EXTERN) && !before.flags.has(Flags::STATIC)) {
            typer.refuse_name(decl.at, &VARIABLE_STATIC_ADDED, decl.name);
        }
    }
    aligned_less(typer, id, decl);
    if decl.flags.has(Flags::CONSTEVAL) {
        typer.refuse_name(decl.at, &CONSTEVAL_OBJECT, decl.name);
    }
    if typer.program.scope_of(decl.scope).kind != ScopeKind::Block || decl.flags.has(Flags::STATIC) {
        return;
    }
    let tokens = &typer.program.tokens;
    let head = typer.head_of(decl);
    if tokens.name(head) == Some(Symbol::CONSTINIT) {
        typer.refuse_name(decl.at, &CONSTINIT_LOCAL, decl.name);
    } else if decl.flags.has(Flags::MUTABLE) {
        typer.refuse_name(decl.at, &MUTABLE_LOCAL, decl.name);
    }
}

/// The program keeps one declaration for a type and its forward declaration, so both are read from the tokens.
fn forwards(typer: &mut Typer) {
    let mut before: HashMap<Symbol, (Symbol, u32)> = HashMap::default();
    let mut depth = 0i32;
    for k in 0..typer.program.tokens.len() {
        let tokens = &typer.program.tokens;
        let word = match tokens.get(k).kind {
            TokenKind::Op(Op::OpenBrace) => {
                depth += 1;
                continue;
            }
            TokenKind::Op(Op::CloseBrace) => {
                depth -= 1;
                continue;
            }
            TokenKind::Name(word @ (Symbol::ENUM | Symbol::STRUCT | Symbol::CLASS | Symbol::UNION)) => word,
            _ => continue,
        };
        let is_enum = word == Symbol::ENUM;
        let power = typer.number_at(k + 3).filter(|_| {
            let aligns = typer.text_of(k + 1) == "alignas" && tokens.is(k + 2, Op::OpenParen);
            aligns && tokens.is(k + 4, Op::CloseParen) && !is_enum && word != Symbol::UNION
        });
        if let Some(number) = power.filter(|&number| number > 0 && number & (number - 1) != 0) {
            let parts = Parts { numbers: [number, 0], ..Parts::default() };
            typer.refuse(tokens.get(k + 3).at, &ALIGNED_POWER, parts);
            continue;
        }
        let scoped = is_enum && matches!(tokens.name(k + 1), Some(Symbol::CLASS | Symbol::STRUCT));
        let at = k + 1 + u32::from(scoped);
        let Some(name) = tokens.name(at) else { continue };
        if is_enum && tokens.is(at + 1, Op::Colon) && tokens.is(at + 3, Op::Star) {
            typer.refuse_name(tokens.get(at).at, &ENUM_POINTER, name);
            continue;
        }
        if is_enum && tokens.is(at + 1, Op::Colon) && tokens.is(at + 3, Op::Amp) {
            typer.refuse_name(tokens.get(at).at, &ENUM_REFERENCE, name);
            continue;
        }
        let starts = k == 0 || tokens.is(k - 1, Op::Semicolon) || tokens.is(k - 1, Op::CloseBrace);
        let end = if is_enum && tokens.is(at + 1, Op::Colon) { at + 3 } else { at + 1 };
        if depth != 0 || !starts {
            continue;
        }
        if tokens.is(end, Op::Semicolon) {
            before.entry(name).or_insert((word, at));
        } else if let Some(&(earlier, forward)) = before.get(&name) {
            defined_after(typer, (earlier, forward), (word, at));
        }
    }
}

fn template_defaults(typer: &mut Typer) {
    let mut before: HashMap<Symbol, Vec<bool>> = HashMap::default();
    let mut depth = 0i32;
    for k in 0..typer.program.tokens.len() {
        let tokens = &typer.program.tokens;
        match tokens.get(k).kind {
            TokenKind::Op(Op::OpenBrace) => depth += 1,
            TokenKind::Op(Op::CloseBrace) => depth -= 1,
            _ => {}
        }
        if depth != 0 || tokens.name(k) != Some(Symbol::TEMPLATE) || !tokens.is(k + 1, Op::Less) {
            continue;
        }
        let (mut given, mut inner, mut at) = (vec![false], 1, k + 2);
        while inner > 0 && at < tokens.len() {
            match tokens.get(at).kind {
                TokenKind::Op(Op::Less) => inner += 1,
                TokenKind::Op(Op::Greater) => inner -= 1,
                TokenKind::Op(Op::Comma) if inner == 1 => given.push(false),
                TokenKind::Op(Op::Assign) if inner == 1 => *given.last_mut().unwrap_or(&mut false) = true,
                TokenKind::Op(Op::OpenParen | Op::OpenBrace | Op::Semicolon) => break,
                _ => {}
            }
            at += 1;
        }
        let is_class = matches!(tokens.name(at), Some(Symbol::STRUCT | Symbol::CLASS));
        let Some(name) = tokens.name(at + 1).filter(|_| inner == 0 && is_class) else { continue };
        if ![Op::Semicolon, Op::OpenBrace, Op::Colon].iter().any(|&op| tokens.is(at + 2, op)) {
            continue;
        }
        let place = tokens.get(at + 1).at;
        let known = before.entry(name).or_insert_with(|| vec![false; given.len()]);
        let again = known.iter().zip(&given).any(|(old, new)| *old && *new);
        known.iter_mut().zip(given).for_each(|(old, new)| *old |= new);
        if again {
            typer.refuse_name(place, &TEMPLATE_DEFAULT_AGAIN, name);
        }
    }
}

fn defined_after(typer: &mut Typer, (earlier, forward): (Symbol, u32), (word, at): (Symbol, u32)) {
    let token = typer.program.tokens.get(at);
    let Some(name) = typer.program.tokens.name(at) else { return };
    let defines = [Op::OpenBrace, Op::Colon].iter().any(|&op| typer.program.tokens.is(at + 1, op));
    if !defines || (earlier == Symbol::ENUM) != (word == Symbol::ENUM) {
        return;
    }
    if (earlier == Symbol::UNION) != (word == Symbol::UNION) {
        typer.refuse_name(token.at, &KIND_DIFFERS, name);
        return;
    }
    if word != Symbol::ENUM {
        return;
    }
    let is_scoped = |k: u32| matches!(typer.program.tokens.name(k - 1), Some(Symbol::CLASS | Symbol::STRUCT));
    if is_scoped(forward) != is_scoped(at) {
        typer.refuse_name(token.at, &ENUM_SCOPE, name);
        return;
    }
    let named = |k: u32| Number::named(typer.text_of(k + 2)).map(QTy::number);
    if let (Symbol::ENUM, Some(before), Some(own)) = (word, named(forward), named(at)) {
        if before != own {
            let parts = Parts { types: [Some(own), Some(before)], ..super::named(name) };
            typer.refuse(token.at, &ENUM_DIFFERS, parts);
        }
    }
}

fn enum_type(typer: &mut Typer, decl: &Decl, whole: &mut Option<bool>) {
    let Some(ty) = decl.ty.map(|ty| typer.resolve(ty)) else {
        let scope = typer.program.scope_of(decl.scope);
        if decl.flags.has(Flags::INCOMPLETE)
            && !decl.flags.has(Flags::SCOPED)
            && decl.name != Symbol::NONE
            && typer.program.extent == Extent::Whole
            && !scope.unsure
            && *whole.get_or_insert_with(|| typer.is_whole())
            && (decl.scope == Program::FILE
                || scope.kind == ScopeKind::Class && scope.owner.is_some_and(|owner| typer.is_plain_class(owner)))
        {
            typer.refuse_name(decl.at, &ENUM_WIDTH, decl.name);
        }
        return;
    };
    let wrong = match typer.types.kind(ty.id) {
        TyKind::Number(number) => number.is_float(),
        TyKind::Pointer(_) => true,
        _ => typer.plain_class(ty).is_some(),
    };
    if wrong {
        typer.refuse(decl.at, &ENUM_TYPE, typed(ty, decl.name));
    }
}

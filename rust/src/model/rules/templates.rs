mod fields;

use std::rc::Rc;

use super::{kinds, typed, CONSTANT, DECLARATION};
use crate::api::{is_global_name, is_host_enumerator, is_key_name};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, Part, Path, TypeNode, TypeNodeId};
use crate::model::typer::{is_true, whole_range, Fault, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub(in crate::model) static MISSING_ENUMERATOR: Kind = Kind {
    rule: "undeclared",
    text: "cannot form this `decltype` template argument: `{name}` declares no member `{name2}`",
    live: &[Live::Always],
    silent: None,
};

kinds! {
    DEFAULT_MISSING DECLARATION, "the template parameter `{name}` needs a default, because the one before it has one";
    PARAMETER_TWICE DECLARATION, "the template has two parameters `{name}`";
    NO_PACK DECLARATION, "`{name}` does not expand a template parameter pack";
    PACK_FIRST DECLARATION, "the parameter pack `{name}` must be the last template parameter";
    CONCEPT_IN_CLASS DECLARATION, "the concept `{name}` cannot be declared inside a class";
    CONSTRAINT_ALONE DECLARATION, "`{name}` is no template, so `requires` has nothing to apply to";
    REQUIRES_NOTHING DECLARATION, "this `requires` has an empty body and asks for nothing";
    REQUIRES_NOT DECLARATION, "`!` after `requires` needs parentheses around the condition";
    NO_PRIMARY DECLARATION, "`{name}` is specialized here, but no template of this name is declared above";
    UNFORMED_TYPE DECLARATION, "cannot form this `decltype` template argument: `{name}` is not declared";
    MISSING_EXTENT "undeclared", "`{name}` is not declared";
    MISSING_ALLOCATION "undeclared", "cannot form this `decltype` template argument: unknown type `{name}`";
    VALUE_RANGE CONSTANT, "the template argument {number} does not fit `{name}`, which is {type}";
    VALUE_WHOLE CONSTANT, "the template parameter `{name}` needs a whole number";
    PACK_CONSTANT CONSTANT, "the template parameter pack `{name}` needs a constant of type {type} here";
    ELEMENT DECLARATION, "the elements of a `std::vector` cannot be {type}";
    ELEMENT_REFERENCE DECLARATION, "`{name}` cannot hold the reference {type}";
    ELEMENT_CONST DECLARATION, "the elements of a `std::vector` cannot be `const`";
    TYPE_FOR_VALUE DECLARATION, "the template parameter `{name}` needs a value, not the type {type}";
    BARE_MEMBER DECLARATION, "the type of `{name}` lacks its template arguments, so it has no members here; write `{name2}<...>`";
    BARE DECLARATION, "class template `{name}` needs its template arguments";
    TEMPLATE_REQUIRED DECLARATION, "the template parameter `{name}` needs a class template, not {type}";
    NO_TEMPLATE DECLARATION, "`{name}` is no template, so `<...>` cannot stand behind it";
    ASSERT_FOR CONSTANT, "this `static_assert` is false for {type}";
    UNFULFILLED DECLARATION, "the constraint of the class template `{name}` does not take the arguments of {type}";
    ONLY_DECLARED DECLARATION, "the class template `{name}` is only declared, and no specialization fits these arguments";
    UNKNOWN_FIELD "undeclared", "unknown type `{name}`";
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
                typer.refuse_member_name(&decl, &CONCEPT_IN_CLASS);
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
                if let Some(param) = invalid_expansion(typer, &decl) {
                    typer.refuse_name(param.at, &NO_PACK, param.name);
                }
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
    stored_fields(typer);
    fields::check(typer);
    signature_classes(typer);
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

impl Typer {
    fn whole_for_arguments(&mut self) -> bool {
        let count = self.program.decls.len();
        if let Some((_, whole)) = self.whole_for_arguments.filter(|&(n, _)| n == count) {
            return whole;
        }
        let whole = self.is_whole();
        self.whole_for_arguments = Some((count, whole));
        whole
    }

    pub(in crate::model) fn required_arguments(&mut self, node: TypeNodeId, ty: QTy) {
        let (inner, pointer) = match self.program.node(node) {
            TypeNode::Pointer(to) => (to, true),
            _ => (node, false),
        };
        let TypeNode::Named { path, scope } = self.program.node(inner) else { return };
        let Some(&part) = self.program.path(path).last() else { return };
        if is_open_place(self, scope) {
            return;
        }
        let k = match self.program.find_path(path, scope, &self.library) {
            Found::Library(LibraryName::Type(k)) => k,
            Found::Decl(id) if !pointer => {
                if let Some((name, at, arg)) = self.non_template_argument(id, part) {
                    let ty = self.resolve(arg);
                    let library = matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(_), _));
                    if library && self.whole_for_arguments() {
                        self.refuse(at, &TEMPLATE_REQUIRED, typed(ty, name));
                    }
                }
                return;
            }
            _ => return,
        };
        let (required, _) = self.library.parameter_count(k);
        let Some(args) = part.args else {
            if pointer && required > 0 && self.whole_for_arguments() {
                self.refuse_name(part.at, &BARE, part.name);
            }
            return;
        };
        let TyKind::Class(Owner::Library(class), given) = self.types.kind(ty.id) else { return };
        if k != class {
            return;
        }
        if !pointer && self.library.type_name(k) == "std::array" && args.len() == 2 {
            let count = self.program.list(args).nth(1);
            if let Some(part) = count.and_then(|node| self.absent_argument(node)) {
                self.refuse_name(part.at, &MISSING_EXTENT, part.name);
            }
        }
        let types = self.types.args(given).clone();
        let slots = self.program.list::<TypeNodeId>(args).zip(types.iter()).take(required);
        for (node, &ty) in slots.collect::<Vec<_>>() {
            let TypeNode::Decltype(expr) = self.program.node(node) else { continue };
            if !ty.is_unknown() {
                continue;
            }
            if let Some((at, name)) = self.unformed_type(expr) {
                self.refuse_name(at, &UNFORMED_TYPE, name);
            } else if !pointer
                && args.len() == 1
                && self.library.type_name(k) == "std::vector"
                && self.whole_for_arguments()
            {
                self.query_argument(expr);
            }
        }
    }

    pub(in crate::model) fn absent_argument(&mut self, node: TypeNodeId) -> Option<Part> {
        let (path, scope) = match self.program.node(node) {
            TypeNode::Named { path, scope } => (path, scope),
            TypeNode::Value(value) => {
                let ExprKind::Name { path, scope } = self.program.expr_kind(value) else { return None };
                (path, scope)
            }
            _ => return None,
        };
        self.absent_name(path, scope)
    }

    fn absent_name(&mut self, path: Path, scope: ScopeId) -> Option<Part> {
        let &[part] = self.program.path(path) else { return None };
        let text = self.program.tokens.names.text(part.name);
        (!path.global
            && part.args.is_none()
            && !part.name.is_reserved()
            && part.name != Symbol::NULL
            && !text.starts_with("__")
            && Number::named(text).is_none()
            && self.program.find_path(path, scope, &self.library) == Found::Nothing
            && self.decls_named(part.name).next().is_none()
            && !is_global_name(text)
            && !is_host_enumerator(text)
            && !is_key_name(text)
            && !self.library.is_known_somewhere(text)
            && self.whole_for_arguments())
        .then_some(part)
    }

    fn query_argument(&mut self, expr: ExprId) {
        let tokens = &self.program.tokens;
        let Some(head) = tokens.at_offset(self.start(expr)).checked_sub(2) else { return };
        if tokens.name(head) != Some(Symbol::DECLTYPE) {
            return;
        }
        let at = tokens.get(head).at;
        let allocation = match self.program.expr_kind(expr) {
            ExprKind::Binary { op: Op::Plus, left, right }
                if matches!(
                    self.program.expr_kind(left),
                    ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_))))
                ) =>
            {
                right
            }
            _ => expr,
        };
        if let ExprKind::New { ty, args: Some(args), braces: false, size: None } = self.program.expr_kind(allocation) {
            if args.is_empty()
                && !self.context.behind_return
                && self.context.in_body_prefix
                && self.program.stuck.is_empty()
            {
                if let Some(part) = self.absent_argument(ty) {
                    self.refuse_name(at, &MISSING_ALLOCATION, part.name);
                }
            }
            return;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Binary { op: Op::Plus, left, right }
                if matches!(self.program.expr_kind(left), ExprKind::Literal(Literal::Number(..))) =>
            {
                let ExprKind::Name { path, scope } = self.program.expr_kind(right) else { return };
                let &[owner, item] = self.program.path(path) else { return };
                if path.global
                    || owner.args.is_some()
                    || item.args.is_some()
                    || self.program.found(right, &self.library) != Found::Nothing
                {
                    return;
                }
                let Found::Decl(id) = self.program.find(&[owner.name], false, scope, owner.at, &self.library) else {
                    return;
                };
                let decl = self.program.decl(id);
                if decl.kind == DeclKind::Enum
                    && decl.flags.has(Flags::SCOPED)
                    && decl.scope == Program::FILE
                    && decl.at < at
                    && decl.inner.is_some()
                    && self.decls_named(item.name).next().is_none()
                    && !self.library.is_known_somewhere(tokens.names.text(item.name))
                {
                    let parts = Parts { names: [owner.name, item.name], ..Parts::default() };
                    self.refuse(at, &MISSING_ENUMERATOR, parts);
                }
            }
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let Some(arg) = self.program.list(args).next() else { return };
                let ExprKind::New { ty, args: Some(init), braces: false, size: None } = self.program.expr_kind(arg)
                else {
                    return;
                };
                let Found::Functions(ids) = self.program.found(callee, &self.library) else { return };
                let &[id] = ids.as_slice() else { return };
                let decl = self.program.decl(id);
                if init.is_empty()
                    && decl.scope == Program::FILE
                    && decl.templates.is_empty()
                    && decl.body.is_some()
                    && decl.params.len() == 1
                    && decl.at < at
                {
                    if let Some(part) = self.absent_argument(ty) {
                        self.refuse_name(at, &MISSING_ALLOCATION, part.name);
                    }
                }
            }
            _ => {}
        }
    }

    fn non_template_argument(&self, id: DeclId, part: Part) -> Option<(Symbol, u32, TypeNodeId)> {
        let decl = self.program.decl(id);
        let args = part.args?;
        if decl.kind != DeclKind::Class
            || decl.scope != Program::FILE
            || decl.at >= part.at
            || decl.flags.has(Flags::SPECIALIZED)
            || decl.templates.len() != args.len()
            || decl.inner.is_none()
            || !self.program.scope_of(Program::FILE).named(part.name).eq([id])
        {
            return None;
        }
        let pairs = self.program.list::<DeclId>(decl.templates).zip(self.program.list::<TypeNodeId>(args));
        for (param, arg) in pairs {
            let param = self.program.decl(param);
            if param.flags.has(Flags::PACK) {
                return None;
            }
            if param.kind != DeclKind::TypeParameter || param.templates.is_empty() || param.name == Symbol::NONE {
                continue;
            }
            let TypeNode::Named { path, .. } = self.program.node(arg) else { continue };
            let &[space, item] = self.program.path(path) else { continue };
            if space.name == Symbol::STD
                && space.args.is_none()
                && item.args.is_none()
                && plain_library_type(self, path).is_some()
            {
                return Some((param.name, item.at, arg));
            }
        }
        None
    }

    fn unformed_type(&mut self, expr: ExprId) -> Option<(u32, Symbol)> {
        let span = self.program.expr_span(expr);
        if !self.is_whole()
            || self.exprs_within(span).any(|(kind, _)| {
                matches!(kind, ExprKind::Lambda(_) | ExprKind::Requires { .. } | ExprKind::Expand(_) | ExprKind::Opaque)
            })
        {
            return None;
        }
        let (at, name) = self.missing_type_input(expr)?;
        if self.decls_named(name).next().is_some() {
            return None;
        }
        let missing = self.exprs_within(span).any(|(kind, _)| {
            matches!(kind, ExprKind::Call { callee, args }
                if self.start(callee) == at && self.missing_without_adl(callee, args))
        });
        let tokens = &self.program.tokens;
        let mut index = tokens.at_offset(span.start);
        while index > 0 && tokens.is(index - 1, Op::OpenParen) {
            index -= 1;
        }
        let head = index.checked_sub(1)?;
        (missing && tokens.name(head) == Some(Symbol::DECLTYPE)).then(|| (tokens.get(head).at, name))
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

pub(super) fn derived_local(typer: &mut Typer, local: &Decl, within: Option<DeclId>) {
    let p = &typer.program;
    let Some(TypeNode::Named { path, scope }) = local.ty.map(|node| p.node(node)) else { return };
    let &[part] = p.path(path) else { return };
    let Some(method) = within else { return };
    let function = p.decl(method);
    let inner = p.scope_of(function.scope);
    let Some(owner) = inner.owner.filter(|_| inner.kind == ScopeKind::Class) else { return };
    let derived = p.decl(owner);
    let word = typer.token_of(local);
    if part.args.is_some()
        || path.global
        || local.kind != DeclKind::Variable
        || local.live != function.live
        || p.scope_of(local.scope).parent != function.inner
        || word == 0
        || p.tokens.get(word - 1).at != part.at
        || !p.tokens.is(word + 1, Op::Semicolon)
    {
        return;
    }
    let bases = p.bases_of(owner);
    let file = p.scope_of(Program::FILE);
    if bases.is_empty()
        || derived.scope != Program::FILE
        || derived.name == part.name
        || derived.arguments.is_some()
        || derived.constraint.is_some()
        || !file.named(derived.name).eq([owner])
        || inner.unsure
        || function.kind != DeclKind::Function
        || function.flags.has(Flags::FRIEND)
        || function.constraint.is_some()
        || !function.templates.is_empty()
        || !inner.named(function.name).eq([method])
        || p.extent != Extent::Whole
        || !p.stuck.is_empty()
        || !file.opened.is_empty()
    {
        return;
    }
    let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return };
    let class = p.decl(id);
    let required = |param| {
        let param = p.decl(param);
        param.kind == DeclKind::TypeParameter
            && !param.flags.has(Flags::PACK)
            && param.templates.is_empty()
            && param.constraint.is_none()
            && param.ty.is_none()
            && param.init == Init::None
    };
    if class.kind != DeclKind::Class
        || class.scope != Program::FILE
        || class.at >= derived.at
        || class.inner.is_none_or(|scope| p.scope_of(scope).unsure)
        || class.flags.has(Flags::UNION.with(Flags::INTERFACE))
        || class.constraint.is_some()
        || class.templates.is_empty()
        || !p.list(class.templates).all(required)
        || !p.tokens.is(typer.token_of(class) + 1, Op::OpenBrace)
        || !file.named(part.name).eq([id])
    {
        return;
    }
    if derived.templates.is_empty() {
        let inherited = p.find(&[derived.name, part.name], true, Program::FILE, part.at, &typer.library);
        if inherited != Found::Nothing || function.live != Live::Always {
            return;
        }
    } else {
        let [base] = bases else { return };
        let TypeNode::Named { path, scope } = p.node(base.ty) else { return };
        let [name] = p.path(path) else { return };
        let Some(args) = name.args else { return };
        let parameter = |node| {
            let TypeNode::Named { path, scope } = p.node(node) else { return false };
            let Found::Decl(param) = p.find_path(path, scope, &typer.library) else { return false };
            p.list::<DeclId>(derived.templates).any(|own| own == param)
        };
        if function.live != Live::WhenInstantiated
            || p.find_path(path, scope, &typer.library) != Found::Decl(id)
            || !p.list(derived.templates).all(required)
            || args.len() != class.templates.len()
            || !p.list(args).all(parameter)
        {
            return;
        }
    }
    if typer.whole_for_arguments() {
        typer.refuse_name(part.at, &BARE, part.name);
    }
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
            let short = written.len() <= classes
                && (!typer.is_named_outside(first.name)
                    || written.len() == 1 && classes == 1 && missing_outer_type(typer, first.name));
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

fn missing_outer_type(typer: &Typer, name: Symbol) -> bool {
    let program = &typer.program;
    program.extent == Extent::Whole
        && !program.scope_of(Program::FILE).unsure
        && program.scope_of(Program::FILE).opened.is_empty()
        && typer.library.find(program.tokens.names.text(name)).is_none()
        && typer.decls_named(name).all(|decl| match program.scope_of(decl.scope).kind {
            ScopeKind::File | ScopeKind::Namespace => matches!(decl.kind, DeclKind::Variable | DeclKind::Function),
            ScopeKind::Enum => false,
            _ => true,
        })
}

fn signature_classes(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole || !file.opened.is_empty() || !p.stuck.is_empty() || !typer.is_whole() {
        return;
    }
    let mut classes = crate::base::HashSet::default();
    for id in file.decls() {
        let decl = p.decl(id);
        if decl.kind != DeclKind::Function
            || decl.body.is_none()
            || !decl.templates.is_empty()
            || decl.live != Live::Always
        {
            continue;
        }
        for param in p.list::<DeclId>(decl.params) {
            let Some(TypeNode::Pointer(inner)) = p.decl(param).ty.map(|ty| p.node(ty)) else { continue };
            let TypeNode::Named { path, scope } = p.node(inner) else { continue };
            let [name] = p.path(path) else { continue };
            let Some(args) = name.args else { continue };
            let Found::Decl(class) = p.find_path(path, scope, &typer.library) else { continue };
            let ty = p.decl(class);
            if ty.kind == DeclKind::Class
                && ty.scope == Program::FILE
                && ty.at < name.at
                && file.named(name.name).eq([class])
                && ty.constraint.is_none()
                && !ty.templates.is_empty()
                && ty.templates.len() == args.len()
                && p.bases_of(class).is_empty()
                && p.list::<DeclId>(ty.templates).all(|id| p.decl(id).kind == DeclKind::TypeParameter)
                && p.list(args).all(|node| {
                    matches!(p.node(node), TypeNode::Named { path, .. }
                    if matches!(p.path(path), [part] if Number::named(p.tokens.names.text(part.name)).is_some()))
                })
            {
                classes.extend(ty.inner);
            }
        }
    }
    let mut missing = Vec::new();
    for scope in classes {
        let inner = p.scope_of(scope);
        if inner.unsure || !inner.opened.is_empty() {
            continue;
        }
        for id in inner.decls() {
            let member = p.decl(id);
            if !member.templates.is_empty() || member.constraint.is_some() || member.flags.has(Flags::FRIEND) {
                continue;
            }
            let mut check = |node| {
                let TypeNode::Named { path, .. } = p.node(node) else { return };
                let &[part] = p.path(path) else { return };
                let name = p.tokens.names.text(part.name);
                if !part.name.is_reserved()
                    && !name.starts_with('_')
                    && part.args.is_none()
                    && !path.global
                    && Number::named(name).is_none()
                    && typer.decls_named(part.name).next().is_none()
                    && !typer.library.is_known_somewhere(name)
                {
                    missing.push(part);
                }
            };
            match member.kind {
                DeclKind::Alias => member.ty.into_iter().for_each(check),
                DeclKind::Constructor | DeclKind::Function | DeclKind::Operator(_) if member.body.is_none() => {
                    for param in p.list::<DeclId>(member.params) {
                        let Some(ty) = p.decl(param).ty else { continue };
                        match p.node(ty) {
                            TypeNode::Reference(inner, _) => {
                                if let TypeNode::Const(inner) = p.node(inner) {
                                    check(inner);
                                }
                            }
                            _ => check(ty),
                        }
                    }
                }
                DeclKind::Field => {
                    let Some(TypeNode::Named { path, scope }) = member.ty.map(|ty| p.node(ty)) else { continue };
                    let [root, holder] = p.path(path) else { continue };
                    let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else {
                        continue;
                    };
                    if root.name == Symbol::STD && typer.library.type_name(k) == "std::vector" {
                        if let Some(args) = holder.args {
                            p.list(args).for_each(check);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    missing.sort_unstable_by_key(|part| part.at);
    for part in missing {
        typer.refuse_name(part.at, &UNKNOWN_FIELD, part.name);
    }
}

fn unused_delegates(typer: &Typer) -> Vec<Part> {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let mut delegates = HashMap::default();
    for decl in p.decls.iter().filter(|d| d.kind == DeclKind::Delegate) {
        let scope = p.scope_of(decl.scope);
        let Some(id) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { continue };
        let class = p.decl(id);
        if class.scope != Program::FILE
            || class.templates.is_empty()
            || class.arguments.is_some()
            || class.constraint.is_some()
            || !p.bases_of(id).is_empty()
            || !file.named(class.name).eq([id])
            || scope.unsure
            || !scope.opened.is_empty()
            || !missing_outer_type(typer, decl.name)
            || typer.is_named_outside(decl.name)
        {
            continue;
        }
        let dependent = p.list::<DeclId>(decl.params).any(|id| {
            let Some(TypeNode::Named { path, .. }) = p.decl(id).ty.map(|ty| p.node(ty)) else { return false };
            let [arg] = p.path(path) else { return false };
            p.list::<DeclId>(class.templates).any(|id| p.decl(id).name == arg.name)
        });
        if dependent {
            delegates.insert((decl.scope, decl.name), class.name);
        }
    }
    if delegates.is_empty() {
        return Vec::new();
    }
    let mut counts = HashMap::default();
    for k in 0..p.tokens.len() {
        if let Some(name) = p.tokens.name(k) {
            *counts.entry(name).or_insert(0usize) += 1;
        }
    }
    let mut out = Vec::new();
    for decl in &p.decls {
        if !matches!(decl.kind, DeclKind::Field | DeclKind::Function | DeclKind::Variable | DeclKind::Parameter) {
            continue;
        }
        let Some(node) = decl.ty else { continue };
        let plain = match p.node(node) {
            TypeNode::Pointer(inner) if decl.kind == DeclKind::Field => inner,
            _ => node,
        };
        let TypeNode::Named { path, scope } = p.node(plain) else { continue };
        let &[part] = p.path(path) else { continue };
        let mut owner = decl.scope;
        if p.scope_of(owner).kind == ScopeKind::Block {
            let Some(parent) = p.scope_of(owner).parent else { continue };
            owner = parent;
        }
        if p.scope_of(owner).kind == ScopeKind::Function {
            let Some(method) = p.scope_of(owner).owner else { continue };
            let method = p.decl(method);
            if method.kind != DeclKind::Function || method.body.is_none() || !method.templates.is_empty() {
                continue;
            }
            owner = method.scope;
        }
        let Some(class) = delegates.get(&(owner, part.name)) else { continue };
        if path.global || part.args.is_some() || counts.get(class) != Some(&1) {
            continue;
        }
        let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { continue };
        if p.decl(id).kind == DeclKind::Delegate && p.decl(id).scope == owner {
            out.push(part);
        }
    }
    out
}

fn stored_fields(typer: &mut Typer) {
    let program = &typer.program;
    if program.extent != Extent::Whole
        || !program
            .decls
            .iter()
            .any(|decl| decl.kind == DeclKind::Delegate && program.scope_of(decl.scope).kind == ScopeKind::Class)
        || !typer.is_whole()
    {
        return;
    }
    let mut nested = unused_delegates(typer);
    let mut held = Vec::new();
    for decl in &program.decls {
        if decl.kind != DeclKind::Field
            || decl.flags.has(Flags::STATIC)
            || decl.live != Live::Always
            || program.scope_of(decl.scope).kind != ScopeKind::Class
            || is_open_place(typer, decl.scope)
        {
            continue;
        }
        let Some(TypeNode::Named { path, scope }) = decl.ty.map(|node| program.node(node)) else { continue };
        let &[part] = program.path(path) else { continue };
        let Found::Decl(id) = program.find_path(path, scope, &typer.library) else { continue };
        let ty = program.decl(id);
        if ty.kind == DeclKind::Delegate && !path.global {
            let inner = program.scope_of(decl.scope);
            let Some(class) = inner.owner.filter(|&id| typer.is_plain_class(id)) else { continue };
            let owner = program.decl(class);
            let outer = program.scope_of(ty.scope);
            if owner.scope == ty.scope
                && program.bases_of(class).is_empty()
                && outer.kind == ScopeKind::Class
                && outer.owner.is_some_and(|id| typer.is_plain_class(id))
                && missing_outer_type(typer, part.name)
                && outer.decls().any(|member| {
                    let field = program.decl(member);
                    if field.kind != DeclKind::Field || field.flags.has(Flags::STATIC) {
                        return false;
                    }
                    let Some(TypeNode::Named { path, scope }) = field.ty.map(|node| program.node(node)) else {
                        return false;
                    };
                    let Found::Library(LibraryName::Type(k)) = program.find_path(path, scope, &typer.library) else {
                        return false;
                    };
                    let Some(args) = program.path(path).last().and_then(|part| part.args) else { return false };
                    HOLDERS.contains(&typer.library.type_name(k))
                        && program.list::<TypeNodeId>(args).any(|node| {
                            matches!(program.node(node), TypeNode::Named { path, scope }
                            if program.find_path(path, scope, &typer.library) == Found::Decl(class))
                        })
                })
            {
                nested.push(part);
            }
            continue;
        }
        let Some(args) = part.args else { continue };
        if ty.kind != DeclKind::Class
            || ty.scope != Program::FILE
            || ty.constraint.is_some()
            || program.is_specialised(id)
            || ty.templates.len() != args.len()
            || ty.at >= part.at
        {
            continue;
        }
        let Some(inner) = ty.inner else { continue };
        for (param, arg) in program.list::<DeclId>(ty.templates).zip(program.list::<TypeNodeId>(args)) {
            let formal = program.decl(param);
            if formal.kind != DeclKind::TypeParameter || formal.flags.has(Flags::PACK) {
                break;
            }
            let TypeNode::Named { path, scope } = program.node(arg) else { continue };
            let Found::Decl(target) = program.find_path(path, scope, &typer.library) else { continue };
            if program.decl(target).kind != DeclKind::Delegate {
                continue;
            }
            let stored = |member| {
                let field = program.decl(member);
                let Some(TypeNode::Named { path, .. }) = field.ty.map(|node| program.node(node)) else { return false };
                field.kind == DeclKind::Field
                    && !field.flags.has(Flags::STATIC)
                    && !path.global
                    && matches!(program.path(path), [one] if one.name == formal.name && one.args.is_none())
            };
            if program.scope_of(inner).decls().any(stored) {
                held.push(arg);
            }
        }
    }
    for part in nested {
        typer.refuse_name(part.at, &UNKNOWN_FIELD, part.name);
    }
    for arg in held {
        delegates(typer, arg, true);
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

fn invalid_expansion(typer: &Typer, function: &Decl) -> Option<Decl> {
    if function.kind != DeclKind::Function
        || function.scope != Program::FILE
        || function.body.is_none()
        || function.params.len() != 1
        || function.flags.has(Flags::SPECIALIZED)
        || typer.is_qualified(function)
    {
        return None;
    }
    let param = *typer.program.decl(typer.program.list(function.params).next()?);
    if !param.flags.has(Flags::PACK) || param.name == Symbol::NONE {
        return None;
    }
    let element = *typer.program.expanded.get(&param.ty?)?;
    match typer.program.node(element) {
        TypeNode::Reference(inner, Binding::Rvalue) if typer.program.node(inner) == TypeNode::Auto => Some(param),
        TypeNode::Named { path, scope } if !path.global => {
            let [part] = typer.program.path(path) else { return None };
            (part.args.is_none()
                && part.name.is_reserved()
                && Number::named(typer.program.tokens.names.text(part.name)).is_some()
                && typer.program.find_path(path, scope, &typer.library) == Found::Nothing)
                .then_some(param)
        }
        _ => None,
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
                typer.refuse_member(class, param.at, &DEFAULT_MISSING, super::named(param.name));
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
    let (path, scope) = match typer.program.node(node) {
        TypeNode::Named { path, scope } => (path, scope),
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
    let alias = match typer.program.find_path(path, scope, &typer.library) {
        Found::Decl(id) if typer.program.decl(id).kind == DeclKind::Alias => Some(id),
        _ => None,
    };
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
            if let Some(alias) = alias {
                return written_arguments(typer, alias, args);
            }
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
                let before = typer.reports.len();
                typer.refuse_name(at, &ELEMENT_CONST, Symbol::NONE);
                if let Some(lambda) = typer.field_closure(scope) {
                    let p = &typer.program;
                    let direct = typer.field_variable(lambda, at).is_some_and(|local| {
                        local.ty == Some(node) && local.init == Init::None && local.flags == Flags::default()
                    });
                    if direct
                        && p.unread.is_empty()
                        && p.stuck.is_empty()
                        && matches!(typer.types.kind(element.id), TyKind::Number(_))
                        && matches!(p.path(path), [root, _] if root.name == Symbol::STD)
                        && p.find_path(path, scope, &typer.library) == Found::Library(LibraryName::Type(k))
                        && args.len() == 1
                        && p.list(args).all(|arg| matches!(p.node(arg), TypeNode::Const(_)))
                    {
                        if let Some(report) = typer.reports.get_mut(before) {
                            report.local = Some(crate::base::LocalCheck::FieldLocal);
                        }
                    }
                }
            } else if matches!(typer.types.kind(element.id), TyKind::Void | TyKind::Reference(..)) {
                typer.refuse(at, &ELEMENT, typed(element, Symbol::NONE));
            }
            return;
        }
        _ => return,
    };
    asserted(typer, class, (ty, node));
    constrained(typer, class, (ty, node));
    written_arguments(typer, alias.unwrap_or(class), args);
    if let Some(alias) = alias {
        forwarded_arguments(typer, alias, args, class);
    }
}

fn forwarded_arguments(typer: &mut Typer, alias: DeclId, args: List, class: DeclId) {
    let decl = typer.program.decl(alias);
    let Some(TypeNode::Named { path, scope }) = decl.ty.map(|node| typer.program.node(node)) else { return };
    let Some(target) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    if typer.program.find_path(path, scope, &typer.library) != Found::Decl(class) {
        return;
    }
    let written = typer.program.list::<DeclId>(decl.templates).zip(typer.program.list::<TypeNodeId>(args));
    let mut values = HashMap::default();
    for (id, node) in written {
        let param = typer.program.decl(id);
        if param.flags.has(Flags::PACK) {
            return;
        }
        if matches!(
            (param.kind, typer.program.node(node)),
            (DeclKind::ValueParameter, TypeNode::Value(_)) | (DeclKind::TypeParameter, TypeNode::Named { .. })
        ) {
            values.insert(id, node);
        }
    }
    if values.is_empty() {
        return;
    }
    let params = typer.program.list::<DeclId>(typer.program.decl(class).templates);
    let given = typer.program.list::<TypeNodeId>(target);
    for (id, node) in params.zip(given).collect::<Vec<_>>() {
        let param = *typer.program.decl(id);
        if param.flags.has(Flags::PACK) {
            return;
        }
        let found = match typer.program.node(node) {
            TypeNode::Named { path, scope } => typer.program.find_path(path, scope, &typer.library),
            TypeNode::Value(expr) => typer.program.found(expr, &typer.library),
            _ => continue,
        };
        let Found::Decl(from) = found else { continue };
        let Some(&arg) = values.get(&from) else { continue };
        if let TypeNode::Value(expr) = typer.program.node(arg) {
            let at = typer.start(expr);
            if !typer.reported_in(at, at) {
                value_range(typer, param, expr);
            }
        } else if type_for_value(typer, param, arg) {
            return;
        }
    }
}

fn written_arguments(typer: &mut Typer, owner: DeclId, args: List) {
    let params: Vec<DeclId> = typer.program.list(typer.program.decl(owner).templates).collect();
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
        if type_for_value(typer, param, arg) {
            return;
        }
    }
}

fn type_for_value(typer: &mut Typer, param: Decl, arg: TypeNodeId) -> bool {
    if param.kind != DeclKind::ValueParameter {
        return false;
    }
    let given = typer.resolve(arg);
    let (TyKind::Number(_), Some(at)) = (typer.types.kind(given.id), typer.first_part(arg)) else { return false };
    typer.refuse(at, &TYPE_FOR_VALUE, typed(given, param.name));
    true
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

pub(super) fn array_count(typer: &mut Typer, node: TypeNodeId) {
    let TypeNode::Named { path, scope } = typer.program.node(node) else { return };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args).filter(|args| args.len() == 2) else {
        return;
    };
    let found = typer.program.find_path(path, scope, &typer.library);
    let is_array = matches!(found, Found::Library(LibraryName::Type(k)) if typer.library.type_name(k) == "std::array");
    if !is_array || is_open_place(typer, scope) {
        return;
    }
    typer.template_values(node, 0);
    let Some(TypeNode::Value(value)) = typer.program.list(args).nth(1).map(|count| typer.program.node(count)) else {
        return;
    };
    let mut left = vec![value];
    while let Some(expr) = left.pop() {
        match typer.program.expr_kind(expr) {
            ExprKind::Binary { left: one, right, .. } => left.extend([right, one]),
            ExprKind::Name { path, scope } => {
                let Some(part) = typer.absent_name(path, scope) else { continue };
                if !typer.reported_in(part.at, part.at) {
                    typer.refuse_name(part.at, &MISSING_EXTENT, part.name);
                }
            }
            _ => {}
        }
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
    let ExprKind::Name { path, scope } = typer.program.expr_kind(callee) else { return };
    let Some(args) = typer.program.path(path).last().and_then(|part| part.args) else { return };
    let decl = *typer.program.decl(function);
    let params: Vec<DeclId> = typer.program.list(decl.templates).collect();
    let args: Vec<TypeNodeId> = typer.program.list(args).collect();
    for (index, &id) in params.iter().enumerate().take(args.len()) {
        let param = *typer.program.decl(id);
        let arg = args[index];
        if param.flags.has(Flags::PACK) {
            if param.kind == DeclKind::ValueParameter
                && param.ty.is_some_and(|node| {
                    let ty = typer.resolve(node);
                    matches!(typer.types.kind(ty.id), TyKind::Number(n) if !n.is_float())
                })
                && index + 1 == params.len()
                && decl.scope == Program::FILE
                && decl.body.is_some()
                && decl.constraint.is_none()
                && decl.params.is_empty()
                && !decl.flags.has(Flags::SPECIALIZED)
                && !is_open_place(typer, scope)
                && !typer.library.has_function_somewhere(typer.program.tokens.names.text(decl.name))
                && typer.program.extent == Extent::Whole
                && typer.program.unread.is_empty()
                && typer.program.scope_of(decl.scope).named(decl.name).count() == 1
                && !typer.program.may_find_by_argument(decl.name, None)
            {
                for &node in &args[index..] {
                    if type_for_pack(typer, param, node) {
                        break;
                    }
                }
            }
            return;
        }
        if let TypeNode::Value(value) = typer.program.node(arg) {
            value_range(typer, param, value);
        }
    }
}

fn type_for_pack(typer: &mut Typer, pack: Decl, node: TypeNodeId) -> bool {
    let TypeNode::Named { path, .. } = typer.program.node(node) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    let text = typer.program.tokens.names.text(part.name);
    let Some(number) = Number::named(text).filter(|n| n.text() == text && part.args.is_none()) else {
        return false;
    };
    typer.refuse(part.at, &TYPE_FOR_VALUE, typed(QTy::number(number), pack.name));
    true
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
            TypeNode::Named { path, scope } => {
                if type_for_pack(typer, pack, arg) {
                    return;
                }
                if let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) {
                    if mutable_pack_value(typer, id) {
                        let Some(first) = typer.program.path(path).first() else { continue };
                        return typer.refuse(first.at, &PACK_CONSTANT, typed(ty, pack.name));
                    }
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

fn mutable_pack_value(typer: &mut Typer, id: DeclId) -> bool {
    let decl = *typer.program.decl(id);
    if typer.program.extent != Extent::Whole
        || decl.live != Live::Always
        || decl.kind != DeclKind::Variable
        || decl.flags.has(Flags::CONSTEXPR)
        || !decl.templates.is_empty()
        || !matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Block)
    {
        return false;
    }
    let ty = typer.declared(id);
    !ty.constant && matches!(typer.types.kind(ty.id), TyKind::Number(n) if !n.is_float())
}

fn runtime_pack_argument(typer: &mut Typer, expr: ExprId) -> bool {
    if typer.program.extent != Extent::Whole {
        return false;
    }
    match typer.program.expr_kind(expr) {
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return false };
            mutable_pack_value(typer, id)
        }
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
    match typer.types.kind(element.id) {
        TyKind::Number(Number::Char) => {
            let (Init::Value(init) | Init::Braces(init)) = typer.program.decl(id).init else { return false };
            matches!(typer.program.expr_kind(init), ExprKind::Braces { designated: false, .. })
        }
        TyKind::Number(number) => number != Number::Wchar,
        _ => false,
    }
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
            let Some((low, high)) = whole_range(number) else { return false };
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
            for id in list {
                let function = typer.program.decl(id);
                if !matches!(typer.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace)
                    || !function.templates.is_empty()
                    || !function.flags.has(Flags::CONSTEXPR)
                    || function.params.len() != args.len()
                {
                    return false;
                }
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

pub(super) fn instance_values(typer: &mut Typer, local: &Decl, caller: &Decl) {
    let Some(TypeNode::Named { path, scope }) = local.ty.map(|node| typer.program.node(node)) else { return };
    let [part] = typer.program.path(path) else { return };
    let Some(args) = part.args else { return };
    let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) else { return };
    let class = *typer.program.decl(id);
    let file = typer.program.scope_of(Program::FILE);
    if class.kind != DeclKind::Class
        || class.scope != Program::FILE
        || class.inner.is_none()
        || class.at >= local.at
        || class.constraint.is_some()
        || class.arguments.is_some()
        || class.templates.len() != args.len()
        || file.unsure
        || file.named(class.name).count() != 1
        || file.named(caller.name).count() != 1
        || !typer.program.unread.is_empty()
        || typer.program.may_find_by_argument(caller.name, None)
    {
        return;
    }
    let params = typer.program.list::<DeclId>(class.templates);
    let supplied = typer.program.list::<TypeNodeId>(args);
    for (id, node) in params.zip(supplied).collect::<Vec<_>>() {
        let param = *typer.program.decl(id);
        if param.flags.has(Flags::PACK) {
            return;
        }
        let (DeclKind::ValueParameter, Some(target)) = (param.kind, param.ty) else { continue };
        let TypeNode::Value(expr) = typer.program.node(node) else {
            if type_for_pack(typer, param, node) {
                return;
            }
            continue;
        };
        let source = match typer.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus | Op::Plus, value, .. } => value,
            _ => expr,
        };
        if !matches!(typer.program.expr_kind(source), ExprKind::Literal(Literal::Number(..))) {
            let Found::Decl(from) = typer.program.found(source, &typer.library) else { continue };
            if typer.program.decl(from).kind != DeclKind::ValueParameter
                || !typer.program.list::<DeclId>(caller.templates).any(|id| id == from)
            {
                continue;
            }
        }
        let ty = typer.within(super::Context::default(), |typer| typer.resolve(target));
        check_range(typer, param, expr, ty);
    }
}

fn value_range(typer: &mut Typer, param: Decl, value: ExprId) {
    let Some(ty) = param.ty.filter(|_| param.kind == DeclKind::ValueParameter).map(|ty| typer.resolve(ty)) else {
        return;
    };
    check_range(typer, param, value, ty);
}

fn check_range(typer: &mut Typer, param: Decl, value: ExprId, ty: QTy) {
    let TyKind::Number(number) = typer.types.kind(ty.id) else { return };
    let values = if number == Number::Bool { Some((0, 1)) } else { whole_range(number) };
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

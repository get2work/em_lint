use std::rc::Rc;

use super::overload::LINEAR;
use super::{Answer, Context, Place, Special, Typer, Use, Value};
use crate::base::HashMap;
use crate::model::library::{LibraryName, TypeForm};
use crate::model::program::{DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, Path, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, Signature, SignatureId, TyKind};
use crate::model::words::Symbol;

const DEPTH: u32 = 64;
/// `template<class A = T8<>, class B = T8<>> struct T9 { };` doubles the work with every line.
const STEPS: u32 = 20_000;

impl Program {
    fn template_index(&self, param: DeclId, from: ScopeId) -> Option<u16> {
        let home = self.decl(param).scope;
        let Some(owner) = self.scope_of(home).owner else {
            let is_reached = self.reaches(from, |scope| scope == home);
            return self.scope_of(home).decls().position(|one| one == param).filter(|_| is_reached).map(|k| k as u16);
        };
        let own = self.decl(owner);
        let class = own.inner.filter(|_| own.kind == DeclKind::Class);
        if !self.reaches(from, |scope| scope == home || Some(scope) == class) {
            return None;
        }
        let place = self.list::<DeclId>(own.templates).position(|one| one == param);
        let Some(place) = place else {
            let before = self
                .scope_of(home)
                .decls()
                .filter(|&one| matches!(self.decl(one).kind, DeclKind::TypeParameter | DeclKind::ValueParameter));
            return Some(before.take_while(|&one| one != param).count() as u16);
        };
        let around = self.scope_of(own.scope);
        let first = match around.owner {
            Some(class) if around.kind == ScopeKind::Class && own.kind != DeclKind::Class => {
                self.decl(class).templates.len()
            }
            _ => 0,
        };
        Some((first + place) as u16)
    }

    pub(super) fn reaches(&self, from: ScopeId, wanted: impl Fn(ScopeId) -> bool) -> bool {
        let mut next = Some(from);
        while let Some(scope) = next {
            if wanted(scope) {
                return true;
            }
            let here = self.scope_of(scope);
            if here.kind == ScopeKind::Class {
                return false;
            }
            next = here.parent;
        }
        false
    }

    fn has_auto(&self, mut ty: TypeNodeId) -> bool {
        loop {
            ty = match self.node(ty) {
                TypeNode::Auto => return true,
                TypeNode::Const(inner)
                | TypeNode::Pointer(inner)
                | TypeNode::Reference(inner, _)
                | TypeNode::Array(inner, _) => inner,
                _ => return false,
            };
        }
    }
}

fn number_named(name: Symbol) -> Option<Number> {
    Some(match name {
        Symbol::BOOL => Number::Bool,
        Symbol::CHAR => Number::Char,
        Symbol::WCHAR => Number::Wchar,
        Symbol::INT8 => Number::Int8,
        Symbol::INT16 => Number::Int16,
        Symbol::INT32 => Number::Int32,
        Symbol::INT64 => Number::Int64,
        Symbol::UINT8 => Number::Uint8,
        Symbol::UINT16 => Number::Uint16,
        Symbol::UINT32 => Number::Uint32,
        Symbol::UINT64 => Number::Uint64,
        Symbol::FLOAT32 => Number::Float32,
        Symbol::FLOAT64 => Number::Float64,
        _ => return None,
    })
}

impl Typer {
    pub fn resolve(&mut self, ty: TypeNodeId) -> QTy {
        let ty = self.written(ty, 0);
        self.for_instance(ty)
    }

    pub(super) fn for_instance(&mut self, ty: QTy) -> QTy {
        match self.context.arguments {
            Some(args) if self.types.is_generic(ty) => {
                let args = Rc::clone(self.types.args(args));
                self.types.substitute(ty, &args)
            }
            _ => ty,
        }
    }

    fn written(&mut self, ty: TypeNodeId, depth: u32) -> QTy {
        let around = self.written_steps;
        let steps = around.map_or(1, |steps| steps + 1);
        self.written_steps = Some(steps);
        let ty = if depth > DEPTH || steps > STEPS { QTy::UNKNOWN } else { self.written_node(ty, depth) };
        if around.is_none() {
            self.written_steps = None;
        }
        ty
    }

    fn written_node(&mut self, ty: TypeNodeId, depth: u32) -> QTy {
        match self.program.node(ty) {
            TypeNode::Auto | TypeNode::Opaque => QTy::UNKNOWN,
            TypeNode::Decltype(expr) => self.type_of_name(expr),
            TypeNode::Named { path, scope } => self.named_type(path, scope, depth),
            TypeNode::Const(inner) => {
                let inner = self.written(inner, depth + 1);
                self.constant_type(inner)
            }
            TypeNode::Pointer(inner) => {
                let inner = self.written(inner, depth + 1);
                self.pointer_to(inner)
            }
            TypeNode::Reference(inner, binding) => {
                let inner = self.written(inner, depth + 1);
                self.types.reference(inner, binding)
            }
            TypeNode::Array(inner, size) => {
                let inner = self.written(inner, depth + 1);
                let size = size.and_then(|size| self.written_size(size));
                self.types.id(TyKind::Array(inner, size)).plain()
            }
            TypeNode::Function { result, params, variadic } => {
                let result = self.written(result, depth + 1);
                let params: Vec<TypeNodeId> = self.program.list(params).collect();
                let params: Vec<QTy> = params
                    .into_iter()
                    .map(|param| {
                        let ty = self.written(param, depth + 1);
                        self.parameter_type_of(ty)
                    })
                    .collect();
                let required = params.len() as u16;
                let signature = Signature { params: params.into(), result, required, variadic, constant: false };
                let id = self.types.signature_id(signature);
                self.types.id(TyKind::Function(id)).plain()
            }
            TypeNode::Value(expr) => {
                if let Found::Decl(id) = self.program.found(expr, &self.library) {
                    if self.program.decl(id).kind == DeclKind::ValueParameter {
                        let ExprKind::Name { scope, .. } = self.program.expr_kind(expr) else { return QTy::UNKNOWN };
                        return self.template_parameter_type(id, scope);
                    }
                }
                match self.constant(expr) {
                    Some(Constant::Int(value)) => i64::try_from(value)
                        .map_or(QTy::UNKNOWN, |value| self.types.id(TyKind::Constant(value)).plain()),
                    _ => QTy::UNKNOWN,
                }
            }
        }
    }

    fn written_size(&mut self, size: ExprId) -> Option<u64> {
        match self.constant(size)? {
            Constant::Int(value) => u64::try_from(value).ok(),
            Constant::Float(_) => None,
        }
    }

    fn type_of_name(&mut self, expr: ExprId) -> QTy {
        self.decltype_name(expr).map_or(QTy::UNKNOWN, |id| self.declared(id))
    }

    pub(super) fn decltype_name(&self, expr: ExprId) -> Option<DeclId> {
        let tokens = &self.program.tokens;
        let first = tokens.at_offset(self.start(expr));
        if first < 2 || tokens.name(first - 2) != Some(Symbol::DECLTYPE) {
            return None;
        }
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        let known = matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter | DeclKind::Field)
            && !decl.flags.has(Flags::OUT);
        known.then_some(id)
    }

    fn constant_type(&self, ty: QTy) -> QTy {
        match self.types.kind(ty.id) {
            TyKind::Unknown | TyKind::Reference(..) | TyKind::Function(_) => ty,
            _ => ty.with_const(true),
        }
    }

    fn pointer_to(&mut self, ty: QTy) -> QTy {
        match self.types.kind(ty.id) {
            TyKind::Reference(..) => QTy::UNKNOWN,
            _ => self.types.pointer(ty),
        }
    }

    fn parameter_type_of(&mut self, ty: QTy) -> QTy {
        self.array_to_pointer(ty).without_const()
    }

    fn array_to_pointer(&mut self, ty: QTy) -> QTy {
        match self.types.kind(ty.id) {
            TyKind::Array(element, _) => self.types.pointer(element.with_const(ty.constant)),
            TyKind::Function(_) => self.types.pointer(ty),
            _ => ty,
        }
    }

    pub(super) fn template_parameter_type(&mut self, param: DeclId, from: ScopeId) -> QTy {
        let decl = self.program.decl(param);
        if let Some((_, ty)) = self.instances.element.filter(|&(id, _)| id == param) {
            return ty;
        }
        if let Some(ty) = self.pack_type.filter(|_| decl.flags.has(Flags::PACK)) {
            return ty;
        }
        if decl.flags.has(Flags::PACK) || !decl.templates.is_empty() {
            return QTy::UNKNOWN;
        }
        match self.program.template_index(param, from) {
            Some(k) => self.types.id(TyKind::Parameter(k)).plain(),
            None => QTy::UNKNOWN,
        }
    }

    fn named_type(&mut self, path: Path, scope: ScopeId, depth: u32) -> QTy {
        let parts = self.program.path(path);
        let Some((&last, front)) = parts.split_last() else { return QTy::UNKNOWN };
        if front.is_empty() {
            if last.name == Symbol::VOID {
                return QTy::VOID;
            }
            if let Some(number) = number_named(last.name) {
                return QTy::number(number);
            }
        }
        if front.iter().any(|part| part.args.is_some()) {
            return QTy::UNKNOWN;
        }
        let is_std = front.is_empty() || matches!(front, [one] if one.name == Symbol::STD);
        match self.program.find_path(path, scope, &self.library) {
            Found::Decl(id) => self.type_of_decl(id, last.args, scope, depth),
            Found::Library(LibraryName::Type(k)) => self.library_type(k, last.args, depth),
            Found::Nothing if is_std => self.number_or_null(last.name),
            _ => QTy::UNKNOWN,
        }
    }

    fn number_or_null(&self, name: Symbol) -> QTy {
        match self.program.tokens.names.text(name) {
            "nullptr_t" => crate::model::types::TyId::NULL.plain(),
            text => Number::named(text).map_or(QTy::UNKNOWN, QTy::number),
        }
    }

    fn library_type(&mut self, k: u16, args: Option<List>, depth: u32) -> QTy {
        match self.library.form(k) {
            TypeForm::Enum { .. } => return self.types.id(TyKind::Enum(Owner::Library(k))).plain(),
            TypeForm::Other => {
                let name = self.library.type_name(k);
                return match name.strip_prefix("std::").unwrap_or(name) {
                    "nullptr_t" => crate::model::types::TyId::NULL.plain(),
                    text => Number::named(text).map_or(QTy::UNKNOWN, QTy::number),
                };
            }
            TypeForm::Class => {}
        }
        let (required, most) = self.library.parameter_count(k);
        let written: Vec<TypeNodeId> = args.map_or_else(Vec::new, |args| self.program.list(args).collect());
        if written.len() < required || most.is_some_and(|most| written.len() > most) {
            return QTy::UNKNOWN;
        }
        if most.is_some() && written.len() > required {
            return QTy::UNKNOWN;
        }
        let args: Vec<QTy> = written.into_iter().map(|arg| self.written(arg, depth + 1)).collect();
        self.types.class(Owner::Library(k), &args).plain()
    }

    fn type_of_decl(&mut self, id: DeclId, args: Option<List>, scope: ScopeId, depth: u32) -> QTy {
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Class => self.script_class(id, args, scope, depth),
            DeclKind::Enum => self.types.id(TyKind::Enum(Owner::Script(id))).plain(),
            DeclKind::Delegate if decl.templates.is_empty() => self.types.id(TyKind::Delegate(id)).plain(),
            DeclKind::TypeParameter if args.is_none() => self.template_parameter_type(id, scope),
            DeclKind::Alias => {
                let Some(target) = decl.ty else { return QTy::UNKNOWN };
                let ty = self.written(target, depth + 1);
                let class = self.program.scope_of(decl.scope).kind == ScopeKind::Class;
                let ty = if decl.templates.is_empty() {
                    if args.is_some() {
                        return QTy::UNKNOWN;
                    }
                    ty
                } else {
                    let Some(args) = self.template_arguments_for(decl.templates, args, depth) else {
                        return QTy::UNKNOWN;
                    };
                    if class && self.types.is_generic(ty) {
                        return QTy::UNKNOWN;
                    }
                    return self.types.substitute(ty, &args);
                };
                if self.types.is_generic(ty) && !self.program.reaches(scope, |scope| scope == decl.scope) {
                    return QTy::UNKNOWN;
                }
                ty
            }
            _ => QTy::UNKNOWN,
        }
    }

    fn template_arguments_for(&mut self, templates: List, args: Option<List>, depth: u32) -> Option<Vec<QTy>> {
        let params: Vec<DeclId> = self.program.list(templates).collect();
        let written: Vec<TypeNodeId> = args.map_or_else(Vec::new, |args| self.program.list(args).collect());
        if written.len() > params.len() {
            return None;
        }
        let mut out: Vec<QTy> = Vec::with_capacity(params.len());
        for (k, param) in params.into_iter().enumerate() {
            let decl = *self.program.decl(param);
            if decl.flags.has(Flags::PACK) || !decl.templates.is_empty() {
                return None;
            }
            let ty = match (written.get(k), decl.kind, decl.init, decl.ty) {
                (Some(&arg), ..) => self.written(arg, depth + 1),
                (None, DeclKind::TypeParameter, _, Some(default)) => {
                    let default = self.written(default, depth + 1);
                    self.types.substitute(default, &out)
                }
                (None, DeclKind::ValueParameter, Init::Value(default), _) => {
                    let context = Context { arguments: Some(self.types.arguments(&out)), ..self.context };
                    match self.within(context, |typer| typer.constant(default)) {
                        Some(Constant::Int(value)) => {
                            let value = i64::try_from(value).ok()?;
                            self.types.id(TyKind::Constant(value)).plain()
                        }
                        _ => return None,
                    }
                }
                _ => return None,
            };
            out.push(ty);
        }
        Some(out)
    }

    pub(super) fn script_class(&mut self, id: DeclId, args: Option<List>, scope: ScopeId, depth: u32) -> QTy {
        let decl = *self.program.decl(id);
        let owner = Owner::Script(id);
        if decl.templates.is_empty() {
            let fits = args.is_none() || decl.flags.has(Flags::SPECIALIZED);
            return if fits { self.types.class(owner, &[]).plain() } else { QTy::UNKNOWN };
        }
        if args.is_none() {
            let inside = decl.inner.is_some_and(|inner| self.program.reaches(scope, |scope| scope == inner));
            if !inside {
                return QTy::UNKNOWN;
            }
            let own: Vec<QTy> =
                (0..decl.templates.len()).map(|k| self.types.id(TyKind::Parameter(k as u16)).plain()).collect();
            return self.types.class(owner, &own).plain();
        }
        let Some(args) = self.template_arguments_for(decl.templates, args, depth) else { return QTy::UNKNOWN };
        if self.program.is_specialised(id) {
            return self.specialised_class(id, &args, depth);
        }
        self.types.class(owner, &args).plain()
    }

    pub(super) fn specialised_class(&mut self, id: DeclId, args: &[QTy], depth: u32) -> QTy {
        let mut specials = self.specials.remove(&id).unwrap_or_else(|| {
            let decl = self.program.decl(id);
            let same = self.program.scope_of(decl.scope).named(decl.name).map(|one| (one, self.program.decl(one)));
            let special = same.filter(|(_, one)| one.flags.has(Flags::SPECIALIZED)).map(|(class, one)| {
                let is_full = one.templates.is_empty();
                Special { class, is_full, is_closed: false, args: None, steps: 0, depth: 0 }
            });
            special.collect()
        });
        let found = self.chosen_special(id, &mut specials, args, depth);
        self.specials.insert(id, specials);
        found
    }

    fn chosen_special(&mut self, id: DeclId, specials: &mut [Special], args: &[QTy], depth: u32) -> QTy {
        let mut sure = args.iter().all(|&arg| !self.is_open(arg));
        for special in specials {
            let fits = depth <= special.depth && self.written_steps.is_none_or(|steps| steps + special.steps <= STEPS);
            if let Some(own) = special.args.as_ref().filter(|_| fits) {
                if special.is_full && own == args && sure {
                    return self.types.class(Owner::Script(special.class), &[]).plain();
                }
                self.written_steps = self.written_steps.map(|steps| steps + special.steps);
                sure &= special.is_full && special.is_closed;
                continue;
            }
            let written = self.program.decl(special.class).arguments;
            let written = written.map_or_else(Vec::new, |list| self.program.list(list).collect());
            let before = self.written_steps;
            let own: Vec<QTy> = written.into_iter().map(|arg| self.written(arg, depth + 1)).collect();
            if special.is_full && own == args && sure {
                return self.types.class(Owner::Script(special.class), &[]).plain();
            }
            let is_closed = own.iter().all(|&arg| !self.is_open(arg));
            let is_known = own.iter().all(|&arg| !self.types.is_open(arg));
            if let (true, Some(before), Some(after)) = (is_known, before, self.written_steps) {
                *special = Special { args: Some(own), is_closed, steps: after - before, depth, ..*special };
            }
            sure &= special.is_full && is_closed;
        }
        if sure {
            self.types.class(Owner::Script(id), args).plain()
        } else {
            QTy::UNKNOWN
        }
    }

    fn hides_parameter(&self, decl: DeclId) -> bool {
        let decl = self.program.decl(decl);
        let here = self.program.scope_of(decl.scope);
        let around = here.parent.map(|around| self.program.scope_of(around));
        here.kind == ScopeKind::Block
            && decl.kind == DeclKind::Variable
            && around.is_some_and(|around| {
                around.kind == ScopeKind::Function
                    && around.named(decl.name).any(|one| self.program.decl(one).kind == DeclKind::Parameter)
            })
    }

    pub(super) fn declared_type(&mut self, decl: DeclId) -> QTy {
        if self.hides_parameter(decl) {
            return QTy::UNKNOWN;
        }
        let ty = self.type_of_declaration(decl);
        let scope = self.program.decl(decl).scope;
        match self.program.scope_of(scope).kind {
            ScopeKind::Block | ScopeKind::Function if self.is_in_instance(decl) => self.for_instance(ty),
            _ => ty,
        }
    }

    fn type_of_declaration(&mut self, id: DeclId) -> QTy {
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Enumerator => {
                let Some(owner) = self.program.scope_of(decl.scope).owner else { return QTy::UNKNOWN };
                self.types.id(TyKind::Enum(Owner::Script(owner))).plain()
            }
            DeclKind::Variable
            | DeclKind::Field
            | DeclKind::Parameter
            | DeclKind::ValueParameter
            | DeclKind::Property => {
                let Some(node) = decl.ty.filter(|_| !decl.flags.has(Flags::PACK)) else { return QTy::UNKNOWN };
                if decl.flags.has(Flags::BIT_FIELD) {
                    return QTy::UNKNOWN;
                }
                let ty = if self.program.has_auto(node) {
                    self.type_from_initializer(id, node)
                } else {
                    let ty = self.written(node, 0);
                    self.sized_by_initializer(ty, node, decl.init)
                };
                self.adjusted_declared(ty, decl.kind, decl.flags)
            }
            kind if decl.is_callable() && kind != DeclKind::Constructor => match self.signature(id) {
                Answer::Yes(signature) => self.types.signature(signature).result,
                _ => QTy::UNKNOWN,
            },
            _ => QTy::UNKNOWN,
        }
    }

    fn adjusted_declared(&mut self, ty: QTy, kind: DeclKind, flags: Flags) -> QTy {
        if kind == DeclKind::Parameter {
            let ty = self.array_to_pointer(ty);
            let by_value = self.types.referred(ty).1.is_none();
            return if flags.has(Flags::OUT) && by_value { self.types.reference(ty, Binding::Lvalue) } else { ty };
        }
        if flags.has(Flags::CONSTEXPR) {
            self.constant_type(ty)
        } else {
            ty
        }
    }

    fn sized_by_initializer(&mut self, ty: QTy, node: TypeNodeId, init: Init) -> QTy {
        let TyKind::Array(element, None) = self.types.kind(ty.id) else { return ty };
        let node = match self.program.node(node) {
            TypeNode::Const(inner) => self.program.node(inner),
            node => node,
        };
        if matches!(node, TypeNode::Array(_, Some(_))) {
            return ty;
        }
        let (Init::Value(expr) | Init::Braces(expr)) = init else { return ty };
        let size = match self.program.expr_kind(expr) {
            ExprKind::Braces { items, designated: false } => {
                let first = self.program.list(items).next().map(|item| self.program.expr_kind(item));
                if let (Some(ExprKind::Literal(Literal::Text { length, .. })), 1) = (first, items.len()) {
                    if element.is_unknown() && self.program.extent == Extent::Part {
                        return ty;
                    }
                    if matches!(self.types.kind(element.id), TyKind::Number(Number::Char | Number::Wchar)) {
                        let id = self.types.id(TyKind::Array(element, Some(u64::from(length) + 1)));
                        return QTy { id, constant: ty.constant };
                    }
                }
                let expands = self
                    .program
                    .list(items)
                    .any(|item| matches!(self.program.expr_kind(item), ExprKind::Expand(_) | ExprKind::Opaque));
                (!expands).then_some(items.len() as u64)
            }
            ExprKind::Literal(Literal::Text { length, .. }) => Some(u64::from(length) + 1),
            _ => None,
        };
        let id = self.types.id(TyKind::Array(element, size));
        QTy { id, constant: ty.constant }
    }

    fn type_from_initializer(&mut self, id: DeclId, node: TypeNodeId) -> QTy {
        let decl = *self.program.decl(id);
        let expr = match decl.init {
            Init::Value(expr) => Some(expr),
            Init::Paren(list) if list.len() == 1 => self.program.list(list).next(),
            Init::Braces(expr) => match self.program.expr_kind(expr) {
                ExprKind::Braces { items, designated: false } if items.len() == 1 => self.program.list(items).next(),
                _ => None,
            },
            _ => None,
        };
        let Some(expr) = expr else { return QTy::UNKNOWN };
        let scope = self.program.scope_of(decl.scope);
        let from = match scope.kind {
            ScopeKind::Block | ScopeKind::Function => self.value(expr, Use::default()),
            _ => {
                let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class);
                let context = Context { live: decl.live, class, ..Context::default() };
                self.within(context, |typer| typer.value(expr, Use::default()))
            }
        };
        self.deduce_auto(node, &from)
    }

    pub fn deduce_auto(&mut self, ty: TypeNodeId, from: &Value) -> QTy {
        if let TypeNode::Reference(inner, binding) = self.program.node(ty) {
            let forwards = binding == Binding::Rvalue && self.program.node(inner) == TypeNode::Auto;
            let binding = if forwards && from.place == Place::Object { Binding::Lvalue } else { binding };
            let inner = self.auto_from(inner, from.ty);
            return if inner.is_unknown() { inner } else { self.types.reference(inner, binding) };
        }
        let from = self.array_to_pointer(from.ty).without_const();
        self.auto_from(ty, from)
    }

    fn auto_from(&mut self, ty: TypeNodeId, from: QTy) -> QTy {
        match self.program.node(ty) {
            TypeNode::Auto => match self.types.kind(from.id) {
                TyKind::Functions(set) => match *Rc::clone(&self.types.set(set).list) {
                    [Candidate { signature, templates: 0, on_object: false, .. }] if self.types.set(set).complete => {
                        let function = self.types.function_type(signature);
                        self.types.pointer(function)
                    }
                    _ => QTy::UNKNOWN,
                },
                TyKind::Braces(_) | TyKind::Void => QTy::UNKNOWN,
                _ => from,
            },
            TypeNode::Const(inner) => {
                let inner = self.auto_from(inner, from);
                self.constant_type(inner)
            }
            TypeNode::Pointer(inner) => match self.types.kind(from.id) {
                TyKind::Pointer(to) => {
                    let to = self.auto_from(inner, to);
                    self.pointer_to(to)
                }
                _ => QTy::UNKNOWN,
            },
            _ => QTy::UNKNOWN,
        }
    }

    pub fn with_auto(&mut self, ty: TypeNodeId, stands: QTy) -> QTy {
        match self.program.node(ty) {
            TypeNode::Auto => stands,
            TypeNode::Const(inner) => {
                let inner = self.with_auto(inner, stands);
                self.constant_type(inner)
            }
            TypeNode::Pointer(inner) => {
                let inner = self.with_auto(inner, stands);
                self.pointer_to(inner)
            }
            TypeNode::Reference(inner, binding) => {
                let inner = self.with_auto(inner, stands);
                self.types.reference(inner, binding)
            }
            _ => self.written(ty, 0),
        }
    }

    pub(super) fn declared_signature(&mut self, id: DeclId) -> Answer<SignatureId> {
        let decl = *self.program.decl(id);
        if !decl.is_callable() {
            return Answer::Unknown;
        }
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let mut required = 0;
        let mut types = Vec::with_capacity(params.len());
        for (k, param) in params.into_iter().enumerate() {
            let one = *self.program.decl(param);
            if one.flags.has(Flags::PACK) {
                return Answer::Unknown;
            }
            if one.init == Init::None && one.tokens.is_none() && !one.flags.has(Flags::DEFAULTED) {
                required = k as u16 + 1;
            }
            let ty = self.declared(param);
            types.push(ty.without_const());
        }
        let result = match (decl.kind, decl.ty) {
            (DeclKind::Constructor, _) => QTy::VOID,
            (_, None) => QTy::UNKNOWN,
            (_, Some(node)) if self.program.has_auto(node) => {
                if decl.live == Live::WhenInstantiated {
                    QTy::UNKNOWN
                } else {
                    let stands = self.returns(id);
                    self.with_auto(node, stands)
                }
            }
            (_, Some(node)) => self.written(node, 0),
        };
        let signature = Signature {
            params: types.into(),
            result,
            required,
            variadic: decl.flags.has(Flags::VARIADIC),
            constant: decl.flags.has(Flags::CONST),
        };
        Answer::Yes(self.types.signature_id(signature))
    }

    pub fn functions(&mut self, decls: &[DeclId]) -> Overloads {
        if decls.len() <= LINEAR {
            return self.distinct_functions(decls);
        }
        let args = self.types.arguments(&[]);
        if let Some(known) = self.function_sets.get(decls, args) {
            return known;
        }
        let set = self.distinct_functions(decls);
        self.function_sets.add(decls, args, &set);
        set
    }

    fn distinct_functions(&mut self, decls: &[DeclId]) -> Overloads {
        let set = self.candidates(decls, &[]);
        if set.list.len() < 2 {
            return set;
        }
        let mut list: Vec<Candidate> = Vec::with_capacity(set.list.len());
        let mut by_params: HashMap<Box<[QTy]>, Vec<usize>> = HashMap::default();
        let mut groups: Vec<Vec<DeclId>> = Vec::with_capacity(set.list.len());
        for new in set.list.iter() {
            let same = if set.list.len() <= LINEAR {
                list.iter().position(|old| self.is_same_function(old, new))
            } else {
                let twins = by_params.entry(self.types.signature(new.signature).params.clone()).or_default();
                let same = twins.iter().copied().find(|&k| self.is_same_function(&list[k], new));
                if same.is_none() {
                    twins.push(list.len());
                }
                same
            };
            let Some(k) = same else {
                list.push(*new);
                groups.push(new.decl.into_iter().collect());
                continue;
            };
            groups[k].extend(new.decl);
            let old = Rc::clone(self.types.signature(list[k].signature));
            let required = old.required.min(self.types.signature(new.signature).required);
            let required = required.min(self.required_together(&groups[k]));
            list[k].signature = self.types.signature_id(Signature { required, ..Signature::clone(&old) });
        }
        Overloads { list: list.into(), complete: set.complete }
    }

    /// `f(int32 a, int32 b = 1);` and later `f(int32 a = 0, int32 b);` can be called without arguments.
    pub(super) fn required_together(&self, decls: &[DeclId]) -> u16 {
        let lists: Vec<Vec<DeclId>> =
            decls.iter().map(|&decl| self.program.list(self.program.decl(decl).params).collect()).collect();
        let count = lists.iter().map(Vec::len).max().unwrap_or(0);
        if count == 0 {
            return u16::MAX;
        }
        let has_value = |param: &DeclId| {
            let param = self.program.decl(*param);
            param.init != Init::None || !param.tokens.is_none() || param.flags.has(Flags::DEFAULTED)
        };
        let is_needed = |&k: &usize| !lists.iter().filter_map(|list| list.get(k)).any(has_value);
        (0..count).rev().find(is_needed).map_or(0, |k| k as u16 + 1)
    }

    pub(super) fn is_same_function(&self, a: &Candidate, b: &Candidate) -> bool {
        let space = |one: &Candidate| {
            let scope = self.program.decl(one.decl?).scope;
            let around = self.program.scope_of(scope);
            let named = self.program.decl(around.owner?).name != Symbol::NONE;
            (around.kind == ScopeKind::Namespace && named).then_some(scope)
        };
        if matches!((space(a), space(b)), (Some(x), Some(y)) if x != y) {
            return false;
        }
        let (x, y) = (self.types.signature(a.signature), self.types.signature(b.signature));
        a.templates == b.templates
            && x.params == y.params
            && (x.variadic, x.constant) == (y.variadic, y.constant)
            && !x.params.iter().any(|&param| self.types.is_open(param))
            && !self.is_constrained(a)
            && !self.is_constrained(b)
            && self.has_follower(a) == self.has_follower(b)
    }

    pub fn is_scoped(&self, owner: Owner) -> Option<bool> {
        match owner {
            Owner::Script(decl) => Some(self.program.decl(decl).flags.has(Flags::SCOPED)),
            Owner::Library(k) => match self.library.form(k) {
                TypeForm::Enum { scoped } => scoped,
                _ => None,
            },
        }
    }
}

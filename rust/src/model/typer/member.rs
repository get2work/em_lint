use super::bases::{Found, Lookup, Origin};
use super::{Answer, Place, Relation, Shape, Typer, Use, Value};
use crate::base::{HashMap, HashSet};
use crate::model::problem::{AccessUse, Kind, Parts, Problem, Report};
use crate::model::program::{Access, DeclId, DeclKind, Extent, Flags, Found as Meaning, Init, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Literal, Part, Path, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub enum Member {
    Field { ty: QTy, decl: Option<DeclId> },
    Methods(Overloads),
}

enum Target {
    Class(QTy, Place),
    WrongArrow,
    NoClass,
    Unknown,
}

const ARROWS: usize = 8;

static PRIVATE_BASE: Kind = Kind {
    rule: "access",
    text: "`{name}` is inherited through a private base of {type}",
    live: &[Live::Always],
    silent: None,
};
static PROTECTED_BASE: Kind = Kind {
    rule: "access",
    text: "`{name}` is protected and cannot be reached through {type} here",
    live: &[Live::Always],
    silent: None,
};
static PROTECTED_FRIEND: Kind = Kind {
    rule: "access",
    text: "`{name}` is protected through {type}; a friend class cannot use it on this object",
    live: &[Live::Always],
    silent: None,
};
static NO_MEMBERS: Kind = Kind {
    rule: "member",
    text: "{type} has no members, so there is no `{name}`",
    live: &[Live::WhenInstantiated],
    silent: None,
};
static TOO_EARLY: Kind = Kind {
    rule: "order",
    text: "`{name}` of {type} is used above the definition of the class; move the definition up",
    live: &[Live::Always],
    silent: None,
};
static NO_THIS: Kind = Kind {
    rule: "member",
    text: "there is no `this` in the static method `{name}`",
    live: &[Live::Always],
    silent: None,
};

static NO_CLASS: Kind =
    Kind { rule: "member", text: "there is no `this` outside of a class", live: &[Live::Always], silent: None };
static NO_BASE: Kind =
    Kind { rule: "member", text: "{type} is not a base of {type2}", live: &[Live::Always], silent: None };
static NO_SETTER: Kind = Kind {
    rule: "const",
    text: "the property `{name}` has no `set`, so nothing can be assigned to it",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static NO_GETTER: Kind = Kind {
    rule: "const",
    text: "the property `{name}` has no `get`, so it cannot be read",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static CONST_OBJECT: Kind = Kind {
    rule: "const",
    text: "the property `{name}` cannot be read from a constant object, because its `get` is not constant",
    live: &[Live::Always],
    silent: None,
};
pub(super) static CONST_GETTER: Kind = Kind {
    rule: "const",
    text:
        "the lambda holds a constant copy here, and the property `{name}` cannot be read from it; capture it with `&`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    /// In `[&]() { s->set(1); }` the compiler holds a pointer to the object `s`.
    fn is_captured_by_reference(&self, object: &Value) -> bool {
        let Some(lambda) = self.context.lambda.map(|lambda| self.program.decl(lambda)) else { return false };
        let Some(expr) = object.expr else { return false };
        let Meaning::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let decl = self.program.decl(id);
        let local = matches!(self.program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function);
        let named = |capture: ExprId| {
            matches!(self.program.expr_kind(capture), ExprKind::Capture { name, by_reference: true, .. }
                if name.is_none_or(|name| name == decl.name))
        };
        local && decl.at < lambda.at && self.program.list::<ExprId>(lambda.inits).any(named)
    }

    /// `my_o` in `(int64 a) => my_o.hp`: a constant copy of an object that is not constant itself
    fn is_copied_into_lambda(&mut self, object: &Value) -> bool {
        let Some(expr) = object.expr.filter(|_| object.ty.constant && self.context.lambda.is_some()) else {
            return false;
        };
        let Meaning::Decl(id) = self.program.found(expr, &self.library) else { return false };
        if self.program.decl(id).kind != DeclKind::Variable {
            return false;
        }
        let (of, reference) = {
            let ty = self.declared(id);
            self.types.referred(ty)
        };
        !of.constant && reference.is_none()
    }

    /// `each->init();` compiles for an object `each` with a delegate `init`, and `p.init();` for a pointer.
    /// The compiler does not check the access to a private field that is only bound to a reference.
    /// `int32& r = object->part.field;` compiles, whatever `object` is.
    pub(super) fn drop_arrows_in(&mut self, count: usize, expr: ExprId) {
        let (mut next, mut places) = (expr, Vec::new());
        while let ExprKind::Member { base, path, .. } = self.program.expr_kind(next) {
            places.extend(self.program.path(path).last().map(|part| part.at));
            next = base;
        }
        let new = self.reports.split_off(count);
        let is_arrow = |report: &Report| {
            matches!(report.problem, Problem::Arrow { called: false, .. }) && places.contains(&report.at)
        };
        self.reports.extend(new.into_iter().filter(|report| !is_arrow(report)));
    }

    pub(super) fn drop_private_reads(&mut self, count: usize, bound: &[ExprId], arrows: bool) {
        let (mut open, mut places) = (bound.to_vec(), Vec::new());
        while let Some(expr) = open.pop() {
            match self.program.expr_kind(expr) {
                ExprKind::Member { path, .. } => places.extend(self.program.path(path).last().map(|part| part.at)),
                ExprKind::Conditional { yes, no, .. } => open.extend([yes, no]),
                _ => {}
            }
        }
        let new = self.reports.split_off(count);
        let unread = |report: &Report| {
            let read = match report.problem {
                Problem::Private { access: AccessUse::Read, .. } => true,
                Problem::Other { kind, .. } => kind == &PROTECTED_FRIEND,
                Problem::Arrow { called: false, .. } => arrows,
                _ => false,
            };
            read && places.contains(&report.at)
        };
        self.reports.extend(new.into_iter().filter(|report| !unread(report)));
    }

    /// `int32 k; k = g->raw[0];` compiles for an object `g`.
    fn is_array_behind(&mut self, class: QTy, name: Symbol) -> bool {
        self.field_behind(class, name).is_some_and(|ty| matches!(self.types.kind(ty.id), TyKind::Array(..)))
    }

    fn named_reference(&self, expr: ExprId) -> bool {
        let Some(lambda) = self.context.lambda else { return false };
        let Meaning::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let decl = self.program.decl(id);
        decl.kind == DeclKind::Variable
            && self.program.list(self.program.decl(lambda).inits).any(|capture| {
                matches!(self.program.expr_kind(capture), ExprKind::Capture {
                    name: Some(name), by_reference: true, value: None
                } if name == decl.name)
            })
    }

    pub(super) fn check_converted_fields(&mut self, to: QTy, args: &[ExprId]) {
        let &[first, second] = args else { return };
        let TyKind::Class(Owner::Library(k), types) = self.types.kind(to.id) else { return };
        match (self.library.type_name(k), &self.types.args(types)[..]) {
            ("std::pair", &[left, right]) => {
                self.check_integer_read(first, Some(left));
                self.check_integer_read(second, Some(right));
            }
            ("std::vector", &[element]) if matches!(self.program.expr_kind(first), ExprKind::Literal(_)) => {
                self.check_integer_read(second, Some(element));
            }
            _ => {}
        }
    }

    pub(super) fn check_integer_read(&mut self, expr: ExprId, converted_to: Option<QTy>) {
        let ExprKind::Member { base, path, arrow } = self.program.expr_kind(expr) else { return };
        let &[part] = self.program.path(path) else { return };
        let Some(object) = self.values[base.0 as usize] else { return };
        if !self.checks_index_use()
            || self.context.function.is_some() && !self.in_plain_function()
            || self.context.arguments.is_some()
            || self.context.class.is_some()
            || self.context.lambda.is_some()
            || object.shape != Shape::Name
            || part.args.is_some()
            || self.is_open(object.ty)
            || !matches!(self.program.found(base, &self.library), Meaning::Decl(id)
                if self.program.decl(id).kind == DeclKind::Variable)
            || !matches!(self.target(&object, arrow), Target::WrongArrow)
        {
            return;
        }
        let class = match self.types.kind(object.ty.id) {
            TyKind::Pointer(to) if converted_to.is_some() => to,
            TyKind::Class(..) => object.ty,
            _ => return,
        };
        let Lookup::Found(found) = self.lookup(class, part.name) else { return };
        let Some((field, decl)) = self.field_of(&found) else { return };
        let ordinary = match decl {
            Some(id) => {
                let field = self.program.decl(id);
                field.kind == DeclKind::Field && !field.flags.has(Flags::STATIC)
            }
            None => self.is_of(class, "std::pair"),
        };
        let integer = |ty| self.number_of(ty).is_some_and(|n| n.is_signed() && !n.is_float());
        if ordinary && integer(field) && converted_to.is_none_or(|to| integer(to) && to.id != field.id) {
            let problem = Problem::Arrow { base: object.ty, arrow, called: false, library_argument: false };
            self.report(part.at, problem, &[object]);
        }
    }

    pub(super) fn check_weak_binding(&mut self, expr: ExprId, to: QTy) {
        let ExprKind::Member { base, path, arrow: true } = self.program.expr_kind(expr) else { return };
        let &[part] = self.program.path(path) else { return };
        let Some(object) = self.values[base.0 as usize] else { return };
        if part.args.is_some() || !self.is_of(object.ty, "std::weak_ptr") || !self.in_plain_function() {
            return;
        }
        let Some(held) = self.owned_class(object.ty) else { return };
        if matches!(object.shape, Shape::Name | Shape::Field)
            && matches!(self.target(&object, true), Target::WrongArrow)
            && matches!(self.lookup(object.ty, part.name), Lookup::Nothing)
            && self.field_behind(held, part.name) == Some(to)
        {
            self.report(part.at, Problem::NoMember { base: object.ty, name: part.name, call: false }, &[object]);
        }
    }

    pub(super) fn check_bound_element(&mut self, expr: ExprId) {
        let ExprKind::Index { base: member, .. } = self.program.expr_kind(expr) else { return };
        let ExprKind::Member { base, path, arrow: true } = self.program.expr_kind(member) else { return };
        let &[part] = self.program.path(path) else { return };
        let object = self.value(base, Use::default());
        if matches!(self.target(&object, true), Target::WrongArrow)
            && self.is_array_behind(object.ty, part.name)
            && !self.is_captured_by_reference(&object)
            && !self.is_behind_class_arrow(base)
        {
            let problem = Problem::Arrow { base: object.ty, arrow: true, called: false, library_argument: false };
            self.report(part.at, problem, &[object]);
        }
    }

    /// In a template nobody uses, the compiler knows the types of `int32 n`, `auto n = 1` and of the fields, but not of globals.
    fn has_known_type(&self, name: ExprId) -> bool {
        let Meaning::Decl(id) = self.program.found(name, &self.library) else { return false };
        let decl = self.program.decl(id);
        let scope = self.program.scope_of(decl.scope);
        match (decl.kind, scope.kind) {
            (DeclKind::Variable, ScopeKind::Block) => match (decl.ty.map(|ty| self.program.node(ty)), decl.init) {
                (Some(TypeNode::Auto), Init::Value(value)) => {
                    matches!(self.program.expr_kind(value), ExprKind::Literal(_))
                }
                (Some(TypeNode::Auto), _) => false,
                _ => true,
            },
            (DeclKind::Field, ScopeKind::Class) => {
                scope.owner.is_some_and(|class| !self.program.decl(class).templates.is_empty())
            }
            _ => false,
        }
    }

    fn is_outside_of_classes(&self) -> bool {
        let Some(function) = self.context.function.map(|function| self.program.decl(function)) else { return false };
        let scope = self.program.scope_of(function.scope).kind;
        self.context.this.is_none()
            && self.context.class.is_none()
            && function.kind == DeclKind::Function
            && !function.flags.has(Flags::FRIEND)
            && matches!(scope, ScopeKind::File | ScopeKind::Namespace)
    }

    /// In a branch `if constexpr` discards, the compiler knows the members of locals and parameters only.
    fn is_block_local(&self, name: ExprId) -> bool {
        let Meaning::Decl(id) = self.program.found(name, &self.library) else { return false };
        let scope = self.program.decl(id).scope;
        matches!(self.program.scope_of(scope).kind, ScopeKind::Block | ScopeKind::Function)
    }

    pub(super) fn field_behind(&mut self, class: QTy, name: Symbol) -> Option<QTy> {
        match self.lookup(class, name) {
            Lookup::Found(found) => self.field_of(&found).map(|(ty, _)| ty),
            _ => None,
        }
    }

    pub fn member(&mut self, base: &Value, name: Symbol, arrow: bool) -> Answer<Member> {
        match self.target(base, arrow) {
            Target::Class(class, _) => match self.lookup(class, name) {
                Lookup::Nothing | Lookup::Ambiguous => Answer::No,
                Lookup::Unknown | Lookup::Mixed => Answer::Unknown,
                Lookup::Found(found) => Answer::Yes(match self.field_of(&found) {
                    Some((ty, decl)) => Member::Field { ty, decl },
                    None => Member::Methods(self.methods_of(&found)),
                }),
            },
            Target::WrongArrow | Target::NoClass => Answer::No,
            Target::Unknown => Answer::Unknown,
        }
    }

    pub(super) fn is_number_field(&mut self, expr: ExprId) -> bool {
        let ExprKind::Member { base, path, arrow } = self.program.expr_kind(expr) else { return false };
        let Some(name) = self.program.path(path).last().map(|part| part.name) else { return false };
        let object = self.value(base, Use::default());
        let class = match self.types.kind(object.ty.id) {
            TyKind::Pointer(to) if arrow => to,
            _ if !arrow => object.ty,
            _ => return false,
        };
        self.is_class(class) && self.field_behind(class, name).is_some_and(|ty| self.number_of(ty).is_some())
    }

    pub(super) fn property_type(&mut self, expr: ExprId) -> Option<QTy> {
        let ExprKind::Member { base, path, arrow } = self.program.expr_kind(expr) else { return None };
        let name = self.program.path(path).last()?.name;
        let object = self.value(base, Use::default());
        let class = match self.types.kind(object.ty.id) {
            TyKind::Pointer(to) if arrow => to,
            _ if !arrow => object.ty,
            _ => return None,
        };
        let Lookup::Found(found) = self.lookup(class, name) else { return None };
        let (ty, decl) = self.field_of(&found)?;
        (self.program.decl(decl?).kind == DeclKind::Property).then(|| self.types.referred(ty).0)
    }

    fn field_of(&mut self, found: &Found) -> Option<(QTy, Option<DeclId>)> {
        match &found.origin {
            Origin::Field(ty) => Some((*ty, None)),
            Origin::Script(decls) => {
                let decl = decls[0];
                if matches!(self.program.decl(decl).kind, DeclKind::Function | DeclKind::Operator(_)) {
                    return None;
                }
                let declared = self.declared(decl);
                let args = self.class_of(found.class).map(|(_, args)| args);
                Some((self.types.substitute(declared, args.as_deref().unwrap_or(&[])), Some(decl)))
            }
            Origin::Methods(_) => None,
        }
    }

    fn has_only_own_methods(&self, found: &Found) -> bool {
        let Origin::Script(decls) = &found.origin else { return false };
        decls.iter().all(|&id| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Function && !decl.flags.has(Flags::STATIC)
        })
    }

    fn is_class(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(..))
    }

    fn target(&mut self, base: &Value, arrow: bool) -> Target {
        match self.types.kind(base.ty.id) {
            TyKind::Class(..) if arrow => self.behind_arrow(base),
            TyKind::Class(..) => Target::Class(base.ty, base.place),
            TyKind::Pointer(to) | TyKind::Array(to, _) if arrow && self.is_class(to) => {
                Target::Class(to, Place::Object)
            }
            TyKind::Pointer(to) if !arrow && self.is_class(to) => Target::WrongArrow,
            TyKind::Number(_) | TyKind::Enum(_) => Target::NoClass,
            TyKind::Delegate(_) if !arrow && matches!(base.shape, Shape::Name | Shape::Field) => Target::NoClass,
            TyKind::Void if base.shape == Shape::Call => Target::NoClass,
            _ => Target::Unknown,
        }
    }

    /// `owner->field->x` compiles for a `std::unique_ptr` and a field that is no pointer.
    fn is_behind_class_arrow(&mut self, expr: ExprId) -> bool {
        let ExprKind::Member { base, arrow: true, .. } = self.program.expr_kind(expr) else { return false };
        let object = self.value(base, Use::default());
        self.is_class(object.ty)
    }

    fn behind_arrow(&mut self, base: &Value) -> Target {
        let mut class = base.ty;
        for step in 0..ARROWS {
            let set = self.operators(Op::Arrow, class, None);
            if set.list.is_empty() {
                return if set.complete && step == 0 { Target::WrongArrow } else { Target::Unknown };
            }
            let is_const = |k: usize| self.types.signature(set.list[k].signature).constant;
            let find = |constant: bool| (0..set.list.len()).find(|&k| is_const(k) == constant);
            let Some(k) = find(class.constant).or_else(|| find(true).filter(|_| !class.constant)) else {
                return Target::Unknown;
            };
            let result = self.types.signature(set.list[k].signature).result;
            let (result, _) = self.types.referred(result);
            match self.types.kind(result.id) {
                TyKind::Pointer(to) if self.is_class(to) => {
                    if step == 0 && self.is_script_class(to) {
                        self.implicit_method(base, &set, result);
                    }
                    return Target::Class(to, Place::Object);
                }
                TyKind::Class(..) => class = result,
                TyKind::Pointer(to) if matches!(self.types.kind(to.id), TyKind::Number(_) | TyKind::Enum(_)) => {
                    return Target::NoClass
                }
                _ => return Target::Unknown,
            }
        }
        Target::Unknown
    }

    pub(super) fn lambda_object(&self, expr: ExprId) -> Option<DeclId> {
        let ty = self.lambda_storage(expr)?;
        let TyKind::Class(Owner::Script(id), args) = self.types.kind(ty.id) else { return None };
        let class = self.program.decl(id);
        (self.types.args(args).is_empty()
            && class.templates.is_empty()
            && class.arguments.is_none()
            && !class.flags.has(Flags::INCOMPLETE)
            && !class.flags.has(Flags::UNION)
            && class.live == Live::Always
            && self.program.bases_of(id).is_empty()
            && !self.program.scope_of(class.inner?).unsure)
            .then_some(id)
    }

    pub(super) fn member_value(&mut self, expr: ExprId, base: ExprId, path: Path, arrow: bool, usage: Use) -> Value {
        let whole = base;
        if matches!(self.program.expr_kind(base), ExprKind::This) && self.is_outside_of_classes() {
            self.report(self.start(base), Problem::Other { kind: &NO_CLASS, parts: Parts::default() }, &[]);
            return Value::UNKNOWN;
        }
        if self.refuse_dot(base, path) {
            return Value::UNKNOWN;
        }
        let object = self.value(base, Use::default());
        if !arrow && !usage.address && self.member_on_function(object, path, usage.called.then_some(expr)) {
            return Value::UNKNOWN;
        }
        if self.refuse_arms(base) || !arrow && self.refuse_unnamed_arms(base) {
            return Value::UNKNOWN;
        }
        if arrow && matches!(self.types.kind(object.ty.id), TyKind::Pointer(_)) && self.refuse_index(base) {
            return Value::UNKNOWN;
        }
        let parts = self.program.path(path);
        let Some(&last) = parts.last() else { return Value::UNKNOWN };
        let qualifier = parts.iter().rev().nth(1).copied();
        let (name, at) = (last.name, last.at);
        let is_plain = match self.types.kind(object.ty.id) {
            TyKind::Array(..) if object.shape == Shape::Literal => true,
            TyKind::Array(..) => !matches!(self.program.expr_kind(whole), ExprKind::Index { .. }),
            TyKind::Pointer(to) => matches!(self.types.kind(to.id), TyKind::Number(_) | TyKind::Enum(_)),
            _ => false,
        };
        if is_plain && !arrow && name != Symbol::DESTRUCTOR {
            self.report(at, Problem::NotAClass { base: object.ty, name }, &[object]);
            return Value::UNKNOWN;
        }
        let (class, place) = match self.target(&object, arrow) {
            Target::Class(class, place) => (class, place),
            Target::WrongArrow => {
                let Use { called, library_argument, .. } = usage;
                let behind = match self.types.kind(object.ty.id) {
                    TyKind::Pointer(to) => to,
                    _ => object.ty,
                };
                if self.program.extent == Extent::Part && matches!(self.lookup(behind, name), Lookup::Unknown) {
                    return Value::UNKNOWN;
                }
                let field = self.field_behind(behind, name).filter(|_| called);
                let is_callable = |typer: &Typer, ty: QTy| match typer.types.kind(ty.id) {
                    TyKind::Delegate(_) => true,
                    TyKind::Pointer(to) => matches!(typer.types.kind(to.id), TyKind::Function(_)),
                    _ => false,
                };
                match field {
                    None if arrow && !called && self.is_array_behind(behind, name) => return Value::UNKNOWN,
                    _ if arrow && !self.is_of(object.ty, "std::weak_ptr") && self.is_behind_class_arrow(whole) => {
                        return Value::UNKNOWN;
                    }
                    Some(ty) if is_callable(self, ty) => (behind, Place::Object),
                    Some(ty) if arrow || !matches!(self.types.kind(ty.id), TyKind::Class(..)) => return Value::UNKNOWN,
                    _ if self.is_captured_by_reference(&object) => {
                        if arrow
                            && called
                            && qualifier.is_none()
                            && last.args.is_none()
                            && self.program.extent == Extent::Whole
                            && self.context.arguments.is_none()
                            && self.is_script_class(behind)
                            && !self.is_open(behind)
                            && name != Symbol::DESTRUCTOR
                            && self.named_reference(whole)
                            && matches!(self.lookup(behind, name), Lookup::Nothing)
                        {
                            let problem = Problem::NoMember { base: behind.without_const(), name, call: true };
                            self.report(at, problem, &[object]);
                        }
                        return Value::UNKNOWN;
                    }
                    _ => {
                        self.report(at, Problem::Arrow { base: object.ty, arrow, called, library_argument }, &[object]);
                        return Value::UNKNOWN;
                    }
                }
            }
            Target::NoClass if name == Symbol::DESTRUCTOR => return Value::UNKNOWN,
            Target::NoClass => {
                let known = self.context.live != Live::Discarded || self.is_block_local(whole);
                let numeric_result = matches!(self.types.kind(object.ty.id), TyKind::Number(_))
                    && !usage.called
                    && matches!(
                        self.program.expr_kind(base),
                        ExprKind::Call { .. } | ExprKind::Cast { .. } | ExprKind::Binary { .. }
                    );
                if known && (!arrow || numeric_result || matches!(object.shape, Shape::Name | Shape::Field)) {
                    self.report(at, Problem::NotAClass { base: object.ty, name }, &[object]);
                    let number = self.number_of(object.ty).is_some() && self.has_known_type(base);
                    if number && !arrow && self.context.arguments.is_none() {
                        let parts = Parts { names: [name; 2], types: [Some(object.ty), None], ..Parts::default() };
                        self.report(at, Problem::Other { kind: &NO_MEMBERS, parts }, &[object]);
                    }
                }
                return Value::UNKNOWN;
            }
            Target::Unknown => return Value::UNKNOWN,
        };
        if !(arrow && self.is_class(object.ty)) && self.is_used_too_early(class, at) {
            let parts = Parts { types: [Some(class.without_const()), None], names: [name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &TOO_EARLY, parts }, &[]);
            return Value::UNKNOWN;
        }
        let searched = match qualifier {
            Some(qualifier) => match self.named_base(class, qualifier) {
                Answer::Yes(base) => base,
                _ => return Value::UNKNOWN,
            },
            None => class,
        };
        let base = class.without_const();
        let direct = !arrow && qualifier.is_none() && last.args.is_none() && !usage.address && !usage.library_argument;
        let receiver = |typer: &Typer| direct.then(|| typer.lambda_object(whole)).flatten();
        let found = match self.lookup(searched, name) {
            Lookup::Found(found) => found,
            Lookup::Nothing if name == Symbol::DESTRUCTOR => return Value::UNKNOWN,
            Lookup::Nothing => {
                if self.context.live != Live::Discarded || self.is_block_local(whole) {
                    let checked = receiver(self).is_some();
                    self.report_body(at, Problem::NoMember { base, name, call: usage.called }, &[object], checked);
                }
                return Value::UNKNOWN;
            }
            Lookup::Ambiguous => {
                self.report(at, Problem::AmbiguousMember { base, name }, &[object]);
                return Value::UNKNOWN;
            }
            Lookup::Unknown | Lookup::Mixed => return Value::UNKNOWN,
        };
        if qualifier.is_none() {
            let before = self.reports.len();
            if self.is_locked(&found, class, name, usage, at) {
                if let Some([report]) = self.reports.get(before..) {
                    if let Problem::Private { class: owner, access: AccessUse::Read, .. } = report.problem {
                        if report.at == at && receiver(self) == Some(owner) && !self.has_friends(owner) {
                            self.reports[before].local = self.checked_body(at).map(crate::base::LocalCheck::Body);
                        }
                    }
                }
                return Value::UNKNOWN;
            }
        } else if !arrow && self.refuse_qualified_member(whole, path, class, &found, usage) {
            return Value::UNKNOWN;
        }
        if let Some((declared, decl)) = self.field_of(&found) {
            // `m.Base::last = 2;` compiles for a constant `m`.
            let ty = if qualifier.is_some() { base } else { class };
            let before = self.reports.len();
            let result = self.field_value(Value { ty, place, ..object }, name, declared, decl, usage, at);
            if let Some([report]) = self.reports.get(before..) {
                let checked = match report.problem {
                    Problem::FieldCalled { .. } => self.number_of(declared).is_some() && receiver(self).is_some(),
                    Problem::Other { kind, .. } if kind == &NO_SETTER || kind == &NO_GETTER => {
                        !self.is_open(declared)
                            && receiver(self).is_some_and(|owner| {
                                decl.is_some_and(|id| {
                                    self.program.decl(owner).inner == Some(self.program.decl(id).scope)
                                })
                            })
                            && self.field_property(expr, kind == &NO_SETTER)
                    }
                    _ => false,
                };
                if report.at == at && checked {
                    self.reports[before].local = self.checked_body(at).map(crate::base::LocalCheck::Body);
                }
            }
            return result;
        }
        self.objects.insert(expr, Value { ty: class, place, ..object });
        let wants_function = usage.wanted.is_some_and(|ty| {
            matches!(self.types.kind(ty.id), TyKind::Pointer(_) | TyKind::Delegate(_) | TyKind::Function(_))
        });
        let is_bound = wants_function && !self.has_only_own_methods(&found);
        if !(usage.called || usage.address || usage.written || is_bound) {
            let checked = receiver(self).is_some()
                && usage.wanted.is_some_and(|to| self.number_of(to).is_some())
                && matches!(&found.origin, Origin::Script(ids) if matches!(&ids[..], [id] if self.program.decl(*id).body.is_some()));
            self.report_body(at, Problem::MethodRead { base, name }, &[object], checked);
            return Value::UNKNOWN;
        }
        let key = (found.class.id, name);
        let ty = match self.members.functions.get(&key) {
            Some(&ty) => ty,
            None => {
                let set = self.methods_of(&found);
                let complete = set.complete;
                let ty = self.types.functions(set).plain();
                if complete {
                    self.members.functions.insert(key, ty);
                }
                ty
            }
        };
        Value::temporary(ty, Shape::Field)
    }

    /// `struct A; int64 f(A* a) { return a->n; } struct A { int64 n; };`: without the first line a function may use an
    /// object that is declared below.
    pub fn is_used_too_early(&self, class: QTy, at: u32) -> bool {
        let TyKind::Class(Owner::Script(id), _) = self.types.kind(class.id) else { return false };
        let decl = self.program.decl(id);
        let nested = self.program.scope_of(decl.scope).kind == ScopeKind::Class;
        decl.at < at
            && !nested
            && self.context.live == Live::Always
            && self.context.arguments.is_none()
            && self.is_defined_behind(class, at)
    }

    pub(super) fn restricted_base(&mut self, id: DeclId, through: QTy, at: u32) -> bool {
        let decl = *self.program.decl(id);
        let Some(this) = self.context.this else { return false };
        let Some(current) = self.context.class else { return false };
        let class = self.program.decl(current);
        if !matches!(self.program.scope_of(class.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            || class.arguments.is_some()
            || !class.templates.is_empty()
            || self.context.lambda.is_some()
            || self.context.arguments.is_some()
            || self.context.live != Live::Always
            || self.program.extent != Extent::Whole
            || decl.kind != DeclKind::Field
            || decl.flags.has(Flags::STATIC)
            || decl.flags.has(Flags::BIT_FIELD)
            || decl.access == Access::Private
        {
            return false;
        }
        let Some(owner) = self.program.scope_of(decl.scope).owner else { return false };
        let target = self.class_type(owner);
        if !matches!(
            self.relation(this, target),
            Answer::Yes(Relation::Base { ambiguous: false, is_virtual: false, .. })
        ) || self.has_friends(owner)
        {
            return false;
        }
        if !matches!(
            self.relation(through, target),
            Answer::Yes(Relation::Same | Relation::Base { ambiguous: false, is_virtual: false, .. })
        ) {
            return false;
        }
        let outside = self.relation(through, this).is_no();
        let mut class = through.without_const();
        let mut protected = decl.access == Access::Protected;
        while class.id != target.id {
            let Some((guard, _)) = self.class_of(class) else { return false };
            let Answer::Yes(bases) = self.bases(class) else { return false };
            let [(base, access, false)] = bases[..] else { return false };
            let imports = self.program.decl(guard).inner.is_none_or(|scope| {
                let scope = self.program.scope_of(scope);
                scope.unsure || scope.named(decl.name).any(|id| self.program.decl(id).kind == DeclKind::Using)
            });
            if imports || self.has_friends(guard) || self.is_open(base) {
                return false;
            }
            if access == Access::Private
                && matches!(self.relation(this, class), Answer::Yes(Relation::Base { ambiguous: false, .. }))
            {
                let parts = Parts { names: [decl.name; 2], types: [Some(class), None], ..Parts::default() };
                return self.report(at, Problem::Other { kind: &PRIVATE_BASE, parts }, &[]);
            }
            protected |= access == Access::Protected;
            class = base;
        }
        let parts = Parts { names: [decl.name; 2], types: [Some(through.without_const()), None], ..Parts::default() };
        protected && outside && self.report(at, Problem::Other { kind: &PROTECTED_BASE, parts }, &[])
    }

    fn refuse_qualified_member(&mut self, base: ExprId, path: Path, class: QTy, found: &Found, usage: Use) -> bool {
        let ExprKind::Name { scope, .. } = self.program.expr_kind(base) else { return false };
        let [.., qualifier, member] = *self.program.path(path) else { return false };
        let Some(args) = qualifier.args else { return false };
        let Meaning::Decl(object) = self.program.found(base, &self.library) else { return false };
        let local = self.program.decl(object);
        if local.kind != DeclKind::Variable || self.program.scope_of(local.scope).kind != ScopeKind::Block {
            return false;
        }
        let Some((owner, _)) = self.class_of(found.class) else { return false };
        let decl = *self.program.decl(owner);
        if member.args.is_some()
            || decl.name != qualifier.name
            || decl.templates.is_empty()
            || self.program.is_specialised(owner)
            || self.is_open(class)
            || !self.checked_caller(scope, member.at)
            || !matches!(
                self.relation(class, found.class),
                Answer::Yes(Relation::Base { access: Access::Public, is_virtual: false, ambiguous: false })
            )
        {
            return false;
        }
        if usage.written && self.program.path(path).len() == 2 {
            let Origin::Script(ids) = &found.origin else { return false };
            let [id] = ids[..] else { return false };
            let field = self.program.decl(id);
            return field.kind == DeclKind::Field
                && field.access == Access::Private
                && !field.flags.has(Flags::STATIC)
                && self.is_locked(found, found.class, member.name, usage, member.at);
        }
        if !usage.called || !self.has_only_own_methods(found) {
            return false;
        }
        let mut lost = args.len() < decl.templates.len();
        for (param, arg) in self.program.list::<DeclId>(decl.templates).zip(self.program.list::<TypeNodeId>(args)) {
            lost |= match (self.program.decl(param).kind, self.program.node(arg)) {
                (DeclKind::ValueParameter, TypeNode::Value(expr)) => matches!(
                    self.program.expr_kind(expr),
                    ExprKind::Name { .. }
                        | ExprKind::Binary { .. }
                        | ExprKind::Literal(Literal::Number(Number::Bool, _))
                ),
                (DeclKind::TypeParameter, TypeNode::Decltype(_)) => true,
                _ => false,
            };
        }
        if let [space, _, _] = *self.program.path(path) {
            let scope = self.program.scope_of(decl.scope);
            lost |= scope.kind == ScopeKind::Namespace
                && scope.owner.is_some_and(|id| self.program.decl(id).name == space.name);
        }
        let parts = Parts { names: [member.name, qualifier.name], ..Parts::default() };
        lost && self.report(member.at, Problem::Other { kind: &super::name::NO_CALLED_OBJECT, parts }, &[])
    }

    fn is_locked(&mut self, found: &Found, class: QTy, name: Symbol, usage: Use, at: u32) -> bool {
        let Origin::Script(decls) = &found.origin else { return false };
        if let [id] = decls[..] {
            let read = usage.wanted.is_some_and(|to| matches!(self.types.kind(to.id), TyKind::Number(_)));
            if !found.narrowed.is_empty()
                && !usage.address
                && !usage.written
                && (usage.called || !usage.library_argument && (read || usage.wanted.is_none()))
                && self.protected_friend(id, class)
            {
                let parts = Parts { names: [name; 2], types: [Some(class.without_const()), None], ..Parts::default() };
                return self.report(at, Problem::Other { kind: &PROTECTED_FRIEND, parts }, &[]);
            }
            if read
                && (!found.narrowed.is_empty() || self.program.decl(id).access == Access::Protected)
                && self.restricted_base(id, class, at)
            {
                return true;
            }
        }
        if !decls.iter().all(|&decl| self.accessible(decl, class).is_no()) {
            return false;
        }
        if usage.library_argument && !usage.called {
            return true;
        }
        let access = match usage {
            Use { address: true, .. } => AccessUse::Address,
            Use { written: true, .. } => AccessUse::Write,
            Use { called: true, .. } => AccessUse::Call,
            _ => AccessUse::Read,
        };
        let owner = self.program.scope_of(self.program.decl(decls[0]).scope).owner;
        owner.is_some_and(|class| self.report(at, Problem::Private { class, name, access }, &[]))
    }

    fn direct_property(&self, object: Value, property: DeclId, usage: Use) -> Option<u32> {
        let TyKind::Class(Owner::Script(owner), _) = self.types.kind(object.ty.id) else { return None };
        let Meaning::Decl(id) = self.program.found(object.expr?, &self.library) else { return None };
        let variable = self.program.decl(id);
        let class = self.program.decl(owner);
        let decl = self.program.decl(property);
        let body = self.program.scope_of(class.inner?);
        let named = match self.program.node(variable.ty?) {
            TypeNode::Const(inner) if object.ty.constant => self.program.node(inner),
            node if !object.ty.constant => node,
            _ => return None,
        };
        if usage.called
            || usage.address
            || usage.written != usage.assigned
            || object.shape != Shape::Name
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.behind_return
            || self.context.lambda.is_some()
            || variable.kind != DeclKind::Variable
            || self.program.scope_of(variable.scope).kind != ScopeKind::Block
            || !matches!(named, TypeNode::Named { .. })
            || class.scope != crate::model::program::Program::FILE
            || !class.templates.is_empty()
            || class.arguments.is_some()
            || class.inner != Some(decl.scope)
            || body.unsure
            || body.named(decl.name).count() != 1
            || !decl.flags.has(Flags::PLAIN_GETTER)
            || decl.access != Access::Public
        {
            return None;
        }
        Some(decl.at)
    }

    fn parameter_property(&self, object: Value, property: DeclId) -> bool {
        let Some(expr) = object.expr else { return false };
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(object.ty.id) else { return false };
        let owner = self.program.decl(class);
        self.types.args(args).is_empty()
            && owner.templates.is_empty()
            && owner.arguments.is_none()
            && !owner.flags.has(Flags::INCOMPLETE)
            && !owner.flags.has(Flags::UNION)
            && self.program.bases_of(class).is_empty()
            && owner.inner == Some(self.program.decl(property).scope)
            && self.method_storage(expr, DeclKind::Parameter) == Some(object.ty)
    }

    fn field_property(&self, expr: ExprId, written: bool) -> bool {
        let Some(lambda) = self.context.lambda else { return false };
        let statement = self.field_statement(lambda, self.start(expr));
        if written {
            return matches!(statement, Some(StmtKind::Expr(assignment))
                if matches!(self.program.expr_kind(assignment), ExprKind::Assign { op: Op::Assign, target, .. } if target == expr));
        }
        let Some(StmtKind::Defer(inner)) = statement else { return self.direct_field_value(expr) };
        let StmtKind::Expr(cast) = self.program.stmt_kind(inner) else { return false };
        matches!(self.program.expr_kind(cast), ExprKind::Cast { value, ty, .. } if value == expr
            && matches!(self.program.node(ty), TypeNode::Named { path, .. }
                if matches!(self.program.path(path), [part] if part.name == Symbol::VOID)))
    }

    fn field_value(
        &mut self,
        object: Value,
        name: Symbol,
        declared: QTy,
        decl: Option<DeclId>,
        usage: Use,
        at: u32,
    ) -> Value {
        let (kind, flags) = decl.map_or((DeclKind::Field, Flags::default()), |decl| {
            (self.program.decl(decl).kind, self.program.decl(decl).flags)
        });
        if kind == DeclKind::Enumerator {
            return Value::temporary(declared, Shape::Name);
        }
        let (ty, binding) = self.types.referred(declared);
        if kind == DeclKind::Property {
            let refused = if usage.written {
                flags.has(Flags::READ_ONLY).then_some(&NO_SETTER)
            } else if flags.has(Flags::NO_GETTER) {
                Some(&NO_GETTER)
            } else if flags.has(Flags::PLAIN_GETTER) && object.ty.constant {
                Some(if self.is_copied_into_lambda(&object) { &CONST_GETTER } else { &CONST_OBJECT })
            } else {
                None
            };
            let property = decl
                .filter(|_| !self.is_open(object.ty) && !self.is_open(declared))
                .and_then(|id| self.direct_property(object, id, usage));
            if let Some(kind) = refused.filter(|_| !self.is_open(object.ty)) {
                let parts = Parts { names: [name; 2], ..Parts::default() };
                let checked = usage.written
                    && !self.is_open(declared)
                    && decl.is_some_and(|id| self.parameter_property(object, id));
                let before = self.reports.len();
                if self.report_body(at, Problem::Other { kind, parts }, &[object], checked)
                    && kind == &CONST_OBJECT
                    && property.is_some()
                {
                    self.reports[before].local = self.local_accessor(at).map(crate::base::LocalCheck::AccessorRead);
                }
                return Value::UNKNOWN;
            }
            if let Some(property) = property.filter(|_| !object.ty.constant && self.is_outside_of_classes()) {
                self.property_uses.push((property, at, usage.assigned));
            }
            let value = self.value_of(declared, Shape::Call);
            return if object.ty.constant || usage.written || usage.called { Value::UNKNOWN } else { value };
        }
        if usage.called && self.is_never_called(ty) {
            self.report(at, Problem::FieldCalled { base: object.ty.without_const(), name }, &[object]);
            return Value::UNKNOWN;
        }
        if binding.is_some() || flags.has(Flags::STATIC) {
            return Value::object(ty, Shape::Field);
        }
        let place = if object.place == Place::Object { Place::Object } else { Place::Moved };
        let constant = object.ty.constant && !flags.has(Flags::MUTABLE);
        Value { place, ..Value::object(ty.with_const(constant), Shape::Field) }
    }

    fn is_never_called(&mut self, ty: QTy) -> bool {
        if self.is_open(ty) {
            return false;
        }
        match self.types.kind(ty.id) {
            TyKind::Number(_) | TyKind::Enum(_) => true,
            TyKind::Pointer(to) => {
                matches!(self.types.kind(to.id), TyKind::Number(_) | TyKind::Enum(_) | TyKind::Class(..))
            }
            TyKind::Class(..) => {
                let set = self.operators(Op::Call, ty, None);
                let conversions = self.conversions(ty);
                set.complete && set.list.is_empty() && conversions.complete && conversions.list.is_empty()
            }
            _ => false,
        }
    }

    fn named_base(&mut self, object: QTy, written: Part) -> Answer<QTy> {
        let (mut open, mut met) = (vec![object.without_const()], HashSet::default());
        let (mut named, mut complete): (Vec<(QTy, DeclId)>, bool) = (Vec::new(), true);
        while let Some(class) = open.pop() {
            if !met.insert(class.id) {
                continue;
            }
            let decl = self.class_of(class).map(|(decl, _)| decl);
            named.extend(decl.filter(|&decl| self.program.decl(decl).name == written.name).map(|decl| (class, decl)));
            match self.bases(class) {
                Answer::Yes(bases) => open.extend(bases.into_iter().map(|(base, ..)| base)),
                _ => complete = false,
            }
        }
        if written.args.is_none() {
            return if let [(only, _)] = named[..] { Answer::Yes(only) } else { Answer::Unknown };
        }
        let (mut found, mut other, mut made) = (None, None, HashMap::default());
        for (class, decl) in named {
            let Some(general) = self.general_template(decl) else { return Answer::Unknown };
            let ty = match made.get(&general) {
                Some(&ty) => ty,
                None => {
                    let scope = self.program.decl(general).scope;
                    let ty = self.script_class(general, written.args, scope, 0);
                    *made.entry(general).or_insert(self.for_instance(ty))
                }
            };
            if ty == class {
                if found.replace(class).is_some() {
                    return Answer::Unknown;
                }
                continue;
            }
            complete &= !self.is_open(ty) && !self.is_open(class);
            other = Some(ty);
        }
        if let Some(found) = found {
            return Answer::Yes(found);
        }
        let Some(ty) = other.filter(|_| complete) else { return Answer::Unknown };
        let parts = Parts { types: [Some(ty), Some(object.without_const())], ..Parts::default() };
        self.report(written.at, Problem::Other { kind: &NO_BASE, parts }, &[]);
        Answer::No
    }

    fn general_template(&self, class: DeclId) -> Option<DeclId> {
        let decl = self.program.decl(class);
        if !decl.flags.has(Flags::SPECIALIZED) {
            return Some(class);
        }
        self.program.scope_of(decl.scope).named(decl.name).find(|&one| {
            let one = self.program.decl(one);
            one.kind == DeclKind::Class && !one.templates.is_empty() && !one.flags.has(Flags::SPECIALIZED)
        })
    }

    pub(super) fn this_value(&mut self, expr: ExprId) -> Value {
        if let Some(this) = self.context.this {
            return Value::temporary(self.types.pointer(this), Shape::This);
        }
        let function = self.context.function.map(|function| self.program.decl(function));
        let is_static = function.is_some_and(|function| {
            function.kind == DeclKind::Function && function.flags.has(Flags::STATIC) && self.context.class.is_some()
        });
        if let Some(name) = function.filter(|_| is_static).map(|function| function.name) {
            let parts = Parts { names: [name, Symbol::NONE], ..Parts::default() };
            self.report(self.start(expr), Problem::Other { kind: &NO_THIS, parts }, &[]);
        } else if self.is_outside_of_classes() && self.plain_operator_body() && self.program.stuck.is_empty() {
            let tokens = &self.program.tokens;
            let at = self.start(expr);
            let k = tokens.at_offset(at);
            let in_body = function.and_then(|decl| decl.body).is_some_and(|body| {
                let span = self.program.stmts[body.0 as usize].1;
                (span.start..span.end).contains(&at)
            });
            if in_body
                && k > 0
                && (tokens.is(k - 1, Op::Assign) && tokens.is(k + 1, Op::Semicolon)
                    || tokens.is(k - 1, Op::Semicolon) && tokens.is(k + 1, Op::CloseParen))
            {
                self.report(at, Problem::Other { kind: &NO_CLASS, parts: Parts::default() }, &[]);
            }
        }
        Value::UNKNOWN
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::Access;
    use crate::model::render::rule_of;
    use crate::model::syntax::{ExprKind, Part};
    use crate::model::testing::Bench;
    use crate::model::typer::call::tests::messages_of_instances;

    impl Bench {
        fn derive(&mut self, class: &str, bases: &[(&str, Access, bool)]) {
            let class = self.ty(class);
            let bases: Vec<_> =
                bases.iter().map(|&(base, access, is_virtual)| (self.ty(base), access, is_virtual)).collect();
            self.typer.set_bases(class, &bases);
        }

        fn access(&mut self, decl: DeclId, access: Access) {
            self.typer.program.decls[decl.0 as usize].access = access;
        }

        fn read(&mut self, base: Value, name: &str, arrow: bool, usage: Use) -> Value {
            let name = self.symbol(name);
            let path = self.typer.program.add_path([Part { name, at: 0, args: None }], false);
            let object = self.expr(ExprKind::Opaque);
            self.typer.remember(object, base);
            let expr = self.expr(ExprKind::Member { base: object, path, arrow });
            self.typer.value(expr, usage)
        }

        fn says(&mut self) -> String {
            let all = self.messages();
            self.typer.reports.clear();
            all.join("; ")
        }
    }

    const CALL: Use =
        Use { wanted: None, written: false, assigned: false, called: true, address: false, library_argument: false };
    const PUBLIC: Access = Access::Public;

    fn shop() -> Bench {
        let mut bench = Bench::new();
        let class = bench.class("S");
        bench.field(class, "f", "int32");
        bench.field(class, "text", "std::string");
        bench.method(class, "get", "int32 ()", Flags::CONST);
        let outer = bench.class("O");
        bench.field(outer, "s", "S");
        bench.field(outer, "p", "S*");
        bench.field(outer, "many", "std::vector<S>");
        bench
    }

    #[test]
    fn reads_fields_and_keeps_const() {
        let mut bench = shop();
        let object = bench.object("const O", Shape::Name);
        let inner = bench.read(object, "s", false, Use::default());
        assert_eq!(inner, Value { expr: inner.expr, ..bench.object("const S", Shape::Field) });
        let pointer = bench.read(object, "p", false, Use::default());
        let behind = bench.read(pointer, "f", true, Use::default());
        assert_eq!((behind.ty, behind.place), (QTy::INT32, Place::Object));
        let made = bench.temporary("O");
        assert_eq!(bench.read(made, "s", false, Use::default()).place, Place::Moved);
        assert_eq!(bench.says(), "");
    }

    #[test]
    fn arrow_and_dot_follow_the_shape() {
        let mut bench = shop();
        let (value, pointer) = (bench.object("S", Shape::Name), bench.object("S*", Shape::Field));
        bench.read(value, "f", true, Use::default());
        assert_eq!(bench.says(), "`S` is not a pointer; use `.`");
        bench.read(pointer, "f", false, Use::default());
        assert_eq!(bench.says(), "`S*` is a pointer; use `->`");
        bench.read(Value { shape: Shape::Call, ..value }, "f", true, Use::default());
        bench.read(value, "f", true, Use { library_argument: true, ..Use::default() });
        let twice = bench.object("S**", Shape::Name);
        bench.read(twice, "f", true, Use::default());
        assert_eq!(bench.says(), "");
    }

    #[test]
    fn own_arrow_is_followed() {
        let mut bench = shop();
        let class = bench.class("W");
        bench.method(class, "operator->", "S* ()", Flags::default());
        let value = bench.object("W", Shape::Name);
        assert_eq!(bench.read(value, "f", true, Use::default()).ty, QTy::INT32);
        assert_eq!(bench.says(), "");
        bench.read(value, "f", false, Use::default());
        assert_eq!(bench.says(), "no field `f` on type `W`");
    }

    #[test]
    fn missing_members() {
        let mut bench = shop();
        let value = bench.object("S", Shape::Call);
        bench.read(value, "nope", false, Use::default());
        bench.read(value, "nope", false, CALL);
        bench.read(value, "f", false, CALL);
        bench.read(value, "get", false, Use::default());
        let vector = bench.object("std::vector<what>", Shape::Name);
        bench.read(vector, "set_size", false, CALL);
        let number = bench.object("int32", Shape::Call);
        bench.read(number, "a", false, CALL);
        assert_eq!(
            bench.says(),
            "no field `nope` on type `S`; no method `nope` on type `S`; `f` of `S` is a field and cannot be called; \
             `get` of `S` is a method; call it with `()`; no method `set_size` on type `std::vector<?>`; \
             `int32` has no members, so there is no `a`"
        );
        bench.read(value, "clamp", false, CALL);
        assert_eq!(bench.says(), "no method `clamp` on type `S`");
        bench.read(value, "step", false, CALL);
        assert_eq!(bench.says(), "");
    }

    #[test]
    fn members_of_a_named_base() {
        let head = "template<typename T> struct Sink { T last = T(); void put(T v) { last = v; } int64 kind() const { return 1; } };
            struct Plain { int64 last = 0; }; struct Meter : Sink<int64>, Plain { }; struct Late : Meter { };
            struct Both : Sink<int64>, Sink<std::string> { };
            template<typename T> struct Log : Sink<T> { void go(T v) { this->Sink<T>::put(v); this->Sink<T>::last = v; } };
            template<typename T> struct Odd : Sink<T> { void go() { this->Sink<int64>::put(1); } };
            namespace a { template<typename T> struct Slot { T one = T(); }; } namespace b { template<typename T> struct Slot { T two = T(); }; }
            struct Slots : a::Slot<int64>, b::Slot<int64> { };";
        for body in [
            "Meter m; m.Sink<int64>::put(3); int64 k = m.Sink<int64>::last + m.Sink<int64>::kind();",
            "Meter m; Meter* p = &m; p->Sink<int64>::put(3); int64& r = p->Sink<int64>::last;",
            "Late m; m.Sink<int64>::put(3); m.Meter::kind();",
            "Both m; m.Sink<int64>::put(3); m.Sink<std::string>::put(\"a\");",
            "Sink<int64> m; m.Sink<int64>::put(3);",
            "Log<int64> m; m.go(1); Odd<int64> n; n.go();",
            "const Meter m; m.Sink<int64>::last = 2; m.Plain::last++; m.Sink<int64>::kind();",
            "Slots m; m.Slot<int64>::one = 1;",
        ] {
            assert_eq!(messages_of_instances(&format!("{head} void q() {{ {body} }}")), [""; 0], "{body}");
        }
        for (body, message) in [
            ("Meter m; m.Sink<bool>::put(3);", "`Sink<bool>` is not a base of `Meter`"),
            ("Late m; int64 k = m.Sink<int32>::last;", "`Sink<int32>` is not a base of `Late`"),
            ("Odd<bool> n; n.go();", "`Sink<int64>` is not a base of `Odd<bool>`"),
            ("Meter m; m.Sink<int64>::nope(3);", "no method `nope` on type `Meter`"),
            ("const Meter m; m.Plain::last = 2; m.Plain::nope = 2;", "no field `nope` on type `Meter`"),
            (
                "Both m; m.Sink<std::string>::put(3);",
                "argument 1 (`v`) of `Sink::put` is `int32`, but `std::string` is wanted",
            ),
        ] {
            assert_eq!(messages_of_instances(&format!("{head} void q() {{ {body} }}")), [message], "{body}");
        }
    }

    #[test]
    fn bases_and_doubt() {
        let mut bench = shop();
        for name in ["L", "R", "D", "V", "U"] {
            bench.class(name);
        }
        bench.derive("L", &[("S", PUBLIC, false)]);
        bench.derive("R", &[("S", PUBLIC, false)]);
        bench.derive("D", &[("L", PUBLIC, false), ("R", PUBLIC, false)]);
        bench.derive("V", &[("S", PUBLIC, true), ("L", PUBLIC, false)]);
        bench.derive("U", &[("what", PUBLIC, false)]);
        let value = bench.object("L", Shape::Name);
        assert_eq!(bench.read(value, "f", false, Use::default()).ty, QTy::INT32);
        for class in ["V", "U"] {
            let value = bench.object(class, Shape::Name);
            bench.read(value, "f", false, Use::default());
            bench.read(value, "nope", false, Use::default());
        }
        assert_eq!(bench.says(), "no field `nope` on type `V`");
        let value = bench.object("D", Shape::Name);
        bench.read(value, "f", false, Use::default());
        assert_eq!(bench.says(), "`f` comes from more than one base of `D`");
        let [l, s, d, u, o] = ["L", "S", "D", "U", "O"].map(|name| bench.ty(name));
        let base = |answer| matches!(answer, Answer::Yes(super::super::Relation::Base { ambiguous: false, .. }));
        assert!(base(bench.typer.relation(l, s)) && bench.typer.relation(s, l).is_no());
        assert!(bench.typer.relation(l, o).is_no());
        assert!(matches!(bench.typer.relation(u, s), Answer::Unknown));
        assert!(matches!(
            bench.typer.relation(d, s),
            Answer::Yes(super::super::Relation::Base { ambiguous: true, access: Access::Public, is_virtual: false })
        ));
    }

    #[test]
    fn deep_diamonds_stay_cheap() {
        let mut bench = shop();
        let mut below = "S".to_string();
        for k in 0..60 {
            let names = [format!("L{k}"), format!("R{k}"), format!("A{k}")];
            names.iter().for_each(|name| {
                bench.class(name);
            });
            bench.derive(&names[0], &[(&below, PUBLIC, false)]);
            bench.derive(&names[1], &[(&below, PUBLIC, false)]);
            bench.derive(&names[2], &[(&names[0], PUBLIC, false), (&names[1], PUBLIC, false)]);
            below = names[2].clone();
        }
        let value = bench.object(&below, Shape::Name);
        bench.read(value, "f", false, Use::default());
        assert_eq!(rule_of(&bench.typer.reports[0].problem), "member");
        let (from, to) = (bench.ty(&below), bench.ty("S"));
        assert!(matches!(bench.typer.relation(from, to), Answer::Yes(_)));
    }

    #[test]
    fn private_and_protected() {
        let mut bench = shop();
        let class = bench.class("A");
        let hidden = bench.field(class, "a", "int32");
        let kept = bench.field(class, "c", "int32");
        bench.access(hidden, Access::Private);
        bench.access(kept, Access::Protected);
        let derived = bench.class("T");
        bench.derive("T", &[("A", PUBLIC, false)]);
        let locked = bench.class("E");
        bench.derive("E", &[("S", Access::Private, false)]);
        let method = bench.method(derived, "n", "void ()", Flags::default());
        let own = bench.method(class, "m", "void ()", Flags::default());
        let free = bench.function("free", "void ()");
        let mut tries = |function, class, base: &str, name: &str| {
            bench.typer.context = super::super::Context { function: Some(function), class, ..Default::default() };
            let value = bench.object(base, Shape::Name);
            bench.read(value, name, false, Use::default());
            bench.says()
        };
        assert_eq!(tries(free, None, "A", "a"), "`a` of `A` is private");
        assert_eq!(tries(free, None, "T", "c"), "`c` of `A` is protected");
        assert_eq!(tries(free, None, "E", "f"), "`f` of `S` is private");
        assert_eq!(tries(method, Some(derived), "T", "a"), "`a` of `A` is private");
        assert_eq!(tries(method, Some(derived), "T", "c"), "");
        assert_eq!(tries(own, Some(class), "T", "a"), "");
        assert_eq!(tries(own, Some(locked), "E", "f"), "");
        bench.typer.context = Default::default();
        let value = bench.object("A", Shape::Name);
        bench.read(value, "a", false, Use::default());
        assert_eq!(bench.says(), "");
    }

    #[test]
    fn writes_need_an_object() {
        let mut bench = shop();
        let object = bench.object("const S", Shape::Name);
        let target = bench.read(object, "f", false, Use { written: true, ..Use::default() });
        bench.typer.check_write(&target, 0);
        assert_eq!(bench.says(), "cannot change `f`: it is const here");
        for (ty, shape) in [("int32", Shape::Call), ("S", Shape::Call), ("what", Shape::Call)] {
            let value = Value::temporary(bench.ty(ty), shape);
            bench.typer.check_write(&value, 0);
        }
        assert_eq!(bench.says(), "the target of the assignment is a value of type `int32`, not an object");
        let object = bench.object("const S*", Shape::Name);
        bench.typer.check_write(&object, 0);
        assert_eq!(bench.says(), "");
        let null = Value::temporary(crate::model::types::TyId::NULL.plain(), Shape::Literal);
        bench.typer.check_write(&null, 0);
        assert_eq!(bench.typer.reports.len(), 1);
    }

    #[test]
    fn operators_of_class_base_and_file() {
        let mut bench = shop();
        let class = bench.class("N");
        bench.method(class, "operator+", "N (const N&)", Flags::CONST);
        bench.class("M");
        bench.derive("M", &[("N", PUBLIC, false)]);
        bench.function("operator+", "N (const S&, int32)");
        let [n, m, s, number] = ["N", "M", "S", "int32"].map(|name| bench.ty(name));
        let mut count = |left, right| {
            let set = bench.typer.operators(Op::Plus, left, right);
            (set.list.len(), set.complete)
        };
        assert_eq!(count(n, Some(number)), (2, true));
        assert_eq!(count(m, Some(m)), (2, true));
        assert_eq!(count(s, Some(number)), (1, true));
        assert_eq!(count(number, Some(number)), (0, true));
        assert_eq!(count(number, Some(QTy::UNKNOWN)), (0, false));
        assert!(bench.typer.constructors(n).complete && bench.typer.conversions(m).complete);
    }
}

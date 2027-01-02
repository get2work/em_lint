use super::{handed, kinds, operators, typed, CLASS};
use crate::base::HashSet;
use crate::model::library::LibraryName;
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, Path, StmtKind, TypeNode};
use crate::model::typer::{Answer, Call, Choice, Init as HowGiven, Place, Shape, Typer, Value};
use crate::model::types::{Binding, Number, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    COPIED CLASS, "{type} cannot be copied; move it with `std::move` or pass a reference";
    NEEDS_COPY CLASS, "{type} cannot be copied, but this operation needs a copy";
    FIXED_PART CLASS, "{type} cannot be assigned from another object: `{name}` in a base or member cannot be reassigned";
    PRIVATE_COPY "access", "the copy constructor of {type} is private";
    IMMOVABLE CLASS, "{type} can be neither copied nor moved: its copy constructor is deleted and it has no other one";
    ASSIGNED CLASS, "{type} cannot be assigned from another object: `{name}` cannot be copied or changed";
    UNASSIGNABLE_PART CLASS, "{type} cannot be assigned from another object: `{name}` has no assignment operator";
    NO_ASSIGNMENT CLASS, "{type} cannot be assigned from another object: its assignment operators are implicitly deleted";
    ARRAY_COPY "convert", "an array cannot be copy-initialized; copy its elements";
    ASSIGNED_WHOLE CLASS, "{type} cannot be assigned from another object, because it cannot be copied";
    OWNER_FROM_NEW "convert", "`{name}` cannot be set from `new` with `=`; use `std::make_unique` or `std::make_shared`";
    FIXED CLASS, "a `std::vector` cannot build elements of {type}, because they can be neither copied nor moved";
    RELOCATION CLASS,
        "`std::vector` cannot relocate {type}: the copy constructor is deleted and the template needs a writable reference";
    FILLED CLASS,
        "{type} cannot be filled from a list: a list copies its elements; add them with `push_back`, `insert` or `emplace`";
    CAPTURED CLASS, "`{name}` cannot be captured by copy: {type} cannot be copied";
}

const OWNER: &str = "std::unique_ptr";
const NO_COPY: &[&str] = &[
    OWNER,
    "cond_var",
    "cpu_t",
    "lock_guard",
    "mutex",
    "proc_t",
    "regex",
    "sound_inst_t",
    "sound_t",
    "std::filesystem::file_t",
    "std::jthread",
    "udp_t",
    "ws_t",
    "zydis_builder_t",
    "zydis_req_t",
];
const HOLDERS: &[&str] = &[
    "std::array",
    "std::deque",
    "std::list",
    "std::map",
    "std::optional",
    "std::pair",
    "std::queue",
    "std::stack",
    "std::tuple",
    "std::variant",
    "std::vector",
];

const UNASKED_HOLDERS: &[&str] = &["std::stack", "std::tuple", "std::variant"];

const DEPTH: u32 = 8;
const COPY_DEPTH: u32 = 64;

#[derive(Clone, Copy, PartialEq)]
pub(super) enum How {
    Copy,
    Assign,
}

impl Typer {
    /// `Yes(name)`: refused, because of the member `name` or, without a name, because of the type itself.
    pub(super) fn no_copy(&mut self, ty: QTy, how: How) -> Answer<Symbol> {
        self.no_copy_below(ty, how, &mut HashSet::default(), 0)
    }

    fn no_copy_below(&mut self, ty: QTy, how: How, met: &mut HashSet<TyId>, depth: u32) -> Answer<Symbol> {
        if depth >= COPY_DEPTH {
            return Answer::Unknown;
        }
        let TyKind::Class(owner, args) = self.types.kind(ty.id) else { return Answer::No };
        let class = match owner {
            Owner::Library(k) => {
                let name = self.library.type_name(k);
                let of_owners = name == "std::vector"
                    && self.types.args(args).first().is_some_and(|&element| self.is_library(element, &[OWNER]));
                let refused = match how {
                    How::Copy => self.holds_no_copy(ty, 0),
                    How::Assign => of_owners || name == "std::thread" || NO_COPY.contains(&name),
                };
                let asked = met.is_empty() && self.is_library(ty, HOLDERS) && !self.is_library(ty, UNASKED_HOLDERS);
                let held = if asked { self.types.args(args).to_vec() } else { Vec::new() };
                let refused = refused
                    || held.into_iter().any(|inner| {
                        matches!(
                            self.no_copy_below(inner, How::Copy, &mut HashSet::default(), depth + 1),
                            Answer::Yes(_)
                        )
                    });
                return if refused { Answer::Yes(Symbol::NONE) } else { Answer::Unknown };
            }
            Owner::Script(class) => class,
        };
        if !met.insert(ty.id) || self.plain_class(ty) != Some(class) || !self.is_plain_class(class) {
            return Answer::Unknown;
        }
        if how == How::Assign && met.len() == 1 && self.assigns_by_value(class) {
            let lacks_copy = self.moves_itself(class) && !self.has_copy_constructor(class);
            return if lacks_copy { Answer::Yes(Symbol::NONE) } else { Answer::No };
        }
        let (mut special, mut moves, mut assigns, mut builds) = (false, false, false, false);
        let mut deleted: Option<bool> = None;
        for member in self.members_of(class) {
            let decl = *self.program.decl(member);
            let fits = match decl.kind {
                DeclKind::Constructor => true,
                DeclKind::Operator(op) => op == Op::Assign,
                _ => false,
            };
            let Some(param) = self.program.list::<DeclId>(decl.params).next().filter(|_| fits) else { continue };
            let declared = self.declared(param);
            let (of, binding) = self.types.referred(declared);
            if of.id != ty.id || binding.is_none() {
                continue;
            }
            special = true;
            moves |= binding == Some(Binding::Rvalue);
            assigns |= decl.kind == DeclKind::Operator(Op::Assign);
            builds |= decl.kind == DeclKind::Constructor;
            let copies = binding == Some(Binding::Lvalue) && (how == How::Copy) == (decl.kind == DeclKind::Constructor);
            if copies {
                deleted = Some(decl.flags.has(Flags::DELETED) && deleted.unwrap_or(true));
            }
        }
        if let Some(deleted) = deleted {
            let refused = deleted && !(how == How::Copy && self.has_open_constructor(class));
            return if refused { Answer::Yes(Symbol::NONE) } else { Answer::No };
        }
        if moves && !(how == How::Assign && assigns && builds) {
            return Answer::Yes(Symbol::NONE);
        }
        if special {
            return Answer::Unknown;
        }
        for base in self.plain_bases(class).unwrap_or_default() {
            if how == How::Assign && self.assigns_by_value(base) && !self.moves_itself(base) {
                return Answer::Unknown;
            }
            let base = self.type_of_class(base);
            if matches!(self.no_copy_below(base, how, met, depth + 1), Answer::Yes(_)) {
                return Answer::Yes(Symbol::NONE);
            }
        }
        for member in self.members_of(class) {
            let decl = *self.program.decl(member);
            if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
                continue;
            }
            let ty = self.declared(member);
            let fixed = match self.types.kind(ty.id) {
                TyKind::Reference(..) => true,
                TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Class(..) => ty.constant,
                TyKind::Array(element, _) => {
                    (ty.constant || element.constant) && matches!(self.types.kind(element.id), TyKind::Number(_))
                }
                _ => false,
            };
            if how == How::Assign && fixed || matches!(self.no_copy_below(ty, how, met, depth + 1), Answer::Yes(_)) {
                return Answer::Yes(decl.name);
            }
        }
        Answer::Unknown
    }

    fn first_parameter(&mut self, member: DeclId, class: DeclId) -> Option<Option<Binding>> {
        let of_class = self.type_of_class(class);
        let param = self.program.list::<DeclId>(self.program.decl(member).params).next()?;
        let declared = self.declared(param);
        let (of, binding) = self.types.referred(declared);
        (of.id == of_class.id).then_some(binding)
    }

    fn assigns_by_value(&mut self, class: DeclId) -> bool {
        self.members_of(class).into_iter().any(|id| {
            self.program.decl(id).kind == DeclKind::Operator(Op::Assign)
                && self.first_parameter(id, class) == Some(None)
        })
    }

    fn has_copy_constructor(&mut self, class: DeclId) -> bool {
        self.members_of(class).into_iter().any(|id| {
            self.program.decl(id).kind == DeclKind::Constructor
                && self.first_parameter(id, class) == Some(Some(Binding::Lvalue))
        })
    }

    /// `template<typename T> A(T& o)` takes the objects a deleted copy constructor refuses.
    fn has_open_constructor(&self, class: DeclId) -> bool {
        self.members_of(class).into_iter().any(|id| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Constructor && !decl.templates.is_empty() && !decl.params.is_empty()
        })
    }

    fn holds_no_copy(&self, ty: QTy, depth: u32) -> bool {
        self.is_library(ty, NO_COPY)
            || depth < DEPTH
                && self.is_library(ty, HOLDERS)
                && matches!(self.types.kind(ty.id), TyKind::Class(_, args)
                    if self.types.args(args).iter().any(|&inner| self.holds_no_copy(inner, depth + 1)))
    }

    fn is_library(&self, ty: QTy, names: &[&str]) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(k), _) if names.contains(&self.library.type_name(k)))
    }

    fn copied_object(&mut self, expr: ExprId, to: QTy) -> bool {
        let named = match self.program.expr_kind(expr) {
            ExprKind::Name { .. } | ExprKind::Member { .. } | ExprKind::Index { .. } => true,
            ExprKind::Unary { op: Op::Star, .. } | ExprKind::Call { .. } => true,
            ExprKind::Conditional { yes, no, .. } => {
                let is_name = |expr| matches!(self.program.expr_kind(expr), ExprKind::Name { .. });
                let same_object_type = |value: Value| value.place == Place::Object && value.ty.id == to.id;
                is_name(yes) && is_name(no) || same_object_type(self.quiet(yes)) && same_object_type(self.quiet(no))
            }
            _ => false,
        };
        if !named || !matches!(self.types.kind(to.id), TyKind::Class(..)) {
            return false;
        }
        let value = self.quiet(expr);
        value.place == Place::Object && value.ty.id == to.id
    }

    fn local_copy(&self, scope: ScopeId) -> bool {
        let mut scope = self.program.scope_of(scope);
        if scope.kind == ScopeKind::Block {
            let Some(parent) = scope.parent else { return false };
            scope = self.program.scope_of(parent);
        }
        let Some(id) = scope.owner.filter(|_| scope.kind == ScopeKind::Function) else { return false };
        let decl = self.program.decl(id);
        decl.kind == DeclKind::Function
            && decl.scope == Program::FILE
            && decl.live == Live::Always
            && decl.templates.is_empty()
    }

    pub(super) fn local_object(&self, expr: ExprId) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return false };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let decl = self.program.decl(id);
        self.program.extent == Extent::Whole
            && !self.program.scope_of(scope).unsure
            && matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter)
            && matches!(self.program.path(path), [part] if part.args.is_none())
            && !path.global
            && self.local_copy(scope)
            && self.local_copy(decl.scope)
    }

    pub(super) fn implicit_copy_field(&mut self, ty: QTy, kind: &str) -> Option<Symbol> {
        let class = self.plain_class(ty)?;
        let decl = self.program.decl(class);
        if self.program.extent != Extent::Whole
            || !self.is_plain_class(class)
            || decl.scope != Program::FILE
            || decl.flags.has(Flags::UNION)
            || !self.program.bases_of(class).is_empty()
            || self.members_of(class).iter().any(|&id| {
                matches!(
                    self.program.decl(id).kind,
                    DeclKind::Constructor | DeclKind::Operator(Op::Assign) | DeclKind::Using | DeclKind::Unsure
                )
            })
        {
            return None;
        }
        let Answer::Yes(name) = self.no_copy(ty, How::Copy) else { return None };
        let [member] = self.members_named(class, name)[..] else { return None };
        let field = self.declared(member);
        (!self.is_open(field) && self.is_of(field, kind)).then_some(name)
    }

    fn file_class(&self, ty: QTy) -> Option<DeclId> {
        let id = self.plain_class(ty)?;
        let decl = self.program.decl(id);
        (self.program.extent == Extent::Whole
            && self.is_plain_class(id)
            && !self.program.scope_of(Program::FILE).unsure
            && decl.scope == Program::FILE
            && !decl.flags.has(Flags::UNION)
            && self.program.scope_of(Program::FILE).named(decl.name).eq([id]))
        .then_some(id)
    }

    fn fixed_subobject(&mut self, ty: QTy, members: &[DeclId]) -> Option<Symbol> {
        let class = self.file_class(ty)?;
        if members
            .iter()
            .any(|&id| matches!(self.program.decl(id).kind, DeclKind::Using | DeclKind::Unsure | DeclKind::Operator(_)))
        {
            return None;
        }
        let mut parts: Vec<_> = self.plain_bases(class)?.into_iter().map(|base| self.type_of_class(base)).collect();
        for &id in members {
            let decl = self.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) {
                parts.push(self.declared(id));
            }
        }
        parts.into_iter().find_map(|part| {
            let inner = self.file_class(part)?;
            if !self.program.bases_of(inner).is_empty() {
                return None;
            }
            let mut assigns = false;
            let mut fixed = None;
            for id in self.members_of(inner) {
                let decl = *self.program.decl(id);
                match decl.kind {
                    DeclKind::Operator(Op::Assign) => {
                        if assigns
                            || decl.body.is_none()
                            || !decl.templates.is_empty()
                            || decl.constraint.is_some()
                            || decl.params.len() != 1
                            || self.first_parameter(id, inner) != Some(Some(Binding::Lvalue))
                        {
                            return None;
                        }
                        assigns = true;
                    }
                    DeclKind::Using | DeclKind::Unsure => return None,
                    DeclKind::Field if !decl.flags.has(Flags::STATIC) => {
                        let field = self.declared(id);
                        if matches!(self.types.kind(field.id), TyKind::Reference(to, Binding::Lvalue)
                            if matches!(self.types.kind(to.id), TyKind::Number(_)))
                            || field.constant && matches!(self.types.kind(field.id), TyKind::Number(_))
                        {
                            fixed = Some(decl.name);
                        }
                    }
                    _ => {}
                }
            }
            fixed.filter(|_| assigns)
        })
    }

    fn check_mixed_move(&mut self, value: ExprId, ty: QTy) {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(value) else { return };
        let Some(class) = self.file_class(ty) else { return };
        let (moved, other) = match (self.moved(yes), self.moved(no)) {
            (Some(_), None) => (yes, no),
            (None, Some(_)) => (no, yes),
            _ => return,
        };
        let (a, b) = (self.quiet(moved), self.quiet(other));
        let span = self.program.expr_span(value);
        if a.ty == ty
            && b.ty == ty
            && !ty.constant
            && a.place == Place::Moved
            && b.place == Place::Temporary
            && self.program.bases_of(class).is_empty()
            && !self.has_copy_constructor(class)
            && !self.has_open_constructor(class)
            && self.members_of(class).into_iter().any(|id| {
                let decl = *self.program.decl(id);
                decl.kind == DeclKind::Constructor
                    && decl.params.len() == 1
                    && decl.constraint.is_none()
                    && (decl.body.is_some() || decl.flags.has(Flags::DEFAULTED))
                    && self.first_parameter(id, class) == Some(Some(Binding::Rvalue))
            })
            && matches!(self.no_copy(ty, How::Copy), Answer::Yes(_))
            && !self.reported_in(span.start, span.end)
        {
            self.refuse(span.start, &NEEDS_COPY, typed(ty, Symbol::NONE));
        }
    }

    fn optional_owner(&mut self, ty: QTy) -> Option<QTy> {
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
        let [element] = self.types.args(args)[..] else { return None };
        if !self.is_of(ty, "std::optional") || self.is_open(ty) || element.constant {
            return None;
        }
        self.file_class(element)?;
        self.implicit_copy_field(element, OWNER).map(|_| element)
    }

    fn extracted_copy(&mut self, value: ExprId) -> Option<QTy> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(value) else { return None };
        if args.len() != 1 {
            return None;
        }
        let arg = self.program.list::<ExprId>(args).next()?;
        match self.program.expr_kind(callee) {
            ExprKind::Member { base, arrow: false, path } if self.local_object(base) => {
                let [part] = self.program.path(path) else { return None };
                if part.args.is_some() || self.program.tokens.names.text(part.name) != "value_or" {
                    return None;
                }
                let ty = self.quiet(base).ty;
                let element = self.optional_owner(ty)?;
                (self.quiet(arg).ty == element).then_some(element)
            }
            ExprKind::Name { path, .. } if self.local_object(arg) => {
                let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else {
                    return None;
                };
                let [space, part] = self.program.path(path) else { return None };
                if space.name != Symbol::STD || self.library.function_name(k) != "std::get" {
                    return None;
                }
                let given = part.args.filter(|list| list.len() == 1)?;
                let node = self.program.list(given).next()?;
                let ty = self.quiet(arg).ty;
                let TyKind::Class(_, parts) = self.types.kind(ty.id) else { return None };
                if !self.is_of(ty, "std::tuple") || self.is_open(ty) {
                    return None;
                }
                let wanted = self.resolve(node);
                let TyKind::Constant(index) = self.types.kind(wanted.id) else { return None };
                let item = *self.types.args(parts).get(usize::try_from(index).ok()?)?;
                self.is_of(item, OWNER).then_some(item)
            }
            _ => None,
        }
    }

    fn deleted_const_copy(&mut self, ty: QTy, method: bool) -> bool {
        let Some(class) = self.plain_class(ty) else { return false };
        if !self.is_plain_class(class) || !self.program.bases_of(class).is_empty() {
            return false;
        }
        let set = self.constructors(ty);
        if !set.complete || !(2..=3).contains(&set.list.len()) {
            return false;
        }
        let mut deleted = None;
        let mut other = false;
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            let Some(id) = one.decl else { return false };
            let decl = self.program.decl(id);
            if sig.variadic || one.explicit || decl.constraint.is_some() {
                return false;
            }
            if sig.params.is_empty() && one.templates == 0 {
                continue;
            }
            let [param] = sig.params[..] else { return false };
            let (of, binding) = self.types.referred(param);
            if binding != Some(Binding::Lvalue) || sig.required != 1 {
                return false;
            }
            if of.constant && of.id == ty.id && one.templates == 0 && decl.flags.has(Flags::DELETED) {
                if deleted.replace(id).is_some() {
                    return false;
                }
                continue;
            }
            if other || of.constant || decl.body.is_none() {
                return false;
            }
            other = if method {
                one.templates == 1
                    && self.types.kind(of.id) == TyKind::Parameter(0)
                    && self.program.list::<DeclId>(decl.templates).all(|param| {
                        let param = self.program.decl(param);
                        !param.flags.has(Flags::PACK) && param.constraint.is_none()
                    })
            } else {
                one.templates == 0 && of.id == ty.id
            };
            if !other {
                return false;
            }
        }
        if !other || deleted.is_none() {
            return false;
        }
        let source = Value::object(ty.with_const(true), Shape::Name);
        let call = Call { object: None, explicit: &[], args: &[source], how: HowGiven::Argument };
        let Choice::One { candidate, .. } = self.choose(&set, call) else { return false };
        candidate.decl == deleted
    }

    fn check_vector_growth(&mut self, list: QTy, count: ExprId, at: u32) {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(list.id) else { return };
        let [ty] = self.types.args(args)[..] else { return };
        let ExprKind::Literal(Literal::Number(Number::Int32 | Number::Int64, Some(Constant::Int(size)))) =
            self.program.expr_kind(count)
        else {
            return;
        };
        if size > 0
            && self.library.type_name(k) == "std::vector"
            && self.program.extent == Extent::Whole
            && self.plain_class(ty).is_some()
            && !self.reported_in(at, self.start(count))
            && self.deleted_const_copy(ty, true)
        {
            self.refuse(at, &RELOCATION, typed(ty, Symbol::NONE));
        }
    }

    fn check_const_copy(&mut self, expr: ExprId, to: QTy, function: Option<&Decl>) {
        let ExprKind::Name { scope, path } = self.program.expr_kind(expr) else { return };
        if self.plain_class(to).is_none() || !self.local_copy(scope) || self.program.path(path).len() != 1 {
            return;
        }
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return };
        let source = self.program.decl(id);
        let method = function.is_some_and(|f| self.program.scope_of(f.scope).kind == ScopeKind::Class);
        let wanted = if method { DeclKind::Parameter } else { DeclKind::Variable };
        if source.kind != wanted
            || !self.local_copy(source.scope)
            || function.is_some_and(|f| f.body.is_none() || f.params.len() != 1 || f.flags.has(Flags::VARIADIC))
        {
            return;
        }
        let span = self.program.expr_span(expr);
        let value = self.quiet(expr);
        if value.ty.id == to.id
            && value.place == Place::Object
            && (function.is_some() || value.ty.constant)
            && self.deleted_const_copy(to, method)
            && !self.reported_in(span.start, span.end)
        {
            self.refuse(span.start, &COPIED, typed(to.without_const(), Symbol::NONE));
        }
    }

    /// The copy constructor is deleted and nothing moves the object instead.
    pub(super) fn is_immovable(&mut self, ty: QTy) -> bool {
        let Some(class) = self.plain_class(ty).filter(|&class| self.is_plain_class(class)) else { return false };
        let mut deleted = false;
        if self.has_open_constructor(class) {
            return false;
        }
        for member in self.members_of(class) {
            let decl = *self.program.decl(member);
            if decl.kind == DeclKind::Unsure {
                return false;
            }
            let first = self.program.list::<DeclId>(decl.params).next();
            let Some(param) = first.filter(|_| decl.kind == DeclKind::Constructor) else { continue };
            let declared = self.declared(param);
            match self.types.referred(declared) {
                (of, Some(Binding::Rvalue)) if of.id == ty.id => return false,
                (of, Some(Binding::Lvalue)) if of.id == ty.id && !decl.flags.has(Flags::DELETED) => return false,
                (of, Some(Binding::Lvalue)) if of.id == ty.id => deleted = true,
                _ => {}
            }
        }
        deleted
    }

    pub(super) fn contains_fixed_object(&mut self, ty: QTy) -> bool {
        self.fixed_below(ty, &mut HashSet::default())
    }

    fn fixed_below(&mut self, ty: QTy, seen: &mut HashSet<DeclId>) -> bool {
        let Some(class) = self.plain_class(ty).filter(|&id| self.is_plain_class(id)) else { return false };
        if seen.len() >= DEPTH as usize || !seen.insert(class) || self.program.decl(class).flags.has(Flags::UNION) {
            return false;
        }
        let members = self.members_of(class);
        for &id in &members {
            let decl = *self.program.decl(id);
            match decl.kind {
                DeclKind::Using | DeclKind::Unsure => return false,
                DeclKind::Constructor => {
                    if !decl.templates.is_empty()
                        || decl.constraint.is_some()
                        || self.first_parameter(id, class).is_some()
                    {
                        return false;
                    }
                }
                _ => {}
            }
        }
        let Some(bases) = self.plain_bases(class) else { return false };
        let mut parts: Vec<_> = bases.into_iter().map(|base| self.type_of_class(base)).collect();
        for id in members {
            let decl = self.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) {
                parts.push(self.declared(id));
            }
        }
        parts.into_iter().any(|part| self.is_immovable(part) || self.fixed_below(part, seen))
    }

    fn lacks_assignment(&mut self, ty: QTy) -> Option<Symbol> {
        self.assignment_deleted(ty, &mut HashSet::default())
    }

    fn assignment_deleted(&mut self, ty: QTy, seen: &mut HashSet<DeclId>) -> Option<Symbol> {
        let class = self.plain_class(ty).filter(|&id| self.is_plain_class(id))?;
        if !self.program.bases_of(class).is_empty()
            || self.program.decl(class).flags.has(Flags::UNION)
            || seen.len() >= DEPTH as usize
            || !seen.insert(class)
        {
            return None;
        }
        let mut moves = false;
        let members = self.members_of(class);
        for &id in &members {
            let decl = *self.program.decl(id);
            match decl.kind {
                DeclKind::Using | DeclKind::Unsure | DeclKind::Operator(Op::Assign) => return None,
                DeclKind::Constructor => {
                    moves |= decl.params.len() == 1
                        && decl.templates.is_empty()
                        && decl.constraint.is_none()
                        && (decl.body.is_some() || decl.flags.has(Flags::DEFAULTED))
                        && self.first_parameter(id, class) == Some(Some(Binding::Rvalue));
                }
                _ => {}
            }
        }
        if moves {
            return Some(Symbol::NONE);
        }
        members.into_iter().find_map(|id| {
            let decl = *self.program.decl(id);
            if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
                return None;
            }
            let part = self.declared(id);
            self.assignment_deleted(part, seen).map(|_| decl.name)
        })
    }

    pub(super) fn check_relocation(&mut self, ty: QTy, at: u32, construct: bool) {
        if ty.constant || self.plain_class(ty).is_none() || self.reported_in(at, at) {
            return;
        }
        if construct && self.is_immovable(ty) {
            self.refuse(at, &IMMOVABLE, typed(ty, Symbol::NONE));
        } else if self.lacks_assignment(ty).is_some() {
            self.refuse(at, &NO_ASSIGNMENT, typed(ty, Symbol::NONE));
        }
    }

    pub(super) fn moves_itself(&mut self, class: DeclId) -> bool {
        self.members_of(class).into_iter().any(|id| {
            let decl = *self.program.decl(id);
            decl.kind == DeclKind::Constructor
                && !decl.flags.has(Flags::DELETED)
                && self.first_parameter(id, class) == Some(Some(Binding::Rvalue))
        })
    }

    pub(in crate::model) fn moved(&self, expr: ExprId) -> Option<ExprId> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return None };
        let of_move = self.library.function_name(k) == "std::move" && args.len() == 1;
        of_move.then(|| ExprId(self.program.lists[args.start as usize]))
    }

    pub(super) fn check_copy(&mut self, expr: ExprId, to: QTy) {
        if let Some(source) = self.moved(expr) {
            let at = self.start(expr);
            if self.copied_object(source, to)
                && (self.is_immovable(to) || self.is_library(to, &["mutex"]))
                && !self.reported_in(at, at)
            {
                self.refuse(at, &IMMOVABLE, typed(to.without_const(), Symbol::NONE));
            }
            return;
        }
        if !self.copied_object(expr, to) || self.is_open(to) {
            return;
        }
        let span = self.program.expr_span(expr);
        let is_thread = self.is_library(to, &["std::thread"]);
        if (is_thread || matches!(self.no_copy(to, How::Copy), Answer::Yes(_)))
            && !self.reported_in(span.start, span.end)
        {
            self.refuse(span.start, &COPIED, typed(to.without_const(), Symbol::NONE));
        }
    }
}

fn filled(typer: &mut Typer, id: DeclId) {
    let decl = *typer.program.decl(id);
    let (Init::Value(value) | Init::Braces(value)) = decl.init else { return };
    let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(value) else { return };
    let ty = typer.declared(id);
    let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return };
    let is_map = typer.is_library(ty, &["std::map"]);
    if items.is_empty() || !is_map && !typer.is_library(ty, &["std::vector"]) || typer.is_open(ty) {
        return;
    }
    let Some(&element) = typer.types.args(args).get(usize::from(is_map)) else { return };
    let is_owner = typer.is_library(element, &[OWNER]);
    let items: Vec<ExprId> = typer.program.list(items).collect();
    let fits = items.into_iter().all(|item| match typer.program.expr_kind(item) {
        ExprKind::Braces { items, designated: false } => is_map && is_owner && items.len() == 2,
        _ if is_map => false,
        _ => {
            let own = typer.quiet(item).ty;
            own.id == element.id || is_owner && own.id == TyId::NULL
        }
    });
    if fits && matches!(typer.no_copy(element, How::Copy), Answer::Yes(_)) && !typer.reported_in(decl.at, decl.at) {
        typer.refuse(decl.at, &FILLED, typed(ty.without_const(), Symbol::NONE));
    }
}

pub(super) fn variable(typer: &mut Typer, id: DeclId) {
    let decl = *typer.program.decl(id);
    filled(typer, id);
    let value = match decl.init {
        Init::Value(value) => value,
        Init::Braces(value) => match typer.program.expr_kind(value) {
            ExprKind::Braces { items, designated: false } if items.len() == 1 => {
                ExprId(typer.program.lists[items.start as usize])
            }
            _ => return,
        },
        Init::Paren(list) if list.len() == 1 => ExprId(typer.program.lists[list.start as usize]),
        _ => return,
    };
    let ty = typer.declared(id);
    if let (Init::Value(_), TyKind::Array(of, Some(_))) = (decl.init, typer.types.kind(ty.id)) {
        if decl.kind == DeclKind::Variable
            && typer.local_copy(decl.scope)
            && decl.ty.is_some_and(|node| matches!(typer.program.node(node), TypeNode::Array(_, Some(_))))
            && matches!(typer.types.kind(of.id), TyKind::Number(_))
            && matches!(typer.program.expr_kind(value), ExprKind::Name { .. })
            && typer.quiet(value).ty.id == ty.id
            && !typer.reported_in(decl.at, typer.start(value))
        {
            typer.refuse(typer.start(value), &ARRAY_COPY, Default::default());
        }
    }
    if matches!(decl.init, Init::Paren(_)) && typer.local_copy(decl.scope) {
        typer.check_vector_growth(ty, value, decl.at);
    }
    if let (Init::Paren(_), Some(param)) = (decl.init, only_constructor(typer, ty)) {
        let wanted = typer.declared(param);
        operators::bound(typer, value, wanted);
        if typer.is_library(wanted, &[OWNER]) || typer.plain_class(wanted).is_some() {
            typer.check_copy(value, wanted);
        }
    }
    if let ExprKind::New { .. } = typer.program.expr_kind(value) {
        if typer.is_library(ty, &[OWNER, "std::shared_ptr"])
            && matches!(decl.init, Init::Value(_))
            && !typer.reported_in(decl.at, typer.start(value))
        {
            typer.refuse_local(&decl, decl.at, &OWNER_FROM_NEW, typed(ty.without_const(), decl.name));
        }
        return;
    }
    if typer.reported_in(decl.at, decl.at) {
        return;
    }
    if matches!(decl.init, Init::Value(_)) && decl.kind == DeclKind::Variable && decl.live == Live::Always {
        typer.check_mixed_move(value, ty);
        if decl.ty.is_some_and(|node| typer.program.node(node) == TypeNode::Auto) {
            if let Some(item) = typer.extracted_copy(value) {
                if !typer.reported_in(decl.at, typer.program.expr_span(value).end) {
                    typer.refuse(typer.start(value), &NEEDS_COPY, typed(item, Symbol::NONE));
                }
            }
        }
    }
    if let (TyKind::Class(_, args), Init::Value(_)) = (typer.types.kind(ty.id), decl.init) {
        let element = typer.types.args(args).first().copied().filter(|_| typer.is_library(ty, &["std::optional"]));
        if let Some(element) = element.filter(|&element| !typer.is_open(element)) {
            typer.check_copy(value, element);
            if decl.kind == DeclKind::Variable
                && decl.live == Live::Always
                && typer.moved(value).is_some_and(|source| typer.local_object(source))
                && typer.quiet(value).ty == element
                && typer.optional_owner(ty).is_some()
                && !typer.reported_in(decl.at, typer.program.expr_span(value).end)
            {
                typer.refuse(typer.start(value), &NEEDS_COPY, typed(element, Symbol::NONE));
            }
            if typer.reported_in(decl.at, typer.program.expr_span(value).end) {
                return;
            }
        }
    }
    if typer.is_library(ty, &["std::thread"]) && typer.copied_object(value, ty) {
        typer.refuse(typer.start(value), &COPIED, typed(ty.without_const(), Symbol::NONE));
    }
    let before = typer.reports.len();
    typer.check_copy(value, ty);
    if matches!(decl.init, Init::Value(_)) && decl.kind == DeclKind::Variable {
        if typer.reports.len() > before && typer.is_library(ty, NO_COPY) {
            if let Some(scope) = copied_local(typer, value, ty).filter(|&scope| scope == decl.scope) {
                typer.mark_body(before, typer.field_closure(scope), typer.start(value));
            }
        }
        if let Some([report]) = typer.reports.get(before..) {
            if matches!(report.problem, super::Problem::Other { kind, .. } if kind == &IMMOVABLE) {
                let lambda = moved_local(typer, &decl, value, ty);
                typer.mark_body(before, lambda, typer.start(value));
            }
        }
        typer.check_const_copy(value, ty, None);
        if typer.reports.len() == before
            && decl.ty.is_some_and(|node| matches!(typer.program.node(node), TypeNode::Named { .. }))
        {
            local_constructor(typer, &decl, ty, value);
        }
    }
}

fn local_constructor(typer: &mut Typer, decl: &Decl, ty: QTy, value: ExprId) {
    let TyKind::Class(Owner::Script(class), args) = typer.types.kind(ty.id) else { return };
    let owner = *typer.program.decl(class);
    if !typer.local_object(value)
        || copied_local(typer, value, ty) != Some(decl.scope)
        || ty.constant
        || typer.is_open(ty)
        || owner.scope != Program::FILE
        || owner.arguments.is_some()
        || owner.flags.has(Flags::UNION.with(Flags::SPECIALIZED))
        || !typer.program.scope_of(Program::FILE).named(owner.name).eq([class])
        || !typer.program.bases_of(class).is_empty()
        || !typer.copied_object(value, ty)
        || typer.reported_in(decl.at, typer.start(value))
    {
        return;
    }
    let set = typer.constructors(ty);
    if !set.complete {
        return;
    }
    let mut special = None;
    for one in set.list.iter() {
        let Some(id) = one.decl else { return };
        let ctor = typer.program.decl(id);
        let sig = typer.types.signature(one.signature);
        if one.templates != 0 || one.explicit || sig.variadic || ctor.body.is_none() || ctor.constraint.is_some() {
            return;
        }
        if sig.params.is_empty() {
            continue;
        }
        let [param] = sig.params[..] else { return };
        let (of, binding) = typer.types.referred(param);
        if of.id != ty.id || sig.required != 1 || special.is_some() {
            return;
        }
        special = Some((of, binding, ctor.access));
    }
    let at = typer.start(value);
    match special {
        Some((of, Some(Binding::Rvalue), Access::Public)) if !of.constant && !typer.types.args(args).is_empty() => {
            typer.refuse(at, &COPIED, typed(ty, Symbol::NONE));
        }
        Some((of, Some(Binding::Lvalue), Access::Private))
            if of.constant && typer.is_plain_class(class) && !typer.has_friends(class) =>
        {
            typer.refuse(at, &PRIVATE_COPY, typed(ty, Symbol::NONE));
        }
        _ => {}
    }
}

fn moved_local(typer: &mut Typer, decl: &Decl, value: ExprId, ty: QTy) -> Option<DeclId> {
    let lambda = typer.field_closure(decl.scope)?;
    let local = typer.field_variable(lambda, typer.start(value))?;
    if local.at != decl.at || copied_local(typer, typer.moved(value)?, ty)? != decl.scope {
        return None;
    }
    let class = typer.plain_class(ty)?;
    if !typer.program.bases_of(class).is_empty() {
        return None;
    }
    let scope = typer.program.scope_of(typer.program.decl(class).inner?);
    let mut builds = scope.named(Symbol::CONSTRUCTOR).map(|id| typer.program.decl(id)).filter(|d| !d.params.is_empty());
    let copy = builds.next()?;
    (builds.next().is_none() && copy.params.len() == 1 && copy.flags.has(Flags::DELETED) && copy.constraint.is_none())
        .then_some(lambda)
}

fn only_constructor(typer: &mut Typer, ty: QTy) -> Option<DeclId> {
    let class = typer.plain_class(ty).filter(|&class| typer.is_plain_class(class))?;
    let builds = |id: &DeclId| {
        let kind = typer.program.decl(*id).kind;
        matches!(kind, DeclKind::Constructor | DeclKind::Unsure | DeclKind::Using)
    };
    let mut constructors = typer.members_of(class).into_iter().filter(builds);
    let decl = *typer.program.decl(constructors.next().filter(|_| constructors.next().is_none())?);
    let plain = decl.kind == DeclKind::Constructor && decl.templates.is_empty() && decl.params.len() == 1;
    plain.then(|| DeclId(typer.program.lists[decl.params.start as usize]))
}

pub(super) fn arguments(typer: &mut Typer, function: DeclId, args: List) {
    let decl = *typer.program.decl(function);
    if !decl.templates.is_empty() || typer.returns_several(function) {
        return;
    }
    let params: Vec<DeclId> = typer.program.list(decl.params).collect();
    let args: Vec<ExprId> = typer.program.list(args).collect();
    for (param, arg) in params.into_iter().zip(args) {
        let ty = typer.declared(param);
        operators::bound(typer, arg, ty);
        let at = typer.program.decl(param).at;
        if !typer.reported_in(at, at) {
            typer.check_copy(arg, ty);
            typer.check_const_copy(arg, ty, Some(&decl));
        }
    }
}

pub(super) fn method_arguments(typer: &mut Typer, method: DeclId, args: List) {
    let decl = *typer.program.decl(method);
    if !decl.templates.is_empty() || typer.returns_several(method) {
        return;
    }
    let params: Vec<DeclId> = typer.program.list(decl.params).collect();
    for (param, arg) in params.into_iter().zip(typer.program.list::<ExprId>(args).collect::<Vec<_>>()) {
        let ty = typer.declared(param);
        operators::bound(typer, arg, ty);
        if typer.is_library(ty, &[OWNER]) || typer.plain_class(ty).is_some() {
            typer.check_copy(arg, ty);
            typer.check_const_copy(arg, ty, Some(&decl));
        }
    }
}

pub(super) fn library_arguments(typer: &mut Typer, name: LibraryName, args: List) {
    let LibraryName::Function(k) = name else { return };
    if typer.library.function_name(k) == "std::swap" {
        for arg in typer.program.list::<ExprId>(args).collect::<Vec<_>>() {
            operators::writable_argument(typer, arg);
        }
    }
    if typer.library.function_name(k) == "std::make_pair" {
        for arg in typer.program.list::<ExprId>(args).collect::<Vec<_>>() {
            let ty = typer.quiet(arg).ty.without_const();
            typer.check_copy(arg, ty);
        }
    }
}

pub(super) fn member(typer: &mut Typer, constructor: &Decl, path: Path, args: List) {
    let scope = typer.program.scope_of(constructor.scope);
    let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class && args.len() == 1) else { return };
    let &[part] = typer.program.path(path) else { return };
    let &[field] = &typer.members_named(class, part.name)[..] else { return };
    if typer.program.decl(field).kind == DeclKind::Field {
        let ty = typer.declared(field);
        typer.check_copy(ExprId(typer.program.lists[args.start as usize]), ty);
    }
}

pub(super) fn thrown(typer: &mut Typer, value: ExprId) {
    let ExprKind::Name { .. } = typer.program.expr_kind(value) else { return };
    let ty = typer.quiet(value).ty;
    if typer.plain_class(ty).is_some() {
        let Found::Decl(id) = typer.program.found(value, &typer.library) else { return };
        let own = typer.declared(id);
        if typer.types.referred(own).1 != Some(Binding::Lvalue) {
            return;
        }
    } else if !typer.is_library(ty, &[OWNER]) {
        return;
    }
    typer.check_copy(value, ty);
}

pub(super) fn looped(typer: &mut Typer, id: DeclId, range: ExprId) {
    let (at, ty) = (typer.program.decl(id).at, typer.declared(id));
    let ExprKind::Name { .. } = typer.program.expr_kind(range) else { return };
    let list = typer.quiet(range).ty;
    let list = typer.types.referred(list).0;
    let refused = match typer.types.kind(list.id) {
        TyKind::Array(element, _) => element.id == ty.id && matches!(typer.no_copy(ty, How::Copy), Answer::Yes(_)),
        TyKind::Class(Owner::Library(_), args) if typer.is_library(list, &["std::map"]) => {
            let owners = typer.types.args(args).get(1).is_some_and(|&value| typer.is_library(value, &[OWNER]));
            owners && typer.is_library(ty, &["std::pair"])
        }
        TyKind::Class(_, args) if typer.is_library(list, &["std::vector"]) => {
            let same = typer.types.args(args).first().is_some_and(|element| element.id == ty.id);
            same && matches!(typer.no_copy(ty, How::Copy), Answer::Yes(_))
        }
        _ => false,
    };
    if refused && !typer.is_open(ty) && !typer.reported_in(at, at) {
        typer.refuse(at, &COPIED, typed(ty.without_const(), Symbol::NONE));
    }
}

/// A returned local is moved; everything that lives on is copied.
pub(super) fn returned(typer: &mut Typer, function: DeclId, value: ExprId) {
    if typer.program.decl(function).kind != DeclKind::Function {
        return;
    }
    let ty = typer.declared(function);
    typer.check_mixed_move(value, ty);
    let mut is_field = false;
    let lives_on = match typer.program.expr_kind(value) {
        ExprKind::Member { .. } => true,
        ExprKind::Index { base, .. } => matches!(typer.program.expr_kind(base), ExprKind::Name { .. }),
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(value, &typer.library) else { return };
            let decl = *typer.program.decl(id);
            let kept = typer.program.scope_of(decl.scope).kind != ScopeKind::Block || decl.flags.has(Flags::STATIC);
            match decl.kind {
                DeclKind::Field => {
                    is_field = true;
                    true
                }
                DeclKind::Variable if kept => true,
                DeclKind::Variable => {
                    let own = typer.declared(id);
                    let at = typer.start(value);
                    let is_fixed = typer.is_immovable(ty)
                        || typer.is_library(ty, &["lock_guard", "mutex"])
                        || typer.local_object(value) && typer.implicit_copy_field(ty, "mutex").is_some();
                    if own.id == ty.id && typer.contains_fixed_object(ty) {
                        typer.check_copy(value, ty);
                        return;
                    }
                    if own.id == ty.id && is_fixed && !typer.reported_in(at, at) {
                        typer.refuse(at, &IMMOVABLE, typed(ty.without_const(), Symbol::NONE));
                    }
                    return;
                }
                DeclKind::Parameter => {
                    let own = typer.declared(id);
                    let (of, binding) = typer.types.referred(own);
                    let at = typer.start(value);
                    let reference = binding == Some(Binding::Lvalue);
                    if reference && of.id == ty.id && typer.is_immovable(ty) && !typer.reported_in(at, at) {
                        typer.refuse(at, &IMMOVABLE, typed(ty.without_const(), Symbol::NONE));
                        return;
                    }
                    reference
                }
                _ => false,
            }
        }
        _ => false,
    };
    let is_name = matches!(typer.program.expr_kind(value), ExprKind::Name { .. });
    let is_holder = is_field && typer.is_library(ty, HOLDERS) && !typer.is_library(ty, UNASKED_HOLDERS);
    if lives_on && (is_holder || typer.is_library(ty, &[OWNER]) || is_name && typer.is_library(ty, NO_COPY)) {
        typer.check_copy(value, ty);
    }
}

fn is_fixed(typer: &mut Typer, element: QTy) -> bool {
    let Some(class) = typer.plain_class(element).filter(|&class| typer.is_plain_class(class)) else { return false };
    typer.members_of(class).into_iter().any(|id| {
        let decl = *typer.program.decl(id);
        let ty = typer.declared(id);
        decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) && typer.is_library(ty, &["mutex"])
    }) && !typer.moves_itself(class)
        && matches!(typer.no_copy(element, How::Copy), Answer::Yes(_))
}

pub(super) fn appended(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Member { base, path, .. } = typer.program.expr_kind(callee) else { return };
    let name = typer.program.path(path).last().map_or("", |part| typer.program.tokens.names.text(part.name));
    let names = ["push_back", "emplace_back", "resize", "reserve", "insert"];
    let name = names.into_iter().find(|&one| one == name).unwrap_or("");
    let adds = match name {
        "push_back" | "resize" | "reserve" | "insert" => args.len() == 1,
        "emplace_back" => args.len() <= 1,
        _ => false,
    };
    if !adds {
        return;
    }
    let list = typer.quiet(base).ty;
    let TyKind::Class(Owner::Library(k), given) = typer.types.kind(list.id) else { return };
    if name == "insert" {
        let value = typer.types.args(given).get(1).copied().filter(|&value| typer.is_library(value, &[OWNER]));
        let written = typer.program.expr_kind(ExprId(typer.program.lists[args.start as usize]));
        let ExprKind::Braces { items, designated: false } = written else { return };
        if let Some(value) = value.filter(|_| typer.library.type_name(k) == "std::map" && items.len() == 2) {
            typer.check_copy(ExprId(typer.program.lists[items.start as usize + 1]), value);
        }
        return;
    }
    let element = typer.types.args(given).first().copied();
    if let Some(element) = element.filter(|_| typer.library.type_name(k) == "std::vector") {
        let of_mutexes = name == "emplace_back" && args.is_empty() && typer.is_library(element, &["mutex"]);
        let is_plain = name != "emplace_back" || args.is_empty();
        let at = typer.start(callee);
        if of_mutexes || is_plain && is_fixed(typer, element) {
            let before = typer.reports.len();
            typer.refuse(at, &FIXED, typed(element, Symbol::NONE));
            if matches!(name, "resize" | "reserve")
                && matches!(typer.program.expr_kind(callee), ExprKind::Member { arrow: false, .. })
                && matches!(typer.program.path(path), [part] if part.args.is_none())
                && typer.program.list(args).all(|arg| {
                    matches!(typer.program.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n)))) if n > 0)
                })
            {
                let lambda = copied_local(typer, base, list).and_then(|scope| typer.field_closure(scope));
                if matches!(lambda.and_then(|id| typer.field_statement(id, at)), Some(StmtKind::Expr(call))
                    if typer.program.expr_kind(call) == ExprKind::Call { callee, args })
                {
                    typer.mark_body(before, lambda, at);
                }
            }
            return;
        }
        if name == "push_back" || args.len() == 1 {
            let value = ExprId(typer.program.lists[args.start as usize]);
            typer.check_copy(value, element);
            if name == "reserve" && !list.constant && typer.local_object(base) {
                typer.check_vector_growth(list, value, at);
            }
        }
        if typer.is_immovable(element) || typer.contains_fixed_object(element) {
            let end = typer.program.list::<ExprId>(args).last().map_or(at, |last| typer.program.expr_span(last).end);
            if !typer.reported_in(at, end) {
                typer.refuse(at, &FIXED, typed(element, Symbol::NONE));
            }
        }
    }
}

fn copied_local(typer: &mut Typer, value: ExprId, ty: QTy) -> Option<ScopeId> {
    let ExprKind::Name { .. } = typer.program.expr_kind(value) else { return None };
    let Found::Decl(id) = typer.program.found(value, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    (decl.kind == DeclKind::Variable
        && decl.live == Live::Always
        && !decl.flags.has(Flags::STATIC)
        && !decl.flags.has(Flags::EXTERN)
        && typer.declared(id) == ty)
        .then_some(decl.scope)
}

pub(super) fn assigned(typer: &mut Typer, target: ExprId, value: ExprId) {
    let ty = typer.quiet(target).ty;
    if let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(value) {
        if items.is_empty() || ty.constant || !typer.is_of(ty, "std::vector") || !typer.local_object(target) {
            return;
        }
        let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return };
        let [element] = typer.types.args(args)[..] else { return };
        if !typer.is_of(element, OWNER) || typer.is_open(element) {
            return;
        }
        let values: Vec<ExprId> = typer.program.list(items).collect();
        if values.into_iter().all(|item| typer.quiet(item).ty.id == element.id)
            && !typer.reported_in(typer.start(target), typer.program.expr_span(value).end)
        {
            typer.refuse(typer.start(value), &FILLED, typed(ty, Symbol::NONE));
        }
        return;
    }
    if let Some(source) = typer.moved(value) {
        let constant = constant_field(typer, ty).filter(|_| typer.copied_object(source, ty));
        let at = typer.start(target);
        if let Some(name) = constant.filter(|_| !typer.reported_in(at, at)) {
            typer.refuse(at, &ASSIGNED, typed(ty.without_const(), name));
        } else if typer.copied_object(source, ty) && !typer.reported_in(at, at) {
            if let Some(name) = typer.lacks_assignment(ty) {
                let kind = if name == Symbol::NONE { &ASSIGNED_WHOLE } else { &UNASSIGNABLE_PART };
                typer.refuse(at, kind, typed(ty.without_const(), name));
            }
        }
        return;
    }
    if !ty.constant
        && typer.is_of(ty, "std::optional")
        && typer.local_object(target)
        && matches!(typer.program.found(value, &typer.library), Found::Library(LibraryName::Constant(_)))
    {
        let source = typer.quiet(value);
        if typer.is_of(source.ty, "std::nullopt_t")
            && !typer.reported_in(typer.start(target), typer.program.expr_span(value).end)
        {
            if let Some(element) = typer.optional_owner(ty) {
                typer.refuse(typer.start(target), &NEEDS_COPY, typed(element, Symbol::NONE));
            }
        }
    }
    if !typer.copied_object(value, ty) || typer.is_open(ty) {
        return;
    }
    let members = typer.plain_class(ty).map(|class| typer.members_of(class)).unwrap_or_default();
    let is_generic = |&id: &DeclId| {
        let decl = typer.program.decl(id);
        decl.kind == DeclKind::Operator(Op::Assign) && !decl.templates.is_empty()
    };
    if members.iter().any(is_generic) {
        return;
    }
    let (start, end) = (typer.start(target), typer.program.expr_span(value).end);
    let Answer::Yes(name) = typer.no_copy(ty, How::Assign) else {
        if !ty.constant
            && !members.is_empty()
            && typer.local_object(target)
            && typer.local_object(value)
            && copied_local(typer, target, ty).is_some_and(|scope| copied_local(typer, value, ty) == Some(scope))
            && !typer.reported_in(start, end)
        {
            if let Some(name) = typer.fixed_subobject(ty, &members) {
                typer.refuse(start, &FIXED_PART, typed(ty, name));
            }
        }
        return;
    };
    if !typer.reported_in(start, end) {
        let kind = if name == Symbol::NONE { &ASSIGNED_WHOLE } else { &ASSIGNED };
        let before = typer.reports.len();
        typer.refuse(start, kind, typed(ty.without_const(), name));
        if name == Symbol::NONE && typer.is_library(ty, NO_COPY) {
            if let Some(scope) = copied_local(typer, target, ty) {
                if copied_local(typer, value, ty) == Some(scope) {
                    typer.mark_body(before, typer.field_closure(scope), start);
                }
            }
        }
    }
}

fn constant_field(typer: &mut Typer, ty: QTy) -> Option<Symbol> {
    let class = typer.plain_class(ty).filter(|&class| typer.is_plain_class(class))?;
    let members = typer.members_of(class);
    let plain = |&id: &DeclId| !matches!(typer.program.decl(id).kind, DeclKind::Operator(_) | DeclKind::Unsure);
    if !members.iter().all(plain) {
        return None;
    }
    members.into_iter().find_map(|id| {
        let decl = *typer.program.decl(id);
        let ty = typer.declared(id);
        let fixed = decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) && ty.constant;
        (fixed && matches!(typer.types.kind(ty.id), TyKind::Number(_))).then_some(decl.name)
    })
}

pub(super) fn captures(typer: &mut Typer, lambda: &Decl) {
    for capture in typer.program.list::<ExprId>(lambda.inits).collect::<Vec<_>>() {
        if let ExprKind::Capture { by_reference: true, value: Some(value), .. } = typer.program.expr_kind(capture) {
            operators::key_bound(typer, value);
            continue;
        }
        handed::kept(typer, capture);
        let ExprKind::Capture { name: Some(name), by_reference: false, value: None } = typer.program.expr_kind(capture)
        else {
            continue;
        };
        let at = typer.start(capture);
        let Found::Decl(id) = typer.program.find(&[name], false, lambda.scope, at, &typer.library) else { continue };
        let ty = typer.declared(id);
        let ty = typer.types.referred(ty).0;
        if !typer.is_open(ty)
            && (matches!(typer.no_copy(ty, How::Copy), Answer::Yes(_))
                || typer.program.decl(id).kind == DeclKind::Variable
                    && typer.local_copy(lambda.scope)
                    && typer.local_copy(typer.program.decl(id).scope)
                    && typer.deleted_const_copy(ty, false))
        {
            let before = typer.reports.len();
            typer.refuse(at, &CAPTURED, typed(ty.without_const(), name));
            let source = typer.program.decl(id);
            if source.kind == DeclKind::Variable
                && source.scope == lambda.scope
                && !source.flags.has(Flags::STATIC)
                && typer.is_library(ty, NO_COPY)
            {
                typer.mark_body(before, typer.field_closure(lambda.scope), at);
            }
        }
    }
}

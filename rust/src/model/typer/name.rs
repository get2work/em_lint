use super::overload::{LINEAR, MOST};
use super::{Answer, Member, Place, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::library::LibraryName;
use crate::model::problem::{AccessUse, Kind, Parts, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Part, Path};
use crate::model::types::{Overloads, Owner, QTy, TyId, TyKind};
use crate::model::words::Symbol;

const REPEATED: usize = 100;

static NOT_IN_SCOPE: Kind =
    Kind { rule: "undeclared", text: "`{name}` declares no member `{name2}`", live: &[Live::Always], silent: None };
const EVERYWHERE: &[Live] = &[Live::Always, Live::Discarded, Live::WhenInstantiated];
static TWO_SPACES: Kind = Kind {
    rule: "undeclared",
    text: "`{name}` is a variable of more than one namespace opened here; write its namespace in front",
    live: &[Live::Always],
    silent: None,
};
static NO_OBJECT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a field, and a static method has no object for it",
    live: &[Live::Always],
    silent: None,
};
static UNDECLARED: Kind = Kind { rule: "undeclared", text: "`{name}` is not declared", live: EVERYWHERE, silent: None };

impl Program {
    fn is_constant_copy(&self, variable: DeclId, from: ScopeId) -> bool {
        let decl = self.decl(variable);
        if !matches!(self.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function)
            || decl.flags.has(Flags::STATIC)
        {
            return false;
        }
        let mut next = Some(from);
        while let Some(scope) = next {
            let here = self.scope_of(scope);
            if let Some(owner) = here.owner.filter(|_| here.kind == ScopeKind::Function) {
                let lambda = self.decl(owner);
                let own = scope == decl.scope;
                let captures = lambda.kind == DeclKind::Lambda && !(own && decl.kind == DeclKind::Parameter);
                if captures && self.copies(lambda.inits, decl.name, own) {
                    return !lambda.flags.has(Flags::MUTABLE);
                }
            }
            if scope == decl.scope {
                return false;
            }
            next = here.parent;
        }
        false
    }

    fn copies(&self, captures: crate::model::syntax::List, name: Symbol, own: bool) -> bool {
        let mut by_default = false;
        for capture in self.list(captures) {
            let ExprKind::Capture { name: captured, by_reference, value } = self.expr_kind(capture) else { continue };
            if captured == Some(name) && value.is_some() == own {
                return !by_reference;
            }
            by_default |= captured.is_none() && !by_reference;
        }
        by_default && !own
    }
}

impl Typer {
    pub(super) fn name_value(&mut self, expr: ExprId, path: Path, usage: Use) -> Value {
        let ExprKind::Name { scope, .. } = self.program.expr_kind(expr) else { return Value::UNKNOWN };
        let found = self.program.found(expr, &self.library);
        if self.names_an_instance(path) {
            return match found {
                Found::Decl(id) => self.value_in_instance(id),
                Found::Functions(list) => self.function_in_instance(expr, path, scope, &list),
                _ => Value::UNKNOWN,
            };
        }
        if let (Found::Decl(id), true) = (&found, self.program.path(path).len() > 1) {
            let decl = *self.program.decl(*id);
            let owner = self.program.scope_of(decl.scope).owner.filter(|_| decl.flags.has(Flags::STATIC));
            let data = matches!(decl.kind, DeclKind::Variable | DeclKind::Field) && decl.access != Access::Public;
            if let Some(class) = owner.filter(|_| data && !(usage.called || usage.address || usage.written)) {
                let through = self.types.class(Owner::Script(class), &[]).plain();
                if self.program.decl(class).templates.is_empty() && self.accessible(*id, through).is_no() {
                    let problem = Problem::Private { class, name: decl.name, access: AccessUse::Read };
                    self.report(self.start(expr), problem, &[]);
                    return Value::UNKNOWN;
                }
            }
        }
        match found {
            Found::Decl(id) => self.declared_value(expr, id, scope, usage),
            Found::Functions(list) => self.function_value(expr, path, &list, usage),
            Found::Library(LibraryName::Function(k)) => {
                let mut set = self.library.functions(k, &mut self.types);
                self.open_for_arguments(&mut set, path, None, usage);
                self.value_of_functions(set)
            }
            Found::Library(name @ (LibraryName::Constant(_) | LibraryName::Enumerator(..))) => {
                Value::temporary(self.library.constant(name, &mut self.types), Shape::Name)
            }
            Found::Nothing => match self.program.path(path) {
                [part] if part.name == Symbol::NULL => Value::temporary(TyId::NULL.plain(), Shape::Literal),
                [.., owner, part] if !self.program.tokens.names.text(part.name).starts_with("__") => {
                    let parts = Parts { names: [owner.name, part.name], ..Parts::default() };
                    let at = part.at;
                    self.report(at, Problem::Other { kind: &NOT_IN_SCOPE, parts }, &[]);
                    Value::UNKNOWN
                }
                &[part] => {
                    let name = self.program.tokens.names.text(part.name);
                    let hidden = self.context.live != Live::Always && self.library.is_known_somewhere(name);
                    if !usage.called && !hidden && self.is_undeclared(expr) {
                        self.report_undeclared(part);
                    }
                    Value::UNKNOWN
                }
                _ => Value::UNKNOWN,
            },
            Found::Unknown => {
                if let &[part] = self.program.path(path) {
                    if self.program.is_in_two_spaces(part.name, scope, part.at, &self.library) {
                        let parts = Parts { names: [part.name; 2], ..Parts::default() };
                        self.report(part.at, Problem::Other { kind: &TWO_SPACES, parts }, &[]);
                    }
                }
                Value::UNKNOWN
            }
            _ => Value::UNKNOWN,
        }
    }

    fn report_undeclared(&mut self, part: Part) {
        let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
        let problem = Problem::Other { kind: &UNDECLARED, parts };
        if !self.reports.iter().rev().take(REPEATED).any(|known| known.problem == problem) {
            self.report(part.at, problem, &[]);
        }
    }

    /// `Box<int32>::make(1)`
    fn function_in_instance(&mut self, expr: ExprId, path: Path, scope: ScopeId, list: &[DeclId]) -> Value {
        let (&[id], &[owner, name]) = (list, self.program.path(path)) else { return Value::UNKNOWN };
        let decl = *self.program.decl(id);
        let around = self.program.scope_of(decl.scope);
        let class = around.owner.filter(|_| around.kind == ScopeKind::Class);
        let Some(class) = class.filter(|_| decl.flags.has(Flags::STATIC) && name.args.is_none()) else {
            return Value::UNKNOWN;
        };
        if self.program.decl(class).name != owner.name || self.program.is_specialised(class) {
            return Value::UNKNOWN;
        }
        let ty = self.script_class(class, owner.args, scope, 0);
        let ty = self.for_instance(ty);
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return Value::UNKNOWN };
        if self.is_open(ty) {
            return Value::UNKNOWN;
        }
        let args = self.types.args(args).clone();
        self.objects.insert(expr, Value::temporary(ty, Shape::Computed));
        let set = self.candidates(&[id], &args);
        self.value_of_functions(set)
    }

    fn names_an_instance(&self, path: Path) -> bool {
        self.program.path(path).split_last().is_some_and(|(_, front)| front.iter().any(|part| part.args.is_some()))
    }

    fn value_in_instance(&mut self, id: DeclId) -> Value {
        let decl = *self.program.decl(id);
        let owner = self.program.scope_of(decl.scope).owner;
        let data = matches!(decl.kind, DeclKind::Variable | DeclKind::Field);
        if !data || owner.is_none_or(|owner| self.program.is_specialised(owner)) {
            return Value::UNKNOWN;
        }
        let ty = self.declared(id);
        if self.types.is_generic(ty) {
            return Value::UNKNOWN;
        }
        let (ty, _) = self.types.referred(ty);
        Value::object(ty, Shape::Name)
    }

    fn is_without_object(&self, field: &Decl) -> bool {
        let is_static = |id: DeclId| self.program.decl(id).flags.has(Flags::STATIC);
        let owner = self.program.scope_of(field.scope).owner;
        !field.flags.has(Flags::STATIC)
            && self.context.lambda.is_none()
            && self.context.this.is_none()
            && self.context.function.is_some_and(is_static)
            && owner.is_some()
            && owner == self.context.class
    }

    fn declared_value(&mut self, expr: ExprId, id: DeclId, scope: ScopeId, usage: Use) -> Value {
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Variable | DeclKind::Parameter | DeclKind::Binding => {
                let ty = self.declared(id);
                let (ty, _) = self.types.referred(ty);
                let copied = self.program.is_constant_copy(id, scope);
                Value::object(ty.with_const(copied), Shape::Name)
            }
            DeclKind::Enumerator if scope == decl.scope => Value::temporary(self.number_of_enum(scope), Shape::Name),
            DeclKind::Enumerator => Value::temporary(self.declared(id), Shape::Name),
            DeclKind::Field => {
                let names_member = usage.address
                    && matches!(self.program.expr_kind(expr), ExprKind::Name { path, .. } if self.program.path(path).len() > 1);
                if names_member && self.is_without_object(&decl) {
                    return Value::UNKNOWN;
                }
                if self.is_without_object(&decl) {
                    let parts = Parts { names: [decl.name; 2], ..Parts::default() };
                    self.report(self.start(expr), Problem::Other { kind: &NO_OBJECT, parts }, &[]);
                    return Value::UNKNOWN;
                }
                if !self.may_use_name(expr, id, usage) {
                    return Value::UNKNOWN;
                }
                self.field_of_this(id)
            }
            _ => Value::UNKNOWN,
        }
    }

    fn number_of_enum(&mut self, scope: ScopeId) -> QTy {
        let Some(owner) = self.program.scope_of(scope).owner else { return QTy::UNKNOWN };
        let decl = *self.program.decl(owner);
        match decl.ty {
            Some(ty) => self.resolve(ty),
            None if decl.flags.has(Flags::SCOPED) => QTy::INT32,
            None => QTy::UNKNOWN,
        }
    }

    fn field_of_this(&mut self, id: DeclId) -> Value {
        let decl = *self.program.decl(id);
        let is_static = decl.flags.has(Flags::STATIC);
        let this = self.context.this.filter(|_| !is_static);
        let owner = self.program.scope_of(decl.scope).owner;
        let generic = owner.is_some_and(|owner| !self.program.decl(owner).templates.is_empty());
        let declared = match this {
            Some(this) if generic => {
                let object = Value::object(this, Shape::This);
                match self.member(&object, decl.name, false) {
                    Answer::Yes(Member::Field { ty, .. }) => ty,
                    _ => return Value::UNKNOWN,
                }
            }
            _ => self.declared(id),
        };
        let (ty, reference) = self.types.referred(declared);
        let constant = reference.is_none() && !decl.flags.has(Flags::MUTABLE) && this.is_some_and(|this| this.constant);
        Value::object(ty.with_const(constant), Shape::Name)
    }

    fn may_use_name(&mut self, expr: ExprId, id: DeclId, usage: Use) -> bool {
        let decl = *self.program.decl(id);
        let Some(class) = self.program.scope_of(decl.scope).owner else { return true };
        if decl.access == Access::Public || Some(class) == self.context.class {
            return true;
        }
        let Some(through) = self.context.this else { return true };
        if !self.accessible(id, through).is_no() {
            return true;
        }
        let access = match usage {
            Use { address: true, .. } => AccessUse::Address,
            Use { written: true, .. } => AccessUse::PlainWrite,
            Use { called: true, .. } => AccessUse::Call,
            _ => AccessUse::Read,
        };
        let problem = Problem::Private { class, name: decl.name, access };
        !self.report(self.start(expr), problem, &[Value::object(through, Shape::This)])
    }

    fn function_value(&mut self, expr: ExprId, path: Path, list: &[DeclId], usage: Use) -> Value {
        let Some(&first) = list.first() else { return Value::UNKNOWN };
        let scope = self.program.decl(first).scope;
        if self.program.scope_of(scope).kind == ScopeKind::Class {
            return self.method_of_this(expr, first, list, usage);
        }
        if list.len() > MOST {
            return Value::UNKNOWN;
        }
        let mut set = self.functions(list);
        if !usage.called {
            self.add_functions_below(&mut set, scope, first);
        }
        self.open_for_arguments(&mut set, path, Some(scope), usage);
        if scope == Program::FILE {
            self.add_library_functions(&mut set, first);
        }
        self.value_of_functions(set)
    }

    fn method_of_this(&mut self, expr: ExprId, first: DeclId, list: &[DeclId], usage: Use) -> Value {
        if list.len() == 1 && !self.may_use_name(expr, first, usage) {
            return Value::UNKNOWN;
        }
        let decl = *self.program.decl(first);
        let owner = self.program.scope_of(decl.scope).owner;
        let generic = owner.is_some_and(|owner| !self.program.decl(owner).templates.is_empty());
        let object = self.context.this.map(|this| Value::object(this, Shape::This));
        let set = match object {
            Some(object) if generic => match self.member(&object, decl.name, false) {
                Answer::Yes(Member::Methods(set)) => set,
                _ => return Value::UNKNOWN,
            },
            _ => self.functions(list),
        };
        if let Some(object) = object {
            self.objects.insert(expr, object);
        }
        self.value_of_functions(set)
    }

    fn open_for_arguments(&self, set: &mut Overloads, path: Path, scope: Option<ScopeId>, usage: Use) {
        if let (true, [part]) = (usage.called, self.program.path(path)) {
            set.complete &= !self.program.may_find_by_argument(part.name, scope);
        }
        let own_in_part = scope == Some(Program::FILE) && self.program.extent == Extent::Part;
        if self.program.scope_of(scope.unwrap_or(Program::FILE)).unsure && !own_in_part {
            set.complete = false;
        }
    }

    fn add_functions_below(&mut self, set: &mut Overloads, scope: ScopeId, first: DeclId) {
        let name = self.program.decl(first).name;
        let known: HashSet<DeclId> = set.list.iter().skip(LINEAR).filter_map(|one| one.decl).collect();
        let below: Vec<DeclId> = self
            .program
            .scope_of(scope)
            .named(name)
            .filter(|&id| {
                let decl = self.program.decl(id);
                decl.kind == DeclKind::Function
                    && !decl.flags.has(Flags::SPECIALIZED)
                    && !known.contains(&id)
                    && !set.list.iter().take(LINEAR).any(|one| one.decl == Some(id))
            })
            .collect();
        for one in self.candidates(&below, &[]).list.iter() {
            if !set.list.iter().any(|own| self.is_same_function(own, one)) {
                *set = Overloads { list: set.list.iter().chain([one]).copied().collect(), complete: false };
            }
        }
    }

    fn add_library_functions(&mut self, set: &mut Overloads, first: DeclId) {
        let name = self.program.tokens.names.text(self.program.decl(first).name);
        let Some(LibraryName::Function(k)) = self.library.find(name) else { return };
        let more = self.library.functions(k, &mut self.types);
        let mut list = set.list.to_vec();
        for one in more.list.iter() {
            if !set.list.iter().any(|own| self.is_same_function(own, one)) {
                list.push(*one);
            }
        }
        *set = Overloads { list: list.into(), complete: set.complete && more.complete };
    }

    fn value_of_functions(&mut self, set: Overloads) -> Value {
        let ty = self.types.functions(set).plain();
        Value { place: Place::Temporary, ..Value::object(ty, Shape::Name) }
    }
}

use std::rc::Rc;

use super::access::ClassText;
use super::{Answer, Call, Context, Init, Known, Shape, Typer};
use crate::base::{HashMap, HashSet};
use crate::model::library::{LibraryMember, LibraryName};
use crate::model::program::{Access, DeclId, DeclKind, Extent, Flags, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, List, TypeNode};
use crate::model::types::{Overloads, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Relation {
    Same,
    Base { access: Access, is_virtual: bool, ambiguous: bool },
}

type BaseList = Rc<[(QTy, Access, bool)]>;

#[derive(Clone)]
pub(super) enum Lookup {
    Unknown,
    Nothing,
    Found(Rc<Found>),
    Ambiguous,
    /// A field in one base and a method in another: only reading the value is an error.
    Mixed,
}

pub(super) enum Origin {
    Script(Vec<DeclId>),
    Field(QTy),
    Methods(Overloads),
}

pub(super) struct Found {
    pub class: QTy,
    pub origin: Origin,
    pub narrowed: Vec<DeclId>,
    is_virtual: bool,
    is_method: bool,
}

const DEEPEST_REPEAT: usize = 16;

#[derive(Clone, Copy)]
struct Reach {
    count: u8,
    access: Access,
    is_virtual: bool,
    unsure: bool,
}

#[derive(Default)]
pub struct Members {
    bases: HashMap<TyId, Option<BaseList>>,
    below: Vec<TyId>,
    lookups: HashMap<(TyId, Symbol), Lookup>,
    sets: HashMap<(Symbol, TyId, Option<TyId>), Overloads>,
    operators: Option<HashMap<Symbol, Vec<DeclId>>>,
    written_operators: Option<HashMap<Op, usize>>,
    far_operators: HashMap<Symbol, Rc<[DeclId]>>,
    pub(super) functions: HashMap<(TyId, Symbol), QTy>,
    pub(super) texts: HashMap<DeclId, Rc<ClassText>>,
    pub(super) properties: Option<HashSet<Symbol>>,
    pub(super) unmade: HashMap<TyId, bool>,
}

impl Typer {
    fn base_list(&mut self, class: TyId) -> Option<BaseList> {
        if let Some(known) = self.members.bases.get(&class) {
            return known.clone();
        }
        self.members.bases.insert(class, None);
        self.members.below.push(class);
        let list = match self.types.kind(class) {
            TyKind::Class(Owner::Script(decl), args) => self.script_bases(decl, &self.types.args(args).clone()),
            TyKind::Class(Owner::Library(k), _) => {
                let name = self.library.type_name(k);
                let derives = name.ends_with("error") || name.contains("exception") || name.starts_with("std::bad_");
                let derives = derives || self.library.is_exception(k);
                if name == "std::enable_shared_from_this" {
                    Some(Rc::from([]))
                } else if derives {
                    let of = |base: u16| (self.types.class(Owner::Library(base), &[]).plain(), Access::Public, false);
                    self.library.bases(k).map(|bases| bases.into_iter().map(of).collect())
                } else {
                    self.library.is_complete(LibraryName::Type(k)).then(|| Rc::from([]))
                }
            }
            _ => None,
        };
        let list = list.filter(|bases| bases.iter().all(|&(base, ..)| self.is_new_base(base)));
        self.members.below.pop();
        self.members.bases.insert(class, list.clone());
        list
    }

    /// Every walk over bases ends, because a class whose base leads back to it has no known bases.
    fn is_new_base(&mut self, base: QTy) -> bool {
        let TyKind::Class(owner @ Owner::Script(_), _) = self.types.kind(base.id) else { return true };
        let same = |&&below: &&TyId| matches!(self.types.kind(below), TyKind::Class(own, _) if own == owner);
        if self.members.below.contains(&base.id) || self.members.below.iter().filter(same).count() > DEEPEST_REPEAT {
            return false;
        }
        self.base_list(base.id);
        true
    }

    fn script_bases(&mut self, class: DeclId, args: &[QTy]) -> Option<BaseList> {
        let decl = self.definition(class)?;
        if self.program.decl(decl).flags.has(Flags::INCOMPLETE) {
            return None;
        }
        let written = self.program.bases_of(decl).to_vec();
        let mut list = Vec::with_capacity(written.len());
        for base in written {
            let context = Context { arguments: None, ..self.context };
            let ty = self.within(context, |typer| typer.resolve(base.ty));
            list.push((self.types.substitute(ty, args).without_const(), base.access, base.is_virtual));
        }
        Some(list.into())
    }

    pub(super) fn definition(&self, class: DeclId) -> Option<DeclId> {
        let decl = self.program.decl(class);
        if decl.flags.has(Flags::SPECIALIZED) && !decl.templates.is_empty() {
            return None;
        }
        if decl.inner.is_some() {
            return Some(class);
        }
        self.program.scope_of(decl.scope).named(decl.name).find(|&one| {
            let one = self.program.decl(one);
            one.kind == DeclKind::Class && one.inner.is_some() && !one.flags.has(Flags::SPECIALIZED)
        })
    }

    pub(super) fn class_of(&self, ty: QTy) -> Option<(DeclId, Rc<[QTy]>)> {
        match self.types.kind(ty.id) {
            TyKind::Class(Owner::Script(decl), args) => Some((decl, self.types.args(args).clone())),
            _ => None,
        }
    }

    pub fn bases(&mut self, class: QTy) -> Answer<Vec<(QTy, Access, bool)>> {
        match self.base_list(class.id) {
            Some(list) if !list.iter().any(|(ty, ..)| self.types.is_open(*ty)) => Answer::Yes(list.to_vec()),
            _ => Answer::Unknown,
        }
    }

    pub fn relation(&mut self, from: QTy, to: QTy) -> Answer<Relation> {
        if self.is_open(from) || self.is_open(to) {
            return Answer::Unknown;
        }
        if from.id == to.id {
            return Answer::Yes(Relation::Same);
        }
        let is_class = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Class(..));
        if !is_class(from) || !is_class(to) {
            return Answer::No;
        }
        let reach = self.reach_base(from.id, to.id, &mut HashMap::default());
        match reach.count {
            0 if reach.unsure => Answer::Unknown,
            0 => Answer::No,
            count if count > 1 && reach.is_virtual || reach.unsure => Answer::Unknown,
            count => {
                Answer::Yes(Relation::Base { access: reach.access, is_virtual: reach.is_virtual, ambiguous: count > 1 })
            }
        }
    }

    fn reach_base(&mut self, from: TyId, to: TyId, met: &mut HashMap<TyId, Reach>) -> Reach {
        if let Some(&known) = met.get(&from) {
            return known;
        }
        let mut reach = Reach { count: 0, access: Access::Private, is_virtual: false, unsure: true };
        met.insert(from, reach);
        let Some(bases) = self.base_list(from) else { return reach };
        reach.unsure = false;
        for &(base, access, is_virtual) in bases.iter() {
            let next = if base.id == to {
                Reach { count: 1, access: Access::Public, is_virtual: false, unsure: false }
            } else if self.types.is_open(base) {
                Reach { count: 0, access, is_virtual, unsure: true }
            } else {
                self.reach_base(base.id, to, met)
            };
            reach.unsure |= next.unsure;
            if next.count > 0 {
                reach.count = (reach.count + next.count).min(2);
                reach.access = reach.access.min(access.max(next.access));
                reach.is_virtual |= is_virtual || next.is_virtual;
            }
        }
        met.insert(from, reach);
        reach
    }

    pub(super) fn lookup(&mut self, class: QTy, name: Symbol) -> Lookup {
        let key = (class.id, name);
        if let Some(known) = self.members.lookups.get(&key) {
            return known.clone();
        }
        self.members.lookups.insert(key, Lookup::Unknown);
        let found = match self.types.kind(class.id) {
            TyKind::Class(Owner::Script(decl), _) => self.script_lookup(class, decl, name),
            TyKind::Class(Owner::Library(k), args) => {
                let args = self.types.args(args).clone();
                let text = self.program.tokens.names.text(name);
                match self.library.member(k, &args, text, &mut self.types) {
                    Answer::Yes(member) => {
                        let is_method = matches!(member, LibraryMember::Methods(_));
                        let origin = match member {
                            LibraryMember::Field(ty) => Origin::Field(ty),
                            LibraryMember::Methods(set) => Origin::Methods(set),
                        };
                        let class = class.without_const();
                        Lookup::Found(Rc::new(Found {
                            class,
                            origin,
                            narrowed: Vec::new(),
                            is_virtual: false,
                            is_method,
                        }))
                    }
                    Answer::No => Lookup::Nothing,
                    Answer::Unknown => Lookup::Unknown,
                }
            }
            _ => Lookup::Unknown,
        };
        self.members.lookups.insert(key, found.clone());
        found
    }

    fn script_lookup(&mut self, class: QTy, decl: DeclId, name: Symbol) -> Lookup {
        let Some(decl) = self.definition(decl) else { return Lookup::Unknown };
        let Some(inner) = self.program.decl(decl).inner else { return Lookup::Unknown };
        let scope = self.program.scope_of(inner);
        let own: Vec<DeclId> =
            scope.named(name).filter(|&one| !self.program.decl(one).flags.has(Flags::FRIEND)).collect();
        if !own.is_empty() {
            let kinds = |test: fn(DeclKind) -> bool| own.iter().all(|&one| test(self.program.decl(one).kind));
            let is_method = kinds(|kind| matches!(kind, DeclKind::Function | DeclKind::Operator(_)));
            let is_value = kinds(|kind| {
                matches!(kind, DeclKind::Field | DeclKind::Variable | DeclKind::Property | DeclKind::Enumerator)
            });
            if own.iter().all(|&one| self.program.decl(one).is_type()) {
                return Lookup::Nothing;
            }
            if !is_method && !(is_value && own.len() == 1) {
                return Lookup::Unknown;
            }
            return Lookup::Found(Rc::new(Found {
                class: class.without_const(),
                origin: Origin::Script(own),
                narrowed: Vec::new(),
                is_virtual: false,
                is_method,
            }));
        }
        let unsure = scope.unsure;
        let text = self.class_text(decl);
        if unsure
            || name.as_operator().is_some() && text.borrows_operators
            || text.has_attribute && self.is_generated(name)
        {
            return Lookup::Unknown;
        }
        let Some(bases) = self.base_list(class.id) else { return Lookup::Unknown };
        self.inherited(decl, &bases, name)
    }

    fn is_generated(&self, name: Symbol) -> bool {
        let name = self.program.tokens.names.text(name);
        matches!(name, "to_bytes" | "from_bytes") || name.starts_with("__reflect_")
    }

    fn inherited(&mut self, class: DeclId, bases: &[(QTy, Access, bool)], name: Symbol) -> Lookup {
        let (mut unsure, mut all): (bool, Vec<Rc<Found>>) = (false, Vec::new());
        for &(base, access, is_virtual) in bases {
            match self.lookup(base, name) {
                Lookup::Nothing => {}
                Lookup::Unknown => unsure = true,
                Lookup::Found(found) if access == Access::Public && !is_virtual => all.push(found),
                Lookup::Found(found) => {
                    let mut narrowed = found.narrowed.clone();
                    if access != Access::Public {
                        narrowed.push(class);
                    }
                    let origin = match &found.origin {
                        Origin::Script(decls) => Origin::Script(decls.clone()),
                        Origin::Field(ty) => Origin::Field(*ty),
                        Origin::Methods(set) => Origin::Methods(set.clone()),
                    };
                    let is_virtual = is_virtual || found.is_virtual;
                    all.push(Rc::new(Found { origin, narrowed, is_virtual, ..*found }));
                }
                other => return other,
            }
        }
        match all.as_slice() {
            [] if unsure => Lookup::Unknown,
            [] => Lookup::Nothing,
            [_] if unsure && self.program.extent == Extent::Part => Lookup::Unknown,
            [one] => Lookup::Found(Rc::clone(one)),
            _ if unsure || all.iter().any(|one| one.is_virtual) || self.is_shared(&all) => Lookup::Unknown,
            [first, rest @ ..] if rest.iter().all(|one| one.is_method == first.is_method) => Lookup::Ambiguous,
            _ => Lookup::Mixed,
        }
    }

    /// Statics and enumerators reached twice through the same base are one object.
    fn is_shared(&self, all: &[Rc<Found>]) -> bool {
        let first = |found: &Found| match &found.origin {
            Origin::Script(decls) => decls.first().copied(),
            _ => None,
        };
        let decl = first(&all[0]);
        decl.is_some_and(|decl| {
            let one = self.program.decl(decl);
            one.flags.has(Flags::STATIC) || one.kind == DeclKind::Enumerator
        }) && all.iter().all(|found| first(found) == decl)
    }

    fn class_scope(&self, class: QTy) -> Option<(DeclId, ScopeId, Rc<[QTy]>)> {
        let (decl, args) = self.class_of(class)?;
        let decl = self.definition(decl)?;
        Some((decl, self.program.decl(decl).inner?, args))
    }

    fn remembered(
        &mut self,
        key: (Symbol, TyId, Option<TyId>),
        find: impl FnOnce(&mut Typer) -> Overloads,
    ) -> Overloads {
        if let Some(known) = self.members.sets.get(&key) {
            return known.clone();
        }
        let set = find(self);
        self.members.sets.insert(key, set.clone());
        set
    }

    pub fn constructors(&mut self, class: QTy) -> Overloads {
        self.remembered((Symbol::CONSTRUCTOR, class.id, None), |typer| typer.find_constructors(class))
    }

    pub(in crate::model) fn selected_constructor(
        &mut self,
        local: DeclId,
        args: List,
        open: &HashSet<DeclId>,
    ) -> Option<QTy> {
        let Known::Yes(ty) = self.declared[local.0 as usize] else { return None };
        let TyKind::Class(Owner::Script(class), types) = self.types.kind(ty.id) else { return None };
        let TypeNode::Named { path, .. } = self.program.node(self.program.decl(local).ty?) else { return None };
        let [part] = self.program.path(path) else { return None };
        let owner = self.program.decl(class);
        let set = self.members.sets.get(&(Symbol::CONSTRUCTOR, ty.id, None))?.clone();
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let sig = self.types.signature(one.signature);
        if !open.contains(&id)
            || owner.inner != Some(self.program.decl(id).scope)
            || owner.name != part.name
            || part.args?.len() != owner.templates.len()
            || self.types.args(types).iter().any(|&ty| self.number_of(ty).is_none())
            || !set.complete
            || one.templates != 0
            || self.is_open(ty)
            || sig.variadic
            || sig.params.len() != args.len()
            || !sig.params.iter().all(|&param| self.number_of(param).is_some())
        {
            return None;
        }
        let mut values = Vec::new();
        for arg in self.program.list::<ExprId>(args) {
            let value = self.values[arg.0 as usize]?;
            if value.shape != Shape::Literal || self.number_of(value.ty).is_none() {
                return None;
            }
            values.push(value);
        }
        let call = Call::constructor(&values, Init::Direct);
        let previous = self.unsatisfied;
        let selected = self.rank_call(&set, call, None).1;
        self.unsatisfied = previous;
        (selected == Some(id)).then_some(ty)
    }

    pub fn conversions(&mut self, class: QTy) -> Overloads {
        self.remembered((Symbol::CONVERSION, class.id, None), |typer| typer.find_conversions(class))
    }

    pub fn operators(&mut self, op: Op, left: QTy, right: Option<QTy>) -> Overloads {
        let key = (Symbol::operator(op), left.id, right.map(|right| right.id));
        self.remembered(key, |typer| typer.find_operators(op, left, right))
    }

    fn find_constructors(&mut self, class: QTy) -> Overloads {
        if let TyKind::Class(Owner::Library(k), args) = self.types.kind(class.id) {
            let args = self.types.args(args).clone();
            return self.library.constructors(k, &args, &mut self.types);
        }
        let Some((decl, inner, args)) = self.class_scope(class) else { return Overloads::unknown() };
        let scope = self.program.scope_of(inner);
        let (own, others): (Vec<DeclId>, Vec<DeclId>) =
            scope.named(Symbol::CONSTRUCTOR).partition(|&one| self.program.decl(one).kind == DeclKind::Constructor);
        let sure = !scope.unsure && !self.program.decl(decl).flags.has(Flags::INCOMPLETE) && others.is_empty();
        let mut set = self.candidates(&own, &args);
        set.complete &= sure;
        set
    }

    fn find_conversions(&mut self, class: QTy) -> Overloads {
        let (mut list, mut complete) = (Vec::new(), true);
        let (mut open, mut met) = (vec![class.without_const()], HashSet::default());
        while let Some(class) = open.pop() {
            if !met.insert(class.id) {
                continue;
            }
            if let TyKind::Class(Owner::Library(k), args) = self.types.kind(class.id) {
                let args = self.types.args(args).clone();
                match self.library.member(k, &args, "<conversion>", &mut self.types) {
                    Answer::Yes(LibraryMember::Methods(set)) => {
                        list.extend_from_slice(&set.list);
                        complete &= set.complete;
                    }
                    Answer::No => {}
                    _ => complete = false,
                }
                continue;
            }
            let Some((decl, inner, args)) = self.class_scope(class) else {
                complete = false;
                continue;
            };
            complete &= !self.class_text(decl).borrows_operators;
            let scope = self.program.scope_of(inner);
            complete &= !scope.unsure;
            let own: Vec<DeclId> = scope
                .named(Symbol::CONVERSION)
                .filter(|&one| self.program.decl(one).kind == DeclKind::Conversion)
                .collect();
            let set = self.candidates(&own, &args);
            list.extend_from_slice(&set.list);
            complete &= set.complete;
            match self.base_list(class.id) {
                Some(bases) => open.extend(bases.iter().map(|&(base, ..)| base)),
                None => complete = false,
            }
        }
        Overloads { list: list.into(), complete }
    }

    fn find_operators(&mut self, op: Op, left: QTy, right: Option<QTy>) -> Overloads {
        let vague = |typer: &Typer, ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Unknown | TyKind::Parameter(_));
        if vague(self, left) {
            return Overloads::unknown();
        }
        let name = Symbol::operator(op);
        let (mut parts, mut complete) = (Vec::new(), !right.is_some_and(|right| vague(self, right)));
        if matches!(self.types.kind(left.id), TyKind::Class(..)) {
            match self.lookup(left, name) {
                Lookup::Nothing => {}
                Lookup::Found(found) => {
                    parts.push(self.methods_of(&found));
                }
                _ => complete = false,
            }
        }
        if !matches!(op, Op::Arrow | Op::Index | Op::Call | Op::Assign) {
            complete &= self.free_operators(name, &[Some(left), right], &mut parts);
        }
        complete &= parts.iter().all(|part| part.complete);
        parts.retain(|part| !part.list.is_empty());
        let list = match &parts[..] {
            [one] => Rc::clone(&one.list),
            _ => parts.iter().flat_map(|part| part.list.iter().copied()).collect(),
        };
        Overloads { list, complete }
    }

    pub(super) fn methods_of(&mut self, found: &Found) -> Overloads {
        match &found.origin {
            Origin::Script(decls) => {
                let args = self.class_of(found.class).map(|(_, args)| args);
                self.candidates(decls, args.as_deref().unwrap_or(&[]))
            }
            Origin::Methods(set) => set.clone(),
            Origin::Field(_) => Overloads::unknown(),
        }
    }

    fn free_operators(&mut self, name: Symbol, operands: &[Option<QTy>], parts: &mut Vec<Overloads>) -> bool {
        let mut complete = true;
        let (mut spaces, mut from_library) = (HashSet::default(), false);
        let mut open: Vec<TyId> = operands.iter().flatten().map(|ty| ty.id).collect();
        let mut met = HashSet::default();
        while let Some(ty) = open.pop() {
            if !met.insert(ty) {
                continue;
            }
            match self.types.kind(ty) {
                TyKind::Class(Owner::Script(decl), _) | TyKind::Enum(Owner::Script(decl)) => {
                    let mut scope = Some(self.program.decl(decl).scope);
                    while let Some(at) = scope.filter(|&at| spaces.insert(at)) {
                        scope = self.program.scope_of(at).parent;
                    }
                    spaces.extend(self.definition(decl).and_then(|decl| self.program.decl(decl).inner));
                    match self.base_list(ty) {
                        Some(bases) => open.extend(bases.iter().map(|(base, ..)| base.id)),
                        None => complete &= matches!(self.types.kind(ty), TyKind::Enum(_)),
                    }
                }
                TyKind::Class(Owner::Library(_), _) | TyKind::Enum(Owner::Library(_)) => from_library = true,
                TyKind::Unknown => complete = false,
                _ => {}
            }
        }
        if spaces.is_empty() && !from_library {
            return complete;
        }
        let near: Vec<DeclId> = self.free_operator_decls(name).to_vec();
        let (near, far): (Vec<DeclId>, Vec<DeclId>) = near.into_iter().partition(|&decl| {
            let scope = self.program.decl(decl).scope;
            self.program.scope_of(scope).kind == ScopeKind::File || spaces.contains(&scope)
        });
        parts.push(self.functions(&near));
        complete &= self.program.extent != Extent::Part && far.is_empty();
        if from_library {
            let text = self.program.tokens.names.text(name);
            for full in [format!("std::{text}"), text.to_string()] {
                if let Some(LibraryName::Function(k)) = self.library.find(&full) {
                    parts.push(self.library.functions(k, &mut self.types));
                }
            }
        }
        complete
    }

    pub(super) fn far_operator_decls(&mut self, name: Symbol) -> Rc<[DeclId]> {
        if let Some(known) = self.members.far_operators.get(&name) {
            return Rc::clone(known);
        }
        let all = self.free_operator_decls(name).to_vec();
        let is_far = |decl: &DeclId| self.program.scope_of(self.program.decl(*decl).scope).kind != ScopeKind::File;
        let far: Rc<[DeclId]> = all.into_iter().filter(is_far).collect();
        self.members.far_operators.insert(name, Rc::clone(&far));
        far
    }

    pub(super) fn written_operators(&mut self, op: Op) -> usize {
        let tokens = &self.program.tokens;
        let counts = self.members.written_operators.get_or_insert_with(|| {
            let mut counts = HashMap::default();
            for k in 0..tokens.len() {
                if tokens.name(k) == Some(Symbol::OPERATOR) {
                    if let Some((op, _)) = tokens.operator(k + 1) {
                        *counts.entry(op).or_default() += 1;
                    }
                }
            }
            counts
        });
        counts.get(&op).copied().unwrap_or(0)
    }

    pub(super) fn free_operator_decls(&mut self, name: Symbol) -> &[DeclId] {
        let program = &self.program;
        let all = self.members.operators.get_or_insert_with(|| {
            let mut all: HashMap<Symbol, Vec<DeclId>> = HashMap::default();
            for (k, decl) in program.decls.iter().enumerate() {
                if decl.name.as_operator().is_some() && program.scope_of(decl.scope).kind != ScopeKind::Class {
                    all.entry(decl.name).or_default().push(DeclId(k as u32));
                }
            }
            all
        });
        all.get(&name).map_or(&[], Vec::as_slice)
    }

    #[cfg(test)]
    pub fn set_bases(&mut self, class: QTy, bases: &[(QTy, Access, bool)]) {
        self.members.bases.insert(class.id, Some(bases.into()));
    }
}

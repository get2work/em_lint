use std::rc::Rc;

use super::ARGUMENT_DEPENDENT;
use crate::base::HashSet;
use crate::model::library::{Library, LibraryName, TypeForm};
use crate::model::program::{
    Decl, DeclId, DeclKind, Extent, Flags, Found, Overloads, Program, Scope, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, Path, TypeNode, TypeNodeId};
use crate::model::types::{Number, TyKind, Types};
use crate::model::words::{Op, Symbol};

const DEPTH: u32 = 12;
const LINEAR: usize = 16;
/// `struct A : A, A, A { }` leads back to itself on every path.
const STEPS: u32 = 400;
const LIBRARY_SPACES: &[&str] =
    &["std", "vk", "render", "kernel", "std::filesystem", "std::numbers", "std::this_thread"];
const LIBRARY_ENUMS: &[&str] = &[
    "keybind_mode",
    "thread_priority",
    "toast_kind",
    "ui_callback",
    "ui_color",
    "ui_edge",
    "ui_hook",
    "ui_layout",
    "widget_attr",
    "zydis_branch_type",
    "zydis_branch_width",
    "zydis_machine_mode",
];

/// Every namespace a `using namespace` opens, behind the namespace it seems to stand in.
#[derive(Default)]
struct Levels {
    list: Vec<(ScopeId, ScopeId)>,
    met: HashSet<(ScopeId, ScopeId)>,
}

#[derive(Default)]
struct Hits {
    functions: Vec<DeclId>,
    largest: Option<DeclId>,
    met: HashSet<DeclId>,
    value: Option<DeclId>,
    ty: Option<DeclId>,
    library: Option<LibraryName>,
    later: bool,
    unclear: bool,
    rivals: bool,
}

/// Which opened namespace can declare a name.
#[derive(Clone, Copy)]
enum Holder {
    None,
    One(ScopeId),
    Any,
}

#[derive(Clone, Copy)]
enum Inside {
    Script(ScopeId),
    Library(LibraryName),
    Nothing,
    Unknown,
}

#[derive(Clone, Copy)]
struct Search<'p> {
    program: &'p Program,
    library: &'p Library,
    at: u32,
    all: bool,
    scopes_only: bool,
    templates_only: bool,
    depth: u32,
}

impl Hits {
    fn is_empty(&self) -> bool {
        self.functions.is_empty()
            && self.value.is_none()
            && self.ty.is_none()
            && self.library.is_none()
            && !self.unclear
    }

    fn equals(&self, other: &Hits) -> bool {
        (&self.functions, self.value, self.ty) == (&other.functions, other.value, other.ty)
    }

    fn is_new_function(&mut self, id: DeclId) -> bool {
        if self.largest.is_none_or(|largest| largest.0 < id.0) {
            self.largest = Some(id);
            return true;
        }
        if self.functions.len() < LINEAR {
            return !self.functions.contains(&id);
        }
        if self.met.len() < self.functions.len() {
            self.met.extend(self.functions.iter().copied());
        }
        self.met.insert(id)
    }

    fn add(&mut self, program: &Program, id: DeclId) {
        let decl = program.decl(id);
        match decl.kind {
            DeclKind::Unsure => self.unclear = true,
            DeclKind::Function | DeclKind::Constructor | DeclKind::Conversion | DeclKind::Operator(_) => {
                if self.is_new_function(id) {
                    self.functions.push(id);
                }
            }
            DeclKind::Class | DeclKind::Enum | DeclKind::Alias | DeclKind::Delegate => {
                self.unclear |= !merge(program, &mut self.ty, id);
            }
            DeclKind::Variable if decl.arguments.is_some() => {}
            _ => {
                let variable = |id: DeclId| {
                    let decl = program.decl(id);
                    let scope = program.scope_of(decl.scope);
                    let named = scope.owner.is_some_and(|owner| program.decl(owner).name != Symbol::NONE);
                    decl.kind == DeclKind::Variable && scope.kind == ScopeKind::Namespace && named
                };
                let rival = self.value.is_some_and(|old| {
                    variable(old) && variable(id) && program.decl(old).scope != program.decl(id).scope
                });
                self.rivals |= rival;
                self.unclear |= !merge(program, &mut self.value, id)
            }
        }
    }

    fn found(self) -> Found {
        let several = self.value.is_some() && !self.functions.is_empty();
        let own = self.value.is_some() || self.ty.is_some() || !self.functions.is_empty();
        if self.unclear || several || own && self.library.is_some() {
            return Found::Unknown;
        }
        match (self.value.or(if self.functions.is_empty() { self.ty } else { None }), self.library) {
            (Some(decl), _) => Found::Decl(decl),
            (None, Some(name)) => Found::Library(name),
            (None, None) if self.functions.is_empty() => Found::Nothing,
            (None, None) => Found::Functions(self.functions),
        }
    }
}

fn merge(program: &Program, slot: &mut Option<DeclId>, new: DeclId) -> bool {
    let Some(old) = *slot else {
        *slot = Some(new);
        return true;
    };
    let (a, b) = (program.decl(old), program.decl(new));
    let same = old == new
        || a.scope == b.scope
            && a.kind == b.kind
            && match a.kind {
                DeclKind::Variable => a.flags.has(Flags::EXTERN) || b.flags.has(Flags::EXTERN),
                DeclKind::Alias | DeclKind::NamespaceAlias | DeclKind::Delegate | DeclKind::Import => true,
                _ => false,
            };
    if same && a.flags.has(Flags::EXTERN) {
        *slot = Some(new);
    }
    same
}

impl<'p> Search<'p> {
    fn deeper(self) -> Option<Search<'p>> {
        let steps = self.program.search_steps.get();
        self.program.search_steps.set(steps + 1);
        (self.depth < DEPTH && steps < STEPS).then_some(Search { depth: self.depth + 1, ..self })
    }

    fn is_merged(self, scope: ScopeId) -> bool {
        self.program.is_merged(scope)
    }

    fn holder(self, name: Symbol) -> Holder {
        match self.program.holders.get(&name).map_or(&[][..], Vec::as_slice) {
            _ if self.program.has_open_space => Holder::Any,
            [] => Holder::None,
            &[one] if !self.is_merged(one) => Holder::One(one),
            _ => Holder::Any,
        }
    }

    fn opens_space(self, scope: ScopeId, space: ScopeId) -> bool {
        let (mut left, mut met) = (vec![space], HashSet::default());
        while let Some(one) = left.pop() {
            for &(opener, at) in &self.program.scope_of(one).opened_by {
                if at == ARGUMENT_DEPENDENT || at >= self.at {
                    continue;
                }
                if opener == scope {
                    return true;
                }
                if !self.is_merged(opener) && met.insert(opener) {
                    left.push(opener);
                }
            }
        }
        false
    }

    fn own(self, scope: ScopeId, name: Symbol, hits: &mut Hits) {
        self.named_in(scope, name, hits);
        if self.program.scope_of(scope).merges {
            match self.program.holders.get(&name).map_or(&[][..], Vec::as_slice) {
                [] => {}
                &[one] if one == scope => {}
                &[one] => {
                    if self.merges_into(scope, one) {
                        self.named_in(one, name, hits);
                    }
                }
                _ => {
                    for inner in self.merged(scope).into_iter().skip(1) {
                        self.named_in(inner, name, hits);
                    }
                }
            }
        }
    }

    fn is_open(self, at: u32) -> bool {
        (self.all || at < self.at) && at != ARGUMENT_DEPENDENT
    }

    fn merges_into(self, scope: ScopeId, inner: ScopeId) -> bool {
        let (mut left, mut met) = (vec![inner], HashSet::default());
        if !self.is_merged(inner) {
            return false;
        }
        while let Some(one) = left.pop() {
            for &(opener, at) in &self.program.scope_of(one).opened_by {
                if !self.is_open(at) {
                    continue;
                }
                if opener == scope {
                    return true;
                }
                if self.is_merged(opener) && met.insert(opener) {
                    left.push(opener);
                }
            }
        }
        false
    }

    /// `scope` itself, then every inline and unnamed namespace that is open in it, each of them once.
    fn merged(self, scope: ScopeId) -> Vec<ScopeId> {
        let (mut list, mut met) = (vec![scope], HashSet::default());
        met.insert(scope);
        let mut k = 0;
        while k < list.len() {
            for &(inner, at) in &self.program.scope_of(list[k]).opened {
                if self.is_open(at) && self.is_merged(inner) && met.insert(inner) {
                    list.push(inner);
                }
            }
            k += 1;
        }
        list
    }

    fn overloads(self, scope: ScopeId, name: Symbol) -> Option<Overloads> {
        let all = self.program.scope_of(scope).many(name);
        if all.len() < LINEAR {
            return None;
        }
        let mut known = self.program.overloads.borrow_mut();
        let known = known.entry((scope, name)).or_default();
        if known.count != all.len() {
            let is_visible = |id: &DeclId| {
                let decl = self.program.decl(*id);
                decl.name != Symbol::NONE && !decl.flags.has(Flags::SPECIALIZED)
            };
            let list: Rc<[DeclId]> = all.iter().copied().filter(is_visible).collect();
            let at = |id: DeclId| self.program.decl(id).at;
            let in_order = list.windows(2).all(|pair| at(pair[0]) <= at(pair[1]) && pair[0].0 < pair[1].0);
            let are_functions = list.iter().all(|&id| self.program.decl(id).kind == DeclKind::Function);
            *known = Overloads { count: all.len(), list, only_functions: in_order && are_functions };
        }
        Some(known.clone())
    }

    fn named_in(self, scope: ScopeId, name: Symbol, hits: &mut Hits) {
        let here = self.program.scope_of(scope);
        let is_space = matches!(here.kind, ScopeKind::File | ScopeKind::Namespace);
        if let Some(known) = is_space.then(|| self.overloads(scope, name)).flatten() {
            let list = known.list;
            if known.only_functions && hits.functions.is_empty() {
                let count = list.partition_point(|&id| self.all || self.program.decl(id).at < self.at);
                hits.later |= count < list.len();
                if !self.scopes_only && count > 0 {
                    hits.functions = list[..count].to_vec();
                    hits.largest = Some(list[count - 1]);
                }
            } else {
                list.iter().for_each(|&id| self.add_named(here, id, name, hits));
            }
            return;
        }
        for id in here.named(name) {
            self.add_named(here, id, name, hits);
        }
    }

    fn add_named(self, here: &Scope, id: DeclId, name: Symbol, hits: &mut Hits) {
        let decl = self.program.decl(id);
        let placed = match here.kind {
            ScopeKind::Class | ScopeKind::Enum | ScopeKind::Function => true,
            ScopeKind::Block => decl.at < self.at,
            ScopeKind::File | ScopeKind::Namespace => self.all || decl.at < self.at,
        };
        let hidden = decl.name == Symbol::NONE
            || decl.flags.has(Flags::SPECIALIZED)
            || here.kind == ScopeKind::Class && decl.flags.has(Flags::FRIEND)
            || self.scopes_only && !self.opens(decl);
        if !placed || hidden {
            hits.later |= !placed && !hidden && matches!(here.kind, ScopeKind::File | ScopeKind::Namespace);
            return;
        }
        if decl.kind == DeclKind::Using {
            self.used(decl, name, hits);
        } else {
            hits.add(self.program, id);
        }
    }

    fn opens(self, decl: &Decl) -> bool {
        decl.is_type() && !(self.templates_only && decl.templates.is_empty())
            || matches!(
                decl.kind,
                DeclKind::Namespace | DeclKind::NamespaceAlias | DeclKind::Import | DeclKind::Using | DeclKind::Unsure
            )
    }

    fn used(self, decl: &Decl, name: Symbol, hits: &mut Hits) {
        if let Some(inner) = decl.inner {
            if self.scopes_only {
                return;
            }
            for id in self.program.scope_of(inner).named(name) {
                hits.add(self.program, id);
            }
            return;
        }
        let path = decl.ty.map(|ty| self.program.node(ty));
        let (Some(TypeNode::Named { path, scope }), Some(next)) = (path, self.deeper()) else {
            hits.unclear = true;
            return;
        };
        match (Search { at: decl.at, all: false, ..next }).path(path, scope) {
            Found::Decl(id) => {
                if !self.scopes_only || self.opens(self.program.decl(id)) {
                    hits.add(self.program, id);
                }
            }
            Found::Functions(list) if !self.scopes_only => {
                list.into_iter().for_each(|id| hits.add(self.program, id));
            }
            Found::Library(found) => {
                hits.unclear |= hits.library.is_some_and(|old| old != found);
                hits.library = Some(found);
            }
            _ => hits.unclear = true,
        }
    }

    fn path(self, path: Path, scope: ScopeId) -> Found {
        let names: Vec<Symbol> = self.program.path(path).iter().map(|part| part.name).collect();
        self.lookup(&names, path.global, scope)
    }

    fn library_prefix(self, scope: ScopeId) -> Option<LibraryName> {
        let here = self.program.scope_of(scope);
        let owner = here.owner.filter(|_| here.kind == ScopeKind::Namespace)?;
        let first = self.program.tokens.names.text(self.program.decl(owner).name);
        let found = match here.parent {
            None | Some(Program::FILE) => self.library.find(first),
            _ => self.library.find(&self.program.full_name(owner)),
        };
        found.filter(|name| matches!(name, LibraryName::Namespace(_)))
    }

    fn in_library(self, owner: LibraryName, name: Symbol) -> Found {
        let prefix = match owner {
            LibraryName::Type(k) => self.library.type_name(k),
            _ => match LIBRARY_SPACES.iter().find(|space| self.library.find(space) == Some(owner)) {
                Some(space) => space,
                None => return Found::Unknown,
            },
        };
        let name = self.program.tokens.names.text(name);
        let mut full = String::with_capacity(prefix.len() + name.len() + 2);
        full.push_str(prefix);
        full.push_str("::");
        full.push_str(name);
        match self.library.find(&full) {
            Some(found) => Found::Library(found),
            None if self.library.is_complete(owner) && !self.is_library_class(owner) => Found::Nothing,
            None => Found::Unknown,
        }
    }

    fn calls_outer_function(self, name: Symbol, library: LibraryName) -> bool {
        let tokens = &self.program.tokens;
        let k = tokens.at_offset(self.at);
        if tokens.get(k).at != self.at || tokens.name(k) != Some(name) || !tokens.is(k + 1, Op::OpenParen) {
            return false;
        }
        match library {
            LibraryName::Enumerator(..) => true,
            LibraryName::Constant(_) => {
                let mut types = Types::default();
                let ty = self.library.constant(library, &mut types);
                matches!(types.kind(ty.id), TyKind::Number(_))
            }
            _ => false,
        }
    }

    fn beside_library(self, name: Symbol, library: LibraryName, hits: Hits, doubtful: bool) -> Found {
        let clear = !doubtful && hits.ty.is_none();
        let found = hits.found();
        let id = match found {
            Found::Library(other) if clear && other == library => return found,
            Found::Functions(_) if clear && self.calls_outer_function(name, library) => return found,
            Found::Decl(id) => id,
            _ => return Found::Unknown,
        };
        let decl = self.program.decl(id);
        let is_value = !self.opens(decl) && decl.kind != DeclKind::Enumerator && decl.templates.is_empty();
        if is_value || matches!(library, LibraryName::Type(_)) {
            Found::Unknown
        } else {
            found
        }
    }

    fn library_name(self, space: ScopeId, name: Symbol) -> Option<LibraryName> {
        if self.program.scope_of(space).kind != ScopeKind::Namespace {
            return None;
        }
        let known = self.program.library_names.borrow().get(&(space, name)).copied();
        known.unwrap_or_else(|| {
            let found = match self.library_prefix(space).map(|prefix| self.in_library(prefix, name)) {
                Some(Found::Library(found)) => Some(found),
                _ => None,
            };
            self.program.library_names.borrow_mut().insert((space, name), found);
            found
        })
    }

    fn is_library_class(self, name: LibraryName) -> bool {
        matches!(name, LibraryName::Type(k) if !matches!(self.library.form(k), TypeForm::Enum { .. }))
    }

    fn class(self, scope: ScopeId, name: Symbol, hits: &mut Hits) {
        self.own(scope, name, hits);
        if !hits.is_empty() {
            return;
        }
        let Some(owner) = self.program.scope_of(scope).owner else { return };
        let class = self.program.decl(owner);
        if class.name == name {
            hits.add(self.program, owner);
            return;
        }
        if class.flags.has(Flags::INCOMPLETE) || self.program.scope_of(scope).unsure {
            hits.unclear = true;
            return;
        }
        for base in self.program.bases_of(owner) {
            if self.library_base(base.ty).is_some_and(|k| self.library.lacks(k, self.program.tokens.names.text(name))) {
                continue;
            }
            let base = self.class_of(base.ty).filter(|&base| !self.program.is_specialised(base));
            let (Some(next), Some(inner)) = (self.deeper(), base.and_then(|base| self.program.decl(base).inner)) else {
                hits.unclear = true;
                continue;
            };
            let mut more = Hits::default();
            next.class(inner, name, &mut more);
            if hits.is_empty() {
                *hits = more;
            } else if !more.is_empty() {
                hits.unclear |= !hits.equals(&more);
            }
        }
    }

    fn library_base(self, ty: TypeNodeId) -> Option<u16> {
        let next = self.deeper()?;
        let TypeNode::Named { path, scope } = self.program.node(ty) else { return None };
        let at = self.program.path(path).first()?.at;
        match (Search { at, all: false, scopes_only: true, templates_only: false, ..next }).path(path, scope) {
            Found::Library(LibraryName::Type(k)) => Some(k),
            _ => None,
        }
    }

    fn class_of(self, ty: TypeNodeId) -> Option<DeclId> {
        let next = self.deeper()?;
        let TypeNode::Named { path, scope } = self.program.node(ty) else { return None };
        let at = self.program.path(path).first()?.at;
        let Found::Decl(id) =
            (Search { at, all: false, scopes_only: true, templates_only: false, ..next }).path(path, scope)
        else {
            return None;
        };
        match self.program.decl(id) {
            Decl { kind: DeclKind::Class, .. } => Some(id),
            Decl { kind: DeclKind::Alias, ty: Some(ty), .. } => next.class_of(*ty),
            _ => None,
        }
    }

    fn opened_in(self, scope: ScopeId, from: ScopeId, levels: &mut Levels) {
        for &(space, at) in &self.program.scope_of(scope).opened {
            if at == ARGUMENT_DEPENDENT || at >= self.at || self.is_merged(space) {
                continue;
            }
            let level = self.program.common_space(from, space);
            if levels.met.insert((level, space)) {
                levels.list.push((level, space));
                self.opened_in(space, from, levels);
            }
        }
    }

    /// Whether `name` is a variable of two namespaces that are both open at this place.
    fn rivals(self, name: Symbol, from: ScopeId) -> bool {
        if !matches!(self.holder(name), Holder::Any) {
            return false;
        }
        let (mut levels, mut next) = (Levels::default(), Some(from));
        while let Some(scope) = next {
            let here = self.program.scope_of(scope);
            next = here.parent;
            let mut hits = Hits::default();
            if here.kind == ScopeKind::Class {
                self.class(scope, name, &mut hits);
            } else {
                self.own(scope, name, &mut hits);
            }
            self.opened_in(scope, scope, &mut levels);
            for &(level, space) in &levels.list {
                if level == scope {
                    self.opened_space(space, name, &mut hits);
                }
            }
            if !hits.is_empty() {
                return hits.rivals && hits.library.is_none() && hits.functions.is_empty() && hits.ty.is_none();
            }
            if here.unsure {
                return false;
            }
        }
        false
    }

    fn plain(self, name: Symbol, from: ScopeId) -> Found {
        let (mut doubtful, holder) = (false, self.holder(name));
        let mut library = None;
        for all in [false, true] {
            let search = Search { all, ..self };
            let (mut levels, mut reached) = (Levels::default(), Vec::new());
            let mut later = false;
            let mut next = Some(from);
            while let Some(scope) = next {
                let here = self.program.scope_of(scope);
                next = here.parent;
                if all && !matches!(here.kind, ScopeKind::File | ScopeKind::Namespace) {
                    continue;
                }
                let is_near = here.opened.is_empty() && levels.list.is_empty() && reached.is_empty();
                if is_near && here.kind != ScopeKind::Class {
                    let mut own = here.named(name);
                    let first = own.next();
                    match first.map(|id| (id, self.program.decl(id))) {
                        None => {
                            library = library.or_else(|| self.library_name(scope, name));
                            doubtful |= here.unsure;
                            continue;
                        }
                        Some((id, Decl { kind: DeclKind::Variable | DeclKind::Parameter, at, .. }))
                            if own.next().is_none() && *at < self.at && !self.scopes_only && library.is_none() =>
                        {
                            return Found::Decl(id);
                        }
                        Some(_)
                            if here.named(name).take(LINEAR).any(|id| {
                                let decl = self.program.decl(id);
                                decl.kind == DeclKind::Unsure && decl.name != Symbol::NONE && decl.at < self.at
                            }) =>
                        {
                            return Found::Unknown;
                        }
                        Some((_, one)) if here.kind == ScopeKind::Block && !self.scopes_only => {
                            let is_one = |decl: &Decl| {
                                decl.kind == DeclKind::Variable && decl.at < self.at && !decl.flags.has(Flags::EXTERN)
                            };
                            let mut both = here.named(name).take(2).map(|id| self.program.decl(id));
                            if is_one(one) && both.all(is_one) {
                                return Found::Unknown;
                            }
                        }
                        _ => {}
                    }
                }
                let mut hits = Hits::default();
                if here.kind == ScopeKind::Class {
                    search.class(scope, name, &mut hits);
                } else {
                    search.own(scope, name, &mut hits);
                }
                match holder {
                    Holder::Any if !here.opened.is_empty() => search.opened_in(scope, scope, &mut levels),
                    Holder::One(space) => {
                        if !here.opened.is_empty() && search.opens_space(scope, space) {
                            reached.push(self.program.common_space(scope, space));
                        }
                        if reached.contains(&scope) {
                            search.own(space, name, &mut hits);
                        }
                    }
                    _ => {}
                }
                for &(level, space) in &levels.list {
                    if level == scope {
                        search.opened_space(space, name, &mut hits);
                    }
                }
                later |= hits.later;
                if !hits.is_empty() {
                    return match library {
                        Some(library) => self.beside_library(name, library, hits, doubtful || here.unsure || later),
                        None => hits.found(),
                    };
                }
                library = library.or_else(|| self.library_name(scope, name));
                doubtful |= here.unsure;
            }
        }
        if let Some(library) = library {
            return if doubtful { Found::Unknown } else { Found::Library(library) };
        }
        let known = self.program.outside.borrow().get(&name).cloned();
        let outside = known.unwrap_or_else(|| {
            let text = self.program.tokens.names.text(name);
            let found = self.library.find(text).map(Found::Library).or_else(|| self.bare_enumerator(text));
            self.program.outside.borrow_mut().insert(name, found.clone());
            found
        });
        if let Some(found) = outside {
            if found == Found::Unknown
                && !doubtful
                && self.program.extent == Extent::Whole
                && matches!(self.program.scope_of(from).kind, ScopeKind::Block | ScopeKind::Class)
                && self.library.scoped_enumerator(self.program.tokens.names.text(name))
            {
                return Found::Nothing;
            }
            return found;
        }
        if doubtful {
            Found::Unknown
        } else {
            Found::Nothing
        }
    }

    fn bare_enumerator(self, name: &str) -> Option<Found> {
        LIBRARY_ENUMS.iter().find_map(|owner| {
            let Some(LibraryName::Type(k)) = self.library.find(owner) else { return None };
            let found = self.library.find(&format!("{owner}::{name}"))?;
            match self.library.form(k) {
                TypeForm::Enum { scoped: Some(true) } => None,
                TypeForm::Enum { scoped: Some(false) } => Some(Found::Library(found)),
                _ => Some(Found::Unknown),
            }
        })
    }

    fn opened_space(self, space: ScopeId, name: Symbol, hits: &mut Hits) {
        self.own(space, name, hits);
        hits.unclear |= hits.is_empty() && self.program.scope_of(space).unsure;
        if let Some(found) = self.library_name(space, name) {
            hits.unclear |= hits.library.is_some_and(|old| old != found);
            hits.library = Some(found);
        }
    }

    fn within(self, scope: ScopeId, name: Symbol) -> Found {
        let here = self.program.scope_of(scope);
        let mut hits = Hits::default();
        if here.kind == ScopeKind::Class {
            self.class(scope, name, &mut hits);
            return hits.found();
        }
        for all in [false, true] {
            let search = Search { all, ..self };
            search.own(scope, name, &mut hits);
            if hits.is_empty() && !all && !matches!(self.holder(name), Holder::None) {
                let mut levels = Levels::default();
                for place in (Search { all: true, ..self }).merged(scope) {
                    search.opened_in(place, place, &mut levels);
                }
                for (_, space) in levels.list {
                    search.opened_space(space, name, &mut hits);
                }
            }
            if !hits.is_empty() {
                return hits.found();
            }
        }
        let library = match self.library_prefix(scope) {
            Some(prefix) => self.in_library(prefix, name),
            None if scope == Program::FILE => match self.library.find(self.program.tokens.names.text(name)) {
                Some(found) => Found::Library(found),
                None => Found::Nothing,
            },
            None => Found::Nothing,
        };
        let open = here.unsure || here.owner.is_some_and(|owner| self.program.decl(owner).flags.has(Flags::INCOMPLETE));
        if open && library == Found::Nothing {
            Found::Unknown
        } else {
            library
        }
    }

    fn inside(self, found: Found) -> Inside {
        let decl = match found {
            Found::Decl(id) => self.program.decl(id),
            Found::Library(name @ (LibraryName::Namespace(_) | LibraryName::Type(_))) => return Inside::Library(name),
            Found::Nothing => return Inside::Nothing,
            _ => return Inside::Unknown,
        };
        match (decl.kind, decl.inner, decl.ty) {
            (DeclKind::Namespace | DeclKind::Enum | DeclKind::Class, Some(scope), _) => Inside::Script(scope),
            (DeclKind::Alias | DeclKind::NamespaceAlias, _, Some(ty)) => {
                let (TypeNode::Named { path, scope }, Some(next)) = (self.program.node(ty), self.deeper()) else {
                    return Inside::Unknown;
                };
                let next = Search { at: decl.at, all: false, scopes_only: true, templates_only: false, ..next };
                match next.inside(next.path(path, scope)) {
                    Inside::Nothing => Inside::Unknown,
                    known => known,
                }
            }
            _ => Inside::Unknown,
        }
    }

    fn lookup(self, path: &[Symbol], global: bool, from: ScopeId) -> Found {
        let Some((&last, front)) = path.split_last() else { return Found::Unknown };
        let Some((&first, middle)) = front.split_first() else {
            return if global { self.within(Program::FILE, last) } else { self.plain(last, from) };
        };
        let outer = Search { scopes_only: true, templates_only: false, ..self };
        let mut found = if global { outer.within(Program::FILE, first) } else { outer.plain(first, from) };
        for &name in middle {
            found = match outer.inside(found) {
                Inside::Script(scope) => outer.within(scope, name),
                Inside::Library(owner) => self.in_library(owner, name),
                Inside::Nothing => return Found::Nothing,
                Inside::Unknown => return Found::Unknown,
            };
        }
        match outer.inside(found) {
            Inside::Script(scope) => self.within(scope, last),
            Inside::Library(owner) => self.in_library(owner, last),
            Inside::Nothing => Found::Nothing,
            Inside::Unknown => Found::Unknown,
        }
    }
}

impl Program {
    pub fn find(&self, path: &[Symbol], global: bool, from: ScopeId, at: u32, library: &Library) -> Found {
        self.search_steps.set(0);
        let search =
            Search { program: self, library, at, all: false, scopes_only: false, templates_only: false, depth: 0 };
        search.lookup(path, global, from)
    }

    /// `List<int64> all;` takes the class template `List`, even if a method or a variable of that name is nearer.
    fn hidden_template(
        &self,
        found: &Found,
        path: &[Symbol],
        global: bool,
        from: ScopeId,
        at: u32,
        library: &Library,
    ) -> Option<Found> {
        const HIDE: [DeclKind; 5] =
            [DeclKind::Variable, DeclKind::Field, DeclKind::Parameter, DeclKind::Binding, DeclKind::Enumerator];
        let hiding = match found {
            Found::Decl(id) if HIDE.contains(&self.decl(*id).kind) && self.decl(*id).templates.is_empty() => *id,
            Found::Functions(list) if list.iter().all(|&id| !self.is_free_template(id)) => *list.first()?,
            _ => return None,
        };
        self.search_steps.set(0);
        let search =
            Search { program: self, library, at, all: false, scopes_only: true, templates_only: true, depth: 0 };
        let template = search.lookup(path, global, from);
        if (global || path.len() > 1) && !self.stands_beside(hiding, &template, path.len() > 1, search) {
            return None;
        }
        match template {
            Found::Decl(id) if self.decl(id).is_type() && !self.decl(id).templates.is_empty() => Some(template),
            Found::Library(LibraryName::Type(k)) if library.parameter_count(k).1 != Some(0) => Some(template),
            _ => None,
        }
    }

    /// Behind `M::` a value hides what `using namespace` or a base class brings in; an enumerator of a namespace does not.
    fn stands_beside(&self, value: DeclId, template: &Found, named: bool, search: Search) -> bool {
        let decl = self.decl(value);
        let is_enumerator = decl.kind == DeclKind::Enumerator;
        let scope = if is_enumerator { self.scope_of(decl.scope).parent.unwrap_or(decl.scope) } else { decl.scope };
        let same = match template {
            Found::Decl(id) => self.decl(*id).scope == scope,
            Found::Library(_) => search.library_prefix(scope).is_some(),
            _ => false,
        };
        same || named && is_enumerator && self.scope_of(scope).kind == ScopeKind::Namespace
    }

    fn is_free_template(&self, id: DeclId) -> bool {
        let decl = self.decl(id);
        !decl.templates.is_empty() && self.scope_of(decl.scope).kind != ScopeKind::Class
    }

    fn has_template(&self, found: &Found) -> bool {
        matches!(found, Found::Functions(list) if list.iter().any(|&id| !self.decl(id).templates.is_empty()))
    }

    pub fn found(&self, expr: ExprId, library: &Library) -> Found {
        match self.expr_kind(expr) {
            ExprKind::Name { path, scope } => match self.find_path(path, scope, library) {
                Found::Functions(list) if self.can_grow(&list) => Found::Unknown,
                found => found,
            },
            _ => Found::Unknown,
        }
    }

    /// The file that includes this one can declare more functions of the same name.
    fn can_grow(&self, list: &[DeclId]) -> bool {
        let is_free =
            |id: &DeclId| matches!(self.scope_of(self.decl(*id).scope).kind, ScopeKind::File | ScopeKind::Namespace);
        self.extent == Extent::Part && list.iter().any(is_free)
    }

    pub fn find_path(&self, path: Path, from: ScopeId, library: &Library) -> Found {
        self.lookup_path(path, from, library, false)
    }

    pub(crate) fn find_type_path(&self, path: Path, from: ScopeId, library: &Library) -> Found {
        self.lookup_path(path, from, library, true)
    }

    fn lookup_path(&self, path: Path, from: ScopeId, library: &Library, as_type: bool) -> Found {
        let parts = self.path(path);
        let at = parts.first().map_or(0, |part| part.at);
        let names: Vec<Symbol> = parts.iter().map(|part| part.name).collect();
        let found = self.find(&names, path.global, from, at, library);
        let listed = parts.last().is_some_and(|part| part.args.is_some());
        let may_hide = listed && (as_type || !self.has_template(&found));
        let template = may_hide.then(|| self.hidden_template(&found, &names, path.global, from, at, library)).flatten();
        template.unwrap_or(found)
    }

    /// `list`: template arguments follow the name.
    pub fn is_type_name(
        &self,
        path: &[Symbol],
        global: bool,
        list: bool,
        from: ScopeId,
        library: &Library,
    ) -> Option<bool> {
        if let [name] = path {
            if name.is_reserved() {
                let text = self.tokens.names.text(*name);
                return Some(*name == Symbol::VOID || *name == Symbol::AUTO || Number::named(text).is_some());
            }
        }
        let found = self.find(path, global, from, u32::MAX, library);
        if list && self.hidden_template(&found, path, global, from, u32::MAX, library).is_some() {
            return (!self.has_template(&found)).then_some(true);
        }
        match found {
            Found::Decl(id) => {
                let decl = self.decl(id);
                let twin = !matches!(self.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function)
                    && !decl.is_type()
                    && self.scope_of(decl.scope).named(decl.name).any(|other| self.decl(other).is_type());
                (!twin).then_some(decl.is_type())
            }
            Found::Functions(_) => Some(false),
            Found::Library(LibraryName::Type(_)) => Some(true),
            Found::Library(_) => Some(false),
            Found::Nothing => {
                let last = path.last().map_or("", |&name| self.tokens.names.text(name));
                let spaced = path.len() == 1 || path.len() == 2 && path[0] == Symbol::STD;
                (spaced && Number::named(last).is_some()).then_some(true)
            }
            Found::Unknown => None,
        }
    }

    pub fn is_specialised(&self, class: DeclId) -> bool {
        let decl = self.decl(class);
        !decl.templates.is_empty()
            && self.scope_of(decl.scope).named(decl.name).any(|id| self.decl(id).flags.has(Flags::SPECIALIZED))
    }

    pub fn is_in_two_spaces(&self, name: Symbol, from: ScopeId, at: u32, library: &Library) -> bool {
        self.search_steps.set(0);
        let search =
            Search { program: self, library, at, all: false, scopes_only: false, templates_only: false, depth: 0 };
        search.rivals(name, from)
    }

    pub fn may_find_by_argument(&self, name: Symbol, besides: Option<ScopeId>) -> bool {
        let marked = self.scope_of(Program::FILE).opened.iter().rev().find(|(_, at)| *at == ARGUMENT_DEPENDENT);
        marked.is_some_and(|&(list, _)| {
            self.scope_of(list).named(name).any(|id| self.decl(id).inner.is_some_and(|scope| Some(scope) != besides))
        })
    }

    fn common_space(&self, a: ScopeId, b: ScopeId) -> ScopeId {
        let around = |scope: ScopeId| {
            std::iter::successors(Some(scope), |&scope| self.scope_of(scope).parent)
                .filter(|&scope| matches!(self.scope_of(scope).kind, ScopeKind::File | ScopeKind::Namespace))
        };
        around(a).find(|&one| around(b).any(|other| other == one)).unwrap_or(Program::FILE)
    }
}

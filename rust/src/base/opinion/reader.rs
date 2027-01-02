use std::cell::OnceCell;
use std::panic::{catch_unwind, AssertUnwindSafe};

use super::{Arity, Entity, Meaning, Opinion, Receiver, Target};
use crate::api::function;
use crate::base::{in_span, merge_spans, span_index, HashMap, HashSet, SpanIndex, Unit};
use crate::model::library::LibraryName;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Arm, ExprId, ExprKind, List, Path, Span, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Answer, Init as How, Member, Typer, Use, Value};
use crate::model::types::{Number, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};
use crate::model::Analysis;

pub fn read(unit: &Unit) -> Option<Opinion> {
    let read = |typer: &mut Typer| catch_unwind(AssertUnwindSafe(|| Reader::new(typer).read())).ok();
    Analysis::wait(unit).ok().flatten()?.ask(read)?
}

#[derive(Clone, Copy)]
struct Usage {
    path: Path,
    scope: ScopeId,
    is_type: bool,
}

struct Reader<'t> {
    typer: &'t mut Typer,
    locals: HashMap<DeclId, bool>,
    called: HashSet<(ScopeId, Symbol)>,
    templates: Vec<(usize, usize)>,
    template_values: OnceCell<Vec<(u32, u32)>>,
    has_thread_local: bool,
    several: OnceCell<HashSet<Symbol>>,
    counted: HashMap<(DeclId, usize), (Vec<DeclId>, Vec<Arity>)>,
    unclear: HashSet<u32>,
    out: Opinion,
}

const MANY: usize = 16;
const ALIASES: usize = 8;

const NO_TYPES: [DeclKind; 9] = [
    DeclKind::Variable,
    DeclKind::Field,
    DeclKind::Parameter,
    DeclKind::Binding,
    DeclKind::Function,
    DeclKind::Enumerator,
    DeclKind::ValueParameter,
    DeclKind::Namespace,
    DeclKind::Concept,
];
const SPACES: [DeclKind; 2] = [DeclKind::Namespace, DeclKind::NamespaceAlias];
const OBJECTS: [DeclKind; 4] = [DeclKind::Variable, DeclKind::Field, DeclKind::Parameter, DeclKind::Binding];

impl<'t> Reader<'t> {
    fn new(typer: &'t mut Typer) -> Reader<'t> {
        let tokens = &typer.program.tokens;
        Reader {
            has_thread_local: (0..tokens.len()).any(|k| tokens.name(k) == Some(Symbol::THREAD_LOCAL)),
            typer,
            locals: HashMap::default(),
            called: HashSet::default(),
            templates: Vec::new(),
            template_values: OnceCell::new(),
            several: OnceCell::new(),
            counted: HashMap::default(),
            unclear: HashSet::default(),
            out: Opinion::default(),
        }
    }

    fn read(mut self) -> Opinion {
        self.entities();
        let mut unread = self.unread_defaults();
        self.unread_indexes(&mut unread);
        self.out.unread = span_index(merge_spans(unread));
        for k in 0..self.typer.program.type_nodes.len() {
            if let TypeNode::Named { path, scope } = self.typer.program.type_nodes[k] {
                self.type_name(path, scope);
            }
        }
        for k in 0..self.typer.program.exprs.len() as u32 {
            match self.typer.program.expr_kind(ExprId(k)) {
                ExprKind::Name { path, scope } => self.value_name(path, scope),
                ExprKind::Capture { name: Some(_), value: Some(_), by_reference } => {
                    let span = self.typer.program.expr_span(ExprId(k));
                    self.out.declared.insert(span.start as usize + usize::from(by_reference));
                }
                ExprKind::Call { callee, args } => {
                    let unchecked = self.takes_anything(callee);
                    self.out.unchecked_calls.extend(unchecked);
                    let open = self.open_call(callee, args);
                    self.out.open_calls.extend(open);
                    let refused = self.refused_arguments(callee, args);
                    self.out.refused_arguments.extend(refused);
                    let mixed = self.mixed_floats(callee, args);
                    self.out.mixed_floats.extend(mixed);
                }
                ExprKind::Member { base, path, arrow } => self.member(base, path, arrow),
                _ => {}
            }
        }
        for id in (0..self.typer.program.decls.len() as u32).map(DeclId) {
            self.captures(id);
            self.function(id);
            self.declaration(id);
        }
        self.out.templates = span_index(merge_spans(std::mem::take(&mut self.templates)));
        self.uncalled_templates();
        self.find_repeated();
        self.missing_names();
        self.out
    }

    fn entities(&mut self) {
        let program = &self.typer.program;
        let is_virtual =
            |decl: &&Decl| [Flags::VIRTUAL, Flags::OVERRIDE, Flags::PURE].into_iter().any(|flag| decl.flags.has(flag));
        let inherited: HashSet<Symbol> = program.decls.iter().filter(is_virtual).map(|decl| decl.name).collect();
        for decl in &program.decls {
            if let Some(entity) = self.entity(decl) {
                let is_virtual = entity.in_class && !entity.is_type && inherited.contains(&entity.name);
                self.out.entities.entry(decl.at as usize).or_insert(Entity { is_virtual, ..entity });
            }
        }
    }

    fn entity(&self, decl: &Decl) -> Option<Entity> {
        let program = &self.typer.program;
        let decl = match decl.kind {
            DeclKind::Constructor => program.decl(program.scope_of(decl.scope).owner?),
            DeclKind::Using | DeclKind::Unsure | DeclKind::Import => return None,
            _ => decl,
        };
        let kind = program.scope_of(decl.scope).kind;
        let is_local = matches!(kind, ScopeKind::Block | ScopeKind::Function);
        // Such a declaration in a block repeats one of the namespace around it.
        let repeats = is_local && (decl.kind == DeclKind::Function || decl.flags.has(Flags::EXTERN));
        (decl.name != Symbol::NONE && !repeats && !decl.flags.has(Flags::FRIEND)).then(|| Entity {
            scope: decl.scope.0,
            name: decl.name,
            is_type: decl.is_type(),
            in_class: kind == ScopeKind::Class,
            is_virtual: false,
        })
    }

    fn meant(&self, found: &Found) -> Option<Vec<Entity>> {
        let program = &self.typer.program;
        let mut out: Vec<Entity> = Vec::new();
        let mut add = |decl: &Decl| {
            let entity = self.out.entities.get(&(decl.at as usize)).copied().filter(|one| one.name == decl.name)?;
            if !out.contains(&entity) {
                out.push(entity);
            }
            Some(())
        };
        match found {
            Found::Library(_) => {}
            Found::Nothing | Found::Unknown => return None,
            Found::Functions(list) => list.iter().try_for_each(|&id| add(program.decl(id)))?,
            &Found::Decl(mut id) => {
                for _ in 0..ALIASES {
                    let decl = program.decl(id);
                    add(decl)?;
                    let (DeclKind::Alias, Some(ty)) = (decl.kind, decl.ty) else { return Some(out) };
                    let TypeNode::Named { path, scope } = program.node(ty) else { return Some(out) };
                    if program.path(path).last().is_some_and(|part| part.name.is_reserved()) {
                        return Some(out);
                    }
                    match program.find_type_path(path, scope, &self.typer.library) {
                        Found::Decl(next) => id = next,
                        Found::Library(_) => return Some(out),
                        _ => return None,
                    }
                }
                return None;
            }
        }
        Some(out)
    }

    fn targets(&mut self, path: Path, scope: ScopeId, found: &Found) {
        let program = &self.typer.program;
        let parts = program.path(path).to_vec();
        let Some((last, front)) = parts.split_last() else { return };
        let by_argument = front.is_empty() && !path.global && program.may_find_by_argument(last.name, None);
        let target = self.meant(found).map(if by_argument { Target::Call } else { Target::Entities });
        self.target(last.at, target);
        if parts[0].name == Symbol::STD {
            return;
        }
        for (k, part) in (1..).zip(front) {
            let path = Path { end: path.start + k, ..path };
            let found = self.typer.program.find_type_path(path, scope, &self.typer.library);
            let opens = |id: DeclId| {
                let decl = self.typer.program.decl(id);
                decl.is_type() || SPACES.contains(&decl.kind)
            };
            let target = match found {
                Found::Decl(id) if !opens(id) => None,
                found => self.meant(&found).map(Target::Entities),
            };
            self.target(part.at, target);
        }
    }

    fn target(&mut self, at: u32, target: Option<Target>) {
        let Some(target) = target else {
            self.out.targets.remove(&(at as usize));
            self.unclear.insert(at);
            return;
        };
        if self.unclear.contains(&at) {
            return;
        }
        match (self.out.targets.get_mut(&(at as usize)), target) {
            (Some(Target::Entities(old) | Target::Call(old)), Target::Entities(new) | Target::Call(new)) => {
                old.extend(new);
            }
            (Some(_), _) => {}
            (None, target) => drop(self.out.targets.insert(at as usize, target)),
        }
    }

    fn missing_names(&mut self) {
        let program = &self.typer.program;
        let mut uses: HashMap<u32, Vec<Usage>> = HashMap::default();
        let values = program.exprs.iter().filter_map(|&(kind, _)| match kind {
            ExprKind::Name { path, scope } => Some(Usage { path, scope, is_type: false }),
            _ => None,
        });
        let types = program.type_nodes.iter().filter_map(|&node| match node {
            TypeNode::Named { path, scope } => Some(Usage { path, scope, is_type: true }),
            _ => None,
        });
        for usage in values.chain(types) {
            for part in program.path(usage.path) {
                uses.entry(part.at).or_default().push(usage);
            }
        }
        let tokens = &program.tokens;
        let may_be_types: HashSet<Symbol> =
            program.decls.iter().filter(|decl| !NO_TYPES.contains(&decl.kind)).map(|decl| decl.name).collect();
        let skipped = program.unread.iter().flat_map(|&(start, end)| start..end);
        let known: HashSet<Symbol> =
            program.decls.iter().map(|decl| decl.name).chain(skipped.filter_map(|k| tokens.name(k))).collect();
        // The parser leaves out what stands in `sizeof` and its like.
        let is_unread_operand = |mut k: u32| loop {
            match tokens.name(k) {
                Some(name) if !known.contains(&name) => return true,
                Some(_) if tokens.is(k + 1, Op::Scope) => k += 2,
                _ => return false,
            }
        };
        let places = (0..tokens.len()).filter(|&k| tokens.name(k).is_some()).map(|k| (k, tokens.get(k).at));
        let missing = places.filter(|&(k, at)| match uses.get(&at) {
            Some(uses) => uses.iter().all(|&usage| self.is_missing_path(usage, &may_be_types)),
            None => is_unread_operand(k),
        });
        self.out.missing = missing.map(|(_, at)| at as usize).collect();
    }

    fn is_missing_path(&self, Usage { path, scope, is_type }: Usage, may_be_types: &HashSet<Symbol>) -> bool {
        let program = &self.typer.program;
        let parts = program.path(path);
        let names: Vec<Symbol> = parts.iter().map(|part| part.name).collect();
        let is_single = names.len() == 1;
        for count in 1..=names.len() {
            let found = if is_single && is_type {
                program.find_type_path(path, scope, &self.typer.library)
            } else {
                program.find(&names[..count], path.global, scope, parts[0].at, &self.typer.library)
            };
            match found {
                Found::Nothing => return true,
                Found::Library(name) if is_single => return !is_type && matches!(name, LibraryName::Namespace(_)),
                Found::Library(_) => return count == 1,
                Found::Unknown => return false,
                Found::Decl(id) if is_single && !is_type => {
                    let kind = program.decl(id).kind;
                    return matches!(kind, DeclKind::Namespace | DeclKind::NamespaceAlias);
                }
                Found::Decl(_) | Found::Functions(_) => {}
            }
        }
        is_single && is_type && !may_be_types.contains(&names[0])
    }

    fn places(&self, path: Path) -> Vec<usize> {
        self.typer.program.path(path).iter().map(|part| part.at as usize).collect()
    }

    fn record(&mut self, path: Path, found: &Found) {
        if let Found::Functions(list) = found {
            let program = &self.typer.program;
            let mut last = None;
            for one in list.iter().map(|&id| program.decl(id)).map(|decl| (decl.scope, decl.name)) {
                if last.replace(one) != Some(one) {
                    self.called.insert(one);
                }
            }
        }
        if let Some(&first) = self.typer.program.path(path).first() {
            self.add(first.at, found.clone());
        }
    }

    fn type_name(&mut self, path: Path, scope: ScopeId) {
        let found = self.typer.program.find_type_path(path, scope, &self.typer.library);
        self.record(path, &found);
        self.targets(path, scope, &found);
        let places = self.places(path);
        match found {
            Found::Decl(decl) if self.typer.program.decl(decl).is_type() => self.out.types.extend(&places),
            Found::Library(LibraryName::Type(_)) => self.out.types.extend(&places),
            Found::Decl(_) => {}
            _ => return,
        }
        self.out.declared.extend(places);
    }

    fn value_name(&mut self, path: Path, scope: ScopeId) {
        let found = self.typer.program.find_path(path, scope, &self.typer.library);
        self.record(path, &found);
        self.targets(path, scope, &found);
        let places = self.places(path);
        let Some(&at) = places.last() else { return };
        self.is_later(path, scope, &found, at);
        if let Found::Functions(all) = &found {
            self.functions(at, all.iter().copied());
        }
        match found {
            Found::Nothing => return,
            Found::Unknown => return self.out.unsure.extend(places),
            Found::Library(_) if places.len() == 1 => return,
            Found::Decl(decl) if places.len() == 1 && SPACES.contains(&self.typer.program.decl(decl).kind) => return,
            Found::Decl(decl) if OBJECTS.contains(&self.typer.program.decl(decl).kind) => {
                self.out.objects.insert(at);
            }
            _ => {}
        }
        self.out.declared.extend(places);
    }

    /// A name that means nothing where it stands, or only something further down.
    fn is_later(&mut self, path: Path, scope: ScopeId, found: &Found, last: usize) {
        let program = &self.typer.program;
        let is_missing = |found: &Found, at: usize| {
            let is_below = |&id: &DeclId| {
                let decl = program.decl(id);
                let kind = program.scope_of(decl.scope).kind;
                decl.at as usize > at && matches!(kind, ScopeKind::File | ScopeKind::Namespace)
            };
            match found {
                Found::Nothing => true,
                Found::Decl(id) => is_below(id),
                Found::Functions(all) => all.iter().all(is_below),
                _ => false,
            }
        };
        let first = program.path(path)[0];
        let alone = program.find(&[first.name], path.global, scope, first.at, &self.typer.library);
        let is_first_missing = is_missing(&alone, first.at as usize);
        if is_missing(found, last) {
            self.out.later.insert(last);
        }
        if is_first_missing {
            self.out.later.insert(first.at as usize);
        }
    }

    fn member(&mut self, base: ExprId, path: Path, arrow: bool) {
        let Some(&part) = self.typer.program.path(path).last() else { return };
        let object = self.typer.value(base, Use::default());
        let target = match self.typer.types.kind(object.ty.id) {
            TyKind::Pointer(target) => target,
            _ => object.ty,
        };
        let is_of_the_host = matches!(self.typer.types.kind(target.id), TyKind::Class(Owner::Library(_), _));
        let meaning = if is_of_the_host { Meaning::Library } else { Meaning::Other };
        self.out.names.insert(part.at as usize, meaning);
        let mut target = Target::Member;
        if self.is_known_type(object.ty) {
            let found = self.typer.member(&object, part.name, arrow);
            let decls: Option<Vec<DeclId>> = match &found {
                Answer::Yes(Member::Field { decl, .. }) => Some(decl.iter().copied().collect()),
                Answer::Yes(Member::Methods(set)) => Some(set.list.iter().filter_map(|one| one.decl).collect()),
                _ => None,
            };
            target = decls.and_then(|all| self.meant(&Found::Functions(all))).map_or(target, Target::Entities);
            let has_member = matches!(found, Answer::Yes(_));
            match found {
                Answer::Yes(Member::Field { .. }) => drop(self.out.objects.insert(part.at as usize)),
                Answer::Yes(Member::Methods(set)) => {
                    self.functions(part.at as usize, set.list.iter().filter_map(|one| one.decl));
                }
                _ => {}
            }
            let class = self.typer.spell(object.ty);
            self.out.receivers.insert(part.at as usize, Receiver { class, has_member });
        }
        self.target(part.at, Some(target));
    }

    fn functions(&mut self, at: usize, all: impl Iterator<Item = DeclId>) {
        let program = &self.typer.program;
        self.out.functions.insert(at, all.map(|id| program.decl(id).at as usize).collect());
    }

    fn is_known_type(&self, ty: QTy) -> bool {
        match self.typer.types.kind(ty.id) {
            TyKind::Void | TyKind::Unknown | TyKind::Parameter(_) | TyKind::Functions(_) => false,
            TyKind::Reference(..) => true,
            _ => !self.typer.is_open(ty),
        }
    }

    fn declaration(&mut self, id: DeclId) {
        const LOCALS: [DeclKind; 4] = [DeclKind::Variable, DeclKind::Parameter, DeclKind::Binding, DeclKind::Function];
        let program = &self.typer.program;
        let decl = program.decl(id);
        let at = decl.at as usize;
        if decl.kind != DeclKind::Unsure {
            self.out.declared.insert(at);
        }
        if OBJECTS.contains(&decl.kind) {
            self.out.objects.insert(at);
        }
        if let Some(body) = decl.body.filter(|_| !decl.templates.is_empty()) {
            let span = program.stmts[body.0 as usize].1;
            self.templates.push((span.start as usize, span.end as usize));
        }
        let is_local = matches!(program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function);
        if is_local && LOCALS.contains(&decl.kind) {
            let parent = program.scope_of(decl.scope).parent;
            let function = parent.filter(|&scope| program.scope_of(scope).kind == ScopeKind::Function);
            self.out.blocks.insert(at, function.unwrap_or(decl.scope).0);
        }
    }

    fn is_deduced(&self, param: DeclId) -> bool {
        let mut next = self.typer.program.decl(param).ty;
        while let Some(ty) = next {
            next = match self.typer.program.node(ty) {
                TypeNode::Auto => return true,
                TypeNode::Const(inner) | TypeNode::Pointer(inner) | TypeNode::Reference(inner, _) => Some(inner),
                _ => None,
            };
        }
        false
    }

    fn uncalled_templates(&mut self) {
        let program = &self.typer.program;
        let mut uncalled = Vec::new();
        for decl in program.decls.iter().filter(|one| one.kind == DeclKind::Function) {
            let is_template = !decl.templates.is_empty() || program.list(decl.params).any(|id| self.is_deduced(id));
            let is_member = program.scope_of(decl.scope).kind == ScopeKind::Class;
            let Some(body) = decl.body.filter(|_| is_template && !is_member) else { continue };
            if !self.called.contains(&(decl.scope, decl.name)) {
                uncalled.push((decl.at as usize, program.stmts[body.0 as usize].1.end as usize));
            }
        }
        self.out.uncalled = span_index(merge_spans(uncalled));
    }

    fn captures(&mut self, id: DeclId) {
        let decl = *self.typer.program.decl(id);
        if decl.kind != DeclKind::Lambda {
            return;
        }
        for capture in self.typer.program.list::<ExprId>(decl.inits).collect::<Vec<_>>() {
            let program = &self.typer.program;
            let kind = program.expr_kind(capture);
            let ExprKind::Capture { name: Some(name), by_reference, value: None } = kind else { continue };
            let first = program.tokens.at_offset(program.expr_span(capture).start);
            let at = program.tokens.get(first + u32::from(by_reference && program.tokens.is(first, Op::Amp))).at;
            let found = program.find(&[name], false, decl.scope, at, &self.typer.library);
            self.add(at, found);
        }
    }

    fn unread_defaults(&self) -> Vec<(usize, usize)> {
        let program = &self.typer.program;
        let params = program.decls.iter().filter(|one| one.kind == DeclKind::Parameter);
        let spans = params.filter_map(|param| {
            let (Init::Value(value) | Init::Braces(value)) = param.init else { return None };
            let span = program.expr_span(value);
            Some((span.start as usize, span.end as usize))
        });
        let SpanIndex { starts, ends } = self.typer.replaced_defaults();
        spans.chain(starts.into_iter().zip(ends)).collect()
    }

    /// Of `v[k] = 1` the compiler checks `k` only when `v` is a local array.
    fn unread_indexes(&mut self, unread: &mut Vec<(usize, usize)>) {
        for k in 0..self.typer.program.exprs.len() as u32 {
            let ExprKind::Assign { op: Op::Assign, target, .. } = self.typer.program.expr_kind(ExprId(k)) else {
                continue;
            };
            let ExprKind::Index { base, .. } = self.typer.program.expr_kind(target) else { continue };
            let Found::Decl(id) = self.typer.program.found(base, &self.typer.library) else { continue };
            let ty = self.typer.declared(id);
            if !self.is_automatic(id) || !matches!(self.typer.types.kind(ty.id), TyKind::Array(..)) {
                let (start, end) = (self.typer.program.expr_span(base).end, self.typer.program.expr_span(target).end);
                unread.push((start as usize, end as usize));
            }
        }
    }

    fn add(&mut self, at: u32, found: Found) {
        if in_span(&self.out.unread, at as usize) {
            return;
        }
        let meaning = match found {
            Found::Nothing => Meaning::Nothing,
            Found::Library(_) => Meaning::Library,
            Found::Functions(list) => Meaning::Functions(self.known_counts(list)),
            Found::Decl(id) if self.needs_a_capture(id) => Meaning::Local(self.typer.program.decl(id).at as usize),
            _ => Meaning::Other,
        };
        self.out.names.insert(at as usize, meaning);
    }

    fn known_counts(&mut self, list: Vec<DeclId>) -> Vec<Arity> {
        if list.len() < MANY {
            return self.counts(&list);
        }
        let key = (list[0], list.len());
        if let Some((_, counts)) = self.counted.get(&key).filter(|(own, _)| *own == list) {
            return counts.clone();
        }
        let counts = self.counts(&list);
        self.counted.insert(key, (list, counts.clone()));
        counts
    }

    /// Default arguments of several declarations add up.
    fn counts(&self, list: &[DeclId]) -> Vec<Arity> {
        let program = &self.typer.program;
        let mut out: Vec<Arity> = Vec::new();
        for &id in list {
            let decl = program.decl(id);
            let params: Vec<_> = program.list::<DeclId>(decl.params).map(|id| program.decl(id)).collect();
            let any = decl.flags.has(Flags::VARIADIC) || params.iter().any(|one| one.flags.has(Flags::PACK));
            let has_default = |one: &&Decl| one.init != Init::None;
            let least = params.iter().position(has_default).unwrap_or(params.len());
            let most = params.len();
            if any {
                out.push((least.min(most.saturating_sub(1)), None));
            } else if let Some(known) = out.iter_mut().find(|known| known.1 == Some(most)) {
                known.0 = known.0.min(least);
            } else {
                out.push((least, Some(most)));
            }
        }
        out
    }

    fn needs_a_capture(&mut self, id: DeclId) -> bool {
        if let Some(&known) = self.locals.get(&id) {
            return known;
        }
        let needs = self.is_automatic(id) && !self.is_constant(id);
        self.locals.insert(id, needs);
        needs
    }

    fn is_automatic(&self, id: DeclId) -> bool {
        let program = &self.typer.program;
        let decl = program.decl(id);
        let is_object = matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter | DeclKind::Binding);
        let is_local = matches!(program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function);
        let is_lasting = [Flags::STATIC, Flags::EXTERN, Flags::CONSTEXPR].iter().any(|&flag| decl.flags.has(flag));
        let tokens = &program.tokens;
        let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::OpenParen].iter().any(|&op| tokens.is(k, op));
        let mut head = (0..tokens.at_offset(decl.at)).rev().take_while(|&k| !ends(k));
        let mut is_kept = || self.has_thread_local && head.any(|k| tokens.name(k) == Some(Symbol::THREAD_LOCAL));
        is_object && is_local && !is_lasting && !is_kept()
    }

    fn is_constant(&mut self, id: DeclId) -> bool {
        let decl = *self.typer.program.decl(id);
        let value = match decl.init {
            Init::Value(value) | Init::Braces(value) => Some(value),
            Init::Paren(list) if list.len() == 1 => self.typer.program.list(list).next(),
            _ => None,
        };
        let Some(value) = value else { return false };
        let value = match self.typer.program.expr_kind(value) {
            ExprKind::Braces { items, designated: false } if items.len() == 1 => {
                self.typer.program.list(items).next().unwrap_or(value)
            }
            _ => value,
        };
        let declared = self.typer.declared(id);
        let (ty, reference) = self.typer.types.referred(declared);
        let is_name = matches!(self.typer.program.expr_kind(value), ExprKind::Name { .. });
        let is_whole = match self.typer.types.kind(ty.id) {
            TyKind::Number(number) => !number.is_float(),
            TyKind::Enum(_) => true,
            _ => false,
        };
        ty.constant && is_whole && (reference.is_none() || is_name) && self.is_known(value)
    }

    fn is_known(&mut self, value: ExprId) -> bool {
        let cast = match self.typer.program.expr_kind(value) {
            ExprKind::Cast { value, .. } => Some(value),
            ExprKind::Construct { args, .. } if args.len() == 1 => self.typer.program.list(args).next(),
            _ => None,
        };
        self.typer.constant(value).is_some()
            || cast.is_some_and(|value| self.is_known(value))
            || self.reads_a_template_value(self.typer.program.expr_span(value))
    }

    fn reads_a_template_value(&self, span: Span) -> bool {
        let program = &self.typer.program;
        let values = self.template_values.get_or_init(|| {
            let is_value = |&expr: &ExprId| {
                matches!(program.found(expr, &self.typer.library), Found::Decl(id)
                    if program.decl(id).kind == DeclKind::ValueParameter)
            };
            let has_values = program.decls.iter().any(|decl| decl.kind == DeclKind::ValueParameter);
            let all = (0..if has_values { program.exprs.len() as u32 } else { 0 }).map(ExprId);
            let mut spans: Vec<_> = all
                .filter(is_value)
                .map(|expr| {
                    let span = program.expr_span(expr);
                    (span.start, span.end)
                })
                .collect();
            spans.sort_unstable();
            spans
        });
        let first = values.partition_point(|&(start, _)| start < span.start);
        values[first..].iter().take_while(|&&(start, _)| start <= span.end).any(|&(_, end)| end <= span.end)
    }

    fn signature_references(&mut self, function: &Decl) {
        let program = &self.typer.program;
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.live == Live::Discarded
            || function.flags.has(Flags::FRIEND)
            || function.flags.has(Flags::SPECIALIZED)
        {
            return;
        }
        let params = program.list::<DeclId>(function.params).filter_map(|id| program.decl(id).ty);
        for ty in function.ty.into_iter().chain(params) {
            let inner = match program.node(ty) {
                TypeNode::Reference(inner, _) => inner,
                TypeNode::Named { .. } if !function.templates.is_empty() => ty,
                _ => continue,
            };
            let inner = match program.node(inner) {
                TypeNode::Const(plain) => plain,
                _ => inner,
            };
            let TypeNode::Named { path, scope } = program.node(inner) else { continue };
            let &[part] = program.path(path) else { continue };
            if path.global || part.args.is_some() && function.templates.is_empty() {
                continue;
            }
            let Found::Decl(id) = program.find_path(path, scope, &self.typer.library) else { continue };
            let ty = program.decl(id);
            if ty.at > part.at
                && ty.scope == Program::FILE
                && ty.is_type()
                && ty.templates.is_empty() == part.args.is_none()
                && self.typer.library.find(program.tokens.names.text(part.name)).is_none()
            {
                self.out.later_references.insert(part.at as usize, ty.at as usize);
            }
        }
    }

    fn function(&mut self, id: DeclId) {
        let decl = *self.typer.program.decl(id);
        if !decl.is_callable() && decl.kind != DeclKind::Property {
            return;
        }
        self.signature_references(&decl);
        for init in self.typer.program.list::<ExprId>(decl.inits).collect::<Vec<_>>() {
            if let ExprKind::MemberInit { path, .. } = self.typer.program.expr_kind(init) {
                let found = self.typer.program.find_path(path, decl.scope, &self.typer.library);
                self.targets(path, decl.scope, &found);
            }
        }
        if let Some(body) = decl.body {
            self.returns(body, decl.at as usize);
        }
        if decl.kind == DeclKind::Lambda && decl.ty.is_none_or(|ty| self.typer.program.node(ty) == TypeNode::Auto) {
            return;
        }
        let ty = self.typer.declared(id);
        let kind = self.typer.types.kind(ty.id);
        let is_open = matches!(kind, TyKind::Unknown | TyKind::Parameter(_));
        let several = decl.ty.is_some_and(|ty| self.typer.program.several.contains_key(&ty));
        self.out.gives_a_value.insert(decl.at as usize, several || ty.id != TyId::VOID && !is_open);
    }

    /// What the model lets pass although a void function cannot return it.
    fn is_needless(&mut self, value: ExprId) -> bool {
        let program = &self.typer.program;
        let found = program.found(value, &self.typer.library);
        match program.expr_kind(value) {
            ExprKind::Braces { items, .. } => items.is_empty(),
            ExprKind::Name { path, .. } => match found {
                Found::Library(LibraryName::Function(_)) => {
                    let name = program.path(path).last().map_or("", |part| program.tokens.names.text(part.name));
                    function(name).is_some_and(|one| one.source.is_enma())
                }
                Found::Decl(id) => {
                    let ty = self.typer.declared(id);
                    matches!(self.typer.types.kind(ty.id), TyKind::Delegate(_))
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn returns(&mut self, body: StmtId, function: usize) {
        let (mut open, mut given) = (vec![body], Vec::new());
        let push = |list: List, open: &mut Vec<StmtId>| open.extend(self.typer.program.list::<StmtId>(list));
        while let Some(stmt) = open.pop() {
            let (kind, span) = self.typer.program.stmts[stmt.0 as usize];
            match kind {
                StmtKind::Return(None) => drop(self.out.returns.insert(span.start as usize, function)),
                StmtKind::Return(Some(value)) => given.push((span.start as usize, value)),
                StmtKind::Block(list) => push(list, &mut open),
                StmtKind::Expr(expr) => {
                    let arms = self.typer.program.matches.get(&expr).map_or(&[][..], |one| &one.arms);
                    open.extend(arms.iter().filter_map(|arm| match *arm {
                        Arm::Block(stmt) => Some(stmt),
                        Arm::Value(_) => None,
                    }));
                }
                StmtKind::If { yes, no, .. } => {
                    open.push(yes);
                    open.extend(no);
                }
                StmtKind::While { body, .. }
                | StmtKind::Do { body, .. }
                | StmtKind::For { body, .. }
                | StmtKind::Each { body, .. }
                | StmtKind::Switch { body, .. }
                | StmtKind::Defer(body) => open.push(body),
                StmtKind::Try { body, handlers } => {
                    open.push(body);
                    push(handlers, &mut open);
                }
                _ => {}
            }
        }
        for (at, value) in given {
            if self.is_needless(value) {
                self.out.needless.insert(at, function);
            }
        }
    }

    fn find_repeated(&mut self) {
        let program = &self.typer.program;
        let lists = program.decls.iter().map(|decl| program.list(decl.params).collect::<Vec<DeclId>>());
        for list in program.scopes.iter().map(|scope| scope.decls().collect()).chain(lists) {
            let mut seen = HashSet::default();
            self.out.repeated.extend(
                list.into_iter()
                    .map(|id| program.decl(id))
                    .filter(|decl| !seen.insert(decl.name))
                    .map(|decl| decl.at as usize),
            );
        }
    }

    fn open_call(&mut self, callee: ExprId, args: List) -> Option<usize> {
        let ExprKind::Name { path, .. } = self.typer.program.expr_kind(callee) else { return None };
        let at = self.typer.program.path(path).last()?.at as usize;
        let args: Vec<ExprId> = self.typer.program.list(args).collect();
        let is_open = args.into_iter().any(|arg| {
            let ty = self.typer.value(arg, Use::default()).ty;
            !self.is_plain_number(arg)
                && self.typer.is_open(ty)
                && !matches!(self.typer.program.expr_kind(arg), ExprKind::This)
        });
        is_open.then_some(at)
    }

    fn mixed_floats(&mut self, callee: ExprId, args: List) -> Option<usize> {
        let ExprKind::Name { path, .. } = self.typer.program.expr_kind(callee) else { return None };
        let Found::Library(_) = self.typer.program.found(callee, &self.typer.library) else { return None };
        let at = self.typer.program.path(path).first()?.at as usize;
        let args: Vec<ExprId> = self.typer.program.list(args).collect();
        let kinds = args.into_iter().map(|arg| {
            let ty = self.typer.value(arg, Use::default()).ty;
            self.typer.types.kind(self.typer.types.referred(ty).0.id)
        });
        kinds.eq([Number::Float32, Number::Float64].map(TyKind::Number)).then_some(at)
    }

    /// `N` or `N + 1` behind `template<int32 N>`: its type is known without the arguments of the template.
    fn is_plain_number(&mut self, value: ExprId) -> bool {
        match self.typer.program.expr_kind(value) {
            ExprKind::Literal(_) => true,
            ExprKind::Binary { left, right, .. } => self.is_plain_number(left) && self.is_plain_number(right),
            ExprKind::Name { .. } => match self.typer.program.found(value, &self.typer.library) {
                Found::Decl(id) if self.typer.program.decl(id).kind == DeclKind::ValueParameter => {
                    let ty = self.typer.declared(id);
                    matches!(self.typer.types.kind(ty.id), TyKind::Number(_))
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn takes_anything(&mut self, callee: ExprId) -> Option<usize> {
        if self.typer.program.several.is_empty() {
            return None;
        }
        let (path, is_member) = match self.typer.program.expr_kind(callee) {
            ExprKind::Name { path, .. } => (path, false),
            ExprKind::Member { path, .. } => (path, true),
            _ => return None,
        };
        let part = *self.typer.program.path(path).last()?;
        let set = match self.typer.program.found(callee, &self.typer.library) {
            Found::Functions(list) if !is_member => Some(self.typer.candidates(&list, &[])),
            _ => {
                let called = self.typer.value(callee, Use { called: true, ..Use::default() });
                match self.typer.types.kind(called.ty.id) {
                    TyKind::Functions(set) => Some(self.typer.types.set(set).clone()),
                    _ => None,
                }
            }
        };
        let takes = match set {
            Some(set) => self.typer.takes_anything(&set) && set.list.iter().all(|one| one.templates == 0),
            None => is_member && self.returns_several(part.name),
        };
        takes.then_some(part.at as usize)
    }

    fn returns_several(&self, name: Symbol) -> bool {
        let program = &self.typer.program;
        let names = self.several.get_or_init(|| {
            let several = |decl: &&Decl| decl.ty.is_some_and(|ty| program.several.contains_key(&ty));
            program.decls.iter().filter(several).map(|decl| decl.name).collect()
        });
        names.contains(&name)
    }

    fn refused_arguments(&mut self, callee: ExprId, args: List) -> Option<usize> {
        let ExprKind::Name { path, .. } = self.typer.program.expr_kind(callee) else { return None };
        let at = self.typer.program.path(path).last()?.at as usize;
        if self.out.unchecked_calls.contains(&at) {
            return None;
        }
        let Found::Functions(all) = self.typer.program.found(callee, &self.typer.library) else { return None };
        let args: Vec<ExprId> = self.typer.program.list(args).collect();
        let args: Vec<Value> = args.into_iter().map(|arg| self.typer.value(arg, Use::default())).collect();
        for id in all {
            let Answer::Yes(signature) = self.typer.signature(id) else { return None };
            let signature = self.typer.types.signature(signature).clone();
            if args.len() < signature.required as usize || args.len() > signature.params.len() {
                continue;
            }
            let mut pairs = args.iter().zip(&signature.params);
            if !pairs.any(|(arg, &param)| self.typer.convert(arg, param, How::Argument).is_no()) {
                return None;
            }
        }
        Some(at)
    }
}

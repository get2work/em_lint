use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::index::ARGUMENT_DEPENDENT;
use super::library::{Library, LibraryName};
use super::syntax::{ids, ExprId, ExprKind, List, Match, Part, Path, Span, StmtId, StmtKind, TypeNode, TypeNodeId};
use super::tokens::Tokens;
use super::types::{Names, Owner};
use super::words::{Op, Symbol};
use crate::base::{HashMap, HashSet, State, Unit};

ids! { DeclId ScopeId }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DeclKind {
    Variable,
    Field,
    Parameter,
    Binding,
    Function,
    Constructor,
    Destructor,
    Conversion,
    Operator(Op),
    Lambda,
    Class,
    Enum,
    Enumerator,
    Alias,
    Delegate,
    Property,
    Namespace,
    NamespaceAlias,
    Using,
    TypeParameter,
    ValueParameter,
    Concept,
    Import,
    Assert,
    Unsure,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Access {
    #[default]
    Public,
    Protected,
    Private,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Live {
    #[default]
    Always,
    WhenInstantiated,
    Discarded,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Flags(pub u32);

macro_rules! flags {
    ($($name:ident $bit:literal)*) => { impl Flags { $(pub const $name: Flags = Flags(1 << $bit);)* } };
}

flags! {
    CONST 0 CONSTEXPR 1 STATIC 2 EXTERN 3 INLINE 4 MUTABLE 5 VIRTUAL 6 EXPLICIT 7 FRIEND 8 DELETED 9 DEFAULTED 10
    PURE 11 VARIADIC 12 OUT 13 UNION 14 SCOPED 15 INCOMPLETE 16 BIT_FIELD 17 PACK 18 FORWARD 19 LVALUE_ONLY 20
    RVALUE_ONLY 21 SPECIALIZED 22 ANONYMOUS 23 INTERFACE 24 OVERRIDE 25 FINAL 26 CONSTEVAL 27 READ_ONLY 28 PLAIN_GETTER 29 NO_GETTER 30
}

impl Flags {
    pub fn has(self, flag: Flags) -> bool {
        self.0 & flag.0 != 0
    }

    pub fn with(self, flag: Flags) -> Flags {
        Flags(self.0 | flag.0)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Init {
    #[default]
    None,
    Value(ExprId),
    Paren(List),
    Braces(ExprId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Base {
    pub ty: TypeNodeId,
    pub access: Access,
    pub is_virtual: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Decl {
    pub kind: DeclKind,
    pub name: Symbol,
    pub at: u32,
    pub scope: ScopeId,
    pub inner: Option<ScopeId>,
    pub ty: Option<TypeNodeId>,
    pub init: Init,
    pub params: List,
    pub templates: List,
    pub bases: (u32, u32),
    pub inits: List,
    pub arguments: Option<List>,
    pub constraint: Option<ExprId>,
    pub access: Access,
    pub flags: Flags,
    pub live: Live,
    pub tokens: Option<(u32, u32)>,
    pub body: Option<StmtId>,
}

impl Decl {
    pub fn new(kind: DeclKind, name: Symbol, at: u32, scope: ScopeId) -> Decl {
        Decl {
            kind,
            name,
            at,
            scope,
            inner: None,
            ty: None,
            init: Init::None,
            params: List::default(),
            templates: List::default(),
            bases: (0, 0),
            inits: List::default(),
            arguments: None,
            constraint: None,
            access: Access::Public,
            flags: Flags::default(),
            live: Live::Always,
            tokens: None,
            body: None,
        }
    }

    pub fn is_callable(&self) -> bool {
        matches!(
            self.kind,
            DeclKind::Function
                | DeclKind::Constructor
                | DeclKind::Conversion
                | DeclKind::Operator(_)
                | DeclKind::Lambda
                | DeclKind::Delegate
        )
    }

    pub fn is_type(&self) -> bool {
        matches!(
            self.kind,
            DeclKind::Class | DeclKind::Enum | DeclKind::Alias | DeclKind::Delegate | DeclKind::TypeParameter
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ScopeKind {
    File,
    Namespace,
    Class,
    Enum,
    Function,
    Block,
}

pub struct Scope {
    pub kind: ScopeKind,
    pub parent: Option<ScopeId>,
    pub owner: Option<DeclId>,
    names: Vec<(Symbol, DeclId)>,
    map: HashMap<Symbol, Vec<DeclId>>,
    pub opened: Vec<(ScopeId, u32)>,
    pub opened_by: Vec<(ScopeId, u32)>,
    pub merges: bool,
    pub unsure: bool,
    pub(crate) local_object: Option<u32>,
}

const LINEAR: usize = 12;

impl Scope {
    pub fn named(&self, name: Symbol) -> impl Iterator<Item = DeclId> + '_ {
        let many = self.map.get(&name).map_or(&[][..], Vec::as_slice);
        let few = if self.map.is_empty() { self.names.as_slice() } else { &[] };
        many.iter().copied().chain(few.iter().filter(move |(own, _)| *own == name).map(|&(_, decl)| decl))
    }

    pub(super) fn many(&self, name: Symbol) -> &[DeclId] {
        self.map.get(&name).map_or(&[], Vec::as_slice)
    }

    pub fn decls(&self) -> impl Iterator<Item = DeclId> + '_ {
        self.names.iter().map(|&(_, decl)| decl)
    }

    fn add(&mut self, name: Symbol, decl: DeclId) {
        self.names.push((name, decl));
        if self.names.len() == LINEAR {
            for &(name, decl) in &self.names {
                self.map.entry(name).or_default().push(decl);
            }
        } else if self.names.len() > LINEAR {
            self.map.entry(name).or_default().push(decl);
        }
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Found {
    Decl(DeclId),
    Functions(Vec<DeclId>),
    Library(LibraryName),
    Nothing,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Extent {
    Whole,
    /// Without `main`: what stands here is complete, but the rest can declare more.
    Part,
    Open,
}

#[derive(Clone, Default)]
pub(super) struct Overloads {
    pub count: usize,
    pub list: Rc<[DeclId]>,
    pub only_functions: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stuck {
    Value,
    Inside,
    Statement,
    Declaration,
    Parameters,
    Outside,
    Colon,
    Paren,
    Name,
}

pub struct Program {
    pub tokens: Tokens,
    pub exprs: Vec<(ExprKind, Span)>,
    pub stmts: Vec<(StmtKind, Span)>,
    pub type_nodes: Vec<TypeNode>,
    pub parts: Vec<Part>,
    pub lists: Vec<u32>,
    pub decls: Vec<Decl>,
    pub scopes: Vec<Scope>,
    pub bases: Vec<Base>,
    pub(super) completed: HashMap<DeclId, u32>,
    pub extent: Extent,
    pub matches: HashMap<ExprId, Match>,
    /// `(int64, bool) f()`: how many values the function returns.
    pub several: HashMap<TypeNodeId, u32>,
    pub results: HashMap<TypeNodeId, List>,
    pub(super) free_specializations: Vec<(DeclId, Option<List>)>,
    pub(super) operator_owners: Vec<(DeclId, TypeNodeId)>,
    /// `return a, b;` gives one value, `return (a, b);` two.
    pub yields: HashMap<ExprId, u32>,
    /// Tokens inside of expressions that were not understood.
    pub unread: Vec<(u32, u32)>,
    pub stuck: Vec<(u32, Stuck)>,
    /// The scope of every `sizeof` and `requires { ... }`, whose tokens are read only when a condition needs them.
    pub homes: HashMap<ExprId, ScopeId>,
    /// The type of an element of a parameter pack, by the node of the pack: `const T&` of `const T&... all`
    pub expanded: HashMap<TypeNodeId, TypeNodeId>,
    pub constrained: HashMap<TypeNodeId, (Path, ScopeId)>,
    pub(super) library_names: RefCell<HashMap<(ScopeId, Symbol), Option<LibraryName>>>,
    pub(super) outside: RefCell<HashMap<Symbol, Option<Found>>>,
    pub(super) overloads: RefCell<HashMap<(ScopeId, Symbol), Overloads>>,
    pub(super) search_steps: Cell<u32>,
    /// The namespaces that declare a name.
    pub(super) holders: HashMap<Symbol, Vec<ScopeId>>,
    /// Some namespace is not known completely or belongs to the library as well.
    pub(super) has_open_space: bool,
    /// What `using namespace std;` opened before the script declares a namespace of that name.
    pub(super) library_spaces: Vec<DeclId>,
    pub(super) type_names: HashSet<Symbol>,
}

impl Program {
    pub const FILE: ScopeId = ScopeId(0);

    pub fn build(unit: &Unit, state: &State, library: &Library) -> Program {
        let extent = if state.bundle_errors.is_empty() { Extent::Whole } else { Extent::Open };
        Program::read(Tokens::of_unit(unit), extent, library)
    }

    pub fn read(tokens: Tokens, extent: Extent, library: &Library) -> Program {
        let mut program = Program::new(tokens);
        program.extent = extent;
        program.scopes[Program::FILE.0 as usize].unsure = extent != Extent::Whole;
        super::index::declare_file(&mut program, library);
        super::parse::bodies(&mut program, library);
        program
    }

    pub fn new(tokens: Tokens) -> Program {
        let mut program = Program {
            tokens,
            exprs: Vec::new(),
            stmts: Vec::new(),
            type_nodes: Vec::new(),
            parts: Vec::new(),
            lists: Vec::new(),
            decls: Vec::new(),
            scopes: Vec::new(),
            bases: Vec::new(),
            completed: HashMap::default(),
            extent: Extent::Whole,
            matches: HashMap::default(),
            several: HashMap::default(),
            results: HashMap::default(),
            free_specializations: Vec::new(),
            operator_owners: Vec::new(),
            yields: HashMap::default(),
            unread: Vec::new(),
            stuck: Vec::new(),
            homes: HashMap::default(),
            constrained: HashMap::default(),
            expanded: HashMap::default(),
            library_names: RefCell::default(),
            outside: RefCell::default(),
            overloads: RefCell::default(),
            search_steps: Cell::default(),
            holders: HashMap::default(),
            has_open_space: false,
            library_spaces: Vec::new(),
            type_names: HashSet::default(),
        };
        program.scope(ScopeKind::File, None, None);
        program
    }

    pub fn expr(&mut self, kind: ExprKind, span: Span) -> ExprId {
        self.exprs.push((kind, span));
        ExprId(self.exprs.len() as u32 - 1)
    }

    pub fn stmt(&mut self, kind: StmtKind, span: Span) -> StmtId {
        self.stmts.push((kind, span));
        StmtId(self.stmts.len() as u32 - 1)
    }

    pub fn type_node(&mut self, node: TypeNode) -> TypeNodeId {
        self.type_nodes.push(node);
        TypeNodeId(self.type_nodes.len() as u32 - 1)
    }

    pub fn add_list<T: Into<u32>>(&mut self, items: impl IntoIterator<Item = T>) -> List {
        let start = self.lists.len() as u32;
        self.lists.extend(items.into_iter().map(Into::into));
        List { start, end: self.lists.len() as u32 }
    }

    pub fn add_path(&mut self, parts: impl IntoIterator<Item = Part>, global: bool) -> Path {
        let start = self.parts.len() as u32;
        self.parts.extend(parts);
        Path { start, end: self.parts.len() as u32, global }
    }

    pub fn scope(&mut self, kind: ScopeKind, parent: Option<ScopeId>, owner: Option<DeclId>) -> ScopeId {
        self.scopes.push(Scope {
            kind,
            parent,
            owner,
            names: Vec::new(),
            map: HashMap::default(),
            opened: Vec::new(),
            opened_by: Vec::new(),
            merges: false,
            unsure: false,
            local_object: None,
        });
        ScopeId(self.scopes.len() as u32 - 1)
    }

    pub(super) fn is_merged(&self, scope: ScopeId) -> bool {
        self.scope_of(scope).owner.is_none_or(|owner| self.decl(owner).flags.has(Flags::INLINE))
    }

    pub(super) fn open(&mut self, scope: ScopeId, inner: ScopeId, at: u32) {
        let merges = self.is_merged(inner);
        let here = &mut self.scopes[scope.0 as usize];
        if at != ARGUMENT_DEPENDENT && here.opened.last().is_some_and(|&(last, first)| last == inner && first <= at) {
            return;
        }
        here.opened.push((inner, at));
        here.merges |= merges;
        self.scopes[inner.0 as usize].opened_by.push((scope, at));
    }

    pub fn leave_open(&mut self, scope: ScopeId) {
        self.scopes[scope.0 as usize].unsure = true;
        self.has_open_space |= self.scope_of(scope).kind == ScopeKind::Namespace;
        if scope == Program::FILE {
            self.extent = Extent::Open;
        }
    }

    pub fn declare(&mut self, decl: Decl) -> DeclId {
        let id = DeclId(self.decls.len() as u32);
        if decl.name != Symbol::NONE {
            if decl.is_type() || decl.kind == DeclKind::Unsure {
                self.type_names.insert(decl.name);
            }
            self.scopes[decl.scope.0 as usize].add(decl.name, id);
            let around = &self.scopes[decl.scope.0 as usize];
            if around.kind == ScopeKind::Namespace && around.parent.is_some() {
                let holders = self.holders.entry(decl.name).or_default();
                if holders.last() != Some(&decl.scope) {
                    holders.push(decl.scope);
                }
            }
            self.has_open_space |= decl.kind == DeclKind::Namespace
                && matches!(self.tokens.names.text(decl.name), "std" | "vk" | "render" | "kernel");
        }
        self.decls.push(decl);
        id
    }

    pub fn forget(&mut self, first: usize) {
        self.overloads.get_mut().clear();
        for decl in &mut self.decls[first..] {
            (decl.kind, decl.name) = (DeclKind::Unsure, Symbol::NONE);
        }
    }

    pub fn declare_unsure(&mut self, scope: ScopeId, tokens: std::ops::Range<u32>) {
        for k in tokens {
            if let Some(name) = self.tokens.name(k).filter(|name| !name.is_reserved() && self.tokens.may_declare(k)) {
                let at = self.tokens.get(k).at;
                self.declare(Decl::new(DeclKind::Unsure, name, at, scope));
            }
        }
    }

    pub fn list<T: From<u32>>(&self, list: List) -> impl ExactSizeIterator<Item = T> + '_ {
        self.lists[list.start as usize..list.end as usize].iter().map(|&id| T::from(id))
    }

    pub fn path(&self, path: Path) -> &[Part] {
        &self.parts[path.start as usize..path.end as usize]
    }

    pub fn decl(&self, id: DeclId) -> &Decl {
        &self.decls[id.0 as usize]
    }

    pub fn scope_of(&self, id: ScopeId) -> &Scope {
        &self.scopes[id.0 as usize]
    }

    pub fn expr_kind(&self, id: ExprId) -> ExprKind {
        self.exprs[id.0 as usize].0
    }

    pub fn expr_span(&self, id: ExprId) -> Span {
        self.exprs[id.0 as usize].1
    }

    pub fn stmt_kind(&self, id: StmtId) -> StmtKind {
        self.stmts[id.0 as usize].0
    }

    pub fn node(&self, id: TypeNodeId) -> TypeNode {
        self.type_nodes[id.0 as usize]
    }

    pub fn bases_of(&self, decl: DeclId) -> &[Base] {
        let (start, end) = self.decl(decl).bases;
        &self.bases[start as usize..end as usize]
    }

    pub fn full_name(&self, decl: DeclId) -> String {
        let mut name = self.tokens.names.text(self.decl(decl).name).to_string();
        let mut scope = Some(self.decl(decl).scope);
        while let Some(at) = scope {
            let around = self.scope_of(at);
            if let (ScopeKind::Namespace | ScopeKind::Class | ScopeKind::Enum, Some(owner)) =
                (around.kind, around.owner)
            {
                name = format!("{}::{name}", self.tokens.names.text(self.decl(owner).name));
            }
            scope = around.parent;
        }
        name
    }
}

pub struct ProgramNames<'p> {
    pub program: &'p Program,
    pub library: &'p Library,
}

impl Names for ProgramNames<'_> {
    fn owner(&self, owner: Owner) -> String {
        match owner {
            Owner::Script(decl) => self.program.full_name(decl),
            Owner::Library(k) => self.library.type_name(k).to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::literal_ranges;

    pub fn empty() -> Program {
        assert!(literal_ranges("").is_ok());
        Program::new(Tokens::read("", "", &[]))
    }

    #[test]
    fn scopes_keep_every_declaration() {
        let mut program = empty();
        let names: Vec<Symbol> = (0..30).map(|k| program.tokens.names.add(&format!("n{}", k % 20))).collect();
        for &name in &names {
            program.declare(Decl::new(DeclKind::Variable, name, 0, Program::FILE));
        }
        let file = program.scope_of(Program::FILE);
        assert_eq!(file.decls().count(), 30);
        assert_eq!(file.named(names[3]).collect::<Vec<_>>(), [DeclId(3), DeclId(23)]);
        assert_eq!(file.named(names[15]).count(), 1);
        assert_eq!(file.named(Symbol::STD).count(), 0);
    }

    #[test]
    fn names_carry_their_scopes() {
        let mut program = empty();
        let (outer, inner) = (program.tokens.names.add("a"), program.tokens.names.add("S"));
        let space = program.declare(Decl::new(DeclKind::Namespace, outer, 0, Program::FILE));
        let scope = program.scope(ScopeKind::Namespace, Some(Program::FILE), Some(space));
        let class = program.declare(Decl::new(DeclKind::Class, inner, 0, scope));
        assert_eq!(program.full_name(class), "a::S");
        let list = program.add_list([space, class]);
        assert_eq!(program.list::<DeclId>(list).collect::<Vec<_>>(), [space, class]);
    }
}

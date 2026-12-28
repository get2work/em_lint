mod access;
mod bases;
mod body;
mod call;
mod cast;
mod condition;
mod constant;
mod constness;
mod convert;
mod deduce;
mod dotted;
mod in_place;
mod init;
mod instance;
mod interpret;
mod lambda;
mod library_call;
mod literal;
mod member;
mod name;
mod operator;
mod overload;
mod required;
mod resolve;
mod static_name;
mod subscript;
mod unread;

pub use bases::Relation;
pub use call::DELETED_OVERLOAD;
pub use init::{DELETED, DELETE_NOTHING, MAP_OF_POINTERS, NO_COPY};
pub use interpret::Fault;
pub use member::Member;
pub use overload::{Call, Choice, Rank};

use std::cell::{OnceCell, RefCell};
use std::rc::Rc;

use super::library::Library;
use super::problem::{Problem, Report};
use super::program::{DeclId, DeclKind, Flags, Found, Live, Program, ProgramNames, ScopeId, ScopeKind};
use super::quirks;
use super::render;
use super::syntax::{CastKind, ExprId, ExprKind};
use super::types::{ArgsId, Binding, Candidate, Overloads, QTy, SignatureId, TyKind, Types};
use super::words::{Op, Symbol};
use crate::base::{HashMap, HashSet, SpanIndex};

pub enum Answer<T> {
    Yes(T),
    /// Only for what the compiler refuses: it becomes an error.
    No,
    Unknown,
}

impl<T> Answer<T> {
    pub fn yes(self) -> Option<T> {
        match self {
            Answer::Yes(value) => Some(value),
            _ => None,
        }
    }

    pub fn is_no(&self) -> bool {
        matches!(self, Answer::No)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Object,
    Moved,
    Temporary,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Shape {
    Name,
    This,
    Field,
    Call,
    Index,
    Pointee,
    Literal,
    Cast,
    Computed,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Value {
    /// Never a reference.
    pub ty: QTy,
    pub place: Place,
    pub shape: Shape,
    pub expr: Option<ExprId>,
}

impl Value {
    pub const UNKNOWN: Value = Value { ty: QTy::UNKNOWN, place: Place::Temporary, shape: Shape::Computed, expr: None };

    pub fn temporary(ty: QTy, shape: Shape) -> Value {
        Value { ty, place: Place::Temporary, shape, expr: None }
    }

    pub fn object(ty: QTy, shape: Shape) -> Value {
        Value { ty, place: Place::Object, shape, expr: None }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Use {
    pub wanted: Option<QTy>,
    pub written: bool,
    pub assigned: bool,
    pub called: bool,
    pub address: bool,
    pub library_argument: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Init {
    Copy,
    Direct,
    Braces,
    Argument,
    Assign,
    Compound,
    Return,
    Element,
    Cast(CastKind),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Context {
    pub live: Live,
    pub behind_return: bool,
    pub function: Option<DeclId>,
    pub class: Option<DeclId>,
    pub this: Option<QTy>,
    pub lambda: Option<DeclId>,
    pub arguments: Option<ArgsId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Known<T> {
    Not,
    Asked,
    Yes(T),
}

/// How a function with several results was called: the compiler loses the types of the names bound to such a call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Several {
    InNamespace,
    Other,
    /// `auto copy = name;`
    Copied,
}

#[derive(Default)]
struct KnownSets(HashMap<(DeclId, usize, ArgsId), Vec<(Box<[DeclId]>, Overloads)>>);

impl KnownSets {
    fn get(&self, decls: &[DeclId], args: ArgsId) -> Option<Overloads> {
        let known = self.0.get(&(*decls.first()?, decls.len(), args))?;
        known.iter().find(|(own, _)| **own == *decls).map(|(_, set)| set.clone())
    }

    fn add(&mut self, decls: &[DeclId], args: ArgsId, set: &Overloads) {
        if let Some(&first) = decls.first().filter(|_| set.complete) {
            self.0.entry((first, decls.len(), args)).or_default().push((decls.into(), set.clone()));
        }
    }
}

type Counted = HashMap<DeclId, (Option<ExprId>, i128)>;

struct Special {
    class: DeclId,
    is_full: bool,
    is_closed: bool,
    args: Option<Vec<QTy>>,
    steps: u32,
    depth: u32,
}

pub struct Typer {
    pub program: Program,
    pub library: Library,
    pub types: Types,
    pub context: Context,
    pub reports: Vec<Report>,
    pub returned: Vec<(u32, Value)>,
    pub objects: HashMap<ExprId, Value>,
    pub bodies: HashMap<DeclId, QTy>,
    typeless: HashMap<DeclId, (Several, QTy)>,
    unseen: HashSet<DeclId>,
    unread_indexes: HashMap<ExprId, (Problem, [Value; 2])>,
    pub(super) late_operands: HashMap<u32, Problem>,
    pub(super) inactive_locals: HashSet<DeclId>,
    pub(super) local_guards: HashMap<DeclId, u32>,
    loop_parts: HashSet<DeclId>,
    tuple_parts: HashSet<DeclId>,
    alias_elements: HashSet<DeclId>,
    candidate_sets: KnownSets,
    function_sets: KnownSets,
    enumerators: HashMap<ScopeId, Counted>,
    specials: HashMap<DeclId, Vec<Special>>,
    pub(super) heads: OnceCell<Vec<u32>>,
    pub(super) unions: RefCell<HashMap<DeclId, Vec<(u32, u32)>>>,
    pub(super) calls: OnceCell<HashMap<Symbol, Vec<ExprId>>>,
    members: bases::Members,
    instances: instance::Instances,
    written_steps: Option<u32>,
    static_members: OnceCell<HashSet<Symbol>>,
    called_by_main: OnceCell<HashSet<Symbol>>,
    pub(super) named_outside: OnceCell<HashSet<Symbol>>,
    pub(super) sorted_exprs: OnceCell<Vec<ExprId>>,
    pub(super) constant_places: OnceCell<SpanIndex>,
    pub(super) loop_ranges: OnceCell<HashMap<DeclId, ExprId>>,
    /// The scopes of the classes with a field whose elements a method above it cannot hand on.
    pub(super) early_classes: Option<Rc<HashSet<ScopeId>>>,
    method_names: OnceCell<HashSet<Symbol>>,
    library_functions: HashMap<Symbol, bool>,
    pub(super) decls_by_name: OnceCell<HashMap<Symbol, Vec<DeclId>>>,
    pub(super) run_time_constants: HashMap<DeclId, bool>,
    computing: u32,
    interpreted: u32,
    asked: u32,
    condition_steps: u32,
    pub(super) unsatisfied: Option<QTy>,
    has_constraints: OnceCell<bool>,
    /// The name of a template parameter pack and how many arguments it takes.
    pack: Option<(Symbol, u32)>,
    /// What the pack stands for in one step of `(Number<T> && ...)`.
    pack_type: Option<QTy>,
    pub(super) asserts: OnceCell<Rc<HashMap<ScopeId, Vec<ExprId>>>>,
    values: Vec<Option<Value>>,
    declared: Vec<Known<QTy>>,
    signatures: Vec<Known<SignatureId>>,
}

impl Typer {
    pub fn new(program: Program, library: Library) -> Typer {
        Typer {
            written_steps: None,
            static_members: OnceCell::new(),
            called_by_main: OnceCell::new(),
            named_outside: OnceCell::new(),
            sorted_exprs: OnceCell::new(),
            constant_places: OnceCell::new(),
            loop_ranges: OnceCell::new(),
            early_classes: None,
            method_names: OnceCell::new(),
            library_functions: HashMap::default(),
            decls_by_name: OnceCell::new(),
            run_time_constants: HashMap::default(),
            computing: 0,
            interpreted: 0,
            asked: 0,
            condition_steps: 0,
            unsatisfied: None,
            has_constraints: OnceCell::new(),
            pack: None,
            pack_type: None,
            asserts: OnceCell::new(),
            values: vec![None; program.exprs.len()],
            declared: vec![Known::Not; program.decls.len()],
            signatures: vec![Known::Not; program.decls.len()],
            program,
            library,
            types: Types::default(),
            context: Context::default(),
            reports: Vec::new(),
            returned: Vec::new(),
            objects: HashMap::default(),
            bodies: HashMap::default(),
            typeless: HashMap::default(),
            unseen: HashSet::default(),
            unread_indexes: HashMap::default(),
            late_operands: HashMap::default(),
            inactive_locals: HashSet::default(),
            local_guards: HashMap::default(),
            loop_parts: HashSet::default(),
            tuple_parts: HashSet::default(),
            alias_elements: HashSet::default(),
            candidate_sets: KnownSets::default(),
            function_sets: KnownSets::default(),
            enumerators: HashMap::default(),
            specials: HashMap::default(),
            heads: OnceCell::new(),
            unions: RefCell::default(),
            calls: OnceCell::new(),
            members: bases::Members::default(),
            instances: instance::Instances::default(),
        }
    }

    /// Only the first call reports, and only its `usage` counts.
    pub fn value(&mut self, expr: ExprId, usage: Use) -> Value {
        if let Some(value) = self.values[expr.0 as usize] {
            return value;
        }
        let mut value = match self.program.expr_kind(expr) {
            ExprKind::Name { path, .. } => self.name_value(expr, path, usage),
            ExprKind::Literal(literal) => self.literal_value(literal),
            ExprKind::This => self.this_value(expr),
            ExprKind::Unary { op, value, postfix } => self.unary_value(expr, op, value, postfix, usage),
            ExprKind::Binary { op, left, right } => self.binary_value(expr, op, left, right),
            ExprKind::Assign { op, target, value } => {
                if op == Op::Assign {
                    self.skip_indexes(target, true);
                }
                self.assign_value(expr, op, target, value)
            }
            ExprKind::Conditional { test, yes, no } => self.conditional_value(expr, test, yes, no, usage),
            ExprKind::Call { callee, args } => self.call_value(expr, callee, args),
            ExprKind::Index { base, args } => self.index_value(expr, base, args, usage),
            ExprKind::Member { base, path, arrow } => self.member_value(expr, base, path, arrow, usage),
            ExprKind::Construct { ty, args, braces } => self.construct_value(expr, ty, args, braces),
            ExprKind::Cast { kind, ty, value } => self.cast_value(expr, kind, ty, value),
            ExprKind::Braces { .. } => self.braces_value(expr, usage),
            ExprKind::Lambda(function) => self.lambda_value(expr, function, usage),
            ExprKind::New { ty, args, braces, size } => self.new_value(expr, ty, args, braces, size),
            ExprKind::Delete { value, .. } => self.delete_value(expr, value),
            ExprKind::SizeOf => self.size_value(expr),
            ExprKind::Expand(_)
            | ExprKind::Designated { .. }
            | ExprKind::MemberInit { .. }
            | ExprKind::Capture { .. }
            | ExprKind::Requires { .. } => Value::UNKNOWN,
            ExprKind::Opaque => self.match_value(expr, usage),
        };
        value.expr = Some(expr);
        self.values[expr.0 as usize] = Some(value);
        value
    }

    /// Of `v[k] = x` the compiler checks the names in `v`, and `k` only in a local array and in `grid[k][0]`.
    fn skip_indexes(&mut self, target: ExprId, outermost: bool) {
        let ExprKind::Index { base, args } = self.program.expr_kind(target) else { return };
        self.skip_indexes(base, false);
        let is_qualified = matches!(self.program.expr_kind(base), ExprKind::Name { path, .. }
            if self.program.path(path).len() > 1);
        let count = self.reports.len();
        let object = self.value(base, Use { library_argument: outermost, ..Use::default() });
        self.refuse_index(base);
        let new = self.reports.split_off(count);
        let is_list = matches!(self.program.expr_kind(base), ExprKind::Binary { op: Op::Comma, .. });
        let names = |report: &Report| is_list || !is_qualified && render::rule_of(&report.problem) == "undeclared";
        self.reports.extend(new.into_iter().filter(names));
        let is_local = matches!(self.program.found(base, &self.library), Found::Decl(id)
            if !self.program.decl(id).flags.has(Flags::STATIC)
                && matches!(self.program.scope_of(self.program.decl(id).scope).kind, ScopeKind::Block | ScopeKind::Function));
        if (is_local || !outermost) && matches!(self.types.kind(object.ty.id), TyKind::Array(..)) {
            return;
        }
        let count = self.reports.len();
        for arg in self.program.list::<ExprId>(args).collect::<Vec<_>>() {
            self.value(arg, Use::default());
            self.refuse_index(arg);
        }
        self.reports.truncate(count);
    }

    pub fn declared(&mut self, decl: DeclId) -> QTy {
        match self.declared[decl.0 as usize] {
            Known::Yes(ty) => ty,
            Known::Asked => QTy::UNKNOWN,
            Known::Not => {
                self.declared[decl.0 as usize] = Known::Asked;
                let ty = self.declared_type(decl);
                self.declared[decl.0 as usize] = Known::Yes(ty);
                ty
            }
        }
    }

    pub fn set_declared(&mut self, decl: DeclId, ty: QTy) {
        self.declared[decl.0 as usize] = Known::Yes(ty);
    }

    pub fn signature(&mut self, decl: DeclId) -> Answer<SignatureId> {
        match self.signatures[decl.0 as usize] {
            Known::Yes(id) => Answer::Yes(id),
            Known::Asked => Answer::Unknown,
            Known::Not => {
                self.signatures[decl.0 as usize] = Known::Asked;
                let answer = self.declared_signature(decl);
                if let Answer::Yes(id) = answer {
                    self.signatures[decl.0 as usize] = Known::Yes(id);
                }
                answer
            }
        }
    }

    #[cfg(test)]
    pub fn set_signature(&mut self, decl: DeclId, id: SignatureId) {
        self.signatures[decl.0 as usize] = Known::Yes(id);
    }

    pub fn candidates(&mut self, decls: &[DeclId], args: &[QTy]) -> Overloads {
        if decls.len() <= overload::LINEAR {
            return self.candidates_of(decls, args);
        }
        let args_id = self.types.arguments(args);
        if let Some(known) = self.candidate_sets.get(decls, args_id) {
            return known;
        }
        let set = self.candidates_of(decls, args);
        self.candidate_sets.add(decls, args_id, &set);
        set
    }

    fn candidates_of(&mut self, decls: &[DeclId], args: &[QTy]) -> Overloads {
        let mut list = Vec::with_capacity(decls.len());
        for &id in decls {
            let Answer::Yes(signature) = self.signature(id) else { continue };
            let decl = self.program.decl(id);
            let scope = self.program.scope_of(decl.scope);
            let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class);
            let method = !matches!(decl.kind, DeclKind::Constructor | DeclKind::Lambda) && class.is_some();
            let first = class.map_or(0, |class| self.program.decl(class).templates.len());
            list.push(Candidate {
                on_object: method && !decl.flags.has(Flags::STATIC) && !decl.flags.has(Flags::FRIEND),
                explicit: decl.flags.has(Flags::EXPLICIT),
                first: first as u16,
                templates: decl.templates.len() as u16,
                signature: self.types.substitute_signature(signature, args),
                decl: Some(id),
                library: None,
            });
        }
        Overloads { complete: list.len() == decls.len(), list: list.into() }
    }

    #[cfg(test)]
    pub fn grow(&mut self) {
        self.values.resize(self.program.exprs.len(), None);
        self.declared.resize(self.program.decls.len(), Known::Not);
        self.signatures.resize(self.program.decls.len(), Known::Not);
    }

    #[cfg(test)]
    pub fn remember(&mut self, expr: ExprId, value: Value) {
        self.values[expr.0 as usize] = Some(value);
    }

    pub fn value_of(&self, ty: QTy, shape: Shape) -> Value {
        match self.types.referred(ty) {
            (ty, None) => Value::temporary(ty, shape),
            (ty, Some(Binding::Lvalue)) => Value::object(ty, shape),
            (ty, Some(Binding::Rvalue)) => Value { place: Place::Moved, ..Value::temporary(ty, shape) },
        }
    }

    pub fn expect(&mut self, from: &Value, to: QTy, how: Init, at: u32) -> bool {
        if !self.convert(from, to, how).is_no() {
            return true;
        }
        let problem = self.conversion_problem(from, to, how);
        self.report(at, problem, &[*from]);
        false
    }

    fn defer_field_operand(&mut self, at: u32, problem: Problem) {
        if self.context.this.is_some() && self.context.function.is_none() && self.context.lambda.is_none() {
            self.late_operands.insert(at, problem);
        }
    }

    pub fn report(&mut self, at: u32, problem: Problem, operands: &[Value]) -> bool {
        let loud = !quirks::silent(self, &problem, operands);
        if loud {
            let in_instance = self.context.live == Live::Always && self.context.arguments.is_some();
            self.reports.push(Report { at, live: self.context.live, in_instance, problem });
        }
        loud
    }

    pub fn start(&self, expr: ExprId) -> u32 {
        self.program.expr_span(expr).start
    }

    pub fn names(&self) -> ProgramNames<'_> {
        ProgramNames { program: &self.program, library: &self.library }
    }

    pub fn spell(&self, ty: QTy) -> String {
        self.types.spell(ty, &self.names())
    }

    fn has_library_function(&mut self, name: Symbol) -> bool {
        *self
            .library_functions
            .entry(name)
            .or_insert_with(|| self.library.has_function_somewhere(self.program.tokens.names.text(name)))
    }

    pub fn is_open(&self, ty: QTy) -> bool {
        self.types.is_open(ty) || self.types.is_generic(ty)
    }

    pub fn within<T>(&mut self, context: Context, run: impl FnOnce(&mut Typer) -> T) -> T {
        let old = std::mem::replace(&mut self.context, context);
        let result = run(self);
        self.context = old;
        result
    }
}

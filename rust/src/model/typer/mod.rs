mod access;
mod bases;
mod body;
mod call;
mod cast;
mod constant;
mod constness;
mod convert;
mod deduce;
mod init;
mod instance;
mod lambda;
mod library_call;
mod literal;
mod member;
mod name;
mod operator;
mod overload;
mod resolve;
mod subscript;
mod unread;

pub use bases::Relation;
pub use member::Member;
pub use overload::{Call, Choice, Rank};

use std::cell::OnceCell;

use super::library::Library;
use super::problem::{Problem, Report};
use super::program::{DeclId, DeclKind, Flags, Found, Live, Program, ProgramNames, ScopeKind};
use super::quirks;
use super::render;
use super::syntax::{CastKind, ExprId, ExprKind};
use super::types::{ArgsId, Binding, Candidate, Overloads, QTy, SignatureId, TyKind, Types};
use super::words::{Op, Symbol};
use crate::base::{HashMap, HashSet};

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
    loop_parts: HashSet<DeclId>,
    members: bases::Members,
    instances: instance::Instances,
    written_steps: Option<u32>,
    conversions: library_call::Conversions,
    static_members: OnceCell<HashSet<Symbol>>,
    called_by_main: OnceCell<HashSet<Symbol>>,
    pub(super) named_outside: OnceCell<HashSet<Symbol>>,
    pub(super) sorted_exprs: OnceCell<Vec<ExprId>>,
    pub(super) run_time_constants: HashMap<DeclId, bool>,
    values: Vec<Option<Value>>,
    declared: Vec<Known<QTy>>,
    signatures: Vec<Known<SignatureId>>,
}

impl Typer {
    pub fn new(program: Program, library: Library) -> Typer {
        Typer {
            written_steps: None,
            conversions: library_call::Conversions::default(),
            static_members: OnceCell::new(),
            called_by_main: OnceCell::new(),
            named_outside: OnceCell::new(),
            sorted_exprs: OnceCell::new(),
            run_time_constants: HashMap::default(),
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
            loop_parts: HashSet::default(),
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
            ExprKind::SizeOf => Value::temporary(QTy::number(super::types::Number::Uint64), Shape::Computed),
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
        let mut list = Vec::with_capacity(decls.len());
        for &id in decls {
            let Answer::Yes(signature) = self.signature(id) else { continue };
            let decl = self.program.decl(id);
            let scope = self.program.scope_of(decl.scope);
            let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class);
            let method = !matches!(decl.kind, DeclKind::Constructor | DeclKind::Lambda) && class.is_some();
            list.push(Candidate {
                on_object: method && !decl.flags.has(Flags::STATIC) && !decl.flags.has(Flags::FRIEND),
                explicit: decl.flags.has(Flags::EXPLICIT),
                first: class.map_or(0, |class| self.program.decl(class).templates.len() as u16),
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

    pub fn report(&mut self, at: u32, problem: Problem, operands: &[Value]) -> bool {
        let loud = !quirks::silent(self, &problem, operands);
        if loud {
            self.reports.push(Report { at, live: self.context.live, problem });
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

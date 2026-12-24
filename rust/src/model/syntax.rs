use super::program::{DeclId, ScopeId};
use super::types::{Binding, Number};
use super::words::{Op, Symbol};

macro_rules! ids {
    ($($name:ident)*) => { $(
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
        pub struct $name(pub u32);

        impl From<u32> for $name {
            fn from(id: u32) -> $name {
                $name(id)
            }
        }

        impl From<$name> for u32 {
            fn from(id: $name) -> u32 {
                id.0
            }
        }
    )* };
}
pub(super) use ids;

ids! { ExprId StmtId TypeNodeId }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct List {
    pub start: u32,
    pub end: u32,
}

impl List {
    pub fn len(self) -> usize {
        (self.end - self.start) as usize
    }

    pub fn is_empty(self) -> bool {
        self.start == self.end
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Path {
    pub start: u32,
    pub end: u32,
    pub global: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Part {
    pub name: Symbol,
    pub at: u32,
    pub args: Option<List>,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Constant {
    Int(i128),
    Float(f64),
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Literal {
    Number(Number, Option<Constant>),
    Text { wide: bool, length: u32 },
    Null,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CastKind {
    Static,
    Reinterpret,
    Const,
    Dynamic,
    Plain,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ExprKind {
    Name { path: Path, scope: ScopeId },
    Literal(Literal),
    This,
    Unary { op: Op, value: ExprId, postfix: bool },
    Binary { op: Op, left: ExprId, right: ExprId },
    Assign { op: Op, target: ExprId, value: ExprId },
    Conditional { test: ExprId, yes: ExprId, no: ExprId },
    Call { callee: ExprId, args: List },
    Index { base: ExprId, args: List },
    Member { base: ExprId, path: Path, arrow: bool },
    Construct { ty: TypeNodeId, args: List, braces: bool },
    Cast { kind: CastKind, ty: TypeNodeId, value: ExprId },
    Braces { items: List, designated: bool },
    Designated { name: Symbol, value: ExprId },
    MemberInit { path: Path, args: List, braces: bool },
    Lambda(DeclId),
    Capture { name: Option<Symbol>, by_reference: bool, value: Option<ExprId> },
    New { ty: TypeNodeId, args: Option<List>, braces: bool, size: Option<ExprId> },
    Delete { value: ExprId, array: bool },
    SizeOf,
    Requires { params: List, items: List },
    Expand(ExprId),
    Opaque,
}

/// Kept beside an `ExprKind::Opaque`, so that code without a rule for `match` passes over it.
#[derive(Clone, Debug)]
pub struct Match {
    pub test: ExprId,
    pub arms: Vec<Arm>,
}

#[derive(Clone, Copy, Debug)]
pub enum Arm {
    Value(ExprId),
    Block(StmtId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StmtKind {
    Local(List),
    Bindings { locals: List, value: ExprId },
    Expr(ExprId),
    Return(Option<ExprId>),
    Block(List),
    If { first: Option<StmtId>, test: Option<ExprId>, yes: StmtId, no: Option<StmtId>, constant: bool },
    While { first: Option<StmtId>, test: Option<ExprId>, body: StmtId },
    Do { body: StmtId, test: ExprId },
    For { first: Option<StmtId>, test: Option<ExprId>, step: Option<ExprId>, body: StmtId },
    Each { locals: List, bindings: bool, range: ExprId, body: StmtId },
    Switch { first: Option<StmtId>, test: Option<ExprId>, body: StmtId },
    Case(Option<ExprId>),
    Try { body: StmtId, handlers: List },
    Throw(Option<ExprId>),
    Defer(StmtId),
    Assert(ExprId),
    Quiet,
    Opaque,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeNode {
    Auto,
    Named { path: Path, scope: ScopeId },
    Const(TypeNodeId),
    Pointer(TypeNodeId),
    Reference(TypeNodeId, Binding),
    Array(TypeNodeId, Option<ExprId>),
    Function { result: TypeNodeId, params: List, variadic: bool },
    Decltype(ExprId),
    Value(ExprId),
    Opaque,
}

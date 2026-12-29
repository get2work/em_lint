use super::library::LibraryName;
use super::program::{DeclId, Live};
use super::typer::{Init, Typer, Value};
use super::types::{QTy, SignatureId};
use super::words::{Op, Symbol};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Script(DeclId),
    Library(LibraryName),
    Type(QTy),
    Value(Symbol),
}

pub type Silent = fn(&Typer, &Parts, &[Value]) -> bool;

#[derive(Debug)]
pub struct Kind {
    pub rule: &'static str,
    pub text: &'static str,
    pub live: &'static [Live],
    pub silent: Option<Silent>,
}

impl PartialEq for Kind {
    fn eq(&self, other: &Kind) -> bool {
        std::ptr::eq(self, other)
    }
}

impl Eq for Kind {}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Parts {
    pub names: [Symbol; 2],
    pub types: [Option<QTy>; 2],
    pub numbers: [i64; 2],
}

impl Default for Parts {
    fn default() -> Parts {
        Parts { names: [Symbol::NONE; 2], types: [None; 2], numbers: [0; 2] }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Problem {
    Arrow { base: QTy, arrow: bool, called: bool, library_argument: bool },
    NoMember { base: QTy, name: Symbol, call: bool },
    NotAClass { base: QTy, name: Symbol },
    FieldCalled { base: QTy, name: Symbol },
    MethodRead { base: QTy, name: Symbol },
    AmbiguousMember { base: QTy, name: Symbol },
    Private { class: DeclId, name: Symbol, access: AccessUse },
    NotCallable { ty: QTy, name: Symbol },
    Count { callee: Callee, member: Symbol, given: u16, least: u16, most: Option<u16> },
    Argument { callee: Callee, member: Symbol, index: u16, param: Symbol, from: QTy, to: QTy },
    NoOverload { callee: Callee, member: Symbol, given: u16 },
    Ambiguous { callee: Callee, member: Symbol },
    Convert { how: Init, from: QTy, to: QTy },
    Signature { from: SignatureId, to: SignatureId },
    Narrowing { from: QTy, to: QTy },
    TooMany { ty: QTy, given: u16, most: u16 },
    NoField { class: DeclId, name: Symbol },
    FieldOrder { name: Symbol },
    NoDefault { ty: QTy },
    Operand { op: Op, left: QTy, right: Option<QTy> },
    Comparison { pointer: QTy, number: QTy },
    Condition { ty: QTy },
    NoSubscript { base: QTy },
    Subscript { base: QTy, index: QTy, written: bool },
    Dereference { ty: QTy },
    Cast { from: QTy, to: QTy },
    Arms { yes: QTy, no: QTy },
    Iterate { ty: QTy },
    ConstWrite { name: Symbol },
    ConstCall { base: QTy, name: Symbol },
    ConstLost { from: QTy, to: QTy },
    BindTemporary { to: QTy },
    VoidValue,
    Other { kind: &'static Kind, parts: Parts },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AccessUse {
    Read,
    Call,
    PlainWrite,
    Write,
    Address,
}

#[derive(Clone, Copy, Debug)]
pub struct Report {
    pub at: u32,
    pub live: Live,
    pub in_instance: bool,
    pub local: Option<crate::base::LocalCheck>,
    pub problem: Problem,
}

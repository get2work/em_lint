use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt;
use std::hash::{BuildHasher, Hash, Hasher};
use std::ops::Deref;
use std::rc::Rc;

use crate::base::HashMap;

#[derive(Clone)]
pub enum Ty {
    Static(&'static str),
    Shared(Rc<str>),
}

impl Ty {
    pub const EMPTY: Ty = Ty::Static("");

    pub const fn of(text: &'static str) -> Ty {
        Ty::Static(text)
    }

    pub fn as_str(&self) -> &str {
        match self {
            Ty::Static(text) => text,
            Ty::Shared(text) => text,
        }
    }
}

impl Deref for Ty {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl Borrow<str> for Ty {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl AsRef<str> for Ty {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq for Ty {
    fn eq(&self, other: &Ty) -> bool {
        self.as_str() == other.as_str()
    }
}

impl PartialEq<str> for Ty {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Ty {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl Eq for Ty {}

impl PartialOrd for Ty {
    fn partial_cmp(&self, other: &Ty) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Ty {
    fn cmp(&self, other: &Ty) -> Ordering {
        self.as_str().cmp(other.as_str())
    }
}

impl Hash for Ty {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl Default for Ty {
    fn default() -> Ty {
        Ty::EMPTY
    }
}

impl fmt::Display for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl fmt::Debug for Ty {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

const COMMON: [&str; 21] = [
    "bool",
    "char",
    "wchar",
    "int8",
    "int16",
    "int32",
    "int64",
    "uint8",
    "uint16",
    "uint32",
    "uint64",
    "float32",
    "float64",
    "void",
    "auto",
    "std::string",
    "std::wstring",
    "std::string_view",
    "std::nullptr_t",
    "const char*",
    "std::string&",
];

impl From<&str> for Ty {
    fn from(text: &str) -> Ty {
        if text.is_empty() {
            return Ty::EMPTY;
        }
        match COMMON.iter().find(|name| **name == text) {
            Some(name) => Ty::Static(name),
            None => Ty::Shared(Rc::from(text)),
        }
    }
}

impl From<String> for Ty {
    fn from(text: String) -> Ty {
        Ty::from(text.as_str())
    }
}

#[derive(Clone, Debug)]
pub struct DValue {
    pub kind: Ty,
    pub lvalue: bool,
    pub konst: bool,
    pub decl_ref: Option<&'static str>,
    pub lambda: Option<Rc<DFunction>>,
    /// Left out of `==`: it only tells a diagnosed failure from an unknown value.
    pub rejected: bool,
}

impl DValue {
    pub fn unknown() -> DValue {
        DValue::new(Ty::EMPTY, false, false)
    }

    pub fn of(kind: impl Into<Ty>) -> DValue {
        DValue::new(kind, false, false)
    }

    pub fn new(kind: impl Into<Ty>, lvalue: bool, konst: bool) -> DValue {
        DValue { kind: kind.into(), lvalue, konst, decl_ref: Some(""), lambda: None, rejected: false }
    }

    pub(super) fn rejected() -> DValue {
        DValue { rejected: true, ..DValue::unknown() }
    }

    pub(super) fn bound(kind: Ty, konst: bool, decl_ref: Option<&'static str>) -> DValue {
        DValue { decl_ref, ..DValue::new(kind, true, konst) }
    }

    pub(super) fn from_lambda(func: Rc<DFunction>) -> DValue {
        DValue { lambda: Some(func), ..DValue::unknown() }
    }
}

impl Default for DValue {
    fn default() -> DValue {
        DValue::unknown()
    }
}

impl PartialEq for DValue {
    fn eq(&self, other: &DValue) -> bool {
        self.kind == other.kind
            && self.lvalue == other.lvalue
            && self.konst == other.konst
            && self.decl_ref == other.decl_ref
            && self.lambda == other.lambda
    }
}

impl Eq for DValue {}

impl Hash for DValue {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.kind.hash(state);
        (self.lvalue, self.konst, self.decl_ref).hash(state);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub struct DFunction {
    pub name: Ty,
    pub params: Rc<[Ty]>,
    pub names: Rc<[Ty]>,
    pub result: Ty,
    pub minimum: usize,
    pub variadic: bool,
    pub templates: Rc<[Ty]>,
    pub defaults: Rc<[Ty]>,
    pub body: (usize, usize),
    pub offset: usize,
}

impl DFunction {
    pub(super) fn takes(&self, count: usize) -> bool {
        self.minimum <= count && (self.variadic || count <= self.params.len())
    }
}

impl Hash for DFunction {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self.offset, self.minimum).hash(state);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DMatch {
    pub func: Rc<DFunction>,
    pub params: Rc<[Ty]>,
    pub result: Ty,
    pub bindings: Rc<[(Ty, Ty)]>,
}

impl DMatch {
    pub(super) fn plain(func: &Rc<DFunction>) -> DMatch {
        DMatch {
            func: Rc::clone(func),
            params: Rc::clone(&func.params),
            result: func.result.clone(),
            bindings: Rc::from([]),
        }
    }
}

pub type Fields = HashMap<Ty, Ty>;
pub type StructTable = HashMap<Ty, Rc<Fields>>;

pub trait Env {
    fn value(&self, name: &str) -> Option<DValue>;

    fn has(&self, name: &str) -> bool {
        self.value(name).is_some()
    }
}

pub trait Aliases {
    fn alias(&self, name: &str) -> Option<Ty>;
}

pub struct NoNames;

impl Env for NoNames {
    fn value(&self, _: &str) -> Option<DValue> {
        None
    }
}

impl Aliases for NoNames {
    fn alias(&self, _: &str) -> Option<Ty> {
        None
    }
}

impl<S: BuildHasher> Env for std::collections::HashMap<Ty, DValue, S> {
    fn value(&self, name: &str) -> Option<DValue> {
        self.get(name).cloned()
    }

    fn has(&self, name: &str) -> bool {
        self.contains_key(name)
    }
}

impl<S: BuildHasher> Aliases for std::collections::HashMap<Ty, Ty, S> {
    fn alias(&self, name: &str) -> Option<Ty> {
        self.get(name).cloned()
    }
}

pub type Known<'a> = &'a dyn Fn(&str) -> bool;
pub type Resolve<'a> = &'a mut dyn FnMut(&str, &[DValue], &[Ty]) -> DValue;

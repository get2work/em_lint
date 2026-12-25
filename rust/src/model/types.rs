use std::rc::Rc;

use super::library::LibraryName;
use super::program::DeclId;
use super::syntax::ExprId;
use crate::base::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TyId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct QTy {
    pub id: TyId,
    pub constant: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Number {
    Bool,
    Char,
    Wchar,
    Int8,
    Int16,
    Int32,
    Int64,
    Uint8,
    Uint16,
    Uint32,
    Uint64,
    Float32,
    Float64,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Owner {
    Script(DeclId),
    Library(u16),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Binding {
    Lvalue,
    Rvalue,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ArgsId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SignatureId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SetId(u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TyKind {
    Unknown,
    Void,
    Null,
    Number(Number),
    Enum(Owner),
    /// Library classes leave out arguments equal to their default, script classes keep them; else equal types get different ids.
    Class(Owner, ArgsId),
    Pointer(QTy),
    Array(QTy, Option<u64>),
    Reference(QTy, Binding),
    Function(SignatureId),
    Delegate(DeclId),
    Closure(DeclId),
    Functions(SetId),
    Braces(ExprId),
    /// The class's own parameters come first, then those of the member template.
    Parameter(u16),
    Constant(i64),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Signature {
    pub params: Box<[QTy]>,
    pub result: QTy,
    pub required: u16,
    pub variadic: bool,
    pub constant: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Candidate {
    pub signature: SignatureId,
    pub decl: Option<DeclId>,
    pub library: Option<LibraryName>,
    pub first: u16,
    pub templates: u16,
    pub explicit: bool,
    pub on_object: bool,
}

#[derive(Clone, Debug)]
pub struct Overloads {
    pub list: Rc<[Candidate]>,
    pub complete: bool,
}

impl Overloads {
    pub fn unknown() -> Overloads {
        Overloads { list: Rc::from([]), complete: false }
    }
}

#[derive(Clone, Copy)]
struct Marks {
    open: bool,
    generic: bool,
    parts: u32,
}

/// `using B = std::pair<A, A>; using C = std::pair<B, B>; ...` doubles with every line, and a template may call itself with `T*`.
const MOST_PARTS: u32 = 1000;

pub struct Types {
    kinds: Vec<TyKind>,
    marks: Vec<Marks>,
    ids: HashMap<TyKind, TyId>,
    args: Vec<Rc<[QTy]>>,
    args_ids: HashMap<Rc<[QTy]>, ArgsId>,
    signatures: Vec<Rc<Signature>>,
    signature_ids: HashMap<Rc<Signature>, SignatureId>,
    sets: Vec<Overloads>,
}

impl Number {
    pub const ALL: [Number; 13] = [
        Number::Bool,
        Number::Char,
        Number::Wchar,
        Number::Int8,
        Number::Int16,
        Number::Int32,
        Number::Int64,
        Number::Uint8,
        Number::Uint16,
        Number::Uint32,
        Number::Uint64,
        Number::Float32,
        Number::Float64,
    ];

    pub fn text(self) -> &'static str {
        const TEXTS: [&str; 13] = [
            "bool", "char", "wchar", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64",
            "float32", "float64",
        ];
        TEXTS[self as usize]
    }

    pub fn named(name: &str) -> Option<Number> {
        Some(match name {
            "int" | "int32_t" => Number::Int32,
            "float" => Number::Float32,
            "double" => Number::Float64,
            "wchar_t" => Number::Wchar,
            "int8_t" => Number::Int8,
            "int16_t" => Number::Int16,
            "int64_t" | "ptrdiff_t" | "intptr_t" => Number::Int64,
            "uint8_t" => Number::Uint8,
            "uint16_t" => Number::Uint16,
            "uint32_t" => Number::Uint32,
            "uint64_t" | "size_t" | "uintptr_t" => Number::Uint64,
            _ => return Number::ALL.into_iter().find(|number| number.text() == name),
        })
    }

    pub fn is_float(self) -> bool {
        matches!(self, Number::Float32 | Number::Float64)
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Number::Int8 | Number::Int16 | Number::Int32 | Number::Int64) || self.is_float()
    }

    pub fn bits(self) -> u32 {
        match self {
            Number::Bool => 1,
            Number::Char | Number::Int8 | Number::Uint8 => 8,
            Number::Wchar | Number::Int16 | Number::Uint16 => 16,
            Number::Int32 | Number::Uint32 | Number::Float32 => 32,
            Number::Int64 | Number::Uint64 | Number::Float64 => 64,
        }
    }
}

impl TyId {
    pub const UNKNOWN: TyId = TyId(0);
    pub const VOID: TyId = TyId(1);
    pub const NULL: TyId = TyId(2);

    pub const fn number(number: Number) -> TyId {
        TyId(3 + number as u32)
    }

    pub const fn plain(self) -> QTy {
        QTy { id: self, constant: false }
    }
}

impl QTy {
    pub const UNKNOWN: QTy = TyId::UNKNOWN.plain();
    pub const VOID: QTy = TyId::VOID.plain();
    pub const BOOL: QTy = TyId::number(Number::Bool).plain();
    pub const INT32: QTy = TyId::number(Number::Int32).plain();
    pub const INT64: QTy = TyId::number(Number::Int64).plain();

    pub const fn number(number: Number) -> QTy {
        TyId::number(number).plain()
    }

    pub fn is_unknown(self) -> bool {
        self.id == TyId::UNKNOWN
    }

    pub fn with_const(self, constant: bool) -> QTy {
        QTy { constant: self.constant || constant, ..self }
    }

    pub fn without_const(self) -> QTy {
        self.id.plain()
    }
}

pub enum Named {
    Type(TyKind),
    Class(Owner),
}

pub trait Names {
    fn owner(&self, owner: Owner) -> String;
}

impl Default for Types {
    fn default() -> Types {
        let mut types = Types {
            kinds: Vec::new(),
            marks: Vec::new(),
            ids: HashMap::default(),
            args: Vec::new(),
            args_ids: HashMap::default(),
            signatures: Vec::new(),
            signature_ids: HashMap::default(),
            sets: Vec::new(),
        };
        for kind in [TyKind::Unknown, TyKind::Void, TyKind::Null] {
            types.id(kind);
        }
        for number in Number::ALL {
            types.id(TyKind::Number(number));
        }
        types
    }
}

impl Types {
    pub fn id(&mut self, kind: TyKind) -> TyId {
        if let Some(&id) = self.ids.get(&kind) {
            return id;
        }
        let marks = self.marks_of(kind);
        if marks.parts > MOST_PARTS {
            return TyId::UNKNOWN;
        }
        let id = TyId(self.kinds.len() as u32);
        self.kinds.push(kind);
        self.marks.push(marks);
        self.ids.insert(kind, id);
        id
    }

    fn marks_of(&self, kind: TyKind) -> Marks {
        let mut marks = Marks { open: false, generic: false, parts: 1 };
        let mut add = |ty: QTy| {
            let inner = self.marks[ty.id.0 as usize];
            marks.open |= inner.open;
            marks.generic |= inner.generic;
            marks.parts = marks.parts.saturating_add(inner.parts);
        };
        match kind {
            TyKind::Unknown => marks.open = true,
            TyKind::Parameter(_) => marks.generic = true,
            TyKind::Pointer(ty) | TyKind::Array(ty, _) | TyKind::Reference(ty, _) => add(ty),
            TyKind::Class(_, args) => self.args(args).iter().copied().for_each(add),
            TyKind::Function(id) => {
                let signature = self.signature(id);
                signature.params.iter().copied().for_each(&mut add);
                add(signature.result);
            }
            _ => {}
        }
        marks
    }

    pub fn kind(&self, id: TyId) -> TyKind {
        self.kinds[id.0 as usize]
    }

    pub fn is_open(&self, ty: QTy) -> bool {
        self.marks[ty.id.0 as usize].open
    }

    pub fn is_generic(&self, ty: QTy) -> bool {
        self.marks[ty.id.0 as usize].generic
    }

    pub fn class(&mut self, owner: Owner, args: &[QTy]) -> TyId {
        let args = self.args_id(args);
        self.id(TyKind::Class(owner, args))
    }

    pub fn arguments(&mut self, args: &[QTy]) -> ArgsId {
        self.args_id(args)
    }

    fn args_id(&mut self, args: &[QTy]) -> ArgsId {
        if let Some(&id) = self.args_ids.get(args) {
            return id;
        }
        let id = ArgsId(self.args.len() as u32);
        let args: Rc<[QTy]> = args.into();
        self.args.push(Rc::clone(&args));
        self.args_ids.insert(args, id);
        id
    }

    pub fn args(&self, id: ArgsId) -> &Rc<[QTy]> {
        &self.args[id.0 as usize]
    }

    pub fn signature_id(&mut self, signature: Signature) -> SignatureId {
        if let Some(&id) = self.signature_ids.get(&signature) {
            return id;
        }
        let id = SignatureId(self.signatures.len() as u32);
        let signature = Rc::new(signature);
        self.signatures.push(Rc::clone(&signature));
        self.signature_ids.insert(signature, id);
        id
    }

    pub fn signature(&self, id: SignatureId) -> &Rc<Signature> {
        &self.signatures[id.0 as usize]
    }

    pub fn function_type(&mut self, id: SignatureId) -> QTy {
        let signature = Signature { constant: false, ..Signature::clone(self.signature(id)) };
        let required = signature.params.len() as u16;
        let id = self.signature_id(Signature { required, ..signature });
        self.id(TyKind::Function(id)).plain()
    }

    pub fn functions(&mut self, set: Overloads) -> TyId {
        let id = SetId(self.sets.len() as u32);
        self.sets.push(set);
        self.id(TyKind::Functions(id))
    }

    pub fn set(&self, id: SetId) -> &Overloads {
        &self.sets[id.0 as usize]
    }

    pub fn pointer(&mut self, to: QTy) -> QTy {
        self.id(TyKind::Pointer(to)).plain()
    }

    pub fn reference(&mut self, to: QTy, binding: Binding) -> QTy {
        let (to, binding) = match self.kind(to.id) {
            TyKind::Reference(inner, Binding::Lvalue) => (inner, Binding::Lvalue),
            TyKind::Reference(inner, Binding::Rvalue) => (inner, binding),
            _ => (to, binding),
        };
        self.id(TyKind::Reference(to, binding)).plain()
    }

    pub fn referred(&self, ty: QTy) -> (QTy, Option<Binding>) {
        match self.kind(ty.id) {
            TyKind::Reference(inner, binding) => (inner, Some(binding)),
            _ => (ty, None),
        }
    }

    pub fn substitute(&mut self, ty: QTy, args: &[QTy]) -> QTy {
        if !self.is_generic(ty) {
            return ty;
        }
        let new = match self.kind(ty.id) {
            TyKind::Parameter(k) => match args.get(k as usize) {
                Some(arg) => return arg.with_const(ty.constant),
                None => return ty,
            },
            TyKind::Pointer(inner) => TyKind::Pointer(self.substitute(inner, args)),
            TyKind::Array(inner, size) => TyKind::Array(self.substitute(inner, args), size),
            TyKind::Reference(inner, binding) => {
                let inner = self.substitute(inner, args);
                return self.reference(inner, binding);
            }
            TyKind::Class(owner, list) => {
                let list = Rc::clone(self.args(list));
                let list: Vec<QTy> = list.iter().map(|&arg| self.substitute(arg, args)).collect();
                TyKind::Class(owner, self.args_id(&list))
            }
            TyKind::Function(id) => TyKind::Function(self.substitute_signature(id, args)),
            _ => return ty,
        };
        QTy { id: self.id(new), constant: ty.constant }
    }

    pub fn substitute_signature(&mut self, id: SignatureId, args: &[QTy]) -> SignatureId {
        if args.is_empty() {
            return id;
        }
        let old = Rc::clone(self.signature(id));
        let params = old.params.iter().map(|&param| self.substitute(param, args)).collect();
        let result = self.substitute(old.result, args);
        self.signature_id(Signature { params, result, ..*old })
    }

    pub fn read(&mut self, text: &str, find: &dyn Fn(&str) -> Option<Named>) -> QTy {
        let mut reader = Reader { types: self, rest: text, find };
        let ty = reader.whole();
        reader.skip();
        if reader.rest.is_empty() {
            ty
        } else {
            QTy::UNKNOWN
        }
    }

    pub fn spell(&self, ty: QTy, names: &dyn Names) -> String {
        let front = |inner: String| if ty.constant { format!("const {inner}") } else { inner };
        match self.kind(ty.id) {
            TyKind::Unknown => front("?".to_string()),
            TyKind::Void => front("void".to_string()),
            TyKind::Null => front("nullptr".to_string()),
            TyKind::Number(number) => front(number.text().to_string()),
            TyKind::Enum(owner) => front(names.owner(owner)),
            TyKind::Delegate(decl) => front(names.owner(Owner::Script(decl))),
            TyKind::Class(owner, args) => {
                let args: Vec<String> = self.args(args).iter().map(|&arg| self.spell(arg, names)).collect();
                let name = names.owner(owner);
                front(if args.is_empty() { name } else { format!("{name}<{}>", args.join(", ")) })
            }
            TyKind::Pointer(to) => {
                let inner = self.spell(to, names);
                match (self.kind(to.id), inner.split_once(" (")) {
                    (TyKind::Function(_), Some((result, rest))) => format!("{result} (*)({rest}"),
                    _ => format!("{inner}*{}", if ty.constant { " const" } else { "" }),
                }
            }
            TyKind::Reference(to, Binding::Lvalue) => format!("{}&", self.spell(to, names)),
            TyKind::Reference(to, Binding::Rvalue) => format!("{}&&", self.spell(to, names)),
            TyKind::Array(of, size) => {
                format!("{}[{}]", self.spell(of, names), size.map_or(String::new(), |n| n.to_string()))
            }
            TyKind::Function(id) => {
                let signature = self.signature(id);
                let mut params: Vec<String> = signature.params.iter().map(|&param| self.spell(param, names)).collect();
                if signature.variadic {
                    params.push("...".to_string());
                }
                format!("{} ({})", self.spell(signature.result, names), params.join(", "))
            }
            TyKind::Closure(_) => "lambda".to_string(),
            TyKind::Functions(_) => "function".to_string(),
            TyKind::Braces(_) => "{...}".to_string(),
            TyKind::Parameter(k) => front(format!("T{k}")),
            TyKind::Constant(value) => value.to_string(),
        }
    }
}

struct Reader<'a> {
    types: &'a mut Types,
    rest: &'a str,
    find: &'a dyn Fn(&str) -> Option<Named>,
}

impl<'a> Reader<'a> {
    fn skip(&mut self) {
        self.rest = self.rest.trim_start();
    }

    fn take(&mut self, mark: &str) -> bool {
        self.skip();
        match self.rest.strip_prefix(mark) {
            Some(rest) => {
                self.rest = rest;
                true
            }
            None => false,
        }
    }

    fn name(&mut self) -> &'a str {
        self.skip();
        let mut end = 0;
        while let Some(c) = self.rest[end..].chars().next() {
            if c == '_' || c.is_alphanumeric() {
                end += c.len_utf8();
            } else if self.rest[end..].starts_with("::") {
                end += 2;
            } else {
                break;
            }
        }
        let (name, rest) = self.rest.split_at(end);
        self.rest = rest;
        name
    }

    fn word(&mut self, word: &str) -> bool {
        self.skip();
        let before = self.rest;
        if self.name() == word {
            return true;
        }
        self.rest = before;
        false
    }

    fn list(&mut self, close: &str) -> (Vec<QTy>, bool) {
        let (mut items, mut variadic) = (Vec::new(), false);
        while !self.take(close) {
            if self.take("...") {
                variadic = true;
            } else {
                items.push(self.whole());
            }
            if !self.take(",") && !self.rest.trim_start().starts_with(close) {
                self.rest = "!";
                break;
            }
        }
        (items, variadic)
    }

    fn whole(&mut self) -> QTy {
        self.skip();
        if self.rest.starts_with(|c: char| c.is_ascii_digit() || c == '-') {
            let end = self.rest[1..].find(|c: char| !c.is_ascii_digit()).map_or(self.rest.len(), |k| k + 1);
            let (digits, rest) = self.rest.split_at(end);
            self.rest = rest;
            return digits.parse().map_or(QTy::UNKNOWN, |value| self.types.id(TyKind::Constant(value)).plain());
        }
        let mut constant = self.word("const");
        let name = self.name();
        let args = if self.take("<") { self.list(">").0 } else { Vec::new() };
        let mut ty = self.named(name, &args);
        if self.rest.starts_with("::") {
            self.name();
            ty = QTy::UNKNOWN;
        }
        constant |= self.word("const");
        ty = ty.with_const(constant);
        loop {
            if self.take("&&") {
                ty = self.types.reference(ty, Binding::Rvalue);
            } else if self.take("&") {
                ty = self.types.reference(ty, Binding::Lvalue);
            } else if self.take("*") {
                ty = self.types.pointer(ty).with_const(self.word("const"));
            } else if self.take("[") {
                let digits = self.name();
                ty = self.types.id(TyKind::Array(ty, digits.parse().ok())).plain();
                if !self.take("]") {
                    self.rest = "!";
                }
            } else if self.take("(") {
                let pointer = self.take("*");
                if pointer && !(self.take(")") && self.take("(")) {
                    self.rest = "!";
                }
                let (params, variadic) = self.list(")");
                let required = params.len() as u16;
                let signature = Signature { params: params.into(), result: ty, required, variadic, constant: false };
                let id = self.types.signature_id(signature);
                ty = self.types.id(TyKind::Function(id)).plain();
                if pointer {
                    ty = self.types.pointer(ty);
                }
            } else {
                return ty;
            }
        }
    }

    fn named(&mut self, name: &str, args: &[QTy]) -> QTy {
        let plain = match name {
            "void" => Some(TyKind::Void),
            "std::nullptr_t" | "nullptr" => Some(TyKind::Null),
            _ => Number::named(name).map(TyKind::Number),
        };
        if let Some(kind) = plain {
            return self.types.id(kind).plain();
        }
        match (self.find)(name) {
            Some(Named::Type(kind)) => self.types.id(kind).plain(),
            Some(Named::Class(owner)) => self.types.class(owner, args).plain(),
            None => QTy::UNKNOWN,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Plain;

    impl Names for Plain {
        fn owner(&self, owner: Owner) -> String {
            match owner {
                Owner::Library(0) => "std::vector".to_string(),
                Owner::Library(1) => "std::string".to_string(),
                _ => "S".to_string(),
            }
        }
    }

    fn find(name: &str) -> Option<Named> {
        Some(match name {
            "std::vector" => Named::Class(Owner::Library(0)),
            "std::string" => Named::Class(Owner::Library(1)),
            "S" => Named::Class(Owner::Script(DeclId(7))),
            "T" => Named::Type(TyKind::Parameter(0)),
            _ => return None,
        })
    }

    #[test]
    fn reads_what_it_spells() {
        let mut types = Types::default();
        for text in [
            "int32",
            "const S&",
            "const char*",
            "const std::vector<std::string>&",
            "std::vector<std::vector<int8>>&&",
            "S* const",
            "const S* const*",
            "int32 (const char*, bool)",
            "void (...)",
            "int64[4]",
        ] {
            let ty = types.read(text, &find);
            assert_eq!(types.spell(ty, &Plain), text);
            assert!(!types.is_open(ty) && types.read(text, &find) == ty);
        }
        assert_eq!(types.read("int", &find), QTy::INT32);
        assert_eq!(types.read("S const&", &find), types.read("const S&", &find));
        let pointer = types.read("int32 (*)(int32)", &find);
        assert_eq!(types.spell(pointer, &Plain), "int32 (*)(int32)");
    }

    #[test]
    fn unknown_spreads() {
        let mut types = Types::default();
        for text in ["what", "std::vector<what>*", "void (what)", "std::vector<T>::type*", "int32 }"] {
            let ty = types.read(text, &find);
            assert!(types.is_open(ty), "{text}");
        }
    }

    #[test]
    fn substitutes() {
        let mut types = Types::default();
        let (generic, wanted) =
            (types.read("const std::vector<T>&", &find), types.read("const std::vector<S*>&", &find));
        let pointer = types.read("S*", &find);
        assert!(types.is_generic(generic));
        assert_eq!(types.substitute(generic, &[pointer]), wanted);
        assert_eq!(types.substitute(generic, &[]), generic);
        let (forward, lvalue) = (types.read("T&&", &find), types.read("S&", &find));
        assert_eq!(types.substitute(forward, &[lvalue]), lvalue);
        let function = types.read("T (const T&)", &find);
        let result = types.substitute(function, &[QTy::INT32]);
        assert_eq!(types.spell(result, &Plain), "int32 (const int32&)");
    }
}

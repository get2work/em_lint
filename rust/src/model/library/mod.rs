use std::cell::RefCell;
use std::rc::Rc;

use super::typer::Answer;
use super::types::{Candidate, Named, Overloads, Owner, QTy, Signature, TyId, TyKind, Types};
use super::words::Op;
use crate::base::{HashMap, HashSet};

const DATA: &str = include_str!("data.txt");

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum LibraryName {
    Function(u16),
    Type(u16),
    Constant(u16),
    Enumerator(u16, u16),
    Namespace(u16),
}

type Operand = (QTy, u8, u8);
type OperatorCall = (Op, Operand, Option<Operand>);

#[derive(Clone, Copy)]
pub enum Chosen {
    One(QTy),
    Const,
    Nothing,
    Unknown,
}

pub enum LibraryMember {
    Field(QTy),
    Methods(Overloads),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TypeForm {
    Class,
    Enum { scoped: Option<bool> },
    Other,
}

#[derive(Clone, Copy, Debug)]
struct Row {
    name: &'static str,
    proven: bool,
    templates: &'static str,
    params: &'static str,
    result: &'static str,
    marks: &'static str,
}

impl Row {
    fn read(name: &'static str, mut next: impl FnMut() -> &'static str) -> Row {
        Row { name, proven: next() == "+", templates: next(), params: next(), result: next(), marks: next() }
    }

    fn has(&self, mark: char) -> bool {
        self.marks.contains(mark)
    }
}

struct LibraryType {
    name: &'static str,
    form: TypeForm,
    complete: bool,
    params: &'static str,
    base: &'static str,
    fields: Vec<(&'static str, &'static str)>,
    enumerators: Vec<&'static str>,
    templates: Vec<&'static str>,
    rows: Vec<Row>,
    answered: &'static str,
    refused: &'static str,
}

struct Function {
    name: &'static str,
    rows: Vec<Row>,
    strict: &'static str,
}

pub struct Library {
    types: Vec<LibraryType>,
    functions: Vec<Function>,
    constants: Vec<(&'static str, &'static str)>,
    namespaces: Vec<(&'static str, bool)>,
    names: HashMap<&'static str, LibraryName>,
    refused: HashSet<&'static str>,
    // Their types belong to the `Types` of the first call: one library serves one typer.
    functions_made: RefCell<HashMap<u16, Overloads>>,
    members_made: RefCell<HashMap<(TyId, &'static str), Overloads>>,
    pub(super) operators_chosen: RefCell<HashMap<OperatorCall, Chosen>>,
}

impl Library {
    pub fn load() -> Library {
        let mut library = Library {
            types: Vec::new(),
            functions: Vec::new(),
            constants: Vec::new(),
            namespaces: Vec::new(),
            names: HashMap::default(),
            refused: HashSet::default(),
            functions_made: RefCell::default(),
            members_made: RefCell::default(),
            operators_chosen: RefCell::default(),
        };
        for line in DATA.lines() {
            library.line(line);
        }
        library
    }

    fn line(&mut self, line: &'static str) {
        let mut parts = line.split('\t');
        let kind = parts.next().unwrap_or("");
        let mut next = || parts.next().unwrap_or("");
        let name = next();
        match kind {
            "N" => {
                self.names.insert(name, LibraryName::Namespace(self.namespaces.len() as u16));
                self.namespaces.push((name, next() == "+"));
            }
            "V" => {
                self.names.insert(name, LibraryName::Constant(self.constants.len() as u16));
                self.constants.push((name, next()));
            }
            "A" => {
                if let Some(&found) = self.names.get(next()) {
                    self.names.insert(name, found);
                }
            }
            "X" => {
                self.refused.insert(name);
            }
            "C" | "E" | "T" => {
                let mark = next();
                let form = match (kind, mark) {
                    ("C", _) => TypeForm::Class,
                    ("E", "s") => TypeForm::Enum { scoped: Some(true) },
                    ("E", "u") => TypeForm::Enum { scoped: Some(false) },
                    ("E", _) => TypeForm::Enum { scoped: None },
                    _ => TypeForm::Other,
                };
                self.names.insert(name, LibraryName::Type(self.types.len() as u16));
                self.types.push(LibraryType {
                    name,
                    form,
                    complete: kind == "E" || mark == "+",
                    params: next(),
                    base: next(),
                    fields: Vec::new(),
                    enumerators: Vec::new(),
                    templates: Vec::new(),
                    rows: Vec::new(),
                    answered: "",
                    refused: "",
                });
            }
            "S" => {
                if let Some(&LibraryName::Function(k)) = self.names.get(name) {
                    self.functions[k as usize].strict = next();
                }
            }
            "K" => {
                if let Some(&LibraryName::Type(k)) = self.names.get(name) {
                    self.types[k as usize].answered = next();
                    self.types[k as usize].refused = next();
                }
            }
            "F" => {
                let row = Row::read(name, next);
                if self.functions.last().is_none_or(|last| last.name != name) {
                    self.names.insert(name, LibraryName::Function(self.functions.len() as u16));
                    self.functions.push(Function { name, rows: Vec::new(), strict: "" });
                }
                if let Some(last) = self.functions.last_mut() {
                    last.rows.push(row);
                }
            }
            _ => {
                let Some(owner) = self.types.last_mut() else { return };
                match kind {
                    "f" => owner.fields.push((name, next())),
                    "e" => owner.enumerators.push(name),
                    "t" => owner.templates.push(name),
                    _ => owner.rows.push(Row::read(name, next)),
                }
            }
        }
    }

    pub fn find(&self, name: &str) -> Option<LibraryName> {
        if let Some(&found) = self.names.get(name) {
            return Some(found);
        }
        let (front, last) = name.rsplit_once("::")?;
        let owner = match self.names.get(front)? {
            LibraryName::Type(k) => *k,
            LibraryName::Namespace(_) if front == "vk" => match self.names.get("vk::codes")? {
                LibraryName::Type(k) => *k,
                _ => return None,
            },
            _ => return None,
        };
        let k = self.types[owner as usize].enumerators.iter().position(|one| *one == last)?;
        Some(LibraryName::Enumerator(owner, k as u16))
    }

    /// In a template the compiler takes `z` for known, because of `vk::z`.
    pub fn is_known_somewhere(&self, name: &str) -> bool {
        self.names.keys().any(|known| known.rsplit("::").next() == Some(name)) || self.has_enumerator(name)
    }

    pub(super) fn scoped_enumerator(&self, name: &str) -> bool {
        self.types.iter().any(|owner| {
            matches!(owner.form, TypeForm::Enum { scoped: Some(true) }) && owner.enumerators.contains(&name)
        })
    }

    pub(super) fn namespace_enumerator(&self, name: &str) -> Option<(&'static str, LibraryName)> {
        let mut owners = self.types.iter().filter(|owner| owner.enumerators.contains(&name));
        let owner = owners.next()?;
        let (space, _) = owner.name.rsplit_once("::")?;
        if owners.next().is_some() || owner.form != (TypeForm::Enum { scoped: Some(false) }) {
            return None;
        }
        if !self.is_complete(self.find(space)?) {
            return None;
        }
        let value @ LibraryName::Enumerator(..) = self.find(&format!("{space}::{name}"))? else { return None };
        (self.find(&format!("{}::{name}", owner.name)) == Some(value)).then_some((space, value))
    }

    pub fn has_enumerator(&self, name: &str) -> bool {
        self.types.iter().any(|one| one.enumerators.contains(&name))
    }

    pub fn is_complete(&self, name: LibraryName) -> bool {
        match name {
            LibraryName::Namespace(k) => self.namespaces[k as usize].1,
            LibraryName::Type(k) => self.types[k as usize].complete,
            _ => false,
        }
    }

    pub fn is_refused(&self, name: &str) -> bool {
        self.refused.contains(name)
    }

    pub fn bases(&self, k: u16) -> Option<Vec<u16>> {
        let class = &self.types[k as usize];
        match self.names.get(class.base) {
            Some(&LibraryName::Type(base)) => Some(vec![base]),
            _ => (class.complete && class.base.is_empty()).then(Vec::new),
        }
    }

    pub fn is_exception(&self, k: u16) -> bool {
        let class = &self.types[k as usize];
        class.name == "std::exception"
            || matches!(self.names.get(class.base), Some(&LibraryName::Type(base)) if self.is_exception(base))
    }

    /// Only for the bases scripts derive from, of which every member is known.
    pub fn lacks(&self, k: u16, name: &str) -> bool {
        let class = &self.types[k as usize];
        let is_weak = class.name == "std::enable_shared_from_this";
        if !is_weak && !self.is_exception(k) || name.starts_with("__") || class.name.rsplit("::").next() == Some(name) {
            return false;
        }
        let is_member =
            class.fields.iter().any(|&(own, _)| own == name) || class.rows.iter().any(|row| row.name == name);
        let of_base = |bases: Vec<u16>| bases.into_iter().all(|base| self.lacks(base, name));
        !is_member && (is_weak || self.bases(k).is_some_and(of_base))
    }

    /// Whether the compiler refuses such a use of the class: only then may "it has none" be reported.
    pub fn is_answered(&self, k: u16, usage: &str) -> bool {
        self.types[k as usize].answered.split(' ').any(|one| one == usage)
    }

    /// `form` is operator and kind of the other operand, as in `+=:i`.
    pub fn refuses(&self, k: u16, form: &str) -> bool {
        self.types[k as usize].refused.split(' ').any(|one| one == form)
    }

    /// Some functions of the host refuse a scoped enum or a function as a number, the others a `vec2`.
    pub fn is_strict(&self, k: u16, kind: &str, first: bool) -> bool {
        match self.functions[k as usize].strict {
            "enums" => kind == "enum",
            strict => first && strict == kind,
        }
    }

    pub fn refuses_delegate(&self, k: u16, index: usize) -> bool {
        let function = &self.functions[k as usize];
        let Some(positions) = function.strict.strip_prefix("delegate ") else { return false };
        function.rows.len() == 1 && positions.split(' ').any(|n| n.parse::<usize>() == Ok(index + 1))
    }

    pub fn type_name(&self, k: u16) -> &'static str {
        self.types[k as usize].name
    }

    pub fn function_name(&self, k: u16) -> &'static str {
        self.functions[k as usize].name
    }

    pub fn form(&self, k: u16) -> TypeForm {
        self.types[k as usize].form
    }

    pub fn parameter_count(&self, k: u16) -> (usize, Option<usize>) {
        let params = self.types[k as usize].params;
        let all = class_params(params).count();
        let required = params.split(',').filter(|param| !param.is_empty() && !param.contains(['=', '.'])).count();
        (required, if params.contains("...") { None } else { Some(all) })
    }

    pub fn has_function(&self, name: &str) -> bool {
        matches!(self.names.get(name), Some(LibraryName::Function(_)))
    }

    pub fn has_function_somewhere(&self, name: &str) -> bool {
        let is_function = |found: &LibraryName| matches!(found, LibraryName::Function(_));
        self.names.iter().any(|(known, found)| is_function(found) && known.rsplit("::").next() == Some(name))
    }

    pub fn read(&self, text: &str, types: &mut Types) -> QTy {
        self.read_with(text, &Form::NONE, &[], types)
    }

    fn read_with(&self, text: &str, class: &Form, own: &[&str], types: &mut Types) -> QTy {
        types.read(text, &|name| {
            if name == "Self" {
                return class.itself.map(Named::Type);
            }
            let place = |list: &[&str]| list.iter().position(|one| *one == name);
            if let Some(k) = place(&class.params).or_else(|| place(own).map(|k| k + class.params.len())) {
                return Some(Named::Type(TyKind::Parameter(k as u16)));
            }
            self.type_named(name)
        })
    }

    fn class_form(&self, k: u16, args: &[QTy], types: &mut Types) -> Form {
        let text = self.types[k as usize].params;
        let id = types.class(Owner::Library(k), args);
        let itself = Some(types.kind(id));
        if text.contains("...") {
            return Form { itself, ..Form::NONE };
        }
        let mut form = Form { itself, params: class_params(text).collect(), args: args.to_vec() };
        for param in text.split(',').skip(args.len()) {
            let ty = param.split_once('=').map_or(QTy::UNKNOWN, |(_, ty)| self.read_with(ty, &form, &[], types));
            form.args.push(types.substitute(ty, args));
        }
        form
    }

    pub fn type_named(&self, name: &str) -> Option<Named> {
        let Some(LibraryName::Type(k)) = self.names.get(name).copied() else { return None };
        match self.types[k as usize].form {
            TypeForm::Class => Some(Named::Class(Owner::Library(k))),
            TypeForm::Enum { .. } => Some(Named::Type(TyKind::Enum(Owner::Library(k)))),
            TypeForm::Other => None,
        }
    }

    pub fn constant(&self, name: LibraryName, types: &mut Types) -> QTy {
        match name {
            LibraryName::Constant(k) => self.read(self.constants[k as usize].1, types),
            LibraryName::Enumerator(k, _) => types.id(TyKind::Enum(Owner::Library(k))).plain(),
            _ => QTy::UNKNOWN,
        }
    }

    pub fn functions(&self, k: u16, types: &mut Types) -> Overloads {
        if let Some(made) = self.functions_made.borrow().get(&k) {
            return made.clone();
        }
        let function = &self.functions[k as usize];
        let list: Vec<Candidate> =
            function.rows.iter().map(|row| self.candidate(row, &Form::NONE, LibraryName::Function(k), types)).collect();
        let set = Overloads { complete: function.rows.iter().all(|row| row.proven), list: Rc::from(list) };
        self.functions_made.borrow_mut().insert(k, set.clone());
        set
    }

    pub fn member(&self, k: u16, args: &[QTy], name: &str, types: &mut Types) -> Answer<LibraryMember> {
        let class = &self.types[k as usize];
        let is_owned_array = class.name.ends_with("_ptr")
            && args.first().is_some_and(|ty| matches!(types.kind(ty.id), TyKind::Array(..)));
        if is_owned_array {
            return Answer::Unknown;
        }
        if let Some((_, ty)) = class.fields.iter().find(|(own, _)| *own == name) {
            let form = self.class_form(k, args, types);
            let ty = self.read_with(ty, &form, &[], types);
            return Answer::Yes(LibraryMember::Field(types.substitute(ty, &form.args)));
        }
        if name == "<conversion>" && class.answered.is_empty() {
            return Answer::Unknown;
        }
        let mut rows = class.rows.iter().filter(|row| row.name == name).peekable();
        if rows.peek().is_none() {
            if class.templates.contains(&name) {
                return Answer::Unknown;
            }
            return match self.bases(k).as_deref() {
                Some([base]) if name != "<constructor>" => self.member(*base, &[], name, types),
                Some([]) => Answer::No,
                _ if self.lacks(k, name) => Answer::No,
                _ => Answer::Unknown,
            };
        }
        let key = (types.class(Owner::Library(k), args), rows.peek().map_or("", |row| row.name));
        if let Some(made) = self.members_made.borrow().get(&key) {
            return Answer::Yes(LibraryMember::Methods(made.clone()));
        }
        let form = self.class_form(k, args, types);
        let mut complete = true;
        let list: Vec<Candidate> = rows
            .map(|row| {
                complete &= row.proven;
                self.candidate(row, &form, LibraryName::Type(k), types)
            })
            .collect();
        let set = Overloads { list: Rc::from(list), complete };
        self.members_made.borrow_mut().insert(key, set.clone());
        Answer::Yes(LibraryMember::Methods(set))
    }

    pub fn constructors(&self, k: u16, args: &[QTy], types: &mut Types) -> Overloads {
        match self.member(k, args, "<constructor>", types) {
            Answer::Yes(LibraryMember::Methods(set)) => set,
            _ => Overloads::unknown(),
        }
    }

    fn candidate(&self, row: &Row, class: &Form, library: LibraryName, types: &mut Types) -> Candidate {
        let own: Vec<&str> = class_params(row.templates).collect();
        let mut required = 0;
        let mut params = Vec::new();
        for param in row.params.split('|').filter(|param| !param.is_empty()) {
            let ty = param.trim_end_matches('=');
            params.push(self.read_with(ty, class, &own, types));
            if ty == param {
                required = params.len() as u16;
            }
        }
        let signature = Signature {
            params: params.into(),
            result: self.read_with(row.result, class, &own, types),
            required,
            variadic: row.has('v'),
            constant: row.has('c'),
        };
        let id = types.signature_id(signature);
        Candidate {
            signature: if class.args.is_empty() { id } else { types.substitute_signature(id, &class.args) },
            decl: None,
            library: Some(library),
            first: class.params.len() as u16,
            templates: own.len() as u16,
            explicit: row.has('x'),
            on_object: matches!(library, LibraryName::Type(_)) && row.name != "<constructor>" && !row.has('s'),
        }
    }
}

struct Form {
    itself: Option<TyKind>,
    params: Vec<&'static str>,
    args: Vec<QTy>,
}

impl Form {
    const NONE: Form = Form { itself: None, params: Vec::new(), args: Vec::new() };
}

fn class_params(text: &str) -> impl Iterator<Item = &str> {
    text.split(',')
        .filter(|name| !name.is_empty())
        .map(|name| name.split_once('=').map_or(name, |(name, _)| name).trim_end_matches('.'))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::types::Names;

    #[test]
    fn finds_names_and_members() {
        let library = Library::load();
        let mut types = Types::default();
        assert!(matches!(library.find("std::vector"), Some(LibraryName::Type(_))));
        assert!(matches!(library.find("vk::a"), Some(LibraryName::Enumerator(..))));
        assert!(matches!(library.find("ui_anchor::left"), Some(LibraryName::Enumerator(..))));
        assert_eq!(library.find("std::vectr"), None);
        let ints = library.read("std::vector<int32>", &mut types);
        let TyKind::Class(Owner::Library(k), args) = types.kind(ints.id) else { panic!() };
        let args = Rc::clone(types.args(args));
        let Answer::Yes(LibraryMember::Methods(set)) = library.member(k, &args, "push_back", &mut types) else {
            panic!()
        };
        assert!(set.complete && set.list.len() == 2);
        let first = types.signature(set.list[0].signature).params[0];
        assert_eq!(first, library.read("const int32&", &mut types));
        assert!(matches!(library.member(k, &args, "set_size", &mut types), Answer::No));
    }

    fn members(library: &Library, types: &mut Types, class: &str, name: &str) -> Option<(Vec<String>, bool)> {
        let ty = library.read(class, types);
        let TyKind::Class(Owner::Library(k), args) = types.kind(ty.id) else { panic!("{class}") };
        let args = Rc::clone(types.args(args));
        let Answer::Yes(LibraryMember::Methods(set)) = library.member(k, &args, name, types) else { return None };
        let list = set.list.iter().map(|one| {
            let signature = Rc::clone(types.signature(one.signature));
            let params: Vec<String> = signature.params.iter().map(|&ty| types.spell(ty, &Plain(library))).collect();
            let result = types.spell(signature.result, &Plain(library));
            let mark = if one.explicit { "explicit " } else { "" };
            format!("{mark}{} from {}: {result}", params.join(", "), signature.required)
        });
        Some((list.collect(), set.complete))
    }

    struct Plain<'a>(&'a Library);

    impl Names for Plain<'_> {
        fn owner(&self, owner: Owner) -> String {
            match owner {
                Owner::Library(k) => self.0.type_name(k).to_string(),
                Owner::Script(_) => String::new(),
            }
        }
    }

    #[test]
    fn members_fit_their_class() {
        let library = Library::load();
        let mut types = Types::default();
        let mut one = |class: &str, name: &str| members(&library, &mut types, class, name);
        let sub = one("std::string", "substr").unwrap();
        assert_eq!(sub, (vec!["int64, int64 from 0: std::string".to_string()], true));
        let sizes = one("std::vector<int32>", "<constructor>").unwrap().0;
        assert!(sizes.contains(&"explicit int64 from 1: void".to_string()), "{sizes:?}");
        assert!(sizes.contains(&"const std::vector<int32>& from 1: void".to_string()));
        let owned = one("std::unique_ptr<int32>", "<constructor>").unwrap().0;
        assert!(owned.contains(&"std::unique_ptr<int32>&& from 1: void".to_string()), "{owned:?}");
        assert!(owned.contains(&"int32*, const std::default_delete<int32>& from 2: void".to_string()));
        assert!(one("std::unique_ptr<int32[]>", "get").is_none());
        let next = one("std::map<int32, bool>", "find").unwrap().0;
        assert_eq!(next[0], "const int32& from 1: std::map_iterator<int32, bool>");
        assert_eq!(one("std::out_of_range", "what").unwrap().0, ["from 0: const char*"].map(|text| format!(" {text}")));
    }

    #[test]
    fn a_type_with_an_unknown_part_is_not_proof() {
        let library = Library::load();
        assert!(library.is_refused("std::cout") && !library.is_refused("std::sort"));
        let base = |name| {
            let Some(LibraryName::Type(k)) = library.find(name) else { panic!("{name}") };
            library.bases(k).map(|bases| bases.into_iter().map(|k| library.type_name(k)).collect::<Vec<_>>())
        };
        assert_eq!(base("std::out_of_range"), Some(vec!["std::logic_error"]));
        assert_eq!(base("std::string"), Some(vec![]));
    }

    #[test]
    fn every_type_is_read_or_unknown() {
        let library = Library::load();
        let mut types = Types::default();
        let (mut open, mut all) = (0, 0);
        for k in 0..library.functions.len() {
            for one in library.functions(k as u16, &mut types).list.iter() {
                let signature = Rc::clone(types.signature(one.signature));
                all += 1;
                open += usize::from(signature.params.iter().any(|&param| types.is_open(param)));
            }
        }
        assert!(all > 1000 && open * 5 < all, "{open} of {all}");
    }
}

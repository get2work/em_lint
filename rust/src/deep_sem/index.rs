use std::borrow::Cow;
use std::cell::RefCell;
use std::rc::Rc;

use crate::api::{api_bare_names, global_imports, resolve, Arity};
use crate::base::patterns::{CALL_HEAD, TYPE_BODY, TYPE_DECL};
use crate::base::{byte_at, trim_space, trim_space_start, HashMap, HashSet, OrderedMap, Unit};
use crate::calls::{calls_namespace_functions, CALLS_NUMERIC};
use crate::deep_expr::deep_split;
use crate::flow::{matching_bracket, skip_space, word_here};

use super::decl::{ds_alias, ds_fields, ds_identity, ds_signature, ds_type, ds_value, Identity};
use super::log::Log;
use super::scan::{
    count_word, has_other_directive, has_using_namespace, has_word, last_name, opens_namespace, operator_at,
    specialization, template_call, template_open, word_end, Marks,
};
use super::scope::Root;
use super::types::{DFunction, StructTable, Ty};
use super::DeepInput;

const ALIASES: [(&str, &str); 16] = [
    ("int", "int32"),
    ("float", "float32"),
    ("double", "float64"),
    ("wchar_t", "wchar"),
    ("size_t", "uint64"),
    ("ptrdiff_t", "int64"),
    ("intptr_t", "int64"),
    ("uintptr_t", "uint64"),
    ("int8_t", "int8"),
    ("int16_t", "int16"),
    ("int32_t", "int32"),
    ("int64_t", "int64"),
    ("uint8_t", "uint8"),
    ("uint16_t", "uint16"),
    ("uint32_t", "uint32"),
    ("uint64_t", "uint64"),
];
const PRELUDE: [&str; 5] = ["void", "std::string", "std::wstring", "std::string_view", "std::nullptr_t"];

pub(super) type Overloads = OrderedMap<Identity, Vec<Rc<DFunction>>>;

pub(super) struct Model<'u> {
    pub unit: &'u Unit,
    pub text: &'u str,
    pub raw: &'u str,
    pub input: &'u DeepInput<'u>,
    pub marks: Marks,
    pub may_hold_keys: bool,
    pub known: HashSet<Ty>,
    pub canonical: HashSet<Ty>,
    pub structs: StructTable,
    pub validation_types: StructTable,
    pub functions: OrderedMap<Ty, Overloads>,
    pub starts: HashMap<usize, usize>,
    pub specializations: HashMap<(Ty, Vec<Ty>), Rc<DFunction>>,
    pub binary: HashSet<u8>,
    pub open_operators: bool,
    pub bare_api: HashSet<&'u str>,
    pub api_ranges: HashMap<Ty, Cow<'static, [Arity]>>,
    pub blocked: HashSet<Ty>,
    pub invalid: HashSet<Ty>,
    pub initializers: Vec<(usize, usize)>,
    pub closed: bool,
    pub aliases: Root<Ty>,
    pub globals: Root<super::types::DValue>,
}

impl<'u> Model<'u> {
    pub fn is_api(&self, name: &str) -> bool {
        (self.input.api)(name) || self.bare_api.contains(name)
    }

    pub fn build(unit: &'u Unit, input: &'u DeepInput<'u>, log: &mut Log<'u>) -> Model<'u> {
        let text: &str = &unit.text;
        let closed = input.api_present
            && !input.bundle_errors
            && unit.files.len() == 1
            && !["import", "namespace", "using", "enum"].iter().any(|word| has_word(text, word))
            && !has_other_directive(text);
        let mut model = Model {
            unit,
            text,
            raw: &unit.source_text,
            input,
            marks: Marks::new(text),
            may_hold_keys: text.contains("__deep_"),
            known: CALLS_NUMERIC.iter().chain(&PRELUDE).map(|name| Ty::of(name)).collect(),
            canonical: HashSet::default(),
            structs: StructTable::default(),
            validation_types: StructTable::default(),
            functions: OrderedMap::new(),
            starts: HashMap::default(),
            specializations: HashMap::default(),
            binary: HashSet::default(),
            open_operators: false,
            bare_api: api_bare_names(Some(unit)),
            api_ranges: HashMap::default(),
            blocked: HashSet::default(),
            invalid: HashSet::default(),
            initializers: Vec::new(),
            closed,
            aliases: RefCell::new(ALIASES.iter().map(|&(name, kind)| (Ty::of(name), Ty::of(kind))).collect()),
            globals: RefCell::default(),
        };
        let mut operators = Operators::default();
        for (pos, statement) in unit.statements() {
            let head = trim_space(statement);
            if !head.is_empty() {
                let pos = pos + statement.len() - trim_space_start(statement).len();
                model.declare(pos, head, &mut operators, log);
            }
        }
        // A hidden friend, member, import or unsupported overload makes the free set incomplete.
        model.open_operators =
            operators.count != count_word(text, "operator") || has_word(text, "import") || has_using_namespace(text);
        if !model.open_operators && !operators.any_type {
            let closed = model.structs.iter().filter(|(name, _)| !operators.types.contains(*name));
            model.validation_types = closed.map(|(name, fields)| (name.clone(), Rc::clone(fields))).collect();
        }
        model.blocked.extend(model.known.iter().cloned());
        model.canonical = model.known.clone();
        let understood = model.aliases.get_mut().iter().filter(|(_, kind)| !kind.is_empty());
        model.known.extend(understood.map(|(name, _)| name.clone()));
        model.find_api_collisions();
        model.check_redeclarations(log);
        model
    }

    fn declare(&mut self, pos: usize, head: &str, operators: &mut Operators, log: &mut Log) {
        let whole = (pos, pos + head.len());
        if word_here(head, 0, "static_assert") {
            self.initializers.push(whole);
            return;
        }
        let known = |name: &str| self.known.contains(name);
        let aliases = self.aliases.get_mut();
        if let Some(alias) = ds_alias(head, aliases, &known) {
            aliases.extend(alias);
            return;
        }
        if let Some(found) = TYPE_BODY.match_(head) {
            let (name, end) = (found.get(1).unwrap_or(""), found.end());
            if !head[..end].contains(':') && head.ends_with('}') {
                let own = |other: &str| other == name || known(other);
                if let Some(fields) = ds_fields(&head[end..head.len() - 1], aliases, &own) {
                    self.structs.insert(Ty::from(name), Rc::new(fields));
                    self.known.insert(Ty::from(name));
                }
            }
            return;
        }
        if opens_namespace(head) {
            self.blocked.extend(calls_namespace_functions(head).into_iter().map(Ty::from));
            operators.any_type |= has_word(head, "operator");
            log.skip(pos, "namespace scope");
            return;
        }
        if word_here(head, 0, "using") {
            log.skip(pos, "using directive");
            if let Some((_, name)) = head.rsplit_once("::") {
                self.blocked.insert(Ty::from(trim_space(name)));
            }
            return;
        }
        let prefix = template_open(head);
        let start = prefix.map_or(0, |open| matching_bracket(head, open, b'<', b'>', head.len()) + 1);
        let rest = head.get(start..).unwrap_or("");
        if prefix.is_some() {
            let word = skip_space(rest, 0, rest.len());
            if &rest[word..word_end(rest, word, rest.len())] == "requires" {
                let until = &rest[..rest.find('{').unwrap_or(rest.len())];
                self.blocked.extend(CALL_HEAD.find_iter(until).filter_map(|call| call.get(1)).map(Ty::from));
                log.skip(pos, "constrained overload");
                return;
            }
        }
        let call = rest.find('(').filter(|&at| !rest[..at].contains('=') || rest[..at].contains("operator"));
        let Some(opening) = call.map(|at| start + at) else {
            if prefix.is_some() {
                log.skip(pos, "non-function template");
            } else if !TYPE_DECL.is_match(head) {
                self.initializers.push(whole);
            }
            return;
        };
        let operator = operator_at(&head[..opening]);
        if operator.is_none() && has_word(&head[..opening], "operator") {
            log.skip(pos, "unsupported user operator");
            return;
        }
        let closing = matching_bracket(head, opening, b'(', b')', head.len());
        let args = &head[opening + 1..closing.max(opening + 1)];
        let mut tail = skip_space(head, closing + 1, head.len());
        let has_body = |tail: usize| byte_at(head, tail) == b'{' && head.ends_with('}');
        let body = |tail: usize| (pos + tail + 1, pos + head.len() - 1);
        if let Some(found) = specialization(&head[..opening]) {
            let types = deep_split(found.types).unwrap_or_default();
            let types: Vec<Ty> = types.into_iter().map(|item| ds_type(item, aliases, &known)).collect();
            let understood = !types.is_empty() && types.iter().all(|kind| !kind.is_empty()) && has_body(tail);
            let func = understood
                .then(|| ds_signature(found.head, args, aliases, &known, body(tail), pos + found.name_at))
                .flatten();
            if let Some(func) = func {
                self.starts.insert(func.offset, func.body.0);
                self.specializations.insert((func.name.clone(), types), Rc::new(func));
            } else {
                self.blocked.insert(Ty::from(found.name));
                log.skip(pos, "unsupported specialization");
            }
            return;
        }
        let name = match operator {
            Some((word, at)) => Some((word, &head[at..at + 1])),
            None => last_name(&head[..opening]).map(|(start, end)| (start, &head[start..end])),
        };
        let Some((name_at, name)) = name.filter(|&(at, _)| at > 0) else {
            if prefix.is_some() || head.ends_with('}') {
                log.skip(pos, "unsupported declarator");
                self.blocked.extend(template_call(rest).map(Ty::from));
            } else {
                self.initializers.push(whole);
            }
            return;
        };
        if word_here(head, tail, "noexcept") {
            tail = skip_space(head, tail + 8, head.len());
        }
        let defined = has_body(tail);
        let func = (defined || tail == head.len())
            .then(|| {
                let body = if defined { body(tail) } else { (0, 0) };
                ds_signature(&head[..opening], args, aliases, &known, body, pos + name_at)
            })
            .flatten();
        if operator.is_some() {
            let Some(func) = func.as_ref().filter(|f| f.params.len() == 2 && f.minimum == 2 && !f.variadic) else {
                log.skip(pos, "unsupported binary operator");
                return;
            };
            self.binary.extend(name.bytes());
            operators.count += 1;
            if func.templates.is_empty() {
                operators.types.extend(func.params.iter().map(|kind| ds_value(kind, false).kind));
            } else {
                operators.any_type = true;
            }
        }
        let Some(func) = func else {
            self.blocked.insert(Ty::from(name));
            log.skip(pos, "unsupported function signature");
            return;
        };
        if defined {
            self.starts.insert(func.offset, func.body.0);
        }
        self.functions.or_default(func.name.clone()).or_default(ds_identity(&func)).push(Rc::new(func));
    }

    fn find_api_collisions(&mut self) {
        let collisions: Vec<Ty> = self.functions.keys().filter(|name| self.is_api(name)).cloned().collect();
        if collisions.is_empty() {
            return;
        }
        let (imports, none) = (global_imports(self.unit), Default::default());
        for name in collisions {
            match resolve(&name, &imports, &none) {
                Some(ranges) => {
                    self.api_ranges.insert(name, ranges);
                }
                None => {
                    self.blocked.insert(name);
                }
            }
        }
    }

    fn check_redeclarations(&mut self, log: &mut Log) {
        for group in self.functions.values().flat_map(|groups| groups.values()) {
            let (first, mut defined) = (&group[0], self.starts.contains_key(&group[0].offset));
            for func in &group[1..] {
                if !func.templates.is_empty() {
                    if func.minimum < first.minimum {
                        let message = format!("default argument for `{}` added after its first declaration", func.name);
                        log.emit(func.offset, "template", message);
                        self.invalid.insert(func.name.clone());
                        break;
                    }
                } else if self.starts.contains_key(&func.offset) {
                    if defined {
                        let message = format!("duplicate definition of `{}` with the same parameter types", func.name);
                        log.emit(func.offset, "overload", message);
                        break;
                    }
                    defined = true;
                }
            }
        }
    }
}

#[derive(Default)]
struct Operators {
    count: usize,
    types: HashSet<Ty>,
    any_type: bool,
}

use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::marker::PhantomData;
use std::sync::Mutex;

use super::defaults::is_used_default;
#[cfg(all(feature = "model", feature = "decl"))]
use super::defaults::parameter_list;
use super::dependence::{declared_type, Dependence};
use super::methods::method_prototype_calls;
use super::prototypes::prototype_calls;
use super::roles::{
    bracket_closer, declares, enclosing, expression_use, is_declared_inside, name_role, unknown_values, Role,
};
use super::text::{chars_forward, declarator_shapes, in_directive, last_word, names_in, shown, space_start};
#[cfg(feature = "api")]
use crate::api::{is_api_type, is_global_name, is_host_enumerator, is_key_name, METHODS, NAMESPACES};
use crate::base::opinion::{
    has_open_argument, is_in_template, is_received_by, is_unsure, names_a_declaration, names_an_object,
};
use crate::base::{
    byte_at, called_bodies, chars_back, closing_paren, constexpr_arms, discardable_spans, dll_attribute,
    generic_bodies, has_entry_point, head_is_extern, in_span, innermost, is_space, is_word_char, masked, merge_spans,
    prototype_heads, py_rstrip, py_strip, scopes_of, span_index, statement_start, trim, word_end, BraceScope, Finding,
    HashMap, HashSet, OrderedMap, ScopeKind, SpanIndex, State, StripError, Text, TextIndex, Unit, ACCESS_METHOD,
    ADDRESS_ARG, EXPRESSION_WORDS, KEYWORDS, NUMERIC, PROTOTYPE,
};
use crate::flow::{
    call_at, dead_code, first_word, in_default_argument, lambda_definitions, matching_bracket, paren_end, rebound,
    skip_space, visible_everywhere, word_here, word_index,
};
use crate::members::is_always_given;
use crate::patterns;

patterns! {
    BRACKET_BINDING = [r"\bauto\s*(?:const\s*)?[&*]*\s*\[([^\]]*)\]"];
    ANY_ENUM_BODY = [r"\benum\s+(?:(?:class|struct)\s+)?(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}"];
    SCOPED_ENUM_BODY = [r"\benum\s+(?:class|struct)\s+(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}"];
    USING_ENUM = [r"\busing\s+enum\b"];
    ALIGNED_TYPE = [
        r"\b(?:struct|class|union)\s+(?:alignas\s*\((?:[^()]|\([^()]*\))*\)\s*)+([A-Za-z_]\w*)"
    ];
    NESTED_TYPE_NAME = [r">\s*::\s*[A-Za-z_]\w*\s*[*&]+\s*([A-Za-z_]\w*)\s*[=;,)]"];
    NAMESPACE_NAME = [r"\bnamespace\s+([A-Za-z_]\w*)"];
    OPENED_STD = [r"\busing\s+namespace\s+(?:::\s*)?std\s*;"];
    USED_NAME = [r"\busing\s+(?:enum\s+)?(?:::\s*)?(?:[A-Za-z_]\w*\s*::\s*)+([A-Za-z_]\w*)\s*;"];
    OPEN_LOOKUP: M = [r"\busing\s+namespace\b|^[ \t]*import\b"];
}

const OPERATOR_WORDS: [&str; 11] =
    ["and", "and_eq", "bitand", "bitor", "compl", "not", "not_eq", "or", "or_eq", "xor", "xor_eq"];

pub fn is_whole_program(unit: &Unit) -> bool {
    #[cfg(all(feature = "model", feature = "decl"))]
    return crate::base::tokens::Facts::of(unit).is_complete();
    #[cfg(not(all(feature = "model", feature = "decl")))]
    return has_entry_point(unit) && !OPEN_LOOKUP.is_match(&unit.text);
}

/// An unused template or a discarded arm: the compiler looks up only the names that depend on nothing.
pub(super) fn in_unused_code(unit: &Unit, state: &State, at: usize) -> bool {
    let dead = dead_code(unit, state);
    if dead.is_discarded(at) || dead.is_uninstantiated(at) {
        return true;
    }
    let outer = lambdas_around(unit, at).filter(|lambda| lambda.generic).map(|lambda| lambda.start).min();
    outer.is_some_and(|start| start > 0 && dead.is_uninstantiated(start - 1))
}

struct Lambda {
    start: usize,
    body: usize,
    stop: usize,
    generic: bool,
    outer: Option<usize>,
}

struct Lambdas(Vec<Lambda>);

impl TextIndex for Lambdas {
    fn build(text: &Text) -> Lambdas {
        let mut out: Vec<Lambda> = Vec::new();
        for one in lambda_definitions(text, 0, text.len()) {
            let mut outer = out.len().checked_sub(1);
            while let Some(k) = outer.filter(|&k| out[k].stop < one.start) {
                outer = out[k].outer;
            }
            out.push(Lambda { start: one.start, body: one.body, stop: one.stop, generic: one.generic, outer });
        }
        Lambdas(out)
    }
}

fn lambdas_before(unit: &Unit, at: usize) -> &[Lambda] {
    let lambdas = &unit.text.index::<Lambdas>().0;
    &lambdas[..lambdas.partition_point(|lambda| lambda.start < at)]
}

fn lambdas_around(unit: &Unit, at: usize) -> impl Iterator<Item = &Lambda> {
    let lambdas = lambdas_before(unit, at);
    let chain = std::iter::successors(lambdas.len().checked_sub(1), |&k| lambdas[k].outer);
    chain.map(|k| &lambdas[k]).filter(move |lambda| at < lambda.stop)
}

pub(super) fn class_around(unit: &Unit, at: usize) -> Option<&BraceScope> {
    let scopes = scopes_of(&unit.text);
    innermost(scopes, at).map(|k| &scopes[k]).filter(|scope| scope.kind == ScopeKind::Type)
}

fn is_directly_in_class(unit: &Unit, at: usize) -> bool {
    class_around(unit, at).is_some()
}

/// `int32 a = nope; S() : a(1) { }`: the compiler never looks at the value.
pub fn in_unread_initializer(unit: &Unit, at: usize) -> bool {
    let text = unit.text.as_str();
    let scopes = scopes_of(&unit.text);
    let (mut around, mut place) = (innermost(scopes, at), at);
    while let Some(k) = around.filter(|&k| scopes[k].kind != ScopeKind::Type) {
        (around, place) = (scopes[k].parent, scopes[k].open);
    }
    let Some(class) = around.map(|k| &scopes[k]) else { return false };
    let start = statement_start(&unit.text, place).max(class.open + 1);
    let field = text.get(start..place).unwrap_or("");
    let before = match field.find('=') {
        Some(assign) => field[..assign].trim_end(),
        None if place < at && !field.contains('(') => field.trim_end(),
        None => return false,
    };
    let name = last_word(before);
    !name.is_empty() && is_always_given(&unit.text, start + before.len() - name.len(), name)
}

fn accessor_around(unit: &Unit, at: usize) -> Option<&str> {
    let text = unit.text.as_str();
    let scopes = scopes_of(&unit.text);
    let mut around = innermost(scopes, at);
    while let Some(k) = around {
        around = scopes[k].parent;
        let word = last_word(text[..scopes[k].open].trim_end());
        if let Some(outer) = around.filter(|_| matches!(word, "get" | "set")) {
            let head = statement_before(&unit.text, scopes[outer].open);
            if head.split(|c| !is_word_char(c)).any(|word| word == "property") {
                return Some(word);
            }
        }
    }
    None
}

/// Names a class template keeps unread although an object of it exists: in accessors and in the values of statics.
fn in_lazy_member(unit: &Unit, at: usize) -> bool {
    let is_static = is_directly_in_class(unit, at)
        && statement_before(&unit.text, at)
            .split_once('=')
            .is_some_and(|(head, _)| head.split(|c| !is_word_char(c)).any(|word| word == "static"));
    is_static || accessor_around(unit, at).is_some()
}

fn in_unread_operand(unit: &Unit, at: usize) -> bool {
    let (text, mut end) = (unit.text.as_str(), at);
    while let Some(open) = enclosing(unit, end).filter(|&open| byte_at(text, open) == b'(') {
        let before = text[..open].trim_end();
        let is_result = || {
            before.strip_suffix("decltype").is_some_and(|before| before.trim_end().ends_with("->"))
                && statement_before(&unit.text, open).starts_with("template")
        };
        if last_word(before) == "explicit" || is_result() {
            return true;
        }
        end = open;
    }
    false
}

/// `if constexpr (sizeof(x) > 4) { nope(1); }` in a generic lambda, where only a call decides.
pub fn in_open_arm(unit: &Unit, at: usize) -> bool {
    let arms = constexpr_arms(&unit.text);
    let mut generic = lambdas_around(unit, at).filter(|lambda| lambda.generic);
    generic.any(|lambda| {
        arms.iter().any(|arm| arm.live != Some(true) && lambda.body < arm.start && arm.start <= at && at < arm.end)
    })
}

pub(super) fn skips_names(unit: &Unit, state: &State, at: usize) -> bool {
    let (dead, unused) = (dead_code(unit, state), in_unused_code(unit, state, at));
    let in_generic_lambda = || lambdas_around(unit, at).any(|lambda| lambda.generic);
    !dead.looks_up_names(at) && !(unused && in_generic_lambda())
        || in_unread_default(unit, state, at)
        || in_lambda_head(unit, at) && !in_default_argument(unit, at)
        || is_directly_in_class(unit, at)
            && dead.in_member_initializer(unit, at)
            && (!dead.in_class_template(at) || dead.in_unused_class_template(at))
        || in_unread_initializer(unit, at)
        || in_unread_operand(unit, at)
        || in_open_arm(unit, at)
        || dead.in_class_template(at) && in_lazy_member(unit, at)
        || if unused { in_unread_part(unit, at) } else { in_assigned_index(unit, at) }
}

#[cfg(all(feature = "model", feature = "decl"))]
pub(super) fn in_generic_lambda(unit: &Unit, at: usize) -> bool {
    lambdas_around(unit, at).any(|lambda| lambda.generic)
}

pub fn in_unread_default(unit: &Unit, state: &State, at: usize) -> bool {
    default_argument_at(unit, at).is_some_and(|at| !is_used_default(unit, state, at))
}

#[derive(Default)]
struct DefaultsAround(Mutex<HashMap<usize, Option<usize>>>);

fn default_argument_at(unit: &Unit, at: usize) -> Option<usize> {
    if in_default_argument(unit, at) {
        return Some(at);
    }
    let known = &unit.cached(DefaultsAround::default).0;
    let (mut passed, mut found) = (Vec::new(), None);
    for start in lambdas_around(unit, at).map(|lambda| lambda.start) {
        if let Some(&answer) = known.lock().expect("no panic").get(&start) {
            found = answer;
            break;
        }
        passed.push(start);
        if in_default_argument(unit, start) {
            found = Some(start);
            break;
        }
    }
    known.lock().expect("no panic").extend(passed.into_iter().map(|start| (start, found)));
    found
}

struct Outward<Q>(Mutex<HashMap<usize, bool>>, PhantomData<fn() -> Q>);

fn ask_outward<Q: 'static>(unit: &Unit, at: usize, ask: impl Fn(usize) -> Option<bool>) -> bool {
    let known = &unit.cached(|| Outward::<Q>(Mutex::default(), PhantomData)).0;
    let text = unit.text.as_str();
    let (mut end, mut passed, mut found) = (at, Vec::new(), false);
    while let Some(open) = enclosing(unit, end).filter(|&open| matches!(byte_at(text, open), b'(' | b'[')) {
        let answer = known.lock().expect("no panic").get(&open).copied();
        if let Some(answer) = answer {
            found = answer;
            break;
        }
        passed.push(open);
        if let Some(answer) = ask(open) {
            found = answer;
            break;
        }
        end = open;
    }
    if !passed.is_empty() {
        known.lock().expect("no panic").extend(passed.into_iter().map(|open| (open, found)));
    }
    found
}

/// The compiler never looks at the index in `v[nope] = 1;` unless `v` is a built-in array.
pub fn in_assigned_index(unit: &Unit, at: usize) -> bool {
    struct AssignedIndex;
    let text = unit.text.as_str();
    let close = |open: usize| {
        bracket_closer(unit, open).unwrap_or_else(|| matching_bracket(text, open, b'[', b']', text.len()))
    };
    ask_outward::<AssignedIndex>(unit, at, |open| {
        if byte_at(text, open) == b'[' {
            let mut next = close(open) + 1;
            loop {
                next = skip_space(text, next, text.len());
                match byte_at(text, next) {
                    b'[' => next = close(next) + 1,
                    b')' => next += 1,
                    _ => break,
                }
            }
            if byte_at(text, next) == b'=' && byte_at(text, next + 1) != b'=' {
                return Some(!is_array(unit, open));
            }
        }
        None
    })
}

fn is_array(unit: &Unit, open: usize) -> bool {
    let text = unit.text.as_str();
    let name = last_word(text[..open].trim_end());
    let mut declared = word_index(&unit.text).sites(name).filter(|&at| declares(unit, at, name.len())).peekable();
    declared.peek().is_some() && declared.all(|at| byte_at(text, skip_space(text, at + name.len(), text.len())) == b'[')
}

/// In unused code these parts keep even plain names unread: `decltype`, `noexcept`, captures and array bounds.
fn in_unread_part(unit: &Unit, at: usize) -> bool {
    struct UnreadPart;
    let text = unit.text.as_str();
    ask_outward::<UnreadPart>(unit, at, |open| {
        let before = text[..open].trim_end();
        let word = last_word(before);
        if byte_at(text, open) == b'(' && matches!(word, "decltype" | "noexcept") {
            return Some(true);
        }
        let is_bound = || name_role(unit, before.len() - word.len(), word.len()) == Role::Binding;
        if byte_at(text, open) == b'['
            && (word.is_empty() && !before.ends_with([']', ')']) || !word.is_empty() && is_bound())
        {
            return Some(true);
        }
        None
    })
}

/// The compiler reads the types in a default argument before any call, but for a constructor only those behind `new`.
#[cfg(all(feature = "model", feature = "decl"))]
pub(super) fn in_plain_default(unit: &Unit, state: &State, at: usize) -> bool {
    let dead = dead_code(unit, state);
    in_default_argument(unit, at)
        && !dead.is_generic(at)
        && !in_unused_code(unit, state, at)
        && parameter_list(unit, at).is_some_and(|open| {
            !unit.text[..open].trim_end().ends_with(']')
                && !statement_before(&unit.text, open).starts_with("template")
                && (last_word(unit.text[..at].trim_end()) == "new" || !super::defaults::heads_a_constructor(unit, open))
        })
}

#[cfg(feature = "api")]
pub(super) fn listed_method(name: &str) -> bool {
    static NAMES: std::sync::OnceLock<HashSet<&str>> = std::sync::OnceLock::new();
    NAMES.get_or_init(|| METHODS.iter().map(|method| method.name).collect()).contains(name)
}

fn statement_before(text: &Text, at: usize) -> &str {
    let start = statement_start(text, at);
    trim(start, &text[start..at]).1.trim_start()
}

/// The compiler looks up `X` in `requires (X)`, but not the `f` in `requires (f(1))`.
fn is_whole_requirement(text: &str, start: usize, end: usize) -> bool {
    let before = text[..start].trim_end().strip_suffix('(');
    before.is_some_and(|before| last_word(before.trim_end()) == "requires")
        && byte_at(text, skip_space(text, end, text.len())) == b')'
}

fn names_only_a_type(unit: &Unit, at: usize) -> bool {
    let text = unit.text.as_str();
    let after_list = |open: usize| {
        let next = skip_space(text, closing_paren(&unit.text, open) + 1, text.len());
        let end = word_end(text, next);
        end > next && call_at(text, end).is_some() && statement_before(&unit.text, open).is_empty()
    };
    first_word(statement_before(&unit.text, at)) == "using"
        || enclosing(unit, at).is_some_and(|open| byte_at(text, open) == b'(' && after_list(open))
}

fn names_a_space(text: &Text, at: usize) -> bool {
    let start = statement_start(text, at);
    text[start..at].rfind("namespace ").is_some_and(|k| text[start + k..at].contains('='))
}

fn reads_a_member(text: &str, end: usize) -> bool {
    let after = &text[skip_space(text, end, text.len())..];
    after.starts_with('.') && !after.starts_with("..")
}

fn is_match_expression(text: &str, name: &str, end: usize) -> bool {
    let after = |open: usize| skip_space(text, paren_end(text, open) + 1, text.len());
    name == "match" && call_at(text, end).is_some_and(|open| text[after(open)..].starts_with('{'))
}

pub fn any_enum_names(text: &str) -> impl Iterator<Item = &str> {
    let bodies = ANY_ENUM_BODY.find_iter(text).filter_map(|m| m.get(1));
    bodies.flat_map(|body| body.split(',')).map(|part| py_strip(part.split('=').next().unwrap_or("")))
}

pub fn unevaluated_spans(text: &str) -> Vec<(usize, usize)> {
    let is_operand = |&open: &usize| {
        let before = &text[..space_start(text, open)];
        let pack = before.strip_suffix("...").map(|before| &before[..space_start(before, before.len())]);
        match pack {
            Some(before) => last_word(before) == "sizeof",
            None => matches!(last_word(before), "sizeof" | "alignof" | "typeid" | "decltype" | "noexcept"),
        }
    };
    let opens = memchr::memchr_iter(b'(', text.as_bytes()).filter(is_operand);
    opens.map(|open| (open, matching_bracket(text, open, b'(', b')', text.len()))).collect()
}

fn value_names<'u>(unit: &'u Unit) -> Option<HashSet<&'u str>> {
    let text = &unit.text;
    if !is_whole_program(unit) {
        return None;
    }
    let mut names: HashSet<&str> = HashSet::default();
    names.insert("null");
    for (kind, name) in declarator_shapes(text) {
        if !EXPRESSION_WORDS.contains(kind) && !matches!(kind, "goto" | "using" | "namespace") {
            names.insert(name);
        }
    }
    for m in BRACKET_BINDING.find_iter(text) {
        let bound = m.get(1).unwrap_or("");
        names.extend(names_in(bound, 0, bound.len()).map(|word| word.text));
    }
    names.extend(any_enum_names(text));
    names.extend(USED_NAME.find_iter(text).filter_map(|m| m.get(1)));
    Some(names)
}

fn is_upper_name(name: &str) -> bool {
    name.len() > 2
        && name.starts_with(|c: char| c.is_ascii_uppercase())
        && name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_')
}

pub(super) struct Report<'u> {
    unit: &'u Unit,
    pub state: &'u State,
    whole: bool,
    std_is_open: bool,
    spaces: HashSet<&'u str>,
    enumerators: HashSet<&'u str>,
    dependence: Dependence<'u>,
    bound_by_host: HashSet<&'u str>,
    externs: HashMap<&'u str, Vec<usize>>,
    method_heads: HashSet<usize>,
    unevaluated: SpanIndex,
    operands: SpanIndex,
    head_marks: OnceCell<(Vec<usize>, Vec<usize>)>,
    in_parentheses: HashMap<&'u str, bool>,
    seen: OrderedMap<(u32, usize, Cow<'u, str>), Finding>,
}

impl<'u> Report<'u> {
    pub fn new(unit: &'u Unit, state: &'u State) -> Report<'u> {
        let text = &unit.text;
        Report {
            unit,
            state,
            whole: is_whole_program(unit),
            std_is_open: OPENED_STD.is_match(text),
            spaces: NAMESPACE_NAME
                .find_iter(text)
                .filter(|m| byte_at(text, skip_space(text, m.end(), text.len())) != b'=')
                .filter_map(|m| m.get(1))
                .collect(),
            enumerators: any_enum_names(text).collect(),
            dependence: Dependence::new(unit),
            bound_by_host: HashSet::default(),
            externs: HashMap::default(),
            method_heads: ACCESS_METHOD.find_iter(text).filter_map(|m| m.name_span("name")).map(|(at, _)| at).collect(),
            unevaluated: SpanIndex::default(),
            operands: SpanIndex::default(),
            head_marks: OnceCell::new(),
            in_parentheses: HashMap::default(),
            seen: OrderedMap::new(),
        }
    }

    #[cfg(all(feature = "model", feature = "decl"))]
    pub fn waits_for_arguments(&self, name: &str, is_call: bool, start: usize) -> bool {
        let (unit, end) = (self.unit, start + name.len());
        self.is_unchecked(name, is_call, start)
            || in_unread_part(unit, start)
            || in_lambda_head(unit, start)
            || in_default_argument(unit, start)
            || is_call && self.has_dependent_argument(end)
            || self.dependence.is_in_dependent_argument(start)
    }

    fn is_known(&self, name: &str) -> bool {
        self.state.known.contains(name)
            || OPERATOR_WORDS.contains(&name)
            || matches!(name, "std" | "volatile")
            || self.bound_by_host.contains(name)
            || self.state.api.contains(name) && host_space_of(name).is_none()
            || is_global_name(name) && host_space_of(name).is_none()
            || is_opened(self.unit, name)
            || self.std_is_open && names_of_std(name)
    }

    fn names_a_namespace(&self, name: &str) -> bool {
        is_host_space(name)
            || name == "fs"
            || NAMESPACES.iter().any(|space| space.name == name)
            || self.spaces.contains(name)
    }

    fn is_unchecked(&self, name: &str, is_call: bool, start: usize) -> bool {
        let (unit, text) = (self.unit, self.unit.text.as_str());
        let dead = dead_code(unit, self.state);
        let end = start + name.len();
        if skips_names(unit, self.state, start) && (is_call || !is_whole_requirement(text, start, end))
            || name == "value" && accessor_around(unit, start) == Some("set")
            || name == "std" && in_unused_code(unit, self.state, start)
            || is_match_expression(text, name, end)
            || names_only_a_type(unit, start)
            || names_a_space(&unit.text, start) && (dead.is_generic(start) || self.names_a_namespace(name))
            || !is_call && dead.is_noexcept_operand(start)
        {
            return true;
        }
        if dead.checks_types(start) && !self.is_template_head(start) {
            return false;
        }
        let in_generic = dead.is_generic(start) || self.is_template_head(start);
        if in_generic && self.dependence.is_in_dependent_argument(start) {
            return true;
        }
        let is_open = || is_key_name(name) || is_open_anywhere(name) || self.enumerators.contains(name);
        if !dead.checks_types(start) && is_open() {
            return true;
        }
        if !is_call {
            return false;
        }
        !in_span(&self.operands, start) && self.names_a_namespace(name)
            || in_generic && self.has_dependent_argument(end)
    }

    fn is_template_head(&self, at: usize) -> bool {
        let start = self.dependence.statement(at);
        let head = &self.unit.text[start..at];
        let last = statement_start(&self.unit.text, at).saturating_sub(start);
        if last > 0 && word_here(head, skip_space(head, last, head.len()), "template") {
            return true;
        }
        let (braces, autos) = self.head_marks.get_or_init(|| {
            let text = self.unit.text.as_str();
            let autos = names_in(text, 0, text.len()).filter(|word| word.text == "auto").map(|word| word.start);
            (memchr::memchr_iter(b'{', text.as_bytes()).collect(), autos.collect())
        });
        let is_inside = |places: &[usize]| {
            let k = places.partition_point(|&place| place < at);
            k > 0 && places[k - 1] >= start
        };
        !is_inside(braces) && (head.trim_start().starts_with("template") || is_inside(autos))
    }

    /// Whether an argument can be of a type of `std`, whose functions are then found without `std::`.
    fn is_found_by_argument(&self, name: &str, end: usize) -> bool {
        let text = self.unit.text.as_str();
        names_of_std_spaces(name)
            && call_at(text, end).is_some_and(|open| !self.is_plain_value(open, paren_end(text, open)))
    }

    fn is_plain_value(&self, start: usize, end: usize) -> bool {
        let text = self.unit.text.as_str();
        if text[start..end].contains(['[', '{']) {
            return false;
        }
        let mut skipped = start;
        for word in names_in(text, start, end) {
            let (name, at) = (word.text, word.start);
            let next = skip_space(text, word.end(), end);
            if at < skipped || name.starts_with(|c: char| c.is_ascii_digit()) || text[next..end].starts_with(['.']) {
                continue;
            }
            if text[..at].ends_with('"') || text[next..end].starts_with("::") || text[..at].trim_end().ends_with("::") {
                return false;
            }
            if text[next..end].starts_with("->") || matches!(name, "true" | "false" | "nullptr") {
                continue;
            }
            let is_operand = matches!(name, "sizeof" | "alignof");
            if name == "static_cast" {
                let close = matching_bracket(text, next, b'<', b'>', end);
                if !is_number_type(&text[(next + 1).min(close)..close]) {
                    return false;
                }
                skipped = paren_end(text, skip_space(text, close + 1, end) + 1);
                continue;
            }
            if text[next..end].starts_with('(') {
                skipped = paren_end(text, next + 1);
            }
            let is_size = name == "size" && text[..at].trim_end().ends_with(['.', '>']);
            if !is_operand && !NUMERIC.contains(name) && !self.is_number_everywhere(name, is_size) {
                return false;
            }
        }
        true
    }

    fn is_number_everywhere(&self, name: &str, otherwise: bool) -> bool {
        let text = &self.unit.text;
        let mut declared = word_index(text).sites(name).filter(|&at| declares(self.unit, at, name.len())).peekable();
        if declared.peek().is_none() {
            return otherwise;
        }
        declared.all(|at| is_number_type(declared_type(text, at)))
    }

    pub fn has_dependent_argument(&self, end: usize) -> bool {
        let text = self.unit.text.as_str();
        call_at(text, end)
            .is_some_and(|open| self.dependence.has_dependent_argument(open, closing_paren(&self.unit.text, open - 1)))
    }

    fn place(&self, start: usize) -> (u32, usize) {
        let i = self.unit.line_of(start);
        (self.unit.file_id(i), self.unit.at(i).1)
    }

    fn use_of(&mut self, name: &'u str, is_call: bool, start: usize) {
        let what = if is_call { "function" } else { "symbol" };
        let advisory = !self.whole;
        let text = |name: &str| match host_space_of(name) {
            Some(space) => format!("'{name}' is not visible here - it is declared in namespace '{space}'"),
            None => format!("undefined {what} '{name}'"),
        };
        self.add(name, start, |name| (text(name), advisory), false);
    }

    fn add(&mut self, name: &'u str, start: usize, message: impl Fn(&str) -> (String, bool), is_value: bool) {
        let unit = self.unit;
        if KEYWORDS.contains(name)
            || self.is_known(name) && !(name == "std" && reads_a_member(&unit.text, start + name.len()))
            || self.method_heads.contains(&start)
            || in_directive(unit, start)
            || is_inherited(unit, name, start)
            || *self.in_parentheses.entry(name).or_insert_with(|| is_declared_in_parentheses(unit, name))
            || unit.source_text.get(..start).is_some_and(|before| before.trim_end().ends_with('"'))
            || is_call_in_template(unit, self.state, name, start)
            || unit.text[..start].trim_end().ends_with("[[")
            || last_word(unit.text[..start].trim_end()) == "namespace"
            || self.names_a_namespace(name) && names_a_space(&unit.text, start)
            || !self.externs.contains_key(name) && (names_a_declaration(unit, start) || is_unsure(unit, start))
            || self.externs.get(name).is_some_and(|at| {
                at.contains(&start)
                    || in_span(&self.unevaluated, start)
                    || self.runs(start) && in_default_argument(unit, start)
            })
        {
            return;
        }
        // Literal masking glues `U"a"` into U000; name only what was written.
        let written = name.char_indices().skip(1).find(|&(k, _)| unit.in_literal(start + k));
        let name = written.map_or(name, |(k, _)| &name[..k]);
        let (file, line) = self.place(start);
        let (text, advisory) = message(name);
        let key = (file, line, Cow::Borrowed(name));
        if let Some(finding) = self.seen.get_mut(&key) {
            if !advisory && finding.unknown_value.is_some() {
                finding.advisory = false;
                finding.unknown_value = None;
            }
            finding.offsets.push(start);
            return;
        }
        let finding = match self.externs.get(name) {
            Some(declared) => never_defined(unit, &format!("function '{name}'"), (file, line), declared[0])
                .with_advisory(!self.runs(start)),
            None => {
                let mut finding = Finding::new("undeclared", &unit.files[file as usize], line, text);
                finding.advisory = advisory;
                finding.unknown_value = is_value.then(|| name.to_string());
                finding
            }
        };
        self.seen.insert(key, finding.with_offsets(vec![start]));
    }

    /// In a complete program the compiler looks for the body of what it calls, except from unused class templates.
    fn runs(&self, start: usize) -> bool {
        let dead = dead_code(self.unit, self.state);
        self.whole && dead.checks_types(start) && !dead.in_class_template(start)
    }

    fn never_defined(&mut self, kind: &str, name: Cow<'u, str>, start: usize, declared: usize, required: bool) {
        let (file, line) = self.place(start);
        let what = format!("{kind} '{name}'");
        let key = (file, line, name);
        if let Some(finding) = self.seen.get_mut(&key) {
            finding.offsets.push(start);
        } else {
            let finding = never_defined(self.unit, &what, (file, line), declared).with_advisory(!required);
            self.seen.insert(key, finding.with_offsets(vec![start]));
        }
    }
}

fn in_lambda_head(unit: &Unit, at: usize) -> bool {
    lambdas_before(unit, at)
        .iter()
        .rev()
        .take(8)
        .any(|lambda| at < lambda.body && matching_bracket(&unit.text, lambda.start, b'[', b']', lambda.body) < at)
}

#[cfg(all(feature = "model", feature = "decl"))]
fn is_type_of_the_file(unit: &Unit, name: &str) -> bool {
    use crate::base::tokens::{Facts, TokenIndex};
    TokenIndex::of(unit).names.find(name).is_some_and(|name| Facts::of(unit).is_type(name))
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_type_of_the_file(_: &Unit, _: &str) -> bool {
    false
}

/// `int32 (a) = 5, (*b)();`
#[cfg(all(feature = "model", feature = "decl"))]
fn is_declared_in_parentheses(unit: &Unit, name: &str) -> bool {
    use crate::base::tokens::{Facts, TokenIndex, WordClass};
    use crate::model::words::{Op, Symbol};
    const BEHIND: [Op; 6] = [Op::Assign, Op::Semicolon, Op::Comma, Op::OpenParen, Op::OpenBrace, Op::CloseParen];
    let tokens = TokenIndex::of(unit);
    let is_any = |i: usize, ops: &[Op]| tokens.op(i).is_some_and(|op| ops.contains(&op));
    let is_type = |i: usize| {
        tokens.has_class(i, WordClass::BUILTIN)
            || tokens.name(i).is_some_and(|name| Facts::of(unit).is_type(name))
            || tokens.is(i, Op::Greater)
            || tokens.is(i.wrapping_sub(1), Op::Scope) && tokens.is_word(i.wrapping_sub(2), Symbol::STD)
    };
    word_index(&unit.text).sites(name).any(|at| {
        let i = tokens.count_before(at);
        let first = tokens.head(i);
        let ends_a_type = tokens.is(i.wrapping_sub(1), Op::Greater)
            && tokens.is(tokens.path_end(first) + 1, Op::Less)
            && is_any(i + 1, &BEHIND);
        if ends_a_type {
            return true;
        }
        let mut open = i.wrapping_sub(1);
        while is_any(open, &[Op::Star, Op::Amp, Op::And]) || tokens.is_word(open, Symbol::CONST) {
            open = open.wrapping_sub(1);
        }
        let before = open.wrapping_sub(1);
        let is_capture = tokens
            .parent(i)
            .is_some_and(|up| tokens.is(up, Op::OpenBracket) && !tokens.ends_operand(up.wrapping_sub(1)) && open >= up);
        is_capture && tokens.is(i + 1, Op::OpenParen)
            || tokens.is(open, Op::OpenParen)
                && tokens.is(i + 1, Op::CloseParen)
                && is_any(i + 2, &BEHIND)
                && (is_type(before)
                    || tokens.is(before, Op::Comma) && tokens.has_class(tokens.head(open), WordClass::BUILTIN))
    })
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_declared_in_parentheses(_: &Unit, _: &str) -> bool {
    false
}

#[cfg(all(feature = "model", feature = "decl"))]
fn is_host_space(name: &str) -> bool {
    super::listed::listed().is_space(name)
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_host_space(_: &str) -> bool {
    false
}

/// The text does not show every template: `template<typename T> requires requires(T a) { a.x; } ...`.
fn is_call_in_template(unit: &Unit, state: &State, name: &str, at: usize) -> bool {
    let dead = dead_code(unit, state);
    call_at(&unit.text, at + name.len()).is_some()
        && (!dead.is_generic(at) || !dead.checks_types(at) && has_open_argument(unit, at))
        && is_in_template(unit, at)
}

#[cfg(all(feature = "model", feature = "decl"))]
fn is_inherited(unit: &Unit, name: &str, at: usize) -> bool {
    super::inherited::is_inherited(unit, name, at)
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_inherited(_: &Unit, _: &str, _: usize) -> bool {
    false
}

#[cfg(all(feature = "model", feature = "decl"))]
fn is_opened(unit: &Unit, name: &str) -> bool {
    super::unknown::is_opened(unit, name)
}

#[cfg(all(feature = "model", feature = "decl"))]
fn names_of_std(name: &str) -> bool {
    super::qualified::is_std_name(name)
}

#[cfg(all(feature = "model", feature = "decl"))]
fn host_space_of(name: &str) -> Option<&'static str> {
    super::listed::listed().only_space(name)
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn host_space_of(_: &str) -> Option<&'static str> {
    None
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_opened(_: &Unit, _: &str) -> bool {
    false
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn names_of_std(_: &str) -> bool {
    false
}

fn is_number_type(kind: &str) -> bool {
    let mut words = names_in(kind, 0, kind.len()).peekable();
    words.peek().is_some()
        && words.all(|word| {
            NUMERIC.contains(word.text) || matches!(word.text, "const" | "constexpr" | "static" | "mutable" | "inline")
        })
}

#[cfg(all(feature = "model", feature = "decl"))]
fn is_open_anywhere(name: &str) -> bool {
    super::listed::listed().is_open_anywhere(name)
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn is_open_anywhere(_: &str) -> bool {
    false
}

#[cfg(all(feature = "model", feature = "decl"))]
fn names_of_std_spaces(name: &str) -> bool {
    names_of_std(name) || super::listed::listed().is_in_std(name)
}

#[cfg(not(all(feature = "model", feature = "decl")))]
fn names_of_std_spaces(_: &str) -> bool {
    false
}

struct Declarations<'u> {
    unknown: HashSet<&'u str>,
    local: HashSet<&'u str>,
    enumerators: SpanIndex,
    listed: RefCell<HashMap<usize, HashSet<&'u str>>>,
}

impl<'u> Declarations<'u> {
    fn new(unit: &'u Unit, candidates: HashSet<&'u str>) -> Declarations<'u> {
        let text = unit.text.as_str();
        let mut enumerators = SpanIndex::default();
        let mut unknown = candidates;
        let (mut local, mut global) = (HashSet::default(), HashSet::<&str>::default());
        if !unknown.is_empty() {
            let bodies: Vec<_> = SCOPED_ENUM_BODY.find_iter(text).filter_map(|m| m.span(1)).collect();
            if USING_ENUM.is_match(text) {
                for &(start, end) in &bodies {
                    for word in names_in(text, start, end) {
                        unknown.remove(word.text);
                    }
                }
            }
            enumerators = span_index(bodies);
            for word in word_index(&unit.text).name_sites_of_all(text, unknown.iter().copied()) {
                let (name, at) = (word.text, word.start);
                if global.contains(name)
                    || !(unknown.contains(name) || local.contains(name))
                    || in_span(&enumerators, at)
                {
                    continue;
                }
                let operator = text[..at].ends_with("operator");
                if last_word(text[..at].trim_end()) == "namespace" {
                    continue;
                }
                if operator || declares(unit, at, name.len()) {
                    unknown.remove(name);
                    if operator || visible_everywhere(unit, name, at) {
                        global.insert(name);
                        local.remove(name);
                    } else {
                        local.insert(name);
                    }
                }
            }
        }
        let others = ALIGNED_TYPE.find_iter(text).chain(NESTED_TYPE_NAME.find_iter(text));
        for m in others.chain(USED_NAME.find_iter(text)) {
            unknown.remove(&m[1]);
            local.remove(&m[1]);
        }
        Declarations { unknown, local, enumerators, listed: RefCell::default() }
    }

    fn lists(&self, text: &'u str, name: &str, at: usize) -> bool {
        let k = self.enumerators.starts.partition_point(|&start| start <= at);
        let Some(k) = k.checked_sub(1).filter(|&k| at < self.enumerators.ends[k]) else { return false };
        let mut listed = self.listed.borrow_mut();
        let names = listed.entry(k).or_insert_with(|| {
            let body = &text[self.enumerators.starts[k]..self.enumerators.ends[k]];
            body.split(',').map(|part| py_strip(part.split('=').next().unwrap_or(""))).collect()
        });
        names.contains(name)
    }
}

fn never_defined(unit: &Unit, what: &str, (file, line): (u32, usize), declared: usize) -> Finding {
    let (place, at) = unit.at(unit.line_of(declared));
    let message = format!("{what} is declared at {place}:{at} but never defined");
    Finding::new("undeclared", &unit.files[file as usize], line, message)
        .with_advisory(true)
        .with_hint(Some("write its body, or register it with the host under this exact signature".to_string()))
}

fn binds_nothing(attributes: &str) -> Result<bool, StripError> {
    let text = masked(attributes)?;
    let mut names = names_in(&text, 0, text.len());
    Ok(names.all(|word| matches!(word.text, "nodiscard" | "deprecated")))
}

/// `prototype_heads` leaves out `extern int32 f() noexcept;`.
fn noexcept_externs(unit: &Unit) -> Vec<(&str, usize)> {
    let found = unit.statements().filter_map(|(offset, statement)| {
        let rest = statement.trim_end().strip_suffix("noexcept")?;
        let head = rest.trim_start();
        let m = PROTOTYPE.fullmatch(head).filter(head_is_extern)?;
        let start = offset + rest.len() - head.len();
        let before = &unit.text[..start];
        let previous = before.rfind([';', '}']).map_or(0, |k| k + 1);
        let is_plain = !unit.source_text[previous..start].contains("[[");
        is_plain.then_some((m.name("name")?, start + m.name_span("name")?.0))
    });
    found.collect()
}

pub const UNKNOWN_VALUES_ARE_ERRORS: bool = true;

pub fn rule_undeclared(unit: &Unit, state: &State) -> Result<Vec<Finding>, StripError> {
    undeclared(unit, state, UNKNOWN_VALUES_ARE_ERRORS)
}

pub(super) fn undeclared(unit: &Unit, state: &State, strict: bool) -> Result<Vec<Finding>, StripError> {
    if state.api.is_empty() || !state.bundle_errors.is_empty() {
        return Ok(Vec::new());
    }
    let text = &unit.text;
    let prototypes = prototype_heads(unit);
    let mut prototype_at: HashMap<&str, usize> = HashMap::default();
    let mut report = Report::new(unit, state);
    for head in &prototypes {
        let name = head.m.name("name").unwrap_or("");
        prototype_at.entry(name).or_insert(head.name_at);
        if head_is_extern(&head.m) {
            if dll_attribute(&head.attributes)? {
                report.bound_by_host.insert(name);
            } else if binds_nothing(&head.attributes)? {
                report.externs.entry(name).or_default().push(head.name_at);
            }
        }
    }
    for (name, at) in noexcept_externs(unit) {
        prototype_at.entry(name).or_insert(at);
        report.externs.entry(name).or_default().push(at);
    }
    if !report.externs.is_empty() {
        let calls = called_bodies(unit);
        let mut spans = discardable_spans(text);
        spans.extend(unevaluated_spans(text));
        spans.extend(generic_bodies(unit).iter().enumerate().filter_map(|(k, body)| {
            let name = body.name.as_ref()?;
            (!calls.ambiguous.contains(name) && !calls.called.contains(&k)).then_some((body.open, body.close))
        }));
        report.unevaluated = span_index(merge_spans(spans));
    }

    let value_names = value_names(unit);
    let (mut values, mut misses) = (Vec::new(), Vec::new());
    for i in 0..unit.line_count() {
        for (name, offset, is_call) in unit.line_uses(i) {
            let start = unit.starts[i] + offset;
            if name == "std" && reads_a_member(text, start + name.len()) {
                misses.push((name, false, start));
            } else if is_call || is_upper_name(name) {
                if !KEYWORDS.contains(name) && !report.is_known(name) {
                    misses.push((name, is_call, start));
                }
            } else if value_names.as_ref().is_some_and(|names| {
                name.starts_with(|c: char| c.is_ascii_lowercase())
                    && !KEYWORDS.contains(name)
                    && !report.is_known(name)
                    && !is_host_enumerator(name)
                    && !names.contains(name)
                    && !state.macros.contains(name)
                    && !is_api_type(name)
                    && expression_use(text, start, name.len())
                    && !report.is_unchecked(name, false, start)
            }) {
                values.push((unit.file_id(i), name, start));
            }
        }
    }
    let addressed = ADDRESS_ARG.find_iter(text).filter_map(|m| Some((m.get(1)?, false, m.span(1)?.0)));
    let addressed: Vec<_> = addressed.filter(|(name, ..)| !report.is_known(name)).collect();
    let candidates = misses.iter().chain(&addressed).map(|&(name, ..)| name);
    let candidates = candidates.filter(|name| !report.externs.contains_key(name)).collect();
    let declarations = Declarations::new(unit, candidates);
    if !misses.is_empty() || !addressed.is_empty() {
        report.operands = span_index(merge_spans(unevaluated_spans(text)));
    }
    let reported = |report: &Report, &(name, is_call, start): &(&str, bool, usize)| {
        report.externs.contains_key(name)
            || (declarations.unknown.contains(name)
                || declarations.local.contains(name)
                    && !declares(unit, start, name.len())
                    && !(is_declared_inside(unit, name) && rebound(unit, state, name, start)))
                && !declarations.lists(text, name, start)
                && name_role(unit, start, name.len()) != Role::Label
                && !report.is_unchecked(name, is_call, start)
                && !(is_call && report.is_found_by_argument(name, start + name.len()))
    };
    for miss in &misses {
        if reported(&report, miss) {
            report.use_of(miss.0, miss.1, miss.2);
        }
    }
    if !values.is_empty() {
        let unknown = unknown_values(unit, values.iter().map(|&(_, name, _)| name).collect());
        let mut first: OrderedMap<(u32, &str), (usize, usize)> = OrderedMap::new();
        for (file, name, start) in values {
            if unknown.contains(name) && !is_type_of_the_file(unit, name) {
                first.or_insert_with((file, name), || (start, 0)).1 += 1;
            }
        }
        for ((_, name), (start, count)) in first.into_items() {
            let more = match count - 1 {
                0 => String::new(),
                1 => " (1 more use in this file)".to_string(),
                more => format!(" ({more} more uses in this file)"),
            };
            report.add(name, start, |name| (format!("undefined symbol '{name}'{more}"), !strict), true);
        }
    }
    for miss in &addressed {
        if reported(&report, miss) {
            report.use_of(miss.0, miss.1, miss.2);
        }
    }
    if !report.externs.is_empty() {
        let named: Vec<_> = word_index(text)
            .sites_of_all(text, report.externs.keys().copied())
            .into_iter()
            .filter(|word| named_without_call(text, word.start, word.end()))
            .collect();
        for word in named {
            report.use_of(word.text, false, word.start);
        }
    }
    let calls = if has_entry_point(unit) { prototype_calls(unit, state, &prototypes) } else { Vec::new() };
    for (name, start) in calls {
        if !skips_names(unit, state, start) && !names_an_object(unit, start) && !in_default_argument(unit, start) {
            report.never_defined("function", shown(unit, name), start, prototype_at[name], report.runs(start));
        }
    }
    #[cfg(all(feature = "model", feature = "decl"))]
    if has_entry_point(unit) {
        for call in super::undefined::undefined_calls(unit, state) {
            let unbound = || {
                report.externs.get(call.name.as_str()).is_some_and(|at| at.contains(&call.declared))
                    && !report.is_known(&call.name)
            };
            if (!call.external || unbound())
                && !names_an_object(unit, call.at)
                && !report.seen.values().any(|finding| finding.offsets.contains(&call.at))
            {
                report.never_defined(call.kind, Cow::Owned(call.name), call.at, call.declared, report.whole);
            }
        }
    }
    for call in method_prototype_calls(unit, state) {
        let owner = call.method.rsplit_once("::").map_or("", |(owner, _)| owner);
        let before = text[..call.at].trim_end();
        let on_object =
            before.ends_with(['.', '>']) && !before.trim_end_matches([' ', '-', '>', '.']).ends_with("this");
        let is_meant =
            if on_object { is_received_by(unit, call.at, owner, false) } else { !names_an_object(unit, call.at) };
        if is_meant && !skips_names(unit, state, call.at) {
            report.never_defined("method", Cow::Owned(call.method), call.at, call.declared, report.runs(call.at));
        }
    }
    Ok(report.seen.into_items().map(|(_, finding)| finding).collect())
}

fn named_without_call(text: &str, start: usize, end: usize) -> bool {
    if text[..start].ends_with(['.', '>']) {
        return false;
    }
    let before = py_rstrip(&text[chars_back(text, start, 64)..start]);
    let after = text[end..chars_forward(text, end, 64)].trim_start_matches(is_space);
    if before.ends_with('&') && !before.ends_with("&&") {
        return true;
    }
    if let Some(scope) = before.strip_suffix("::") {
        if !py_rstrip(scope).ends_with(|c: char| c == '>' || is_word_char(c)) {
            return true;
        }
    }
    // An empty rest counts too: Python's `'' in '(,'` is true.
    (before.is_empty() || before.ends_with(['(', ','])) && (after.is_empty() || after.starts_with([')', ',']))
}

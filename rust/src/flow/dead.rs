use std::cell::OnceCell;
use std::sync::Mutex;

use super::args::{arity_of, call_arity_at, split_params_at, Arity};
use super::arity::{rebound, visible_everywhere};
use super::lambda::{lambda_definitions, LambdaDefinition};
use super::offsets::{first_word, matching_bracket, paren_end, skip_space, skip_space_back, word_here};
use super::statement::{statement_tail, Flow, Prefix};
use super::tables::{tables, Body};
use super::words::word_index;
use crate::base::opinion::is_demanded;
use crate::base::{
    byte_at, chars_back, closing_angle, closing_paren, constexpr_arms, generic_bodies, in_discarded_arm, in_span,
    innermost, is_word, merge_spans, scopes_of, slice, span_index, statement_start, top_level_assign, unchecked_spans,
    word_before, word_sites, word_start, HashMap, HashSet, ScopeKind, SpanIndex, State, Text, Unit, BODY_TAIL,
    CLASS_HEAD, KEYWORDS,
};
use crate::calls::is_calls_numeric;
use crate::decl::type_definition_counts;
use crate::deep_expr::deep_static_assert;
use crate::deep_sem::{NoNames, Ty};
use crate::members::lambda_called;
use crate::names::{bracket_opener, declares, enclosing, name_role, unevaluated_spans, Role};
use crate::patterns;

patterns! {
    NAMED_CONSTANT = [r"\bconstexpr\s+(?:bool|u?int(?:8|16|32|64)?)\s+([A-Za-z_]\w*)\s*=\s*(!?)\s*(true|false|\d{1,18})\s*;"];
    CLOSURE_POINTER = [r"\b(?:void|int32)\s*\(\s*\*\s*[A-Za-z_]\w*\s*\)\s*\(\s*(int(?:32|64)(?:\s*,\s*int(?:32|64))*)\s*\)\s*=\s*([A-Za-z_]\w*\s*;|\[)"];
}

const SIZES: [(&str, u64); 5] = [("bool", 1), ("int32", 4), ("float32", 4), ("int64", 8), ("float64", 8)];
const OPERATORS: [&str; 10] = ["==", "!=", "<=", ">=", "<", ">", "+", "*", "[]", "()"];

const CONSTRUCTOR: u8 = 1;
const DESTRUCTOR: u8 = 2;
const VIRTUAL: u8 = 4;
const CONVERSION: u8 = 8;
const FROM_INT: u8 = 16;
const OBJECT: u8 = CONSTRUCTOR | DESTRUCTOR | VIRTUAL;

pub struct DeadCode {
    unnamed: SpanIndex,
    generic: SpanIndex,
    arms: SpanIndex,
    uninstantiated: SpanIndex,
    counts: SpanIndex,
    noexcept: SpanIndex,
    classes: HashSet<usize>,
    class_spans: SpanIndex,
    unused_classes: SpanIndex,
    all: SpanIndex,
}

struct Node<'u> {
    span: (usize, usize),
    name: Option<&'u str>,
    head: usize,
    symbol: Option<&'static str>,
    params: Arity,
    class: Option<usize>,
    is_class: bool,
    live: bool,
}

#[derive(Clone)]
struct Site<'u> {
    node: usize,
    around: Vec<usize>,
    argument: Option<&'u str>,
}

#[derive(Clone, Copy)]
struct Condition {
    span: (usize, usize),
    wanted: bool,
}

struct Arm {
    span: (usize, usize),
    undecided: Option<Condition>,
    node: Option<usize>,
}

impl DeadCode {
    pub fn checks_types(&self, at: usize) -> bool {
        !in_span(&self.all, at)
    }

    pub fn looks_up_names(&self, at: usize) -> bool {
        !in_span(&self.unnamed, at)
    }

    pub fn is_generic(&self, at: usize) -> bool {
        in_span(&self.generic, at)
    }

    pub fn in_class_template(&self, at: usize) -> bool {
        in_span(&self.class_spans, at)
    }

    pub fn in_unused_class_template(&self, at: usize) -> bool {
        in_span(&self.unused_classes, at)
    }

    pub fn looks_up_members(&self, at: usize) -> bool {
        !in_span(&self.uninstantiated, at) && !(self.is_discarded(at) && self.is_generic(at))
    }

    pub fn checks_counts(&self, at: usize) -> bool {
        !in_span(&self.counts, at)
    }

    pub fn is_noexcept_operand(&self, at: usize) -> bool {
        in_span(&self.noexcept, at)
    }

    pub fn is_uninstantiated(&self, at: usize) -> bool {
        self.is_discarded(at) || in_span(&self.uninstantiated, at) && self.looks_up_names(at)
    }

    pub fn in_member_initializer(&self, unit: &Unit, at: usize) -> bool {
        let text = unit.text.as_str();
        let (mut end, mut statement) = (at, None);
        while let Some(open) = enclosing(unit, end) {
            match byte_at(text, open) {
                b';' => drop(statement.get_or_insert(open + 1)),
                b'{' if self.classes.contains(&open) => {
                    return top_level_assign(text, statement.unwrap_or(open + 1), at);
                }
                b'{' => return false,
                _ if statement.is_some() => return false,
                _ => {}
            }
            end = open;
        }
        false
    }

    pub fn is_discarded(&self, at: usize) -> bool {
        in_span(&self.arms, at)
    }
}

pub fn dead_code<'s>(unit: &Unit, state: &'s State) -> &'s DeadCode {
    state.cached(|| find_dead_code(unit, state))
}

#[derive(Default)]
struct InDefault(Mutex<HashMap<usize, bool>>);

pub fn in_default_argument(unit: &Unit, at: usize) -> bool {
    let text = unit.text.as_str();
    let known = &unit.cached(InDefault::default).0;
    let (mut end, mut passed, mut found) = (at, Vec::new(), false);
    while let Some(open) = enclosing(unit, end).filter(|&open| matches!(byte_at(text, open), b'(' | b'[' | b'{')) {
        if byte_at(text, open) == b'(' && top_level_assign(text, open + 1, end) && heads_a_function(unit, open) {
            found = true;
            break;
        }
        if byte_at(text, open) == b'{' {
            break;
        }
        if let Some(&answer) = known.lock().expect("no panic").get(&open) {
            found = answer;
            break;
        }
        passed.push(open);
        end = open;
    }
    known.lock().expect("no panic").extend(passed.into_iter().map(|open| (open, found)));
    found
}

fn heads_a_function(unit: &Unit, open: usize) -> bool {
    let text = unit.text.as_str();
    let Some(i) = skip_space_back(text, open).checked_sub(1).filter(|&i| i > 0) else { return false };
    let calls_object = || {
        let head = text[..i].trim_end().strip_suffix('(').map(str::trim_end);
        head.is_some_and(|head| !head.is_empty() && word_before(head, head.len() - 1).0 == "operator")
    };
    if byte_at(text, i) == b']' || byte_at(text, i) == b')' && calls_object() {
        return true;
    }
    let (word, start) = word_before(text, i);
    let next = skip_space(text, closing_paren(&unit.text, open) + 1, text.len());
    let starts_member = || {
        let before = text[..start].trim_end();
        before.ends_with(['{', '}', ';', ':', ']', '>'])
            || ["explicit", "constexpr", "inline"].iter().any(|&word| before.ends_with(word))
    };
    is_word(text, Some(i))
        && !KEYWORDS.contains(word)
        && (byte_at(text, next) == b'{'
            || byte_at(text, next) == b':' && byte_at(text, next + 1) != b':' && starts_member()
            || name_role(unit, start, word.len()) == Role::Binding)
}

/// `return 0; defer { nope(1); }`: without an exit behind it the compiler never writes the body of a `defer`.
fn unreached_defers(text: &Text) -> Vec<(usize, usize)> {
    let sites: Vec<usize> = word_index(text).sites("defer").collect();
    if sites.is_empty() {
        return Vec::new();
    }
    let (scopes, flow) = (scopes_of(text), Flow::new(text));
    let mut prefixes: HashMap<usize, Prefix> = HashMap::default();
    let mut completes = |k: usize, end: usize| {
        let prefix = prefixes.entry(k).or_insert_with(|| Prefix::new(scopes[k].open + 1, scopes[k].close));
        flow.completes_before(prefix, end)
    };
    let is_block = |k: &usize| scopes[*k].kind == ScopeKind::Block;
    let mut unreached_blocks: HashMap<usize, bool> = HashMap::default();
    let is_unreached = |&at: &usize| {
        let Some(mut inner) = innermost(scopes, at).filter(is_block) else { return false };
        if completes(inner, at) != Some(true) {
            return true;
        }
        let (mut passed, mut found) = (Vec::new(), false);
        while let Some(outer) = scopes[inner].parent.filter(is_block) {
            if let Some(&known) = unreached_blocks.get(&inner) {
                found = known;
                break;
            }
            passed.push(inner);
            if completes(outer, scopes[inner].open) == Some(false) {
                found = true;
                break;
            }
            inner = outer;
        }
        unreached_blocks.extend(passed.into_iter().map(|k| (k, found)));
        found
    };
    sites.into_iter().filter(is_unreached).map(|at| (at, statement_tail(text, at, text.len()))).collect()
}

/// The functions of `template<> struct N<int32>` are read when `N<int32>` is used, its fields when it is made.
fn unused_specialized_parts(unit: &Unit) -> Vec<(usize, usize)> {
    let text = &unit.text;
    let mut out = Vec::new();
    let mut known: HashMap<&str, HashMap<String, Mentions>> = HashMap::default();
    let words = word_index(text);
    for start in words.sites("template") {
        let open = skip_space(text, start + "template".len(), text.len());
        let empty = skip_space(text, open + 1, text.len());
        if byte_at(text, open) != b'<' || byte_at(text, empty) != b'>' {
            continue;
        }
        let key = skip_space(text, empty + 1, text.len());
        if !matches!(first_word(&text[key..]), "struct" | "class") {
            continue;
        }
        let head = skip_space(text, key + first_word(&text[key..]).len(), text.len());
        let name = first_word(&text[head..]);
        let Some(arguments) = template_arguments(text, head + name.len()) else { continue };
        let Some(body) = text[arguments.1..].find(['{', ';']).map(|k| arguments.1 + k) else { continue };
        let used = known.entry(name).or_insert_with(|| uses_by_arguments(text, name));
        let uses = used.get(&arguments.0);
        let (is_used, is_made) = uses.map_or((false, false), |uses| (uses.members.contains_key(""), uses.is_made));
        let named_later = || words.sites_between(name, head + name.len(), text.len()).next().is_some();
        if byte_at(text, body) != b'{'
            || name.is_empty()
            || is_used && is_made
            || named_later() && is_demanded(unit, head)
        {
            continue;
        }
        let (mut at, end) = (body + 1, matching_bracket(text, body, b'{', b'}', text.len()));
        while let Some(inner) = text.get(at..end).and_then(|rest| rest.find('{')).map(|k| at + k) {
            let head = text[at..inner].rfind([';', '}']).map_or(at, |k| at + k + 1);
            let statement = text[head..inner].trim();
            let is_function = statement.ends_with(')')
                || ["const", "noexcept", "override"].iter().any(|word| statement.ends_with(word))
                || statement.starts_with("property");
            let is_type = matches!(first_word(statement), "struct" | "class" | "union" | "enum");
            let is_named = || {
                uses.is_some_and(|uses| {
                    word_sites(&text[..inner], |word| uses.members.contains_key(word), head).next().is_some()
                })
            };
            let close = matching_bracket(text, inner, b'{', b'}', text.len());
            if !is_made {
                out.push((at, if is_function || is_type { head } else { close }));
            }
            if (is_function || is_type) && !is_used && !is_named() {
                out.push((inner, close));
            }
            at = close + 1;
        }
        if !is_made && at < end {
            out.push((at, end));
        }
    }
    out
}

/// `int32 S<int32>::f() { }` behind a specialization nobody uses.
fn unused_specialized_definitions(unit: &Unit, state: &State) -> Vec<(usize, usize)> {
    let text = unit.text.as_str();
    let mut known: HashMap<&str, HashMap<String, Mentions>> = HashMap::default();
    let mut is_unused = |body: &Body| {
        let Some(before) = text[..body.head].trim_end().strip_suffix("::").map(str::trim_end) else { return false };
        let start = before.rfind([';', '{', '}']).map_or(0, |k| k + 1);
        if !before.ends_with('>') || first_word(before[start..].trim_start()) == "template" {
            return false;
        }
        let mut depth = 0;
        let open = before.bytes().enumerate().rev().find(|&(_, b)| {
            depth += i32::from(b == b'>') - i32::from(b == b'<');
            depth == 0
        });
        let Some((open, _)) = open else { return false };
        let end = skip_space_back(text, open);
        let name = &text[word_start(text, end)..end];
        let Some((arguments, _)) = template_arguments(text, open) else { return false };
        let used = known.entry(name).or_insert_with(|| uses_by_arguments(&unit.text, name));
        let count = |member: &str| used.get(&arguments).and_then(|uses| uses.members.get(member)).copied().unwrap_or(0);
        !name.is_empty() && count("") == 0 && count(&body.name) < 2
    };
    tables(unit, state).bodies.iter().filter(|body| is_unused(body)).map(|body| (body.start, body.end)).collect()
}

fn consteval_arms(text: &Text) -> Vec<(usize, usize)> {
    let flow = Flow::new(text);
    let arms = word_index(text).sites("consteval").filter_map(|at| {
        let before = text[..at].trim_end();
        let negated = before.strip_suffix('!');
        let head = negated.unwrap_or(before).trim_end();
        if head.is_empty() || word_before(head, head.len() - 1).0 != "if" {
            return None;
        }
        let start = at + "consteval".len();
        let end = flow.statement(start, text.len(), 0, false).next;
        if negated.is_none() {
            return Some((start, end));
        }
        let other = skip_space(text, end, text.len());
        let inside = other + "else".len();
        word_here(text, other, "else").then(|| (inside, flow.statement(inside, text.len(), 0, false).next))
    });
    arms.collect()
}

#[derive(Default)]
struct Mentions<'t> {
    members: HashMap<&'t str, usize>,
    is_made: bool,
}

fn uses_by_arguments<'t>(text: &'t Text, name: &str) -> HashMap<String, Mentions<'t>> {
    let mut out: HashMap<String, Mentions> = HashMap::default();
    let (whole, scopes) = (text.as_str(), scopes_of(text));
    let in_type = |at: usize| innermost(scopes, at).is_some_and(|k| scopes[k].kind == ScopeKind::Type);
    let is_unread = |at: usize| {
        let mut around = std::iter::successors(innermost(scopes, at), |&k| scopes[k].parent);
        let in_template = |end: usize| first_word(whole[statement_start(text, end)..].trim_start()) == "template";
        in_discarded_arm(text, at)
            || in_template(at) && !whole[..at].trim_end().ends_with("template struct")
            || around.any(|k| in_template(scopes[k].open))
    };
    for at in word_index(text).sites(name) {
        let Some((arguments, end)) = template_arguments(text, at + name.len()) else { continue };
        let (before, after) = (whole[..at].trim_end(), whole[end..].trim_start());
        if after.starts_with('*') && in_type(at) || is_unread(at) {
            continue;
        }
        let member = after.strip_prefix("::").map_or("", |rest| first_word(rest.trim_start()));
        let named = first_word(after);
        let is_made = before.ends_with("new")
            || after.starts_with(['(', '{'])
            || !named.is_empty() && after[named.len()..].trim_start().starts_with([';', '{', '=', '[']);
        let uses = out.entry(arguments).or_default();
        *uses.members.entry(member).or_default() += 1;
        uses.is_made |= is_made;
    }
    out
}

fn template_arguments(text: &str, at: usize) -> Option<(String, usize)> {
    let open = skip_space(text, at, text.len());
    let close = matching_bracket(text, open, b'<', b'>', text.len());
    (byte_at(text, open) == b'<' && close < text.len())
        .then(|| (text[open + 1..close].split_whitespace().collect(), close + 1))
}

fn requirement_spans(text: &Text) -> Vec<(usize, usize)> {
    let sites = word_index(text).sites("requires");
    let spans = sites.filter_map(|start| {
        let mut at = skip_space(text, start + "requires".len(), text.len());
        if byte_at(text, at) == b'(' {
            let before = skip_space_back(text, start);
            let last = before.checked_sub(1).map_or(b';', |i| byte_at(text, i));
            let ends_head = last == b')'
                || last == b'>'
                || matches!(word_before(text, before.saturating_sub(1)).0, "const" | "noexcept" | "override");
            if ends_head {
                return Some((start, paren_end(text, at + 1)));
            }
            at = skip_space(text, paren_end(text, at + 1) + 1, text.len());
        }
        (byte_at(text, at) == b'{').then(|| (start, matching_bracket(text, at, b'{', b'}', text.len())))
    });
    spans.collect()
}

fn template_values(unit: &Unit) -> Vec<(usize, usize)> {
    let text = unit.text.as_str();
    let spans = word_index(&unit.text).sites("template").filter_map(|start| {
        let open = skip_space(text, start + "template".len(), text.len());
        let head = matching_bracket(text, open, b'<', b'>', text.len()) + 1;
        let at = head + text.get(head..)?.find(['=', '(', '{', ';'])?;
        let end = || at + text[at..].find(';').unwrap_or(text.len() - at);
        (byte_at(text, open) == b'<' && byte_at(text, at) == b'=').then(|| (at, end()))
    });
    spans.collect()
}

fn sorts_with(unit: &Unit, start: usize) -> bool {
    let text = unit.text.as_str();
    let open = enclosing(unit, start).filter(|&open| byte_at(text, open) == b'(');
    open.is_some_and(|open| {
        let before = &text[..skip_space_back(text, open)];
        before.ends_with("std::sort") || before.ends_with("std::find_if")
    })
}

struct ClosurePointer<'u> {
    closure: &'u str,
    start: usize,
    lambda: usize,
    count: usize,
}

fn closure_pointers(unit: &Unit) -> Vec<ClosurePointer<'_>> {
    let found = CLOSURE_POINTER.find_iter(&unit.text).filter_map(|m| {
        let (lambda, _) = m.span(2)?;
        let closure = first_word(&unit.text.as_str()[lambda..]);
        Some(ClosurePointer { closure, start: m.start(), lambda, count: m.get(1)?.split(',').count() })
    });
    found.collect()
}

fn becomes_a_pointer(unit: &Unit, state: &State, pointers: &[ClosurePointer], lambda: &LambdaDefinition) -> bool {
    let text = unit.text.as_str();
    let head: String = slice(text, lambda.start, lambda.body).split_whitespace().collect();
    let Some(params) = head.strip_prefix("[](").and_then(|rest| rest.strip_suffix(')')) else { return false };
    if params.contains(['&', '*', '.', '=']) || !params.split(',').all(|one| one.starts_with("auto")) {
        return false;
    }
    let count = params.split(',').count();
    let is_checked = |at| !in_span(unchecked_spans(unit, state), at);
    let before = text[..lambda.start].trim_end();
    if let Some(before) = before.strip_suffix('(').map(str::trim_end) {
        return count == 1 && passes_a_pointer(unit, state, before, lambda.stop + 1) && is_checked(before.len());
    }
    let Some(before) = before.strip_suffix('=').map(str::trim_end) else { return false };
    let fits = |one: &&ClosurePointer| one.count == count && is_checked(one.start);
    if pointers.iter().filter(fits).any(|one| one.lambda == lambda.start) {
        return true;
    }
    let name = &before[word_start(before, before.len())..];
    !name.is_empty()
        && before[..before.len() - name.len()].trim_end().ends_with("auto")
        && pointers.iter().filter(fits).any(|one| one.start > lambda.stop && one.closure == name)
        && word_index(&unit.text).sites(name).count() == 2
}

fn passes_a_pointer(unit: &Unit, state: &State, before: &str, end: usize) -> bool {
    let text = unit.text.as_str();
    let name = &before[word_start(before, before.len())..];
    let is_statement = before[..before.len() - name.len()].trim_end().ends_with(['{', ';', '}']);
    if name.is_empty() || !is_statement || byte_at(text, skip_space(text, end, text.len())) != b')' {
        return false;
    }
    let mut own = tables(unit, state).bodies.iter().filter(|body| body.name == name);
    let (Some(body), None) = (own.next(), own.next()) else { return false };
    let open = body.head + text[body.head..].find('(').map_or(0, |i| i + 1);
    let taken: String = slice(text, open, paren_end(text, open)).split_whitespace().collect();
    let pointer = taken.strip_prefix("void(*").and_then(|rest| rest.strip_suffix(")(int32)"));
    pointer.is_some_and(|name| first_word(name) == name)
        && word_index(&unit.text).sites(name).filter(|&at| declares(unit, at, name.len())).count() == 1
}

fn named_constants(unit: &Unit) -> std::collections::HashMap<Ty, i128> {
    let text = unit.text.as_str();
    let mut out: HashMap<&str, i128> = HashMap::default();
    for m in NAMED_CONSTANT.find_iter(text) {
        let value: i128 = match &m[3] {
            "true" => 1,
            "false" => 0,
            digits if digits.starts_with('0') => i128::from_str_radix(digits, 8).unwrap_or(0),
            digits => digits.parse().unwrap_or(0),
        };
        out.insert(m.get(1).unwrap_or(""), if m[2].is_empty() { value } else { i128::from(value == 0) });
    }
    let mut bindings: HashMap<&str, usize> = HashMap::default();
    if !out.is_empty() {
        for word in word_index(&unit.text).sites_of_all(text, out.keys().copied()) {
            if declares(unit, word.start, word.text.len()) {
                *bindings.entry(word.text).or_default() += 1;
            }
        }
    }
    out.into_iter().filter(|(name, _)| bindings.get(name) == Some(&1)).map(|(name, n)| (Ty::from(name), n)).collect()
}

fn discarded_arms(unit: &Unit) -> Vec<Arm> {
    let text = unit.text.as_str();
    let known = |name: &str| is_calls_numeric(name);
    let (mut out, mut first, mut condition, mut constants) = (Vec::new(), None, None, None);
    for arm in constexpr_arms(&unit.text) {
        let before = skip_space_back(text, arm.start.min(text.len()));
        let is_else = text[..before].ends_with("else");
        let live = if is_else {
            arm.live.or(first.map(|live: bool| !live))
        } else {
            condition = None;
            first = arm.live.or_else(|| {
                let close = before.checked_sub(1).filter(|&i| byte_at(text, i) == b')')?;
                let open = bracket_opener(unit, close)?;
                let source = format!("static_assert({})", slice(text, open + 1, close));
                let constants = constants.get_or_insert_with(|| named_constants(unit));
                let live = deep_static_assert(&source, &NoNames, &NoNames, &known, constants);
                condition = live.is_none().then_some((open + 1, close));
                live
            });
            first
        };
        if live != Some(true) {
            let undecided = condition.map(|span| Condition { span, wanted: !is_else });
            out.push(Arm { span: (arm.start, arm.end), undecided, node: None });
        }
    }
    out
}

struct Nest {
    spans: Vec<(usize, usize)>,
    parents: Vec<Option<usize>>,
}

impl Nest {
    fn new(spans: Vec<(usize, usize)>) -> Nest {
        let (mut parents, mut stack) = (Vec::with_capacity(spans.len()), Vec::<usize>::new());
        for (k, span) in spans.iter().enumerate() {
            while stack.pop_if(|&mut outer| spans[outer].1 < span.0).is_some() {}
            parents.push(stack.last().copied());
            stack.push(k);
        }
        Nest { spans, parents }
    }

    fn around(&self, at: usize) -> impl Iterator<Item = usize> + '_ {
        let mut next = self.spans.partition_point(|span| span.0 < at).checked_sub(1);
        std::iter::from_fn(move || loop {
            let k = next?;
            next = self.parents[k];
            if at < self.spans[k].1 {
                return Some(k);
            }
        })
    }
}

fn parameters(text: &str, head: usize) -> Arity {
    let open = text[head..].find('(').map_or(text.len(), |i| head + i + 1);
    arity_of(slice(text, open, paren_end(text, open)))
}

fn find_nodes<'u>(unit: &'u Unit, state: &State) -> (Vec<Node<'u>>, Nest) {
    let text = unit.text.as_str();
    let mut nodes: Vec<Node> = Vec::new();
    let mut known: HashSet<usize> = HashSet::default();
    for body in generic_bodies(unit) {
        let span = (body.open, body.close);
        if let (Some(name), Some(head)) = (&body.name, body.head) {
            if !KEYWORDS.contains(name) {
                known.insert(body.open);
                nodes.push(Node::function(text, span, head, name.len()));
            }
            continue;
        }
        let start = chars_back(text, body.open, 256);
        let statement = text[start..body.open].rfind([';', '{', '}']).map_or(start, |i| start + i + 1);
        let arguments = text[statement..body.open].split_once('<').map_or("", |(_, rest)| rest.trim_start());
        if arguments.starts_with('>') {
            continue;
        }
        let found = CLASS_HEAD.search_in(text, start, body.open).and_then(|m| Some((m.get(1)?, m.span(1)?.0)));
        let (name, head) = found.map_or((None, body.open), |(name, at)| (Some(name), at));
        let params = (0, None);
        nodes.push(Node { span, name, head, symbol: None, params, class: None, is_class: true, live: false });
    }
    let mut classes: Vec<_> = nodes.iter().filter(|node| node.is_class).map(|node| node.span).collect();
    if !classes.is_empty() {
        classes.sort_unstable();
        let classes = Nest::new(classes);
        let mut outer_end = 0;
        for body in &tables(unit, state).bodies {
            if body.head >= outer_end && !known.contains(&body.start) && classes.around(body.head).next().is_some() {
                outer_end = body.end;
                nodes.push(Node::function(text, (body.start, body.end), body.head, body.name.len()));
            }
        }
        let known: HashSet<usize> = nodes.iter().map(|node| node.span.0).collect();
        for (head, symbol, open) in operators(&unit.text).filter(|one| classes.around(one.0).next().is_some()) {
            let start = BODY_TAIL.match_at(text, closing_paren(&unit.text, open) + 1).map_or(text.len(), |m| m.end());
            if byte_at(text, start) == b'{' && !known.contains(&start) {
                let end = matching_bracket(text, start, b'{', b'}', text.len());
                let params = arity_of(slice(text, open + 1, paren_end(text, open + 1)));
                let function = Node::function(text, (start, end), head, "operator".len());
                nodes.push(Node { name: None, symbol: Some(symbol), params, ..function });
            }
        }
    }
    nodes.sort_by_key(|node| node.span);
    let nest = Nest::new(nodes.iter().map(|node| node.span).collect());
    for k in 0..nodes.len() {
        if !nodes[k].is_class {
            nodes[k].class = nest.around(nodes[k].head).find(|&outer| nodes[outer].is_class);
        }
    }
    (nodes, nest)
}

impl<'u> Node<'u> {
    fn function(text: &'u str, span: (usize, usize), head: usize, size: usize) -> Node<'u> {
        let name = Some(&text[head..head + size]);
        let params = parameters(text, head);
        Node { span, name, head, symbol: None, params, class: None, is_class: false, live: false }
    }
}

fn operators(text: &Text) -> impl Iterator<Item = (usize, &'static str, usize)> + '_ {
    word_index(text).sites("operator").filter_map(|start| {
        let after = skip_space(text, start + "operator".len(), text.len());
        let symbol = OPERATORS.into_iter().find(|symbol| text[after..].starts_with(symbol))?;
        let open = skip_space(text, after + symbol.len(), text.len());
        (byte_at(text, open) == b'(').then_some((start, symbol, open))
    })
}

fn accepts((low, high): Arity, (fewest, most): Arity) -> bool {
    high.is_none_or(|high| fewest <= high) && most.is_none_or(|most| most >= low)
}

#[derive(Default)]
struct Braces(Mutex<HashMap<usize, Option<usize>>>);

fn enclosing_class(unit: &Unit, at: usize) -> Option<&str> {
    let text = unit.text.as_str();
    let mut known = unit.cached(Braces::default).0.lock().expect("no panic");
    let (mut end, mut passed, mut brace) = (at, Vec::new(), None);
    while let Some(open) = enclosing(unit, end) {
        if byte_at(text, open) == b'{' {
            brace = Some(open);
            break;
        }
        if let Some(&answer) = known.get(&open) {
            brace = answer;
            break;
        }
        passed.push(open);
        end = open;
    }
    known.extend(passed.into_iter().map(|open| (open, brace)));
    let open = brace?;
    CLASS_HEAD.search_in(text, chars_back(text, open, 256), open)?.get(1)
}

fn receiver_name(before: &str) -> Option<&str> {
    let object = before.trim_end_matches(['.', '>', '-']).trim_end();
    let name = &object[word_start(object, object.len())..];
    let is_part = object[..object.len() - name.len()].trim_end().ends_with(['.', '>', ':']);
    (!name.is_empty() && !is_part).then_some(name)
}

fn declared_type(text: &str, at: usize) -> &str {
    let mut kind = text[..at].trim_end_matches([' ', '\t', '\n', '*', '&']);
    if kind.ends_with('>') {
        let mut depth = 0i64;
        let open = kind.bytes().rposition(|b| {
            depth += i64::from(b == b'>') - i64::from(b == b'<');
            depth == 0
        });
        kind = kind[..open.unwrap_or(0)].trim_end();
    }
    &kind[word_start(kind, kind.len())..]
}

fn receiver_types<'u>(unit: &'u Unit, named: &HashMap<&str, Vec<usize>>) -> HashMap<&'u str, Option<&'u str>> {
    let text = unit.text.as_str();
    let mut wanted: HashSet<&str> = HashSet::default();
    for word in word_index(&unit.text).sites_of_all(text, named.keys().copied()) {
        let before = &text[..skip_space_back(text, word.start)];
        if before.ends_with('.') || before.ends_with("->") {
            wanted.extend(receiver_name(before));
        }
    }
    let mut out: HashMap<&str, Option<&str>> = HashMap::default();
    if wanted.is_empty() {
        return out;
    }
    for word in word_index(&unit.text).sites_of_all(text, wanted.iter().copied()) {
        if out.get(word.text) == Some(&None) || name_role(unit, word.start, word.text.len()) != Role::Binding {
            continue;
        }
        let kind = Some(declared_type(text, word.start));
        out.entry(word.text).and_modify(|known| *known = known.filter(|_| *known == kind)).or_insert(kind);
    }
    out
}

fn argument_type<'u>(unit: &'u Unit, inside: &'u str) -> Option<&'u str> {
    let text = unit.text.as_str();
    let inside = inside.trim();
    let is_number = |part: &str| !part.is_empty() && part.len() < 10 && part.bytes().all(|b| b.is_ascii_digit());
    if let Some((first, second)) = inside.split_once(',') {
        return argument_type(unit, first).filter(|_| is_number(second.trim()));
    }
    if is_number(inside.strip_prefix('-').unwrap_or(inside)) {
        return Some("int32");
    }
    if inside == "true" {
        return Some("bool");
    }
    if let Some(name) = inside.strip_prefix('&') {
        let is_name = !name.is_empty() && first_word(name) == name && !is_number(name);
        return argument_type(unit, name).filter(|&kind| is_name && kind == "int32").and(Some("int32*"));
    }
    if let Some((whole, part)) = inside.split_once('.') {
        let short = part.strip_suffix('f');
        let is_float = is_number(whole) && is_number(short.unwrap_or(part));
        return is_float.then_some(if short.is_some() { "float32" } else { "float64" });
    }
    if inside.is_empty() || first_word(inside) != inside || KEYWORDS.contains(inside) {
        return None;
    }
    let sites = word_index(&unit.text).sites(inside);
    let mut places = sites.filter(|&at| name_role(unit, at, inside.len()) == Role::Binding);
    let (first, None) = (places.next()?, places.next()) else { return None };
    let before = text[..first].trim_end();
    let is_plain =
        |kind: &str| before.strip_suffix(kind).is_some_and(|rest| rest.trim_end().ends_with(['{', ';', '}']));
    ["int32", "int64", "std::string"].into_iter().find(|kind| is_plain(kind))
}

#[derive(Default)]
struct Namesakes<'u> {
    functions: Vec<usize>,
    free: Vec<usize>,
    by_class: HashMap<usize, Vec<usize>>,
    by_class_name: HashMap<&'u str, Vec<usize>>,
}

impl<'u> Namesakes<'u> {
    fn add(&mut self, unit: &'u Unit, nodes: &[Node<'u>], k: usize) {
        self.functions.push(k);
        let owner = match nodes[k].class {
            Some(class) => {
                self.by_class.entry(class).or_default().push(k);
                nodes[class].name
            }
            None => {
                self.free.push(k);
                enclosing_class(unit, nodes[k].head)
            }
        };
        if let Some(owner) = owner {
            self.by_class_name.entry(owner).or_default().push(k);
        }
    }

    fn only(all: impl IntoIterator<Item = usize>, fits: impl Fn(&usize) -> bool) -> Option<usize> {
        let mut fitting = all.into_iter().filter(fits);
        fitting.next().filter(|_| fitting.next().is_none())
    }
}

fn find_sites<'u>(
    unit: &'u Unit,
    state: &State,
    nodes: &[Node<'u>],
    nest: &Nest,
    asked: &HashSet<usize>,
    certain: impl Fn(usize) -> bool,
) -> Vec<Site<'u>> {
    let mut arguments: HashMap<&str, Option<&str>> = HashMap::default();
    let text = unit.text.as_str();
    let mut named: HashMap<&str, Vec<usize>> = HashMap::default();
    for (k, node) in nodes.iter().enumerate() {
        if let Some(name) = node.name {
            named.entry(name).or_default().push(k);
        }
    }
    let mut functions: HashMap<&str, Namesakes> = HashMap::default();
    let mut classes: HashMap<&str, Vec<usize>> = HashMap::default();
    for (k, node) in nodes.iter().enumerate() {
        match node.name {
            Some(name) if node.is_class => classes.entry(name).or_default().push(k),
            Some(name) => functions.entry(name).or_default().add(unit, nodes, k),
            None => {}
        }
    }
    let mut heads: HashMap<&str, HashSet<usize>> = HashMap::default();
    let mut rivals: HashMap<&str, Vec<(Arity, bool)>> = HashMap::default();
    for node in nodes.iter().filter(|node| !node.is_class) {
        heads.entry(node.name.unwrap_or("")).or_default().insert(node.head);
    }
    let known: HashSet<usize> = nodes.iter().map(|node| node.head).collect();
    let receivers = receiver_types(unit, &named);
    for body in &tables(unit, state).bodies {
        if named.contains_key(body.name.as_str()) && !known.contains(&body.head) {
            let name = &text[body.head..body.head + body.name.len()];
            heads.entry(name).or_default().insert(body.head);
            let rival = (parameters(text, body.head), visible_everywhere(unit, name, body.head));
            let known = rivals.entry(name).or_default();
            if !known.contains(&rival) {
                known.push(rival);
            }
        }
    }
    let mut used_classes: HashSet<usize> = HashSet::default();
    let mut found = Vec::new();
    let mut bound: HashSet<&str> = HashSet::default();
    for word in word_index(&unit.text).sites_of_all(text, named.keys().copied()) {
        let (name, start, end) = (word.text, word.start, word.end());
        if let Some(unused) = classes.get_mut(name) {
            unused.retain(|&k| {
                let is_used = start < nodes[k].head || start > nodes[k].span.1;
                if is_used {
                    used_classes.insert(k);
                }
                !is_used
            });
        }
        let Some(own) = functions.get(name) else { continue };
        if heads.get(name).is_some_and(|heads| heads.contains(&start)) {
            continue;
        }
        if name_role(unit, start, name.len()) == Role::Binding {
            bound.insert(name);
            continue;
        }
        let mut open = skip_space(text, end, text.len());
        let explicit = byte_at(text, open) == b'<';
        if explicit {
            open = skip_space(text, matching_bracket(text, open, b'<', b'>', text.len()) + 1, text.len());
        }
        let called = byte_at(text, open) == b'(';
        if !called && !explicit || !certain(start) {
            continue;
        }
        let count =
            if called { call_arity_at(&unit.text, open + 1, closing_paren(&unit.text, open)) } else { (0, None) };
        let before = &text[..skip_space_back(text, start)];
        let on_object = before.ends_with('.') || before.ends_with("->");
        let takes = |&k: &usize| accepts(nodes[k].params, count);
        let node = if on_object {
            let class = receiver_name(before).and_then(|name| receivers.get(name).copied().flatten());
            let own = class.and_then(|class| own.by_class_name.get(class));
            Namesakes::only(own.into_iter().flatten().copied(), takes)
        } else if before.ends_with("::") {
            Namesakes::only(own.functions.iter().copied(), takes)
        } else {
            let inner = nest.around(start).filter_map(|class| own.by_class.get(&class)).flatten();
            Namesakes::only(own.free.iter().chain(inner).copied(), takes)
        };
        let Some(node) = node else { continue };
        let mut hidden = None;
        let mut may_take = |&(rival, visible): &(Arity, bool)| {
            let reaches = |hidden: &mut Option<bool>| *hidden.get_or_insert_with(|| rebound(unit, state, name, start));
            accepts(rival, count) && (visible || on_object || reaches(&mut hidden))
        };
        if rivals.get(name).is_some_and(|rivals| rivals.iter().any(&mut may_take)) {
            continue;
        }
        let mut argument = || {
            let inside = slice(text, open + 1, paren_end(text, open + 1));
            let given = (*arguments.entry(inside).or_insert_with(|| argument_type(unit, inside)))?;
            if !explicit {
                return Some(given);
            }
            let written = text[skip_space(text, end, text.len()) + 1..open].trim_end().strip_suffix('>')?.trim();
            SIZES.iter().map(|one| one.0).find(|&one| one == written)
        };
        let argument = if called && asked.contains(&node) { argument() } else { None };
        found.push((name, Site { node, around: nest.around(start).collect(), argument }));
    }
    let usable = |name: &str, site: &Site| {
        !bound.contains(name) && nodes[site.node].class.is_none_or(|class| used_classes.contains(&class))
    };
    found.into_iter().filter(|(name, site)| usable(name, site)).map(|(_, site)| site).collect()
}

fn template_parameter(text: &str, head: usize) -> Option<(&str, &str)> {
    let start = text[..head].rfind([';', '{', '}']).map_or(0, |i| i + 1);
    let inside = text[start..head].split_once("template")?.1.trim_start().strip_prefix('<')?;
    let (parameter, result) = inside.split_once('>')?;
    let mut words = parameter.split_whitespace();
    let name = words.next().filter(|word| matches!(*word, "typename" | "class")).and(words.next())?;
    words.next().is_none().then_some((name, result))
}

struct Deduced<'u> {
    name: &'u str,
    by_pointer: bool,
}

fn deduced_parameter<'u>(text: &'u str, node: &Node) -> Option<Deduced<'u>> {
    let start = text[..node.head].rfind([';', '{', '}']).map_or(0, |i| i + 1);
    let open = text[node.head..].find('(').map(|i| node.head + i + 1)?;
    let mut taken = slice(text, open, paren_end(text, open)).trim();
    let is_name = |name: &str| !name.is_empty() && first_word(name) == name;
    if let Some(name) = taken.strip_prefix("auto ").map(str::trim_start) {
        let is_plain = is_name(name) && !text[start..node.head].contains('<');
        return is_plain.then_some(Deduced { name, by_pointer: false });
    }
    let (name, result) = template_parameter(text, node.head)?;
    if let Some((first, second)) = taken.split_once(',') {
        second.trim().strip_prefix("int32 ").filter(|name| is_name(name.trim_start()))?;
        taken = first.trim_end();
    }
    let constant = taken.strip_prefix("const ").map(str::trim_start);
    let rest = constant.unwrap_or(taken).strip_prefix(name)?;
    let by_pointer = constant.is_none() && rest.trim_start().starts_with('*');
    let value = match rest.trim_start().strip_prefix('&') {
        Some(value) => value,
        None if by_pointer => &rest.trim_start()[1..],
        None if constant.is_some() => return None,
        None => rest.strip_prefix(' ')?,
    };
    (is_name(value.trim_start()) && !result.contains('<')).then_some(Deduced { name, by_pointer })
}

pub(super) fn size_test(condition: &str) -> Option<bool> {
    let inside = condition.strip_prefix("sizeof")?.trim_start().strip_prefix('(')?;
    let (ty, comparison) = inside.split_once(')')?;
    let digits = comparison.trim().trim_start_matches(['=', '!', '<', '>']).trim_start();
    if !matches!(digits.as_bytes(), [b'0'..=b'9']) {
        return None;
    }
    holds(condition, ty.trim(), ty.trim())
}

fn holds(condition: &str, parameter: &str, argument: &str) -> Option<bool> {
    let compact: String = condition.split_whitespace().collect();
    let size = SIZES.iter().find(|one| one.0 == argument).map(|one| one.1);
    let part = |part: &str| {
        let inner = part.strip_prefix("!(").and_then(|rest| rest.strip_suffix(')'));
        let (wanted, part) = match inner {
            Some(inner) => (false, inner),
            None => part.strip_prefix('!').map_or((true, part), |rest| (false, rest)),
        };
        if let Some(rest) = part.strip_prefix("sizeof(").filter(|_| wanted || inner.is_some()) {
            let (size, rest) = (size?, rest.strip_prefix(parameter)?.strip_prefix(')')?);
            let digits = rest.trim_start_matches(['=', '!', '<', '>']);
            let number: u64 = digits.parse().ok()?;
            let is_met = match &rest[..rest.len() - digits.len()] {
                "==" => size == number,
                "!=" => size != number,
                ">" => size > number,
                ">=" => size >= number,
                "<" => size < number,
                "<=" => size <= number,
                _ => return None,
            };
            return Some(is_met == wanted);
        }
        if let Some(rest) = part.strip_prefix("std::is_integral_v<") {
            let is_asked = wanted && argument == "int32" && rest.strip_prefix(parameter) == Some(">");
            return is_asked.then_some(true);
        }
        let other =
            part.strip_prefix("std::is_same_v<")?.strip_prefix(parameter)?.strip_prefix(',')?.strip_suffix('>')?;
        let is_known = other == "std::string" || SIZES.iter().any(|one| one.0 == other);
        is_known.then_some((other == argument) == wanted)
    };
    let all = |chain: &str| chain.split("&&").map(part).try_fold(true, |all, one| Some(all & one?));
    compact.split("||").map(all).try_fold(false, |any, one| Some(any | one?))
}

fn decided_arms(text: &str, arms: Vec<Arm>, nodes: &[Node], calls: &[Site]) -> Vec<(usize, usize)> {
    let is_taken = |arm: &Arm| {
        let Some(Condition { span: (start, end), wanted }) = arm.undecided else { return false };
        let Some(k) = arm.node.filter(|&k| nodes[k].live) else { return false };
        let Some(Deduced { name, by_pointer }) = deduced_parameter(text, &nodes[k]) else { return false };
        calls.iter().filter(|call| call.node == k).any(|call| {
            let argument = call.argument.and_then(|one| if by_pointer { one.strip_suffix('*') } else { Some(one) });
            let is_met = argument.and_then(|argument| holds(&text[start..end], name, argument)) == Some(wanted);
            is_met && is_live(nodes, &call.around)
        })
    };
    arms.into_iter().filter(|arm| !is_taken(arm)).map(|arm| arm.span).collect()
}

fn operator_use(text: &str, at: usize, size: usize, objects: &HashSet<&str>) -> Option<&'static str> {
    const BEFORE_ASSIGN: [char; 12] = ['=', '!', '<', '>', '+', '-', '*', '/', '%', '&', '|', '^'];
    let is_assigned = |before: &str| before.strip_suffix('=').is_some_and(|rest| !rest.ends_with(BEFORE_ASSIGN));
    let (before, after) = (text[..at].trim_end(), text[at + size..].trim_start());
    if let Some(rest) = before.strip_suffix('*') {
        return (is_assigned(rest.trim_end()) && after.starts_with(';')).then_some("*");
    }
    let is_condition = before.strip_suffix('(').is_some_and(|rest| {
        let rest = rest.trim_end();
        &rest[word_start(rest, rest.len())..] == "if"
    });
    if !is_condition && !is_assigned(before) {
        return None;
    }
    for (symbol, open, close) in [("[]", '[', ']'), ("()", '(', ')')] {
        let inside = after.strip_prefix(open).and_then(|rest| rest.split_once(close));
        if let Some((inside, rest)) = inside.filter(|_| !is_condition) {
            let is_number = !inside.is_empty() && inside.bytes().all(|b| b.is_ascii_digit());
            return (is_number && rest.trim_start().starts_with(';')).then_some(symbol);
        }
    }
    let symbol = OPERATORS[..7].iter().copied().find(|symbol| after.starts_with(symbol))?;
    let other = after[symbol.len()..].trim_start();
    let name = first_word(other);
    let end = other[name.len()..].trim_start();
    let is_last = if is_condition { symbol == "==" && end.starts_with(')') } else { end.starts_with(';') };
    (is_last && objects.contains(name)).then_some(symbol)
}

fn count_methods<'u>(nodes: &[Node<'u>]) -> HashMap<(usize, &'u str), usize> {
    let mut out = HashMap::default();
    for (class, name) in nodes.iter().filter_map(|node| Some((node.class?, node.name?))) {
        *out.entry((class, name)).or_default() += 1;
    }
    out
}

fn mark_constructed(
    unit: &Unit,
    state: &State,
    nodes: &mut [Node],
    nest: &Nest,
    certain: impl Fn(usize) -> bool,
) -> HashSet<usize> {
    let text = unit.text.as_str();
    let mut classes: HashMap<&str, Option<usize>> = HashMap::default();
    for (k, node) in nodes.iter().enumerate().filter(|(_, node)| node.is_class) {
        if let Some(name) = node.name {
            classes.entry(name).and_modify(|known| *known = None).or_insert(Some(k));
        }
    }
    if classes.is_empty() {
        return HashSet::default();
    }
    let tables = tables(unit, state);
    let (mut used, mut redeclared) = (HashMap::<usize, u8>::default(), HashSet::<&str>::default());
    let (mut addressed, mut created) = (HashSet::default(), HashSet::<usize>::default());
    let mut objects: HashMap<usize, Vec<(&str, usize, usize)>> = HashMap::default();
    let definitions = OnceCell::new();
    for word in word_index(&unit.text).sites_of_all(text, classes.keys().copied()) {
        let Some(k) = classes[word.text] else { continue };
        let before = skip_space_back(text, word.start);
        let last = before.checked_sub(1);
        if matches!(last.map_or("", |i| word_before(text, i).0), "struct" | "class") {
            if word.start != nodes[k].head {
                redeclared.insert(word.text);
            }
            continue;
        }
        let open = skip_space(text, word.end(), text.len());
        if byte_at(text, open) != b'<' || nest.around(word.start).next().is_some() || !certain(word.start) {
            continue;
        }
        let close = closing_angle(&unit.text, open);
        let is_known = |part: &str| {
            let part = part.trim();
            let read = || type_definition_counts(text).into_iter().collect::<HashMap<_, _>>();
            let is_own = || definitions.get_or_init(read).get(part) == Some(&1);
            part == "std::string" || SIZES.iter().any(|one| one.0 == part) || is_own()
        };
        let arguments = slice(text, open + 1, close);
        if arguments.contains('<') || !arguments.split(',').all(is_known) || enclosing_class(unit, word.start).is_some()
        {
            continue;
        }
        let conversion = if arguments.trim() == "int32" { CONVERSION | FROM_INT } else { CONVERSION };
        let is_number = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
        let body = tables.first_body_around(word.start);
        let in_file = || innermost(scopes_of(&unit.text), word.start).is_none();
        let after = text[(close + 1).min(text.len())..].trim_start();
        let head = text[..before].trim_end();
        let is_static = head.strip_suffix("static").is_some_and(|rest| rest.trim_end().ends_with([';', '{', '}']));
        let starts = last.is_none_or(|i| matches!(byte_at(text, i), b';' | b'{' | b'}'));
        if !starts && !is_static {
            let value = after.strip_prefix('(').and_then(|rest| rest.split_once(')'));
            let value = value.filter(|(_, rest)| body.is_some() && rest.trim_start().starts_with(';'));
            let value = value.map(|(value, _)| value.trim());
            if value == Some("") && (head.ends_with('=') || head.ends_with("new")) {
                *used.entry(k).or_default() |= CONSTRUCTOR;
            } else if value.is_some_and(is_number) && head.ends_with('=') {
                *used.entry(k).or_default() |= conversion;
            }
            let method = after.strip_prefix("::").map(|rest| first_word(rest.trim_start()));
            let is_address = head.strip_suffix('&').is_some_and(|rest| rest.trim_end().ends_with('='));
            if let Some(method) = method.filter(|_| is_address && body.is_some()) {
                if after[2..].trim_start()[method.len()..].trim_start().starts_with(';') {
                    addressed.insert((k, method));
                }
            }
            continue;
        }
        let object = first_word(after);
        let rest = after[object.len()..].trim_start();
        if object.is_empty() {
            continue;
        }
        let form = rest.split_once(';').map_or("-", |(form, _)| form.trim_end());
        let inside = |open: char, close: char| form.strip_prefix(open).and_then(|rest| rest.strip_suffix(close));
        let uses = match (body.is_some(), form) {
            (true, "") if is_static => CONSTRUCTOR,
            _ if is_static => 0,
            (true, "" | "{}") => OBJECT,
            (true, _) if inside('[', ']').is_some_and(is_number) => CONSTRUCTOR | DESTRUCTOR,
            (true, _) if inside('(', ')').is_some_and(is_number) => conversion,
            (false, "") if in_file() => OBJECT,
            _ => 0,
        };
        *used.entry(k).or_default() |= uses;
        if let Some(body) = body.filter(|_| form.is_empty() && !is_static) {
            created.insert(k);
            objects.entry(k).or_default().push((object, word.start, body.end));
        }
    }
    let is_single = |k: &usize| nodes[*k].name.is_some_and(|name| !redeclared.contains(name));
    used.retain(|k, _| is_single(k));
    created.retain(is_single);
    objects.retain(|k, _| is_single(k));
    addressed.retain(|(k, _)| is_single(k));
    let mut constructors: HashMap<usize, usize> = HashMap::default();
    for node in nodes.iter() {
        if let Some(class) = node.class.filter(|&class| node.name.is_some() && node.name == nodes[class].name) {
            *constructors.entry(class).or_default() += usize::from(!text[..node.head].trim_end().ends_with('~'));
        }
    }
    let mut symbols: HashMap<&str, usize> = HashMap::default();
    for (_, symbol, _) in operators(&unit.text) {
        *symbols.entry(symbol).or_default() += 1;
    }
    let mut called: HashSet<(usize, &str)> = HashSet::default();
    let with_operators: HashSet<usize> =
        nodes.iter().filter(|node| node.symbol.is_some()).filter_map(|node| node.class).collect();
    let mut declared_once: HashMap<&str, bool> = HashMap::default();
    for class in with_operators {
        let Some(objects) = objects.get(&class) else { continue };
        let mut is_declared_once = |name| {
            *declared_once.entry(name).or_insert_with(|| {
                let mut declared = word_index(&unit.text).sites(name).filter(|&at| declares(unit, at, name.len()));
                declared.next().is_some() && declared.next().is_none()
            })
        };
        let names: HashSet<&str> = objects.iter().map(|one| one.0).filter(|name| is_declared_once(name)).collect();
        for &(object, start, end) in objects.iter().filter(|one| names.contains(one.0)) {
            let sites = word_index(&unit.text).sites_between(object, start, end).filter(|&at| certain(at));
            let uses = sites.filter_map(|at| operator_use(text, at, object.len(), &names));
            called.extend(uses.map(|symbol| (class, symbol)));
        }
    }
    let methods = OnceCell::new();
    for k in 0..nodes.len() {
        let Some(class) = nodes[k].class else { continue };
        let (uses, head) = (used.get(&class).copied().unwrap_or(0), nodes[k].head);
        let Some(name) = nodes[k].name else {
            let Some(symbol) = nodes[k].symbol else { continue };
            let count = usize::from(symbol != "*");
            nodes[k].live |= called.contains(&(class, symbol))
                && symbols.get(symbol) == Some(&1)
                && nodes[k].params == (count, Some(count));
            continue;
        };
        let is_alone = || methods.get_or_init(|| count_methods(nodes)).get(&(class, name)) == Some(&1);
        if addressed.contains(&(class, name)) && is_alone() {
            nodes[k].live = true;
        }
        if uses == 0 {
            continue;
        }
        let start = statement_start(&unit.text, head);
        let is_virtual = word_sites(&text[start..head], |word| word == "virtual", 0).next().is_some();
        let is_destructor = text[..head].trim_end().ends_with('~');
        let is_constructor = nodes[k].name == nodes[class].name && !is_destructor;
        let is_default = is_constructor && nodes[k].params.0 == 0 && nodes[k].params.1.is_some();
        let is_conversion = || {
            let open = head + text[head..].find('(').unwrap_or(0) + 1;
            let kind = first_word(text[open..].trim_start());
            let is_own = || template_parameter(text, nodes[class].head).is_some_and(|(name, _)| name == kind);
            is_constructor
                && constructors.get(&class) == Some(&1)
                && nodes[k].params == (1, Some(1))
                && text[open..].trim_start()[kind.len()..].starts_with(' ')
                && (kind == "int32" || uses & FROM_INT > 0 && is_own())
        };
        nodes[k].live |= is_virtual && uses & VIRTUAL > 0
            || is_destructor && uses & DESTRUCTOR > 0
            || is_default && uses & CONSTRUCTOR > 0
            || uses & CONVERSION > 0 && is_conversion();
    }
    created
}

fn is_live(nodes: &[Node], around: &[usize]) -> bool {
    around.iter().all(|&k| {
        let node = &nodes[k];
        if node.is_class {
            around.iter().any(|&inner| nodes[inner].class == Some(k) && nodes[inner].live)
        } else {
            node.live
        }
    })
}

fn revive(nodes: &mut [Node], sites: &[Site]) {
    let mut waiting: HashMap<usize, Vec<usize>> = HashMap::default();
    for (k, site) in sites.iter().enumerate() {
        for &node in &site.around {
            waiting.entry(node).or_default().push(k);
        }
    }
    let mut left: Vec<usize> = (0..sites.len()).collect();
    while let Some(k) = left.pop() {
        let Site { node, around, .. } = &sites[k];
        if !nodes[*node].live && is_live(nodes, around) {
            nodes[*node].live = true;
            left.extend(waiting.get(node).into_iter().flatten());
        }
    }
}

fn find_dead_code(unit: &Unit, state: &State) -> DeadCode {
    let text = unit.text.as_str();
    let lambdas = lambda_definitions(&unit.text, 0, text.len()).into_iter();
    let pointers = closure_pointers(unit);
    let uncalled = lambdas.filter(|lambda| {
        lambda.generic
            && !sorts_with(unit, lambda.start)
            && !lambda_called(unit, state, lambda)
            && !becomes_a_pointer(unit, state, &pointers, lambda)
            && !is_demanded(unit, lambda.body)
    });
    let mut unnamed: Vec<(usize, usize)> = uncalled.map(|lambda| (lambda.start, lambda.stop)).collect();
    unnamed.extend(requirement_spans(&unit.text));
    unnamed.extend(unreached_defers(&unit.text));
    unnamed.extend(unused_specialized_parts(unit));
    unnamed.extend(unused_specialized_definitions(unit, state));
    unnamed.extend(consteval_arms(&unit.text));
    let mut arms = discarded_arms(unit);
    let operands = unevaluated_spans(text);
    let is_noexcept = |&(open, _): &(usize, usize)| text[..skip_space_back(text, open)].ends_with("noexcept");
    let (noexcept, counted): (Vec<_>, Vec<_>) = operands.iter().copied().partition(is_noexcept);
    let mut all = operands;
    all.extend(&unnamed);

    let (mut nodes, nest) = find_nodes(unit, state);
    let (mut calls, mut created) = (Vec::<Site>::new(), HashSet::default());
    if !nodes.is_empty() {
        let skipped = span_index(merge_spans(all.iter().copied().chain(arms.iter().map(|arm| arm.span))));
        let certain = |at| !in_span(&skipped, at) && !in_default_argument(unit, at);
        for arm in &mut arms {
            let node = nest.around(arm.span.0).next().filter(|&k| !nodes[k].is_class && nodes[k].class.is_none());
            arm.undecided = arm.undecided.filter(|_| node.is_some());
            arm.node = node;
        }
        let asked: HashSet<usize> =
            arms.iter().filter(|arm| arm.undecided.is_some()).filter_map(|arm| arm.node).collect();
        let left = find_sites(unit, state, &nodes, &nest, &asked, certain);
        calls.extend(left.iter().filter(|site| site.argument.is_some()).cloned());
        created = mark_constructed(unit, state, &mut nodes, &nest, certain);
        revive(&mut nodes, &left);
    }
    let arms = decided_arms(text, arms, &nodes, &calls);
    all.extend(&arms);
    let (mut generic, mut uninstantiated) = (Vec::new(), unnamed.clone());
    let mut inner: HashMap<usize, Vec<(usize, usize)>> = HashMap::default();
    for node in nodes.iter().filter(|node| !node.is_class) {
        if let Some(class) = node.class {
            inner.entry(class).or_default().push(node.span);
        }
    }
    for (k, node) in nodes.iter().enumerate() {
        generic.push(node.span);
        if !node.is_class {
            if !node.live {
                uninstantiated.push(node.span);
            }
            continue;
        }
        let mut at = node.span.0;
        for &(start, end) in inner.get(&k).into_iter().flatten() {
            if at < start {
                all.push((at, start));
            }
            at = at.max(end);
        }
        all.push((at, node.span.1));
    }
    all.extend(&uninstantiated);
    let values = template_values(unit);
    all.extend(&values);
    unnamed.extend(values);
    let noexcept = span_index(merge_spans(noexcept));
    let mut counts: Vec<_> =
        all.iter().copied().filter(|span| noexcept.starts.binary_search(&span.0).is_err()).collect();
    counts.extend(counted);
    let unused_classes = nodes.iter().enumerate().filter(|(k, node)| node.is_class && !created.contains(k));
    DeadCode {
        unused_classes: span_index(merge_spans(unused_classes.map(|(_, node)| node.span))),
        classes: nodes.iter().filter(|node| node.is_class).map(|node| node.span.0).collect(),
        class_spans: span_index(merge_spans(nodes.iter().filter(|node| node.is_class).map(|node| node.span))),
        counts: span_index(merge_spans(counts)),
        noexcept,
        uninstantiated: span_index(merge_spans(uninstantiated)),
        unnamed: span_index(merge_spans(unnamed)),
        generic: span_index(merge_spans(generic)),
        arms: span_index(merge_spans(arms)),
        all: span_index(merge_spans(all)),
    }
}

pub fn names_a_type(text: &Text, open: usize) -> bool {
    let close = closing_paren(text, open);
    let inside = slice(text, open + 1, close).trim();
    let after = byte_at(text, skip_space(text, close + 1, text.len()));
    if matches!(after, b'(' | b'[') {
        let indirect = inside.trim_end_matches(['*', '&', ' ']);
        if indirect.len() < inside.len() && (indirect.is_empty() || indirect.ends_with("::")) {
            return true;
        }
    }
    let start = close - slice(text, open + 1, close).trim_start().len();
    let mut parts = split_params_at(text, start, start + inside.len()).into_iter();
    let is_type = |part: &str| {
        let part = part.trim();
        let word = first_word(part);
        let rest = part[word.len()..].trim_start();
        matches!(word, "const" | "volatile")
            || is_calls_numeric(word) && !rest.starts_with(['(', '{', ':'])
            || word_here(part, 0, "void") && !rest.starts_with('(')
    };
    !inside.is_empty() && parts.any(is_type)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_checked(text: &str) -> bool {
        let unit = Unit::new(text, "x.em").unwrap();
        dead_code(&unit, &State::default()).checks_types(text.find("here").unwrap())
    }

    #[test]
    fn objects_use_special_members() {
        let class = |member: &str, use_: &str| {
            is_checked(&format!(
                "template<typename T> struct W {{ T v; {member} {{ here(); }} }}; void g() {{ {use_} }}"
            ))
        };
        for member in ["W()", "~W()", "virtual void m()"] {
            assert!(class(member, "W<int32> w;"), "{member}");
            assert!(!class(member, "W<int32>* w;"), "{member}");
            assert!(!class(member, "if constexpr (false) { W<int32> w; }"), "{member}");
            assert!(!class(member, "struct L { W<int32> w; };"), "{member}");
        }
        assert!(!class("W() { } W(int32 a)", "W<int32> w;"));
        assert!(!class("void m()", "W<int32> w;"));
        assert!(!is_checked("template<typename T> struct W { W() { here(); } }; template<> struct W<int32> { }; void g() { W<int32> w; }"));
    }

    #[test]
    fn uses_of_a_class_template() {
        let class = |member: &str, use_: &str| {
            is_checked(&format!("template<typename T> struct W {{ T v; {member} {{ here(); }} }}; {use_}"))
        };
        let equal = "bool operator==(const W& o) const";
        for (member, use_) in [
            ("W()", "W<int32> w;"),
            ("virtual void m()", "W<int32> w;"),
            ("W()", "void g() { W<float64> w; }"),
            ("W()", "void g() { W<int32> w{}; }"),
            ("~W()", "void g() { W<int32> w{}; }"),
            ("W()", "void g() { W<int32> w[2]; }"),
            ("W()", "void g() { auto w = W<int32>(); }"),
            ("W()", "void g() { auto w = new W<int32>(); }"),
            ("W(int32 a = 1)", "void g() { W<int32> w; }"),
            ("W(int32 a)", "void g() { W<int32> w(1); }"),
            ("void m()", "void g() { W<int32> w; auto p = &W<int32>::m; }"),
            (equal, "void g() { W<int32> w; bool b = w == w; }"),
            (equal, "void g() { W<int32> w; if (w == w) { } }"),
            (equal, "void g() { W<int32> w; W<int32> x; bool b = w == x; }"),
            ("bool operator<(const W& o) const", "void g() { W<int32> w; bool b = w < w; }"),
            ("bool operator>=(const W& o) const", "void g() { W<int32> w; bool b = w >= w; }"),
            ("W operator+(const W& o) const", "void g() { W<int32> w; auto b = w + w; }"),
            ("T operator[](int32 i) const", "void g() { W<int32> w; auto b = w[0]; }"),
            ("T operator()(int32 i) const", "void g() { W<int32> w; auto b = w(0); }"),
            ("T operator*() const", "void g() { W<int32> w; auto b = *w; }"),
            ("~W()", "W<int32> w;"),
            ("~W()", "void g() { W<int32> w[2]; }"),
            ("virtual void m()", "void g() { W<int32> w{}; }"),
            ("W()", "void g() { W<std::string> w; }"),
            ("W()", "struct S { }; void g() { W<S> w; }"),
            ("W()", "void g() { static W<int32> w; }"),
            ("W(T a)", "void g() { W<int32> w(1); }"),
            ("W(int32 a)", "void g() { W<int32> w = W<int32>(1); }"),
        ] {
            assert!(class(member, use_), "{member} {use_}");
        }
        for (member, use_) in [
            ("W()", "struct O { W<int32> w; };"),
            ("W()", "void g() { std::vector<W<int32>> v; }"),
            ("W()", "void g() { W<S> w; }"),
            ("~W()", "void g() { static W<int32> w; }"),
            ("W(int32 a)", "void g() { W<int32> w; }"),
            ("W(T a)", "void g() { W<float64> w(1); }"),
            (equal, "void g() { W<int32> w; bool b = w != w; }"),
            ("T operator*() const", "void g() { W<int32> w; auto b = 2 * w; }"),
            ("W operator+(const W& o) const", "void g() { W<int32> w; auto b = w + 1; }"),
            (equal, "void g() { W<int32> w; w; }"),
            (equal, "bool operator==(int32 a, S b); void g() { W<int32> w; bool b = w == w; }"),
        ] {
            assert!(!class(member, use_), "{member} {use_}");
        }
    }

    #[test]
    fn closures_become_pointers() {
        let text = "void g() { auto k = [](auto x) { here(); }; void (*p)(int32) = k; }";
        assert!(is_checked(text));
        assert!(!is_checked(&text.replace(" = k;", ";")));
        assert!(!is_checked(&text.replace("p)(int32)", "p)(int32, int32)")));
        for text in [
            "void g() { auto k = [](auto x) { here(); }; void (*p)(int64) = k; }",
            "void g() { auto k = [](auto x, auto y) { here(); }; void (*p)(int32, int32) = k; }",
            "void g() { auto k = [](auto x) { here(); return x; }; int32 (*p)(int32) = k; }",
            "void g() { void (*p)(int32) = [](auto x) { here(); }; }",
            "void h(void (*p)(int32)) { } void g() { h([](auto x) { here(); }); }",
            "void g() { auto i = std::find_if(v.begin(), v.end(), [](auto x) { here(); return true; }); }",
        ] {
            assert!(is_checked(text), "{text}");
        }
        assert!(!is_checked("void h(auto p) { } void g() { h([](auto x) { here(); }); }"));
    }

    #[test]
    fn arms_decided_by_a_call() {
        let arm = |head: &str, condition: &str, call: &str| {
            is_checked(&format!(
                "template<typename T> {head} {{ if constexpr ({condition}) {{ here(); }} }} void g() {{ {call} }}"
            ))
        };
        for (head, condition, call) in [
            ("void h(T x)", "sizeof(T) == 4", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4", "h(1.5f);"),
            ("void h(T x)", "sizeof(T) == 8", "h(1.5);"),
            ("void h(T x)", "sizeof(T) == 8", "h<int64>(1);"),
            ("void h(T x)", "sizeof(T) >= 4 && sizeof(T) <= 8", "h(1);"),
            ("void h(T x)", "std::is_same_v<T, int32>", "h(1);"),
            ("void h(T x)", "!std::is_same_v<T, std::string>", "h(1);"),
            ("void h(const T& x)", "sizeof(T) == 4", "int32 k = 1; h(k);"),
            ("void h(T& x)", "sizeof(T) == 4", "int32 k = 1; h(k);"),
            ("void h(T* x)", "sizeof(T) == 4", "int32 k = 1; h(&k);"),
            ("void h(T x, int32 y)", "sizeof(T) == 4", "h(1, 2);"),
            ("void h(T x)", "sizeof(T) == 1", "h(true);"),
            ("void h(T x)", "sizeof(T) == 1", "h<bool>(1);"),
            ("void h(T x)", "sizeof(T) == 4", "h(-1);"),
            ("void h(T x)", "sizeof(T) == 8", "int64 k = 1; h(k);"),
            ("void h(T x)", "sizeof(T) < 8", "h(1);"),
            ("void h(T x)", "!(sizeof(T) == 8)", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4 || sizeof(T) == 8", "h(1);"),
            ("void h(T x)", "std::is_integral_v<T>", "h(1);"),
            ("void h(T x)", "std::is_same_v<T, std::string>", "std::string s = 1; h(s);"),
        ] {
            assert!(arm(head, condition, call), "{head} {condition} {call}");
        }
        let text = "void h(auto x) { if constexpr (sizeof(x) == 1) { } else { here(); } } void g() { h(1); }";
        assert!(is_checked(text));
        assert!(!is_checked(&text.replace("== 1", "== 4")));
        for (head, condition, call) in [
            ("void h(T x)", "sizeof(T) == 1", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4", "h(1.5);"),
            ("void h(T x)", "sizeof(T) == 4", "h<int64>(1);"),
            ("void h(T x)", "sizeof(T) == 4", "h(k);"),
            ("void h(T x)", "std::is_same_v<T, S>", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4 || true", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4", ""),
            ("void h(T* x)", "sizeof(T) == 4", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4", "int32 k = 1; h(&k);"),
            ("void h(T x)", "!sizeof(T) == 8", "h(1);"),
            ("void h(T x)", "std::is_integral_v<T>", "h(1.5);"),
            ("void h(T x)", "sizeof(T) == N", "h(1);"),
            ("void h(T x)", "sizeof(T) == 4", "if constexpr (false) { h(1); }"),
        ] {
            assert!(!arm(head, condition, call), "{head} {condition} {call}");
        }
    }

    #[test]
    fn unfinished_specializations() {
        let text =
            "template<typename T> struct N { }; template<> struct N<int32> { static int64 k() { 2; } int64 m() { } };";
        for end in (0..=text.len()).filter(|&end| text.is_char_boundary(end)) {
            let unit = Unit::new(&text[..end], "x.em").unwrap();
            dead_code(&unit, &State::default());
        }
    }
}

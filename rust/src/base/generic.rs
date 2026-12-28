use super::brackets::{in_span, merge_spans, span_index, SpanIndex};
use super::maps::{HashMap, HashSet, OrderedMap};
use super::nesting::{head_end, partner, round_around, Angle, Curly, Round, Squares};
use super::pattern::Pattern;
use super::patterns::*;
use super::scopes::{back_token, body_after, is_word, opens_body, outside_functions, word_before, word_sites};
use super::statements::word_end;
use super::text::{byte_at, char_before, chars_back, slice, trim_space_end, trim_space_start, Text, TextIndex};
use super::unit::{State, Unit};
use crate::flow::{constexpr_literal, lambda_definitions, parse_flow_statement, skip_space, unwrapped};
use crate::patterns;

patterns! {
    BOUND_LAMBDA = [r"\bauto\s+([A-Za-z_]\w*)\s*=\s*$"];
    TEMPLATE_OPEN = [r"\btemplate\s*<"];
    ELSE_WORD = [r"else\b"];
}

const CONTROL_HEADS: [&str; 5] = ["for", "if", "while", "switch", "catch"];

fn auto_paren(text: &Text, at: usize) -> Option<usize> {
    if byte_at(text, at) == b'(' {
        Some(at)
    } else {
        round_around(text, at)
    }
}

fn bound_name(before: &str) -> Option<&str> {
    BOUND_LAMBDA.search(before)?.get(1)
}

fn generic_lambda_spans(unit: &Unit) -> Vec<(usize, usize)> {
    let (text, mut named) = (&unit.text, Vec::new());
    let (squares, mut anywhere) = (Squares::new(text), None);
    for m in AUTO_PARAM.find_iter(text) {
        let Some(p) = auto_paren(text, m.start()) else { continue };
        let Some(j) = back_token(unit, p).filter(|&j| byte_at(text, j) == b']') else {
            continue;
        };
        let Some(open) = body_after(text, p) else { continue };
        let name = match squares.before(j) {
            Some(capture) => bound_name(&text[chars_back(text, capture, 128)..capture]),
            None => *anywhere.get_or_insert_with(|| {
                bound_name(&text[..text.len() - char_before(text, text.len()).map_or(0, char::len_utf8)])
            }),
        };
        if let Some(name) = name {
            named.push((open, partner::<Curly>(text, open), name));
        }
    }
    let Some(first) = named.iter().map(|&(_, close, _)| close).min() else {
        return Vec::new();
    };
    let mut last: HashMap<&str, usize> = named.iter().map(|&(_, _, name)| (name, 0)).collect();
    let sites: Vec<_> = word_sites(text, |name| last.contains_key(name), first).collect();
    for word in sites {
        if word.start == 0 || byte_at(text, word.start - 1) != b'.' {
            last.insert(word.text, word.start);
        }
    }
    named.into_iter().filter(|(_, close, name)| last[name] < *close).map(|(open, close, _)| (open, close)).collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericBody {
    pub open: usize,
    pub close: usize,
    pub name: Option<String>,
    pub head: Option<usize>,
}

struct GenericBodies(Vec<GenericBody>);

pub fn generic_bodies(unit: &Unit) -> &[GenericBody] {
    &unit.cached(|| GenericBodies(find_generic_bodies(unit))).0
}

struct Ahead {
    pattern: &'static Pattern,
    known: Option<(usize, Option<usize>)>,
}

impl Ahead {
    fn new(pattern: &'static Pattern) -> Ahead {
        Ahead { pattern, known: None }
    }

    fn from(&mut self, text: &str, start: usize) -> Option<usize> {
        match self.known {
            Some((from, found)) if from <= start && found.is_none_or(|at| at >= start) => found,
            _ => {
                let found = self.pattern.search_at(text, start).map(|m| m.start());
                self.known = Some((start, found));
                found
            }
        }
    }
}

/// Behind `requires (sizeof(T) > 4)`, whose word looks like the name of a function.
fn constraint_end(text: &Text, start: usize) -> usize {
    let blank = |at: usize| at + text[at..].len() - text[at..].trim_start().len();
    let Some(rest) = text[blank(start)..].strip_prefix("requires") else { return start };
    let mut at = text.len() - rest.len();
    loop {
        let open = blank(at);
        if byte_at(text, open) != b'(' {
            return at;
        }
        at = (partner::<Round>(text, open) + 1).min(text.len());
        let next = blank(at);
        if !text[next..].starts_with("&&") && !text[next..].starts_with("||") {
            return at;
        }
        at = next + 2;
    }
}

#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
fn list_end(unit: &Unit, open: usize) -> usize {
    let tokens = super::tokens::TokenIndex::of(unit);
    let end = tokens.count_before(open).checked_sub(1).and_then(|template| tokens.template_end(template));
    end.map_or_else(|| partner::<Angle>(&unit.text, open), |end| tokens.at(end))
}

#[cfg(not(all(feature = "model", feature = "names", feature = "decl")))]
fn list_end(unit: &Unit, open: usize) -> usize {
    partner::<Angle>(&unit.text, open)
}

fn find_generic_bodies(unit: &Unit) -> Vec<GenericBody> {
    let text = &unit.text;
    let mut bodies = OrderedMap::new();
    let (mut calls, mut types) = (Ahead::new(&CALL_HEAD), Ahead::new(&SCOPE_TYPE));
    for m in TEMPLATE_OPEN.find_iter(text) {
        let i = list_end(unit, m.end() - 1) + 1;
        let Some(j) = (i <= text.len()).then(|| head_end(text, i)).flatten() else {
            continue;
        };
        if byte_at(text, j) != b'{' {
            continue;
        }
        let i = constraint_end(text, i);
        let call = calls.from(text, i).filter(|&at| at < j && types.from(text, i).is_none_or(|kind| kind >= at));
        let name = call.map(|at| text[at..word_end(text, at)].to_string());
        bodies.insert(j, GenericBody { open: j, close: partner::<Curly>(text, j), name, head: call });
    }
    for m in AUTO_PARAM.find_iter(text) {
        let Some(p) = auto_paren(text, m.start()) else { continue };
        let Some(j) = back_token(unit, p).filter(|&j| is_word(text, Some(j))) else {
            continue;
        };
        let Some(open) = body_after(text, p) else { continue };
        let (word, head) = word_before(text, j);
        if CONTROL_HEADS.contains(&word) {
            continue;
        }
        bodies.or_insert_with(open, || GenericBody {
            open,
            close: partner::<Curly>(text, open),
            name: Some(word.to_string()),
            head: Some(head),
        });
    }
    bodies.into_items().map(|(_, body)| body).collect()
}

#[derive(Default)]
pub struct CalledBodies {
    pub called: HashSet<usize>,
    pub ambiguous: HashSet<String>,
}

pub fn called_bodies(unit: &Unit) -> &CalledBodies {
    unit.cached(|| find_called_bodies(unit, generic_bodies(unit)))
}

fn find_called_bodies(unit: &Unit, bodies: &[GenericBody]) -> CalledBodies {
    let text = &unit.text;
    let mut heads: HashMap<&str, (usize, usize)> = HashMap::default();
    let mut ambiguous: HashSet<&str> = HashSet::default();
    if bodies.is_empty() {
        return CalledBodies::default();
    }
    let lambdas = span_index(merge_spans(generic_lambda_spans(unit).into_iter().map(|(start, end)| (start, end + 1))));
    for (k, body) in bodies.iter().enumerate() {
        let (Some(name), Some(head)) = (body.name.as_deref(), body.head) else {
            continue;
        };
        if heads.contains_key(name) {
            ambiguous.insert(name);
        } else {
            heads.insert(name, (k, head));
        }
    }
    let (mut ready, mut calls) = (Vec::new(), Vec::new());
    let mut waiting: HashMap<usize, Vec<usize>> = HashMap::default();
    let mut around: Vec<usize> = Vec::new();
    let mut ahead: Vec<usize> = (0..bodies.len()).collect();
    ahead.sort_by_key(|&k| std::cmp::Reverse(bodies[k].open));
    for word in word_sites(text, |name| heads.contains_key(name), 0) {
        let (name, s) = (word.text, word.start);
        let (k, head) = heads[name];
        if ambiguous.contains(name) || s == head {
            continue;
        }
        let i = back_token(unit, s);
        let before = i.map_or(0, |i| byte_at(text, i));
        let plain = PLAIN_CALL_TAIL.match_at(text, word.end());
        if plain.is_none_or(|plain| opens_body(text, plain.end() - 1))
            || (matches!(before, b'.' | b':' | b'>') && !i.is_some_and(|i| text.as_bytes()[..=i].ends_with(b">>")))
            || i.is_some_and(|at| is_word(text, i) && !EXPRESSION_WORDS.contains(word_before(text, at).0))
        {
            ambiguous.insert(name);
            continue;
        }
        if in_span(&lambdas, s) {
            continue;
        }
        while let Some(k) = ahead.pop_if(|k| bodies[*k].open <= s) {
            around.push(k);
        }
        around.retain(|&j| s <= bodies[j].close);
        if around.is_empty() {
            ready.push(k);
        }
        for &j in &around {
            waiting.entry(j).or_default().push(calls.len());
        }
        calls.push((k, around.len()));
    }
    let mut called = HashSet::default();
    while let Some(k) = ready.pop() {
        if bodies[k].name.as_deref().is_some_and(|name| ambiguous.contains(name)) || !called.insert(k) {
            continue;
        }
        for &call in waiting.get(&k).into_iter().flatten() {
            calls[call].1 -= 1;
            if calls[call].1 == 0 {
                ready.push(calls[call].0);
            }
        }
    }
    CalledBodies { called, ambiguous: ambiguous.into_iter().map(String::from).collect() }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConstexprArm {
    pub start: usize,
    pub end: usize,
    pub live: Option<bool>,
}

struct ConstexprArms {
    arms: Vec<ConstexprArm>,
    negated: SpanIndex,
}

pub fn constexpr_arms(text: &Text) -> &[ConstexprArm] {
    &text.index::<ConstexprArms>().arms
}

pub(crate) fn in_discarded_return_arm(text: &Text, at: usize) -> bool {
    in_discarded_arm(text, at) || in_span(&text.index::<ConstexprArms>().negated, at)
}

type Constants<'t> = HashMap<&'t str, bool>;

struct ArmReader<'t> {
    text: &'t Text,
    constants: Constants<'t>,
    ends: HashMap<usize, usize>,
    negated: Vec<(usize, usize)>,
}

impl ArmReader<'_> {
    fn condition(&self, at: usize) -> Option<(usize, usize)> {
        let m = IF_CONSTEXPR.match_at(self.text, at)?;
        Some((m.end(), partner::<Round>(self.text, m.end() - 1)))
    }

    fn else_arm(&self, end: usize) -> Option<usize> {
        let tail = skip_space(self.text, end, self.text.len());
        ELSE_WORD.match_at(self.text, tail).map(|_| tail + 4)
    }

    fn statement_end(&mut self, mut at: usize) -> usize {
        let size = self.text.len();
        let mut open: Vec<(usize, bool)> = Vec::new();
        loop {
            at = skip_space(self.text, at, size);
            let known = self.ends.get(&at).copied();
            if let (None, Some((_, close))) = (known, self.condition(at)) {
                open.push((at, false));
                at = close + 1;
                continue;
            }
            let end = known.unwrap_or_else(|| parse_flow_statement(self.text, at, size, 0, false).next);
            loop {
                let Some((start, in_else)) = open.pop() else { return end };
                if let Some(arm) = self.else_arm(end).filter(|_| !in_else) {
                    open.push((start, true));
                    at = arm;
                    break;
                }
                self.ends.insert(start, end);
            }
        }
    }

    fn add(&mut self, at: usize, arms: &mut Vec<ConstexprArm>) {
        let Some((inside, close)) = self.condition(at) else {
            return;
        };
        let condition = unwrapped(slice(self.text, inside, close));
        let literal = constexpr_literal(condition);
        let (live, negated) = if condition.starts_with('!') {
            (None, literal)
        } else {
            (literal.or_else(|| self.constants.get(condition).copied()), None)
        };
        let end = self.statement_end(close + 1);
        arms.push(ConstexprArm { start: close + 1, end, live });
        if negated == Some(false) {
            self.negated.push((close + 1, end));
        }
        if let Some(start) = self.else_arm(end) {
            let end = self.statement_end(start);
            arms.push(ConstexprArm { start, end, live: live.map(|live| !live) });
            if negated == Some(true) {
                self.negated.push((start, end));
            }
        }
    }
}

impl TextIndex for ConstexprArms {
    fn build(text: &Text) -> ConstexprArms {
        let mut arms = Vec::new();
        let found: Vec<_> = CONSTEXPR_BOOL.find_iter(text).collect();
        let mut names: HashMap<&str, usize> = HashMap::default();
        for m in &found {
            *names.entry(m.get(1).unwrap_or("")).or_default() += 1;
        }
        let outside = outside_functions(text, &found.iter().map(|m| m.start()).collect::<Vec<_>>());
        let mut parameters: HashSet<&str> = HashSet::default();
        if !outside.is_empty() {
            for m in TEMPLATE_WORDS.find_iter(text) {
                parameters.extend(WORD.find_iter(m.get(1).unwrap_or("")).map(|word| word.as_str()));
            }
        }
        let constants: Constants = found
            .iter()
            .filter_map(|m| Some((m.get(1)?, &m[2] == "true", m.start())))
            .filter(|(name, _, at)| names[name] == 1 && outside.contains(at) && !parameters.contains(name))
            .map(|(name, value, _)| (name, value))
            .collect();
        let mut reader = ArmReader { text, constants, ends: HashMap::default(), negated: Vec::new() };
        for m in IF_CONSTEXPR.find_iter(text) {
            reader.add(m.start(), &mut arms);
        }
        ConstexprArms { arms, negated: span_index(merge_spans(reader.negated)) }
    }
}

fn discarded_arms(text: &Text) -> impl Iterator<Item = (usize, usize)> + '_ {
    constexpr_arms(text).iter().filter(|arm| arm.live == Some(false)).map(|arm| (arm.start, arm.end))
}

struct DiscardedArms(SpanIndex);

impl TextIndex for DiscardedArms {
    fn build(text: &Text) -> DiscardedArms {
        DiscardedArms(span_index(merge_spans(discarded_arms(text))))
    }
}

pub fn in_discarded_arm(text: &Text, at: usize) -> bool {
    in_span(&text.index::<DiscardedArms>().0, at)
}

pub fn discardable_spans(text: &Text) -> Vec<(usize, usize)> {
    let conditions = IF_CONSTEXPR.find_iter(text).map(|m| (m.start(), partner::<Round>(text, m.end() - 1) + 1));
    conditions.chain(discarded_arms(text)).collect()
}

struct UncheckedSpans(SpanIndex);
struct UninstantiatedSpans(SpanIndex);

#[cfg(feature = "names")]
pub fn unchecked_spans<'s>(unit: &Unit, state: &'s State) -> &'s SpanIndex {
    let build = || {
        let text = &unit.text;
        let called = &called_bodies(unit).called;
        let mut spans = crate::names::unevaluated_spans(text);
        spans.extend(discarded_arms(text));
        let bodies = generic_bodies(unit).iter().enumerate();
        spans.extend(bodies.filter(|(k, _)| !called.contains(k)).map(|(_, body)| (body.open, body.close)));
        let lambdas = lambda_definitions(text, 0, text.len());
        spans.extend(lambdas.iter().filter(|lambda| lambda.generic).map(|lambda| (lambda.body, lambda.stop)));
        UncheckedSpans(span_index(merge_spans(spans)))
    };
    &state.cached(build).0
}

fn uncalled_functions(unit: &Unit) -> impl Iterator<Item = (usize, usize)> + '_ {
    let CalledBodies { called, ambiguous } = called_bodies(unit);
    generic_bodies(unit).iter().enumerate().filter_map(move |(k, body)| {
        let name = body.name.as_ref()?;
        (!ambiguous.contains(name) && !called.contains(&k)).then_some((body.open, body.close))
    })
}

pub fn uninstantiated_spans<'s>(unit: &Unit, state: &'s State) -> &'s SpanIndex {
    &state.cached(|| UninstantiatedSpans(find_uninstantiated(unit))).0
}

fn find_uninstantiated(unit: &Unit) -> SpanIndex {
    let text = &unit.text;
    let mut spans: Vec<_> = uncalled_functions(unit).collect();
    let mut classes: HashMap<&str, Vec<(usize, usize, usize)>> = HashMap::default();
    for body in generic_bodies(unit).iter().filter(|body| body.name.is_none()) {
        if let Some(head) = CLASS_HEAD.search_in(text, chars_back(text, body.open, 256), body.open) {
            if let (Some((at, _)), Some(name)) = (head.span(1), head.get(1)) {
                classes.entry(name).or_default().push((at, body.open, body.close));
            }
        }
    }
    if !classes.is_empty() {
        let outside: HashSet<&str> = word_sites(text, |name| classes.contains_key(name), 0)
            .filter(|word| !classes[word.text].iter().any(|&(at, _, end)| at <= word.start && word.start <= end))
            .map(|word| word.text)
            .collect();
        for (name, found) in &classes {
            if let ([(_, start, end)], false) = (&found[..], outside.contains(name)) {
                spans.push((*start, *end));
            }
        }
    }
    span_index(merge_spans(spans))
}

#[derive(Default)]
pub struct UncheckedLines(HashMap<String, HashSet<usize>>);

impl UncheckedLines {
    pub fn contains(&self, file: &str, line: usize) -> bool {
        self.0.get(file).is_some_and(|lines| lines.contains(&line))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

pub fn unchecked_lines(unit: &Unit) -> UncheckedLines {
    let text = &unit.text;
    let mut inside = HashSet::default();
    for (start, end) in discarded_arms(text).chain(uncalled_functions(unit)) {
        let Some(last) = end.min(text.len()).checked_sub(1) else {
            continue;
        };
        for i in unit.line_of(start)..=unit.line_of(last) {
            let line = unit.line(i);
            let first = unit.starts[i] + line.len() - trim_space_start(line).len();
            let size = trim_space_end(line).len();
            if size > 0 && start <= first && unit.starts[i] + size <= end {
                inside.insert(i);
            }
        }
    }
    let mut out = UncheckedLines::default();
    if inside.is_empty() {
        return out;
    }
    let key = |i: usize| (unit.file_id(i), unit.at(i).1);
    let mut copies: HashMap<(u32, usize), i64> = HashMap::default();
    for &i in &inside {
        *copies.entry(key(i)).or_default() += 1;
    }
    for i in 0..unit.line_count() {
        if let Some(left) = copies.get_mut(&key(i)) {
            *left -= 1;
        }
    }
    for ((file, line), left) in copies {
        if left == 0 {
            out.0.entry(unit.files[file as usize].to_string()).or_default().insert(line);
        }
    }
    out
}

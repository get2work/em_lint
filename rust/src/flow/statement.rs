use memchr::memmem;

use super::offsets::{ident_end, matching_bracket, next_char, skip_space, word_here};
use crate::base::{slice, trim_space, BracketPairs, Text, TextIndex, FLOW_DEPTH_MAX, KEYWORDS, SYNTAX_NUMBER};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub next: usize,
    pub completes: Option<bool>,
    pub breaks: Option<bool>,
}

fn statement(next: usize, completes: Option<bool>, breaks: Option<bool>) -> Statement {
    Statement { next, completes, breaks }
}

pub(crate) fn unwrapped(text: &str) -> &str {
    let mut value = trim_space(text);
    while value.starts_with('(') && matching_bracket(value, 0, b'(', b')', value.len()) + 1 == value.len() {
        value = trim_space(&value[1..value.len() - 1]);
    }
    value
}

fn always_throws(expression: &str) -> bool {
    let value = unwrapped(expression);
    if word_here(value, 0, "throw") {
        return true;
    }
    let parts = split_top_level(value, b',');
    if parts.len() > 1 {
        return parts.into_iter().any(always_throws);
    }
    let test = split_top_level(value, b'?')[0].len();
    let Some(arms) = value[test..].strip_prefix('?') else { return false };
    let arms = split_top_level(arms, b':');
    arms.len() == 2 && arms.into_iter().all(always_throws)
}

fn ends_program(statement: &str) -> bool {
    let after_scope = |text: &'_ str| text.trim_start().strip_prefix("::").map(|rest| statement.len() - rest.len());
    let start = after_scope(statement).unwrap_or(0);
    let name = statement[start..].trim_start();
    let start = name.strip_prefix("std").and_then(after_scope).unwrap_or(statement.len() - name.len());
    let name = statement[start..].trim_start();
    let size = ident_end(name, 0, name.len()).unwrap_or(0);
    matches!(
        &name[..size],
        "terminate" | "exit" | "abort" | "unreachable" | "rethrow_exception" | "quick_exit" | "_Exit"
    ) && name[size..].trim_start().starts_with('(')
}

type Outcome = (Option<bool>, Option<bool>);

const UNDECIDED: Outcome = (None, None);

struct HasGoto(bool);

impl TextIndex for HasGoto {
    fn build(text: &Text) -> Self {
        HasGoto(memmem::find_iter(text.as_bytes(), "goto").any(|at| word_here(text, at, "goto")))
    }
}

pub fn close_of(text: &Text, at: usize, end: usize) -> usize {
    close_in(text.index(), at, end)
}

fn close_in(pairs: &BracketPairs, at: usize, end: usize) -> usize {
    pairs.get(at).map_or(end, |close| close.min(end))
}

struct Tails(Vec<(u32, u32)>);

impl TextIndex for Tails {
    fn build(text: &Text) -> Self {
        let (bytes, pairs) = (text.as_bytes(), text.index::<BracketPairs>());
        let mut tails: Vec<(u32, u32)> = Vec::new();
        for at in (0..bytes.len()).rev() {
            let tail = match bytes[at] {
                b';' => at + 1,
                b'(' | b'[' | b'{' => pairs.get(at).map_or(bytes.len(), |close| {
                    let behind = tails.partition_point(|&(at, _)| at as usize > close);
                    behind.checked_sub(1).map_or(bytes.len(), |k| tails[k].1 as usize)
                }),
                _ => continue,
            };
            tails.push((at as u32, tail as u32));
        }
        tails.reverse();
        Tails(tails)
    }
}

pub fn statement_tail(text: &Text, at: usize, end: usize) -> usize {
    const NEAR: usize = 64;
    let (bytes, pairs) = (text.as_bytes(), text.index::<BracketPairs>());
    let mut at = at;
    for _ in 0..NEAR {
        if at >= end {
            return end;
        }
        match bytes[at] {
            b';' => return at + 1,
            b'(' | b'[' | b'{' => at = close_in(pairs, at, end) + 1,
            _ => at += 1,
        }
    }
    let Tails(tails) = text.index();
    let k = tails.partition_point(|&(place, _)| (place as usize) < at);
    tails.get(k).map_or(end, |&(_, tail)| (tail as usize).min(end))
}

fn either(a: Option<bool>, b: Option<bool>) -> Option<bool> {
    match (a, b) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (None, _) | (_, None) => None,
        _ => Some(false),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Condition {
    True,
    False,
    Unknown,
    Open,
}

pub(crate) fn constexpr_literal(value: &str) -> Option<bool> {
    let (negated, value) = value.strip_prefix('!').map_or((false, value), |rest| (true, trim_space(rest)));
    match value {
        "true" => Some(!negated),
        "false" => Some(negated),
        _ => None,
    }
}

fn flow_condition(condition: &str) -> Condition {
    let value = unwrapped(condition.rsplit(';').next().unwrap_or(""));
    match value {
        "true" | "1" => Condition::True,
        "false" | "0" => Condition::False,
        "nullptr" => Condition::Unknown,
        _ if SYNTAX_NUMBER.fullmatch(value).is_some() => Condition::Unknown,
        _ => Condition::Open,
    }
}

fn statement_label(text: &str, at: usize, end: usize) -> Option<(usize, usize)> {
    let name_end = ident_end(text, at, end)?;
    let colon = skip_space(text, name_end, end);
    let bytes = &text.as_bytes()[..end];
    (bytes.get(colon) == Some(&b':') && bytes.get(colon + 1) != Some(&b':')).then_some((name_end, colon + 1))
}

fn loop_completes(keyword: &str, condition: &str, breaks: Option<bool>) -> Option<bool> {
    let cond = if keyword == "for" {
        let parts = split_top_level(condition, b';');
        if parts.len() < 3 && parts.last().is_some_and(|part| split_top_level(part, b':').len() > 1) {
            return Some(true);
        }
        if parts.len() != 3 {
            return None;
        }
        parts[1]
    } else {
        condition
    };
    if keyword == "for" && trim_space(cond).is_empty() || is_always_true(unwrapped(cond))? {
        breaks
    } else {
        Some(true)
    }
}

/// `None` for a literal in quotes, which is all zeros here: `'a'` is true, but `"a"` ends the loop.
fn is_always_true(value: &str) -> Option<bool> {
    if !value.starts_with(|c: char| c.is_ascii_digit()) {
        return Some(value == "true");
    }
    let digits = value.trim_end_matches(['u', 'U', 'l', 'L']);
    let hex = digits.strip_prefix("0x").or_else(|| digits.strip_prefix("0X"));
    let is_whole =
        hex.map_or(digits.bytes().all(|b| b.is_ascii_digit()), |hex| hex.bytes().all(|b| b.is_ascii_hexdigit()));
    if !is_whole {
        let is_word = value.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'\'' || b == b'_');
        return if is_word { None } else { Some(false) };
    }
    if hex.unwrap_or(digits).bytes().any(|b| b != b'0') {
        Some(true)
    } else if hex.is_some() || value.len() < 3 {
        Some(false)
    } else {
        None
    }
}

fn split_top_level(text: &str, separator: u8) -> Vec<&str> {
    let (mut parts, mut depth, mut start) = (Vec::new(), 0i64, 0);
    for (i, b) in text.bytes().enumerate() {
        match b {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            _ if b == separator && depth == 0 => {
                parts.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

#[derive(Clone, Copy)]
struct Progress {
    at: usize,
    reachable: Option<bool>,
    breaks: Option<bool>,
}

pub(crate) struct Prefix {
    steps: Vec<Progress>,
    limit: usize,
}

impl Prefix {
    pub(crate) fn new(start: usize, limit: usize) -> Prefix {
        Prefix { steps: vec![Progress { at: start, reachable: Some(true), breaks: Some(false) }], limit }
    }
}

pub(crate) struct Flow<'t> {
    source: &'t Text,
    text: &'t str,
    pairs: &'t BracketPairs,
    original: Option<&'t str>,
    explicit_result: bool,
}

impl<'t> Flow<'t> {
    pub(crate) fn new(source: &'t Text) -> Self {
        Flow { source, text: source, pairs: source.index(), original: None, explicit_result: false }
    }

    #[cfg(feature = "members")]
    pub(crate) fn for_returns(unit: &'t crate::base::Unit) -> Self {
        Flow { original: Some(&unit.source_text), ..Self::new(&unit.text) }
    }

    #[cfg(feature = "members")]
    pub(super) fn with_result(&self, ret: &str) -> Self {
        let explicit_result = crate::calls::is_calls_numeric(ret.strip_suffix('&').unwrap_or(ret));
        Self { explicit_result, ..*self }
    }

    fn close(&self, at: usize, end: usize) -> usize {
        close_in(self.pairs, at, end)
    }

    fn opens_block(&self, at: usize) -> bool {
        self.text.as_bytes().get(at) == Some(&b'{')
    }

    fn case_label_end(&self, at: usize, end: usize) -> Option<usize> {
        let bytes = self.text.as_bytes();
        let (mut at, mut ternary) = (at, 0usize);
        while at < end {
            match bytes[at] {
                b'(' | b'[' => at = self.close(at, end) + 1,
                b':' if at + 1 < end && bytes[at + 1] == b':' => at += 2,
                b':' if ternary == 0 => return Some(at + 1),
                b':' => {
                    ternary -= 1;
                    at += 1;
                }
                b'?' => {
                    ternary += 1;
                    at += 1;
                }
                b';' | b'{' | b'}' => return None,
                _ => at += 1,
            }
        }
        None
    }

    pub(crate) fn statement(&self, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
        let text = self.text;
        let (mut at, mut depth) = (at, depth);
        // A loop, not recursion: nothing bounds the number of labels.
        let mut labelled_case = false;
        let word = loop {
            at = skip_space(text, at, end);
            if at >= end {
                break "";
            }
            let word = ident_end(text, at, end).map_or("", |stop| &text[at..stop]);
            if matches!(word, "return" | "throw" | "break" | "continue" | "goto") {
                break word;
            }
            if !KEYWORDS.contains(word) {
                if let Some((_, inside)) = statement_label(text, at, end) {
                    (at, depth) = (inside, depth + 1);
                    continue;
                }
            }
            if matches!(word, "case" | "default") {
                if let Some(inside) = self.case_label_end(at, end) {
                    (at, depth) = (inside, depth + 1);
                    labelled_case = true;
                    continue;
                }
            }
            break word;
        };
        let found = if at >= end {
            statement(end, Some(true), Some(false))
        } else {
            self.unlabelled(word, at, end, depth, flow)
        };
        if labelled_case {
            statement(found.next, None, None)
        } else {
            found
        }
    }

    fn unlabelled(&self, word: &str, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
        let text = self.text;
        if self.opens_block(at) {
            let close = self.close(at, end);
            let (completes, breaks) = if flow { self.block(at + 1, close, depth + 1, false) } else { UNDECIDED };
            return statement((close + 1).min(end), completes, breaks);
        }
        match word {
            "return" | "throw" | "break" | "continue" | "goto" => {
                return statement(statement_tail(self.source, at, end), Some(false), Some(word == "break"));
            }
            "defer" => {
                let body = skip_space(text, at + word.len(), end);
                let close = if self.opens_block(body) { self.close(body, end) } else { end };
                return if close < end {
                    statement(close + 1, Some(true), Some(false))
                } else {
                    statement(end, None, None)
                };
            }
            _ => {}
        }
        if depth >= FLOW_DEPTH_MAX {
            return statement(end, None, None);
        }
        match word {
            "if" | "switch" | "for" | "while" => self.controlled(word, at, end, depth, flow),
            "do" => self.do_while(at, end, depth, flow),
            "try" => self.try_catch(at, end, depth, flow),
            "match" if self.match_body(at, end).is_some() => {
                let (open, close) = self.match_body(at, end).unwrap_or((end, end));
                let (completes, breaks) = if flow { self.arms(open + 1, close, depth) } else { (None, Some(false)) };
                statement((close + 1).min(end), completes, breaks)
            }
            _ => {
                let next = statement_tail(self.source, at, end);
                let expression = text[at..next].trim_end_matches(';');
                let stops =
                    ends_program(unwrapped(expression)) || expression.contains("throw") && always_throws(expression);
                statement(next, if stops { None } else { Some(true) }, Some(false))
            }
        }
    }

    fn match_body(&self, at: usize, end: usize) -> Option<(usize, usize)> {
        let open = skip_space(self.text, at + "match".len(), end);
        let body = skip_space(self.text, self.close(open, end) + 1, end);
        (self.text[open..].starts_with('(') && self.opens_block(body)).then(|| (body, self.close(body, end)))
    }

    /// A `match` without a `_` arm can be passed by, also if it names every enumerator.
    fn arms(&self, start: usize, end: usize, depth: usize) -> (Option<bool>, Option<bool>) {
        let (mut completes, mut breaks, mut has_rest, mut from) = (Some(false), Some(false), false, start);
        for arm in split_top_level(slice(self.text, start, end), b',') {
            let (at, stop) = (from, from + arm.len());
            from = stop + 1;
            if arm.trim().is_empty() {
                continue;
            }
            let Some((pattern, value)) = arm.split_once("=>") else { return UNDECIDED };
            let pattern = pattern.trim();
            has_rest |= pattern == "_";
            let is_word = ident_end(pattern, 0, pattern.len()) == Some(pattern.len());
            if pattern != "_" && (is_word || pattern.contains(['(', '[', '{'])) {
                return UNDECIDED;
            }
            let body = skip_space(self.text, at + arm.len() - value.len(), stop);
            let own = if self.opens_block(body) {
                self.block(body + 1, self.close(body, stop), depth + 1, false)
            } else {
                let value = value.trim();
                let stops = value.contains("throw") || ends_program(unwrapped(value));
                (if stops { None } else { Some(true) }, Some(false))
            };
            completes = either(completes, own.0);
            breaks = either(breaks, own.1);
        }
        (if has_rest { completes } else { Some(true) }, if breaks == Some(false) { breaks } else { None })
    }

    fn controlled(&self, word: &str, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
        let text = self.text;
        let mut cond = skip_space(text, at + word.len(), end);
        let folded = word == "if" && word_here(text, cond, "constexpr");
        if folded {
            cond = skip_space(text, cond + "constexpr".len(), end);
        }
        if cond >= end || text.as_bytes()[cond] != b'(' {
            return statement(end, None, None);
        }
        let close = self.close(cond, end);
        let condition = slice(text, cond + 1, close);
        if word == "switch" {
            let body = skip_space(text, close + 1, end);
            if flow && self.opens_block(body) {
                let stop = self.close(body, end);
                let completes = self.block(body + 1, stop, depth + 1, true).0;
                return statement((stop + 1).min(end), completes, Some(false));
            }
            return statement(self.statement(close + 1, end, depth + 1, false).next, None, Some(false));
        }
        let body = self.statement(close + 1, end, depth + 1, flow);
        let (mut next, mut completes, mut breaks) = (body.next, body.completes, body.breaks);
        if word != "if" {
            let completes = if flow {
                loop_completes(word, condition, breaks).or_else(|| {
                    let original = self.original?.get(cond + 1..close)?;
                    let quoted = trim_space(original).starts_with('"');
                    (word == "while" && quoted && trim_space(condition).bytes().all(|b| b == b'0')).then_some(true)
                })
            } else {
                None
            };
            return statement(next, completes, Some(false));
        }
        // At the depth limit `next` is only a conservative stop, so it cannot prove there was no matching else.
        let mut other = if (completes, breaks) == UNDECIDED { UNDECIDED } else { (Some(true), Some(false)) };
        let tail = skip_space(text, next, end);
        if word_here(text, tail, "else") {
            let arm = self.statement(tail + "else".len(), end, depth + 1, flow);
            next = arm.next;
            other = (arm.completes, arm.breaks);
        }
        if !flow {
            return statement(next, None, None);
        }
        let literal = if folded { constexpr_literal(unwrapped(condition)) } else { None };
        #[cfg(all(feature = "names", feature = "members"))]
        let literal = literal.or_else(|| {
            if !folded || !self.explicit_result {
                return None;
            }
            super::dead::size_test(unwrapped(self.original?.get(cond + 1..close)?))
        });
        let value = match literal {
            Some(true) => Condition::True,
            Some(false) => Condition::False,
            None => flow_condition(condition),
        };
        match value {
            Condition::True => other = (completes, breaks),
            Condition::False => (completes, breaks) = other,
            _ => {}
        }
        completes = either(completes, other.0);
        breaks = either(breaks, other.1);
        if value == Condition::Unknown || folded && literal.is_none() {
            completes = completes.filter(|&known| !known);
            breaks = breaks.filter(|&known| !known);
        }
        statement(next, completes, breaks)
    }

    fn do_while(&self, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
        let text = self.text;
        let body = self.statement(at + "do".len(), end, depth + 1, flow);
        let tail = skip_space(text, body.next, end);
        let stop = statement_tail(self.source, body.next, end);
        if !flow || !word_here(text, tail, "while") || body.breaks != Some(false) {
            return statement(stop, None, Some(false));
        }
        let cond = skip_space(text, tail + "while".len(), end);
        let never = body.completes == Some(false)
            || trim_space(slice(text, next_char(text, cond), self.close(cond, end))) == "true";
        statement(stop, if never { Some(false) } else { None }, Some(false))
    }

    fn try_catch(&self, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
        let text = self.text;
        let Statement { mut next, mut completes, mut breaks } = self.statement(at + "try".len(), end, depth + 1, flow);
        loop {
            let tail = skip_space(text, next, end);
            if !word_here(text, tail, "catch") {
                break;
            }
            let from = tail + "catch".len();
            let Some(cond) = slice(text, from, end).find('(').map(|i| from + i) else {
                return statement(end, None, None);
            };
            let caught = self.statement(self.close(cond, end) + 1, end, depth + 1, flow);
            next = caught.next;
            completes = either(completes, caught.completes);
            breaks = either(breaks, caught.breaks);
        }
        statement(next, if completes == Some(false) { Some(false) } else { None }, breaks)
    }

    fn step(&self, read: Progress, word: &str, end: usize, depth: usize) -> Option<Progress> {
        let Progress { at, reachable, breaks } = read;
        if !word.is_empty() && !KEYWORDS.contains(word) {
            if let Some((_, inside)) = statement_label(self.text, at, end) {
                return Some(Progress { at: inside, reachable: reachable.filter(|&live| live), breaks });
            }
        }
        let Statement { next, completes, breaks: mut broke } = self.statement(at, end, depth, true);
        if next <= at {
            return None;
        }
        if broke == Some(true) && reachable != Some(true) {
            broke = if reachable.is_none() || self.source.index::<HasGoto>().0 { None } else { Some(false) };
        }
        let reachable = match (reachable, completes) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), completes) => completes,
            (None, _) => None,
        };
        Some(Progress { at: next, reachable, breaks: either(breaks, broke) })
    }

    pub(crate) fn completes_before(&self, prefix: &mut Prefix, end: usize) -> Option<bool> {
        let word_at = |at: usize, end: usize| ident_end(self.text, at, end).map_or("", |stop| &self.text[at..stop]);
        while let Some(&last) = prefix.steps.last().filter(|last| last.at < end) {
            let at = skip_space(self.text, last.at, end);
            if at >= end || self.statement(at, prefix.limit, 0, false).next > end {
                break;
            }
            let next = self.step(Progress { at, ..last }, word_at(at, prefix.limit), prefix.limit, 0);
            let Some(next) = next.filter(|next| next.at <= end) else { break };
            prefix.steps.push(next);
        }
        let mut read = prefix.steps[prefix.steps.partition_point(|step| step.at <= end).max(1) - 1];
        loop {
            read.at = skip_space(self.text, read.at, end);
            if read.at >= end {
                return read.reachable;
            }
            read = self.step(read, word_at(read.at, end), end, 0)?;
        }
    }

    pub(crate) fn block(&self, start: usize, end: usize, depth: usize, switch: bool) -> Outcome {
        let text = self.text;
        if depth >= FLOW_DEPTH_MAX {
            return UNDECIDED;
        }
        let mut read = Progress { at: start, reachable: Some(!switch), breaks: Some(false) };
        let (mut labels, mut default) = (false, false);
        loop {
            read.at = skip_space(text, read.at, end);
            if read.at >= end {
                break;
            }
            let word = ident_end(text, read.at, end).map_or("", |stop| &text[read.at..stop]);
            if switch && matches!(word, "case" | "default") {
                let Some(inside) = self.case_label_end(read.at, end) else {
                    return UNDECIDED;
                };
                (read.at, read.reachable, labels) = (inside, Some(true), true);
                default = default || word == "default";
                continue;
            }
            let Some(next) = self.step(read, word, end, depth) else { return UNDECIDED };
            read = next;
        }
        let Progress { reachable, breaks, .. } = read;
        if !switch {
            return (reachable, breaks);
        }
        if !labels || (!default && breaks.is_none()) {
            return UNDECIDED;
        }
        (if default { either(reachable, breaks) } else { Some(true) }, Some(false))
    }
}

pub fn parse_flow_statement(text: &Text, at: usize, end: usize, depth: usize, flow: bool) -> Statement {
    Flow::new(text).statement(at, end, depth, flow)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn block(source: &str) -> Outcome {
        let text = Text::new(source);
        Flow::new(&text).block(0, source.len(), 0, false)
    }

    #[test]
    fn conditions() {
        assert_eq!(flow_condition("int32 i = 0; ((true))"), Condition::True);
        assert_eq!(flow_condition(" 0 "), Condition::False);
        assert_eq!(flow_condition("0x10u"), Condition::Unknown);
        assert_eq!(flow_condition("(a) && (b)"), Condition::Open);
        assert_eq!(loop_completes("for", "int32 i = 0; ; i++", Some(false)), Some(false));
        for endless in ["1", "( 1 )", "((true))", "2", "0x1", "1u"] {
            assert_eq!(loop_completes("while", endless, Some(false)), Some(false), "{endless}");
            assert_eq!(loop_completes("for", &format!(";{endless};"), Some(false)), Some(false), "{endless}");
        }
        for ending in ["0", "1.5", "-1", "!false", "1 == 1", "0x0"] {
            assert_eq!(loop_completes("while", ending, Some(false)), Some(true), "{ending}");
        }
        assert_eq!(loop_completes("while", "000", Some(false)), None);
        assert_eq!(loop_completes("while", "x", Some(false)), Some(true));
    }

    #[test]
    fn completion() {
        assert_eq!(block("return 1;").0, Some(false));
        assert_eq!(block("if (x) return 1;").0, Some(true));
        assert_eq!(block("if (x) return 1; else { throw e; }").0, Some(false));
        assert_eq!(block("while (true) { if (x) break; }").0, Some(true));
        assert_eq!(block("for (;;) { }").0, Some(false));
        assert_eq!(block("switch (x) { case A::B: return 1; default: return 2; }").0, Some(false));
        assert_eq!(block("switch (x) { case 1: return 1; }").0, Some(true));
        assert_eq!(block("do { x(); } while (true);").0, Some(false));
        assert_eq!(block("try { return 1; } catch (E e) { return 2; }").0, Some(false));
        assert_eq!(block("return 1; done: x();").0, None);
        for stops in ["(throw 1)", "++x, throw 1", "x ? throw 1 : throw 2", "(std::terminate())", "((throw 1), 2)"] {
            assert_eq!(block(&format!("{stops};")).0, None, "{stops}");
        }
        for goes_on in
            ["x ? throw 1 : 2", "x && (throw 1, true)", "++x, std::terminate()", "x", "(void)std::terminate()"]
        {
            assert_eq!(block(&format!("{goes_on};")).0, Some(true), "{goes_on}");
        }
        assert_eq!(block("if constexpr (N > 1) x();").0, None);
    }

    #[test]
    fn constexpr_negated_literals() {
        for (condition, completes) in [
            ("!true", Some(true)),
            ("! true", Some(true)),
            ("!/* gap */true", Some(true)),
            ("(!\n false)", Some(false)),
            ("! flag", None),
            ("! true && false", None),
            ("! \"true\"", None),
        ] {
            let text = format!("if constexpr ({condition}) {{ return 1; }}");
            let unit = crate::base::Unit::new(&text, "x.em").unwrap();
            assert_eq!(block(&unit.text).0, completes, "{condition}");
        }
    }

    #[test]
    fn statement_ends() {
        let text = Text::new("if (a) { b; } else c(d; e); f;");
        assert_eq!(parse_flow_statement(&text, 0, text.len(), 0, false).next, 27);
        let labels = Text::new("a: ".repeat(5000) + "return;");
        assert_eq!(parse_flow_statement(&labels, 0, labels.len(), 0, true).completes, Some(false));
    }
}

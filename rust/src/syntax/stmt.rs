use std::collections::BTreeMap;

use crate::base::{
    back_token, byte_at, char_at, char_before, is_digit, is_space, is_word, is_word_char, slice, top_level_assign,
    trim_space, trim_space_end, trim_space_start, word_start, Finding, HashSet, State, Unit, CONTINUES, DECL_PAIR,
    KEYWORDS, NOT_A_STATEMENT_HEAD, NUMERIC, STMT_DECL, UNSUPPORTED_PREFIXES,
};
use crate::decl::type_definitions;
use crate::flow::{first_word, line_delta, matching_bracket, param_spans, semantic_types, skip_space};
use crate::names::bracket_opener;
use crate::patterns;

#[cfg(all(feature = "model", feature = "decl"))]
use super::adjacent::Reader;
use super::scan::{before_word, ident_end, Closers};
use super::{DECL_START, PREFIX_WORDS, RESULT_WORDS, WORD_OPERATORS};

patterns! {
    pub AFTER_TYPE = [r"(?:(?:const|volatile)\s+)*", DECL_PAIR, r"(?=[(;,\[\{]|=(?!=))"];
    pub DECLARATOR_HEAD = [
        r"(?:(?:const|constexpr|static|inline|mutable)\s+)*[A-Za-z_][\w:]*(?:\s*<[^;{}()]*>)?(?:::\w+)*",
        r"(?:\s+const\b)?(?:\s*[*&]+\s*|\s+)[A-Za-z_]\w*\s*(?:[(\[{]|\Z)",
    ];
    pub STATEMENT_PREFIX = [r"(?:else\b|do\b|default\s*:(?!:)|case\b[^:?]*:(?!:)|[A-Za-z_]\w*\s*:(?!:))\s*"];
    pub CONTROL_HEAD = [r"(?:if(?:\s+constexpr)?|while|for|switch)\s*\("];
}

const REREAD_MAX: usize = 256;

#[derive(Clone, Copy, Default)]
struct Place {
    statement: usize,
    in_list: bool,
}

struct Places(Vec<(usize, Place)>);

impl Places {
    fn new(text: &str) -> Self {
        let (mut out, mut stack, mut now) = (Vec::new(), Vec::new(), Place::default());
        for (i, b) in text.bytes().enumerate() {
            match b {
                b'(' | b'[' => {
                    stack.push(now);
                    now.in_list = true;
                }
                // Read backwards, a `;` or a brace between the two does not end the list.
                b')' | b']' => now = stack.pop().unwrap_or_default(),
                b';' | b'{' | b'}' => now = Place { statement: i + 1, in_list: false },
                _ => continue,
            }
            out.push((i + 1, now));
        }
        Places(out)
    }

    fn at(&self, offset: usize) -> Place {
        let k = self.0.partition_point(|&(from, _)| from <= offset);
        if k == 0 {
            Place::default()
        } else {
            self.0[k - 1].1
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Split {
    begin: usize,
    end: usize,
    first: Option<(usize, usize)>,
    last: usize,
    assigned: bool,
}

struct Chains<'u> {
    unit: &'u Unit,
    places: Places,
    start: usize,
    stop: usize,
    written: String,
    split: Split,
}

impl<'u> Chains<'u> {
    fn new(unit: &'u Unit) -> Self {
        Chains {
            unit,
            places: Places::new(&unit.text),
            start: 0,
            stop: 0,
            written: String::new(),
            split: Split::default(),
        }
    }

    fn continues(&mut self, at: usize, designator: bool) -> bool {
        self.places.at(at).in_list || self.operand_before(at, designator).unwrap_or(false)
    }

    fn operand_before(&mut self, at: usize, designator: bool) -> Option<bool> {
        let (unit, text): (_, &str) = (self.unit, &self.unit.text);
        let last = back_token(unit, at)?;
        let braced = byte_at(text, last) == b'}';
        let stop = if braced {
            let opener = bracket_opener(unit, last)?;
            let owner = back_token(unit, opener)?;
            if !is_word(text, Some(owner)) && byte_at(text, owner) != b'>' {
                return None;
            }
            opener
        } else {
            last + char_at(text, last)?.len_utf8()
        };
        self.read(self.places.at(stop).statement, stop);
        let end = trim_space_end(&self.written).len();
        let spaces = self.written.split_off(end);
        if braced {
            self.written.push_str("{}");
        }
        let takes = self.takes_member(end, unit.in_literal(last), designator);
        self.written.truncate(end);
        self.written.push_str(&spaces);
        Some(takes)
    }

    fn read(&mut self, start: usize, stop: usize) {
        if start != self.start || stop < self.stop || self.written.is_empty() {
            (self.start, self.stop) = (start, start);
            self.written.clear();
            self.split = Split::default();
        }
        let text: &str = &self.unit.text;
        while self.stop < stop {
            let row = &text[self.stop..stop];
            let row = &row[..memchr::memchr(b'\n', row.as_bytes()).map_or(row.len(), |i| i + 1)];
            let begins = self.stop == start || byte_at(text, self.stop - 1) == b'\n';
            if !(begins && row.starts_with('#')) {
                self.written.push_str(row);
            }
            self.stop += row.len();
        }
    }

    fn takes_member(&mut self, end: usize, in_literal: bool, designator: bool) -> bool {
        let tail = without_heads(trim_space_start(&self.written));
        let word = &tail[tail.trim_end_matches(|c| is_word_char(c) || matches!(c, '.' | '\'')).len()..];
        let first = first_word(tail);
        if (word.is_empty() && !tail.ends_with([')', ']', '}', '"']))
            || (first != "return" && DECL_START.contains(first))
        {
            return false;
        }
        let number = word.chars().next().is_some_and(is_digit);
        if !in_literal && (number || (word != "this" && KEYWORDS.contains(word))) {
            return false;
        }
        let result = is_member_chain(tail) || RESULT_WORDS.contains(first);
        if result && !designator {
            return true;
        }
        let begin = self.written.len() - tail.len();
        let Split { first, assigned, .. } = self.split_parts(begin, end);
        if assigned || result {
            return !(designator && assigned);
        }
        let tail = &self.written[begin..];
        if DECLARATOR_HEAD.match_(tail).is_some() || STMT_DECL.match_(tail).is_some() {
            return false;
        }
        let Some((from, to)) = first else { return true };
        let first = &self.written[from..to];
        first.contains('.') || first.contains("->") || trim_space_end(first).ends_with(')')
    }

    fn split_parts(&mut self, begin: usize, end: usize) -> Split {
        let text = &self.written;
        if self.split.begin != begin || self.split.end < begin {
            self.split = Split { begin, end: begin, first: None, last: begin, assigned: false };
        }
        let mut now = self.split;
        let from = now.end.min(end);
        let spans = param_spans(text, from, end, true, false);
        for &(_, comma) in &spans[..spans.len() - 1] {
            if now.first.is_none() && !trim_space(&text[now.last..comma]).is_empty() {
                now.first = Some((now.last, comma));
            }
            (now.last, now.assigned) = (comma + 1, false);
        }
        let rest = &text[now.last.max(from)..end];
        now.assigned = now.assigned || (rest.contains('=') && top_level_assign(&format!(" {rest}"), 1, rest.len() + 1));
        now.end = end;
        if end - from > REREAD_MAX && line_delta(rest) == 0 {
            // With nothing open here, a comma counts and a `>` behind it takes nothing back.
            let probe = format!("{},>", &text[from..end]);
            let probed = param_spans(&probe, 0, probe.len(), true, false);
            if probed.len() == spans.len() + 1 && probed[spans.len() - 1].1 == end - from {
                self.split = now;
            }
        }
        now
    }
}

fn without_heads(statement: &str) -> &str {
    let mut tail = statement;
    loop {
        if let Some(head) = CONTROL_HEAD.match_(tail) {
            let close = matching_bracket(tail, head.end() - 1, b'(', b')', tail.len());
            tail = trim_space_start(slice(tail, close + 1, tail.len()));
        } else if let Some(prefix) = STATEMENT_PREFIX.match_(tail) {
            tail = &tail[prefix.end()..];
        } else {
            return tail;
        }
    }
}

fn is_member_chain(text: &str) -> bool {
    let rest = text.strip_prefix('.').or_else(|| text.strip_prefix("->"));
    rest.is_some_and(|rest| ident_end(trim_space_start(rest), 0).is_some())
}

fn is_designator(text: &str) -> bool {
    let Some(rest) = text.strip_prefix('.').map(trim_space_start) else { return false };
    let Some(end) = ident_end(rest, 0) else { return false };
    let equals = skip_space(rest, end, rest.len());
    byte_at(rest, equals) == b'=' && byte_at(rest, equals + 1) != b'='
}

fn after_type_tail(source: &str, at: usize) -> usize {
    let mut at = skip_space(source, at, source.len());
    while source[at..].starts_with("#line") && !before_word(source, at + 5) {
        let end = memchr::memchr(b'\n', &source.as_bytes()[at..]).map_or(source.len(), |i| at + i);
        at = skip_space(source, end, source.len());
    }
    at
}

fn type_semicolons(unit: &Unit) -> Vec<Finding> {
    let (mut out, text): (_, &str) = (Vec::new(), &unit.text);
    let definitions = type_definitions(text);
    if definitions.is_empty() {
        return out;
    }
    let mut closers = Closers::new(text, b'{', b'}');
    let defined: HashSet<&str> = definitions.iter().map(|one| one.name).collect();
    let known = |kind: &str| {
        kind == "auto"
            || kind.starts_with("std::")
            || defined.contains(kind)
            || semantic_types(&unit.text).contains(kind)
    };
    for kind in &definitions {
        let close = closers.get(kind.end - 1);
        let is_result = text[..kind.start].trim_end().ends_with("->");
        if close == text.len() || is_result {
            continue;
        }
        let after = after_type_tail(&unit.source_text, close + 1);
        let rest = &unit.source_text[after..];
        if !(rest.is_empty() || rest.starts_with('}') || rest.starts_with("[[")) {
            let Some(end) = ident_end(text, after) else { continue };
            let declares = || AFTER_TYPE.match_at(text, after).is_some_and(|decl| decl.name("type").is_some_and(known));
            if !DECL_START.contains(&text[after..end]) && !declares() {
                continue;
            }
        }
        let (file, line) = unit.at(unit.line_of(close));
        out.push(Finding::new("stmt", file, line, format!("expected ; after definition of `{}`", kind.name)));
    }
    out
}

fn last_word(text: &str) -> &str {
    &text[word_start(text, text.len())..]
}

fn starts_assigned_declaration(line: &str) -> bool {
    STMT_DECL.match_(line).is_some_and(|decl| byte_at(line, decl.end()) == b'=')
}

fn is_brace_statement(here: &str) -> bool {
    let Some(brace) = here.rfind('{') else { return false };
    let line = trim_space_start(&here[brace + 1..]);
    let last = last_word(line);
    !last.is_empty()
        && !PREFIX_WORDS.contains(last)
        && !line.contains(';')
        && line_delta(line) == 0
        && !NOT_A_STATEMENT_HEAD.contains(first_word(line))
        && starts_assigned_declaration(line)
}

pub fn unsupported_prefixes<'a>(unit: &'a Unit, state: &State) -> BTreeMap<usize, (&'a str, char)> {
    let (text, mut out) = (&unit.source_text, BTreeMap::new());
    for &start in &unit.literal_starts {
        let Some(size) = text[start..].find(['"', '\'']) else { continue };
        let quote = start + size;
        if !matches!(byte_at(text, quote.wrapping_sub(1)), b'u' | b'U' | b'8' | b'R') {
            continue;
        }
        let word = word_start(text, quote);
        let prefix = &text[word..quote];
        if UNSUPPORTED_PREFIXES.contains(prefix)
            && !state.macros.contains(prefix)
            && !unit.line(unit.line_of(word)).starts_with('#')
        {
            out.insert(word, (prefix, byte_at(text, quote) as char));
        }
    }
    out
}

fn starts_with_literal(source: &str) -> bool {
    let rest = trim_space_start(source);
    let rest = rest.strip_prefix('L').unwrap_or(rest);
    rest.strip_prefix('R').unwrap_or(rest).starts_with(['"', '\''])
}

fn literal_after(unit: &Unit, a: usize, b: usize) -> Option<&'static str> {
    let ((file, first), (other, last)) = (unit.at(a), unit.at(b));
    if file != other || last.checked_sub(first) != Some(b - a) {
        return None;
    }
    let (line, here) = (unit.src(b), trim_space_end(unit.line(a)));
    let start = unit.starts[b] + line.len() - trim_space_start(line).len();
    let end = unit.starts[a] + here.len() - 1;
    let ending = here.chars().next_back()?;
    if !starts_with_literal(line)
        || unit.literal_starts.binary_search(&start).is_err()
        || unit.in_literal(end)
        || !(is_word_char(ending) || ending == ')')
    {
        return None;
    }
    if ending == ')' {
        let mut depth = 0;
        let open = here.bytes().rposition(|b| {
            depth += (b == b')') as i64 - (b == b'(') as i64;
            depth == 0
        })?;
        if !char_before(here, super::scan::space_start(here, open)).is_some_and(is_word_char) {
            return None;
        }
    } else {
        let last = last_word(here);
        let value = matches!(last, "true" | "false" | "nullptr" | "this");
        if PREFIX_WORDS.contains(last) || (KEYWORDS.contains(last) && !value) {
            return None;
        }
    }
    let quoted = trim_space_start(line).trim_start_matches(['L', 'R']);
    Some(if quoted.starts_with('\'') { "char" } else { "string" })
}

fn is_scalar_conversion(here: &str) -> bool {
    let parenthesized = || {
        let inner = trim_space_end(here.strip_suffix(')')?);
        let kind = last_word(inner);
        let before = trim_space_end(inner[..inner.len() - kind.len()].trim_end_matches(is_space).strip_suffix('(')?);
        before.ends_with('=').then_some(kind)
    };
    parenthesized().is_some_and(|kind| NUMERIC.contains(kind))
}

fn missing_separator<'u>(
    unit: &'u Unit,
    chains: &mut Option<Chains<'u>>,
    (a, here): (usize, &str),
    (b, next): (usize, &str),
) -> Option<(String, &'static str)> {
    let continues = |c: char| CONTINUES.contains(c);
    if here.ends_with(continues) || next.starts_with("...") || next.starts_with(|c| continues(c) && !".\"".contains(c))
    {
        return None;
    }
    let dotted = next.starts_with('.');
    if dotted && is_member_chain(next) {
        let chains = chains.get_or_insert_with(|| Chains::new(unit));
        if chains.continues(unit.starts[b], is_designator(next)) {
            return None;
        }
    }
    let (depth, next_depth) = (unit.depth[a], unit.depth[b]);
    let change = unit.depth[a + 1] - depth;
    let word = first_word(next);
    if depth == next_depth {
        if depth < 1 || change != 0 || NOT_A_STATEMENT_HEAD.contains(first_word(here)) {
            return None;
        }
        if NOT_A_STATEMENT_HEAD.contains(word) && !starts_assigned_declaration(here) {
            return None;
        }
        if matches!(word, "true" | "false") && is_scalar_conversion(here) {
            return None;
        }
    } else if next_depth < 1
        || depth + change != next_depth
        || dotted
        || WORD_OPERATORS.contains(word)
        || !is_brace_statement(here)
        || starts_with_literal(unit.src(b))
    {
        return None;
    }
    let got = if dotted {
        "."
    } else if !word.is_empty() {
        "identifier"
    } else if depth == next_depth {
        literal_after(unit, a, b)?
    } else {
        return None;
    };
    Some(if is_designator(next) {
        ("expected , got .".to_string(), "add a comma between the entries")
    } else {
        (format!("expected ; got {got}"), "add `;` at the end of the statement before this line")
    })
}

pub fn rule_stmt(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut out = type_semicolons(unit);
    let mut chains = None;
    #[cfg(all(feature = "model", feature = "decl"))]
    let mut reader = None;
    for (file, lines) in unit.file_lines.iter() {
        let mut before: Option<(usize, &str)> = None;
        for &b in lines {
            let line = unit.line(b);
            let next = trim_space(line);
            if next.is_empty() || line.starts_with('#') {
                continue;
            }
            let fault = before.and_then(|before| missing_separator(unit, &mut chains, before, (b, next)));
            #[cfg(all(feature = "model", feature = "decl"))]
            let fault =
                fault.filter(|_| reader.get_or_insert_with(|| Reader::new(unit)).is_finished_before(unit.starts[b]));
            if let Some((message, hint)) = fault {
                out.push(Finding::new("stmt", file, unit.at(b).1, message).with_hint(Some(hint.to_string())));
            }
            before = Some((b, next));
        }
    }
    let prefixes = unsupported_prefixes(unit, state);
    if prefixes.is_empty() {
        return out;
    }
    let mut reported: HashSet<(String, usize)> = out.iter().map(|f| (f.file.clone(), f.line)).collect();
    for (offset, (prefix, quote)) in prefixes {
        let (file, line) = unit.at(unit.line_of(offset));
        if reported.insert((file.to_string(), line)) {
            let kind = if quote == '"' { "string" } else { "char" };
            let message = format!("`{prefix}` {kind} prefix is not supported; Enma accepts only L and R");
            out.push(Finding::new("stmt", file, line, message));
        }
    }
    out
}

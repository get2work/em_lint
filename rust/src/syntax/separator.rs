use crate::base::{
    byte_at, char_at, char_before, is_space, is_word_char, trim_space_start, word_end, word_start, Finding, State,
    Unit, BLOCK_DECL_WORDS, BLOCK_HEAD_WORDS, BLOCK_TAIL_WORDS, SEPARATOR_NUMBER_CANDIDATE, SYNTAX_NUMBER,
    SYNTAX_TOKEN,
};

use crate::flow::skip_space;

use super::scan::{is_ident, space_start, word_offsets};

const ADD_COMMA: &str = "add a comma between the entries";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Block {
    Other,
    Interface,
    Property,
    Accessor,
}

#[derive(Clone)]
struct Frame<'t> {
    open: u8,
    initializer: bool,
    pending: bool,
    last: Option<&'t str>,
    number: bool,
    bad_comma: bool,
    kind: Block,
    head: Head<'t>,
}

impl<'t> Frame<'t> {
    fn new(open: u8, initializer: bool, kind: Block, head: Head<'t>) -> Self {
        Frame { open, initializer, pending: false, last: None, number: false, bad_comma: false, kind, head }
    }

    fn holds_entries(&self) -> bool {
        self.open == b'{' && self.initializer
    }

    fn at_entry_start(&self) -> bool {
        matches!(self.last, None | Some(","))
    }

    fn restart(&mut self, value: &'t str) {
        (self.last, self.number, self.bad_comma) = (Some(value), false, false);
    }
}

#[derive(Clone, Copy, Default)]
struct Head<'t> {
    size: usize,
    first: &'t str,
    last: &'t str,
    before_tail: &'t str,
    block_word: Option<(usize, &'t str)>,
    behind_block_word: &'t str,
    declares: bool,
    has_arrow: bool,
    has_close: bool,
    angles: i32,
}

impl<'t> Head<'t> {
    fn behind(last: &'t str) -> Self {
        Head { last, before_tail: last, ..Head::default() }
    }

    fn push(&mut self, token: &'t str) {
        if self.size == 0 {
            self.first = token;
        }
        match self.block_word {
            Some((at, _)) if at + 1 == self.size => self.behind_block_word = token,
            None if matches!(token, "property" | "interface") => self.block_word = Some((self.size, token)),
            _ => {}
        }
        if !is_tail_word(token) && !matches!(token, "&" | "&&") {
            self.before_tail = token;
        }
        self.declares |= token == "requires" || BLOCK_DECL_WORDS.contains(token);
        self.has_arrow |= token == "->";
        self.has_close |= matches!(token, ")" | "]");
        self.angles += match token {
            "<" if self.last != "operator" => 1,
            ">" if self.last != "operator" => -1,
            _ => 0,
        };
        let is_word = token.starts_with(|c: char| c == '_' || c.is_alphanumeric()) && token != "requires";
        if !is_word && !matches!(token, "::" | "," | "<" | ">" | "*" | "&" | "}") {
            self.angles = 0;
        }
        self.last = token;
        self.size += 1;
    }
}

fn is_tail_word(token: &str) -> bool {
    BLOCK_TAIL_WORDS.contains(token) || matches!(token, "volatile" | "constexpr" | "consteval")
}

fn block_kind(head: &Head, parent: Option<&Frame>) -> Block {
    match head.block_word {
        Some((_, "interface")) if is_ident(head.behind_block_word) => Block::Interface,
        Some((at, "property")) if head.size > at + 2 && is_ident(head.last) => Block::Property,
        None if head.size == 1
            && matches!(head.first, "get" | "set")
            && parent.is_some_and(|parent| parent.kind == Block::Property) =>
        {
            Block::Accessor
        }
        _ => Block::Other,
    }
}

fn opens_initializer(head: &Head, parent: Option<&Frame>, kind: Block) -> bool {
    let previous = head.last;
    if head.angles > 0 && is_ident(previous) && !is_tail_word(previous) {
        return true;
    }
    if let Some(parent) = parent {
        if parent.holds_entries() && (parent.pending || matches!(previous, "{" | "," | "}")) {
            return true;
        }
    }
    match previous {
        "=" | "return" => return true,
        "(" | "," => return parent.is_some_and(|parent| parent.open == b'('),
        "=>" | ")" | "]" => return false,
        _ => {}
    }
    if BLOCK_HEAD_WORDS.contains(previous) || previous == "consteval" || kind != Block::Other {
        return false;
    }
    if head.declares
        || head.has_arrow && head.has_close
        || is_tail_word(previous) && matches!(head.before_tail, ")" | "]")
    {
        return false;
    }
    is_ident(previous) || previous == ">"
}

fn has_adjacent_fault(text: &str) -> bool {
    let bytes = text.as_bytes();
    let follows = |at: usize, wanted: &[u8]| {
        let mut end = at;
        while end > 0 && matches!(bytes[end - 1], b' ' | b'\t'..=b'\r') {
            end -= 1;
        }
        if end > 0 && (bytes[end - 1] >= 0x80 || bytes[end - 1] < b' ') {
            end = space_start(text, end);
        }
        end > 0 && wanted.contains(&bytes[end - 1])
    };
    memchr::memchr3_iter(b'{', b',', b')', bytes).any(|at| match bytes[at] {
        b'{' => follows(at, b"}"),
        b',' => follows(at, b"{(,"),
        _ => follows(at, b","),
    })
}

fn has_adjacent_numbers(unit: &Unit) -> bool {
    let text: &str = &unit.text;
    let (mut at, mut run, mut read, mut directive) = (0, 0, 0, None);
    while let Some(start) = next_number_pair(text, at, &mut run) {
        let Some(m) = SEPARATOR_NUMBER_CANDIDATE.match_at(text, start) else {
            at = start + 1;
            continue;
        };
        let row = memchr::memrchr(b'\n', &text.as_bytes()[read..start]).map(|i| read + i + 1);
        if row.is_some() || directive.is_none() {
            directive = Some(trim_space_start(&text[row.unwrap_or(0)..start]).starts_with('#'));
        }
        read = start;
        let source = |group| m.name_span(group).is_some_and(|(start, end)| is_source_number(unit, start, end));
        if directive == Some(false) && source("left") && source("right") {
            return true;
        }
        at = m.end();
    }
    false
}

fn next_number_pair(text: &str, from: usize, run: &mut usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut at = from;
    while at < bytes.len() {
        if !matches!(bytes[at], b'0'..=b'9' | b'.')
            || (at > 0 && bytes[at - 1].is_ascii_alphanumeric())
            || char_before(text, at).is_some_and(|c| is_word_char(c) || matches!(c, '\'' | '.'))
        {
            at += 1;
            continue;
        }
        if at < *run {
            return Some(at);
        }
        let end = number_run_end(text, at);
        let next = skip_space(text, end, text.len());
        if next > end && (byte_at(text, next).is_ascii_digit() || byte_at(text, next) == b'.') {
            *run = end;
            return Some(at);
        }
        at = end;
    }
    None
}

fn number_run_end(text: &str, at: usize) -> usize {
    text[at..].find(|c| !(is_word_char(c) || matches!(c, '\'' | '.' | '+' | '-'))).map_or(text.len(), |size| at + size)
}

fn is_source_number(unit: &Unit, start: usize, end: usize) -> bool {
    matches!(byte_at(&unit.text, start), b'0'..=b'9' | b'.')
        && !unit.in_literal(start)
        && unit.source_text.get(start..end).is_some_and(|source| SYNTAX_NUMBER.fullmatch(source).is_some())
}

struct Opener {
    at: usize,
    initializer: Option<bool>,
}

fn initializer_shape(text: &str, opens: &mut [Opener]) -> bool {
    let (mut first, mut found) = (opens.len(), false);
    while first > 0 {
        first -= 1;
        if let Some(known) = opens[first].initializer.or_else(|| opener_shape(text, opens[first].at)) {
            found = known;
            break;
        }
    }
    for open in &mut opens[first..] {
        open.initializer = Some(found);
    }
    found
}

fn opener_shape(text: &str, open: usize) -> Option<bool> {
    let cursor = space_start(text, open);
    if cursor == 0 {
        return Some(false);
    }
    match text.as_bytes()[cursor - 1] {
        b'=' | b'>' => return Some(cursor < 2 || byte_at(text, cursor - 2) != b'='),
        b')' | b']' => return Some(false),
        b'{' => return None,
        b'(' | b',' => return Some(true),
        _ => {}
    }
    let start = word_start(text, cursor);
    let word = &text[start..cursor];
    if word == "return" {
        return Some(true);
    }
    if word.is_empty() || BLOCK_HEAD_WORDS.contains(word) {
        return Some(false);
    }
    let boundary = text[..start].bytes().rposition(|b| matches!(b, b';' | b'{' | b'}' | b'='));
    let prefix = &text[boundary.map_or(0, |i| i + 1)..start];
    let declares = |kind: &str| word_offsets(prefix, kind, 0, prefix.len()).next().is_some();
    Some(!prefix.contains("->") && !["class", "enum", "namespace", "struct", "union"].into_iter().any(declares))
}

fn has_unfinished_initializer(text: &str) -> bool {
    let mut opens: Vec<Opener> = Vec::new();
    for i in memchr::memchr3_iter(b'{', b'}', b';', text.as_bytes()) {
        match text.as_bytes()[i] {
            b'{' => opens.push(Opener { at: i, initializer: None }),
            b'}' => {
                opens.pop();
            }
            _ => {
                if !opens.is_empty() && initializer_shape(text, &mut opens) {
                    return true;
                }
            }
        }
    }
    false
}

fn next_token(text: &str, from: usize) -> Option<(usize, usize)> {
    let start = skip_space(text, from, text.len());
    let size = match (byte_at(text, start), byte_at(text, start + 1)) {
        (b'A'..=b'Z' | b'a'..=b'z' | b'_', _) => return Some((start, word_end(text, start))),
        (b'0'..=b'9' | b'.', _) => return SYNTAX_TOKEN.match_at(text, start).map(|token| token.range()),
        (b'<', b'<') => 2 + usize::from(byte_at(text, start + 2) == b'='),
        (b':', b':')
        | (b'-', b'>')
        | (b'=', b'>' | b'=')
        | (b'!' | b'<' | b'>', b'=')
        | (b'&', b'&')
        | (b'|', b'|') => 2,
        _ => char_at(text, start)?.len_utf8(),
    };
    Some((start, start + size))
}

struct Report<'u> {
    unit: &'u Unit,
    out: Vec<Finding>,
}

impl Report<'_> {
    fn add(&mut self, offset: usize, message: impl Into<String>, hint: Option<&str>) {
        let (file, line) = self.unit.at(self.unit.line_of(offset));
        self.out.push(Finding::new("separator", file, line, message).with_hint(hint.map(str::to_string)));
    }
}

fn empty_assignments(report: &mut Report) -> Vec<usize> {
    let text: &str = &report.unit.text;
    let bytes = text.as_bytes();
    let (mut ends, mut resume) = (Vec::new(), 0);
    for equals in memchr::memchr_iter(b'=', bytes) {
        if equals < resume
            || byte_at(text, equals + 1) == b'='
            || (equals > 0 && matches!(bytes[equals - 1], b'=' | b'!' | b'<' | b'>'))
        {
            continue;
        }
        let skipped = |c: char| is_space(c) || matches!(c, '+' | '-' | '!' | '~' | '*' | '&');
        let at = text[equals + 1..].find(|c| !skipped(c)).map_or(text.len(), |size| equals + 1 + size);
        let end = bytes.get(at).copied();
        if end.is_some_and(|end| !matches!(end, b',' | b';' | b')' | b']' | b'}' | b'=')) {
            continue;
        }
        resume = at + 1;
        let before = space_start(text, equals);
        let compound = ['+', '-', '*', '/', '%', '&', '|', '^', '<', '>'];
        let operator = text[..before].trim_end_matches(compound).trim_end();
        if before > 0 && (bytes[before - 1] == b'[' || operator.ends_with("operator")) {
            continue;
        }
        match end {
            Some(end) => {
                report.add(at, format!("expected an assignment expression before `{}`", end as char), None);
                ends.push(at);
            }
            None => report.add(equals, "expected an assignment expression after `=` before eof", None),
        }
    }
    ends
}

pub fn rule_separator(unit: &Unit, _state: &State) -> Vec<Finding> {
    let text: &str = &unit.text;
    let mut report = Report { unit, out: Vec::new() };
    let bad_assignment_ends = empty_assignments(&mut report);
    if !(has_adjacent_fault(text) || has_adjacent_numbers(unit) || has_unfinished_initializer(text)) {
        return report.out;
    }

    let mut root = Frame::new(0, false, Block::Other, Head::default());
    let mut stack: Vec<Frame> = Vec::new();
    let mut head = Head::default();
    let mut at = 0;
    while let Some((start, end)) = next_token(text, at) {
        at = end;
        let value = &text[start..end];
        if value == "#" && unit.starts[unit.line_of(start)] == start {
            at = text[start..].find('\n').map_or(text.len(), |size| start + size);
            continue;
        }
        let frame = stack.last_mut().unwrap_or(&mut root);
        if frame.holds_entries() && frame.pending {
            if value == "{" {
                let message = "expected `,` before `{` - this sibling braced initializer entry starts here";
                report.add(start, message, Some(ADD_COMMA));
            }
            frame.pending = false;
        }

        let is_number = frame.holds_entries() && is_source_number(unit, start, end);
        if frame.holds_entries() {
            if value == "," && frame.at_entry_start() {
                report.add(start, "empty braced initializer entry before `,`", None);
                frame.bad_comma = true;
            } else if value == ";" && bad_assignment_ends.binary_search(&start).is_err() {
                report.add(start, "expected `,` before `;` in braced initializer", None);
            } else if is_number && frame.number {
                let message = format!("expected `,` before numeric initializer element `{value}`");
                report.add(start, message, Some(ADD_COMMA));
            }
        } else if frame.open == b'(' {
            if value == "," && frame.at_entry_start() {
                report.add(start, "empty argument before `,`", None);
                frame.bad_comma = true;
            } else if value == ")" && frame.last == Some(",") && !frame.bad_comma {
                report.add(start, "empty argument before `)`", None);
            }
        }

        let mut before = None;
        match value {
            "(" | "[" => {
                frame.restart(value);
                stack.push(Frame::new(value.as_bytes()[0], false, Block::Other, head));
            }
            "{" => {
                frame.restart(value);
                let kind = block_kind(&head, stack.last());
                let initializer = opens_initializer(&head, stack.last(), kind);
                stack.push(Frame::new(b'{', initializer, kind, head));
            }
            ")" | "]" | "}" => {
                let opener = match value {
                    ")" => b'(',
                    "]" => b'[',
                    _ => b'{',
                };
                if let Some(closed) = stack.pop_if(|frame| frame.open == opener) {
                    before = Some(closed.head).filter(|_| closed.initializer);
                    if value != "}" {
                        head.angles = closed.head.angles;
                    }
                    let parent = stack.last_mut().unwrap_or(&mut root);
                    parent.restart(value);
                    if value == "}" && parent.holds_entries() {
                        parent.pending = true;
                    }
                } else {
                    stack.clear();
                    root = Frame::new(0, false, Block::Other, Head::default());
                }
            }
            _ => {
                (frame.last, frame.number) = (Some(value), is_number);
                if value != "," {
                    frame.bad_comma = false;
                }
            }
        }
        if let Some(before) = before {
            head = before;
            head.push(value);
        } else if matches!(value, ";" | "{" | "}" | "=") {
            head = Head::behind(value);
        } else {
            head.push(value);
        }
    }
    report.out
}

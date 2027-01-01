#[cfg(feature = "flow")]
use super::brackets::BracketPairs;
use super::brackets::{is_bracket, pairs_with};
use super::pattern::Match;
use super::patterns::{DELEGATE_DECL, NEXT_DECL, NOT_A_TYPE, NUMERIC, STMT_DECL, TYPE_DECL, USING_DECL};
use super::text::{byte_at, char_at, trim_space, Text, TextIndex};
use super::unicode::{is_space, is_word_char};

#[derive(Clone, Copy)]
pub(super) struct Use {
    start: u32,
    size_and_call: u32,
}

impl Use {
    pub fn new(start: usize, size: usize, call: bool) -> Use {
        Use { start: start as u32, size_and_call: (size as u32) << 1 | u32::from(call) }
    }

    pub fn start(self) -> usize {
        self.start as usize
    }

    pub fn end(self) -> usize {
        self.start() + (self.size_and_call >> 1) as usize
    }

    pub fn is_call(self) -> bool {
        self.size_and_call & 1 == 1
    }
}

pub fn split_statements(text: &str) -> impl Iterator<Item = (usize, &str)> {
    let (mut depth, mut start) = (0i64, 0);
    let marks = text.bytes().enumerate().filter(|&(_, ch)| ch == b';' || is_bracket(ch));
    marks.filter_map(move |(i, ch)| {
        let end = match ch {
            b'(' | b'[' | b'{' => {
                depth += 1;
                return None;
            }
            b';' if depth == 0 => i,
            b';' => return None,
            close => {
                depth -= 1;
                if depth != 0 || close != b'}' {
                    return None;
                }
                i + 1
            }
        };
        let found = trim(start, &text[start..end]);
        start = i + 1;
        Some(found)
    })
}

pub fn trim(mut start: usize, mut text: &str) -> (usize, &str) {
    while let Some(line) = memchr::memchr(b'\n', text.as_bytes()) {
        if !text.starts_with('#') && !trim_space(&text[..line]).is_empty() {
            break;
        }
        start += line + 1;
        text = &text[line + 1..];
    }
    (start, text)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Word<'t> {
    pub start: usize,
    pub text: &'t str,
}

impl Word<'_> {
    pub fn end(&self) -> usize {
        self.start + self.text.len()
    }
}

pub struct Identifiers<'t> {
    text: &'t str,
    at: usize,
}

pub fn identifiers(text: &str, start: usize, end: usize) -> Identifiers<'_> {
    Identifiers { text: &text[..end.min(text.len())], at: start }
}

impl<'t> Iterator for Identifiers<'t> {
    type Item = Word<'t>;

    fn next(&mut self) -> Option<Word<'t>> {
        let bytes = self.text.as_bytes();
        while let Some(&b) = bytes.get(self.at) {
            let start = self.at;
            self.at += 1;
            if b.is_ascii_alphabetic() || b == b'_' {
                self.at = word_end(self.text, self.at);
                return Some(Word { start, text: &self.text[start..self.at] });
            }
            if b.is_ascii_digit() || (b == b'.' && bytes.get(self.at).is_some_and(u8::is_ascii_digit)) {
                if b == b'.' {
                    self.at += 1;
                }
                self.at = number_end(self.text, self.at);
            }
        }
        None
    }
}

pub fn word_end(text: &str, mut at: usize) -> usize {
    while let Some(c) = char_at(text, at).filter(|&c| is_word_char(c)) {
        at += c.len_utf8();
    }
    at
}

fn number_end(text: &str, mut at: usize) -> usize {
    while let Some(c) = char_at(text, at) {
        if matches!(c, 'e' | 'E' | 'p' | 'P') && matches!(byte_at(text, at + 1), b'+' | b'-') {
            at += 2;
        } else if is_word_char(c) || matches!(c, '.' | '\'') {
            at += c.len_utf8();
        } else {
            break;
        }
    }
    at
}

pub fn uses(line: &str) -> impl Iterator<Item = (&str, usize, bool)> {
    let bytes = line.as_bytes();
    identifiers(line, 0, line.len()).filter_map(move |word| {
        let before = bytes[..word.start].trim_ascii_end_matching();
        if before.ends_with(b".") || before.ends_with(b"->") || before.ends_with(b"::") {
            return None;
        }
        let mut j = word.end();
        while matches!(bytes.get(j), Some(b' ' | b'\t')) {
            j += 1;
        }
        if bytes[j..].starts_with(b"::") {
            return None;
        }
        Some((word.text, word.start, bytes.get(j) == Some(&b'(')))
    })
}

trait TrimBlanks {
    fn trim_ascii_end_matching(&self) -> &[u8];
}

impl TrimBlanks for [u8] {
    fn trim_ascii_end_matching(&self) -> &[u8] {
        let size = self.iter().rposition(|b| !matches!(b, b' ' | b'\t')).map_or(0, |k| k + 1);
        &self[..size]
    }
}

pub fn starts_name(byte: u8) -> bool {
    byte.is_ascii_alphabetic() || byte == b'_'
}

fn may_declare(text: &str, mut at: usize) -> bool {
    while matches!(byte_at(text, at), b' ' | b'\t') {
        at += 1;
    }
    if !starts_name(byte_at(text, at)) {
        return false;
    }
    let end = word_end(text, at);
    let mut next = end;
    while let Some(c) = char_at(text, next).filter(|&c| is_space(c)) {
        next += c.len_utf8();
    }
    match byte_at(text, next) {
        b':' => next == end,
        ch => starts_name(ch) || matches!(ch, b'<' | b'*' | b'&'),
    }
}

struct StatementDeclarations(Vec<(usize, bool)>);

impl TextIndex for StatementDeclarations {
    fn build(text: &Text) -> StatementDeclarations {
        let (mut stack, mut out) = (Vec::new(), Vec::new());
        let (mut begins, mut free) = (true, 0);
        let (mut last, mut starts_line, mut in_directive) = (b';', true, false);
        for (at, ch) in text.bytes().enumerate() {
            if begins && at >= free && may_declare(text, at) {
                if let Some(decl) = STMT_DECL.match_at(text, at) {
                    free = decl.end();
                    if matches!(stack.last(), None | Some(b'{')) {
                        out.push((at, matches!(last, b';' | b'{' | b'}' | b':' | b'>' | b']')));
                    }
                }
            }
            begins = matches!(ch, b'\n' | b';' | b'{' | b'}');
            if ch == b'\n' {
                in_directive &= text[..at].ends_with('\\');
                starts_line = true;
            } else if !ch.is_ascii_whitespace() {
                in_directive |= starts_line && ch == b'#';
                starts_line = false;
                if !in_directive {
                    last = ch;
                }
            }
            if matches!(ch, b'(' | b'[' | b'{') {
                stack.push(ch);
            } else if is_bracket(ch) && stack.last().is_some_and(|&open| pairs_with(open, ch)) {
                stack.pop();
            }
        }
        StatementDeclarations(out)
    }
}

pub fn statement_declarations(text: &Text) -> impl Iterator<Item = Match<'_>> {
    text.index::<StatementDeclarations>().0.iter().filter_map(|&(at, _)| STMT_DECL.match_at(text, at))
}

pub fn whole_declarations(text: &Text) -> impl Iterator<Item = Match<'_>> {
    let starts = text.index::<StatementDeclarations>().0.iter().filter(|(_, whole)| *whole);
    starts.filter_map(|&(at, _)| STMT_DECL.match_at(text, at))
}

pub struct TypeHead {
    pub at: usize,
    pub name: (usize, usize),
    pub end: usize,
    pub is_delegate: bool,
}

struct TypeHeads(Vec<TypeHead>);

impl TextIndex for TypeHeads {
    fn build(text: &Text) -> TypeHeads {
        let heads = identifiers(text, 0, text.len()).filter_map(|word| {
            let pattern = match word.text {
                "struct" | "class" | "enum" => &TYPE_DECL,
                "using" => &USING_DECL,
                "delegate" => &DELEGATE_DECL,
                _ => return None,
            };
            let before = text[..word.start].trim_end();
            if before.ends_with(['<', ',', '(']) || before.ends_with("enum") {
                return None;
            }
            let found = pattern.match_(&text[word.start..])?;
            let (from, to) = found.span(1)?;
            let name = (word.start + from, word.start + to);
            let end = word.start + found.end();
            Some(TypeHead { at: word.start, name, end, is_delegate: word.text == "delegate" })
        });
        TypeHeads(heads.collect())
    }
}

pub fn type_heads(text: &Text) -> &[TypeHead] {
    &text.index::<TypeHeads>().0
}

pub fn declaration_type(m: &Match, types: impl Fn(&str) -> bool) -> bool {
    let kind = &m["type"];
    kind == "auto"
        || (!NOT_A_TYPE.contains(kind)
            && (m.name("indirect").is_none_or(str::is_empty)
                || types(kind.rsplit("::").next().unwrap_or(kind))
                || NUMERIC.contains(kind)
                || matches!(kind, "void" | "char" | "wchar" | "string" | "wstring")
                || kind.starts_with("std::")))
}

pub struct Delimiters<'t> {
    text: &'t str,
    at: usize,
    run_end: usize,
    last_close: Option<usize>,
}

impl<'t> Delimiters<'t> {
    pub fn new(text: &'t str, at: usize) -> Self {
        Delimiters { text, at, run_end: 0, last_close: None }
    }

    pub fn arguments_end(&mut self, at: usize) -> Option<usize> {
        if at >= self.run_end {
            let mut end = at + 1;
            self.last_close = None;
            while let Some(c) = char_at(self.text, end) {
                if c == '>' {
                    self.last_close = Some(end);
                } else if !(is_word_char(c) || is_space(c) || matches!(c, ':' | ',' | '*' | '&' | '<')) {
                    break;
                }
                end += c.len_utf8();
            }
            self.run_end = end;
        }
        self.last_close.filter(|&close| close > at).map(|close| close + 1)
    }
}

impl Iterator for Delimiters<'_> {
    type Item = (usize, u8);

    fn next(&mut self) -> Option<(usize, u8)> {
        while let Some(&b) = self.text.as_bytes().get(self.at) {
            let at = self.at;
            self.at += 1;
            match b {
                b',' | b';' | b'(' | b')' | b'{' | b'}' | b'[' | b']' => return Some((at, b)),
                b'<' => self.at = self.arguments_end(at).unwrap_or(self.at),
                _ => {}
            }
        }
        None
    }
}

pub fn further_names(text: &str, start: usize) -> Vec<&str> {
    let (mut stack, mut out) = (Vec::new(), Vec::new());
    for (at, ch) in Delimiters::new(text, start) {
        if matches!(ch, b'(' | b'[' | b'{') {
            stack.push(ch);
        } else if let Some(&open) = stack.last() {
            if pairs_with(open, ch) {
                stack.pop();
            }
        } else if ch == b',' {
            out.extend(NEXT_DECL.match_at(text, at + 1).and_then(|decl| decl.get(1)));
        } else if ch != b']' {
            break;
        }
    }
    out
}

#[cfg(feature = "flow")]
pub(super) fn further_names_in(text: &Text, start: usize, end: usize) -> Vec<&str> {
    let part = &text[..end];
    let mut out = Vec::new();
    let mut delimiters = Delimiters::new(part, start);
    while let Some((at, ch)) = delimiters.next() {
        match ch {
            b'(' | b'[' | b'{' => match text.index::<BracketPairs>().get(at) {
                Some(close) if close < end => delimiters.at = close + 1,
                _ => break,
            },
            b',' => out.extend(NEXT_DECL.match_at(part, at + 1).and_then(|decl| decl.get(1))),
            b']' => {}
            _ => break,
        }
    }
    out
}

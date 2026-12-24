use super::token::is_id_byte;
use crate::base::{char_at, char_before, is_space, is_word_char};
use std::borrow::Cow;

const SKIP: u8 = 0;
const WORD: u8 = 1;
const DIGIT: u8 = 2;
const WIDE: u8 = 3;
const SLASH: u8 = 4;
const EVENT: u8 = 5;
const STRAY: u8 = 6;

const KINDS: [u8; 256] = {
    let mut table = [SKIP; 256];
    let mut i = 0;
    while i < 256 {
        table[i] = match i as u8 {
            b'0'..=b'9' => DIGIT,
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => WORD,
            0x80.. => WIDE,
            b'/' => SLASH,
            b'"' | b'\'' | b'<' | b'(' | b')' => EVENT,
            b'#' | b'$' | b'`' | b'@' | b'\\' => STRAY,
            _ => SKIP,
        };
        i += 1;
    }
    table
};

fn word_end(text: &str, mut at: usize) -> usize {
    let bytes = text.as_bytes();
    while let Some(&b) = bytes.get(at) {
        if is_id_byte(b) {
            at += 1;
        } else if b < 0x80 {
            break;
        } else {
            match char_at(text, at).filter(|&c| is_word_char(c)) {
                Some(c) => at += c.len_utf8(),
                None => break,
            }
        }
    }
    at
}

fn digits_end(text: &str, mut at: usize) -> usize {
    loop {
        at = word_end(text, at);
        match text.as_bytes().get(at) {
            Some(b'.') => at += 1,
            Some(b'\'') if char_at(text, at + 1).is_some_and(is_word_char) => at += 1,
            _ => return at,
        }
    }
}

pub(super) fn next_event<const LINES: bool>(text: &str, mut at: usize) -> Option<(usize, usize)> {
    let bytes = text.as_bytes();
    while at < bytes.len() {
        match KINDS[usize::from(bytes[at])] {
            SKIP => at += 1,
            EVENT => return Some((at, at + 1)),
            STRAY if !LINES => return Some((at, at + 1)),
            SLASH => match bytes.get(at + 1) {
                Some(b'/' | b'*') => return Some((at, at + 2)),
                _ => at += 1,
            },
            DIGIT if !char_before(text, at).is_some_and(is_word_char) => {
                let start = at;
                at = digits_end(text, at);
                if !LINES {
                    return Some((start, at));
                }
            }
            WORD | DIGIT | WIDE => {
                let start = at;
                at = word_end(text, at);
                if at == start {
                    at += char_at(text, at).map_or(1, char::len_utf8);
                    continue;
                }
                let raw = bytes.get(at) == Some(&b'"') && matches!(&text[start..at], "R" | "LR" | "uR" | "UR" | "u8R");
                let pragma = !LINES && &text[start..at] == "_Pragma";
                if (raw || pragma) && !char_before(text, start).is_some_and(is_word_char) {
                    return Some((start, at + usize::from(raw)));
                }
            }
            _ => at += 1,
        }
    }
    None
}

pub(super) enum QuoteEnd {
    At(usize),
    Open(String),
}

pub(super) fn pps_quote_end(text: &str, start: usize, end: usize) -> Result<QuoteEnd, &'static str> {
    let bytes = text.as_bytes();
    if end - start > 1 {
        let mut opening = None;
        for (at, c) in text[end..].char_indices().take(17) {
            match c {
                '(' => {
                    opening = Some(end + at);
                    break;
                }
                ')' | '\\' | '"' => break,
                _ if is_space(c) => break,
                _ => {}
            }
        }
        let opening = opening.ok_or("malformed raw string literal")?;
        let close = format!("){}\"", &text[end..opening]);
        return Ok(match text[opening + 1..].find(&close) {
            Some(at) => QuoteEnd::At(opening + 1 + at + close.len()),
            None => QuoteEnd::Open(close),
        });
    }
    let quote = bytes[start];
    let mut at = end;
    while at < bytes.len() && bytes[at] != b'\n' {
        if bytes[at] == quote {
            return Ok(QuoteEnd::At(at + 1));
        }
        at += if bytes[at] == b'\\' { 2 } else { 1 };
    }
    Err(if quote == b'"' { "unterminated string literal" } else { "unterminated char literal" })
}

pub(super) struct Line<'a> {
    pub text: Cow<'a, str>,
    pub span: i64,
    pub balance: i64,
    pub issue: Option<(i64, &'static str)>,
    /// The physical line where an open block comment starts, -1 for one from an earlier logical line.
    pub block: Option<i64>,
    pub splices: Vec<usize>,
}

#[derive(Default)]
pub(super) struct Lines {
    at: usize,
    pub in_block: bool,
}

fn next_splice<'a>(raw: &'a str, position: &mut usize) -> Option<(Cow<'a, str>, Vec<usize>)> {
    let bytes = raw.as_bytes();
    let start = *position;
    let mut at = start;
    let mut cuts = Vec::new();
    let mut end = bytes.len();
    while at < bytes.len() {
        let Some(newline) = memchr::memchr(b'\n', &bytes[at..]) else {
            at = bytes.len();
            break;
        };
        end = at + newline;
        let splice = end > at && bytes[end - 1] == b'\\';
        at = end + 1;
        if !splice {
            break;
        }
        if at == bytes.len() {
            end -= 1;
            break;
        }
        cuts.push(end - 1 - start - 2 * cuts.len());
        end = bytes.len();
    }
    if at == start {
        return None;
    }
    *position = at;
    let text = &raw[start..end];
    let text = if cuts.is_empty() { Cow::Borrowed(text) } else { Cow::Owned(text.replace("\\\n", "")) };
    Some((text, cuts))
}

fn is_include_prefix(done: &str, rest: &str) -> bool {
    let space = |c: char| matches!(c, '\t'..='\r' | ' ');
    let start = if done.trim_start_matches(space).is_empty() { rest } else { done };
    if !start.trim_start_matches(space).starts_with('#') {
        return false;
    }
    let prefix = [done, rest].concat();
    let word = prefix.trim_matches(space).strip_prefix('#');
    word.is_some_and(|word| word.trim_start_matches(space) == "include")
}

struct Parts {
    text: String,
    splices: Vec<usize>,
}

impl Parts {
    fn fragment(&mut self, text: &str, left: usize, end: usize, cuts: &[usize], cursor: &mut usize) {
        while *cursor < cuts.len() && cuts[*cursor] <= end {
            self.splices.push(self.text.len() + cuts[*cursor].saturating_sub(left));
            *cursor += 1;
        }
        self.text.push_str(&text[left..end]);
    }
}

impl Lines {
    pub fn next<'a>(&mut self, raw: &'a str) -> Option<Line<'a>> {
        let mut block = self.in_block.then_some(-1);
        let mut close: Option<String> = None;
        let mut issue = None;
        let mut raw_start = 0;
        let mut parts = Parts { text: String::new(), splices: Vec::new() };
        let (mut span, mut balance) = (0i64, 0i64);
        while let Some((text, cuts)) = next_splice(raw, &mut self.at) {
            let mut check_header = span == 0;
            let (mut left, mut at, mut cursor) = (0, 0, 0);
            let mut whole = span == 0 && block.is_none();
            let physical = |at: usize, span: i64| span + cuts.partition_point(|&cut| cut <= at) as i64;
            while at < text.len() {
                if block.is_some() {
                    whole = false;
                    let Some(end) = text[at..].find("*/") else {
                        left = text.len();
                        break;
                    };
                    block = None;
                    at += end + 2;
                    left = at;
                    continue;
                }
                if let Some(closing) = &close {
                    let Some(end) = text[at..].find(closing) else {
                        break;
                    };
                    at += end + closing.len();
                    close = None;
                    continue;
                }
                let Some((start, end)) = next_event::<true>(&text, at) else {
                    break;
                };
                at = end;
                match text.as_bytes()[end - 1] {
                    b'<' => {
                        if check_header && is_include_prefix(&parts.text, &text[left..start]) {
                            at = text[at..].find('>').map_or(at, |end| at + end + 1);
                        }
                        check_header = false;
                    }
                    b'(' => balance += 1,
                    b')' => balance -= 1,
                    b'"' | b'\'' => match pps_quote_end(&text, start, end) {
                        Ok(QuoteEnd::At(end)) => at = end,
                        Ok(QuoteEnd::Open(closing)) => {
                            close = Some(closing);
                            raw_start = physical(start, span);
                            break;
                        }
                        Err(message) => {
                            issue = Some((physical(start, span), message));
                            break;
                        }
                    },
                    kind => {
                        whole = false;
                        parts.fragment(&text, left, start, &cuts, &mut cursor);
                        parts.text.push(' ');
                        if kind == b'/' {
                            left = text.len();
                            break;
                        }
                        block = Some(span + cursor as i64);
                        left = at;
                    }
                }
            }
            span += cuts.len() as i64 + 1;
            if whole && close.is_none() {
                return Some(Line { text, span, balance, issue, block: None, splices: cuts });
            }
            parts.fragment(&text, left, text.len(), &cuts, &mut cursor);
            if close.is_some() {
                parts.text.push('\n');
                continue;
            }
            self.in_block = block.is_some();
            if self.in_block && parts.text.trim_start().starts_with('#') && self.at < raw.len() {
                continue;
            }
            return Some(Line { text: Cow::Owned(parts.text), span, balance, issue, block, splices: parts.splices });
        }
        close.map(|_| Line {
            text: Cow::Borrowed(""),
            span,
            balance,
            issue: Some((raw_start, "unterminated raw string literal")),
            block: None,
            splices: Vec::new(),
        })
    }
}

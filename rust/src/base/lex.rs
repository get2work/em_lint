use memchr::{memchr, memchr3, memchr_iter};

use super::finding::StripError;
use super::patterns::{ATTRIBUTE, LITERAL_PREFIXES, RAW_PREFIXES};
use super::text::{char_at, char_before, slice, word_start};
use super::unicode::{is_alnum, is_digit};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LexKind {
    Code,
    Literal,
    Comment,
}

fn raw_prefix(text: &str, quote: usize) -> bool {
    RAW_PREFIXES.contains(&&text[word_start(text, quote)..quote])
}

fn digit_sep(text: &str, i: usize, last: &mut (usize, usize)) -> bool {
    if !char_before(text, i).is_some_and(is_alnum) || !char_at(text, i + 1).is_some_and(is_alnum) {
        return false;
    }
    let mut j = i;
    while let Some(c) = char_before(text, j).filter(|&c| is_alnum(c) || matches!(c, '\'' | '_' | '.')) {
        j -= c.len_utf8();
        if (j, c) == (last.0, '\'') {
            j = last.1;
            break;
        }
    }
    *last = (i, j);
    char_at(text, j).is_some_and(is_digit)
}

pub fn lex(text: &str) -> Result<Vec<(LexKind, usize, usize)>, StripError> {
    let (bytes, mut out) = (text.as_bytes(), Vec::new());
    let (mut i, mut code) = (0, 0);
    let mut number = (usize::MAX, 0);
    let fail = |at: usize, what: &str| {
        Err(StripError(format!("line {}: {what}", memchr_iter(b'\n', &bytes[..at]).count() + 1)))
    };
    let find = |what: &str, from: usize| slice(text, from, text.len()).find(what).map(|at| at + from);
    while let Some(at) = memchr3(b'"', b'\'', b'/', &bytes[i..]).map(|at| at + i) {
        let c = bytes[at];
        let next = bytes.get(at + 1);
        let (kind, stop) = if c == b'"' && raw_prefix(text, at) {
            let open = memchr(b'(', &bytes[at + 1..]).map(|k| k + at + 1);
            let delim = open.map_or("", |open| &text[at + 1..open]);
            let bad = |c: char| matches!(c, ' ' | '(' | ')' | '\\' | '\t' | '\n' | '"');
            let Some(open) = open.filter(|_| delim.chars().nth(16).is_none() && !delim.contains(bad)) else {
                return fail(at, "malformed raw string literal");
            };
            let Some(end) = find(&format!("){delim}\""), open + 1) else {
                return fail(at, "unterminated raw string literal");
            };
            (LexKind::Literal, end + delim.len() + 2)
        } else if c == b'"' || (c == b'\'' && !digit_sep(text, at, &mut number)) {
            let mut j = at + 1;
            loop {
                match bytes.get(j) {
                    Some(b'\\') => j += 2,
                    Some(&b) if b == c => break,
                    None | Some(b'\n') => {
                        let what = if c == b'"' { "string" } else { "char" };
                        return fail(at, &format!("unterminated {what} literal"));
                    }
                    Some(_) => j += memchr3(b'\\', b'\n', c, &bytes[j..]).unwrap_or(bytes.len() - j),
                }
            }
            (LexKind::Literal, j + 1)
        } else if c == b'/' && next == Some(&b'/') {
            let stop = memchr(b'\n', &bytes[at..]).map_or(text.len(), |k| at + k);
            if text[at..stop].trim_end_matches([' ', '\t', '\r']).ends_with('\\') {
                return fail(at, "// comment ends in a backslash (continues onto the next line)");
            }
            (LexKind::Comment, stop)
        } else if c == b'/' && next == Some(&b'*') {
            let Some(end) = find("*/", at + 2) else {
                return fail(at, "unterminated block comment");
            };
            (LexKind::Comment, end + 2)
        } else {
            i = at + 1;
            continue;
        };
        if code < at {
            out.push((LexKind::Code, code, at));
        }
        out.push((kind, at, stop));
        i = stop;
        code = stop;
    }
    if code < text.len() {
        out.push((LexKind::Code, code, text.len()));
    }
    Ok(out)
}

pub fn strip_comments(text: &str) -> Result<String, StripError> {
    let (mut out, mut piece) = (String::with_capacity(text.len()), 0);
    for (kind, a, b) in lex(text)? {
        if kind != LexKind::Comment {
            piece = out.len();
            out.push_str(&text[a..b]);
            continue;
        }
        let gap = out[piece..].trim_end_matches([' ', '\t']).len();
        out.truncate(piece + gap);
        let block = text[a..].starts_with("/*");
        let newlines = if block { memchr_iter(b'\n', &text.as_bytes()[a..b]).count() } else { 0 };
        if newlines > 0 {
            piece = out.len();
            out.extend(std::iter::repeat_n('\n', newlines));
        } else if block
            && !out.is_empty()
            && !out.ends_with('\n')
            && !matches!(text.as_bytes().get(b), None | Some(b'\n' | b' ' | b'\t'))
        {
            piece = out.len();
            out.push(' ');
        }
    }
    Ok(out)
}

fn literal_start(text: &str, quote: usize) -> usize {
    let start = word_start(text, quote);
    if LITERAL_PREFIXES.contains(&&text[start..quote]) {
        start
    } else {
        quote
    }
}

pub fn literal_ranges(text: &str) -> Result<Vec<(usize, usize)>, StripError> {
    let literals = lex(text)?.into_iter().filter(|(kind, _, _)| *kind == LexKind::Literal);
    Ok(literals.map(|(_, a, b)| (literal_start(text, a), b)).collect())
}

pub fn mask_literals(text: &str, ranges: &[(usize, usize)]) -> String {
    let (mut out, mut last) = (String::with_capacity(text.len()), 0);
    for &(a, b) in ranges {
        out.push_str(&text[last..a]);
        fill(&mut out, &text[a..b], '0');
        last = b;
    }
    out.push_str(&text[last..]);
    out
}

pub fn masked(text: &str) -> Result<String, StripError> {
    Ok(mask_literals(text, &literal_ranges(text)?))
}

pub fn mask_attributes(text: &str) -> String {
    ATTRIBUTE.sub(text, |m, out| fill(out, m.as_str(), ' ')).into_owned()
}

/// One `with` per byte, not per character: offsets stay valid in both texts.
fn fill(out: &mut String, text: &str, with: char) {
    let mut last = 0;
    for at in memchr_iter(b'\n', text.as_bytes()).chain([text.len()]) {
        out.extend(std::iter::repeat_n(with, at - last));
        if at < text.len() {
            out.push('\n');
        }
        last = at + 1;
    }
}

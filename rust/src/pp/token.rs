use super::directive::Fault;
use super::text::{json_string, prefix, repr};
use super::PpError;
use crate::base::{char_count, is_alnum, is_digit};
use std::borrow::Cow;
use std::ops::Deref;
use std::rc::Rc;

pub(super) const PPM_INPUT_LIMIT: usize = 8 << 20;
pub(super) const PPM_TOKEN_LIMIT: usize = 1_000_000;
const PPM_OUTPUT_LIMIT: usize = 8 << 20;

#[derive(Clone)]
pub(super) enum Text<'a> {
    Ref(&'a str),
    Shared(Rc<str>),
}

impl Deref for Text<'_> {
    type Target = str;
    fn deref(&self) -> &str {
        match self {
            Text::Ref(text) => text,
            Text::Shared(text) => text,
        }
    }
}

impl From<String> for Text<'_> {
    fn from(text: String) -> Self {
        Text::Shared(text.into())
    }
}

pub(super) type Hide = Option<Rc<[u32]>>;

#[derive(Clone)]
pub(super) struct PpmToken<'a> {
    pub text: Text<'a>,
    pub gap: Text<'a>,
    pub line: i64,
    pub hide: Hide,
}

impl<'a> PpmToken<'a> {
    pub fn new(text: Text<'a>, gap: Text<'a>, line: i64) -> Self {
        PpmToken { text, gap, line, hide: None }
    }
}

pub(super) fn count_newlines(text: &str) -> i64 {
    memchr::memchr_iter(b'\n', text.as_bytes()).count() as i64
}

pub(super) fn is_ppm_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | 0x0b | 0x0c | b'\r' | b'\n')
}

pub(super) fn is_id_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

pub(super) fn is_id_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

pub(super) fn id_end(bytes: &[u8], mut at: usize) -> usize {
    while at < bytes.len() && is_id_byte(bytes[at]) {
        at += 1;
    }
    at
}

pub(super) fn is_id(text: &str) -> bool {
    let bytes = text.as_bytes();
    bytes.first().is_some_and(|&b| is_id_start(b)) && id_end(bytes, 0) == bytes.len()
}

pub(super) fn char_width(text: &str, at: usize) -> usize {
    text[at..].chars().next().map_or(1, char::len_utf8)
}

fn starts_op(rest: &[u8]) -> Option<usize> {
    if matches!(rest.get(..3), Some(b"..." | b"<=>" | b"<<=" | b">>=" | b"->*")) {
        return Some(3);
    }
    let two = matches!(
        rest.get(..2),
        Some(
            b"##"
                | b"::"
                | b".*"
                | b"->"
                | b"=>"
                | b"++"
                | b"--"
                | b"&&"
                | b"||"
                | b"=="
                | b"!="
                | b"<="
                | b">="
                | b"<<"
                | b">>"
                | b"+="
                | b"-="
                | b"*="
                | b"/="
                | b"%="
                | b"&="
                | b"|="
                | b"^="
        )
    );
    two.then_some(2)
}

fn is_op(bytes: &[u8]) -> bool {
    starts_op(bytes) == Some(bytes.len())
}

fn raw_end(text: &str, start: usize, line: i64) -> Result<usize, PpError> {
    let malformed = || PpError::at("malformed raw string literal", line);
    let mut opening = None;
    for (at, c) in text[start..].char_indices().take(17) {
        match c {
            '(' => {
                opening = Some(start + at);
                break;
            }
            ' ' | ')' | '\\' | '\t' | '\r' | '\n' | '\x0b' | '\x0c' | '"' => return Err(malformed()),
            _ => {}
        }
    }
    let opening = opening.ok_or_else(malformed)?;
    let closing = format!("){}\"", &text[start..opening]);
    match text[opening + 1..].find(&closing) {
        Some(at) => Ok(opening + 1 + at + closing.len()),
        None => Err(PpError::at("unterminated raw string literal", line)),
    }
}

pub(super) fn number_end(bytes: &[u8], at: usize) -> usize {
    let mut end = at;
    loop {
        let start = end;
        while end < bytes.len() && (is_id_byte(bytes[end]) || bytes[end] == b'.') {
            end += 1;
        }
        if end == start || end == bytes.len() {
            return end;
        }
        let sign = matches!(bytes[end], b'+' | b'-') && matches!(bytes[end - 1], b'e' | b'E' | b'p' | b'P');
        let separator = bytes[end] == b'\'' && bytes.get(end + 1).is_some_and(|&b| is_id_byte(b));
        if !sign && !separator {
            return end;
        }
        end += 1;
    }
}

fn literal_prefix(rest: &[u8]) -> Option<(usize, bool)> {
    let prefix = if rest.starts_with(b"u8") { 2 } else { usize::from(matches!(rest[0], b'u' | b'U' | b'L')) };
    match rest.get(prefix..) {
        Some([b'R', b'"', ..]) => Some((prefix + 1, true)),
        Some([b'"' | b'\'', ..]) => Some((prefix, false)),
        _ => None,
    }
}

pub(super) fn ppm_end(text: &str, at: usize, line: i64) -> Result<usize, PpError> {
    let bytes = text.as_bytes();
    let first = bytes[at];
    if matches!(first, b'L' | b'u' | b'U' | b'R' | b'\'' | b'"') {
        if let Some((prefix, raw)) = literal_prefix(&bytes[at..]) {
            let mut end = at + prefix + 1;
            if raw {
                end = raw_end(text, end, line)?;
            } else {
                let delim = bytes[end - 1];
                while end < bytes.len() && bytes[end] != delim {
                    if bytes[end] == b'\\' {
                        end += 1;
                    }
                    if end >= bytes.len() || matches!(bytes[end], b'\r' | b'\n') {
                        break;
                    }
                    end += 1;
                }
                if end >= bytes.len() || bytes[end] != delim {
                    return Err(PpError::at("unterminated string or character literal", line));
                }
                end += 1;
            }
            return Ok(if bytes.get(end) == Some(&b'_') { id_end(bytes, end) } else { end });
        }
    }
    if is_id_start(first) {
        return Ok(id_end(bytes, at));
    }
    if first.is_ascii_digit() || (first == b'.' && bytes.get(at + 1).is_some_and(u8::is_ascii_digit)) {
        return Ok(number_end(bytes, at));
    }
    Ok(at + starts_op(&bytes[at..]).unwrap_or_else(|| char_width(text, at)))
}

pub(super) fn ppm_scan<'a>(
    text: &'a str,
    mut line: i64,
    limit: usize,
    splices: &[usize],
) -> Result<(Vec<PpmToken<'a>>, Text<'a>), PpError> {
    if text.len() + splices.len() > PPM_INPUT_LIMIT && char_count(text) + splices.len() > PPM_INPUT_LIMIT {
        return Err(PpError::at("macro input size limit exceeded", line));
    }
    let bytes = text.as_bytes();
    let mut tokens = Vec::with_capacity((text.len() / 4).min(limit));
    let (mut i, mut cut) = (0, 0);
    loop {
        let start = i;
        let mut comments = false;
        while i < bytes.len() {
            if is_ppm_space(bytes[i]) {
                i += 1;
            } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'/') {
                comments = true;
                i = memchr::memchr(b'\n', &bytes[i..]).map_or(bytes.len(), |at| i + at);
            } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                comments = true;
                i = match text[i + 2..].find("*/") {
                    Some(at) => i + 2 + at + 2,
                    None => {
                        let at = line + count_newlines(&text[start..i]);
                        return Err(PpError::at("unterminated block comment", at));
                    }
                };
            } else {
                break;
            }
        }
        let gap = &text[start..i];
        let lines = if gap.len() < 2 { i64::from(gap == "\n") } else { count_newlines(gap) };
        line += lines;
        let gap = match (comments, lines) {
            (false, _) => Text::Ref(gap),
            (true, 0) => Text::Ref(" "),
            (true, _) => "\n".repeat(lines as usize).into(),
        };
        if i == bytes.len() {
            return Ok((tokens, gap));
        }
        while cut < splices.len() && splices[cut] <= i {
            line += 1;
            cut += 1;
        }
        if tokens.len() >= limit {
            return Err(PpError::at("macro token limit exceeded", line));
        }
        let end = ppm_end(text, i, line)?;
        let word = &text[i..end];
        tokens.push(PpmToken::new(Text::Ref(word), gap, line));
        if word.len() > 1 && word.contains('"') {
            line += count_newlines(word);
        }
        i = end;
    }
}

pub(super) fn is_number(text: &str) -> bool {
    match text.as_bytes() {
        [b'.', second, ..] => second.is_ascii_digit(),
        [first, ..] => first.is_ascii_digit(),
        [] => false,
    }
}

fn run(bytes: &[u8], at: usize, digit: fn(&u8) -> bool) -> usize {
    at + bytes[at..].iter().take_while(|b| digit(b)).count()
}

fn is_integer_suffix(rest: &[u8]) -> bool {
    match rest {
        [] | [b'u' | b'U' | b'l' | b'L'] => true,
        [b'u' | b'U', rest @ ..] => matches!(rest, [b'l' | b'L'] | [b'l' | b'L', b'l' | b'L']),
        [b'l' | b'L', rest @ ..] => {
            matches!(rest, [b'l' | b'L' | b'u' | b'U'] | [b'l' | b'L', b'u' | b'U'])
        }
        _ => false,
    }
}

pub(super) enum NumberError {
    BinaryDigits,
    HexDigits,
    BinaryDigit(u8),
    OctalDigit(u8),
    HexPoint,
    HexExponent,
    Exponent,
    IntegerSuffix,
    FloatSuffix,
    Unknown,
}

fn builtin_suffix(rest: &[u8]) -> bool {
    !rest.is_empty() && rest.iter().all(|b| matches!(b, b'u' | b'U' | b'l' | b'L' | b'f' | b'F'))
}

fn number_core(bytes: &[u8]) -> Result<(), NumberError> {
    use NumberError::*;
    if let [b'0', b'b' | b'B', digits @ ..] = bytes {
        let end = run(digits, 0, |b| matches!(b, b'0' | b'1'));
        return if digits.is_empty() {
            Err(BinaryDigits)
        } else if end > 0 && is_integer_suffix(&digits[end..]) {
            Ok(())
        } else if end > 0 && builtin_suffix(&digits[end..]) {
            Err(IntegerSuffix)
        } else if end > 0 && digits[end..].iter().all(u8::is_ascii_digit) {
            Err(BinaryDigit(digits[end]))
        } else {
            Err(Unknown)
        };
    }
    let hex = matches!(bytes, [b'0', b'x' | b'X', ..]);
    let start = if hex { 2 } else { 0 };
    let digit = if hex { u8::is_ascii_hexdigit } else { u8::is_ascii_digit };
    let end = run(bytes, start, digit);
    let octal = !hex && end > 1 && bytes[0] == b'0';
    if end > start && is_integer_suffix(&bytes[end..]) {
        if octal {
            if let Some(&bad) = bytes[..end].iter().find(|&&d| d > b'7') {
                return Err(if end == bytes.len() { OctalDigit(bad) } else { Unknown });
            }
        }
        return Ok(());
    }
    let point = bytes.get(end) == Some(&b'.');
    let last = if point { run(bytes, end + 1, digit) } else { end };
    if end == start && last == end + usize::from(point) {
        let no_hex = match &bytes[start..] {
            [] => true,
            [b'p' | b'P', ..] => false,
            [first, rest @ ..] => first.is_ascii_alphabetic() && rest.iter().all(u8::is_ascii_digit),
        };
        return Err(if hex && no_hex { HexDigits } else { Unknown });
    }
    let clear = !octal && (!point || bytes.get(end + 1).is_some_and(u8::is_ascii_digit));
    let rest = &bytes[last..];
    let exponent = matches!((hex, rest.first()), (true, Some(b'p' | b'P')) | (false, Some(b'e' | b'E')));
    if hex && !exponent {
        return Err(if clear && point && end > start && rest.is_empty() { HexPoint } else { Unknown });
    }
    let suffix = if exponent {
        let at = 1 + usize::from(matches!(rest.get(1), Some(b'+' | b'-')));
        let stop = run(rest, at, u8::is_ascii_digit);
        if stop == at {
            if !clear || stop != rest.len() {
                return Err(Unknown);
            }
            return Err(if hex { HexExponent } else { Exponent });
        }
        &rest[stop..]
    } else {
        rest
    };
    match suffix {
        [] | [b'f' | b'F' | b'l' | b'L'] => Ok(()),
        _ if !hex && clear && builtin_suffix(suffix) => {
            Err(if point || exponent { FloatSuffix } else { IntegerSuffix })
        }
        _ => Err(Unknown),
    }
}

pub(super) fn number(text: &str) -> Result<(), NumberError> {
    let Some((core, suffix)) = text.split_once('_') else { return number_core(text.as_bytes()) };
    if suffix.is_empty() || id_end(suffix.as_bytes(), 0) != suffix.len() {
        return Err(NumberError::Unknown);
    }
    number_core(core.as_bytes()).map_err(|_| NumberError::Unknown)
}

pub(super) fn is_valid_number(text: &str) -> bool {
    number(text).is_ok()
}

pub(super) fn check_number(text: &str) -> Result<(), Cow<'_, str>> {
    let bytes = text.as_bytes();
    if !bytes.contains(&b'\'') {
        return if is_valid_number(text) { Ok(()) } else { Err(Cow::Borrowed(text)) };
    }
    let digit =
        if text.starts_with("0x") || text.starts_with("0X") { u8::is_ascii_hexdigit } else { u8::is_ascii_digit };
    let separated =
        memchr::memchr_iter(b'\'', bytes).all(|i| i > 0 && digit(&bytes[i - 1]) && bytes.get(i + 1).is_some_and(digit));
    if !separated {
        return Err(Cow::Borrowed(text));
    }
    let digits = text.replace('\'', "");
    if is_valid_number(&digits) {
        Ok(())
    } else {
        Err(Cow::Owned(digits))
    }
}

pub(super) fn ppm_validate(token: &PpmToken) -> Result<(), PpError> {
    let text: &str = &token.text;
    if is_number(text) {
        check_number(text).map_err(|number| PpError::Value {
            message: format!("invalid number: {}", prefix(&number, 60)),
            line: Some(token.line),
            fault: Some(Fault::InvalidNumber),
        })?;
    } else if text.len() <= 4 {
        let mut chars = text.chars();
        if let (Some(c), None) = (chars.next(), chars.next()) {
            if !c.is_ascii_alphabetic() && !"_(){}[];:,.?~+-*/%&|^!<>=#".contains(c) {
                return Err(PpError::at(format!("invalid token: {}", repr(text)), token.line));
            }
        }
    }
    Ok(())
}

fn ppm_separator(left: &str, right: &str) -> bool {
    let (Some(first), Some(last)) = (right.chars().next(), left.chars().next_back()) else {
        return false;
    };
    if left == "/" && matches!(first, '/' | '*') {
        return true;
    }
    if left.len() <= 2 && !is_id_byte(left.as_bytes()[0]) {
        let mut joined = [0; 4];
        let mut length = 0;
        for &b in left.as_bytes().iter().chain(right.as_bytes().iter().take(2)) {
            joined[length] = b;
            length += 1;
            if length > left.len() && is_op(&joined[..length]) {
                return true;
            }
        }
    }
    if is_number(left) {
        return is_alnum(first)
            || matches!(first, '_' | '.' | '\'')
            || (matches!(first, '+' | '-') && matches!(last, 'e' | 'E' | 'p' | 'P'));
    }
    if left == "." && is_digit(first) {
        return true;
    }
    if is_alnum(last) || last == '_' {
        // Wider than LITERAL_PREFIXES: an extra space never changes the tokens.
        return is_alnum(first)
            || first == '_'
            || (matches!(first, '"' | '\'')
                && matches!(left, "L" | "u" | "U" | "u8" | "R" | "LR" | "uR" | "UR" | "u8R"));
    }
    matches!(last, '"' | '\'') && first == '_'
}

struct Output {
    text: String,
    chars: usize,
}

impl Output {
    fn push(&mut self, text: &str) {
        self.chars += char_count(text);
        self.text.push_str(text);
    }
}

fn quoted_raw(word: &str) -> Option<String> {
    let head = word.find("R\"")?;
    let opening = head + 2 + word[head + 2..].find('(')?;
    let close = word.rfind('"')?;
    let content = word.get(opening + 1..close.checked_sub(opening - head - 1)?)?;
    Some(format!("{}{}{}", &word[..head], json_string(content), &word[close + 1..]))
}

pub(super) fn ppm_render(
    tokens: &[PpmToken],
    tail: &str,
    mut line: i64,
    last: i64,
    header: bool,
    capacity: usize,
) -> Result<String, PpError> {
    let too_long = |line| PpError::at("macro output size limit exceeded", line);
    let mut out = Output { text: String::with_capacity(capacity), chars: 0 };
    let mut prev: Cow<str> = Cow::Borrowed("");
    let mut dots = 0;
    let end = last - count_newlines(tail);
    for t in tokens {
        if !header {
            ppm_validate(t)?;
        }
        let has = count_newlines(&t.gap);
        let needed = if header { has } else { (t.line - line).max(0) };
        let mut gap: Cow<str> = Cow::Borrowed(&t.gap);
        if has != needed {
            gap = if needed > 0 {
                let after = t.gap.rfind('\n').map_or(0, |at| at + 1);
                Cow::Owned("\n".repeat(needed as usize) + &t.gap[after..])
            } else {
                Cow::Borrowed(" ")
            };
        }
        let mut word: Cow<str> = Cow::Borrowed(&t.text);
        let mut breaks = count_newlines(&word);
        if breaks > 0 && (t.line < line || t.line + breaks > end) {
            if let Some(quoted) = quoted_raw(&word) {
                word = Cow::Owned(quoted);
            }
            breaks = 0;
        }
        if gap.is_empty() && !prev.is_empty() && (ppm_separator(&prev, &word) || (dots == 2 && word.starts_with('.'))) {
            gap = Cow::Borrowed(" ");
        }
        dots = match (&*word == ".", gap.is_empty()) {
            (false, _) => 0,
            (true, false) => 1,
            (true, true) => dots + 1,
        };
        out.push(&gap);
        out.push(&word);
        if out.chars > PPM_OUTPUT_LIMIT {
            return Err(too_long(t.line));
        }
        line += needed + breaks;
        prev = word;
    }
    let missing = end - line;
    if missing < 0 {
        return Err(PpError::at("macro duplicates a multiline literal beyond its source lines", last));
    }
    if out.chars + missing as usize + char_count(tail) > PPM_OUTPUT_LIMIT {
        return Err(too_long(last));
    }
    out.text.extend(std::iter::repeat_n('\n', missing as usize));
    out.text.push_str(tail);
    Ok(out.text)
}

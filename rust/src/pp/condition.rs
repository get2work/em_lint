use super::directive::Fault;
use super::macros::PpMacros;
use super::text::{prefix, repr};
use super::token::{char_width, id_end, is_id, is_id_start, is_ppm_space};
use super::PpError;
use crate::base::{char_count, is_space};

const PPI_MAX_CHARS: usize = 65536;
const PPI_MAX_DEPTH: i64 = 2048;
const PPI_MASK: i128 = (1 << 64) - 1;
const SIGN: i128 = 1 << 63;

type Number = (i128, bool);

pub(super) struct PpiTokens<'a> {
    text: &'a str,
    end: usize,
}

impl<'a> PpiTokens<'a> {
    pub fn new(text: &'a str) -> Self {
        PpiTokens { text, end: 0 }
    }

    pub fn next(&mut self) -> Result<Option<(usize, &'a str)>, PpError> {
        let (text, bytes) = (self.text, self.text.as_bytes());
        while self.end < bytes.len() && is_ppm_space(bytes[self.end]) {
            self.end += 1;
        }
        let start = self.end;
        if start == bytes.len() {
            return Ok(None);
        }
        if let Some((opening, content)) = raw_opening(text, start) {
            let closing = format!("){}\"", &text[opening..content - 1]);
            let stop = text[content..].find(&closing).ok_or_else(|| PpError::new("unterminated raw string in #if"))?;
            self.end = content + stop + closing.len();
            return Ok(Some((start, &text[start..self.end])));
        }
        let rest = &bytes[start..];
        self.end = match rest {
            [b'"' | b'\'', ..] => quoted_end(bytes, start)
                .ok_or_else(|| PpError::new("unterminated character or string literal in #if"))?,
            [b'L', b'"' | b'\'', ..] => quoted_end(bytes, start + 1).unwrap_or(start + 1),
            [b, ..] if is_id_start(*b) => id_end(bytes, start),
            [b, ..] if b.is_ascii_digit() => pp_number_end(bytes, start + 1),
            [b'.', b, ..] if b.is_ascii_digit() => pp_number_end(bytes, start + 2),
            _ => match rest.get(..2) {
                Some(b"&&" | b"||" | b"==" | b"!=" | b"<=" | b">=" | b"<<" | b">>" | b"++" | b"--") => start + 2,
                _ => start + char_width(text, start),
            },
        };
        Ok(Some((start, &text[start..self.end])))
    }
}

fn raw_opening(text: &str, start: usize) -> Option<(usize, usize)> {
    let rest = &text[start..];
    let prefix = ["R\"", "u8R\"", "uR\"", "UR\"", "LR\""].iter().find(|p| rest.starts_with(**p))?;
    let opening = start + prefix.len();
    for (at, c) in text[opening..].char_indices().take(17) {
        match c {
            '(' => return Some((opening, opening + at + 1)),
            '"' | ')' | '\\' => return None,
            _ if is_space(c) => return None,
            _ => {}
        }
    }
    None
}

fn quoted_end(bytes: &[u8], quote: usize) -> Option<usize> {
    let mut at = quote + 1;
    loop {
        match *bytes.get(at)? {
            b if b == bytes[quote] => return Some(at + 1),
            b'\r' | b'\n' => return None,
            b'\\' => at += 2,
            _ => at += 1,
        }
    }
}

fn pp_number_end(bytes: &[u8], mut at: usize) -> usize {
    while let Some(&b) = bytes.get(at) {
        if matches!(b, b'e' | b'E' | b'p' | b'P') && matches!(bytes.get(at + 1), Some(b'+' | b'-')) {
            at += 2;
        } else if b.is_ascii_alphanumeric() || matches!(b, b'_' | b'\'' | b'.') {
            at += 1;
        } else {
            break;
        }
    }
    at
}

fn ppi_defined(text: &str, macros: &PpMacros) -> Result<String, PpError> {
    if !text.contains("defined") {
        return Ok(text.to_string());
    }
    let mut out = String::new();
    let mut start = 0;
    let mut tokens = PpiTokens::new(text);
    while let Some((pos, token)) = tokens.next()? {
        if token != "defined" {
            continue;
        }
        out.push_str(&text[start..pos]);
        let (mut at, mut name) = tokens.next()?.unwrap_or((0, ""));
        let parens = name == "(";
        if parens {
            (at, name) = tokens.next()?.unwrap_or((0, ""));
        }
        if !is_id(name) {
            return Err(PpError::directive(Fault::Defined, "expected a macro name after defined in #if"));
        }
        start = at + name.len();
        if parens {
            match tokens.next()? {
                Some((at, ")")) => start = at + 1,
                _ => return Err(PpError::directive(Fault::Defined, "expected ')' after defined macro name in #if")),
            }
        }
        out.push_str(if macros.defined(name) { " 1 " } else { " 0 " });
    }
    out.push_str(&text[start..]);
    Ok(out)
}

fn separated_run(bytes: &[u8], mut at: usize, digit: fn(&u8) -> bool) -> usize {
    while let Some(b) = bytes.get(at) {
        if digit(b) {
            at += 1;
        } else if *b == b'\'' && bytes.get(at + 1).is_some_and(digit) {
            at += 2;
        } else {
            break;
        }
    }
    at
}

fn split_integer(token: &str) -> Option<(u32, &str, &str)> {
    let bytes = token.as_bytes();
    let (base, start, digit): (u32, usize, fn(&u8) -> bool) = match bytes {
        [b'0', b'x' | b'X', ..] => (16, 2, u8::is_ascii_hexdigit),
        [b'0', b'b' | b'B', ..] => (2, 2, |b| matches!(b, b'0' | b'1')),
        [b'0', ..] => (8, 0, |b| (b'0'..=b'7').contains(b)),
        _ => (10, 0, u8::is_ascii_digit),
    };
    if !bytes.get(start).is_some_and(digit) {
        return None;
    }
    let end = separated_run(bytes, start, digit);
    let suffix = &token[end..];
    let known = matches!(
        suffix,
        "" | "u"
            | "U"
            | "l"
            | "L"
            | "ll"
            | "LL"
            | "ul"
            | "uL"
            | "Ul"
            | "UL"
            | "ull"
            | "uLL"
            | "Ull"
            | "ULL"
            | "lu"
            | "lU"
            | "Lu"
            | "LU"
            | "llu"
            | "llU"
            | "LLu"
            | "LLU"
    );
    known.then(|| (base, &token[start..end], suffix))
}

fn ppi_number(token: &str) -> Result<Number, PpError> {
    let Some((base, digits, suffix)) = split_integer(token) else {
        let shown = prefix(token, 40);
        let hex = token.starts_with("0x") || token.starts_with("0X");
        let exponent = if hex { ['p', 'P'] } else { ['e', 'E'] };
        return Err(PpError::directive(
            Fault::Number { truncated: shown.len() < token.len() },
            if token.contains('.') || token.contains(exponent) {
                format!("floating-point literal not allowed in #if: {}", repr(shown))
            } else {
                format!("invalid integer literal in #if: {}", repr(shown))
            },
        ));
    };
    let digits = digits.replace('\'', "");
    let digits = digits.trim_start_matches('0');
    let value = if digits.is_empty() { Ok(0) } else { u64::from_str_radix(digits, base) };
    let value = value.map_err(|_| PpError::new("integer literal exceeds 64 bits in #if"))?;
    let value = i128::from(value);
    Ok((value, value >= SIGN || suffix.contains(['u', 'U'])))
}

fn ppi_char(token: &str) -> Result<Number, PpError> {
    let wide = token.starts_with('L');
    let body = &token[1 + usize::from(wide)..token.len() - 1];
    let mut chars = body.chars();
    let hex = body.strip_prefix("\\x").filter(|h| !h.is_empty() && h.bytes().all(|b| b.is_ascii_hexdigit()));
    let octal = body.strip_prefix('\\').filter(|digits| digits.len() <= 3);
    let octal = octal.and_then(|digits| u32::from_str_radix(digits, 8).ok());
    let value = match (chars.next(), chars.next(), chars.next()) {
        (Some(c), None, None) if wide || c.is_ascii() => i128::from(u32::from(c)),
        (Some('\\'), Some(c), None) if "abfnrtv0\\'\"?".contains(c) => match c {
            'a' => 7,
            'b' => 8,
            'f' => 12,
            'n' => 10,
            'r' => 13,
            't' => 9,
            'v' => 11,
            '0' => 0,
            _ => i128::from(u32::from(c)),
        },
        _ => match hex.map(|h| h.trim_start_matches('0')) {
            Some("") => 0,
            Some(digits) => u32::from_str_radix(digits, 16).map_or(i128::MAX, i128::from),
            None if octal.is_some() => octal.map_or(0, i128::from),
            None => {
                let message = format!("invalid character constant in #if: {}", repr(prefix(token, 40)));
                return Err(PpError::new(message));
            }
        },
    };
    if value > if wide { 65535 } else { 255 } {
        return Err(PpError::directive(Fault::CharRange, "character constant out of range in #if"));
    }
    Ok((if !wide && value >= 128 { value - 256 } else { value }, false))
}

fn ppi_wrap(value: i128, unsigned: bool) -> Number {
    let value = value & PPI_MASK;
    (if !unsigned && value >= SIGN { value - (1 << 64) } else { value }, unsigned)
}

fn priority(op: &str) -> Option<u8> {
    Some(match op {
        "(" | "?" => 0,
        ":" => 1,
        "||" => 2,
        "&&" => 3,
        "|" => 4,
        "^" => 5,
        "&" => 6,
        "==" | "!=" => 7,
        "<" | "<=" | ">" | ">=" => 8,
        "<<" | ">>" => 9,
        "+" | "-" => 10,
        "*" | "/" | "%" => 11,
        _ => return None,
    })
}

#[derive(Clone, Copy)]
enum Left {
    None,
    Value(Number),
    Arm(bool, Number),
}

fn ppi_apply(op: &str, left: Left, right: Number, live: bool) -> Result<Number, PpError> {
    let (b, ub) = right;
    let (a, ua) = match left {
        Left::Arm(condition, (a, ua)) => return Ok(ppi_wrap(if condition { a } else { b }, ua || ub)),
        Left::None => {
            return Ok(match op {
                "!" => (i128::from(b == 0), false),
                "-" => ppi_wrap(-b, ub),
                "~" => ppi_wrap(!b, ub),
                _ => ppi_wrap(b, ub),
            })
        }
        Left::Value(value) => value,
    };
    if op == "<<" || op == ">>" {
        if !live {
            return Ok((0, ua));
        }
        let b = b & 63;
        return Ok(ppi_wrap(if op == "<<" { a << b } else { a >> b }, ua));
    }
    let unsigned = ua || ub;
    if !live {
        let truth = matches!(op, "&&" | "||" | "==" | "!=" | "<" | "<=" | ">" | ">=");
        return Ok((0, unsigned && !truth));
    }
    let (a, b) = if unsigned { (a & PPI_MASK, b & PPI_MASK) } else { (a, b) };
    let truth = |value: bool| Ok((i128::from(value), false));
    let value = match op {
        "&&" => return truth(a != 0 && b != 0),
        "||" => return truth(a != 0 || b != 0),
        "==" => return truth(a == b),
        "!=" => return truth(a != b),
        "<" => return truth(a < b),
        "<=" => return truth(a <= b),
        ">" => return truth(a > b),
        ">=" => return truth(a >= b),
        "+" => a + b,
        "-" => a - b,
        "*" => a.wrapping_mul(b),
        "&" => a & b,
        "|" => a | b,
        "^" => a ^ b,
        "/" if b == 0 => return Err(PpError::directive(Fault::Zero, "division by zero in #if")),
        "%" if b == 0 => return Err(PpError::directive(Fault::Zero, "modulo by zero in #if")),
        "/" => a / b,
        "%" => a % b,
        _ => return Err(PpError::new(format!("invalid #if operator: {}", repr(op)))),
    };
    Ok(ppi_wrap(value, unsigned))
}

struct Pending<'a> {
    op: &'a str,
    live: bool,
    left: Left,
}

pub(super) fn pp_condition(
    expr: &str,
    macros: &mut PpMacros,
    splices: &[usize],
    filename: &str,
    line: i64,
    read: &mut Vec<String>,
) -> Result<bool, PpError> {
    if char_count(expr) > PPI_MAX_CHARS {
        return Err(PpError::new(format!("#if expression exceeds {PPI_MAX_CHARS} characters")));
    }
    let resolved = ppi_defined(expr, macros)?;
    let text = if splices.is_empty() || resolved == expr {
        macros.expand(&resolved, filename, line, false, splices)?
    } else {
        let cuts = mapped_splices(&resolved, expr, splices)?;
        macros.expand(&resolved, filename, line, false, &cuts)?
    };
    if char_count(&text) > PPI_MAX_CHARS {
        return Err(PpError::new(format!("expanded #if expression exceeds {PPI_MAX_CHARS} characters")));
    }
    let value = ppi_defined(&text, macros)?;
    for text in [expr, &text] {
        let mut tokens = PpiTokens::new(text);
        while let Some((_, token)) = tokens.next()? {
            if is_id(token) && !matches!(token, "defined" | "true" | "false" | "and" | "or" | "not") {
                read.push(token.to_string());
            }
        }
    }
    evaluate(&value)
}

fn mapped_splices(resolved: &str, expr: &str, splices: &[usize]) -> Result<Vec<usize>, PpError> {
    let lost = || PpError::new("cannot map spliced #if tokens");
    let mut cuts = Vec::with_capacity(splices.len());
    let mut old = PpiTokens::new(expr);
    let mut new = PpiTokens::new(resolved);
    while let Some((pos, _)) = new.next()? {
        let (start, word) = old.next()?.ok_or_else(lost)?;
        while cuts.len() < splices.len() && splices[cuts.len()] <= start {
            cuts.push(pos);
        }
        if word == "defined" && old.next()?.ok_or_else(lost)?.1 == "(" {
            old.next()?.ok_or_else(lost)?;
            old.next()?.ok_or_else(lost)?;
        }
    }
    Ok(cuts)
}

fn evaluate(text: &str) -> Result<bool, PpError> {
    let column = |pos: usize| char_count(&text[..pos]) + 1;
    let mut pending: Vec<Pending> = Vec::new();
    let (mut depth, mut live) = (0i64, true);
    let mut current: Option<Number> = None;
    let mut tokens = PpiTokens::new(text);
    loop {
        let (pos, token) = tokens.next()?.unwrap_or((text.len(), ""));
        let token = match token {
            "and" => "&&",
            "or" => "||",
            "not" => "!",
            _ => token,
        };
        let Some(mut value) = current else {
            current = match token.as_bytes() {
                [] => return Err(PpError::directive(Fault::Expression, "expected operand at end of #if expression")),
                [b'(' | b'+' | b'-' | b'!' | b'~'] => {
                    pending.push(Pending { op: token, live, left: Left::None });
                    depth += 1;
                    None
                }
                [b'\'', ..] | [b'L', b'\'', ..] => Some(ppi_char(token)?),
                [b'0'..=b'9' | b'.', ..] => Some(ppi_number(token)?),
                _ if is_id(token) => Some((i128::from(token == "true"), false)),
                _ => {
                    let short = prefix(token, 40);
                    let shown = repr(short);
                    let reason = format!("expected #if operand, got {shown}");
                    return Err(PpError::directive(
                        Fault::Operand { reason, truncated: short.len() < token.len() },
                        format!("expected #if operand at column {}, got {shown}", column(pos)),
                    ));
                }
            };
            if depth > PPI_MAX_DEPTH {
                return Err(too_deep());
            }
            continue;
        };
        if token == "(" || (priority(token).is_none() && !token.is_empty() && token != ")") {
            let short = prefix(token, 40);
            let shown = repr(short);
            let reason = format!("unexpected token in #if: {shown}");
            return Err(PpError::directive(
                Fault::Unexpected { reason, truncated: short.len() < token.len() },
                format!("unexpected token in #if at column {}: {shown}", column(pos)),
            ));
        }
        let limit = if token == "?" { 2 } else { priority(token).unwrap_or(1) };
        while let Some(top) = pending.last() {
            let binary = !matches!(top.left, Left::None);
            if matches!(top.op, "(" | "?") || (binary && priority(top.op) < Some(limit)) {
                break;
            }
            if !binary || top.op == ":" {
                depth -= 1;
            }
            live = top.live;
            value = ppi_apply(top.op, top.left, value, live)?;
            pending.pop();
        }
        let opener = pending.last().map(|top| top.op);
        match token {
            "" => {
                return match opener {
                    None => Ok(value.0 != 0),
                    Some("(") => Err(PpError::new("missing ')' in #if")),
                    Some(_) => Err(PpError::directive(Fault::Expression, "missing ':' in #if")),
                }
            }
            ")" => {
                if opener != Some("(") {
                    return Err(PpError::new("unexpected ')' in #if"));
                }
                pending.pop();
                depth -= 1;
                current = Some(value);
            }
            ":" => {
                let Some(Pending { op: "?", live: outer, left: Left::Value((condition, _)) }) = pending.pop() else {
                    return Err(PpError::directive(Fault::Expression, "unexpected ':' in #if"));
                };
                pending.push(Pending { op: ":", live: outer, left: Left::Arm(condition != 0, value) });
                live = outer && condition == 0;
                current = None;
            }
            _ => {
                pending.push(Pending { op: token, live, left: Left::Value(value) });
                match token {
                    "?" => {
                        depth += 1;
                        live = live && value.0 != 0;
                    }
                    "&&" => live = live && value.0 != 0,
                    "||" => live = live && value.0 == 0,
                    _ => {}
                }
                current = None;
            }
        }
        if depth > PPI_MAX_DEPTH {
            return Err(too_deep());
        }
    }
}

fn too_deep() -> PpError {
    PpError::new(format!("#if expression nesting exceeds {PPI_MAX_DEPTH} levels"))
}

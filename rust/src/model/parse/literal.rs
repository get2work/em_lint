use super::Parser;
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, Span};
use crate::model::tokens::TokenKind;
use crate::model::types::Number;

fn number(text: &str) -> Option<Literal> {
    let digits: String = text.chars().filter(|&c| c != '\'').collect();
    let lower = digits.to_ascii_lowercase();
    let (radix, body) = match lower.as_bytes() {
        [b'0', b'x', ..] => (16, &lower[2..]),
        [b'0', b'b', ..] => (2, &lower[2..]),
        _ => (10, lower.as_str()),
    };
    if body.contains('_') {
        return None;
    }
    let point = if radix == 16 { body.contains(['.', 'p']) } else { radix == 10 && body.contains(['.', 'e']) };
    if point {
        return float(body, radix == 16);
    }
    let size = body.find(|c: char| !c.is_digit(radix)).unwrap_or(body.len());
    let (body, suffix) = body.split_at(size);
    if suffix == "f" && radix == 10 {
        return Some(Literal::Number(Number::Float32, body.parse().ok().map(narrow)));
    }
    let (unsigned, long) = match suffix {
        "" | "l" => (false, false),
        "ll" => (false, true),
        "u" | "ul" | "lu" => (true, false),
        "ull" | "llu" => (true, true),
        _ => return None,
    };
    let octal = radix == 10 && body.len() > 1 && body.starts_with('0');
    let value = u64::from_str_radix(body, if octal { 8 } else { radix }).ok();
    let small = value.unwrap_or(u64::MAX);
    let bits = radix != 10 || octal;
    let number = if !long && !unsigned && small <= i32::MAX as u64 {
        Number::Int32
    } else if !long && (unsigned || bits) && small <= u32::MAX as u64 {
        Number::Uint32
    } else if !unsigned && small <= i64::MAX as u64 {
        Number::Int64
    } else {
        Number::Uint64
    };
    Some(Literal::Number(number, value.map(|value| Constant::Int(i128::from(value)))))
}

fn float(body: &str, hex: bool) -> Option<Literal> {
    let (body, number) = match body.strip_suffix('f').or_else(|| body.strip_suffix('l')) {
        Some(front) if body.ends_with('f') => (front, Number::Float32),
        Some(front) => (front, Number::Float64),
        None => (body, Number::Float64),
    };
    let value = if hex { hex_float(body)? } else { body.parse().ok()? };
    Some(Literal::Number(number, Some(if number == Number::Float32 { narrow(value) } else { Constant::Float(value) })))
}

/// `0.1f` keeps the value of a `float32` where a `float64` is wanted.
fn narrow(value: f64) -> Constant {
    Constant::Float(f64::from(value as f32))
}

fn hex_float(body: &str) -> Option<f64> {
    let (mantissa, exponent) = body.split_once('p')?;
    let (whole, part) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let mut value = 0.0;
    for c in whole.chars().chain(part.chars()) {
        value = value * 16.0 + f64::from(c.to_digit(16)?);
    }
    let exponent: i32 = exponent.parse().ok()?;
    Some(value * 2f64.powi(exponent.checked_sub(4 * part.len() as i32)?))
}

fn each_unit(body: &str, wide: bool, mut each: impl FnMut(u32)) {
    let mut chars = body.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            if wide {
                c.encode_utf16(&mut [0; 2]).iter().for_each(|&unit| each(u32::from(unit)));
            } else {
                c.encode_utf8(&mut [0; 4]).bytes().for_each(|byte| each(u32::from(byte)));
            }
            continue;
        }
        let Some(escape) = chars.next() else { return };
        let (radix, most, first) = match escape {
            'x' => (16, usize::MAX, 0),
            '0'..='7' => (8, 2, escape as u32 - '0' as u32),
            _ => (0, 0, 0),
        };
        let mut value = first;
        for _ in 0..most {
            let Some(digit) = chars.peek().and_then(|c| c.to_digit(radix)) else { break };
            value = value.wrapping_mul(radix).wrapping_add(digit);
            chars.next();
        }
        each(match escape {
            'x' | '0'..='7' => value,
            'n' => 10,
            't' => 9,
            'r' => 13,
            'a' => 7,
            'b' => 8,
            'f' => 12,
            'v' => 11,
            other => other as u32,
        });
    }
}

fn text(source: &str) -> (bool, u32) {
    let quote = source.find('"').unwrap_or(0);
    let (prefix, body) = source.split_at(quote);
    let wide = prefix.contains('L');
    let mut length = 0;
    if prefix.ends_with('R') {
        let (start, end) = (body.find('(').map_or(0, |i| i + 1), body.rfind(')').unwrap_or(0));
        let body = body.get(start..end).unwrap_or("");
        let count = if wide { body.encode_utf16().count() } else { body.len() };
        return (wide, count as u32);
    }
    let body = body.get(1..body.len().saturating_sub(1)).unwrap_or("");
    if !wide && !body.contains('\\') {
        return (false, body.len() as u32);
    }
    each_unit(body, wide, |_| length += 1);
    (wide, length)
}

fn letter(source: &str) -> Literal {
    let quote = source.find('\'').unwrap_or(0);
    let wide = source[..quote].contains('L');
    let body = source.get(quote + 1..source.len().saturating_sub(1)).unwrap_or("");
    let (mut count, mut value) = (0, 0);
    each_unit(body, wide, |unit| (count, value) = (count + 1, unit));
    let value = if wide { i128::from(value) } else { i128::from(value as u8 as i8) };
    let number = if wide { Number::Wchar } else { Number::Char };
    Literal::Number(number, (count == 1).then_some(Constant::Int(value)))
}

impl Parser<'_> {
    pub(super) fn literal(&mut self) -> ExprId {
        let first = self.token();
        self.at += 1;
        let source = |end: u32| self.program.tokens.source.get(first.at as usize..end as usize).unwrap_or("");
        let mut literal = match first.kind {
            TokenKind::Number => number(source(first.end)),
            TokenKind::Char => Some(letter(source(first.end))),
            _ => {
                let (wide, length) = text(source(first.end));
                Some(Literal::Text { wide, length })
            }
        };
        let mut end = first.end;
        while let (Some(Literal::Text { wide, length }), TokenKind::Text) = (literal, self.token().kind) {
            let next = self.token();
            let source = self.program.tokens.source.get(next.at as usize..next.end as usize).unwrap_or("");
            let (more_wide, more) = text(source);
            literal = Some(Literal::Text { wide: wide || more_wide, length: length + more });
            end = next.end;
            self.at += 1;
        }
        let next = self.token();
        if next.at == end && matches!(next.kind, TokenKind::Name(_)) {
            self.at += 1;
            (literal, end) = (None, next.end);
        }
        self.program.expr(literal.map_or(ExprKind::Opaque, ExprKind::Literal), Span { start: first.at, end })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn int(number: Number, value: i128) -> Option<Literal> {
        Some(Literal::Number(number, Some(Constant::Int(value))))
    }

    #[test]
    fn number_types() {
        assert_eq!(number("1"), int(Number::Int32, 1));
        assert_eq!(number("1L"), int(Number::Int32, 1));
        assert_eq!(number("1LL"), int(Number::Int64, 1));
        assert_eq!(number("1u"), int(Number::Uint32, 1));
        assert_eq!(number("1ull"), int(Number::Uint64, 1));
        assert_eq!(number("3000000000"), int(Number::Int64, 3_000_000_000));
        assert_eq!(number("0xFFFF'FFFF"), int(Number::Uint32, 0xFFFF_FFFF));
        assert_eq!(number("0xFFFFFFFFFFFFFFFF"), int(Number::Uint64, i128::from(u64::MAX)));
        assert_eq!((number("017"), number("0b101")), (int(Number::Int32, 15), int(Number::Int32, 5)));
        assert_eq!(number("1.5f"), Some(Literal::Number(Number::Float32, Some(Constant::Float(1.5)))));
        assert_eq!(number("1e3"), Some(Literal::Number(Number::Float64, Some(Constant::Float(1000.0)))));
        assert_eq!(number("0x1.8p3"), Some(Literal::Number(Number::Float64, Some(Constant::Float(12.0)))));
        assert_eq!(number("99999999999999999999"), Some(Literal::Number(Number::Uint64, None)));
        assert_eq!(
            (number("42_km"), number("1.5_m"), number("0x")),
            (None, None, Some(Literal::Number(Number::Uint64, None)))
        );
    }

    #[test]
    fn text_lengths_and_letters() {
        assert_eq!(text(r#""a\n\x01\0é""#), (false, 6));
        assert_eq!(text(r#"L"é\"""#), (true, 2));
        assert_eq!(text("R\"x(a)\nb)x\""), (false, 4));
        assert_eq!(letter(r"'\n'"), Literal::Number(Number::Char, Some(Constant::Int(10))));
        assert_eq!(letter("L'é'"), Literal::Number(Number::Wchar, Some(Constant::Int(0xE9))));
        assert_eq!(letter("'\\xFF'"), Literal::Number(Number::Char, Some(Constant::Int(-1))));
    }
}

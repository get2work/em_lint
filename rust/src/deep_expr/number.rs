fn digits_end(text: &[u8], mut at: usize, digit: impl Fn(u8) -> bool) -> usize {
    while text.get(at).is_some_and(|&b| digit(b)) {
        at += 1;
    }
    at
}

fn is_hex(b: u8) -> bool {
    matches!(b, b'0'..=b'9' | b'a'..=b'f')
}

pub(super) fn split_integer(token: &str) -> Option<(&str, &str)> {
    let b = token.as_bytes();
    let end = match b {
        [b'0', b'x', d, ..] if is_hex(*d) => digits_end(b, 2, is_hex),
        [b'0', b'b', b'0' | b'1', ..] => digits_end(b, 2, |d| matches!(d, b'0' | b'1')),
        [b'0', ..] => digits_end(b, 1, |d| matches!(d, b'0'..=b'7')),
        [b'1'..=b'9', ..] => digits_end(b, 1, |d| d.is_ascii_digit()),
        _ => return None,
    };
    let (digits, suffix) = token.split_at(end);
    matches!(suffix, "" | "u" | "ul" | "ull" | "l" | "ll" | "lu" | "llu").then_some((digits, suffix))
}

pub fn dexpr_int_match(token: &str) -> bool {
    split_integer(token).is_some()
}

pub fn dexpr_zero_match(token: &str) -> bool {
    let b = token.as_bytes();
    let mut at = match b {
        [b'0', b'x' | b'X' | b'b' | b'B', b'0', ..] => 3,
        [b'0', ..] => 1,
        _ => return false,
    };
    loop {
        at += match &b[at..] {
            [b'\'', b'0', ..] => 2,
            [b'0', ..] => 1,
            suffix => {
                return matches!(
                    suffix,
                    [] | [b'u' | b'U']
                        | [b'u' | b'U', b'l' | b'L']
                        | [b'u' | b'U', b'l' | b'L', b'l' | b'L']
                        | [b'l' | b'L']
                        | [b'l' | b'L', b'u' | b'U']
                        | [b'l' | b'L', b'l' | b'L']
                        | [b'l' | b'L', b'l' | b'L', b'u' | b'U']
                )
            }
        };
    }
}

pub(super) fn integer_value(digits: &str) -> Option<u128> {
    let (radix, digits) = match digits.as_bytes() {
        [b'0', b'x', ..] => (16, &digits[2..]),
        [b'0', b'b', ..] => (2, &digits[2..]),
        [b'0', _, ..] => (8, &digits[1..]),
        _ => (10, digits),
    };
    u128::from_str_radix(digits, radix).ok()
}

pub(super) fn number_type(token: &str) -> Option<&'static str> {
    let mut lower = token.to_ascii_lowercase();
    if lower.contains('\'') {
        let hex = lower.starts_with("0x");
        let digit = |b: Option<&u8>| b.is_some_and(|&b| if hex { is_hex(b) } else { b.is_ascii_digit() });
        let b = lower.as_bytes();
        for (i, _) in lower.match_indices('\'') {
            if i == 0 || !digit(b.get(i - 1)) || !digit(b.get(i + 1)) {
                return None;
            }
        }
        lower.retain(|c| c != '\'');
    }
    if let Some(kind) = float_type(&lower) {
        return kind;
    }
    let (digits, suffix) = split_integer(&lower)?;
    if digits.len() > 66 {
        return None;
    }
    let value = integer_value(digits)?;
    let unsigned = suffix.contains('u');
    // LLP64: a single `l` does not force 64 bits.
    let wraps = unsigned || digits.starts_with('0');
    if !suffix.contains("ll") {
        if !unsigned && value < 1 << 31 {
            return Some("int32");
        }
        if wraps && value < 1 << 32 {
            return Some("uint32");
        }
    }
    if !unsigned && value < 1 << 63 {
        return Some("int64");
    }
    (wraps && value < 1 << 64).then_some("uint64")
}

fn float_type(text: &str) -> Option<Option<&'static str>> {
    let (literal, single) = match text.strip_suffix('f') {
        Some(literal) => (literal, true),
        None => (text, false),
    };
    let b = literal.as_bytes();
    let limit = if single { 2f64.powi(128) - 2f64.powi(103) } else { f64::INFINITY };
    let magnitude = if literal.starts_with("0x") {
        hex_float(b)?
    } else {
        let whole = digits_end(b, 0, |d| d.is_ascii_digit());
        let mut at = whole;
        let point = b.get(at) == Some(&b'.');
        if point {
            at = digits_end(b, at + 1, |d| d.is_ascii_digit());
        }
        if at == usize::from(point) {
            return None;
        }
        let exponent = exponent_end(b, at, b'e');
        if exponent.unwrap_or(at) != b.len() || (!point && exponent.is_none()) {
            return None;
        }
        literal.parse().ok()?
    };
    Some((magnitude < limit).then_some(if single { "float32" } else { "float64" }))
}

fn exponent_end(b: &[u8], at: usize, mark: u8) -> Option<usize> {
    if b.get(at) != Some(&mark) {
        return None;
    }
    let start = at + 1 + usize::from(matches!(b.get(at + 1), Some(b'+' | b'-')));
    let end = digits_end(b, start, |d| d.is_ascii_digit());
    (end > start).then_some(end)
}

fn hex_float(b: &[u8]) -> Option<f64> {
    let whole = digits_end(b, 2, is_hex);
    let mut at = whole;
    if b.get(at) == Some(&b'.') {
        at = digits_end(b, at + 1, is_hex);
    }
    let digits = || b[2..at].iter().filter(|&&d| d != b'.');
    if digits().next().is_none() || exponent_end(b, at, b'p') != Some(b.len()) {
        return None;
    }
    let text = std::str::from_utf8(&b[at + 1..]).ok()?;
    let mut exponent: i64 = match text.parse::<i64>() {
        Ok(exponent) => exponent.clamp(-(1 << 40), 1 << 40),
        Err(_) if text.starts_with('-') => -(1 << 40),
        Err(_) => 1 << 40,
    };
    let fraction = at - whole;
    exponent -= 4 * fraction.saturating_sub(1) as i64;
    let mut mantissa: u64 = 0;
    for &d in digits() {
        let digit = (d as char).to_digit(16).unwrap_or(0) as u64;
        if mantissa >> 58 == 0 {
            mantissa = mantissa << 4 | digit;
        } else {
            // Dropping the digit is safe: at both limits of `float_type` a tie rounds up anyway.
            exponent += 4;
        }
    }
    if mantissa == 0 {
        return Some(0.0);
    }
    let rounded = mantissa as f64;
    let exponent = exponent.clamp(-4096, 4096) as i32;
    let half = exponent.clamp(-1000, 1000);
    let rest = (exponent - half).clamp(-1000, 1000);
    Some(rounded * 2f64.powi(half) * 2f64.powi(rest))
}

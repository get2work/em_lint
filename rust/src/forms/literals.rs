use super::Forms;
use crate::base::{Finding, HashSet, State, Unit};
use crate::names::in_unread_default;

const ESCAPES: &[u8] = b"abfnrtv01234567x?'\"\\";

pub fn rule_literal(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "literal");
    for (&start, &end) in unit.literal_starts.iter().zip(&unit.literal_ends) {
        let in_attribute = unit.text.as_bytes()[start] != b'0';
        if in_attribute || unit.line(unit.line_of(start)).starts_with('#') {
            continue;
        }
        if unit.source_text[..start].ends_with(|c: char| c == '_' || c.is_alphanumeric()) {
            continue;
        }
        if let Some(message) = mistake(&unit.source_text[start..end]) {
            forms.report(start, message);
        }
    }
    let mut words = None;
    for i in 0..forms.tokens.len() {
        if !forms.tokens.is_number(i) {
            continue;
        }
        let suffix = || {
            let message = unknown_suffix(unit, forms.text(i), &mut words)?;
            (!in_unread_default(unit, state, forms.tokens.at(i))).then_some(message)
        };
        if let Some(message) = too_large(forms.text(i)).or_else(suffix) {
            forms.report_token(i, message);
        }
    }
    forms.out
}

/// `3_km` also calls a plain function `_km`, so the name standing alone anywhere is enough.
fn unknown_suffix<'u>(unit: &'u Unit, number: &str, words: &mut Option<HashSet<&'u str>>) -> Option<String> {
    let (digits, _) = number.split_once('_')?;
    let suffix = &number[digits.len()..];
    let is_plain = digits.bytes().all(|c| c.is_ascii_digit() || c == b'.');
    let is_name = suffix[1..].starts_with(|c: char| c.is_ascii_alphabetic());
    let is_split = is_split_number(digits, &suffix[1..]);
    if !(is_plain && is_name || is_split)
        || words.get_or_insert_with(|| words_alone(&unit.source_text)).contains(suffix)
    {
        return None;
    }
    let advice = if is_split { "; write `1'000` to group digits" } else { "" };
    Some(format!("`{suffix}` is no suffix: no `operator\"\"{suffix}` is declared{advice}"))
}

fn is_split_number(digits: &str, more: &str) -> bool {
    let (digits, is_digit): (&str, fn(char) -> bool) = match digits.get(..2) {
        Some("0x" | "0X") => (&digits[2..], |c| c.is_ascii_hexdigit()),
        Some("0b" | "0B") => (&digits[2..], |c| matches!(c, '0' | '1')),
        _ => (digits, |c| c.is_ascii_digit()),
    };
    let is_whole =
        |text: &str, others: &[char]| !text.is_empty() && text.chars().all(|c| is_digit(c) || others.contains(&c));
    is_whole(digits, &['.']) && is_whole(more, &['_', '.'])
}

fn words_alone(text: &str) -> HashSet<&str> {
    let mut words = HashSet::default();
    let mut before = "";
    for part in text.split_inclusive(|c: char| c != '_' && !c.is_alphanumeric()) {
        let word = part.trim_end_matches(|c: char| c != '_' && !c.is_alphanumeric());
        if word.starts_with('_') && !before.ends_with('.') {
            words.insert(word);
        }
        before = part;
    }
    words
}

fn mistake(literal: &str) -> Option<String> {
    let (wide, rest) = match literal.strip_prefix('L') {
        Some(rest) => (true, rest),
        None => (false, literal),
    };
    let is_char = rest.starts_with('\'');
    if !is_char && !rest.starts_with('"') {
        return None;
    }
    let inner = rest.get(1..rest.len() - 1)?;
    if let Some(message) = wrong_escape(inner, wide) {
        return Some(message);
    }
    if !is_char {
        return None;
    }
    if let Some(escaped) = inner.strip_prefix('\\') {
        let short = escaped.starts_with(['a', 'b', 'f', 'n', 'r', 't', 'v', '?', '\'', '"', '\\']);
        let more = short && !wide && escaped.len() > 1;
        return more.then(|| "a character literal holds one character".to_string());
    }
    if inner.contains('\\') {
        return None;
    }
    let mut chars = inner.chars();
    match (chars.next(), chars.next()) {
        (None, _) => Some("a character literal needs a character".to_string()),
        (Some(_), Some(_)) => Some("a character literal holds one character".to_string()),
        (Some(c), None) if !wide && !c.is_ascii() => Some(format!("`{c}` does not fit one `char`; write `L'{c}'`")),
        _ => None,
    }
}

fn wrong_escape(inner: &str, wide: bool) -> Option<String> {
    let mut rest = inner;
    while let Some(at) = memchr::memchr(b'\\', rest.as_bytes()) {
        let escape = &rest[at..];
        let letter = escape[1..].chars().next()?;
        let mut length = 1 + letter.len_utf8();
        match letter {
            'u' | 'U' => return Some(format!("`\\{letter}` is not supported; write the bytes as `\\xHH`")),
            'x' => {
                length += escape[2..].bytes().take_while(u8::is_ascii_hexdigit).count();
                if length == 2 {
                    return Some("`\\x` needs a hexadecimal digit".to_string());
                }
                let (most, target) = if wide { (4, "`wchar`") } else { (2, "byte") };
                if escape[2..length].trim_start_matches('0').len() > most {
                    return Some(format!("`{}` does not fit one {target}", &escape[..length]));
                }
            }
            '0'..='7' => {
                length = 1 + escape[1..].bytes().take(3).take_while(|b| matches!(b, b'0'..=b'7')).count();
                if !wide && u32::from_str_radix(&escape[1..length], 8).is_ok_and(|value| value > 0xFF) {
                    return Some(format!("`{}` does not fit one byte", &escape[..length]));
                }
            }
            ' '..='~' if ESCAPES.contains(&(letter as u8)) => {}
            _ if !letter.is_control() => return Some(format!("unknown escape sequence `\\{letter}`")),
            _ => {}
        }
        rest = &escape[length..];
    }
    None
}

fn too_large(number: &str) -> Option<String> {
    let digits = number.strip_suffix(['f', 'F', 'L', 'l']).unwrap_or(number);
    let is_decimal = digits.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'+' | b'-'));
    if !is_decimal || !digits.contains(['.', 'e', 'E']) {
        return None;
    }
    if number.ends_with(['f', 'F']) {
        let value: f32 = digits.parse().ok()?;
        return value.is_infinite().then(|| format!("`{number}` is too large for a `float32`"));
    }
    let value: f64 = digits.parse().ok()?;
    value.is_infinite().then(|| format!("`{number}` is too large for a number"))
}

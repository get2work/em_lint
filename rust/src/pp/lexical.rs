use super::macros::PpMacros;
use super::token::{is_id, is_number, number, ppm_validate, NumberError, PpmToken};
use crate::base::{has_entry_point, Finding, Unit};

pub(super) fn plain(text: &str) -> bool {
    simple_text(text) && !text.contains('"')
}

pub(super) fn quoted_word(text: &str) -> bool {
    text.strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
}

pub(super) fn simple_text(text: &str) -> bool {
    text.len() <= 16_384
        && text.is_ascii()
        && !text.contains(['\\', '\''])
        && !["//", "/*", "*/", "__", "[["].iter().any(|part| text.contains(part))
}

pub(super) fn column(before: &str) -> usize {
    before.len() + 1 - before.rfind('\n').map_or(0, |n| n + 1)
}

pub(super) enum Part {
    Definition,
    Program,
    Literal(usize),
    Invocation(usize),
}

pub(super) fn closed(tokens: &[PpmToken], macros: &PpMacros, part: Part) -> bool {
    let word = |i: usize| tokens.get(i).map_or("", |t| &*t.text);
    let mut close = Vec::new();
    let mut entry = false;
    for (i, token) in tokens.iter().enumerate() {
        let current = word(i);
        if current.len() > 4096 || macros.defined(current) && !matches!(part, Part::Invocation(at) if i == at) {
            return false;
        }
        if !matches!(part, Part::Literal(at) if i == at) && (current == "_Pragma" || ppm_validate(token).is_err()) {
            return false;
        }
        match current {
            "(" => close.push(")"),
            "[" => close.push("]"),
            "{" => close.push("}"),
            ")" | "]" | "}" if close.pop() != Some(current) => return false,
            "main" if !matches!(part, Part::Definition) => {
                let result = word(i.wrapping_sub(1));
                if entry
                    || !close.is_empty()
                    || !matches!(word(i.wrapping_sub(2)), "" | ";" | "}")
                    || !(matches!(result, "int64" | "void")
                        || matches!(part, Part::Program | Part::Invocation(_)) && result == "int32")
                    || [word(i + 1), word(i + 2), word(i + 3)] != ["(", ")", "{"]
                {
                    return false;
                }
                entry = true;
            }
            _ => {}
        }
        if close.len() > 96 {
            return false;
        }
    }
    close.is_empty() && (matches!(part, Part::Definition) || entry && matches!(word(tokens.len() - 1), ";" | "}"))
}

pub(super) fn program(text: &str, file: &str, tokens: &[PpmToken], macros: &PpMacros, part: Part) -> bool {
    closed(tokens, macros, part) && Unit::new(text, file).is_ok_and(|unit| has_entry_point(&unit))
}

pub(super) fn number_message(word: &str, issue: NumberError) -> Option<String> {
    use NumberError::*;
    Some(match issue {
        BinaryDigits => format!("expected binary digits in `{word}`"),
        HexDigits => format!("expected hexadecimal digits in `{word}`"),
        BinaryDigit(d) => format!("invalid digit `{}` in binary literal `{word}`", char::from(d)),
        OctalDigit(d) => format!("invalid digit `{}` in octal literal `{word}`", char::from(d)),
        HexPoint => format!("hexadecimal floating literal `{word}` needs a binary exponent"),
        HexExponent => format!("hexadecimal floating literal `{word}` has no binary exponent digits"),
        Exponent => format!("floating literal `{word}` has no exponent digits"),
        IntegerSuffix => format!("invalid integer suffix in `{word}`"),
        FloatSuffix => format!("invalid floating suffix in `{word}`"),
        Unknown => return None,
    })
}

pub(super) fn diagnose(text: &str, name: &str, macros: &PpMacros, tokens: &[PpmToken]) -> Option<Finding> {
    if !plain(text) || text.contains('#') {
        return None;
    }
    let word = |i: usize| tokens.get(i).map_or("", |t| &*t.text);
    let mut end = 0;
    for (i, token) in tokens.iter().enumerate() {
        let start = end + token.gap.len();
        let current = word(i);
        end = start + current.len();
        let previous = word(i.wrapping_sub(1));
        let next = word(i + 1);
        let delimited = matches!(next, ";" | "," | ")");
        let message = if matches!(current, "$" | "`") {
            let between = matches!(previous, "{" | "}" | ";") && is_id(next) && !tokens[i + 1].gap.is_empty();
            let before_call = current == "$" && is_id(previous) && next == "(";
            if !(between || before_call || delimited && matches!(previous, "=" | "(" | "{" | ";" | "," | "return")) {
                return None;
            }
            format!("unexpected character: {current}")
        } else if current == "_Pragma" {
            if !delimited || !matches!(previous, "" | "{" | "}" | "(" | "=" | ";" | "," | ">" | "return") {
                return None;
            }
            "`_Pragma` expects a string literal in parentheses".to_owned()
        } else if is_number(current) {
            let Err(issue) = number(current) else { continue };
            if !delimited || !matches!(previous, "=" | "(" | "[" | "{" | ";" | "," | "+" | "-" | "return") {
                return None;
            }
            number_message(current, issue)?
        } else {
            continue;
        };
        if !program(text, name, tokens, macros, Part::Literal(i)) {
            return None;
        }
        let column = column(&text[..start]);
        return Some(Finding::new("literal", name, token.line as usize, format!("{message} (column {column})")));
    }
    None
}

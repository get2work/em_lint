use super::condition::PpiTokens;
use super::lexical::{closed, column, number_message, plain, program, Part};
use super::macros::PpMacros;
use super::token::{count_newlines, is_id, is_number, number, ppm_scan, NumberError, PpmToken, PPM_TOKEN_LIMIT};
use super::PpError;
use crate::base::Finding;

pub(crate) enum Fault {
    Identifier,
    Unmatched,
    AfterElse,
    InvalidNumber,
    CharRange,
    Defined,
    Expression,
    Operand { reason: String, truncated: bool },
    Unexpected { reason: String, truncated: bool },
    Number { truncated: bool },
    Zero,
    Location,
    Range,
    Arguments,
    Paste { truncated: bool },
    Redefinition,
}

fn arm<'a>(head: &'a str, macros: &PpMacros) -> Option<(&'a str, &'a str)> {
    let (body, end) = head[head.find('\n')?..].split_once('#')?;
    if !body.rsplit_once('\n')?.1.trim_matches([' ', '\t']).is_empty() || !plain(body) || !macros.leaves_unchanged(body)
    {
        return None;
    }
    let (tokens, _) = ppm_scan(body, 1, PPM_TOKEN_LIMIT, &[]).ok()?;
    if tokens.last().is_some_and(|t| !matches!(&*t.text, ";" | "}"))
        || tokens.iter().any(|t| &*t.text == "main")
        || !closed(&tokens, macros, Part::Definition)
    {
        return None;
    }
    Some((body, end))
}

fn simple_integer(word: &str) -> bool {
    decimal(word) && (word == "0" || !word.starts_with('0')) && word.parse::<i32>().is_ok()
}

pub(super) fn site(
    raw: &str,
    file: &str,
    line: i64,
    macros: &PpMacros,
    conditional: bool,
    excluded: Option<&str>,
    needs_operand: bool,
) -> Option<(usize, i64)> {
    if raw.len() > 16_384
        || !raw.is_ascii()
        || raw.contains("\\\n")
        || ["//", "/*", "*/", "[["].iter().any(|s| raw.contains(s))
    {
        return None;
    }
    let (before, mut head) = raw.split_once('#')?;
    if !before.trim().is_empty() && !before.trim_end().ends_with([';', '}']) {
        return None;
    }
    let mut current = count_newlines(before) + 1;
    let mut col = column(before);
    if conditional && current < line {
        let mut words = head.split_once('\n')?.0.split_ascii_whitespace();
        if words.next()? != "if" || !simple_integer(words.next()?) || words.next().is_some() {
            return None;
        }
        let (body, next) = arm(head, macros)?;
        head = next;
        current += count_newlines(body);
        col = column(body);
        if current < line && head.split_once('\n')?.0.trim_matches([' ', '\t']) == "else" {
            let (body, next) = arm(head, macros)?;
            head = next;
            current += count_newlines(body);
            col = column(body);
        }
    }
    if current != line {
        return None;
    }
    let (after, extra) = if conditional {
        let (body, end) = arm(head, macros)?;
        let (last, rest) = end.split_at(end.find('\n').unwrap_or(end.len()));
        if last.trim_matches([' ', '\t']) != "endif" {
            return None;
        }
        (rest, count_newlines(body))
    } else {
        match head.find('\n') {
            Some(length) => (&head[length..], 0),
            None if needs_operand => return None,
            None => ("", 0),
        }
    };
    if after.contains('#') {
        return None;
    }
    let code = [before, after].concat();
    if !plain(&code) || !macros.leaves_unchanged(&code) {
        return None;
    }
    let (tokens, _) = ppm_scan(&code, 1, PPM_TOKEN_LIMIT, &[]).ok()?;
    if tokens.iter().any(|t| Some(&*t.text) == excluded) || !program(&code, file, &tokens, macros, Part::Program) {
        return None;
    }
    Some((col, extra))
}

fn decimal(word: &str) -> bool {
    !word.is_empty() && word.bytes().all(|b| b.is_ascii_digit())
}

fn simple_literal(word: &str) -> bool {
    if word.contains('\'') {
        return matches!(word.as_bytes(), [b'\'', b' '..=b'~', b'\'']);
    }
    if word.contains('"') {
        let quoted = word.strip_prefix('L').unwrap_or(word);
        return quoted.starts_with('"') && quoted.ends_with('"');
    }
    true
}

fn expression(arg: &str, tokens: &[PpmToken]) -> bool {
    let mut parsed = PpiTokens::new(arg);
    tokens.iter().all(|t| {
        let word = &*t.text;
        parsed.next().is_ok_and(|at| at.is_some_and(|(_, w)| w == word))
            && (decimal(word) && word.parse::<u64>().is_ok()
                || !is_number(word) && !is_id(word) && !matches!(word, "/" | "%" | "." | "..."))
    }) && matches!(parsed.next(), Ok(None))
}

fn defined(words: &[&str]) -> bool {
    let Some(mut names) = words.strip_prefix(&["defined"]) else { return false };
    if names.len() > 1 && !matches!(names, ["(", .., ")"]) {
        return false;
    }
    while let ["(", inner @ .., ")"] = names {
        names = inner;
    }
    names.iter().all(|w| *w != "defined" && (is_id(w) || decimal(w)))
}

impl Fault {
    pub(super) fn note(&self) -> &'static str {
        match self {
            Self::Operand { truncated: true, .. }
            | Self::Unexpected { truncated: true, .. }
            | Self::Number { truncated: true }
            | Self::Paste { truncated: true } => " (truncated)",
            _ => "",
        }
    }

    fn reason<'a>(&'a self, arg: &str, tokens: &[PpmToken], message: &'a str) -> Option<&'a str> {
        let words: Vec<_> = tokens.iter().map(|t| &*t.text).collect();
        let first = words.first().copied().unwrap_or("");
        match self {
            Self::Identifier if words.iter().all(|w| is_id(w) || decimal(w) || matches!(*w, "(" | ")")) => {
                Some(message)
            }
            Self::Defined if defined(&words) => Some(message),
            Self::Expression if expression(arg, tokens) => Some(message),
            Self::Operand { reason, .. } | Self::Unexpected { reason, .. } if expression(arg, tokens) => Some(reason),
            Self::Number { .. } if words.len() == 1 && is_number(first) => {
                let float = first.contains(['.', 'e', 'E'])
                    && first
                        .split_once('.')
                        .is_none_or(|(_, fraction)| fraction.as_bytes().first().is_some_and(u8::is_ascii_digit))
                    && first.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'.' | b'e' | b'E' | b'-' | b'+'));
                let suffix = first.split_once('_').is_some_and(|(head, tail)| decimal(head) && decimal(tail));
                (float || suffix).then_some(message)
            }
            Self::Zero if matches!(words.as_slice(), [left, "/" | "%", right] if decimal(left) && decimal(right)) => {
                Some(message)
            }
            Self::Range if words.len() == 1 && decimal(first) => Some("line number out of range (1..2147483647)"),
            Self::Location | Self::Range
                if !decimal(first) && (words.len() <= 1 || matches!(words.as_slice(), ["-", n] if decimal(n))) =>
            {
                Some("expected a decimal line number")
            }
            Self::Location if first.parse::<i32>().is_ok_and(|n| n > 0) => {
                Some("expected a quoted filename after the line number")
            }
            _ => None,
        }
    }
}

pub(super) fn diagnose(
    error: &PpError,
    raw: &str,
    file: &str,
    line: i64,
    op: &str,
    arg: &str,
    macros: &PpMacros,
) -> Option<(Finding, i64)> {
    let PpError::Value { fault: Some(fault), message, line: at } = error else { return None };
    if raw.len() > 16_384
        || arg.contains('#')
        || arg.contains("__")
        || raw.contains('\\') && !matches!(fault, Fault::CharRange)
    {
        return None;
    }
    let conditional = matches!(op, "if" | "ifdef" | "ifndef" | "elif" | "else" | "endif");
    let group = conditional && !matches!(fault, Fault::Unmatched);
    let (tokens, _) = ppm_scan(arg, line, 96, &[]).ok()?;
    let integer;
    let reason = match fault {
        Fault::InvalidNumber if op == "if" && *at == Some(line) => {
            let [token] = tokens.as_slice() else { return None };
            if token.line != line || &*token.text != arg || arg.len() > 60 || !is_number(arg) || arg.contains('\'') {
                return None;
            }
            let issue = number(arg).err()?;
            if !matches!(
                issue,
                NumberError::BinaryDigits
                    | NumberError::BinaryDigit(_)
                    | NumberError::HexDigits
                    | NumberError::OctalDigit(_)
                    | NumberError::IntegerSuffix
            ) {
                return None;
            }
            integer = number_message(arg, issue)?;
            integer.as_str()
        }
        Fault::CharRange if op == "if" => {
            let digits = arg.strip_prefix("'\\x")?.strip_suffix('\'')?;
            if digits.len() > 8
                || !digits.bytes().all(|b| b.is_ascii_hexdigit())
                || u32::from_str_radix(digits, 16).ok()? <= 255
            {
                return None;
            }
            message.as_str()
        }
        Fault::Unmatched | Fault::AfterElse => {
            if !(matches!(op, "else" | "endif") && arg.is_empty() || op == "elif" && simple_integer(arg)) {
                return None;
            }
            message.as_str()
        }
        _ => {
            if !macros.leaves_unchanged(arg)
                || !closed(&tokens, macros, Part::Definition)
                || !tokens.iter().all(|t| simple_literal(&t.text))
            {
                return None;
            }
            fault.reason(arg, &tokens, message)?
        }
    };
    let needs_newline = tokens.is_empty() || matches!(fault, Fault::Unmatched);
    let (col, extra) = site(raw, file, line, macros, group, None, needs_newline)?;
    let rule = if conditional { "constant" } else { "declaration" };
    let message = format!("`#{op}`: {reason}{} (column {col})", fault.note());
    Some((Finding::new(rule, file, line as usize, message), extra))
}

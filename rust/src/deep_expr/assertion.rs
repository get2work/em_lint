use std::collections::HashMap;

use super::kinds::{is_prelude_template, is_prelude_type, object, qualify};
use super::number::{integer_value, number_type, split_integer};
use super::parser::Parser;
use super::tokens::ident_len;
use crate::base::{is_printable, is_space, trim_space};
use crate::deep_sem::{Aliases, DValue, Env, Known, NoNames, Ty};

type Constants = HashMap<Ty, i128>;

pub fn deep_static_assert(
    source: &str,
    env: &dyn Env,
    aliases: &dyn Aliases,
    known: Known,
    constants: &Constants,
) -> Option<bool> {
    let mut p = Parser::new(source, env, aliases, Some(known), None)?;
    if p.t.at(0) != "static_assert" || p.t.at(1) != "(" {
        return None;
    }
    let mut end = p.t.end_of(1)?;
    if end + 3 != p.t.tokens.len() {
        return None;
    }
    if p.t.at(end - 2) == "," && p.t.at(end - 1).ends_with('"') {
        end -= 2;
    }
    condition(&mut p, 2, end, constants)
}

fn wrapped(p: &Parser, start: usize, end: usize) -> bool {
    p.t.at(start) == "(" && p.t.end_of(start).is_some_and(|close| close + 1 == end)
}

fn condition(p: &mut Parser, mut start: usize, mut end: usize, constants: &Constants) -> Option<bool> {
    let (mut negate, mut allow_comparison) = (false, true);
    while start < end {
        if wrapped(p, start, end) {
            start += 1;
            end -= 1;
            allow_comparison = true;
        } else if p.t.at(start) == "!" {
            negate = !negate;
            start += 1;
            // `!a == b` is not `!(a == b)`.
            allow_comparison = false;
        } else {
            break;
        }
    }
    if start >= end {
        return None;
    }
    if p.t.at(start) == "std" {
        return Some(negate != same_types(p, start, end)?);
    }
    let mut i = start;
    while allow_comparison && i < end {
        let op = p.t.at(i);
        if matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=") {
            let (a, a_unsigned) = atom(p, start, i, constants)?;
            let (b, b_unsigned) = atom(p, i + 1, end, constants)?;
            if (a < 0 && b_unsigned) || (b < 0 && a_unsigned) {
                return None;
            }
            let holds = match op {
                "==" => a == b,
                "!=" => a != b,
                "<" => a < b,
                ">" => a > b,
                "<=" => a <= b,
                _ => a >= b,
            };
            return Some(negate != holds);
        }
        i = p.t.end_of(i).unwrap_or(i) + 1;
    }
    Some(negate != (atom(p, start, end, constants)?.0 != 0))
}

fn atom(p: &Parser, mut start: usize, mut end: usize, constants: &Constants) -> Option<(i128, bool)> {
    while start < end && wrapped(p, start, end) {
        start += 1;
        end -= 1;
    }
    if start >= end {
        return None;
    }
    let token = p.t.at(start);
    if token == "sizeof" {
        return Some((size_of(p, start, end)?, true));
    }
    let single = end == start + 1;
    if single {
        if matches!(token, "true" | "false") {
            return Some((i128::from(token == "true"), false));
        }
        if ident_len(token) == token.len() {
            let value = *constants.get(token).filter(|value| (-(1 << 63)..1 << 64).contains(*value))?;
            let unsigned = p.env.value(token).is_some_and(|value| value.kind.starts_with("uint"));
            return Some((value, unsigned || value >= 1 << 63));
        }
    }
    let negative = token == "-";
    if negative == single || end != start + 1 + usize::from(negative) {
        return None;
    }
    let token = p.t.at(start + usize::from(negative)).to_ascii_lowercase();
    let (digits, _) = split_integer(&token)?;
    let unsigned = number_type(&token)?.starts_with("uint");
    if negative && unsigned {
        return None;
    }
    let value = i128::try_from(integer_value(digits)?).ok()?;
    Some((if negative { -value } else { value }, unsigned))
}

fn size_of(p: &Parser, start: usize, end: usize) -> Option<i128> {
    if end < start + 4 || !wrapped(p, start + 1, end) {
        return None;
    }
    let token = p.t.at(start + 2);
    if end == start + 4 && token.is_ascii() {
        if let Some(size) = literal_size(token) {
            return Some(size as i128);
        }
    }
    let (kind, pos) = p.type_at(start + 2, 0)?;
    if pos + 1 != end {
        return None;
    }
    let kind = object(&kind).kind;
    if kind.ends_with('*') {
        return Some(8);
    }
    let bits = kind.strip_prefix("float").or_else(|| kind.strip_prefix('u').unwrap_or(&kind).strip_prefix("int"));
    match (kind.as_str(), bits) {
        ("bool" | "char", _) => Some(1),
        ("wchar", _) => Some(2),
        (_, Some("8")) => Some(1),
        (_, Some("16")) => Some(2),
        (_, Some("32")) => Some(4),
        (_, Some("64")) => Some(8),
        _ => None,
    }
}

fn literal_size(token: &str) -> Option<usize> {
    let printable = |text: &str| text.chars().all(is_printable);
    if token.starts_with('"') && printable(token) && !token.contains('\\') {
        return Some(token.len() - 1);
    }
    let (delimiter, rest) = token.strip_prefix("R\"")?.split_once('(')?;
    let content = rest.strip_suffix('"')?.strip_suffix(delimiter)?.strip_suffix(')')?;
    let plain = delimiter.len() <= 16 && !delimiter.contains(|c| is_space(c) || matches!(c, ')' | '\\' | '"'));
    (plain && printable(delimiter)).then_some(content.len() + 1)
}

fn same_types(p: &mut Parser, start: usize, end: usize) -> Option<bool> {
    let head = ["std", "::", "is_same_v", "<", "decltype", "("];
    if !p.t.tokens[start..].starts_with(&head) || p.t.at(end - 1) != ">" {
        return None;
    }
    let close = p.t.end_of(start + 5)?;
    if p.t.at(close + 1) != "," {
        return None;
    }
    let (target, pos) = p.type_at(close + 2, 0)?;
    if pos + 1 != end || target == "auto" {
        return None;
    }
    p.i = start + 6;
    let items = &p.t.tokens[p.i..close];
    if items.iter().any(|&token| {
        matches!(token, "&&" | "?" | "." | "->" | "{")
            || p.aliases.alias(token).is_some_and(|kind| kind.ends_with("&&"))
    }) {
        return None;
    }
    if items.first() != Some(&"sizeof") && items.iter().any(|token| token.ends_with('"')) {
        return None;
    }
    let name = items.concat();
    let value = p.expr(0, 0)?;
    if p.i != close || value.kind.is_empty() || value.kind.ends_with(']') {
        return None;
    }
    let mut kind = qualify(value.kind.to_string(), value.konst);
    if let Some(DValue { decl_ref, .. }) = p.env.value(&name) {
        kind.push_str(decl_ref?);
    } else if value.lvalue {
        kind.truncate(kind.trim_end_matches('&').len());
        kind.push('&');
    }
    Some(kind == target)
}

pub fn deep_split(text: &str) -> Option<Vec<&str>> {
    let p = Parser::new(text, &NoNames, &NoNames, None, None)?;
    let t = &p.t;
    let mut args = Vec::new();
    if t.at(0).is_empty() {
        return Some(args);
    }
    let (mut start, mut i, mut middle) = (0, 0, 0);
    while !t.at(i).is_empty() {
        if let Some(end) = t.end_of(i) {
            i = end + 1;
            continue;
        }
        let token = t.at(i);
        if token == "<" && i > 0 && is_plain_name(t.at(i - 1)) {
            let name = t.at(i - 1);
            let standard =
                i >= 3 && t.at(i - 3) == "std" && t.at(i - 2) == "::" && is_prelude_template(&format!("std::{name}"));
            if let Some((types, end)) = p.angles(i, 0) {
                let strong = standard
                    || types.iter().any(|kind| {
                        is_prelude_type(kind) || kind.starts_with("const ") || kind.ends_with(['*', '&', '>'])
                    });
                if strong || matches!(t.at(end), "" | "," | "::" | "{") {
                    i = end;
                    continue;
                }
                if types.len() > 1 && matches!(t.at(end), "(" | "*" | "&") {
                    return None;
                }
            } else if standard || (is_prelude_type(t.at(i + 1)) && !matches!(t.at(i + 2), "(" | "{")) {
                return None;
            }
        }
        match token {
            "?" => middle += 1,
            ":" => {
                middle -= 1;
                if middle < 0 {
                    return None;
                }
            }
            "," if middle == 0 => {
                if i == start {
                    return None;
                }
                args.push(trim_space(&text[t.starts[start]..t.starts[i]]));
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    if start == i || middle != 0 {
        return None;
    }
    args.push(trim_space(&text[t.starts[start]..]));
    Some(args)
}

fn is_plain_name(token: &str) -> bool {
    !token.is_empty() && ident_len(token) == token.len()
}

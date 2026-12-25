use std::borrow::Cow;
use std::collections::BTreeSet;

use super::patterns::*;
use crate::base::{
    byte_at, is_space, py_strip, BracketPairs, HashMap, HashSet, Text, BODY_TAIL, CALL_HEAD, IDENT, KEYWORDS,
};
use crate::flow::{matching_bracket, paren_end};

pub const CALLS_NUMERIC: [&str; 13] = [
    "bool", "char", "wchar", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint64", "float32",
    "float64",
];

pub fn is_calls_numeric(name: &str) -> bool {
    CALLS_NUMERIC.contains(&name)
}

pub(super) fn is_calls_string(name: &str) -> bool {
    matches!(name, "string" | "std::string")
}

pub fn calls_literal_int(value: &str) -> bool {
    CALLS_LITERAL_INT.fullmatch(value).is_some()
}

pub fn calls_literal_float(value: &str) -> Option<bool> {
    CALLS_LITERAL_FLOAT.fullmatch(value).map(|m| !m[1].is_empty())
}

pub fn calls_literal_string(value: &str) -> bool {
    CALLS_LITERAL_STRING.fullmatch(value).is_some()
}

pub fn calls_literal_char(value: &str) -> bool {
    CALLS_LITERAL_CHAR.fullmatch(value).is_some()
}

pub fn calls_using_alias(text: &str) -> Option<(&str, &str)> {
    let m = CALLS_USING_ALIAS.match_(text)?;
    m.get(1).zip(m.get(2))
}

pub fn calls_namespace_functions(text: &str) -> BTreeSet<&str> {
    let mut names = BTreeSet::new();
    for m in CALL_HEAD.find_iter(text) {
        let Some(name) = m.get(1).filter(|name| !KEYWORDS.contains(name)) else { continue };
        let tail = BODY_TAIL.match_at(text, paren_end(text, m.end()) + 1);
        if tail.is_some_and(|tail| byte_at(text, tail.end()) == b'{') {
            names.insert(name);
        }
    }
    names
}

pub(super) fn is_name(text: &str) -> bool {
    IDENT.fullmatch(text).is_some()
}

pub(super) fn normal(name: &str) -> Cow<'_, str> {
    fn bare(mut name: &str) -> &str {
        while let Some(rest) = name.strip_prefix("const") {
            name = rest;
        }
        name.trim_end_matches('&')
    }
    if name.contains(is_space) {
        let joined: String = name.chars().filter(|&c| !is_space(c)).collect();
        Cow::Owned(bare(&joined).to_owned())
    } else {
        Cow::Borrowed(bare(name))
    }
}

pub(super) type Aliases<'a> = HashMap<&'a str, String>;

pub(super) fn canonical<'a>(name: &'a str, aliases: &'a Aliases) -> Cow<'a, str> {
    let value = normal(name);
    let Some((&first, target)) = aliases.get_key_value(value.as_ref()) else {
        return value;
    };
    let (mut seen, mut value) = (HashSet::from_iter([first]), target.as_str());
    while let Some(target) = aliases.get(value).filter(|_| seen.insert(value)) {
        value = target;
    }
    Cow::Borrowed(value)
}

pub(super) fn split_args(text: &Text, start: usize, end: usize) -> Option<Vec<(usize, usize)>> {
    let body = &text[start..end];
    if py_strip(body).is_empty() {
        return Some(Vec::new());
    }
    if memchr::memchr2(b'<', b'>', body.as_bytes()).is_some() {
        return None;
    }
    let (mut out, mut stack, mut mark) = (Vec::new(), Vec::new(), start);
    let pairs: &BracketPairs = text.index();
    let (skips, mut next) = (pairs.are_around(start, end), 0);
    while let Some(&byte) = body.as_bytes().get(next) {
        let at = next;
        next += 1;
        if skips && matches!(byte, b'(' | b'[' | b'{') {
            next = pairs.get(start + at).map_or(next, |close| close + 1 - start);
            continue;
        }
        match byte {
            b'(' => stack.push(b')'),
            b'[' => stack.push(b']'),
            b'{' => stack.push(b'}'),
            b')' | b']' | b'}' => {
                if stack.pop() != Some(byte) {
                    return None;
                }
            }
            b',' if stack.is_empty() => {
                out.push((mark, start + at));
                mark = start + at + 1;
            }
            _ => {}
        }
    }
    out.push((mark, end));
    stack.is_empty().then_some(out)
}

pub(super) fn strip_parens(value: &str) -> &str {
    let mut value = py_strip(value);
    while value.starts_with('(')
        && value.ends_with(')')
        && matching_bracket(value, 0, b'(', b')', value.len()) == value.len() - 1
    {
        value = py_strip(&value[1..value.len() - 1]);
    }
    value
}

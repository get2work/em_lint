use std::panic::resume_unwind;

use crate::base::{
    byte_at, char_count, is_decimal, slice, split_space, split_statements, trim_space, trim_space_end,
    trim_space_start, word_end, HashMap, LintError, Unit, DECL, DELEGATE_DECL, FUNCTION_MODIFIERS, FUNC_DEF, KEYWORDS,
    TUPLE_DECL, TYPE_DECL, USING_DECL,
};
use crate::flow::{first_word, paren_end};
use crate::members::pointer_field;
use crate::syntax::scan::{before_word, ident_end, is_ident};
use crate::syntax::NOT_A_VARIABLE;

use super::types::{signature_types, skip_spaces};

const NAMESPACE_DEPTH_MAX: usize = 991;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Func,
    Proto,
    Const,
    Var,
    Type,
    Alias,
    Delegate,
}

pub type Declaration<'t> = (&'t str, Kind, Option<Vec<String>>);

pub fn declaration_kind(head: &str) -> Option<Declaration<'_>> {
    let first = head.bytes().next()?;
    for (pattern, kind) in [(&TYPE_DECL, Kind::Type), (&USING_DECL, Kind::Alias), (&DELEGATE_DECL, Kind::Delegate)] {
        if !matches!(first, b's' | b'c' | b'e' | b'u' | b'd') {
            break;
        }
        if let Some(m) = pattern.match_(head) {
            let next = first_word(trim_space_start(&head[m.end()..]));
            if kind == Kind::Type && !matches!(next, "" | "final") {
                break;
            }
            return Some((m.get(1)?, kind, None));
        }
    }
    if let Some(name) = interface_name(head) {
        return Some((name, Kind::Type, None));
    }
    let open = head.find('(');
    if let Some(m) = (first == b'(').then(|| TUPLE_DECL.match_(head)).flatten() {
        let close = paren_end(head, m.end());
        let kind = if trailing_return(slice(head, close + 1, head.len())).is_none() { Kind::Func } else { Kind::Proto };
        return Some((m.get(1)?, kind, Some(signature_types(slice(head, m.end(), close)))));
    }
    if let Some(((start, end), _)) = open.and_then(|_| pointer_field(head)) {
        return Some((&head[start..end], Kind::Var, None));
    }
    let found = DECL.match_(head)?;
    let name = found.get(1)?;
    if head[..found.span(1)?.0].trim_end().ends_with("::") {
        return None;
    }
    if KEYWORDS.contains(name) {
        return None;
    }
    if let Some(open) = open.filter(|_| FUNC_DEF.match_(head).is_some()) {
        let close = paren_end(head, open + 1);
        let types = |head| Some(signature_types(slice(head, open + 1, close)));
        if head.get(close..).is_some_and(|rest| rest.contains('{')) {
            return Some((name, Kind::Func, types(head)));
        }
        if trailing_return(slice(head, close + 1, head.len())).is_some() {
            return Some((name, Kind::Proto, types(head)));
        }
    }
    Some((name, if head.starts_with("const") { Kind::Const } else { Kind::Var }, None))
}

fn interface_name(head: &str) -> Option<&str> {
    let at = head.strip_prefix("interface").map(|_| skip_spaces(head, 9)).filter(|&at| at > 9)?;
    let end = ident_end(head, at)?;
    let after = byte_at(head, skip_spaces(head, end));
    (matches!(after, b'{' | b':' | 0) || head[end..].trim_start().starts_with("final")).then(|| &head[at..end])
}

fn trailing_return(tail: &str) -> Option<&str> {
    let mut tail = trim_space_start(tail);
    if tail.starts_with("noexcept") && !before_word(tail, 8) {
        let open = skip_spaces(tail, 8);
        let end = if byte_at(tail, open) == b'(' { paren_end(tail, open + 1) + 1 } else { open };
        tail = slice(tail, end, tail.len());
    }
    match trim_space(tail) {
        "" => Some(""),
        tail => tail.strip_prefix("->").map(trim_space),
    }
}

pub fn function_head<'t>(head: &'t str, name: &str) -> (Option<String>, &'t str) {
    let at = match TUPLE_DECL.match_(head) {
        Some(m) => m.end(),
        None => match head.find('(') {
            Some(open) => open + 1,
            None => return (None, ""),
        },
    };
    let close = paren_end(head, at);
    let body = memchr::memchr(b'{', &head.as_bytes()[at..]).map_or(head.len(), |i| at + i);
    let returns = trailing_return(slice(head, close + 1, body)).map(|returns| {
        if !returns.is_empty() {
            return returns.to_string();
        }
        let named = trim_space_end(&head[..at - 1]);
        let written = named.char_indices().rev().nth(char_count(name).max(1) - 1).map_or("", |(i, _)| &named[..i]);
        let words: Vec<&str> =
            split_space(written).filter(|word| !FUNCTION_MODIFIERS.contains(word) && *word != "extern").collect();
        words.join(" ")
    });
    (returns, slice(head, at, close))
}

pub fn constructor_arg(arg: &str) -> bool {
    let arg = trim_space_start(arg);
    let mut chars = arg.chars();
    match chars.next() {
        Some('-' | '+' | '!' | '~' | '&' | '"' | '\'') => true,
        Some('.') => chars.next().is_some_and(is_decimal),
        Some(c) if is_decimal(c) => true,
        _ => ["true", "false", "nullptr"].iter().any(|word| arg.starts_with(word) && !before_word(arg, word.len())),
    }
}

pub fn uninitialized_variable(head: &str) -> Option<&str> {
    let end = trim_space_end(head);
    if end.ends_with(['}', ')']) {
        return None;
    }
    let ended = format!("{head};");
    let name = match DECL.match_(&ended).filter(|m| m.end() == head.len()).and_then(|m| m.span(1)) {
        Some((start, end)) => &head[start..end],
        None => callable_variable(head)?,
    };
    (!NOT_A_VARIABLE.contains(first_word(head)) && !KEYWORDS.contains(name)).then_some(name)
}

fn callable_variable(head: &str) -> Option<&str> {
    let (open, close) = (head.find('<')?, head.rfind('>')?);
    let name = trim_space_start(&head[close + 1..]);
    let plain = open < close && !head[open + 1..close].contains([';', '{', '}', '=']);
    (plain && qualified_end(head, 0) == Some(open) && is_ident(name)).then_some(name)
}

fn qualified_end(text: &str, at: usize) -> Option<usize> {
    let mut end = ident_end(text, at)?;
    while byte_at(text, end) == b':' {
        end = word_end(text, end + 1);
    }
    Some(end)
}

fn namespace_body(head: &str) -> Option<(&str, usize)> {
    let space = head.strip_prefix("namespace").map(|_| 9)?;
    let name = skip_spaces(head, space);
    let end = qualified_end(head, name).filter(|_| name > space)?;
    let open = skip_spaces(head, end);
    (byte_at(head, open) == b'{').then(|| (&head[name..end], open + 1))
}

pub fn is_namespace(head: &str) -> bool {
    let named = |text: &str| text.starts_with("namespace") && !before_word(text, 9);
    named(head) || head.strip_prefix("inline").is_some_and(|rest| named(trim_space_start(rest)) && !named(rest))
}

pub fn defined_type(head: &str) -> Option<&str> {
    let named = |at: usize| {
        let name = skip_spaces(head, at);
        let end = ident_end(head, name).filter(|_| name > at)?;
        let stop = head[end..].find([';', '{', '}', '(', ')', '='])?;
        (byte_at(head, end + stop) == b'{').then(|| &head[name..end])
    };
    if let Some(word) = ["struct", "class"].iter().find(|word| head.starts_with(**word)) {
        return named(word.len());
    }
    head.strip_prefix("enum")?;
    let second = skip_spaces(head, 4);
    ["class", "struct"]
        .iter()
        .find(|word| second > 4 && head[second..].starts_with(**word))
        .and_then(|word| named(second + word.len()))
        .or_else(|| named(4))
}

pub fn alias_head(head: &str) -> Option<(&str, &str)> {
    let name = head.strip_prefix("using").map(|_| skip_spaces(head, 5)).filter(|&name| name > 5)?;
    let end = ident_end(head, name)?;
    let equals = skip_spaces(head, end);
    (byte_at(head, equals) == b'=').then(|| (&head[name..end], &head[equals + 1..]))
}

type Statements<'t> = Box<dyn Iterator<Item = (usize, &'t str)> + 't>;

#[derive(Clone, Copy, Debug)]
pub struct Statement<'t> {
    pub offset: usize,
    pub head: &'t str,
    pub path: usize,
}

pub fn namespace_statements(unit: &Unit) -> (Vec<Statement<'_>>, Vec<Vec<&str>>) {
    let (mut out, mut paths) = (Vec::new(), vec![Vec::new()]);
    let mut ids: HashMap<Vec<&str>, usize> = HashMap::default();
    ids.insert(Vec::new(), 0);
    let mut open: Vec<(usize, usize, Statements)> = vec![(0, 0, Box::new(unit.statements()))];
    while let Some((base, path, statements)) = open.last_mut() {
        let Some((offset, statement)) = statements.next() else {
            open.pop();
            continue;
        };
        let head = trim_space_start(statement);
        let (start, path) = (*base + offset + statement.len() - head.len(), *path);
        if let Some((name, body)) = namespace_body(head).filter(|_| head.ends_with('}')) {
            let mut inner = paths[path].clone();
            inner.extend(name.split("::"));
            let id = *ids.entry(inner).or_insert_with_key(|inner| {
                paths.push(inner.clone());
                paths.len() - 1
            });
            if open.len() > NAMESPACE_DEPTH_MAX {
                resume_unwind(Box::new(LintError::Recursion));
            }
            open.push((start + body, id, Box::new(split_statements(&head[body..head.len() - 1]))));
        } else if !head.is_empty() && !head.starts_with('#') {
            out.push(Statement { offset: start, head, path });
        }
    }
    (out, paths)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kind(head: &str) -> Option<(&str, Kind)> {
        declaration_kind(head).map(|(name, kind, _)| (name, kind))
    }

    #[test]
    fn kinds() {
        assert_eq!(kind("struct A {}"), Some(("A", Kind::Type)));
        assert_eq!(kind("using a = int32"), Some(("a", Kind::Alias)));
        assert_eq!(kind("delegate void cb(int32)"), Some(("cb", Kind::Delegate)));
        assert_eq!(kind("(int32, bool) two() { }"), Some(("two", Kind::Func)));
        assert_eq!(kind("(int32, bool) two()"), Some(("two", Kind::Proto)));
        assert_eq!(kind("int32 (*cb)(int32)"), Some(("cb", Kind::Var)));
        assert_eq!(kind("const int32 A = 1"), Some(("A", Kind::Const)));
        assert_eq!(kind("int32 f() noexcept(true) -> int64"), Some(("f", Kind::Proto)));
        assert_eq!(kind("return 1"), None);
    }

    #[test]
    fn returns_and_parameters() {
        assert_eq!(function_head("extern const w_t* f(int32 a)", "f"), (Some("const w_t*".into()), "int32 a"));
        assert_eq!(function_head("auto f() -> int64 { }", "f"), (Some("int64".into()), ""));
        assert_eq!(function_head("int32 f() x", "f"), (None, ""));
    }

    #[test]
    fn variables() {
        assert_eq!(uninitialized_variable("std::vector<int32> items "), Some("items"));
        assert_eq!(uninitialized_variable("function<void()> cb"), Some("cb"));
        assert_eq!(uninitialized_variable("return x"), None);
        assert_eq!(uninitialized_variable("int32 a = 1"), None);
    }

    #[test]
    fn small_heads() {
        assert_eq!(defined_type("enum class {"), Some("class"));
        assert_eq!(defined_type("enum classy : int8 {"), Some("classy"));
        assert_eq!(defined_type("struct A f() {"), None);
        assert_eq!(namespace_body("namespace a::b {}"), Some(("a::b", 16)));
        assert!(is_namespace("inline namespace x") && !is_namespace("inlinenamespace"));
        assert!(constructor_arg(" .5") && constructor_arg("true") && !constructor_arg("true_t x"));
    }

    #[test]
    fn nested_namespaces() {
        let unit = Unit::new("int32 a; namespace x::y { int32 b; } namespace x::y { int32 c; }", "x.em").unwrap();
        let (statements, paths) = namespace_statements(&unit);
        let found: Vec<_> = statements.iter().map(|one| (one.offset, one.head, paths[one.path].join("."))).collect();
        assert_eq!(found, [(0, "int32 a", "".into()), (26, "int32 b", "x.y".into()), (54, "int32 c", "x.y".into())]);
    }
}

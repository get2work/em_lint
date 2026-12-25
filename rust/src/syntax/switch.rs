use memchr::memmem;

use crate::base::{
    byte_at, char_at, further_names, is_word_char, slice, word_end, Finding, HashSet, State, Unit, PARAM_DECL,
};
use crate::flow::skip_space;

use super::scan::{after_word, before_word, ident_end, is_ident, space_start, word_offsets, Closers};

const BINDING_WORDS: [&str; 7] = ["const", "constexpr", "using", "struct", "class", "enum", "typedef"];

pub fn discarded_possible(statement: &str) -> bool {
    let body = statement.find('{').unwrap_or(statement.len());
    if word_offsets(statement, "auto", 0, body).next().is_some()
        || word_offsets(statement, "template", 0, statement.len()).next().is_some()
    {
        return true;
    }
    let follows_list = |end: usize| matches!(statement[..end].bytes().next_back(), Some(b'(' | b','));
    let auto_parameter = |at: usize| {
        let before = space_start(statement, at);
        !before_word(statement, at + 4)
            && (follows_list(before)
                || (before < at
                    && statement[..before]
                        .strip_suffix("const")
                        .is_some_and(|rest| follows_list(space_start(statement, rest.len())))))
    };
    let if_constexpr = |at: usize| {
        let before = space_start(statement, at);
        before < at
            && !before_word(statement, at + 9)
            && statement[..before].strip_suffix("if").is_some_and(|rest| !after_word(statement, rest.len()))
    };
    memmem::find_iter(statement.as_bytes(), "auto").any(auto_parameter)
        || memmem::find_iter(statement.as_bytes(), "constexpr").any(if_constexpr)
}

#[derive(Default)]
struct Bindings<'t> {
    open: Vec<usize>,
    names: HashSet<&'t str>,
}

impl<'t> Bindings<'t> {
    fn rebinds(&mut self, text: &'t str, stop: usize, name: &str) -> bool {
        let Bindings { open, names } = self;
        let mut found = false;
        open.retain(|&at| {
            let Some(decl) = PARAM_DECL.match_in(text, at, stop) else {
                return !ends_before(text, at, stop);
            };
            let bound = decl.name("name").into_iter().chain(further_names(text, decl.end()));
            if ends_before(text, at, stop) {
                names.extend(bound);
                return false;
            }
            found = found || bound.into_iter().any(|other| other == name);
            true
        });
        found || names.contains(name)
    }
}

// PARAM_DECL reads past none of these, so a later `stop` cannot change what it finds.
fn ends_before(text: &str, at: usize, stop: usize) -> bool {
    text[at..stop].contains([';', '{', '}', '(', ')'])
}

fn body_starts(unit: &Unit) -> Vec<usize> {
    let text: &str = &unit.text;
    if memmem::find(text.as_bytes(), b"switch").is_none() {
        return Vec::new();
    }
    let mut closers = Closers::new(text, b'(', b')');
    let mut starts = Vec::new();
    for (offset, statement) in unit.statements() {
        if !statement.contains("switch") || discarded_possible(statement) {
            continue;
        }
        let end = offset + statement.len();
        for at in word_offsets(text, "switch", offset, end) {
            let open = skip_space(text, at + 6, end);
            if open < end && byte_at(text, open) == b'(' {
                starts.push(skip_space(text, closers.get(open) + 1, text.len()));
            }
        }
    }
    starts.sort_unstable();
    starts.dedup();
    starts
}

fn case_value(text: &str, at: usize) -> Option<(usize, usize)> {
    let start = skip_space(text, at, text.len());
    let digits =
        if matches!(byte_at(text, start), b'+' | b'-') { skip_space(text, start + 1, text.len()) } else { start };
    if byte_at(text, digits).is_ascii_digit() {
        let end = text[digits..].find(|c| !(is_word_char(c) || c == '\'')).map_or(text.len(), |size| digits + size);
        return Some((start, end));
    }
    let mut end = ident_end(text, start)?;
    while text[end..].starts_with("::") && before_word(text, end + 2) {
        end = word_end(text, end + 2);
    }
    Some((start, end))
}

fn label_end(text: &str, at: usize) -> Option<usize> {
    let colon = skip_space(text, at, text.len());
    (byte_at(text, colon) == b':' && byte_at(text, colon + 1) != b':').then_some(colon + 1)
}

#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
fn is_generic(unit: &Unit, at: usize) -> bool {
    crate::base::tokens::Facts::of(unit).in_generic_lambda(at)
}

#[cfg(not(all(feature = "model", feature = "names", feature = "decl")))]
fn is_generic(_: &Unit, _: usize) -> bool {
    false
}

fn duplicate_labels(unit: &Unit, open: usize) -> Vec<Finding> {
    let text: &str = &unit.text;
    let (mut at, mut depth) = (open, 0usize);
    let (mut seen, mut bindings, mut out) = (HashSet::default(), Bindings::default(), Vec::new());
    while let Some(c) = char_at(text, at) {
        if !is_word_char(c) {
            match c {
                '{' => depth += 1,
                '}' if depth == 1 => return out,
                '}' => depth -= 1,
                _ => {}
            }
            at += c.len_utf8();
            continue;
        }
        let (start, end) = (at, word_end(text, at));
        at = end;
        let value = match &text[start..end] {
            // The enclosing switch is dropped even when the nested body has no braces.
            "switch" => return Vec::new(),
            "default" => None,
            "case" => match case_value(text, end) {
                Some(value) => Some(value),
                None => continue,
            },
            word => {
                if BINDING_WORDS.contains(&word) {
                    bindings.open.push(start);
                }
                continue;
            }
        };
        let Some(end) = label_end(text, value.map_or(end, |(_, end)| end)) else { continue };
        at = end;
        // Character literals of one length look the same in the masked text.
        let source = value.map_or("", |(from, to)| slice(&unit.source_text, from, to));
        if !seen.insert(source) && !is_generic(unit, start) {
            if let Some((from, to)) = value {
                let name = text[from..to].split("::").next().unwrap_or("");
                if is_ident(name) && bindings.rebinds(text, start, name) {
                    continue;
                }
            }
            let label = if value.is_some() { format!("case {source}") } else { "default".to_string() };
            let (file, line) = unit.at(unit.line_of(start));
            let message = format!("duplicate `{label}` label");
            out.push(Finding::new("switch", file, line, message).with_offsets(vec![start]));
        }
    }
    Vec::new()
}

pub fn rule_switch(unit: &Unit, _state: &State) -> Vec<Finding> {
    let bodies = body_starts(unit).into_iter().filter(|&at| byte_at(&unit.text, at) == b'{');
    bodies.flat_map(|open| duplicate_labels(unit, open)).collect()
}

use std::panic::resume_unwind;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::thread::{scope, Builder};

use super::finding::StripError;
use super::lex::masked;
use super::maps::{HashSet, OrderedMap};
use super::pattern::{Match, Pattern};
use super::patterns::*;
use super::scopes::word_sites;
use super::statements::{declaration_type, further_names_in, statement_declarations, type_heads};
use super::text::{byte_at, char_before, chars_back, slice, trim_space_end, trim_space_start};
use super::unicode::is_word_char;
use super::unit::{Declared, Unit};
use crate::flow::{lambda_definitions, paren_end, split_params};

fn line_pattern(head: &str) -> Option<(&'static Pattern, bool, bool)> {
    match head.as_bytes()[0] {
        b'(' => Some((&TUPLE_DECL, false, true)),
        b's' | b'c' | b'e' => Some((&TYPE_DECL, true, false)),
        b'u' => Some((&USING_DECL, true, false)),
        b'd' => Some((&DELEGATE_DECL, true, true)),
        _ => None,
    }
}

pub fn declared_names(unit: &Unit) -> HashSet<String> {
    let text = &unit.text;
    let (mut names, mut types) = (HashSet::<&str>::default(), HashSet::<&str>::default());
    let mut param_starts = HashSet::<usize>::default();
    for (i, line) in unit.lines().enumerate() {
        let head = trim_space_start(line);
        if head.is_empty() || head.starts_with(['#', '/']) {
            continue;
        }
        if let Some((pattern, is_type, has_params)) = line_pattern(head) {
            if let Some(m) = pattern.match_(line) {
                names.extend(m.get(1));
                if is_type {
                    types.extend(m.get(1));
                }
                if has_params {
                    param_starts.insert(unit.starts[i] + m.end());
                }
            }
        }
    }
    for word in word_sites(text, |word| word == "template", 0) {
        if let Some(template) = TEMPLATE_HEAD.match_(&text[word.start..]) {
            for part in split_params(template.get(1).unwrap_or(""), true, false) {
                let Some(m) = PARAM_DECL.match_(part) else { continue };
                names.extend(m.name("name"));
                if matches!(&m["type"], "class" | "typename") {
                    types.extend(m.name("name"));
                }
            }
        }
    }
    for head in type_heads(text) {
        let name = slice(text, head.name.0, head.name.1);
        names.insert(name);
        types.insert(name);
        if head.is_delegate {
            param_starts.insert(head.end);
        }
    }
    for m in statement_declarations(text) {
        if !declaration_type(&m, |name| types.contains(name)) {
            continue;
        }
        names.extend(m.name("name"));
        match byte_at(text, m.end()) {
            b'(' => {
                param_starts.insert(m.end() + 1);
            }
            b';' => {}
            _ => names.extend(further_names_in(text, m.end(), text.len())),
        }
    }
    for m in INLINE_TUPLE_DECL.find_iter(text) {
        if BEFORE_TUPLE_DECL.search_in(text, chars_back(text, m.start(), 256), m.start()).is_none() {
            continue;
        }
        if matches!(byte_at(text, body_tail(text, paren_end(text, m.end()) + 1)), b'{' | b';') {
            names.extend(m.get(1));
            param_starts.insert(m.end());
        }
    }
    for m in LOOP_OR_CATCH.find_iter(text) {
        let Some(d) = PARAM_DECL.match_at(text, m.end()) else {
            continue;
        };
        if declaration_type(&d, |name| types.contains(name)) {
            names.extend(d.name("name"));
            if !matches!(byte_at(text, d.end()), b':' | b')') {
                names.extend(further_names_in(text, d.end(), text.len()));
            }
        }
    }
    for lambda in lambda_definitions(text, 0, text.len()) {
        names.extend(lambda.declarations().iter().map(|decl| slice(text, decl.name.0, decl.name.1)));
    }
    for start in param_starts {
        let end = paren_end(text, start);
        if end == text.len() {
            continue;
        }
        let after = body_tail(text, end + 1);
        let tail = byte_at(text, after);
        if tail == b',' {
            names.extend(further_names_in(text, after, text.len()));
        }
        for part in split_params(slice(text, start, end), true, false) {
            if let Some(m) = PARAM_DECL.match_(part) {
                if tail == b'{' || declaration_type(&m, |name| types.contains(name)) {
                    names.extend(m.name("name"));
                }
            }
        }
    }
    for m in ENUM_BODY.find_iter(text).chain(BINDING.find_iter(text)) {
        names.extend(IDENT.find_iter(m.get(1).unwrap_or("")).map(|name| name.as_str()));
    }
    for m in FUNCTION_POINTER.find_iter(text) {
        let before = trim_space_end(&text[chars_back(text, m.start(), 32)..m.start()]);
        if char_before(before, before.len()).is_some_and(|c| c == '>' || is_word_char(c)) {
            names.extend(m.get(1));
        }
    }
    names.extend(USING_NAME.find_iter(text).filter_map(|m| m.get(1)));
    names.into_iter().filter(|name| !KEYWORDS.contains(name)).map(String::from).collect()
}

const STACK: usize = 512 << 20;
/// From this size on the threads save more time than their start takes.
const SMALL: usize = 2000;

pub fn declarations(unit: &Unit) -> (HashSet<String>, OrderedMap<String, Vec<Declared>>) {
    if unit.text.len() < SMALL {
        return (declared_names(unit), file_scope(unit));
    }
    scope(|scope| {
        // Whoever asks for the facts later meets a panic in them again.
        #[cfg(all(feature = "model", feature = "names", feature = "decl"))]
        let _ = Builder::new().stack_size(STACK).spawn_scoped(scope, || {
            let _ = catch_unwind(AssertUnwindSafe(|| {
                super::tokens::Facts::of(unit);
            }));
        });
        let names = Builder::new().stack_size(STACK).spawn_scoped(scope, || declared_names(unit));
        drop(statement_declarations(&unit.text));
        let table = file_scope(unit);
        let names = match names {
            Ok(thread) => thread.join().unwrap_or_else(|payload| resume_unwind(payload)),
            Err(_) => declared_names(unit),
        };
        (names, table)
    })
}

pub(super) fn body_tail(text: &str, at: usize) -> usize {
    BODY_TAIL.match_at(text, at).map_or(at, |m| m.end())
}

pub fn file_scope(unit: &Unit) -> OrderedMap<String, Vec<Declared>> {
    let mut table: OrderedMap<String, Vec<Declared>> = OrderedMap::new();
    let mut met = HashSet::default();
    for (offset, text) in unit.statements() {
        let head = trim_space_start(text);
        if head.is_empty() || head.starts_with('#') {
            continue;
        }
        let line = unit.line_of(offset + text.len() - head.len());
        let (file, at) = unit.at(line);
        let mut names = Vec::new();
        let first = line_pattern(head).and_then(|(pattern, _, _)| pattern.match_(head));
        let is_decl = first.is_none();
        if let Some(m) = first.or_else(|| DECL.match_(head)) {
            names.extend(m.get(1).filter(|name| !KEYWORDS.contains(name)));
            if is_decl {
                let end = offset + text.len();
                names.extend(further_names_in(&unit.text, end - head.len() + m.end(), end));
            }
        }
        for name in names {
            if met.insert((unit.file_id(line), at, name)) {
                table.or_default(name.to_string()).push(Declared { file: file.clone(), line: at, offset });
            }
        }
    }
    table
}

pub struct PrototypeHead<'u> {
    pub name_at: usize,
    pub m: Match<'u>,
    pub attributes: String,
}

pub fn prototype_heads(unit: &Unit) -> Vec<PrototypeHead<'_>> {
    let (mut out, mut end) = (Vec::new(), 0);
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        let start = offset + statement.len() - head.len();
        let previous = std::mem::replace(&mut end, offset + statement.len());
        let Some(m) = PROTOTYPE.fullmatch(head) else { continue };
        let name_at = start + m.name_span("name").map_or(0, |(at, _)| at);
        out.push(PrototypeHead { name_at, m, attributes: attribute_text(slice(&unit.source_text, previous, end)) });
    }
    out
}

fn attribute_text(source: &str) -> String {
    if !source.contains("[[") {
        return String::new();
    }
    let lines: Vec<&str> = source.split('\n').filter(|line| !trim_space_start(line).starts_with('#')).collect();
    let source = lines.join("\n");
    match (source.find("[["), source.rfind("]]")) {
        (Some(first), Some(last)) if first < last => source[first..last + 2].to_string(),
        _ => String::new(),
    }
}

pub fn head_is_extern(m: &Match) -> bool {
    let kind = m.name_span("type").map_or(0, |(at, _)| at);
    trim_space_start(slice(m.text(), m.start(), kind)).starts_with("extern")
}

pub fn dll_attribute(attributes: &str) -> Result<bool, StripError> {
    let text = masked(attributes)?;
    let mut depth = 0i64;
    for (i, ch) in text.bytes().enumerate() {
        depth += i64::from(ch == b'(') - i64::from(ch == b')');
        if depth == 0
            && matches!(ch, b'[' | b',')
            && (ch == b',' || i > 0)
            && DLL_ATTRIBUTE.match_at(&text, i - usize::from(ch == b'[')).is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

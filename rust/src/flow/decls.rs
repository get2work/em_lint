use memchr::memchr_iter;

use super::args::param_spans;
use super::lambda::ScopedDecl;
use super::offsets::{call_at, ident_end, matching_bracket, paren_end, skip_space, skip_space_back};
use super::statement::Flow;
use crate::base::{
    char_before, declaration_type, is_word_char, type_heads, typed_names, BracketPairs, Delimiters, HashMap, HashSet,
    Text, TextIndex, KEYWORDS, NEXT_DECL, NOT_A_TYPE, NUMERIC, PARAM_DECL,
};
use crate::syntax::WORD_OPERATORS;

pub fn further_declarations(text: &Text, start: usize) -> Vec<(&str, usize)> {
    let (source, bytes): (&str, &[u8]) = (text, text.as_bytes());
    let mut out = Vec::new();
    let mut pairs: Option<&BracketPairs> = None;
    let mut at = start;
    let mut delimiters = Delimiters::new(source, start);
    while let Some(&b) = bytes.get(at) {
        match b {
            b'(' | b'[' | b'{' => {
                let Some(close) = pairs.get_or_insert_with(|| text.index()).get(at) else {
                    break;
                };
                at = close + 1;
                if b == b'{' && ends_declaration(source, at) {
                    break;
                }
            }
            b';' | b')' | b'}' => break,
            b',' => {
                at += 1;
                if let Some((name, offset)) =
                    NEXT_DECL.match_at(source, at).and_then(|m| Some((m.get(1)?, m.span(1)?.0)))
                {
                    out.push((name, offset));
                }
            }
            b'<' => at = delimiters.arguments_end(at).unwrap_or(at + 1),
            _ => at += 1,
        }
    }
    out
}

fn ends_declaration(text: &str, at: usize) -> bool {
    let next = skip_space(text, at, text.len());
    match text.as_bytes().get(next) {
        None | Some(b'#' | b'}') => true,
        _ => ident_end(text, next, text.len()).is_some_and(|end| !WORD_OPERATORS.contains(&text[next..end])),
    }
}

pub struct SemanticTypes(pub HashSet<String>);

impl SemanticTypes {
    pub fn contains(&self, name: &str) -> bool {
        self.0.contains(name)
    }
}

impl TextIndex for SemanticTypes {
    fn build(text: &Text) -> Self {
        let builtin = ["void", "char", "wchar", "string", "wstring"];
        let mut out: HashSet<String> = NUMERIC.iter().chain(builtin).map(str::to_string).collect();
        out.extend(type_heads(text).iter().map(|head| text[head.name.0..head.name.1].to_string()));
        SemanticTypes(out)
    }
}

pub fn semantic_types(text: &Text) -> &SemanticTypes {
    text.index()
}

pub fn scope_types(text: &str) -> HashMap<&str, Vec<&str>> {
    let mut types: HashMap<&str, Vec<&str>> = HashMap::default();
    for one in typed_names(text) {
        let (kind, name) = (&text[one.kind.0..one.kind.1], &text[one.name.0..one.name.1]);
        if NOT_A_TYPE.contains(kind) || KEYWORDS.contains(name) {
            continue;
        }
        let kinds = types.entry(name).or_default();
        if !kinds.contains(&kind) {
            kinds.push(kind);
        }
    }
    types
}

pub fn parameters_between(text: &str, start: usize, stop: usize) -> Vec<(&str, usize)> {
    param_spans(text, start, stop, true, false)
        .into_iter()
        .filter_map(|(a, b)| {
            let m = PARAM_DECL.match_in(text, a, b)?;
            m.name_span("name").map(|(a, b)| (&text[a..b], a))
        })
        .collect()
}

pub fn parameter_declarations<'t>(text: &'t str, name_at: usize, name: &str) -> Vec<(&'t str, usize)> {
    call_at(text, name_at + name.len())
        .map_or_else(Vec::new, |start| parameters_between(text, start, paren_end(text, start)))
}

pub(crate) struct ControlHead {
    pub(crate) start: usize,
    pub(crate) end: usize,
    loops: bool,
}

struct ControlHeads(Vec<ControlHead>);

impl TextIndex for ControlHeads {
    fn build(text: &Text) -> Self {
        ControlHeads(memchr_iter(b'(', text.as_bytes()).filter_map(|at| control_head(text, at)).collect())
    }
}

fn control_head(text: &str, paren: usize) -> Option<ControlHead> {
    let head = &text[..skip_space_back(text, paren)];
    let keyword = |head: &str, words: &[&str]| {
        let word = words.iter().find(|&&word| head.ends_with(word))?;
        let start = head.len() - word.len();
        (!char_before(head, start).is_some_and(is_word_char)).then_some(start)
    };
    let found = |start, loops| ControlHead { start, end: paren + 1, loops };
    if let Some(start) = keyword(head, &["for", "catch"]) {
        return Some(found(start, true));
    }
    let head = head.strip_suffix("constexpr").map_or(head, |rest| &rest[..skip_space_back(rest, rest.len())]);
    keyword(head, &["if", "switch", "while"]).map(|start| found(start, false))
}

pub(crate) fn control_heads(text: &Text, start: usize, end: usize, loops: bool) -> impl Iterator<Item = &ControlHead> {
    let heads = &text.index::<ControlHeads>().0;
    heads[heads.partition_point(|h| h.start < start)..]
        .iter()
        .take_while(move |h| h.end <= end)
        .filter(move |h| h.loops == loops)
}

pub(crate) fn loop_scope_declarations(
    text: &Text,
    start: usize,
    end: usize,
    types: Option<&SemanticTypes>,
) -> Vec<ScopedDecl> {
    let mut out = Vec::new();
    for head in control_heads(text, start, end, true) {
        let Some(decl) = PARAM_DECL.match_at(text, head.end) else {
            continue;
        };
        if !declaration_type(&decl, |kind| types.is_some_and(|types| types.contains(kind))) {
            continue;
        }
        let close = matching_bracket(text, head.end - 1, b'(', b')', end);
        if close >= end {
            continue;
        }
        let body_end = Flow::new(text).statement(close + 1, end, 0, false).next;
        if body_end <= close {
            continue;
        }
        if let Some(name) = decl.name_span("name") {
            out.push(ScopedDecl { name, opened: head.start, closed: body_end });
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn further() {
        let names = |source: &str, start| {
            let text = Text::new(source);
            further_declarations(&text, start).into_iter().map(|(name, _)| name.to_string()).collect::<Vec<_>>()
        };
        assert_eq!(names("int32 a = f(1, z), *b, c[2] = {1, d}, e; int32 g, h;", 8), ["b", "c", "e"]);
        assert_eq!(names("S a = S{1}, b;", 4), ["b"]);
        assert_eq!(names("S a{1}\nS b, c;", 3), Vec::<String>::new());
        assert_eq!(names("bool a = S{1} and x, b;", 7), ["b"]);
        assert_eq!(names("int32 a = pair<A, B>(1), b;", 8), ["b"]);
        assert_eq!(names("int32 a = (1, b;", 8), Vec::<String>::new());
    }

    #[test]
    fn heads() {
        let text = Text::new("{ for (int32 i : x) f(i); if constexpr (a) { } xif (b) while (c); catch(E e) { } }");
        let starts = |loops| control_heads(&text, 1, text.len(), loops).map(|h| h.start).collect::<Vec<_>>();
        assert_eq!(starts(true), [2, 66]);
        assert_eq!(starts(false), [26, 55]);
        let found = loop_scope_declarations(&text, 1, text.len(), None);
        assert_eq!(found.iter().map(|d| (d.opened, d.closed)).collect::<Vec<_>>(), [(2, 25), (66, 80)]);
    }

    #[test]
    fn types() {
        let text = Text::new("struct A { };\nusing B = A;\nenum class C { };\n  delegate void D(int32);\nint32 e;");
        let types = semantic_types(&text);
        assert!(["A", "B", "C", "D", "int32", "string"].iter().all(|name| types.contains(name)));
        assert!(!types.contains("e"));
        assert_eq!(scope_types("(int32 a, S b) { float32 a; }")["a"], ["int32", "float32"]);
    }
}

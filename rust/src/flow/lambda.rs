use std::ops::Range;

use memchr::{memchr_iter, memmem};

use super::args::param_spans;
use super::decls::parameters_between;
use super::offsets::{matching_bracket, skip_space, skip_space_back, word_here};
use crate::base::{
    is_word_char, opening_paren, word_end, word_start, BracketPairs, HashMap, Text, TextIndex, KEYWORDS,
    LAMBDA_CAPTURE, PARAM_DECL,
};

#[derive(Clone, Debug)]
pub struct Capture {
    pub name: (usize, usize),
    pub init: bool,
}

#[derive(Clone, Debug)]
pub struct LambdaParam {
    pub name: (usize, usize),
    pub kind: (usize, usize),
    pub indirect: Option<(usize, usize)>,
}

#[derive(Clone, Debug)]
pub struct LambdaDefinition {
    pub start: usize,
    pub body: usize,
    pub stop: usize,
    pub types: Vec<(usize, usize)>,
    pub captures: Vec<Capture>,
    pub params: Vec<LambdaParam>,
    pub tail: usize,
    pub generic: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedDecl {
    pub name: (usize, usize),
    pub opened: usize,
    pub closed: usize,
}

impl LambdaDefinition {
    pub fn declarations(&self) -> Vec<ScopedDecl> {
        let scoped = |name, opened| ScopedDecl { name, opened, closed: self.stop + 1 };
        let types = self.types.iter().map(|&name| scoped(name, self.start));
        let captures = self.captures.iter().filter(|c| c.init).map(|c| scoped(c.name, self.body));
        let params = self.params.iter().map(|p| scoped(p.name, self.start));
        types.chain(captures).chain(params).collect()
    }
}

struct LambdaIndex(Vec<LambdaDefinition>);

impl LambdaIndex {
    fn range(&self, start: usize, end: usize) -> Range<usize> {
        let first = self.0.partition_point(|f| f.start < start);
        first..self.0.partition_point(|f| f.start < end).max(first)
    }
}

impl TextIndex for LambdaIndex {
    fn build(text: &Text) -> Self {
        LambdaIndex(memchr_iter(b'[', text.as_bytes()).filter_map(|at| lambda_at(text, at)).collect())
    }
}

pub fn lambda_definitions(text: &Text, start: usize, end: usize) -> Vec<&LambdaDefinition> {
    let index: &LambdaIndex = text.index();
    index.0[index.range(start, end)].iter().filter(|f| f.stop < end).collect()
}

pub fn lambda_ranges(text: &Text, start: usize, end: usize) -> Vec<(usize, usize)> {
    lambda_definitions(text, start, end).into_iter().map(|f| (f.body, f.stop)).collect()
}

fn last_paren(text: &str) -> Option<usize> {
    let mut depth = 0;
    let open = text.bytes().enumerate().rev().find(|&(_, b)| {
        depth += i32::from(b == b')') - i32::from(b == b'(');
        depth == 0
    });
    open.map(|(open, _)| open)
}

fn ends_a_loop_head(text: &str) -> bool {
    last_paren(text).is_some_and(|open| {
        let end = skip_space_back(text, open);
        matches!(&text[word_start(text, end)..end], "for" | "if" | "while" | "constexpr")
    })
}

fn ends_a_cast(text: &str) -> bool {
    let Some(open) = last_paren(text) else { return false };
    let end = skip_space_back(text, open);
    match text[..end].chars().next_back() {
        Some(')') => ends_a_loop_head(&text[..end]),
        Some(c) if is_word_char(c) => BEFORE_LAMBDA.contains(&&text[word_start(text, end)..end]),
        Some(c) => !matches!(c, ']' | '>'),
        None => false,
    }
}

const BEFORE_LAMBDA: [&str; 13] =
    ["return", "else", "do", "throw", "defer", "and", "or", "not", "xor", "bitand", "bitor", "compl", "case"];

fn is_lambda_head(text: &str, at: usize) -> bool {
    let end = text.len();
    let inside = skip_space(text, at + 1, end);
    if text[inside..].starts_with('*') && !word_here(text, skip_space(text, inside + 1, end), "this") {
        return false;
    }
    if !matches!(text.as_bytes().get(inside), Some(b'&' | b'=' | b']' | b'*' | b'_' | b'A'..=b'Z' | b'a'..=b'z')) {
        return false;
    }
    let before = skip_space_back(text, at);
    match text[..before].chars().next_back() {
        Some(')') => ends_a_loop_head(&text[..before]) || ends_a_cast(&text[..before]),
        Some(c) if is_word_char(c) || c == ']' => BEFORE_LAMBDA.contains(&&text[word_start(text, before)..before]),
        _ => true,
    }
}

fn body_after_head(text: &Text, mut at: usize) -> Option<usize> {
    const SPECIFIERS: [&str; 7] = ["mutable", "noexcept", "constexpr", "consteval", "static", "const", "volatile"];
    let (bytes, pairs) = (text.as_bytes(), text.index::<BracketPairs>());
    let (mut is_open, mut takes_operand) = (false, false);
    loop {
        at = skip_space(text, at, text.len());
        let b = *bytes.get(at)?;
        let was_noexcept = std::mem::take(&mut takes_operand);
        match b {
            b'{' => return Some(at),
            b'[' if is_open || bytes.get(at + 1) == Some(&b'[') => at = pairs.get(at)? + 1,
            b'(' if is_open || was_noexcept => at = pairs.get(at)? + 1,
            b'-' if bytes.get(at + 1) == Some(&b'>') => (is_open, at) = (true, at + 2),
            b'<' if is_open => at = matching_bracket(text, at, b'<', b'>', text.len()) + 1,
            b':' | b'*' | b'&' | b'|' | b'!' | b',' if is_open => at += 1,
            _ => {
                let end = word_end(text, at);
                let word = &text[at..end];
                (is_open, takes_operand) = (is_open || word == "requires", word == "noexcept");
                if word.is_empty() || !is_open && !SPECIFIERS.contains(&word) {
                    return None;
                }
                at = end;
            }
        }
    }
}

fn lambda_at(text: &Text, start: usize) -> Option<LambdaDefinition> {
    let (bytes, end) = (text.as_bytes(), text.len());
    if !is_lambda_head(text, start) {
        return None;
    }
    let pairs: &BracketPairs = text.index();
    let cap_end = pairs.get(start)?;
    let mut at = skip_space(text, cap_end + 1, end);
    let mut types = None;
    if bytes.get(at) == Some(&b'<') {
        let close = matching_bracket(text, at, b'<', b'>', end);
        types = (close < end).then_some((at + 1, close));
        at = skip_space(text, close + 1, end);
    }
    let (mut params, mut auto) = (Vec::new(), false);
    if bytes.get(at) == Some(&b'(') {
        let close = pairs.get(at)?;
        auto = memmem::find_iter(&bytes[at..close], "auto").any(|i| word_here(text, at + i, "auto"));
        params = param_spans(text, at + 1, close, true, false)
            .into_iter()
            .filter_map(|(a, b)| {
                let decl = PARAM_DECL.match_in(text, a, b)?;
                let (name, kind) = (decl.name_span("name")?, decl.name_span("type")?);
                Some(LambdaParam { name, kind, indirect: decl.name_span("indirect") })
            })
            .collect();
        at = close + 1;
    }
    let body = body_after_head(text, at)?;
    let stop = pairs.get(body)?;
    let captures = param_spans(text, start + 1, cap_end, false, false)
        .into_iter()
        .filter_map(|(a, b)| {
            let capture = LAMBDA_CAPTURE.match_in(text, a, b)?;
            let found = Capture { name: capture.name_span("name")?, init: capture.name_span("init").is_some() };
            (!KEYWORDS.contains(&capture["name"])).then_some(found)
        })
        .collect();
    let names = types.map_or_else(Vec::new, |(a, b)| {
        parameters_between(text, a, b).into_iter().map(|(name, at)| (at, at + name.len())).collect()
    });
    Some(LambdaDefinition {
        start,
        body,
        stop,
        types: names,
        captures,
        params,
        tail: at,
        generic: types.is_some() || auto,
    })
}

struct LambdaBindings(HashMap<String, Vec<(usize, usize, bool)>>);

impl TextIndex for LambdaBindings {
    fn build(text: &Text) -> Self {
        let mut bindings: HashMap<String, Vec<(usize, usize, bool)>> = HashMap::default();
        let mut bind = |(a, b): (usize, usize), f: &LambdaDefinition, unknown| {
            bindings.entry(text[a..b].to_string()).or_default().push((f.body, f.stop, unknown));
        };
        for f in &text.index::<LambdaIndex>().0 {
            for capture in &f.captures {
                bind(capture.name, f, capture.init);
            }
            for param in &f.params {
                bind(param.name, f, &text[param.kind.0..param.kind.1] == "auto");
            }
        }
        LambdaBindings(bindings)
    }
}

struct Arrows(Vec<(usize, usize, usize)>);

impl TextIndex for Arrows {
    fn build(text: &Text) -> Self {
        let (bytes, pairs) = (text.as_bytes(), text.index::<BracketPairs>());
        let body_end = |mut at: usize| loop {
            match bytes.get(at) {
                None | Some(b',' | b';' | b')' | b']' | b'}') => return at,
                Some(b'(' | b'[' | b'{') => at = pairs.get(at).unwrap_or(bytes.len()) + 1,
                Some(_) => at += 1,
            }
        };
        let arrows = memmem::find_iter(bytes, "=>").filter_map(|at| {
            let close = skip_space_back(text, at).checked_sub(1).filter(|&close| bytes[close] == b')')?;
            Some((opening_paren(text, close)?, close, body_end(at + 2)))
        });
        Arrows(arrows.collect())
    }
}

fn arrow_binds(text: &Text, name: &str, at: usize) -> bool {
    let arrows = &text.index::<Arrows>().0;
    arrows.iter().any(|&(open, close, end)| {
        open < at && at < end && text[open..close].match_indices(name).any(|(k, _)| word_here(text, open + k, name))
    })
}

pub fn lambda_shadows(text: &Text, name: &str, at: usize, receiver: bool) -> bool {
    if arrow_binds(text, name, at) {
        return true;
    }
    text.index::<LambdaBindings>()
        .0
        .get(name)
        .is_some_and(|found| found.iter().any(|&(a, b, unknown)| a < at && at < b && (!receiver || unknown)))
}

pub(crate) fn lambda_scope_declarations(text: &Text, start: usize, end: usize) -> Vec<ScopedDecl> {
    lambda_definitions(text, start, end).iter().flat_map(|f| f.declarations()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn all(source: &str) -> Vec<LambdaDefinition> {
        let text = Text::new(source);
        lambda_definitions(&text, 0, source.len()).into_iter().cloned().collect()
    }

    #[test]
    fn finds_lambdas() {
        let source = "auto f = [&a, b = g[1], c]<typename T, class U>(T x, auto y) mutable -> int32 { return 1; };";
        let found = all(source);
        assert_eq!(found.len(), 1);
        let name = |(a, b): (usize, usize)| &source[a..b];
        assert_eq!(found[0].types.iter().map(|&n| name(n)).collect::<Vec<_>>(), ["T", "U"]);
        assert_eq!(
            found[0].captures.iter().map(|c| (name(c.name), c.init)).collect::<Vec<_>>(),
            [("a", false), ("b", true), ("c", false)]
        );
        assert_eq!(
            found[0].params.iter().map(|p| (name(p.name), name(p.kind))).collect::<Vec<_>>(),
            [("x", "T"), ("y", "auto")]
        );
        assert!(found[0].generic);
        assert_eq!(found[0].declarations().len(), 5);
    }

    #[test]
    fn subscripts_are_not_lambdas() {
        assert!(all("table [i](x) { }").is_empty());
        assert!(all("a[i] { }").is_empty());
        assert_eq!(all("return [i](int32 x) { };").len(), 1);
        assert_eq!(all("return[] { };").len(), 1);
        assert!(all("xreturn[] { };").is_empty());
        assert_eq!(all("a = (int32)[] { return 1; }(); (void)[&]() { }; b and [] { };").len(), 3);
        assert!(all("int32 (&x())[N] { return g; }").is_empty());
        assert!(all("f(a)[i] { }").is_empty());
        assert!(all("[1] { };").is_empty());
        assert!(all("f([&](").is_empty());
        assert!(all("[[a [[a").is_empty());
    }

    #[test]
    fn shadows() {
        let text = Text::new("[f = f()](int32 x) { f(); };");
        assert!(!lambda_shadows(&text, "f", 5, false));
        assert!(lambda_shadows(&text, "f", 21, true));
        assert!(!lambda_shadows(&text, "x", 21, true));
        assert!(lambda_shadows(&text, "x", 21, false));
    }
}

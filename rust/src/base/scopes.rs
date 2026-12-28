use super::brackets::bisect;
use super::maps::HashSet;
use super::nesting::{indexed_openers, partner, Round, Square};
use super::patterns::*;
use super::statements::{word_end, Word};
use super::text::{byte_at, char_at, char_before, chars_back, trim_space, trim_space_end, word_start, Text, TextIndex};
use super::unicode::{is_alnum, is_decimal, is_space, is_word_char};
use super::unit::Unit;
use crate::flow::skip_space;
use crate::patterns;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeKind {
    Namespace,
    Type,
    Enum,
    Block,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BraceScope {
    pub open: usize,
    pub close: usize,
    pub kind: ScopeKind,
    pub name: Option<String>,
    pub parent: Option<usize>,
}

patterns! {
    ENUM_WORD = [r"\benum\b"];
    DIRECTIVE_LINE: M = [r"^#.*$"];
    NAMESPACE_ENDING = [r"\bnamespace(?:\s+[\w:]+)?\s*$"];
    TYPE_ENDING = [r"([A-Za-z_][\w:]*)\s*$"];
}

pub fn brace_scopes(text: &str) -> Vec<BraceScope> {
    let (mut scopes, mut stack, mut last) = (Vec::<BraceScope>::new(), Vec::new(), 0);
    for m in SEPARATOR_BRACE_OR_SEMICOLON.find_iter(text) {
        let i = m.start();
        match m.byte() {
            b'{' => {
                let head = DIRECTIVE_LINE.sub(&text[last..i], |_, _| {});
                let head = trim_space(&head);
                let (mut kind, mut name) = (ScopeKind::Block, None);
                if let Some(ns) = SCOPE_NAMESPACE.search(head) {
                    kind = ScopeKind::Namespace;
                    name = ns.get(2).filter(|_| ns.get(1).is_none()).map(String::from);
                } else if !head.contains(['(', '=']) && SCOPE_TYPE.is_match(head) {
                    kind = if ENUM_WORD.is_match(head) { ScopeKind::Enum } else { ScopeKind::Type };
                }
                scopes.push(BraceScope { open: i, close: text.len(), kind, name, parent: stack.last().copied() });
                stack.push(scopes.len() - 1);
            }
            b'}' => {
                if let Some(k) = stack.pop() {
                    scopes[k].close = i;
                }
            }
            _ => {}
        }
        last = i + 1;
    }
    scopes
}

struct Scopes(Vec<BraceScope>);

impl TextIndex for Scopes {
    fn build(text: &Text) -> Scopes {
        Scopes(brace_scopes(text))
    }
}

pub fn scopes_of(text: &Text) -> &[BraceScope] {
    &text.index::<Scopes>().0
}

pub fn innermost(scopes: &[BraceScope], offset: usize) -> Option<usize> {
    let mut k = bisect(scopes, |scope| scope.open < offset).checked_sub(1);
    while let Some(scope) = k.map(|k| &scopes[k]).filter(|scope| scope.close < offset) {
        k = scope.parent;
    }
    k
}

pub fn word_sites<'t>(text: &'t str, names: impl Fn(&str) -> bool, start: usize) -> impl Iterator<Item = Word<'t>> {
    let mut at = start;
    std::iter::from_fn(move || loop {
        let c = char_at(text, at)?;
        let from = at;
        if !is_word_char(c) {
            at += c.len_utf8();
            continue;
        }
        at = word_end(text, at);
        if names(&text[from..at]) {
            return Some(Word { start: from, text: &text[from..at] });
        }
    })
}

pub fn word_before(text: &str, i: usize) -> (&str, usize) {
    let start = word_start(text, i);
    (&text[start..i + char_at(text, i).map_or(0, char::len_utf8)], start)
}

struct CodeBefore(Vec<Option<usize>>);

impl CodeBefore {
    fn new(unit: &Unit) -> CodeBefore {
        let mut last = None;
        let before = |(line, &start): (&str, &usize)| {
            let before = last;
            let code = trim_space_end(line);
            if !code.is_empty() && !line.starts_with('#') {
                last = char_before(code, code.len()).map(|c| start + code.len() - c.len_utf8());
            }
            before
        };
        CodeBefore(unit.lines().zip(&unit.starts).map(before).collect())
    }
}

pub fn back_token(unit: &Unit, at: usize) -> Option<usize> {
    let text = &unit.text;
    let mut end = at.min(text.len());
    let mut directives = 0;
    loop {
        let c = char_before(text, end)?;
        let start = end - c.len_utf8();
        if is_space(c) {
            end = start;
            continue;
        }
        let Some(line) = unit.directive_line(start) else { return Some(start) };
        directives += 1;
        if directives > 8 {
            return unit.cached(|| CodeBefore::new(unit)).0[line];
        }
        end = unit.starts[line];
    }
}

pub fn is_word(text: &str, i: Option<usize>) -> bool {
    i.and_then(|i| char_at(text, i)).is_some_and(is_word_char)
}

pub fn top_level_assign(text: &str, begin: usize, end: usize) -> bool {
    let (bytes, mut depth) = (text.as_bytes(), 0i64);
    (begin..end.min(text.len())).any(|i| {
        match bytes[i] {
            b'(' | b'[' | b'{' => depth += 1,
            b')' | b']' | b'}' => depth -= 1,
            b'=' if depth == 0 => {
                let before = if i > 0 { bytes[i - 1] } else { bytes[bytes.len() - 1] };
                return !matches!(before, b'=' | b'!' | b'<' | b'>') && bytes.get(i + 1) != Some(&b'=');
            }
            _ => {}
        }
        false
    })
}

fn pair_ends(text: &str, end: usize, pairs: &[&str]) -> bool {
    pairs.iter().any(|pair| text.as_bytes()[..end].ends_with(pair.as_bytes()))
}

fn declares_before(unit: &Unit, j: usize, types: &dyn Fn(&str) -> bool) -> bool {
    let text = &unit.text;
    let (word, start) = word_before(text, j);
    if types(word) || (KEYWORDS.contains(word) && !CONTROL_WORDS.contains(word)) {
        return true;
    }
    let Some(k) = back_token(unit, start) else { return false };
    (is_word(text, Some(k)) && !EXPRESSION_WORDS.contains(word_before(text, k).0))
        || (matches!(byte_at(text, k), b'*' | b'&' | b'>') && !pair_ends(text, k + 1, &["->"]))
}

pub fn plain_call(unit: &Unit, start: usize, end: usize, scopes: &[BraceScope], types: &dyn Fn(&str) -> bool) -> bool {
    let text = &unit.text;
    let size = text.len();
    let after = skip_space(text, end, size);
    if byte_at(text, after) != b'(' || opens_body(text, after) {
        return false;
    }
    let kind = innermost(scopes, start).map(|k| scopes[k].kind);
    let (begin, openers) = indexed_openers(text, start);
    if kind == Some(ScopeKind::Enum)
        || (kind != Some(ScopeKind::Block) && !top_level_assign(text, begin, openers.last().copied().unwrap_or(start)))
    {
        return false;
    }
    for &p in &openers {
        if byte_at(text, p) == b'[' {
            let close = skip_space(text, partner::<Square>(text, p) + 1, size);
            if matches!(byte_at(text, close), b'(' | b'{') {
                return false;
            }
            continue;
        }
        let j = back_token(unit, p);
        let word = j.filter(|_| is_word(text, j)).map_or("", |j| word_before(text, j).0);
        if UNEVALUATED.contains(word) || (!CONTROL_WORDS.contains(word) && opens_body(text, p)) {
            return false;
        }
        let Some(j) = j else { continue };
        if word.is_empty() {
            let c = text.as_bytes()[j] as char;
            if !OPERAND_BEFORE.contains(c) && !matches!(c, ')' | ']') {
                return false;
            }
        } else if declares_before(unit, j, types) {
            return false;
        }
    }
    let mut at = back_token(unit, start);
    while let Some(i) = at {
        let ch = byte_at(text, i);
        if ch == b'.' || pair_ends(text, i + 1, &["::", "->"]) {
            return false;
        }
        match ch {
            b';' | b'{' | b'}' => return kind == Some(ScopeKind::Block),
            b'(' | b'[' | b'=' | b'!' | b'?' | b':' | b'+' | b'-' | b'/' | b'%' | b'^' | b'|' | b'~' => return true,
            b',' => return !openers.is_empty(),
            _ if is_word(text, at) => return CALL_AFTER_WORDS.contains(word_before(text, i).0),
            b')' => {
                let q = opening_paren(text, i);
                let j = q.and_then(|q| back_token(unit, q));
                if let Some(j) = j.filter(|_| is_word(text, j)) {
                    return matches!(word_before(text, j).0, "if" | "while" | "for" | "switch");
                }
                if q.is_none_or(|q| CAST.fullmatch_in(text, q, i + 1).is_none()) {
                    return false;
                }
                at = j;
                continue;
            }
            b'*' | b'&' | b'<' | b'>' => {}
            _ => return false,
        }
        if ch == b'>' && template_type_before(text, i, types) {
            return false;
        }
        let run = i - text.as_bytes()[..i].iter().rev().take_while(|&&b| b == ch).count();
        if i - run == 1 && matches!(ch, b'&' | b'<') {
            return true;
        }
        let j = back_token(unit, run);
        let word = j.filter(|_| is_word(text, j)).map(|j| word_before(text, j).0);
        let before = j.map_or(0, |j| byte_at(text, j));
        if matches!(before, b')' | b']') || word.and_then(|word| char_at(word, 0)).is_some_and(is_decimal) {
            return i == run || matches!(ch, b'*' | b'&');
        }
        if matches!(ch, b'<' | b'>') || before == b'>' {
            return false;
        }
        if let Some(word) = word {
            return CALL_AFTER_WORDS.contains(word);
        }
        at = j;
    }
    false
}

pub(super) fn opens_body(text: &Text, paren: usize) -> bool {
    body_after(text, paren).is_some()
}

pub(super) fn body_after(text: &Text, paren: usize) -> Option<usize> {
    let close = partner::<Round>(text, paren);
    BODY_AFTER.match_at(text, close + 1).map(|m| m.end() - 1)
}

pub fn opening_paren(text: &str, close: usize) -> Option<usize> {
    let mut depth = 0i64;
    text.as_bytes()[..=close].iter().rposition(|&b| {
        depth += i64::from(b == b')') - i64::from(b == b'(');
        depth == 0
    })
}

pub fn template_type_before(text: &Text, close: usize, types: &dyn Fn(&str) -> bool) -> bool {
    let (mut depth, mut end) = (0i64, close + 1);
    for _ in 0..256 {
        let Some(c) = char_before(text, end) else { return false };
        end -= c.len_utf8();
        match c {
            '>' => depth += 1,
            '<' => {
                depth -= 1;
                if depth == 0 {
                    let name = TYPE_ENDING.search(&text[chars_back(text, end, 128)..end]);
                    return name.is_some_and(|m| types(&m[1]) || m[1].starts_with("std::"));
                }
            }
            '_' | ':' | ',' | ' ' | '\t' | '\n' | '*' | '&' => {}
            c if is_alnum(c) => {}
            _ => return false,
        }
    }
    false
}

pub fn outside_functions(text: &Text, offsets: &[usize]) -> HashSet<usize> {
    let (mut out, mut opened, mut others, mut start) = (HashSet::default(), Vec::new(), 0usize, 0);
    for &at in offsets {
        for m in CURLY.find_iter_in(text, start, at) {
            if m.byte() == b'{' {
                let i = m.start();
                let namespace = NAMESPACE_ENDING.is_match(&text[chars_back(text, i, 128)..i]);
                others += usize::from(!namespace);
                opened.push(namespace);
            } else if opened.pop() == Some(false) {
                others -= 1;
            }
        }
        start = at;
        if others == 0 {
            out.insert(at);
        }
    }
    out
}

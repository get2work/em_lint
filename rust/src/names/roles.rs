use std::sync::Mutex;

use super::text::{chars_forward, last_word, names_in, starts_name};
use crate::base::{
    back_token, byte_at, char_at, chars_back, is_alnum, is_digit, is_space, is_word, is_word_char, py_rstrip,
    word_before, BracketPairs, HashMap, HashSet, Text, TextIndex, Unit, BLOCK_HEAD_WORDS, CONTROL_WORDS,
    EXPRESSION_WORDS, NUMERIC, STMT_DECL,
};
use crate::flow::{skip_space, word_index};
use crate::patterns;

patterns! {
    POINTER_DECLARATOR_TAIL = [r"\s*(?:\[[^\]]*\]\s*)*\)\s*[(\[]"];
    FUNCTION_DECLARATOR_TAIL = [r"\s*\([^()]*\)\s*\)\s*[(\[]"];
    TYPE_BLOCK_HEAD = [r"\b(?:struct|class|union|enum)\b[^;{}()]*\Z"];
    NAMESPACE_TAIL = [r"\bnamespace\s+[\w:]+\s*\Z"];
}

const BACKWARD_MAX: usize = 2000;
const HEAD_MAX: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    Member,
    Label,
    Use,
    Binding,
}

enum Step {
    Is(Role),
    BindsWithNameAt(usize, usize),
}

struct BracketOpeners(Vec<(usize, usize)>);

impl TextIndex for BracketOpeners {
    const BRACKETS_ONLY: bool = true;

    fn build(text: &Text) -> BracketOpeners {
        let mut pairs: Vec<_> = text.index::<BracketPairs>().iter().map(|(open, close)| (close, open)).collect();
        pairs.sort_unstable();
        BracketOpeners(pairs)
    }
}

pub fn bracket_opener(unit: &Unit, close: usize) -> Option<usize> {
    let BracketOpeners(pairs) = unit.text.index();
    pairs.binary_search_by_key(&close, |&(close, _)| close).ok().map(|k| pairs[k].1)
}

struct BracketClosers(HashMap<usize, usize>);

impl TextIndex for BracketClosers {
    const BRACKETS_ONLY: bool = true;

    fn build(text: &Text) -> BracketClosers {
        BracketClosers(text.index::<BracketPairs>().iter().map(|(open, close)| (open, close)).collect())
    }
}

pub(super) fn bracket_closer(unit: &Unit, open: usize) -> Option<usize> {
    let BracketClosers(pairs) = unit.text.index();
    pairs.get(&open).copied()
}

pub fn enclosing(unit: &Unit, mut end: usize) -> Option<usize> {
    let (bytes, mut steps) = (unit.text.as_bytes(), 0);
    while let Some(i) = end.checked_sub(1) {
        end = i;
        match bytes[i] {
            b')' | b']' | b'}' => end = bracket_opener(unit, i)?,
            b'(' | b'[' | b'{' | b';' => return Some(i),
            _ if steps > BACKWARD_MAX => return None,
            0x80..=0xbf => continue,
            _ => {}
        }
        steps += 1;
    }
    None
}

fn angle_open(text: &str, close: usize) -> Option<usize> {
    let (mut depth, mut inside) = (0, 0);
    let before = text[..=close].char_indices().rev().take(BACKWARD_MAX);
    for (i, ch) in before {
        match ch {
            ')' | ']' => inside += 1,
            '(' | '[' => inside -= 1,
            ';' | '{' | '}' => return None,
            _ if inside > 0 => {}
            '=' => return None,
            '>' if text[..i].ends_with('-') => return None,
            '>' => depth += 1,
            '<' => depth -= 1,
            _ => {}
        }
        if depth == 0 {
            return Some(i);
        }
    }
    None
}

fn starts_with_digit(word: &str) -> bool {
    word.chars().next().is_some_and(is_digit)
}

fn binding_if(binding: bool) -> Role {
    if binding {
        Role::Binding
    } else {
        Role::Use
    }
}

pub fn name_role(unit: &Unit, at: usize, size: usize) -> Role {
    let mut step = direct_role(unit, at, size);
    let mut followed = false;
    loop {
        match step {
            Step::Is(role) if followed => return binding_if(role == Role::Binding),
            Step::Is(role) => return role,
            Step::BindsWithNameAt(at, size) => step = direct_role(unit, at, size),
        }
        followed = true;
    }
}

fn direct_role(unit: &Unit, at: usize, size: usize) -> Step {
    let text = &unit.text;
    let word_at = |i: Option<usize>| i.filter(|_| is_word(text, i)).map(|i| word_before(text, i).0);
    let Some(mut j) = back_token(unit, at) else { return Step::Is(Role::Use) };
    let mut before = byte_at(text, j);
    let k = skip_space(text, at + size, text.len());
    let (after, next) = (byte_at(text, k), byte_at(text, k + 1));
    let ending = &text.as_bytes()[..=j];
    if ending.ends_with(b"->") || ending.ends_with(b"::") {
        return Step::Is(Role::Member);
    }
    if before == b'.' {
        return Step::Is(if ending.ends_with(b"...") { Role::Binding } else { Role::Member });
    }
    if after == b':' && next != b':' && matches!(before, b';' | b'{' | b'}' | b':') {
        return Step::Is(Role::Label);
    }
    if let Some(word) = word_at(Some(j)) {
        if word == "goto" {
            return Step::Is(Role::Label);
        }
        let is_type = matches!(word_at(back_token(unit, j + 1 - word.len())), Some("struct" | "class" | "union"));
        return Step::Is(binding_if(is_type || !EXPRESSION_WORDS.contains(word) && !starts_with_digit(word)));
    }
    let assigned = after == b'=' && next != b'=';
    if matches!(before, b'*' | b'&') {
        while matches!(byte_at(text, j), b'*' | b'&') {
            let Some(i) = back_token(unit, j) else { return Step::Is(Role::Use) };
            j = i;
        }
        before = byte_at(text, j);
        if text.as_bytes()[..=j].ends_with(b"::") {
            return Step::Is(Role::Binding);
        }
        if before == b'('
            && (POINTER_DECLARATOR_TAIL.match_at(text, at + size).is_some() || follows_type(unit, j, at + size))
        {
            return Step::Is(Role::Binding);
        }
        if is_word(text, Some(j)) {
            return typed_name_role(unit, j, assigned);
        }
        if !matches!(before, b'>' | b')' | b',' | b'[' | b'}') {
            return Step::Is(Role::Use);
        }
    }
    let mut opener = j;
    let role = match before {
        b'>' => binding_if(angle_open(text, j).is_some_and(|open| is_word(text, back_token(unit, open)))),
        b')' => {
            let Some(open) = bracket_opener(unit, j) else { return Step::Is(Role::Binding) };
            let i = back_token(unit, open);
            let first = i.is_none_or(|i| matches!(byte_at(text, i), b';' | b'{' | b'}'));
            binding_if(first || word_at(i) == Some("decltype"))
        }
        b'}' => {
            let open = bracket_opener(unit, j);
            binding_if(open.is_none_or(|open| ends_with_type_head(text, open)))
        }
        b',' => {
            match enclosing(unit, j).filter(|&open| byte_at(text, open) != b';') {
                None => return Step::Is(Role::Binding),
                Some(open) => opener = open,
            }
            match byte_at(text, opener) {
                b'{' => brace_name_role(unit, opener, at),
                b'(' => binding_if(matches!(word_at(back_token(unit, opener)), Some("auto" | "for"))),
                _ => bracket_name_role(unit, opener, assigned),
            }
        }
        b'(' => binding_if(word_at(back_token(unit, j)) == Some("auto") || after == b')' && follows_decltype(unit, j)),
        b'[' => bracket_name_role(unit, opener, assigned),
        _ => Role::Use,
    };
    Step::Is(role)
}

fn follows_type(unit: &Unit, open: usize, end: usize) -> bool {
    let text = &unit.text;
    let Some(i) = back_token(unit, open) else { return false };
    if byte_at(text, i) == b'}' {
        return bracket_opener(unit, i).is_some_and(|body| ends_with_type_head(text, body));
    }
    let builtin = |word: &str| NUMERIC.contains(word) || matches!(word, "void" | "char" | "wchar");
    is_word(text, Some(i)) && builtin(word_before(text, i).0) && FUNCTION_DECLARATOR_TAIL.match_at(text, end).is_some()
}

fn follows_decltype(unit: &Unit, open: usize) -> bool {
    let text = &unit.text;
    let close = back_token(unit, open).filter(|&i| byte_at(text, i) == b')');
    let head = close.and_then(|close| back_token(unit, bracket_opener(unit, close)?));
    head.is_some_and(|i| {
        let (word, start) = word_before(text, i);
        let first = back_token(unit, start).is_none_or(|i| matches!(byte_at(text, i), b';' | b'{' | b'}'));
        is_word(text, Some(i)) && word == "decltype" && first
    })
}

fn follows_an_operand(unit: &Unit, at: usize) -> bool {
    let text = &unit.text;
    let Some(i) = back_token(unit, at) else { return false };
    match byte_at(text, i) {
        b')' => bracket_opener(unit, i).is_some_and(|open| {
            !text[open..i].contains(',') && !is_word(text, back_token(unit, open)) && text[open + 1..i].trim() != ""
        }),
        b'>' => angle_open(text, i).is_some_and(|open| {
            let (inner, mut depth) = (&text.as_bytes()[open + 1..i], 0i64);
            (0..inner.len()).any(|k| {
                depth += i64::from(matches!(inner[k], b'(' | b'[')) - i64::from(matches!(inner[k], b')' | b']'));
                let after = inner[k..].get(2..).unwrap_or_default().trim_ascii_start().first().copied().unwrap_or(0);
                let value = after.is_ascii_alphanumeric() || matches!(after, b'_' | b'!' | b'(');
                depth == 0 && (inner[k..].starts_with(b"||") || inner[k..].starts_with(b"&&") && value)
            })
        }),
        _ => false,
    }
}

pub fn declares(unit: &Unit, at: usize, size: usize) -> bool {
    if name_role(unit, at, size) == Role::Binding {
        return !follows_an_operand(unit, at);
    }
    let text = &unit.text;
    let mut i = back_token(unit, at);
    let first = i;
    while let Some(star) = i.filter(|&i| matches!(byte_at(text, i), b'*' | b'&')) {
        i = back_token(unit, star);
    }
    let Some(open) = i.filter(|&open| i != first && byte_at(text, open) == b'(') else { return false };
    let Some(close) = text.index::<BracketPairs>().get(open) else { return false };
    let typed = back_token(unit, open).is_some_and(|i| match byte_at(text, i) {
        b'>' | b'*' | b'&' => true,
        _ => is_word(text, Some(i)) && !EXPRESSION_WORDS.contains(word_before(text, i).0),
    });
    typed && matches!(byte_at(text, skip_space(text, close + 1, text.len())), b'[' | b'(')
}

fn bracket_name_role(unit: &Unit, opener: usize, assigned: bool) -> Role {
    let text = &unit.text;
    let mut i = back_token(unit, opener);
    while let Some(star) = i.filter(|&i| matches!(byte_at(text, i), b'*' | b'&')) {
        i = back_token(unit, star);
    }
    let word = i.filter(|_| is_word(text, i)).map(|i| word_before(text, i).0);
    let after_value = i.is_some_and(|i| matches!(byte_at(text, i), b')' | b']'));
    match word {
        Some("auto") => Role::Binding,
        Some(word) => binding_if(assigned && word == "return"),
        None => binding_if(assigned && !after_value),
    }
}

fn typed_name_role(unit: &Unit, j: usize, assigned: bool) -> Step {
    let text = &unit.text;
    let (word, start) = word_before(text, j);
    if EXPRESSION_WORDS.contains(word) || starts_with_digit(word) {
        return Step::Is(Role::Use);
    }
    let mut i = back_token(unit, start);
    while let Some(colon) = i.filter(|&i| text.as_bytes()[..=i].ends_with(b"::")) {
        i = back_token(unit, colon - 1);
        if let Some(close) = i.filter(|&i| byte_at(text, i) == b'>') {
            i = angle_open(text, close).and_then(|open| back_token(unit, open));
        }
        let Some(end) = i.filter(|_| is_word(text, i)) else { break };
        i = back_token(unit, word_before(text, end).1);
    }
    let Some(i) = i else { return Step::Is(Role::Binding) };
    let before = byte_at(text, i);
    if matches!(before, b';' | b'{' | b'}') {
        return Step::Is(Role::Binding);
    }
    if is_word(text, Some(i)) {
        return Step::Is(binding_if(!EXPRESSION_WORDS.contains(word_before(text, i).0)));
    }
    if !matches!(before, b'(' | b',') {
        let access = before == b':'
            && back_token(unit, i)
                .is_some_and(|i| matches!(word_before(text, i).0, "public" | "protected" | "private"));
        return Step::Is(binding_if(access));
    }
    if assigned {
        return Step::Is(Role::Binding);
    }
    let opener = if before == b'(' { Some(i) } else { enclosing(unit, i) };
    let Some(opener) = opener.filter(|&open| !matches!(byte_at(text, open), b';' | b'{')) else {
        return Step::Is(Role::Binding);
    };
    let i = back_token(unit, opener);
    let Some(end) = i.filter(|_| is_word(text, i)) else {
        return Step::Is(binding_if(i.is_some_and(|i| matches!(byte_at(text, i), b')' | b']' | b'>'))));
    };
    let (word, start) = word_before(text, end);
    if matches!(word, "for" | "catch") {
        return Step::Is(Role::Binding);
    }
    if CONTROL_WORDS.contains(word) {
        return Step::Is(Role::Use);
    }
    Step::BindsWithNameAt(start, word.len())
}

fn ends_with_type_head(text: &str, opener: usize) -> bool {
    TYPE_BLOCK_HEAD.search_in(text, chars_back(text, opener, HEAD_MAX), opener).is_some()
}

fn brace_name_role(unit: &Unit, opener: usize, at: usize) -> Role {
    let text = &unit.text;
    let i = back_token(unit, opener);
    if i.is_some_and(|i| matches!(byte_at(text, i), b'=' | b'(' | b',' | b'[' | b'{' | b'>')) {
        return Role::Use;
    }
    let word = i.filter(|_| is_word(text, i)).map(|i| word_before(text, i).0);
    binding_if(
        word.is_none_or(|word| BLOCK_HEAD_WORDS.contains(word))
            || ends_with_type_head(text, opener)
            || STMT_DECL.match_in(text, opener + 1, at).is_some()
            || NAMESPACE_TAIL.search_in(text, chars_back(text, opener, HEAD_MAX), opener).is_some(),
    )
}

pub fn name_sites(text: &str, start: usize, end: usize) -> HashMap<&str, Vec<usize>> {
    let mut sites: HashMap<&str, Vec<usize>> = HashMap::default();
    for word in names_in(text, start, end) {
        sites.entry(word.text).or_default().push(word.start);
    }
    sites
}

#[derive(Default)]
struct DeclaredInside(Mutex<HashMap<String, bool>>);

/// Without a declaration inside of brackets a name cannot be `rebound`, which is slow to ask for every call.
pub fn is_declared_inside(unit: &Unit, name: &str) -> bool {
    let known = &unit.cached(DeclaredInside::default).0;
    if let Some(&answer) = known.lock().expect("no panic").get(name) {
        return answer;
    }
    let answer = word_index(&unit.text).nested_name_sites(name).any(|site| declares(unit, site, name.len()));
    known.lock().expect("no panic").insert(name.to_string(), answer);
    answer
}

pub fn unknown_values<'t>(unit: &'t Unit, candidates: HashSet<&'t str>) -> HashSet<&'t str> {
    let mut unknown = candidates;
    let words = word_index(&unit.text).name_sites_of_all(&unit.text, unknown.iter().copied());
    for word in words {
        if unknown.contains(word.text) && name_role(unit, word.start, word.text.len()) == Role::Binding {
            unknown.remove(word.text);
        }
    }
    unknown
}

pub fn expression_use(text: &str, at: usize, size: usize) -> bool {
    let bytes = text.as_bytes();
    let blank = |b: &u8| matches!(b, b' ' | b'\t' | b'\n');
    let end = bytes[..at].iter().rposition(|b| !blank(b)).map_or(0, |j| j + 1);
    if is_word(text, text[..end].char_indices().next_back().map(|(i, _)| i)) {
        let word = last_word(&text[chars_back(text, end, 64)..end]);
        let name = word.find(|c: char| c.is_ascii_alphabetic() || c == '_').map(|k| &word[k..]);
        if !name.is_some_and(|name| EXPRESSION_WORDS.contains(name) && !matches!(name, "new" | "in")) {
            return false;
        }
    } else {
        match bytes[..end].last() {
            Some(b'>' | b']' | b':' | b'.') => return false,
            Some(b'*' | b'&') => {
                let window = text[chars_back(text, end, 64)..end].trim_end_matches(['*', '&']);
                let window = py_rstrip(window);
                if window.chars().next_back().is_some_and(|c| c == '>' || is_word_char(c)) {
                    return false;
                }
            }
            _ => {}
        }
    }
    let start = at + size;
    let k = start + bytes[start..].iter().take_while(|b| blank(b)).count();
    match char_at(text, k) {
        None | Some('_' | '<' | '>' | '{' | ':') => false,
        Some('*' | '&') => {
            let window = &text[k..chars_forward(text, k, 64)];
            let rest = window.trim_start_matches(['*', '&']).trim_start_matches(is_space);
            !starts_name(rest)
        }
        Some(c) => !is_alnum(c),
    }
}

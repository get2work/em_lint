use std::borrow::Cow;

use crate::base::{
    byte_at, char_at, char_before, is_decimal, is_space, is_word_char, starts_name, trim_space_end, word_start,
};
use crate::flow::{matching_bracket, skip_space};

use super::decl::is_numeric;

pub(super) fn word_end(text: &str, at: usize, end: usize) -> usize {
    let bytes = text.as_bytes();
    let mut at = at;
    while at < end {
        let byte = bytes[at];
        if byte.is_ascii_alphanumeric() || byte == b'_' {
            at += 1;
        } else if byte < 0x80 {
            break;
        } else {
            match char_at(text, at) {
                Some(c) if is_word_char(c) => at += c.len_utf8(),
                _ => break,
            }
        }
    }
    at
}

pub(super) fn name_at(text: &str, at: usize, end: usize) -> Option<usize> {
    (at < end && starts_name(byte_at(text, at))).then(|| word_end(text, at, end))
}

pub(super) fn is_name(text: &str) -> bool {
    name_at(text, 0, text.len()) == Some(text.len())
}

pub(super) fn find_name(text: &str, at: usize, end: usize) -> Option<(usize, usize)> {
    let start = at + text.as_bytes().get(at..end)?.iter().position(|&byte| starts_name(byte))?;
    Some((start, word_end(text, start, end)))
}

pub(super) fn words(text: &str) -> impl Iterator<Item = (usize, usize)> + '_ {
    let mut at = 0;
    std::iter::from_fn(move || {
        while at < text.len() {
            let end = word_end(text, at, text.len());
            if end > at {
                let start = at;
                at = end;
                return Some((start, end));
            }
            at += char_at(text, at).map_or(1, char::len_utf8);
        }
        None
    })
}

fn word_places<'t>(text: &'t str, word: &'t str) -> impl Iterator<Item = usize> + 't {
    memchr::memmem::find_iter(text.as_bytes(), word).filter(move |&at| {
        !char_before(text, at).is_some_and(is_word_char) && !char_at(text, at + word.len()).is_some_and(is_word_char)
    })
}

pub(super) fn has_word(text: &str, word: &str) -> bool {
    word_places(text, word).next().is_some()
}

pub(super) fn count_word(text: &str, word: &str) -> usize {
    word_places(text, word).count()
}

pub(super) fn replace_words<'t>(text: &'t str, targets: &[&str], with: &str) -> Cow<'t, str> {
    if !targets.iter().any(|word| text.contains(word)) {
        return Cow::Borrowed(text);
    }
    let (mut out, mut last) = (String::with_capacity(text.len() + with.len()), 0);
    for (start, end) in words(text) {
        if targets.contains(&&text[start..end]) {
            out.push_str(&text[last..start]);
            out.push_str(with);
            last = end;
        }
    }
    if last == 0 {
        return Cow::Borrowed(text);
    }
    out.push_str(&text[last..]);
    Cow::Owned(out)
}

pub(super) fn last_name(text: &str) -> Option<(usize, usize)> {
    let end = trim_space_end(text).len();
    let start = word_start(text, end);
    (start < end && starts_name(byte_at(text, start))).then_some((start, end))
}

pub(super) fn operator_at(text: &str) -> Option<(usize, usize)> {
    let at = trim_space_end(text).len().checked_sub(1)?;
    if !is_operator(byte_at(text, at)) {
        return None;
    }
    let (start, end) = last_name(&text[..at])?;
    (&text[start..end] == "operator").then_some((start, at))
}

fn is_operator(byte: u8) -> bool {
    matches!(byte, b'+' | b'*' | b'/' | b'%' | b'&' | b'|' | b'^' | b'-')
}

fn assignment(text: &str) -> Option<usize> {
    memchr::memchr_iter(b'=', text.as_bytes()).find(|&at| {
        !(at > 0 && matches!(byte_at(text, at - 1), b'!' | b'<' | b'>' | b'='))
            && !matches!(byte_at(text, at + 1), b'=' | b'>')
    })
}

pub(super) fn before_assignment(text: &str) -> &str {
    &text[..assignment(text).unwrap_or(text.len())]
}

pub(super) fn before_opener(text: &str) -> &str {
    &text[..memchr::memchr3(b'{', b'(', b'[', text.as_bytes()).unwrap_or(text.len())]
}

pub(super) fn before_initializer(text: &str) -> &str {
    let head = before_opener(text);
    before_equals(head)
}

pub(super) fn before_equals(text: &str) -> &str {
    &text[..memchr::memchr(b'=', text.as_bytes()).unwrap_or(text.len())]
}

pub(super) fn template_open(head: &str) -> Option<usize> {
    let rest = head.strip_prefix("template")?;
    let at = skip_space(head, head.len() - rest.len(), head.len());
    (byte_at(head, at) == b'<').then_some(at)
}

fn two_words(text: &str, at: usize, first: &str, second: &str) -> bool {
    let after = at + first.len();
    let next = skip_space(text, after, text.len());
    text.as_bytes()[at..].starts_with(first.as_bytes())
        && next > after
        && text.as_bytes()[next..].starts_with(second.as_bytes())
        && !char_at(text, next + second.len()).is_some_and(is_word_char)
}

pub(super) fn opens_namespace(head: &str) -> bool {
    name_at(head, 0, head.len()).is_some_and(|end| &head[..end] == "namespace")
        || two_words(head, 0, "inline", "namespace")
}

pub(super) fn has_using_namespace(text: &str) -> bool {
    word_places(text, "using").any(|at| two_words(text, at, "using", "namespace"))
}

pub(super) fn has_binding(text: &str) -> bool {
    word_places(text, "auto").any(|at| {
        let mut at = skip_space(text, at + 4, text.len());
        while byte_at(text, at) == b'&' {
            at += 1;
        }
        matches!(byte_at(text, skip_space(text, at, text.len())), b'[' | b'(')
    })
}

pub(super) fn has_other_directive(text: &str) -> bool {
    memchr::memchr_iter(b'#', text.as_bytes()).any(|at| {
        let end = word_end(text, at + 1, text.len());
        &text[at + 1..end] != "line"
    })
}

pub(super) struct Specialization<'t> {
    pub head: &'t str,
    pub name: &'t str,
    pub name_at: usize,
    pub types: &'t str,
}

pub(super) fn specialization(text: &str) -> Option<Specialization<'_>> {
    let open = template_open(text)?;
    let close = skip_space(text, open + 1, text.len());
    if byte_at(text, close) != b'>' {
        return None;
    }
    let from = close + 1;
    let stop = trim_space_end(text).strip_suffix('>')?.len();
    let first = skip_space(text, from, text.len());
    for (start, end) in words(&text[first..]).map(|(a, b)| (first + a, first + b)).filter(|&(a, _)| a > first) {
        if let Some(types) = angled(text, end, stop) {
            return Some(Specialization { head: &text[first..end], name: &text[start..end], name_at: start, types });
        }
    }
    // The pattern wants one character before the name and gives a space back for it.
    let end = word_end(text, first, text.len());
    if first == from || end == first {
        return None;
    }
    let types = angled(text, end, stop)?;
    let head = first - char_before(text, first)?.len_utf8();
    Some(Specialization { head: &text[head..end], name: &text[first..end], name_at: first, types })
}

fn angled(text: &str, end: usize, stop: usize) -> Option<&str> {
    let open = skip_space(text, end, text.len());
    (byte_at(text, open) == b'<' && open + 1 < stop).then(|| &text[open + 1..stop])
}

pub(super) fn template_call(text: &str) -> Option<&str> {
    words(text).find_map(|(start, end)| {
        let open = skip_space(text, end, text.len());
        if byte_at(text, open) != b'<' {
            return None;
        }
        let paren = open + memchr::memchr2(b'(', b')', &text.as_bytes()[open..])?;
        (byte_at(text, paren) == b'(' && trim_space_end(&text[open + 1..paren]).ends_with('>'))
            .then(|| &text[start..end])
    })
}

#[derive(Default)]
pub(super) struct Marks {
    unsafe_body: Vec<(usize, usize)>,
    lambdas: Vec<(usize, usize)>,
    hashes: Vec<usize>,
}

impl Marks {
    pub fn new(text: &str) -> Marks {
        let (mut marks, bytes, len) = (Marks::default(), text.as_bytes(), text.len());
        let mut at = 0;
        while at < len {
            let byte = bytes[at];
            match byte {
                b'#' => {
                    marks.hashes.push(at);
                    at += 1;
                }
                b'=' => {
                    if byte_at(text, at + 1) == b'>' {
                        marks.unsafe_body.push((at, at + 2));
                        at += 1;
                    }
                    at += 1;
                }
                b']' => {
                    let next = skip_space(text, at + 1, len);
                    let end = word_end(text, next, len);
                    match byte_at(text, next) {
                        b'{' => marks.unsafe_body.push((at, next + 1)),
                        b'(' => marks.lambdas.push((at, next + 1)),
                        b'<' => {
                            let word = skip_space(text, next + 1, len);
                            let end = word_end(text, word, len);
                            if &text[word..end] == "typename" {
                                marks.lambdas.push((at, end));
                            }
                        }
                        _ if &text[next..end] == "mutable" => marks.unsafe_body.push((at, end)),
                        _ => {}
                    }
                    at += 1;
                }
                _ if byte >= 0x80 || byte.is_ascii_alphanumeric() || byte == b'_' => {
                    let end = word_end(text, at, len);
                    if end == at {
                        at += char_at(text, at).map_or(1, char::len_utf8);
                        continue;
                    }
                    let word = &text[at..end];
                    if matches!(word, "requires" | "class" | "struct" | "enum" | "union") {
                        marks.unsafe_body.push((at, end));
                    } else if word == "if" {
                        let mut next = skip_space(text, end, len);
                        if next > end {
                            if byte_at(text, next) == b'!' {
                                next = skip_space(text, next + 1, len);
                            }
                            let stop = word_end(text, next, len);
                            if matches!(&text[next..stop], "constexpr" | "consteval") {
                                marks.unsafe_body.push((at, stop));
                            }
                        }
                    }
                    at = end;
                }
                _ => at += 1,
            }
        }
        marks
    }

    pub fn unsafe_places(&self, start: usize, end: usize) -> impl Iterator<Item = usize> + '_ {
        within(&self.unsafe_body, start, end)
    }

    pub fn blocks_expression(&self, start: usize, end: usize) -> bool {
        self.unsafe_places(start, end).next().is_some()
            || within(&self.lambdas, start, end).next().is_some()
            || self.has_hash(start, end)
    }

    pub fn has_hash(&self, start: usize, end: usize) -> bool {
        self.hashes.get(self.hashes.partition_point(|&at| at < start)).is_some_and(|&at| at < end)
    }
}

fn within(spans: &[(usize, usize)], start: usize, end: usize) -> impl Iterator<Item = usize> + '_ {
    let from = spans.partition_point(|&(at, _)| at < start);
    spans[from..].iter().take_while(move |&&(_, stop)| stop <= end).map(|&(at, _)| at)
}

pub(super) fn if_constexpr(text: &str, at: usize, end: usize) -> Option<(usize, bool)> {
    let text = &text[..end];
    let rest = text.as_bytes().get(at..)?.strip_prefix(b"if")?;
    let word = skip_space(text, at + 2, end);
    if word == end - rest.len() || !text.as_bytes()[word..].starts_with(b"constexpr") {
        return None;
    }
    let open = skip_space(text, word + 9, end);
    let value = skip_space(text, open + 1, end);
    let live = text.as_bytes().get(value..)?.starts_with(b"true");
    if byte_at(text, open) != b'(' || !live && !text.as_bytes()[value..].starts_with(b"false") {
        return None;
    }
    let close = skip_space(text, value + if live { 4 } else { 5 }, end);
    (byte_at(text, close) == b')').then_some((close + 1, live))
}

pub(super) fn control(text: &str, at: usize, end: usize) -> Option<(&str, usize)> {
    let stop = name_at(text, at, end)?;
    let word = &text[at..stop];
    let open = skip_space(text, stop, end);
    (matches!(word, "if" | "while" | "for" | "switch" | "catch") && open < end && byte_at(text, open) == b'(')
        .then_some((word, open))
}

fn colon(text: &str, at: usize) -> Option<usize> {
    (byte_at(text, at) == b':' && byte_at(text, at + 1) != b':').then_some(at + 1)
}

pub(super) fn label(text: &str, at: usize, end: usize) -> Option<usize> {
    let word = name_at(text, at, end)?;
    let text = &text[..end];
    let after = skip_space(text, word, end);
    if after > word && &text[at..word] == "case" {
        if let Some(stop) = case_label(text, after) {
            return Some(stop);
        }
    }
    colon(text, after)
}

fn case_label(text: &str, at: usize) -> Option<usize> {
    let end = text.len();
    let mut number = at;
    if matches!(byte_at(text, at), b'+' | b'-') {
        number = skip_space(text, at + 1, end);
    }
    if char_at(text, number).is_some_and(is_decimal) {
        let stop = skip_space(text, word_end(text, number, end), end);
        if let Some(stop) = colon(text, stop) {
            return Some(stop);
        }
    }
    let mut stop = at;
    loop {
        stop = word_end(text, stop, end);
        if byte_at(text, stop) != b':' {
            break;
        }
        stop += 1;
    }
    if stop == at {
        return None;
    }
    if let Some(found) = colon(text, skip_space(text, stop, end)) {
        return Some(found);
    }
    text[at..stop].char_indices().skip(1).filter_map(|(i, _)| colon(text, at + i)).last()
}

pub(super) struct Member<'t> {
    pub at: usize,
    pub op: &'t str,
    pub name: &'t str,
    pub name_at: usize,
    pub end: usize,
}

pub(super) fn member(text: &str, at: usize, end: usize) -> Option<Member<'_>> {
    let at = skip_space(text, at, end);
    let rest = text.as_bytes().get(at..end)?;
    let size = match rest {
        [b'.', ..] => 1,
        [b'-', b'>', ..] => 2,
        _ => return None,
    };
    let name_start = skip_space(text, at + size, end);
    let stop = name_at(text, name_start, end)?;
    Some(Member { at, op: &text[at..at + size], name: &text[name_start..stop], name_at: name_start, end: stop })
}

pub(super) fn vector_of_name(kind: &str) -> Option<&str> {
    let name = kind.strip_prefix("std::vector<")?.strip_suffix('>')?;
    is_name(name).then_some(name)
}

pub(super) fn binary(text: &str) -> Option<(&str, &str, &str)> {
    let left = operand(text, 0)?;
    let op = skip_space(text, left, text.len());
    if !is_operator(byte_at(text, op)) {
        return None;
    }
    let right = skip_space(text, op + 1, text.len());
    (operand(text, right)? == text.len()).then(|| (&text[..left], &text[op..op + 1], &text[right..]))
}

fn operand(text: &str, at: usize) -> Option<usize> {
    let end = word_end(text, at, text.len());
    if end == at {
        return None;
    }
    if byte_at(text, end) == b'.' {
        let digits = &text[end + 1..];
        let rest = digits.trim_start_matches(is_decimal);
        if rest.len() < digits.len() {
            return Some(text.len() - rest.len());
        }
    }
    Some(end)
}

pub(super) fn is_scalar_member(message: &str) -> bool {
    let Some(rest) = message.strip_prefix("no member `") else {
        return false;
    };
    let end = word_end(rest, 0, rest.len());
    let kind = rest[end..].strip_prefix("` on type `").and_then(|kind| kind.strip_suffix('`'));
    end > 0 && kind.is_some_and(is_numeric)
}

pub(super) fn ref_lambda(text: &str, at: usize, end: usize) -> Option<usize> {
    let mut at = at;
    for (i, want) in b"[&](){".iter().enumerate() {
        if i > 0 {
            at = skip_space(text, at, end);
        }
        if at >= end || byte_at(text, at) != *want {
            return None;
        }
        at += 1;
    }
    Some(at)
}

pub(super) struct Lambda<'t> {
    pub types: Option<&'t str>,
    pub args: &'t str,
    pub result: Option<&'t str>,
    pub body: (usize, usize),
    pub root: &'t str,
}

pub(super) fn lambda(text: &str) -> Option<Lambda<'_>> {
    let end = text.len();
    let expect = |at: usize, want: u8| {
        let at = skip_space(text, at, end);
        (byte_at(text, at) == want).then_some(at + 1)
    };
    if byte_at(text, 0) != b'[' {
        return None;
    }
    let mut at = expect(1, b']')?;
    let mut types = None;
    if let Some(inner) = expect(at, b'<') {
        let word = skip_space(text, inner, end);
        let stop = word_end(text, word, end);
        let name = skip_space(text, stop, end);
        let name_end = word_end(text, name, end);
        if &text[word..stop] != "typename" || name == stop || name_end == name {
            return None;
        }
        let close = expect(name_end, b'>')?;
        types = Some(&text[inner - 1..close]);
        at = close;
    }
    let open = expect(at, b'(')?;
    let close = open + text.as_bytes()[open..].iter().position(|b| b"(){};=".contains(b))?;
    if close == open || byte_at(text, close) != b')' {
        return None;
    }
    at = skip_space(text, close + 1, end);
    let mut result = None;
    if text.as_bytes()[at..].starts_with(b"->") {
        let from = at + 2;
        at = from + text.as_bytes()[from..].iter().position(|b| b"{};()".contains(b))?;
        let start = skip_space(text, from, at);
        let start = if start == at { at - char_before(text, at)?.len_utf8() } else { start };
        if at == from {
            return None;
        }
        result = Some(&text[start..at]);
    }
    if byte_at(text, at) != b'{' {
        return None;
    }
    let body = at + 1;
    let word = skip_space(text, body, end);
    let word_stop = word_end(text, word, end);
    let root = skip_space(text, word_stop, end);
    let root_end = word_end(text, root, end);
    if &text[word..word_stop] != "return" || root_end == root {
        return None;
    }
    let finish = |at: usize| {
        let semicolon = expect(at, b';')?;
        let close = expect(semicolon, b'}')?;
        (close == end).then_some(close - 1)
    };
    let suffix = || {
        let at = skip_space(text, root_end, end);
        if let Some(digits) = text[at..].strip_prefix('[') {
            let from = skip_space(text, end - digits.len(), end);
            let rest = text[from..].trim_start_matches(is_decimal);
            return if rest.len() == end - from { None } else { expect(end - rest.len(), b']') };
        }
        let size = if text[at..].starts_with("->") { 2 } else { usize::from(byte_at(text, at) == b'.') };
        let name = skip_space(text, at + size, end);
        let stop = word_end(text, name, end);
        (size > 0 && stop > name).then_some(stop)
    };
    let stop = suffix().and_then(finish).or_else(|| finish(root_end))?;
    Some(Lambda { types, args: &text[open..close], result, body: (body, stop), root: &text[root..root_end] })
}

pub(super) fn single_colon(text: &str) -> Option<usize> {
    memchr::memchr_iter(b':', text.as_bytes())
        .find(|&at| (at == 0 || byte_at(text, at - 1) != b':') && byte_at(text, at + 1) != b':')
}

pub(super) fn pointer_declarator(text: &str) -> Option<&str> {
    memchr::memchr_iter(b'(', text.as_bytes()).find_map(|open| {
        let first = skip_space(text, open + 1, text.len());
        let mut at = first;
        while matches!(byte_at(text, at), b'*' | b'&') {
            at += 1;
        }
        let start = skip_space(text, at, text.len());
        let end = word_end(text, start, text.len());
        let close = skip_space(text, end, text.len());
        (at > first && end > start && byte_at(text, close) == b')').then(|| &text[start..end])
    })
}

pub(super) fn call_of_name(text: &str) -> Option<&str> {
    let end = text.len();
    let word = word_end(text, 0, end);
    let open = skip_space(text, word, end);
    let start = skip_space(text, open + 1, end);
    let stop = word_end(text, start.min(end), end);
    let close = skip_space(text, stop, end);
    (word > 0
        && byte_at(text, open) == b'('
        && stop > start
        && byte_at(text, close) == b')'
        && skip_space(text, close + 1, end) == end)
        .then(|| &text[start..stop])
}

pub(super) fn is_member_chain(text: &str) -> bool {
    let end = text.len();
    let mut at = 0;
    loop {
        let stop = word_end(text, at, end);
        if stop == at {
            return false;
        }
        at = skip_space(text, stop, end);
        let size = match &text.as_bytes()[at..] {
            [] => return true,
            [b'.', ..] => 1,
            [b'-', b'>', ..] => 2,
            _ => return false,
        };
        at = skip_space(text, at + size, end);
    }
}

pub(super) fn decltype_open(text: &str) -> Option<usize> {
    let mut at = 0;
    loop {
        let end = word_end(text, at, text.len());
        let next = skip_space(text, end, text.len());
        if end == at {
            return None;
        }
        if byte_at(text, next) == b'(' {
            return (&text[at..end] == "decltype").then_some(next);
        }
        if next == end {
            return None;
        }
        at = next;
    }
}

pub(super) fn declared_name(head: &str) -> Option<&str> {
    let start = word_start(head, head.len());
    if start == head.len() || !starts_name(byte_at(head, start)) {
        return None;
    }
    let before = head[..start].trim_end_matches(|c| is_space(c) || matches!(c, '*' | '&'));
    let first = before.find(|c: char| !is_word_char(c) && c != ':').unwrap_or(before.len());
    if first == 0 {
        return None;
    }
    let plain = first == before.len() && before.len() < start;
    let open = skip_space(before, first, before.len());
    let last = before.rfind('>').unwrap_or(0);
    let inner = before[last..].trim_start_matches('>').trim_start();
    let is_path = inner.starts_with("::") && !inner.ends_with(':');
    let is_type = inner.chars().all(|c| is_word_char(c) || is_space(c) || c == ':') && (inner.is_empty() || is_path);
    let angled =
        byte_at(before, open) == b'<' && last > open + 1 && is_type && !before[open..].contains([';', '(', ')']);
    (plain || angled).then(|| &head[start..])
}

pub(super) fn const_integer(kind: &str) -> Option<(bool, u32)> {
    let kind = kind.strip_prefix("const ")?;
    let bits = kind.strip_prefix('u').unwrap_or(kind).strip_prefix("int")?;
    let bits = match bits {
        "8" => 8,
        "16" => 16,
        "32" => 32,
        "64" => 64,
        _ => return None,
    };
    Some((kind.starts_with('u'), bits))
}

pub(super) fn integer_initializer(text: &str) -> Option<i128> {
    let rest = text.strip_prefix('=')?.trim_start_matches(is_space);
    let digits = rest.strip_prefix('-').unwrap_or(rest);
    if digits.is_empty()
        || digits.len() > 19
        || !digits.bytes().all(|b| b.is_ascii_digit())
        || digits.len() > 1 && digits.starts_with('0')
    {
        return None;
    }
    rest.parse().ok()
}

pub(super) fn receiver(text: &str) -> Option<&str> {
    let (start, end) = last_name(text)?;
    let blocked = |c: char| is_word_char(c) || matches!(c, '.' | '>' | ':' | ')' | ']');
    let before = trim_space_end(&text[..start]);
    let is_member = [".", "->", "::"].iter().any(|op| before.ends_with(op));
    (!is_member && !char_before(text, start).is_some_and(blocked)).then(|| &text[start..end])
}

pub(super) fn last_declaration<'t>(text: &'t str, name: &str) -> Option<(&'t str, &'t str)> {
    let (mut found, mut at) = (None, 0);
    while let Some((start, end)) = find_name(text, at, text.len()) {
        at = end;
        if char_before(text, start).is_some_and(|c| is_word_char(c) || c == '.') {
            continue;
        }
        let after_const = skip_space(text, end, text.len());
        let hit = (after_const > end && &text[start..end] == "const")
            .then(|| declaration(text, after_const, name))
            .flatten()
            .or_else(|| declaration(text, start, name));
        if let Some((kind, init, stop)) = hit {
            found = Some((kind, init));
            at = stop;
        }
    }
    found
}

fn declaration<'t>(text: &'t str, at: usize, name: &str) -> Option<(&'t str, &'t str, usize)> {
    let mut end = name_at(text, at, text.len())?;
    while byte_at(text, end) == b':' {
        end = word_end(text, end + 1, text.len());
    }
    let place = skip_space(text, end, text.len());
    if place == end || !text[place..].starts_with(name) {
        return None;
    }
    let mut stop = skip_space(text, place + name.len(), text.len());
    let mut init = "";
    if byte_at(text, stop) == b'=' {
        let from = stop + 1;
        stop = from + memchr::memchr2(b';', b',', &text.as_bytes()[from..])?;
        init = &text[from..stop];
    }
    matches!(byte_at(text, stop), b';' | b',').then(|| (&text[at..end], init, stop + 1))
}

pub(super) fn is_literal(text: &str) -> bool {
    if matches!(text, "true" | "false") {
        return true;
    }
    if let Some(rest) = text.strip_prefix('\'') {
        return rest.strip_suffix('\'').is_some_and(|inner| !inner.contains('\''));
    }
    let number = text.strip_prefix(['-', '+']).unwrap_or(text);
    let (digits, dots) = match number.strip_prefix('.') {
        Some(digits) => (digits, false),
        None => (number, true),
    };
    digits.starts_with(is_decimal) && digits.chars().all(|c| is_word_char(c) || c == '\'' || dots && c == '.')
}

pub(super) fn after_paren(text: &str, open: usize) -> &str {
    let close = matching_bracket(text, open, b'(', b')', text.len());
    text.get(close + 1..).unwrap_or("")
}

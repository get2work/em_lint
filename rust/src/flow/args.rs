use memchr::memchr;

use crate::base::{is_space, is_word_char, slice, BracketPairs, Text, TextIndex};

pub type Arity = (usize, Option<usize>);

type Pairs<'t> = Option<(&'t Text, usize)>;

const NEAR: usize = 64;
const INDEX_AT: usize = 4096;

#[derive(Default)]
struct ArgumentMarks {
    less: Vec<u32>,
    greater: Vec<u32>,
    packs: Vec<u32>,
    commas: Vec<u32>,
}

impl TextIndex for ArgumentMarks {
    fn build(text: &Text) -> Self {
        let mut marks = Self::default();
        for (at, byte) in text.bytes().enumerate() {
            match byte {
                b'<' => marks.less.push(at as u32),
                b'>' => marks.greater.push(at as u32),
                b'.' if text[at..].starts_with("...") => marks.packs.push(at as u32),
                b',' => marks.commas.push(at as u32),
                _ => {}
            }
        }
        marks
    }
}

fn between(marks: &[u32], start: usize, stop: usize) -> bool {
    let k = marks.partition_point(|&at| (at as usize) < start);
    marks.get(k).is_some_and(|&at| (at as usize) < stop)
}

fn indexed(pairs: Pairs<'_>, len: usize) -> Option<(&ArgumentMarks, usize, usize)> {
    let (text, start) = pairs?;
    (len >= INDEX_AT && text.is_char_boundary(start)).then(|| (text.index(), start, start + len))
}

fn has_comma(text: &[u8], pairs: Pairs) -> bool {
    match indexed(pairs, text.len()) {
        Some((marks, start, stop)) => between(&marks.commas, start, stop),
        None => memchr(b',', text).is_some(),
    }
}

fn has_pack(text: &str, pairs: Pairs) -> bool {
    match indexed(pairs, text.len()) {
        Some((marks, start, stop)) => between(&marks.packs, start, stop - 2),
        None => text.contains("..."),
    }
}

fn has_less(text: &str, pairs: Pairs) -> bool {
    match indexed(pairs, text.len()) {
        Some((marks, start, stop)) => between(&marks.less, start, stop),
        None => text.contains('<'),
    }
}

#[cfg(feature = "calls")]
pub(crate) fn has_angles(text: &Text, start: usize, stop: usize) -> bool {
    if stop - start < INDEX_AT {
        return memchr::memchr2(b'<', b'>', &text.as_bytes()[start..stop]).is_some();
    }
    let marks: &ArgumentMarks = text.index();
    between(&marks.less, start, stop) || between(&marks.greater, start, stop)
}

fn outer_delimiters(text: &str, start: usize, stop: usize, pairs: Pairs, mut found: impl FnMut(usize, u8)) {
    let bytes = &text.as_bytes()[..stop];
    let pairs = pairs.map(|(text, from)| (text.index::<BracketPairs>(), from));
    let mut opened = 0;
    let mut stack: Vec<u8> = Vec::new();
    let mut middle = 0usize;
    let mut at = start;
    while at < stop {
        let op = bytes[at];
        let next = bytes.get(at + 1).copied().unwrap_or(0);
        // Longest operators first, as in the token pattern: `->` must not close an angle and `>>` closes two.
        let size = match (op, next) {
            (b':', b':') | (b'-', b'>') | (b'=', b'>' | b'=') | (b'!', b'=') | (b'<' | b'>', b'=') => 2,
            (b'<', b'<') => 2 + usize::from(bytes.get(at + 2) == Some(&b'=')),
            _ => 1,
        };
        if stack.is_empty() {
            opened = at;
        } else if let Some((pairs, from)) = pairs.filter(|_| at - opened > NEAR) {
            let close = pairs.get(from + opened).map_or(stop, |close| close - from);
            if close >= stop {
                return;
            }
            stack.clear();
            at = close + 1;
            continue;
        }
        if size == 1 {
            match op {
                b'(' => stack.push(b')'),
                b'[' => stack.push(b']'),
                b'{' => stack.push(b'}'),
                _ if !stack.is_empty() => {
                    if stack.last() == Some(&op) {
                        stack.pop();
                    }
                }
                b'?' => middle += 1,
                _ if middle > 0 => {
                    if op == b':' {
                        middle -= 1;
                    }
                }
                b'<' | b'>' | b',' | b'=' => found(at, op),
                _ => {}
            }
        }
        at += size;
    }
}

fn list_commas(text: &str, start: usize, stop: usize, pairs: Pairs, angles: bool, call: bool) -> (Vec<usize>, bool) {
    let mut commas: Vec<usize> = Vec::new();
    let mut pending: Vec<usize> = Vec::new();
    let mut ambiguous = false;
    outer_delimiters(text, start, stop, pairs, |pos, op| match op {
        b',' => commas.push(pos),
        b'<' if angles => pending.push(commas.len()),
        b'>' => {
            if let Some(kept) = pending.pop() {
                commas.truncate(kept);
            }
        }
        b'=' if !call && !pending.is_empty() => {
            pending.clear();
            ambiguous = true;
        }
        _ => {}
    });
    if call && !pending.is_empty() {
        commas.truncate(pending[0]);
    }
    (commas, ambiguous || !pending.is_empty())
}

pub fn param_spans(text: &str, start: usize, stop: usize, angles: bool, call: bool) -> Vec<(usize, usize)> {
    spans_between(text, start, stop, None, angles, call)
}

fn spans_between(text: &str, start: usize, stop: usize, pairs: Pairs, angles: bool, call: bool) -> Vec<(usize, usize)> {
    let mut spans = Vec::new();
    let mut from = start;
    if start < stop && has_comma(&text.as_bytes()[start..stop], pairs.map(|(source, at)| (source, at + start))) {
        for comma in list_commas(text, start, stop, pairs, angles, call).0 {
            spans.push((from, comma));
            from = comma + 1;
        }
    }
    spans.push((from, stop));
    spans
}

pub fn split_params(params: &str, angles: bool, call: bool) -> Vec<&str> {
    split_part(params, None, angles, call)
}

pub fn split_params_at(text: &Text, start: usize, stop: usize) -> Vec<&str> {
    split_part(&text[start..stop], Some((text, start)), true, false)
}

fn split_part<'p>(params: &'p str, pairs: Pairs, angles: bool, call: bool) -> Vec<&'p str> {
    spans_between(params, 0, params.len(), pairs, angles, call)
        .into_iter()
        .map(|(a, b)| &params[a..b])
        .filter(|part| !part.chars().all(is_space))
        .collect()
}

pub fn ambiguous_defaults(defaults: &str) -> bool {
    list_commas(defaults, 0, defaults.len(), None, true, false).1
}

fn is_pack(part: &str) -> bool {
    let rest = part.trim_end_matches(is_space);
    let before = rest.trim_end_matches(is_word_char);
    let name = &rest[before.len()..];
    before.trim_end_matches(is_space).ends_with("...")
        && !name.starts_with(|c: char| !(c.is_ascii_alphabetic() || c == '_'))
}

pub fn arity_of(params: &str) -> Arity {
    if params.trim() == "void" {
        return (0, Some(0));
    }
    let parts = split_params(params, true, false);
    let (mut minimum, mut variadic, mut optional) = (0, false, false);
    for part in &parts {
        optional = optional || part.contains('=');
        if is_pack(part) {
            variadic = true;
        } else if !optional {
            minimum += 1;
        }
    }
    (minimum, (!variadic).then_some(parts.len()))
}

fn count_part(text: &str, pairs: Pairs, angles: bool) -> usize {
    if text.chars().all(is_space) {
        return 0;
    }
    if !has_comma(text.as_bytes(), pairs) {
        return 1;
    }
    list_commas(text, 0, text.len(), pairs, angles, true).0.len() + 1
}

pub fn call_arity(args: &str) -> Arity {
    arity_of_part(args, None)
}

pub fn call_arity_at(text: &Text, start: usize, stop: usize) -> Arity {
    arity_of_part(slice(text, start, stop), Some((text, start)))
}

pub fn arg_counts_at(text: &Text, start: usize, stop: usize) -> (usize, usize) {
    let (args, pairs) = (slice(text, start, stop), Some((text, start)));
    let plain = count_part(args, pairs, false);
    (plain, if has_less(args, pairs) { count_part(args, pairs, true) } else { plain })
}

fn arity_of_part(args: &str, pairs: Pairs) -> Arity {
    if has_pack(args, pairs) {
        let fixed =
            |parts: &[&str]| parts.iter().filter(|part| !part.trim_end_matches(is_space).ends_with("...")).count();
        let parts = split_part(args, pairs, false, true);
        let plain = fixed(&parts);
        if plain < parts.len() {
            return (plain.min(fixed(&split_part(args, pairs, true, true))), None);
        }
    }
    let plain = count_part(args, pairs, false);
    let angled = if has_less(args, pairs) { count_part(args, pairs, true) } else { plain };
    (plain.min(angled), Some(plain.max(angled)))
}

pub fn arity_text(lo: usize, hi: Option<usize>) -> String {
    match hi {
        None => format!("at least {lo}"),
        Some(hi) if hi == lo => lo.to_string(),
        Some(hi) => format!("{lo} to {hi}"),
    }
}

pub fn arity_message(name: &str, counts: &[Arity], got: &str) -> String {
    match counts {
        [(lo, hi)] => format!("{name}() expects {} argument(s), got {got}", arity_text(*lo, *hi)),
        _ => format!("{name}() has no overload matching {got} argument(s)"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splits_at_outer_commas() {
        assert_eq!(split_params("pair<A, B> x, int32 y", true, false), ["pair<A, B> x", " int32 y"]);
        assert_eq!(split_params("a < b, c", true, true), ["a < b, c"]);
        assert_eq!(split_params("a < b, c", false, true), ["a < b", " c"]);
        assert_eq!(split_params("a ? b, c : d, e", true, true), ["a ? b, c : d", " e"]);
        assert_eq!(split_params("f(a, b), ,", true, false), ["f(a, b)"]);
        assert_eq!(param_spans("x", 1, 1, true, false), [(1, 1)]);
        assert!(ambiguous_defaults("int32 a=x<2, bool b=x>2"));
        assert!(!ambiguous_defaults("pair<A, B> a"));
    }

    #[test]
    fn counts_parameters() {
        assert_eq!(arity_of(""), (0, Some(0)));
        assert_eq!(arity_of(" void "), (0, Some(0)));
        assert_eq!(arity_of("void*"), (1, Some(1)));
        assert_eq!(arity_of("int32 a, int32 b = 1"), (1, Some(2)));
        assert_eq!(arity_of("Ts... xs"), (0, None));
        assert_eq!(arity_of("int32 a, ..."), (1, None));
        assert_eq!(arity_of("std::tuple<Ts...> row"), (1, Some(1)));
        assert_eq!(arity_of("Ts...1"), (1, Some(1)));
    }

    #[test]
    fn counts_arguments() {
        assert_eq!(call_arity(" "), (0, Some(0)));
        assert_eq!(call_arity("a < b, c"), (1, Some(2)));
        assert_eq!(call_arity("a, xs..."), (1, None));
        assert_eq!(call_arity("f(xs...), a"), (2, Some(2)));
        assert_eq!(arity_text(1, Some(1)), "1");
        assert_eq!(arity_message("f", &[(0, None)], "1"), "f() expects at least 0 argument(s), got 1");
        assert_eq!(arity_message("f", &[(0, None), (1, Some(1))], "1"), "f() has no overload matching 1 argument(s)");
    }
}

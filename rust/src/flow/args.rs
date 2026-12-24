use memchr::memchr;

use crate::base::{is_space, is_word_char};

pub type Arity = (usize, Option<usize>);

fn outer_delimiters(text: &str, start: usize, stop: usize, mut found: impl FnMut(usize, u8)) {
    let bytes = &text.as_bytes()[..stop];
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

fn list_commas(text: &str, start: usize, stop: usize, angles: bool, call: bool) -> (Vec<usize>, bool) {
    let mut commas: Vec<usize> = Vec::new();
    let mut pending: Vec<usize> = Vec::new();
    let mut ambiguous = false;
    outer_delimiters(text, start, stop, |pos, op| match op {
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
    let mut spans = Vec::new();
    let mut from = start;
    if start < stop && memchr(b',', &text.as_bytes()[start..stop]).is_some() {
        for comma in list_commas(text, start, stop, angles, call).0 {
            spans.push((from, comma));
            from = comma + 1;
        }
    }
    spans.push((from, stop));
    spans
}

pub fn split_params(params: &str, angles: bool, call: bool) -> Vec<&str> {
    param_spans(params, 0, params.len(), angles, call)
        .into_iter()
        .map(|(a, b)| &params[a..b])
        .filter(|part| !part.chars().all(is_space))
        .collect()
}

pub fn ambiguous_defaults(defaults: &str) -> bool {
    list_commas(defaults, 0, defaults.len(), true, false).1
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

pub fn count_args(text: &str, angles: bool) -> usize {
    if text.chars().all(is_space) {
        return 0;
    }
    if memchr(b',', text.as_bytes()).is_none() {
        return 1;
    }
    list_commas(text, 0, text.len(), angles, true).0.len() + 1
}

pub fn call_arity(args: &str) -> Arity {
    if args.contains("...") {
        let fixed =
            |parts: &[&str]| parts.iter().filter(|part| !part.trim_end_matches(is_space).ends_with("...")).count();
        let parts = split_params(args, false, true);
        let plain = fixed(&parts);
        if plain < parts.len() {
            return (plain.min(fixed(&split_params(args, true, true))), None);
        }
    }
    let plain = count_args(args, false);
    let angled = if args.contains('<') { count_args(args, true) } else { plain };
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

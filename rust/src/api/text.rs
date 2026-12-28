use std::panic::resume_unwind;

use super::patterns::{EMPTY_ARG, PACK_OR_BRACKET, TEMPLATE_INTEGER, TEMPLATE_NAME};
use super::table::Arity;
use crate::base::{
    byte_at, char_at, is_decimal, is_space, is_word_char, slice, starts_name, trim_space, trim_space_end,
    trim_space_start, word_end, word_start, BracketPairs, HashSet, LintError, Text, Unit, IDENT, NOT_A_STATEMENT_HEAD,
};
use crate::flow::{arg_counts_at, first_word, skip_space};

const TEMPLATE_DEPTH_MAX: usize = 329;

pub(super) fn names_in(text: &str) -> impl Iterator<Item = &str> {
    IDENT.find_iter(text).map(|m| m.as_str())
}

pub(super) fn joined_names(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for name in names_in(text) {
        if !out.is_empty() {
            out.push_str("::");
        }
        out.push_str(name);
    }
    out
}

pub(super) fn own_api_name(text: &str, start: usize, end: usize) -> bool {
    let before = trim_space_end(&text[..start]);
    !(before.ends_with(['.', ']', '>']) || before.ends_with("::")) && !text[end..].starts_with("::")
}

pub(super) fn directive_line(unit: &Unit, mut index: usize) -> bool {
    loop {
        if trim_space_start(unit.line(index)).starts_with('#') {
            return true;
        }
        if index == 0 || !trim_space_end(unit.line(index - 1)).ends_with('\\') {
            return false;
        }
        index -= 1;
    }
}

pub(super) fn qualified_name(text: &str, start: usize, terminal: &str) -> (String, usize) {
    let (mut spelling, mut cursor) = (terminal.to_string(), start);
    while let Some(rest) = trim_space_end(&text[..cursor]).strip_suffix("::") {
        let rest = trim_space_end(rest);
        let begin = word_start(rest, rest.len());
        if !starts_name(byte_at(rest, begin)) {
            break;
        }
        spelling.insert_str(0, "::");
        spelling.insert_str(0, &rest[begin..]);
        cursor = begin;
    }
    (spelling, cursor)
}

pub fn angle_end(text: &str, opening: usize) -> Option<usize> {
    let mut depth = 0i64;
    for (i, b) in text.bytes().enumerate().skip(opening) {
        match b {
            b'<' => depth += 1,
            b'>' => {
                depth -= 1;
                if depth <= 0 {
                    return (depth == 0).then_some(i);
                }
            }
            b'(' | b')' | b'{' | b'}' | b';' | b'=' | b'!' | b'?' | b'|' | b'^' | b'~' | b'"' | b'\'' => return None,
            _ => {}
        }
    }
    None
}

fn without_type_suffix(value: &str) -> Option<&str> {
    let mut value = trim_space_end(value);
    loop {
        if let Some(inside) = value.strip_suffix(']') {
            let opening = inside.rfind('[')?;
            if !trim_space(&inside[opening + 1..]).chars().all(is_decimal) {
                return None;
            }
            value = trim_space_end(&value[..opening]);
        } else if let Some(rest) = value.strip_suffix("&&").or_else(|| value.strip_suffix(['*', '&'])) {
            value = trim_space_end(rest);
        } else {
            return Some(value);
        }
    }
}

fn is_template_qualifier(word: &str) -> bool {
    matches!(word, "const" | "volatile" | "typename" | "class" | "struct")
}

fn is_template_builtin(word: &str) -> bool {
    matches!(
        word,
        "bool"
            | "char"
            | "wchar"
            | "int8"
            | "int16"
            | "int32"
            | "int64"
            | "uint8"
            | "uint16"
            | "uint32"
            | "uint64"
            | "float32"
            | "float64"
            | "string"
            | "wstring"
            | "void"
            | "auto"
    )
}

fn clear_template_argument(value: &str, depth: usize) -> bool {
    let value = trim_space(value);
    if depth > TEMPLATE_DEPTH_MAX {
        resume_unwind(Box::new(LintError::Recursion));
    }
    if value.is_empty() {
        return false;
    }
    if TEMPLATE_INTEGER.fullmatch(value).is_some() {
        return true;
    }
    let Some(mut value) = without_type_suffix(value) else {
        return false;
    };
    loop {
        let word = first_word(value);
        if !is_template_qualifier(word) {
            break;
        }
        value = trim_space_start(&value[word.len()..]);
    }
    let head = match value.find('<') {
        Some(nested) => {
            let Some(closing) = angle_end(value, nested) else {
                return false;
            };
            if !trim_space(&value[closing + 1..]).is_empty()
                || !clear_template_list(&value[nested + 1..closing], depth + 1)
            {
                return false;
            }
            trim_space(&value[..nested])
        }
        None => value,
    };
    if TEMPLATE_NAME.fullmatch(head).is_none() {
        return false;
    }
    let mut parts = names_in(head);
    let first = parts.next().unwrap_or("");
    let last = parts.last();
    let terminal = last.unwrap_or(first);
    is_template_builtin(terminal) || terminal.ends_with("_t") || (first == "std" && last.is_some())
}

fn clear_template_list(body: &str, level: usize) -> bool {
    let (mut start, mut depth) = (0, 0i64);
    let mut parts = Vec::new();
    for (i, b) in body.bytes().enumerate() {
        match b {
            b'<' => depth += 1,
            b'>' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            b',' if depth == 0 => {
                parts.push(&body[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    parts.push(&body[start..]);
    depth == 0 && parts.into_iter().all(|part| clear_template_argument(part, level))
}

pub(super) fn clear_template_arguments(body: &str) -> bool {
    clear_template_list(body, 0)
}

pub(super) fn clear_receiver_args(args: Option<&str>) -> bool {
    args.is_none_or(|args| {
        let args = trim_space(args);
        args.bytes().filter(|&b| b == b'<').count() <= 32 && clear_template_arguments(&args[1..args.len() - 1])
    })
}

pub(super) fn call_open(text: &str, name_end: usize, spelling: &str) -> Option<usize> {
    let mut cursor = skip_space(text, name_end, text.len());
    if byte_at(text, cursor) == b'<' && spelling.contains("::") {
        let closing = angle_end(text, cursor)?;
        if !clear_template_arguments(&text[cursor + 1..closing]) {
            return None;
        }
        cursor = skip_space(text, closing + 1, text.len());
    }
    (byte_at(text, cursor) == b'(').then_some(cursor)
}

pub(super) fn balanced_arguments(body: &str) -> bool {
    let mut stack = Vec::new();
    for b in body.bytes() {
        let opener = match b {
            b'(' | b'[' | b'{' => {
                stack.push(b);
                continue;
            }
            b')' => b'(',
            b']' => b'[',
            b'}' => b'{',
            _ => continue,
        };
        if stack.pop() != Some(opener) {
            return false;
        }
    }
    stack.is_empty()
}

pub(super) fn argument_bounds(text: &Text, start: usize, end: usize) -> Option<Arity> {
    let body = &text[start..end];
    if body.chars().all(is_space) {
        return Some((0, Some(0)));
    }
    if !text.index::<BracketPairs>().are_around(start, end) && !balanced_arguments(body) {
        return None;
    }
    let (plain, angled) = arg_counts_at(text, start, end);
    if body.contains("...") {
        let (mut depth, mut packs) = (0i64, 0);
        for token in PACK_OR_BRACKET.find_iter(body) {
            match token.byte() {
                b'.' => packs += usize::from(depth == 0),
                b'(' | b'[' | b'{' => depth += 1,
                _ => depth -= 1,
            }
        }
        if packs > 0 {
            return Some((plain.min(angled).saturating_sub(packs), None));
        }
    }
    Some((plain.min(angled), Some(plain.max(angled))))
}

pub(super) fn member_bounds(text: &Text, start: usize, end: usize, macros: &HashSet<&str>) -> Option<Arity> {
    let body = &text[start..end];
    if body.contains([';', '#'])
        || (body.contains(',') && EMPTY_ARG.is_match(body))
        || (!macros.is_empty() && names_in(body).any(|name| macros.contains(name)))
    {
        return None;
    }
    argument_bounds(text, start, end)
}

pub fn range_intersects(got: Arity, want: Arity) -> bool {
    want.1.is_none_or(|most| got.0 <= most) && got.1.is_none_or(|most| want.0 <= most)
}

pub fn render_range((lo, hi): Arity) -> String {
    match hi {
        None => format!("at least {lo}"),
        Some(hi) if hi == lo => lo.to_string(),
        Some(hi) => format!("{lo} to {hi}"),
    }
}

pub(super) fn message(name: &str, ranges: &[Arity], got: Arity) -> String {
    let possible = if got.1.is_some_and(|most| most != got.0) { " possible" } else { "" };
    let got = render_range(got) + possible;
    if let [only] = ranges {
        return format!("{name}() expects {} argument(s), got {got}", render_range(*only));
    }
    let expected: Vec<String> = ranges.iter().map(|&range| render_range(range)).collect();
    format!("{name}() has no API overload matching {got} argument(s); expected {}", expected.join(", "))
}

pub(super) fn looks_like_declaration(text: &str, line_start: usize, name_start: usize) -> bool {
    let line = slice(text, line_start, name_start);
    let mut prefix = trim_space(&line[line.rfind([';', '{', '}']).map_or(0, |at| at + 1)..]);
    while first_word(prefix) == "template" {
        let cursor = skip_space(prefix, "template".len(), prefix.len());
        if byte_at(prefix, cursor) != b'<' {
            break;
        }
        let Some(closing) = angle_end(prefix, cursor) else {
            break;
        };
        prefix = trim_space(&prefix[closing + 1..]);
    }
    let first = first_word(prefix);
    !first.is_empty()
        && !NOT_A_STATEMENT_HEAD.contains(first)
        && prefix.chars().all(|c| {
            is_word_char(c) || matches!(c, ':' | '<' | '>' | ',' | '*' | '&' | '[' | ']' | ' ' | '\t' | '\r' | '\n')
        })
}

pub(super) fn call_heads(text: &str) -> impl Iterator<Item = (usize, usize)> + '_ {
    memchr::memchr2_iter(b'(', b'<', text.as_bytes()).filter_map(|opener| {
        let end = trim_space_end(&text[..opener]).len();
        let mut start = word_start(text, end);
        while start < end && !starts_name(byte_at(text, start)) {
            // A name may start behind a letter outside ASCII, never behind an ASCII digit.
            let ascii = text[start..end].bytes().take_while(u8::is_ascii).count();
            start += ascii;
            while let Some(c) = char_at(text, start).filter(|c| start < end && !c.is_ascii()) {
                start += c.len_utf8();
            }
        }
        (start < end).then_some((start, end))
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Access {
    pub start: usize,
    pub name_end: usize,
    pub method: usize,
    pub end: usize,
}

impl Access {
    pub fn object(self, text: &str) -> &str {
        &text[self.start..self.name_end]
    }

    pub fn member(self, text: &str) -> &str {
        &text[self.method..self.end]
    }
}

pub(super) fn accesses(text: &str, from: usize, to: usize, called: bool) -> impl Iterator<Item = Access> + '_ {
    let text = &text[..to];
    let mut free = from;
    memchr::memchr_iter(b'.', &text.as_bytes()[from..]).filter_map(move |at| {
        let dot = from + at;
        let name_end = trim_space_end(&text[..dot]).len();
        let start = word_start(text, name_end);
        let method = skip_space(text, dot + 1, to);
        if start < free
            || start == name_end
            || !starts_name(byte_at(text, start))
            || !starts_name(byte_at(text, method))
        {
            return None;
        }
        let end = word_end(text, method);
        if called && byte_at(text, skip_space(text, end, to)) != b'(' {
            return None;
        }
        free = end;
        Some(Access { start, name_end, method, end })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::MEMBER_ACCESS;
    use crate::patterns;

    patterns! {
        CALL_HEAD = [r"(?<![A-Za-z0-9_])([A-Za-z_]\w*)(?![A-Za-z0-9_])(?=\s*(?:\(|<))"];
        MEMBER_CALL = [r"\b([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)\s*\("];
        RECEIVER_ACCESS = [r"\b([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)"];
    }

    const SHAPES: &[&str] = &[
        "f(g <h> (1abc(é1(éb(aé (_x\u{3000}(",
        "1éa2(é1b(b\u{e9}\u{e9}(<((",
        "a.b(a.b.c(a . b\n(1.x(a.1(éa.b(a.éb(",
        "a.b.c.d a..b a.b.(c.d(",
        "",
    ];

    #[test]
    fn scanners_find_what_the_patterns_find() {
        assert_eq!(RECEIVER_ACCESS.source(), format!(r"\b{}", MEMBER_ACCESS.source()));
        for text in SHAPES {
            let heads: Vec<_> = CALL_HEAD.find_iter(text).map(|m| m.range()).collect();
            assert_eq!(call_heads(text).collect::<Vec<_>>(), heads, "{text}");
            for (pattern, called) in [(&MEMBER_CALL, true), (&RECEIVER_ACCESS, false)] {
                let expected: Vec<_> = pattern.find_iter(text).map(|m| (m.span(1), m.span(2))).collect();
                let found: Vec<_> = accesses(text, 0, text.len(), called)
                    .map(|one| (Some((one.start, one.name_end)), Some((one.method, one.end))))
                    .collect();
                assert_eq!(found, expected, "{text}");
            }
        }
    }

    #[test]
    fn template_arguments_are_types_or_integers() {
        for clear in ["int32", "std::vector<foo_t, 4>&&", "const x_t*[ 3 ]", "0x1Fu", "std::a"] {
            assert!(clear_template_arguments(clear), "{clear}");
        }
        for unclear in ["limit", "", "std", "a::b", "int32[n]", "x_t y", "int32,", "vec<limit>"] {
            assert!(!clear_template_arguments(unclear), "{unclear}");
        }
        let nested = |depth: usize| "a_t<".repeat(depth) + "int32" + &">".repeat(depth);
        assert!(clear_template_arguments(&nested(TEMPLATE_DEPTH_MAX)));
        let stopped = std::panic::catch_unwind(|| clear_template_arguments(&nested(TEMPLATE_DEPTH_MAX + 1)));
        assert_eq!(stopped.unwrap_err().downcast_ref(), Some(&LintError::Recursion));
    }

    #[test]
    fn counts_arguments_both_ways() {
        let argument_bounds = |body: &str| argument_bounds(&Text::new(body), 0, body.len());
        assert_eq!(argument_bounds(" "), Some((0, Some(0))));
        assert_eq!(argument_bounds("a < b, c > d"), Some((1, Some(2))));
        assert_eq!(argument_bounds("a, xs..."), Some((1, None)));
        assert_eq!(argument_bounds("f(xs...), 2"), Some((2, Some(2))));
        assert_eq!(argument_bounds("a)"), None);
    }

    #[test]
    fn tells_declarations_from_calls() {
        let head = |text: &str| looks_like_declaration(text, 0, text.len());
        assert!(head("std::string ") && head("x; template <typename T> T "));
        assert!(!head("return ") && !head("a = ") && !head("  ") && !head("int32 a = 1; "));
    }
}

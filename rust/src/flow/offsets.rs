use memchr::memchr2_iter;

use crate::base::{char_at, char_before, is_space, is_word_char, word_start};

pub fn line_delta(line: &str) -> i64 {
    line.bytes()
        .map(|b| match b {
            b'(' | b'[' | b'{' => 1,
            b')' | b']' | b'}' => -1,
            _ => 0,
        })
        .sum()
}

pub(crate) fn ident_end(text: &str, at: usize, end: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    if at >= end || !(bytes[at].is_ascii_alphabetic() || bytes[at] == b'_') {
        return None;
    }
    let mut i = at + 1;
    while i < end {
        let b = bytes[i];
        if b.is_ascii_alphanumeric() || b == b'_' {
            i += 1;
        } else if b < 0x80 {
            break;
        } else {
            match char_at(text, i) {
                Some(c) if is_word_char(c) => i += c.len_utf8(),
                _ => break,
            }
        }
    }
    Some(i)
}

pub(crate) fn skip_space_back(text: &str, at: usize) -> usize {
    text[..at].trim_end_matches(is_space).len()
}

pub(crate) fn next_char(text: &str, at: usize) -> usize {
    at + char_at(text, at).map_or(1, char::len_utf8)
}

pub fn first_word(text: &str) -> &str {
    ident_end(text, 0, text.len()).map_or("", |end| &text[..end])
}

pub fn paren_end(text: &str, i: usize) -> usize {
    let Some(rest) = text.as_bytes().get(i..) else {
        return text.len();
    };
    let mut depth = 1usize;
    for j in memchr2_iter(b'(', b')', rest) {
        if rest[j] == b'(' {
            depth += 1;
        } else {
            depth -= 1;
            if depth == 0 {
                return i + j;
            }
        }
    }
    text.len()
}

pub fn own_name(text: &str, i: usize, end: usize) -> bool {
    let bytes = text.as_bytes();
    let mut j = i;
    while j > 0 && matches!(bytes[j - 1], b' ' | b'\t' | b'\n') {
        j -= 1;
    }
    if j > 0 && (matches!(bytes[j - 1], b'.' | b']' | b')' | b'>') || bytes[..j].ends_with(b"::")) {
        return false;
    }
    !bytes[end..].starts_with(b"::")
}

pub fn call_at(text: &str, end: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut j = end;
    while j < bytes.len() && matches!(bytes[j], b' ' | b'\t' | b'\n') {
        j += 1;
    }
    (bytes.get(j) == Some(&b'(')).then_some(j + 1)
}

pub fn matching_bracket(text: &str, at: usize, opener: u8, closer: u8, limit: usize) -> usize {
    let Some(inside) = text.as_bytes().get(at..limit.min(text.len())) else {
        return limit;
    };
    let mut depth = 0i64;
    for i in memchr2_iter(opener, closer, inside) {
        if inside[i] == opener {
            depth += 1;
        } else {
            depth -= 1;
            if depth == 0 {
                return at + i;
            }
        }
    }
    limit
}

pub fn skip_space(text: &str, at: usize, end: usize) -> usize {
    let bytes = text.as_bytes();
    let mut at = at;
    while at < end {
        let b = bytes[at];
        if b < 0x80 {
            if !is_space(b as char) {
                break;
            }
            at += 1;
        } else {
            match char_at(text, at) {
                Some(c) if is_space(c) => at += c.len_utf8(),
                _ => break,
            }
        }
    }
    at.min(text.len())
}

pub fn word_here(text: &str, at: usize, word: &str) -> bool {
    let bytes = text.as_bytes();
    if !bytes.get(at..).is_some_and(|rest| rest.starts_with(word.as_bytes())) {
        return false;
    }
    !char_before(text, at).is_some_and(is_word_char) && !char_at(text, at + word.len()).is_some_and(is_word_char)
}

pub(crate) fn name_before(text: &str, end: usize) -> Option<usize> {
    let start = word_start(text, end);
    text.as_bytes()[start..end].iter().position(|b| b.is_ascii_alphabetic() || *b == b'_').map(|i| start + i)
}

// Not partition_point: broken code gives unsorted lists, and then the result depends on these exact steps.
pub(crate) fn bisect_right<T>(items: &[T], at: usize, key: impl Fn(&T) -> usize) -> usize {
    let (mut lo, mut hi) = (0, items.len());
    while lo < hi {
        let mid = (lo + hi) / 2;
        if at < key(&items[mid]) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn words_and_spaces() {
        assert_eq!(first_word("ab1 c"), "ab1");
        assert_eq!(first_word("1a"), "");
        assert!(word_here("x return;", 2, "return"));
        assert!(!word_here("xreturn", 1, "return"));
        assert!(!word_here("éreturn", 1, "return"));
        assert!(!word_here("a", 9, "return"));
        assert_eq!(skip_space("a \u{a0}\u{1c}b", 1, 6), 5);
        assert_eq!(skip_space("a", 4, 1), 1);
    }

    #[test]
    fn brackets() {
        assert_eq!(paren_end("f(a(b)c)", 2), 7);
        assert_eq!(paren_end("f(a", 2), 3);
        assert_eq!(paren_end("f(", 9), 2);
        assert_eq!(matching_bracket("(a)b)", 0, b'(', b')', 5), 2);
        assert_eq!(matching_bracket("(a", 0, b'(', b')', 2), 2);
        assert_eq!(matching_bracket(")(a)", 0, b'(', b')', 4), 4);
    }

    #[test]
    fn names() {
        assert!(own_name("f(", 0, 1));
        assert!(!own_name("x. f(", 3, 4));
        assert!(!own_name("x::f(", 3, 4));
        assert!(!own_name("f::g", 0, 1));
        assert_eq!(call_at("f (", 1), Some(3));
        assert_eq!(call_at("f\r(", 1), None);
    }
}

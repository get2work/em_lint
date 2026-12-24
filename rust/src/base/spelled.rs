use super::statements::{starts_name, word_end};
use super::text::{byte_at, char_at, char_before};
use super::unicode::{is_space, is_word_char};

fn after_space(text: &str, mut at: usize) -> usize {
    while let Some(c) = char_at(text, at).filter(|&c| is_space(c)) {
        at += c.len_utf8();
    }
    at
}

fn access_around(text: &str, from: usize, dot: usize) -> Option<[usize; 4]> {
    let member = after_space(text, dot + 1);
    if !starts_name(byte_at(text, member)) {
        return None;
    }
    let name_end = from + text[from..dot].trim_end_matches(is_space).len();
    let mut start = name_end;
    while let Some(c) = char_before(text, start).filter(|&c| start > from && is_word_char(c)) {
        start -= c.len_utf8();
    }
    let start = start + text.as_bytes()[start..name_end].iter().position(|&b| starts_name(b))?;
    Some([start, name_end, member, word_end(text, member)])
}

/// The same as `MEMBER_ACCESS.find_iter`.
pub fn member_accesses(text: &str) -> impl Iterator<Item = [usize; 4]> + '_ {
    let mut from = 0;
    memchr::memchr_iter(b'.', text.as_bytes()).filter_map(move |dot| {
        let access = access_around(text, from, dot)?;
        from = access[3];
        Some(access)
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypedName {
    pub kind: (usize, usize),
    pub name: (usize, usize),
    end: usize,
}

/// The same as `TYPED_NAME.find_iter`.
pub fn typed_names(text: &str) -> impl Iterator<Item = TypedName> + '_ {
    let bytes = text.as_bytes();
    let mut at = 0;
    std::iter::from_fn(move || {
        while at < bytes.len() {
            let (byte, here) = (bytes[at], at);
            let starts_line = here == 0 || bytes[here - 1] == b'\n';
            let size = if byte < 0x80 { 1 } else { char_at(text, here).map_or(1, char::len_utf8) };
            let is_delimiter = matches!(byte, b'(' | b',' | b';' | b'{')
                || if byte < 0x80 { is_space(byte.into()) } else { char_at(text, here).is_some_and(is_space) };
            at += size;
            let found = starts_line.then(|| typed_name(text, here)).flatten();
            if let Some(found) = found.or_else(|| is_delimiter.then(|| typed_name(text, here + size)).flatten()) {
                at = found.end;
                return Some(found);
            }
        }
        None
    })
}

fn typed_name(text: &str, at: usize) -> Option<TypedName> {
    if !starts_name(byte_at(text, at)) {
        return None;
    }
    if text.as_bytes()[at..].starts_with(b"const") {
        let next = after_space(text, at + 5);
        if let Some(found) = (next > at + 5).then(|| name_after_type(text, next)).flatten() {
            return Some(found);
        }
    }
    name_after_type(text, at)
}

fn name_after_type(text: &str, at: usize) -> Option<TypedName> {
    let bytes = text.as_bytes();
    if !starts_name(byte_at(text, at)) {
        return None;
    }
    let mut end = word_end(text, at);
    while bytes[end..].starts_with(b"::") && starts_name(byte_at(text, end + 2)) {
        end = word_end(text, end + 2);
    }
    let open = after_space(text, end);
    if byte_at(text, open) != b'<' {
        return declared_name(text, at, end);
    }
    let stop = bytes[open..].iter().position(|b| matches!(b, b';' | b'{' | b'}' | b'(' | b')' | b'\n'));
    let list = &bytes[open..stop.map_or(bytes.len(), |size| open + size)];
    memchr::memrchr_iter(b'>', list).find_map(|close| declared_name(text, at, open + close + 1))
}

fn declared_name(text: &str, at: usize, type_end: usize) -> Option<TypedName> {
    let mark = after_space(text, type_end);
    let marks = (0..2).take_while(|k| matches!(byte_at(text, mark + k), b'*' | b'&')).count();
    let before = if marks == 0 { type_end } else { mark + marks };
    let start = after_space(text, before);
    if start == before || !starts_name(byte_at(text, start)) {
        return None;
    }
    let name_end = word_end(text, start);
    let next = after_space(text, name_end);
    let ends_here = next == text.len() || matches!(byte_at(text, next), b'=' | b';' | b',' | b')' | b'[' | b':' | b'{');
    let end = if ends_here { next } else { name_end + text[name_end..next].rfind('\n')? };
    Some(TypedName { kind: (at, type_end), name: (start, name_end), end })
}

#[cfg(test)]
mod tests {
    use super::super::patterns::{MEMBER_ACCESS, TYPED_NAME};
    use super::*;

    #[test]
    fn scans_agree_with_their_patterns() {
        const PARTS: [&str; 34] = [
            "a", "b1", "_x", "1", "9z", "const", "constx", " ", " ", " ", "  ", "\n", "\t", ".", ".", "::", ":", "<",
            ">", "*", "&", ",", ";", "(", ")", "{", "}", "[", "=", "\u{e9}", "\u{a0}", "\u{4e2d}", "\x1c", "int32 v",
        ];
        let mut seed = 7u64;
        let mut met = [0; 2];
        for round in 0..200_000 {
            let mut text = String::new();
            for _ in 0..round % 23 {
                seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
                text.push_str(PARTS[(seed >> 40) as usize % PARTS.len()]);
            }
            let spans = |pattern: &crate::base::Pattern| -> Vec<_> {
                let all = pattern.find_iter(&text);
                all.map(|m| (m.span(1).expect("group 1"), m.span(2).expect("group 2"), m.end())).collect()
            };
            let accesses: Vec<_> = member_accesses(&text).map(|[a, b, c, d]| ((a, b), (c, d), d)).collect();
            assert_eq!(accesses, spans(&MEMBER_ACCESS), "{text:?}");
            let names: Vec<_> = typed_names(&text).map(|one| (one.kind, one.name, one.end)).collect();
            assert_eq!(names, spans(&TYPED_NAME), "{text:?}");
            met[0] += accesses.len();
            met[1] += names.len();
        }
        assert!(met.iter().all(|&count| count > 5_000), "{met:?}");
    }
}

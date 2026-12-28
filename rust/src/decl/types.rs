use crate::base::{byte_at, char_at, is_space, trim_space, KEYWORDS};
use crate::flow::split_params;
use crate::syntax::scan::{has_ident, ident_end, is_ident};

pub fn type_tokens(text: &str) -> Vec<&str> {
    let (mut out, mut at) = (Vec::new(), 0);
    while let Some(c) = char_at(text, at) {
        let name = if text[at..].starts_with("::") { at + 2 } else { at };
        let end = match ident_end(text, name) {
            Some(mut end) => {
                while let Some(next) = text[end..].starts_with("::").then(|| ident_end(text, end + 2)).flatten() {
                    end = next;
                }
                end
            }
            None => at + c.len_utf8(),
        };
        if !is_space(c) {
            out.push(&text[at..end]);
        }
        at = end;
    }
    out
}

pub fn const_first<'a>(tokens: &[&'a str]) -> Vec<&'a str> {
    let mut out: Vec<&str> = Vec::with_capacity(tokens.len());
    for &token in tokens {
        if token != "const" || !out.last().is_some_and(|&last| last == ">" || has_ident(last)) {
            out.push(token);
            continue;
        }
        let (mut at, mut depth) = (out.len() - 1, 0i64);
        while at > 0 {
            depth += (out[at] == ">") as i64 - (out[at] == "<") as i64;
            if depth == 0 && out[at] != "<" {
                break;
            }
            at -= 1;
        }
        if out[at] != "const" && (at == 0 || out[at - 1] != "const") {
            out.insert(at, "const");
        }
    }
    out
}

fn before_default(part: &str) -> &str {
    part.split('=').next().unwrap_or("")
}

pub fn param_types(params: &str) -> Vec<String> {
    let mut types = Vec::new();
    for part in split_params(params, true, false) {
        let part = trim_space(before_default(part));
        if part.is_empty() {
            continue;
        }
        let mut last = part.len();
        while let Some(c) = part[..last].chars().next_back().filter(|&c| !is_space(c) && c != '*' && c != '&') {
            last -= c.len_utf8();
        }
        let name = &part[last..];
        let kept = if last > 0 && is_ident(name) && !KEYWORDS.contains(name) { &part[..last] } else { part };
        types.push(kept.chars().filter(|&c| !is_space(c)).collect());
    }
    types
}

pub fn signature_types(params: &str) -> Vec<String> {
    if !params.contains("const") {
        return param_types(params);
    }
    let mut types = Vec::new();
    for part in split_params(params, true, false) {
        let mut tokens = type_tokens(before_default(part));
        let Some((&last, before)) = tokens.split_last() else { continue };
        if is_ident(last) && !KEYWORDS.contains(last) && before.iter().any(|&token| token != "const") {
            tokens.pop();
        }
        let tokens = const_first(&tokens);
        let kept = match tokens.split_last() {
            Some((&"const", rest)) => rest,
            Some((&last, _)) if tokens[0] == "const" && (last == ">" || has_ident(last)) => &tokens[1..],
            _ => &tokens[..],
        };
        types.push(kept.concat());
    }
    types
}

pub fn split_declarators(statement: &str) -> Vec<(&str, &str)> {
    let (mut out, mut depth, mut start) = (Vec::new(), 0usize, 0);
    for (i, b) in statement.bytes().enumerate() {
        match b {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b')' | b']' | b'}' | b'>' => depth = depth.saturating_sub(1),
            b',' if depth == 0 => {
                out.extend(declarator(&statement[start..i]));
                start = i + 1;
            }
            _ => {}
        }
    }
    out.extend(declarator(&statement[start..]));
    out
}

fn declarator(part: &str) -> Option<(&str, &str)> {
    // `close` is kept: `a[a[a[` would be searched to its end at every name.
    let (mut at, mut close) = (0, 0);
    while at < part.len() {
        let Some(end) = ident_end(part, at) else {
            at += 1;
            while !part.is_char_boundary(at) {
                at += 1;
            }
            continue;
        };
        let mut next = skip_spaces(part, end);
        if byte_at(part, next) == b'[' {
            if close < next {
                close = memchr::memchr(b']', &part.as_bytes()[next..]).map_or(part.len(), |i| next + i);
            }
            if close < part.len() {
                next = skip_spaces(part, close + 1);
            }
        }
        if byte_at(part, next) == b'=' {
            return Some((&part[at..end], &part[next + 1..]));
        }
        at = end;
    }
    None
}

pub(super) fn skip_spaces(text: &str, at: usize) -> usize {
    crate::flow::skip_space(text, at, text.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tokens() {
        assert_eq!(type_tokens("::a::b<int32 const>*:x"), ["::a::b", "<", "int32", "const", ">", "*", ":", "x"]);
        assert_eq!(type_tokens("1abc é ::1"), ["1", "abc", "é", ":", ":", "1"]);
        assert_eq!(type_tokens("a::"), ["a", ":", ":"]);
    }

    #[test]
    fn const_moves_before_its_type() {
        assert_eq!(const_first(&["w_t", "const", "*"]), ["const", "w_t", "*"]);
        assert_eq!(const_first(&["w_t", "*", "const"]), ["w_t", "*", "const"]);
        assert_eq!(const_first(&["v", "<", "a", ">", "const"]), ["const", "v", "<", "a", ">"]);
        assert_eq!(const_first(&["const", "w_t", "const"]), ["const", "w_t"]);
    }

    #[test]
    fn signatures() {
        assert_eq!(param_types("int32 a, const w_t* b = 0, f32"), ["int32", "constw_t*", "f32"]);
        assert_eq!(param_types("w_t*p, int32"), ["w_t*", "int32"]);
        assert_eq!(signature_types("w_t const* a, const int64 n, w_t* const p"), ["constw_t*", "int64", "w_t*"]);
    }

    #[test]
    fn declarators() {
        assert_eq!(split_declarators("const int32 A = f(1, 2), B[3] = {1, 2}"), [("A", " f(1, 2)"), ("B", " {1, 2}")]);
        assert!(split_declarators("int32 a, b").is_empty());
    }
}

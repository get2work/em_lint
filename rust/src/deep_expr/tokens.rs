use crate::base::{is_space, is_word_char, lex, LexKind};

const MAX_CHARS: usize = 16384;
const MAX_QUOTES: usize = 256;
const MAX_TOKENS: usize = 1024;
const UNPAIRED: u32 = u32::MAX;

pub struct Tokens<'t> {
    pub tokens: Vec<&'t str>,
    pub starts: Vec<usize>,
    ends: Vec<u32>,
}

impl<'t> Tokens<'t> {
    pub fn end_of(&self, opening: usize) -> Option<usize> {
        self.ends.get(opening).filter(|&&end| end != UNPAIRED).map(|&end| end as usize)
    }

    pub(super) fn at(&self, i: usize) -> &'t str {
        self.tokens.get(i).copied().unwrap_or("")
    }
}

pub(super) fn longer_than(text: &str, limit: usize) -> bool {
    text.len() > limit && crate::base::char_count(text) > limit
}

pub(super) fn over_budget(text: &str) -> bool {
    longer_than(text, MAX_CHARS) || text.bytes().filter(|&b| b == b'\'').count() > MAX_QUOTES
}

pub fn dexpr_tokens(text: &str) -> Option<Tokens<'_>> {
    if over_budget(text) {
        return None;
    }
    let mut tokens: Vec<&str> = Vec::with_capacity(16);
    let mut starts: Vec<usize> = Vec::with_capacity(16);
    for (kind, mut a, b) in lex(text).ok()? {
        match kind {
            LexKind::Literal => {
                if let (Some(&prefix), Some(&start)) = (tokens.last(), starts.last()) {
                    if matches!(prefix, "L" | "R" | "LR") && start + prefix.len() == a {
                        tokens.pop();
                        starts.pop();
                        a = start;
                    }
                }
                starts.push(a);
                tokens.push(&text[a..b]);
            }
            LexKind::Code => {
                let mut at = a;
                while let Some(c) = text[at..b].chars().next() {
                    if is_space(c) {
                        at += c.len_utf8();
                        continue;
                    }
                    let end = at + token_len(&text[at..b], c);
                    starts.push(at);
                    tokens.push(&text[at..end]);
                    at = end;
                }
            }
            LexKind::Comment => {}
        }
        if tokens.len() > MAX_TOKENS {
            return None;
        }
    }
    let mut ends = vec![UNPAIRED; tokens.len()];
    let mut open = Vec::new();
    for (i, &token) in tokens.iter().enumerate() {
        let opening = match token {
            "(" | "[" | "{" => {
                open.push(i);
                continue;
            }
            ")" => "(",
            "]" => "[",
            "}" => "{",
            _ => continue,
        };
        let start = open.pop().filter(|&start| tokens[start] == opening)?;
        ends[start] = i as u32;
    }
    if !open.is_empty() {
        return None;
    }
    tokens.extend(["", ""]);
    Some(Tokens { tokens, starts, ends })
}

pub(super) fn ident_len(text: &str) -> usize {
    if !text.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
        return 0;
    }
    text.find(|c| !is_word_char(c)).unwrap_or(text.len())
}

fn token_len(text: &str, first: char) -> usize {
    let b = text.as_bytes();
    if first.is_ascii_alphabetic() || first == '_' {
        return ident_len(text);
    }
    if first.is_ascii_digit() || (first == '.' && b.get(1).is_some_and(u8::is_ascii_digit)) {
        return number_len(text);
    }
    match b {
        [b'<', b'=', b'>', ..] | [b'<', b'<', b'=', ..] | [b'>', b'>', b'=', ..] => 3,
        [b':', b':', ..] | [b'-', b'>', ..] | [b'+', b'+', ..] | [b'-', b'-', ..] => 2,
        [b'&', b'&', ..] | [b'|', b'|', ..] | [b'<', b'<', ..] => 2,
        [b'<' | b'>' | b'!' | b'=' | b'+' | b'*' | b'/' | b'%' | b'&' | b'^' | b'|' | b'-', b'=', ..] => 2,
        // No `>>`: only the parser knows whether two `>` close template arguments.
        _ => first.len_utf8(),
    }
}

fn number_len(text: &str) -> usize {
    let mut at = 1 + usize::from(text.starts_with('.'));
    while let Some(c) = text[at..].chars().next() {
        let signed = matches!(c, 'e' | 'E' | 'p' | 'P') && text[at + 1..].starts_with(['+', '-']);
        if !signed && !is_word_char(c) && c != '.' && c != '\'' {
            break;
        }
        at += c.len_utf8() + usize::from(signed);
    }
    at
}

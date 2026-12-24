use std::borrow::Cow;

use crate::base::{
    byte_at, char_at, char_before, is_space, is_word_char, word_end, word_sites, word_start, Unit, Word,
};
use crate::flow::skip_space;

pub fn in_directive(unit: &Unit, at: usize) -> bool {
    unit.line(unit.line_of(at)).starts_with('#')
}

pub fn last_word(text: &str) -> &str {
    &text[word_start(text, text.len())..]
}

pub fn starts_name(word: &str) -> bool {
    word.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

pub fn chars_forward(text: &str, at: usize, count: usize) -> usize {
    text[at..].char_indices().nth(count).map_or(text.len(), |(i, _)| at + i)
}

pub fn space_start(text: &str, mut end: usize) -> usize {
    while let Some(c) = char_before(text, end).filter(|&c| is_space(c)) {
        end -= c.len_utf8();
    }
    end
}

pub fn names_in(text: &str, start: usize, end: usize) -> impl Iterator<Item = Word<'_>> {
    let text = &text[..end.min(text.len())];
    // Unlike `identifiers`, IDENT also finds the tail of a word that starts with a digit: `0x10` holds `x10`.
    word_sites(text, |_| true, start).filter_map(|word| {
        let skipped = word.text.find(|c: char| c.is_ascii_alphabetic() || c == '_')?;
        Some(Word { start: word.start + skipped, text: &word.text[skipped..] })
    })
}

/// `name` is a slice of `unit.text`, which masks a literal with one `0` per byte; messages show one per character.
pub fn shown<'u>(unit: &Unit, name: &'u str) -> Cow<'u, str> {
    let at = (name.as_ptr() as usize).wrapping_sub(unit.text.as_ptr() as usize);
    match unit.source_text.get(at..at.wrapping_add(name.len())) {
        Some(source) if source != name && !source.is_ascii() => {
            source.char_indices().map(|(k, c)| if unit.in_literal(at + k) { '0' } else { c }).collect()
        }
        _ => Cow::Borrowed(name),
    }
}

fn names_a_scope(text: &str, end: usize) -> bool {
    let start = word_start(text, end);
    starts_name(&text[start..end]) && !text[..start].ends_with(':')
}

fn has_plain_scope(text: &str, colons: usize) -> bool {
    let end = space_start(text, colons);
    if !text[..end].ends_with('>') {
        return names_a_scope(text, end);
    }
    for (i, b) in text.as_bytes()[..end].iter().enumerate().rev() {
        match b {
            b'<' if names_a_scope(text, space_start(text, i)) => return true,
            b';' | b'{' | b'}' | b'(' | b')' => return false,
            _ => {}
        }
    }
    false
}

/// Whether an OUT_OF_LINE match ends at this `(`: the pattern itself takes quadratic time.
pub fn ends_qualified_name(text: &str, paren: usize) -> bool {
    let end = space_start(text, paren);
    let mut start = end;
    while let Some(c) = char_before(text, start).filter(|&c| c == ':' || is_word_char(c)) {
        start -= c.len_utf8();
    }
    let run = &text[start..end];
    if let Some(name) = run.strip_prefix("::") {
        return starts_name(name) && has_plain_scope(text, start);
    }
    if !starts_name(run) {
        return false;
    }
    if run.split_once(':').and_then(|(_, rest)| rest.strip_prefix(':')).is_some_and(starts_name) {
        return true;
    }
    let before = text[..start].strip_suffix('~').unwrap_or(&text[..start]);
    let colons = space_start(text, before.len());
    text[..colons].ends_with("::") && has_plain_scope(text, colons - 2)
}

fn declared_name(text: &str, at: usize) -> Option<(&str, usize)> {
    let mut start = at;
    while let Some(c) = char_at(text, start).filter(|&c| is_space(c) || matches!(c, '*' | '&')) {
        start += c.len_utf8();
    }
    let name = &text[start..word_end(text, start)];
    let end = skip_space(text, start + name.len(), text.len());
    let ends = matches!(byte_at(text, end), b'=' | b';' | b',' | b')' | b'[' | b'{' | b'(' | b':');
    (start > at && ends && starts_name(name)).then_some((name, end))
}

/// The groups of `(?<![\w.>:])([A-Za-z_][\w:]*)(?:\s*<[^;{}()]*>)?[\s*&]+([A-Za-z_]\w*)\s*(?=[=;,)\[{(:])`, which
/// takes quadratic time as a pattern. The `>` it ends at is the same for every `<` of a stretch without `;{}()`.
pub fn declarator_shapes(text: &str) -> Vec<(&str, &str)> {
    let (bytes, mut out, mut at) = (text.as_bytes(), Vec::new(), 0);
    let (mut stretch, mut closer) = (0, None);
    while let Some(c) = char_at(text, at) {
        if !is_word_char(c) {
            at += c.len_utf8();
            continue;
        }
        let start = at;
        at = word_end(text, at);
        if !starts_name(&text[start..at]) || text[..start].ends_with(['.', '>', ':']) {
            continue;
        }
        let mut end = at;
        while let Some(c) = char_at(text, end).filter(|&c| c == ':' || is_word_char(c)) {
            end += c.len_utf8();
        }
        let open = skip_space(text, end, text.len());
        let found = if byte_at(text, open) != b'<' {
            declared_name(text, end)
        } else {
            if open >= stretch {
                stretch = bytes[open..]
                    .iter()
                    .position(|b| matches!(b, b';' | b'{' | b'}' | b'(' | b')'))
                    .map_or(text.len(), |k| open + k);
                let closers = text[open..stretch].rmatch_indices('>');
                closer = closers.map(|(k, _)| open + k).find_map(|k| Some((k, declared_name(text, k + 1)?)));
            }
            closer.filter(|&(k, _)| k > open).map(|(_, found)| found)
        };
        if let Some((name, stop)) = found {
            out.push((&text[start..end], name));
            at = stop;
        }
    }
    out
}

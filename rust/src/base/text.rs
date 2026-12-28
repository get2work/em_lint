use std::borrow::Cow;
use std::fmt::Write;
use std::ops::Deref;

use super::cache::{Cache, Shared};
use super::unicode::{is_printable, is_space, is_word_char};

pub trait TextIndex: Send + Sync + 'static {
    const BRACKETS_ONLY: bool = false;

    fn build(text: &Text) -> Self;
}

#[derive(Default)]
pub struct Text {
    text: String,
    wide: Shared<[usize]>,
    indexes: Cache,
    bracket_indexes: Shared<Cache>,
}

impl Text {
    pub fn new(text: impl Into<String>) -> Text {
        Text { text: text.into(), ..Text::default() }
    }

    pub(super) fn masked(text: String, wide: Vec<usize>) -> Text {
        Text { text, wide: wide.into(), ..Text::default() }
    }

    pub fn with_brackets_of(text: impl Into<String>, source: &Text) -> Text {
        Text {
            text: text.into(),
            wide: Shared::clone(&source.wide),
            indexes: Cache::default(),
            bracket_indexes: Shared::clone(&source.bracket_indexes),
        }
    }

    fn wide_between(&self, start: usize, end: usize) -> &[usize] {
        let from = self.wide.partition_point(|&at| at < start);
        let to = self.wide.partition_point(|&at| at < end);
        &self.wide[from..to.max(from)]
    }

    /// A masked literal has one `0` per byte. This is a part of the text with one `0` per character, to print or compare.
    pub fn shown<'t>(&self, part: &'t str) -> Cow<'t, str> {
        let start = (part.as_ptr() as usize).wrapping_sub(self.text.as_ptr() as usize);
        if self.wide.is_empty() || start >= self.text.len() {
            return Cow::Borrowed(part);
        }
        let (mut out, mut last) = (String::new(), 0);
        for &at in self.wide_between(start, start + part.len()) {
            out.push_str(&part[last..at - start]);
            last = at - start + 1;
        }
        if last == 0 {
            return Cow::Borrowed(part);
        }
        out.push_str(&part[last..]);
        Cow::Owned(out)
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }

    pub fn index<T: TextIndex>(&self) -> &T {
        let cache = if T::BRACKETS_ONLY { &*self.bracket_indexes } else { &self.indexes };
        cache.get_or_build(|| T::build(self))
    }
}

impl Deref for Text {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

#[inline]
pub fn slice(text: &str, start: usize, end: usize) -> &str {
    let end = end.min(text.len());
    if start >= end {
        return "";
    }
    match text.get(start..end) {
        Some(part) => part,
        None => &text[floor_boundary(text, start)..floor_boundary(text, end)],
    }
}

fn floor_boundary(text: &str, mut at: usize) -> usize {
    while !text.is_char_boundary(at) {
        at -= 1;
    }
    at
}

#[inline]
pub fn byte_at(text: &str, at: usize) -> u8 {
    text.as_bytes().get(at).copied().unwrap_or(0)
}

#[inline]
pub fn char_at(text: &str, at: usize) -> Option<char> {
    match text.as_bytes().get(at) {
        Some(&b) if b < 0x80 => Some(b as char),
        Some(_) => text.get(at..)?.chars().next(),
        None => None,
    }
}

#[inline]
pub fn char_before(text: &str, at: usize) -> Option<char> {
    match text.as_bytes().get(at.checked_sub(1)?) {
        Some(&b) if b < 0x80 => Some(b as char),
        _ => text.get(..at)?.chars().next_back(),
    }
}

pub trait Characters {
    fn chars_back(&self, at: usize, count: usize) -> usize;
}

impl Characters for str {
    fn chars_back(&self, at: usize, count: usize) -> usize {
        let start = at.saturating_sub(count);
        if self.as_bytes()[start..at].is_ascii() {
            return start;
        }
        self[..at].char_indices().rev().nth(count.max(1) - 1).map_or(0, |(i, _)| i)
    }
}

impl Characters for Text {
    fn chars_back(&self, at: usize, count: usize) -> usize {
        let (mut start, mut missing) = (at, count);
        while missing > 0 && start > 0 {
            let end = start;
            start = self.text.chars_back(end, missing);
            missing = self.wide_between(start, end).len();
        }
        start
    }
}

pub fn chars_back(text: &(impl Characters + ?Sized), at: usize, count: usize) -> usize {
    text.chars_back(at, count)
}

pub fn char_count(text: &str) -> usize {
    if text.is_ascii() {
        text.len()
    } else {
        text.chars().count()
    }
}

#[inline]
pub fn word_start(text: &str, end: usize) -> usize {
    let mut at = end;
    while let Some(c) = char_before(text, at).filter(|&c| is_word_char(c)) {
        at -= c.len_utf8();
    }
    at
}

pub fn trim_space(text: &str) -> &str {
    text.trim_matches(is_space)
}

pub fn trim_space_start(text: &str) -> &str {
    text.trim_start_matches(is_space)
}

pub fn trim_space_end(text: &str) -> &str {
    text.trim_end_matches(is_space)
}

pub fn split_space(text: &str) -> impl Iterator<Item = &str> {
    text.split(is_space).filter(|part| !part.is_empty())
}

pub fn without_spaces(text: &str) -> String {
    split_space(text).collect()
}

pub fn push_escape(out: &mut String, c: char) {
    let code = u32::from(c);
    let _ = match code {
        0..=0xff => write!(out, "\\x{code:02x}"),
        0x100..=0xffff => write!(out, "\\u{code:04x}"),
        _ => write!(out, "\\U{code:08x}"),
    };
}

pub fn repr(text: &str) -> String {
    let quote = if text.contains('\'') && !text.contains('"') { '"' } else { '\'' };
    let mut out = String::with_capacity(text.len() + 2);
    out.push(quote);
    for c in text.chars() {
        match c {
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\\' => out.push_str("\\\\"),
            c if c == quote => out.extend(['\\', c]),
            c if is_printable(c) => out.push(c),
            c => push_escape(&mut out, c),
        }
    }
    out.push(quote);
    out
}

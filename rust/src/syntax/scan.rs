use memchr::memmem;

use crate::base::{byte_at, char_at, char_before, is_space, is_word_char, word_end};
use crate::flow::matching_bracket;

pub fn ident_end(text: &str, at: usize) -> Option<usize> {
    let first = byte_at(text, at);
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return None;
    }
    Some(word_end(text, at))
}

pub fn is_ident(text: &str) -> bool {
    ident_end(text, 0) == Some(text.len())
}

pub fn has_ident(text: &str) -> bool {
    text.bytes().any(|b| b.is_ascii_alphabetic() || b == b'_')
}

pub fn space_start(text: &str, end: usize) -> usize {
    text[..end].trim_end_matches(is_space).len()
}

pub fn after_word(text: &str, at: usize) -> bool {
    char_before(text, at).is_some_and(is_word_char)
}

pub fn before_word(text: &str, at: usize) -> bool {
    char_at(text, at).is_some_and(is_word_char)
}

pub fn word_offsets<'t>(text: &'t str, word: &'t str, start: usize, end: usize) -> impl Iterator<Item = usize> + 't {
    memmem::find_iter(&text.as_bytes()[start..end], word)
        .map(move |i| start + i)
        .filter(move |&i| !after_word(text, i) && (i + word.len() == end || !before_word(text, i + word.len())))
}

pub struct Closers<'t> {
    text: &'t str,
    opener: u8,
    closer: u8,
    read: usize,
    pairs: Option<Vec<(usize, usize)>>,
}

impl<'t> Closers<'t> {
    pub fn new(text: &'t str, opener: u8, closer: u8) -> Self {
        Closers { text, opener, closer, read: 0, pairs: None }
    }

    pub fn get(&mut self, at: usize) -> usize {
        if self.pairs.is_none() && self.read > self.text.len() {
            self.pairs = Some(self.index());
        }
        match &self.pairs {
            None => {
                let end = matching_bracket(self.text, at, self.opener, self.closer, self.text.len());
                self.read += end - at;
                end
            }
            Some(pairs) => match pairs.binary_search_by_key(&at, |&(open, _)| open) {
                Ok(k) => pairs[k].1,
                Err(_) => self.text.len(),
            },
        }
    }

    fn index(&self) -> Vec<(usize, usize)> {
        let (mut pairs, mut stack) = (Vec::new(), Vec::new());
        for i in memchr::memchr2_iter(self.opener, self.closer, self.text.as_bytes()) {
            if self.text.as_bytes()[i] == self.opener {
                stack.push(pairs.len());
                pairs.push((i, self.text.len()));
            } else if let Some(k) = stack.pop() {
                let pair: &mut (usize, usize) = &mut pairs[k];
                pair.1 = i;
            }
        }
        pairs
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closers_agree_with_and_without_an_index() {
        let text = "{a{b}}}{{c}{";
        let mut plain = Closers::new(text, b'{', b'}');
        let mut indexed = Closers::new(text, b'{', b'}');
        indexed.read = text.len() + 1;
        for (at, _) in text.match_indices('{') {
            plain.read = 0;
            assert_eq!(plain.get(at), indexed.get(at), "{at}");
        }
    }

    #[test]
    fn words() {
        let text = "auto autos xauto (auto) éauto auto";
        assert_eq!(word_offsets(text, "auto", 0, text.len()).collect::<Vec<_>>(), [0, 18, text.len() - 4]);
        assert_eq!(word_offsets(text, "auto", 5, 9).collect::<Vec<_>>(), [5]);
    }
}

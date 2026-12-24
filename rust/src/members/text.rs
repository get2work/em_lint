use memchr::memmem;

use crate::base::{char_at, char_before, is_word_char};

pub(super) fn find_word(text: &str, word: &str, start: usize, end: usize) -> Option<usize> {
    let end = end.min(text.len());
    let finder = memmem::Finder::new(word);
    let mut from = start;
    while from < end {
        let at = from + finder.find(&text.as_bytes()[from..end])?;
        let stop = at + word.len();
        let follows = stop < end && char_at(text, stop).is_some_and(is_word_char);
        if !follows && !char_before(text, at).is_some_and(is_word_char) {
            return Some(at);
        }
        from = at + 1;
    }
    None
}

#[cfg(test)]
mod tests {
    use super::find_word;

    #[test]
    fn whole_words() {
        assert_eq!(find_word("av v1 v", "v", 0, 7), Some(6));
        assert_eq!(find_word("v1", "v", 0, 1), Some(0));
        assert_eq!(find_word("év v", "v", 0, 5), Some(4));
        assert_eq!(find_word("av", "v", 1, 2), None);
        assert_eq!(find_word("v", "v", 3, 9), None);
    }
}

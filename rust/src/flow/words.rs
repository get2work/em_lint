use crate::base::{is_word_char, word_end, HashMap, Text, TextIndex, Word};

pub struct WordIndex {
    ids: HashMap<Box<str>, u32>,
    ends: Vec<u32>,
    sites: Vec<Site>,
    tails: HashMap<Box<str>, Vec<Site>>,
}

#[derive(Clone, Copy, Default)]
struct Site {
    at: u32,
    nested: bool,
}

pub fn word_index(text: &Text) -> &WordIndex {
    text.index()
}

fn names_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

impl TextIndex for WordIndex {
    fn build(text: &Text) -> WordIndex {
        let bytes = text.as_bytes();
        let mut ids: HashMap<Box<str>, u32> = HashMap::default();
        let mut tails: HashMap<Box<str>, Vec<Site>> = HashMap::default();
        let (mut found, mut counts): (Vec<(u32, Site)>, Vec<u32>) = (Vec::new(), Vec::new());
        let (mut at, mut depth) = (0, 0usize);
        while let Some(&b) = bytes.get(at) {
            let is_word = if b.is_ascii() {
                names_start(b) || b.is_ascii_digit()
            } else {
                text[at..].chars().next().is_some_and(is_word_char)
            };
            if !is_word {
                match b {
                    b'(' | b'[' | b'{' => depth += 1,
                    b')' | b']' | b'}' => depth = depth.saturating_sub(1),
                    _ => {}
                }
                at += if b.is_ascii() { 1 } else { text[at..].chars().next().map_or(1, char::len_utf8) };
                continue;
            }
            let start = at;
            at += bytes[at..].iter().take_while(|&&b| names_start(b) || b.is_ascii_digit()).count();
            if bytes.get(at).is_some_and(|b| !b.is_ascii()) {
                at = word_end(text, at);
            }
            let word = &text[start..at];
            let site = Site { at: start as u32, nested: depth > 0 };
            let id = ids.get(word).copied().unwrap_or_else(|| {
                counts.push(0);
                ids.insert(word.into(), counts.len() as u32 - 1);
                counts.len() as u32 - 1
            });
            counts[id as usize] += 1;
            found.push((id, site));
            if !names_start(b) {
                if let Some(skipped) = word.bytes().position(names_start) {
                    let site = Site { at: (start + skipped) as u32, ..site };
                    tails.entry(word[skipped..].into()).or_default().push(site);
                }
            }
        }
        let mut ends = counts;
        let mut next = Vec::with_capacity(ends.len());
        let mut sum = 0;
        for count in &mut ends {
            next.push(sum);
            sum += *count;
            *count = sum;
        }
        let mut sites = vec![Site::default(); found.len()];
        for (id, site) in found {
            let slot = &mut next[id as usize];
            sites[*slot as usize] = site;
            *slot += 1;
        }
        WordIndex { ids, ends, sites, tails }
    }
}

impl WordIndex {
    fn of_word(&self, word: &str) -> &[Site] {
        let Some(&id) = self.ids.get(word) else { return &[] };
        let start = id.checked_sub(1).map_or(0, |before| self.ends[before as usize]);
        &self.sites[start as usize..self.ends[id as usize] as usize]
    }

    fn of_name(&self, name: &str) -> impl Iterator<Item = Site> + '_ {
        let (mut words, mut tails) = (self.of_word(name).iter().copied().peekable(), None);
        if name.as_bytes().first().is_some_and(|&b| names_start(b)) {
            tails = self.tails.get(name);
        }
        let mut tails = tails.into_iter().flatten().copied().peekable();
        std::iter::from_fn(move || match (words.peek(), tails.peek()) {
            (Some(word), Some(tail)) if tail.at < word.at => tails.next(),
            (Some(_), _) => words.next(),
            _ => tails.next(),
        })
    }

    pub fn sites(&self, word: &str) -> impl Iterator<Item = usize> + '_ {
        self.of_word(word).iter().map(|site| site.at as usize)
    }

    pub fn sites_between(&self, word: &str, from: usize, to: usize) -> impl Iterator<Item = usize> + '_ {
        let sites = self.of_word(word);
        let sites = &sites[sites.partition_point(|site| (site.at as usize) < from)..];
        sites.iter().map(|site| site.at as usize).take_while(move |&at| at < to)
    }

    /// What `names_in` finds: `0x10` also holds `x10`.
    pub fn name_sites(&self, name: &str) -> impl Iterator<Item = usize> + '_ {
        self.of_name(name).map(|site| site.at as usize)
    }

    pub fn nested_name_sites(&self, name: &str) -> impl Iterator<Item = usize> + '_ {
        self.of_name(name).filter(|site| site.nested).map(|site| site.at as usize)
    }

    pub fn sites_of_all<'t, 'n>(&self, text: &'t str, words: impl IntoIterator<Item = &'n str>) -> Vec<Word<'t>> {
        let words = words.into_iter();
        in_order(words.flat_map(|word| self.of_word(word).iter().map(|site| at_site(text, *site, word.len()))))
    }

    pub fn name_sites_of_all<'t, 'n>(&self, text: &'t str, names: impl IntoIterator<Item = &'n str>) -> Vec<Word<'t>> {
        let names = names.into_iter();
        in_order(names.flat_map(|name| self.of_name(name).map(|site| at_site(text, site, name.len()))))
    }
}

fn at_site(text: &str, site: Site, size: usize) -> Word<'_> {
    let start = site.at as usize;
    Word { start, text: &text[start..start + size] }
}

fn in_order<'t>(words: impl Iterator<Item = Word<'t>>) -> Vec<Word<'t>> {
    let mut out: Vec<Word> = words.collect();
    out.sort_unstable_by_key(|word| word.start);
    out
}

#[cfg(all(test, feature = "names"))]
mod tests {
    use super::*;
    use crate::base::{word_sites, Unit};
    use crate::names::name_sites;

    #[test]
    fn finds_what_a_search_of_the_text_finds() {
        let source = "int a = b(a, 0x10, x10); a_b é éa a.a 1a 12 aé (a[a{a}]) ) a \u{a0}a a";
        let unit = Unit::new(source, "a.em").expect("readable");
        let (text, index) = (&unit.text, word_index(&unit.text));
        let words: Vec<_> = word_sites(text, |_| true, 0).collect();
        for word in &words {
            let wanted: Vec<_> = words.iter().filter(|one| one.text == word.text).map(|one| one.start).collect();
            assert_eq!(index.sites(word.text).collect::<Vec<_>>(), wanted, "{}", word.text);
        }
        for (name, wanted) in name_sites(text, 0, text.len()) {
            assert_eq!(index.name_sites(name).collect::<Vec<_>>(), wanted, "{name}");
        }
        let all = index.sites_of_all(text, ["a", "b", "nope"]);
        let wanted: Vec<_> =
            words.iter().filter(|word| matches!(word.text, "a" | "b")).map(|word| word.start).collect();
        assert_eq!(all.iter().map(|word| word.start).collect::<Vec<_>>(), wanted);
        let nested: Vec<_> = index.nested_name_sites("a").map(|at| at - text.find('(').unwrap_or(0)).collect();
        assert_eq!(nested.first(), Some(&1));
        assert_eq!(nested.len(), 4);
    }
}

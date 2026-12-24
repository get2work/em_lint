use super::text::{Text, TextIndex};

pub struct BracketPairs {
    opens: Vec<usize>,
    closes: Vec<Option<usize>>,
}

pub(super) fn is_bracket(byte: u8) -> bool {
    matches!(byte, b'(' | b')' | b'[' | b']' | b'{' | b'}')
}

pub fn pairs_with(open: u8, close: u8) -> bool {
    matches!((open, close), (b'(', b')') | (b'[', b']') | (b'{', b'}'))
}

impl TextIndex for BracketPairs {
    const BRACKETS_ONLY: bool = true;

    fn build(text: &Text) -> BracketPairs {
        let (mut opens, mut closes, mut stack) = (Vec::new(), Vec::new(), Vec::new());
        for (at, ch) in text.bytes().enumerate() {
            if !is_bracket(ch) {
                continue;
            }
            if matches!(ch, b'(' | b'[' | b'{') {
                stack.push((ch, opens.len()));
                opens.push(at);
                closes.push(None);
            } else if let Some(&(open, k)) = stack.last() {
                if pairs_with(open, ch) {
                    closes[k] = Some(at);
                    stack.pop();
                }
            }
        }
        BracketPairs { opens, closes }
    }
}

impl BracketPairs {
    pub fn get(&self, at: usize) -> Option<usize> {
        self.opens.binary_search(&at).ok().and_then(|k| self.closes[k])
    }

    pub fn iter(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.opens.iter().zip(&self.closes).filter_map(|(&open, &close)| Some((open, close?)))
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpanIndex {
    pub starts: Vec<usize>,
    pub ends: Vec<usize>,
}

pub fn span_index(spans: impl IntoIterator<Item = (usize, usize)>) -> SpanIndex {
    let (starts, ends) = spans.into_iter().unzip();
    SpanIndex { starts, ends }
}

pub fn merge_spans(spans: impl IntoIterator<Item = (usize, usize)>) -> Vec<(usize, usize)> {
    let mut spans: Vec<_> = spans.into_iter().collect();
    spans.sort_unstable();
    let mut out: Vec<(usize, usize)> = Vec::new();
    for (a, b) in spans {
        match out.last_mut() {
            Some(last) if a <= last.1 => last.1 = last.1.max(b),
            _ => out.push((a, b)),
        }
    }
    out
}

/// Python's own steps: on a list that is not sorted, `partition_point` can end elsewhere.
pub fn bisect<T>(items: &[T], before: impl Fn(&T) -> bool) -> usize {
    let (mut low, mut high) = (0, items.len());
    while low < high {
        let middle = (low + high) / 2;
        if before(&items[middle]) {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

pub fn in_span(index: &SpanIndex, at: usize) -> bool {
    let k = bisect(&index.starts, |&start| start <= at);
    k > 0 && at < index.ends[k - 1]
}

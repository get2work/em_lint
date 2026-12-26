use std::cell::OnceCell;
use std::marker::PhantomData;

use super::maps::HashMap;
use super::text::{Text, TextIndex};

const NEAR: usize = 256;
const NONE: u32 = u32::MAX;

pub(super) trait Pair: 'static {
    const OPEN: u8;
    const CLOSE: u8;
    const BRACKET: bool = true;
}

pub(super) struct Round;
pub(super) struct Square;
pub(super) struct Curly;
pub(super) struct Angle;

impl Pair for Round {
    const OPEN: u8 = b'(';
    const CLOSE: u8 = b')';
}

impl Pair for Square {
    const OPEN: u8 = b'[';
    const CLOSE: u8 = b']';
}

impl Pair for Curly {
    const OPEN: u8 = b'{';
    const CLOSE: u8 = b'}';
}

impl Pair for Angle {
    const OPEN: u8 = b'<';
    const CLOSE: u8 = b'>';
    const BRACKET: bool = false;
}

struct Partners<P> {
    list: Vec<(u32, u32)>,
    pair: PhantomData<fn() -> P>,
}

impl<P: Pair> TextIndex for Partners<P> {
    const BRACKETS_ONLY: bool = P::BRACKET;

    fn build(text: &Text) -> Self {
        let (mut list, mut stack) = (Vec::new(), Vec::new());
        for at in memchr::memchr2_iter(P::OPEN, P::CLOSE, text.as_bytes()) {
            if text.as_bytes()[at] == P::OPEN {
                stack.push(list.len());
                list.push((at as u32, NONE));
            } else if let Some(k) = stack.pop() {
                list[k].1 = at as u32;
            }
        }
        Partners { list, pair: PhantomData }
    }
}

pub(super) fn partner<P: Pair>(text: &Text, open: usize) -> usize {
    let mut depth = 0i64;
    for (k, &b) in text.as_bytes()[open..].iter().take(NEAR).enumerate() {
        depth += i64::from(b == P::OPEN) - i64::from(b == P::CLOSE);
        if depth == 0 {
            return open + k;
        }
    }
    let list = &text.index::<Partners<P>>().list;
    let found = list.binary_search_by_key(&(open as u32), |one| one.0).map_or(NONE, |k| list[k].1);
    if found == NONE {
        text.len()
    } else {
        found as usize
    }
}

pub fn closing_paren(text: &Text, open: usize) -> usize {
    partner::<Round>(text, open)
}

pub fn closing_angle(text: &Text, open: usize) -> usize {
    partner::<Angle>(text, open)
}

pub fn closing_brace(text: &Text, open: usize) -> usize {
    partner::<Curly>(text, open)
}

struct Breaks(Vec<u32>);

impl TextIndex for Breaks {
    fn build(text: &Text) -> Self {
        Breaks(memchr::memchr3_iter(b';', b'{', b'}', text.as_bytes()).map(|at| at as u32).collect())
    }
}

pub fn statement_start(text: &Text, at: usize) -> usize {
    let near = at.saturating_sub(NEAR);
    if let Some(k) = memchr::memrchr3(b';', b'{', b'}', &text.as_bytes()[near..at]) {
        return near + k + 1;
    }
    let Breaks(all) = text.index();
    all.partition_point(|&k| (k as usize) < near).checked_sub(1).map_or(0, |k| all[k] as usize + 1)
}

struct Opener {
    at: u32,
    parent: u32,
    stops: bool,
}

struct OpenTree {
    tops: Vec<(u32, u32)>,
    nodes: Vec<Opener>,
}

impl OpenTree {
    fn new(text: &str, opens: &[u8], closes: &[u8], stops: &[u8]) -> OpenTree {
        let (mut tops, mut nodes, mut top) = (Vec::new(), Vec::<Opener>::new(), NONE);
        for (at, b) in text.bytes().enumerate() {
            if opens.contains(&b) || stops.contains(&b) {
                nodes.push(Opener { at: at as u32, parent: top, stops: stops.contains(&b) });
                top = nodes.len() as u32 - 1;
            } else if closes.contains(&b) {
                while let Some(node) = nodes.get(top as usize) {
                    top = node.parent;
                    if !node.stops {
                        break;
                    }
                }
            } else {
                continue;
            }
            tops.push((at as u32, top));
        }
        OpenTree { tops, nodes }
    }

    fn before(&self, at: usize) -> impl Iterator<Item = &Opener> {
        let k = self.tops.partition_point(|&(event, _)| (event as usize) < at);
        let mut top = if k == 0 { NONE } else { self.tops[k - 1].1 };
        std::iter::from_fn(move || {
            let node = self.nodes.get(top as usize)?;
            top = node.parent;
            Some(node)
        })
    }
}

struct StatementTree(OpenTree);
struct RoundTree(OpenTree);

impl TextIndex for StatementTree {
    const BRACKETS_ONLY: bool = false;

    fn build(text: &Text) -> Self {
        StatementTree(OpenTree::new(text, b"([", b")]", b";{}"))
    }
}

impl TextIndex for RoundTree {
    const BRACKETS_ONLY: bool = true;

    fn build(text: &Text) -> Self {
        RoundTree(OpenTree::new(text, b"(", b")", b""))
    }
}

fn openers_back(text: &str, start: usize, limit: usize) -> Option<(usize, Vec<usize>)> {
    let (mut openers, mut depth) = (Vec::new(), 0usize);
    for (i, ch) in text.as_bytes()[..start].iter().enumerate().rev().take(limit) {
        match ch {
            b')' | b']' => depth += 1,
            b'(' | b'[' if depth > 0 => depth -= 1,
            b'(' | b'[' => openers.push(i),
            b';' | b'{' | b'}' if depth == 0 => return Some((i + 1, openers)),
            _ => {}
        }
    }
    (start <= limit).then_some((0, openers))
}

pub fn statement_openers(text: &str, start: usize) -> (usize, Vec<usize>) {
    openers_back(text, start, usize::MAX).unwrap_or_default()
}

pub(super) fn indexed_openers(text: &Text, start: usize) -> (usize, Vec<usize>) {
    openers_back(text, start, NEAR).unwrap_or_else(|| {
        let mut openers = Vec::new();
        for node in text.index::<StatementTree>().0.before(start) {
            if node.stops {
                return (node.at as usize + 1, openers);
            }
            openers.push(node.at as usize);
        }
        (0, openers)
    })
}

pub(super) fn round_around(text: &Text, at: usize) -> Option<usize> {
    let mut depth = 0i64;
    for (i, &b) in text.as_bytes()[..at].iter().enumerate().rev().take(NEAR) {
        if b == b'(' && depth == 0 {
            return Some(i);
        }
        depth += i64::from(b == b')') - i64::from(b == b'(');
    }
    text.index::<RoundTree>().0.before(at).next().map(|node| node.at as usize)
}

struct HeadEnds {
    depths: Vec<(u32, i32)>,
    ends: HashMap<i32, Vec<u32>>,
}

impl TextIndex for HeadEnds {
    fn build(text: &Text) -> Self {
        let (mut depth, mut depths, mut ends) = (0, Vec::new(), HashMap::<i32, Vec<u32>>::default());
        for (at, b) in text.bytes().enumerate() {
            match b {
                b'(' => depth += 1,
                b')' => depth -= 1,
                b'{' | b';' => {
                    ends.entry(depth).or_default().push(at as u32);
                    continue;
                }
                _ => continue,
            }
            depths.push((at as u32, depth));
        }
        HeadEnds { depths, ends }
    }
}

pub(super) fn head_end(text: &Text, start: usize) -> Option<usize> {
    let mut depth = 0i64;
    for (k, b) in text.as_bytes()[start..].iter().take(NEAR).enumerate() {
        match b {
            b'{' | b';' if depth == 0 => return Some(start + k),
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
    }
    let index: &HeadEnds = text.index();
    let k = index.depths.partition_point(|&(at, _)| (at as usize) < start);
    let ends = index.ends.get(&if k == 0 { 0 } else { index.depths[k - 1].1 })?;
    ends.get(ends.partition_point(|&at| (at as usize) < start)).map(|&at| at as usize)
}

pub(super) struct Squares<'t> {
    text: &'t str,
    all: OnceCell<Vec<usize>>,
}

impl<'t> Squares<'t> {
    pub fn new(text: &'t str) -> Self {
        Squares { text, all: OnceCell::new() }
    }

    pub fn before(&self, at: usize) -> Option<usize> {
        let bytes = self.text.as_bytes();
        let near = at.saturating_sub(4096);
        memchr::memrchr(b'[', &bytes[near..at]).map(|k| near + k).or_else(|| {
            let all = self.all.get_or_init(|| memchr::memchr_iter(b'[', bytes).collect());
            all.partition_point(|&k| k < at).checked_sub(1).map(|k| all[k])
        })
    }
}

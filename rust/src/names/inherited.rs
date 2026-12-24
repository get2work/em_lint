use super::listed::listed;
use crate::base::tokens::{Block, TokenIndex};
use crate::base::{HashMap, HashSet, Unit};
use crate::model::words::{Op, Symbol};

const CLASS: [Symbol; 3] = [Symbol::STRUCT, Symbol::CLASS, Symbol::INTERFACE];

struct Classes(HashSet<Symbol>);

pub fn is_inherited(unit: &Unit, name: &str, at: usize) -> bool {
    if !listed().is_member(name) {
        return false;
    }
    let tokens = TokenIndex::of(unit);
    let derived = &unit.cached(|| Classes(derived_from_the_library(tokens))).0;
    if derived.is_empty() {
        return false;
    }
    let i = tokens.count_before(at);
    std::iter::successors(tokens.parent(i), |&open| tokens.parent(open)).any(|open| {
        let head = tokens.head(open)..open;
        match tokens.block(open) {
            Some(Block::Type) => head.clone().any(|k| {
                tokens.is_any_word(k, &CLASS)
                    && tokens.name(tokens.path_end(k + 1)).is_some_and(|k| derived.contains(&k))
            }),
            Some(Block::Function) => head.clone().any(|k| tokens.name(k).is_some_and(|name| derived.contains(&name))),
            _ => false,
        }
    })
}

fn derived_from_the_library(tokens: &TokenIndex) -> HashSet<Symbol> {
    let mut sources: HashMap<Symbol, Vec<Symbol>> = HashMap::default();
    for i in 0..tokens.len() {
        let is_alias = tokens.is_word(i, Symbol::USING) && tokens.is(i + 2, Op::Assign);
        if is_alias || tokens.is_word(i, Symbol::TYPEDEF) {
            let end = (i..tokens.len()).find(|&k| tokens.is(k, Op::Semicolon)).unwrap_or(i);
            let names: Vec<Symbol> = (i + 1..end).filter_map(|k| tokens.word(k)).collect();
            for &name in if is_alias { &names[..1.min(names.len())] } else { &names[..] } {
                sources.entry(name).or_default().extend(names.iter().filter(|&&other| other != name));
            }
        } else if tokens.is_any_word(i, &CLASS) {
            let last = tokens.path_end(i + 1);
            let mut colon =
                if tokens.is(last + 1, Op::Less) { tokens.angle(last + 1).unwrap_or(last) } else { last } + 1;
            colon += usize::from(tokens.is_word(colon, Symbol::FINAL));
            let Some(name) = tokens.name(last).filter(|_| tokens.is(colon, Op::Colon)) else { continue };
            let end = (colon..tokens.len()).find(|&k| tokens.is(k, Op::OpenBrace) || tokens.is(k, Op::Semicolon));
            let bases = (colon..end.unwrap_or(colon)).filter_map(|k| tokens.word(k));
            sources.entry(name).or_default().extend(bases);
        }
    }
    let mut derived = HashSet::default();
    loop {
        let reaches = |names: &Vec<Symbol>| names.iter().any(|name| *name == Symbol::STD || derived.contains(name));
        let more = sources.iter().filter(|(name, names)| !derived.contains(*name) && reaches(names));
        let more: Vec<Symbol> = more.map(|(name, _)| *name).collect();
        if more.is_empty() {
            return derived;
        }
        derived.extend(more);
    }
}

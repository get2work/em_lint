use crate::base::tokens::{Block, TokenIndex};
use crate::model::words::{Op, Symbol};

pub(super) fn is_in_typedef(tokens: &TokenIndex, i: usize) -> bool {
    let outer = tokens.parent(i).filter(|&up| tokens.is(up, Op::OpenParen));
    tokens.is_any_word(tokens.head(i), &[Symbol::TYPEDEF, Symbol::DELEGATE])
        || outer.is_some_and(|up| tokens.is_word(tokens.head(up), Symbol::DELEGATE))
}

pub(super) fn is_looked_up(tokens: &TokenIndex, i: usize) -> bool {
    let is_outside = matches!(tokens.context(i), Block::File | Block::Namespace);
    tokens.is_word(tokens.head(outermost(tokens, i)), Symbol::TEMPLATE)
        && (is_outside && is_default_type(tokens, i)
            || is_condition(tokens, i) && (is_concept(tokens, i) || is_required(tokens, i)))
}

fn is_default_type(tokens: &TokenIndex, i: usize) -> bool {
    tokens.is(i.wrapping_sub(1), Op::Assign)
        && tokens.is_any_word(i.wrapping_sub(3), &[Symbol::TYPENAME, Symbol::CLASS])
        && tokens.is_name(i.wrapping_sub(2))
}

/// `std::name<` as an operand of `&&`, `||` and `!`
fn is_condition(tokens: &TokenIndex, i: usize) -> bool {
    let is_joined = |k: usize| {
        [Op::Assign, Op::And, Op::Or, Op::Not].iter().any(|&op| tokens.is(k, op)) || tokens.is_word(k, Symbol::REQUIRES)
    };
    let mut before = i.wrapping_sub(1);
    while tokens.is(before, Op::OpenParen) {
        before = before.wrapping_sub(1);
    }
    is_joined(before) && tokens.is(i + 3, Op::Less)
}

fn outermost(tokens: &TokenIndex, i: usize) -> usize {
    let is_paren = |&up: &usize| tokens.is(up, Op::OpenParen);
    std::iter::successors(Some(i), |&k| tokens.parent(k).filter(is_paren)).last().unwrap_or(i)
}

fn is_concept(tokens: &TokenIndex, i: usize) -> bool {
    let start = outermost(tokens, i);
    let mut before = (tokens.head(start)..start).filter(|&k| tokens.parent(k) == tokens.parent(start));
    before.any(|k| tokens.is_word(k, Symbol::CONCEPT))
}

/// A class template takes any name in its `requires`; a function template does not.
fn is_required(tokens: &TokenIndex, i: usize) -> bool {
    let start = outermost(tokens, i);
    let is_level = |&k: &usize| tokens.parent(k) == tokens.parent(start);
    let has_clause = (tokens.head(start)..start).filter(is_level).any(|k| tokens.is_word(k, Symbol::REQUIRES));
    let ends = |&k: &usize| tokens.is(k, Op::OpenBrace) || tokens.is(k, Op::Semicolon);
    let body = (start..tokens.len()).filter(is_level).find(ends);
    has_clause && body.is_some_and(|body| tokens.block(body) == Some(Block::Function))
}

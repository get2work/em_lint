use super::member::is_converted;
use super::patterns::{ASSIGNED_NAME, BUILTIN_OPERATION, TERNARY_TAIL, USING_IMPORT};
use crate::base::{
    back_token, byte_at, in_span, is_word, statement_openers, trim_space_start, word_before, State, Unit,
};
use crate::flow::{head_params, nested_bodies, own_name, param_spans, skip_space, tables};
use crate::names::enclosing;

pub(super) trait Scope {
    fn returns(&self) -> &str;
    fn span(&self) -> (usize, usize);
    fn unbound(&self, at: usize, end: usize) -> bool;
    fn local_type(&self, at: usize, end: usize) -> Option<&str>;
}

struct Imports(bool);

pub(super) fn reads_value(unit: &Unit, state: &State, scope: &impl Scope, mut start: usize, mut end: usize) -> bool {
    let text = unit.text.as_str();
    loop {
        let k = skip_space(text, end, text.len());
        let next = byte_at(text, k);
        let Some(j) = back_token(unit, start) else { return false };
        let last = byte_at(text, j);
        let previous = j.checked_sub(1).map_or(0, |i| byte_at(text, i));
        let word = if is_word(text, Some(j)) { word_before(text, j).0 } else { "" };
        if BUILTIN_OPERATION.match_at(text, k).is_some() {
            return word == "return"
                || matches!((previous, last), (b'&', b'&') | (b'|', b'|'))
                || last == b':' && previous != b':'
                || last == b'=' && !b"=!<>+-*/%&|^".contains(&previous)
                || b"(,;{}?[".contains(&last);
        }
        if last == b'-' {
            return next == b';'
                && back_token(unit, j).is_some_and(|i| {
                    matches!(byte_at(text, i), b'=' | b'(')
                        || is_word(text, Some(i)) && word_before(text, i).0 == "return"
                });
        }
        if last == b'[' {
            let Some(i) = back_token(unit, j).filter(|&i| next == b']' && is_word(text, Some(i))) else { return false };
            let (name, at) = word_before(text, i);
            let end = at + name.len();
            return own_name(text, at, end)
                && scope.local_type(at, end).is_some_and(|kind| kind.starts_with("std::vector"));
        }
        if last == b'=' && next == b';' || last == b'?' && TERNARY_TAIL.match_at(text, k).is_some() {
            return assigns_a_number(text, start, scope);
        }
        if !word.is_empty() {
            let (head, stop) = scope.span();
            return word == "return"
                && next == b';'
                && is_converted(scope.returns())
                && !in_span(&nested_bodies(&unit.text, head, stop), start)
                && !text[statement_openers(text, head).0..head].contains('&');
        }
        let opener = match last {
            b'(' => Some(j),
            b',' => enclosing(unit, j),
            _ => None,
        };
        let Some(opener) = opener.filter(|&opener| byte_at(text, opener) == b'(') else { return false };
        if !matches!(next, b',' | b')') {
            return false;
        }
        let Some(i) = back_token(unit, opener) else { return false };
        if is_word(text, Some(i)) {
            let (name, at) = word_before(text, i);
            let count = param_spans(text, opener + 1, start, true, true).len() - 1;
            return matches!(name, "if" | "while" | "switch") || takes_a_number(unit, state, scope, (name, at), count);
        }
        if opener != j || next != b')' || !matches!(byte_at(text, i), b'=' | b'(') {
            return false;
        }
        (start, end) = (opener, k + 1);
    }
}

fn assigns_a_number(text: &str, start: usize, scope: &impl Scope) -> bool {
    let begin = statement_openers(text, start).0;
    let Some(equal) = text[begin..].find('=') else { return false };
    let Some(target) = ASSIGNED_NAME.fullmatch_in(text, begin, begin + equal) else { return false };
    let kind = target.get(1).or_else(|| target.span(2).and_then(|(at, end)| scope.local_type(at, end)));
    kind.is_some_and(|kind| kind == "auto" || is_converted(kind))
}

fn takes_a_number(unit: &Unit, state: &State, scope: &impl Scope, (name, at): (&str, usize), count: usize) -> bool {
    let text = unit.text.as_str();
    let Some(sigs) = tables(unit, state).sigs.get(name) else { return false };
    let end = at + name.len();
    let head = scope.span().0;
    let around = || unit.statements().take_while(|&(offset, _)| offset <= head).last();
    sigs.iter().all(|types| types.get(count).is_some_and(|kind| is_converted(kind)))
        && own_name(text, at, end)
        && scope.unbound(at, end)
        && !state.api.contains(name)
        && !unit.cached(|| Imports(USING_IMPORT.is_match(text))).0
        && around().is_some_and(|(_, statement)| head_params(trim_space_start(statement)).is_some())
}

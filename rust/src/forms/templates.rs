use super::Forms;
use crate::base::tokens::{Block, TokenIndex, WordClass};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

struct Head {
    end: usize,
    types: Vec<Symbol>,
    has_pack: bool,
}

pub fn rule_template_forms(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "declaration");
    for i in 0..forms.tokens.len() {
        if !forms.tokens.is_word(i, Symbol::TEMPLATE) || forms.tokens.parent(i).is_some() || forms.tokens.head(i) != i {
            continue;
        }
        let Some(head) = head(&forms, i) else { continue };
        let Some(paren) = function(&forms, head.end) else { continue };
        plain_typename(&mut forms, &head, paren);
        if !head.has_pack {
            no_pack(&mut forms, &head, paren);
        }
    }
    for k in 0..forms.tokens.len() {
        if !is_plain(forms.tokens, k) || !forms.is_checked(k) {
            continue;
        }
        let paren = forms.tokens.parent(k).filter(|&paren| {
            let close = forms.tokens.partner(paren).unwrap_or(paren);
            forms.tokens.parent(paren).is_none() && forms.tokens.block(close + 1) == Some(Block::Function)
        });
        if paren.is_some_and(|paren| is_parameter(forms.tokens, k, paren)) {
            forms.report_token(k, NO_SCOPE.to_string());
        }
    }
    forms.out
}

fn head(forms: &Forms, i: usize) -> Option<Head> {
    let tokens = forms.tokens;
    let end = tokens.angle(i + 1).filter(|_| tokens.is(i + 1, Op::Less))?;
    let mut types = Vec::new();
    for k in i + 2..end {
        let is_type = matches!(tokens.word(k), Some(Symbol::CLASS | Symbol::TYPENAME))
            && matches!(tokens.op(k - 1), Some(Op::Less | Op::Comma))
            && matches!(tokens.op(k + 2), Some(Op::Comma | Op::Greater));
        types.extend(tokens.name(k + 1).filter(|_| is_type));
    }
    let has_pack = (i + 2..end).any(|k| tokens.is(k, Op::Ellipsis));
    Some(Head { end, types, has_pack })
}

fn function(forms: &Forms, end: usize) -> Option<usize> {
    let tokens = forms.tokens;
    let stops = |k: &usize| matches!(tokens.op(*k), Some(Op::OpenParen | Op::OpenBrace | Op::Semicolon | Op::Assign));
    let paren = (end + 1..tokens.len()).find(stops).filter(|&k| tokens.is(k, Op::OpenParen))?;
    let is_function = tokens.block(tokens.partner(paren)? + 1) == Some(Block::Function);
    (is_function && tokens.is_name(paren - 1) && !tokens.is(paren - 2, Op::Scope)).then_some(paren)
}

const NO_SCOPE: &str = "`typename` needs a name with `::`";

fn is_plain(tokens: &TokenIndex, k: usize) -> bool {
    tokens.is_word(k, Symbol::TYPENAME)
        && (tokens.is_name(k + 1) || tokens.has_class(k + 1, WordClass::NUMBER))
        && tokens.is_name(k + 2)
}

fn is_parameter(tokens: &TokenIndex, k: usize, paren: usize) -> bool {
    tokens.parent(k) == Some(paren)
        && matches!(tokens.op(k - 1), Some(Op::OpenParen | Op::Comma))
        && matches!(tokens.op(k + 3), Some(Op::CloseParen | Op::Comma))
}

fn plain_typename(forms: &mut Forms, head: &Head, paren: usize) {
    let tokens = forms.tokens;
    let body = tokens.partner(paren).map_or(paren, |close| close + 1);
    let end = tokens.partner(body).unwrap_or(body);
    let mut places = Vec::new();
    if is_plain(tokens, head.end + 1) && head.end + 4 == paren {
        places.push(head.end + 1);
    }
    places.extend((paren + 1..end).filter(|&k| {
        let is_local = tokens.parent(k) == Some(body) && forms.starts_statement(k) && tokens.is(k + 3, Op::Assign);
        is_plain(tokens, k) && (is_local || is_parameter(tokens, k, paren))
    }));
    for k in places {
        forms.report_token(k, NO_SCOPE.to_string());
    }
}

/// The compiler accepts these in a template that nobody calls.
fn no_pack(forms: &mut Forms, head: &Head, paren: usize) {
    let tokens = forms.tokens;
    let Some(close) = tokens.partner(paren) else { return };
    let Some(end) = tokens.partner(close + 1) else { return };
    let is_value = |name: Symbol| {
        (paren + 1..close).any(|k| {
            tokens.is_word(k, name)
                && matches!(tokens.op(k + 1), Some(Op::CloseParen | Op::Comma))
                && matches!(tokens.op(k - 2), Some(Op::OpenParen | Op::Comma))
                && tokens.word(k - 1).is_some_and(|ty| head.types.contains(&ty))
        }) && !(paren..end).any(|k| tokens.is(k, Op::Ellipsis) && tokens.is_word(k + 1, name))
    };
    let mut found = Vec::new();
    for k in close + 2..end {
        let place = if tokens.is_word(k, Symbol::SIZEOF)
            && tokens.is(k + 1, Op::Ellipsis)
            && tokens.partner(k + 2) == Some(k + 4)
            && tokens.name(k + 3).is_some_and(|name| head.types.contains(&name))
        {
            k + 3
        } else if tokens.is(k, Op::OpenParen)
            && tokens.is(k + 2, Op::Plus)
            && tokens.is(k + 3, Op::Ellipsis)
            && tokens.partner(k) == Some(k + 4)
            && tokens.name(k + 1).is_some_and(is_value)
        {
            k + 1
        } else {
            continue;
        };
        let at = tokens.at(k);
        if !forms.facts.in_dead_code(at) && !forms.facts.in_generic_lambda(at) {
            found.push(place);
        }
    }
    if found.is_empty() || !is_called(forms, paren) {
        return;
    }
    for k in found {
        forms.report_token(k, format!("`{}` is no parameter pack", forms.text(k)));
    }
}

fn is_called(forms: &Forms, paren: usize) -> bool {
    let tokens = forms.tokens;
    let Some(name) = tokens.name(paren - 1) else { return false };
    forms.only_function(name) == Some(paren)
        && (paren..tokens.len()).any(|k| {
            let angle = tokens.angle(k + 1).filter(|_| tokens.is(k + 1, Op::Less));
            tokens.is_word(k, name)
                && forms.is_in_code(k)
                && tokens.is_certain_call(angle.unwrap_or(k) + 1)
                && forms.is_checked(k)
        })
}

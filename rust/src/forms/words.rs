use super::Forms;
use crate::base::tokens::Block;
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

const LOCALS: [Symbol; 13] = [
    Symbol::EXPORT,
    Symbol::REGISTER,
    Symbol::MUTABLE,
    Symbol::THREAD_LOCAL,
    Symbol::TYPENAME,
    Symbol::VOLATILE,
    Symbol::CONCEPT,
    Symbol::CLASS,
    Symbol::NEW,
    Symbol::EXPLICIT,
    Symbol::VIRTUAL,
    Symbol::FRIEND,
    Symbol::REQUIRES,
];

pub fn rule_reserved_names(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    for i in 0..forms.tokens.len() {
        let Some(word) = forms.tokens.word(i).filter(|&word| LOCALS.contains(&word) || word == Symbol::DELETE) else {
            continue;
        };
        let typed = i > 0 && forms.is_number_type(i - 1) && is_typed_name(&forms, i, word);
        if (typed || is_other_name(&forms, i, word) || is_later_local(&forms, i, word)) && forms.is_checked(i) {
            forms.report_token(i, format!("`{}` is a keyword and cannot be used as a name", forms.text(i)));
        }
    }
    forms.out
}

fn is_typed_name(forms: &Forms, i: usize, word: Symbol) -> bool {
    let tokens = forms.tokens;
    let is_first = forms.starts_statement(i - 1);
    let in_block = tokens.parent(i).is_some_and(|open| tokens.is(open, Op::OpenBrace));
    match tokens.op(i + 1) {
        Some(Op::Assign) if tokens.parent(i).is_none() => word == Symbol::REGISTER && is_first,
        Some(Op::Assign) => LOCALS.contains(&word) && is_first && in_block && forms.is_in_code(i),
        Some(Op::Semicolon) if word == Symbol::EXPORT && in_block && forms.is_in_code(i) => is_first,
        Some(Op::Semicolon) => LOCALS.contains(&word) && is_first && forms.is_in_class(i),
        Some(Op::OpenParen) => {
            is_first
                && tokens.parent(i).is_none()
                && tokens.partner(i + 1) == Some(i + 2)
                && tokens.is(i + 3, Op::OpenBrace)
        }
        Some(Op::CloseParen) => {
            let paren = tokens.parent(i).filter(|&paren| tokens.is(paren, Op::OpenParen));
            LOCALS.contains(&word)
                && word != Symbol::VOLATILE
                && matches!(tokens.op(i.wrapping_sub(2)), Some(Op::OpenParen | Op::Comma))
                && tokens.block(i + 2) == Some(Block::Function)
                && paren.is_some_and(|paren| tokens.parent(paren).is_none() && tokens.is_name(paren - 1))
        }
        _ => false,
    }
}

fn is_later_local(forms: &Forms, i: usize, word: Symbol) -> bool {
    let tokens = forms.tokens;
    let in_block = tokens.parent(i).is_some_and(|open| tokens.is(open, Op::OpenBrace));
    word == Symbol::EXPORT
        && in_block
        && i > 4
        && tokens.is(i - 1, Op::Comma)
        && tokens.is(i - 3, Op::Assign)
        && tokens.is_name(i - 4)
        && forms.is_number_type(i - 5)
        && forms.starts_statement(i - 5)
        && tokens.is(i + 1, Op::Assign)
        && forms.is_in_code(i)
}

fn is_other_name(forms: &Forms, i: usize, word: Symbol) -> bool {
    let tokens = forms.tokens;
    match word {
        Symbol::EXPORT | Symbol::REGISTER if tokens.is(i + 1, Op::OpenBrace) => {
            i > 0 && tokens.is_word(i - 1, Symbol::STRUCT) && forms.starts_statement(i - 1)
        }
        Symbol::REGISTER => {
            forms.starts_statement(i)
                && forms.is_in_code(i)
                && forms.is_number_type(i + 1)
                && tokens.is_name(i + 2)
                && tokens.is(i + 3, Op::Assign)
        }
        Symbol::EXPORT => {
            tokens.context(i) == Block::Enum
                && matches!(tokens.op(i.wrapping_sub(1)), Some(Op::OpenBrace | Op::Comma))
                && matches!(tokens.op(i + 1), Some(Op::CloseBrace | Op::Comma))
        }
        _ => false,
    }
}

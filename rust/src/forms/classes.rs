use super::Forms;
use crate::base::tokens::WordClass;
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

pub fn rule_class_forms(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    for i in 0..forms.tokens.len() {
        let Some(word) = forms.tokens.word(i) else { continue };
        let message = match word {
            Symbol::PUBLIC | Symbol::PRIVATE | Symbol::VIRTUAL if repeats_in_base(&forms, i, word) => {
                let what = if word == Symbol::VIRTUAL { "one `virtual`" } else { "one access word" };
                format!("a base takes {what}")
            }
            Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED if is_access_of_one(&forms, i, word) => {
                format!("`{}` needs a `:` and applies to everything after it", forms.text(i))
            }
            Symbol::OVERRIDE | Symbol::FINAL if is_in_front(&forms, i, word) => {
                format!("`{}` belongs behind the parameters", forms.text(i))
            }
            Symbol::VIRTUAL if is_set_to_a_value(&forms, i) => {
                "only `0`, `default` or `delete` can follow this `=`".to_string()
            }
            Symbol::OPERATOR if is_typed_conversion(&forms, i) => {
                format!("a conversion function has no return type; write `operator {}()`", forms.text(i + 1))
            }
            Symbol::OPERATOR if is_conversion_of(&forms, i) => "a conversion function takes no parameters".to_string(),
            _ => continue,
        };
        if forms.is_checked(i) {
            forms.report_token(i, message);
            if word == Symbol::OPERATOR {
                if let Some(told) = forms.out.last_mut() {
                    told.local = Some(crate::base::LocalCheck::ConversionHead);
                }
            }
        }
    }
    forms.out
}

fn is_member_start(forms: &Forms, i: usize) -> bool {
    forms.is_in_class(i) && forms.starts_statement(i)
}

fn is_method(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    forms.is_number_type(i)
        && tokens.is_name(i + 1)
        && tokens.is(i + 2, Op::OpenParen)
        && tokens.partner(i + 2).is_some_and(|close| tokens.is(close + 1, Op::OpenBrace))
}

fn is_access_of_one(forms: &Forms, i: usize, word: Symbol) -> bool {
    let tokens = forms.tokens;
    let is_field = forms.is_number_type(i + 1) && tokens.is_name(i + 2) && tokens.is(i + 3, Op::Semicolon);
    is_member_start(forms, i) && (is_field || word != Symbol::PROTECTED && is_method(forms, i + 1))
}

fn repeats_in_base(forms: &Forms, i: usize, word: Symbol) -> bool {
    let tokens = forms.tokens;
    let is_first = |k: usize| match word {
        Symbol::VIRTUAL => tokens.is_word(k, Symbol::VIRTUAL),
        _ => matches!(tokens.word(k), Some(Symbol::PUBLIC | Symbol::PRIVATE)),
    };
    i >= 4
        && is_first(i - 1)
        && tokens.is(i - 2, Op::Colon)
        && tokens.is_name(i - 3)
        && matches!(tokens.word(i - 4), Some(Symbol::STRUCT | Symbol::CLASS))
        && tokens.is_name(i + 1)
        && tokens.is(i + 2, Op::OpenBrace)
}

fn is_in_front(forms: &Forms, i: usize, word: Symbol) -> bool {
    let is_virtual = word == Symbol::OVERRIDE && forms.tokens.is_word(i + 1, Symbol::VIRTUAL);
    is_member_start(forms, i) && is_method(forms, i + 1 + usize::from(is_virtual))
}

fn is_set_to_a_value(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    let close = tokens.partner(i + 3).filter(|_| tokens.is(i + 3, Op::OpenParen));
    let is_value = |k: usize| {
        let is_number = tokens.is_number(k) && forms.text(k).bytes().all(|b| b.is_ascii_digit());
        is_number && !forms.text(k).starts_with('0') || tokens.is_name(k) && !tokens.has_class(k, WordClass::VALUE)
    };
    is_member_start(forms, i)
        && forms.is_number_type(i + 1)
        && tokens.is_name(i + 2)
        && close.is_some_and(|close| {
            tokens.is(close + 1, Op::Assign) && is_value(close + 2) && tokens.is(close + 3, Op::Semicolon)
        })
}

fn is_typed_conversion(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    i > 0
        && is_member_start(forms, i - 1)
        && (forms.is_number_type(i - 1) || tokens.is_word(i - 1, Symbol::AUTO))
        && forms.is_number_type(i + 1)
        && tokens.partner(i + 2) == Some(i + 3)
        && tokens.is(i + 4, Op::OpenBrace)
}

fn is_conversion_of(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    is_member_start(forms, i)
        && forms.is_number_type(i + 1)
        && tokens.is(i + 2, Op::OpenParen)
        && forms.is_number_type(i + 3)
        && tokens.is_name(i + 4)
        && tokens.partner(i + 2) == Some(i + 5)
        && tokens.is(i + 6, Op::OpenBrace)
}

use super::Forms;
use crate::base::tokens::Block;
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

const FALLTHROUGH: &str = "[[fallthrough]]";

type Found = Option<(usize, String)>;

pub fn rule_statement_forms(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    for i in 0..forms.tokens.len() {
        if let Some(message) = bare_array(&forms, i) {
            if forms.is_checked(i) && !is_in_lambda_parameters(&forms, i) {
                forms.report_token(i, message);
            }
            continue;
        }
        let found = match forms.tokens.word(i) {
            Some(Symbol::FOR) => for_condition(&forms, i),
            Some(Symbol::IF | Symbol::WHILE) => condition(&forms, i),
            Some(Symbol::STATIC_CAST | Symbol::REINTERPRET_CAST | Symbol::CONST_CAST | Symbol::DYNAMIC_CAST)
                if forms.tokens.is(i + 1, Op::OpenParen) =>
            {
                Some((i, format!("`{}` needs a type in `<...>`", forms.text(i))))
            }
            Some(Symbol::SIZEOF) => size(&forms, i),
            Some(Symbol::ALIGNOF) => alignment(&forms, i),
            _ => None,
        };
        if found.is_none() || !forms.is_in_code(i) || is_in_lambda_parameters(&forms, i) {
            continue;
        }
        if let Some((at, message)) = found.filter(|_| forms.is_checked(i)) {
            forms.report_token(at, message);
            if forms.tokens.is_any_word(i, &[Symbol::ALIGNOF, Symbol::SIZEOF]) {
                let site = forms.tokens.parent(i).and_then(|up| {
                    let query = forms.tokens.at(i);
                    if up > 0 && matches!(forms.text(up - 1), "get" | "set") {
                        Some(crate::base::LocalCheck::AccessorQuery(query))
                    } else {
                        let body = if forms.tokens.is(up, Op::OpenParen) { forms.tokens.parent(up)? } else { up };
                        (forms.tokens.block(body) == Some(Block::Lambda))
                            .then_some(crate::base::LocalCheck::FieldQuery(query))
                    }
                });
                if let Some(finding) = forms.out.last_mut() {
                    finding.local = site;
                }
            }
        }
    }
    for at in memchr::memmem::find_iter(unit.source_text.as_bytes(), FALLTHROUGH) {
        let is_attribute = unit.text.as_bytes()[at] == b' ' && !unit.in_literal(at);
        let next = forms.first_from(at);
        if let Some(message) = fallthrough(&forms, next).filter(|_| is_attribute && forms.is_checked(next)) {
            forms.report(at, message.to_string());
        }
    }
    forms.out
}

/// The compiler reads a default argument only for a call that uses it.
fn is_in_lambda_parameters(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    std::iter::successors(tokens.parent(i), |&open| tokens.parent(open))
        .any(|open| tokens.is(open, Op::OpenParen) && tokens.is(open.wrapping_sub(1), Op::CloseBracket))
}

fn second_name(forms: &Forms, from: usize, stop: usize) -> Found {
    let tokens = forms.tokens;
    let is_name = |&k: &usize| {
        tokens.parent(k) == tokens.parent(from)
            && tokens.is(k, Op::Comma)
            && tokens.is_name(k + 1)
            && tokens.is(k + 2, Op::Assign)
    };
    (from..stop).find(is_name).map(|k| (k + 1, "a condition declares one name".to_string()))
}

fn declares(forms: &Forms, i: usize) -> bool {
    forms.is_number_type(i) && forms.tokens.is_name(i + 1)
}

fn for_condition(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let open = i + 1;
    let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
    let mut own = (open + 1..close).filter(|&k| tokens.parent(k) == Some(open) && tokens.is(k, Op::Semicolon));
    let (first, stop) = (own.next()?, own.next()?);
    if !declares(forms, first + 1) {
        return None;
    }
    if first + 3 == stop {
        return Some((first + 2, format!("the condition `{}` needs a value", forms.text(first + 2))));
    }
    tokens.is(first + 3, Op::Assign).then(|| second_name(forms, first + 4, stop))?
}

fn condition(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let open = i + 1;
    let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
    if tokens.is_word(i, Symbol::WHILE) {
        let mut k = open + 1;
        while k < close {
            if tokens.is(k, Op::Semicolon) {
                return Some((k, "a `while` condition has no init-statement".to_string()));
            }
            k = tokens.partner(k).filter(|&end| end > k).unwrap_or(k) + 1;
        }
    }
    if !declares(forms, open + 1) || !tokens.is(open + 3, Op::Assign) {
        return None;
    }
    let has_init = (open + 1..close).any(|k| tokens.is(k, Op::Semicolon));
    (!has_init).then(|| second_name(forms, open + 4, close))?
}

fn operand(forms: &Forms, i: usize) -> Option<(usize, usize)> {
    let close = forms.tokens.partner(i + 1).filter(|_| forms.tokens.is(i + 1, Op::OpenParen))?;
    Some((i + 2, close))
}

fn bare_array(forms: &Forms, i: usize) -> Option<String> {
    let tokens = forms.tokens;
    if !tokens.is_any_word(i, &[Symbol::SIZEOF, Symbol::ALIGNOF]) {
        return None;
    }
    let (first, close) = operand(forms, i)?;
    let mut end = close;
    if tokens.is_word(i, Symbol::SIZEOF) && forms.is_number_type(first) {
        while end > first + 3 && tokens.is(end - 1, Op::CloseBracket) {
            let open = tokens.partner(end - 1)?;
            if open <= first + 1 || !tokens.is(open - 1, Op::CloseBracket) {
                break;
            }
            end = open;
        }
    }
    let open = end.checked_sub(2).filter(|&open| open > first)?;
    let is_bare = tokens.is(open, Op::OpenBracket) && tokens.is(open + 1, Op::CloseBracket);
    (is_bare && !tokens.is(open - 1, Op::CloseBracket)).then(|| {
        let array = &forms.unit.source_text[tokens.at(first)..tokens.end(close - 1)];
        format!("`{}` needs a number of elements in `{array}`", forms.text(i))
    })
}

fn is_function(forms: &Forms, name: Symbol, i: usize) -> bool {
    !forms.is_type(name)
        && forms.facts.returns.contains_key(&name)
        && forms.only_function(name).is_some_and(|paren| paren < i && forms.is_checked(paren))
}

fn size(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let (first, close) = operand(forms, i)?;
    if first == close {
        return Some((i, "`sizeof` needs a type or a value".to_string()));
    }
    let is_method = close == first + 3 && tokens.is(first + 1, Op::Scope) && is_method(forms, first);
    let is_function = close == first + 1 && tokens.name(first).is_some_and(|name| is_function(forms, name, i));
    (is_method || is_function).then(|| {
        let name = &forms.unit.source_text[tokens.at(first)..tokens.end(close - 1)];
        (first, format!("`{name}` is a function and has no size"))
    })
}

fn is_method(forms: &Forms, class: usize) -> bool {
    let tokens = forms.tokens;
    let (Some(class), Some(method)) = (tokens.name(class), tokens.name(class + 2)) else { return false };
    if !forms.facts.is_single_struct(class) || forms.state.macros.contains(tokens.names.text(method)) {
        return false;
    }
    let is_head = |&k: &usize| {
        tokens.is_word(k, Symbol::STRUCT) && tokens.is_word(k + 1, class) && tokens.is(k + 2, Op::OpenBrace)
    };
    let Some(brace) = (0..tokens.len()).find(is_head).map(|k| k + 2).filter(|&brace| forms.is_checked(brace)) else {
        return false;
    };
    let mut named = (brace..tokens.partner(brace).unwrap_or(brace))
        .filter(|&k| tokens.is_word(k, method) && tokens.parent(k) == Some(brace))
        .peekable();
    named.peek().is_some()
        && named.all(|k| {
            forms.is_number_type(k - 1)
                && tokens.is(k + 1, Op::OpenParen)
                && tokens.partner(k + 1).is_some_and(|close| tokens.block(close + 1) == Some(Block::Function))
        })
}

fn alignment(forms: &Forms, i: usize) -> Found {
    let (first, close) = operand(forms, i)?;
    if first == close {
        return Some((i, "`alignof` needs a type".to_string()));
    }
    let name = forms.tokens.name(first).filter(|_| close == first + 1)?;
    let text = forms.text(first);
    let is_only_value = forms.facts.is_value(name)
        && !forms.is_type(name)
        && !forms.facts.returns.contains_key(&name)
        && !forms.state.api.contains(text)
        && !forms.state.macros.contains(text);
    (is_only_value || is_function(forms, name, i)).then(|| (first, format!("`alignof` needs a type, not `{text}`")))
}

fn fallthrough(forms: &Forms, next: usize) -> Option<&'static str> {
    let tokens = forms.tokens;
    let first = tokens.parent(next).filter(|_| tokens.is(next, Op::Semicolon))?;
    let mut around = std::iter::successors(Some(first), |&open| tokens.parent(open));
    if !around.any(|brace| tokens.block(brace) == Some(Block::Function)) {
        return None;
    }
    for brace in std::iter::successors(Some(first), |&open| tokens.parent(open)) {
        if matches!(tokens.block(brace), Some(Block::Function | Block::Lambda)) {
            return Some("`[[fallthrough]]` stands only inside a `switch`");
        }
        let is_switch = tokens.is(brace, Op::OpenBrace)
            && tokens.is(brace.wrapping_sub(1), Op::CloseParen)
            && tokens.partner(brace - 1).is_some_and(|open| tokens.is_word(open.wrapping_sub(1), Symbol::SWITCH));
        if is_switch {
            let is_label = matches!(tokens.word(next + 1), Some(Symbol::CASE | Symbol::DEFAULT));
            return (brace == first && !is_label).then_some("`[[fallthrough]]` needs a `case` or `default` after it");
        }
        if !matches!(tokens.block(brace), Some(Block::Control | Block::Block)) {
            return None;
        }
    }
    None
}

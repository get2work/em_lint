use super::Forms;
use crate::base::tokens::{Block, WordClass};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

type Found = Option<(usize, String)>;

pub fn rule_syntax_forms(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    for i in 0..forms.tokens.len() {
        let found = match forms.tokens.op(i) {
            Some(op) => at_operator(&forms, i, op),
            None => forms.tokens.word(i).and_then(|word| at_word(&forms, i, word)),
        };
        if let Some((at, message)) = found {
            forms.report_token(at, message);
        }
    }
    forms.out
}

fn at_operator(forms: &Forms, i: usize, op: Op) -> Found {
    let tokens = forms.tokens;
    match op {
        Op::OpenParen => value_for_parameter(forms, i)
            .or_else(|| empty_cast(forms, i).filter(|_| forms.is_checked(i)))
            .or_else(|| two_names(forms, i).filter(|_| forms.is_checked(i))),
        Op::Comma => two_names(forms, i).filter(|_| forms.is_checked(i)).or_else(|| type_behind_comma(forms, i)),
        Op::Dot if tokens.is(i + 1, Op::OpenParen) && forms.is_checked(i) => {
            Some((i + 1, "expected a name after `.`".to_string()))
        }
        // `std::INT_MAX` is `std::2147483647`, `std::INT_MIN` is `std::(-2147483647 - 1)`.
        Op::Scope
            if tokens.is_number(i + 1) || tokens.is(i + 1, Op::OpenParen) && tokens.is_name(i.wrapping_sub(1)) =>
        {
            Some((i + 1, format!("expected a name after `::`, not `{}`", forms.text(i + 1))))
        }
        Op::CloseBrace
            if tokens.is(i + 1, Op::Comma) && tokens.partner(i).is_some_and(|open| is_named_type(forms, open)) =>
        {
            Some((i + 1, "expected `;` after this type, not `,`".to_string()))
        }
        Op::Arrow if tokens.is_name(i.wrapping_sub(1)) && tokens.is(i + 1, Op::OpenParen) => {
            (forms.is_in_code(i) && forms.is_checked(i)).then(|| (i + 1, "expected a name after `->`".to_string()))
        }
        _ if lacks_first_operand(forms, i, op) => {
            forms.is_checked(i).then(|| (i, format!("expected a value before `{}`", op.text())))
        }
        _ => None,
    }
}

fn lacks_first_operand(forms: &Forms, i: usize, op: Op) -> bool {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let assigned = tokens.is(last, Op::Assign) && !tokens.is_word(i.wrapping_sub(2), Symbol::OPERATOR);
    let opens = tokens.is(last, Op::OpenParen);
    match op {
        Op::Equal | Op::NotEqual | Op::Slash | Op::Percent | Op::Or | Op::LessEqual | Op::GreaterEqual => {
            opens || assigned
        }
        Op::Pipe | Op::Caret | Op::ShiftLeft | Op::Question => assigned,
        Op::Dot => assigned && forms.is_in_code(i),
        Op::And | Op::Less => opens && matches!(tokens.word(i.wrapping_sub(2)), Some(Symbol::IF | Symbol::WHILE)),
        _ => false,
    }
}

fn at_word(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    match word {
        Symbol::REINTERPRET_CAST | Symbol::CONST_CAST if forms.is_checked(i) => {
            let open = tokens.angle(i + 1).filter(|_| tokens.is(i + 1, Op::Less))? + 1;
            let empty = tokens.is(open, Op::OpenParen) && tokens.is(open + 1, Op::CloseParen);
            empty.then(|| (open + 1, format!("`{}` needs a value in `(...)`", forms.text(i))))
        }
        Symbol::STATIC_CAST if forms.is_checked(i) => {
            let open = tokens.angle(i + 1).filter(|_| tokens.is(i + 1, Op::Less))? + 1;
            let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
            if close == open + 1 {
                return Some((close, "`static_cast` needs a value in `(...)`".to_string()));
            }
            let second = (open + 1..close).find(|&k| tokens.parent(k) == Some(open) && tokens.is(k, Op::Comma))?;
            let plain = !(open + 1..close).any(|k| tokens.is(k, Op::Less));
            plain.then(|| (second, "`static_cast` takes one value".to_string()))
        }
        Symbol::SIZEOF => {
            let close = tokens.partner(i + 1).filter(|_| tokens.is(i + 1, Op::OpenParen))?;
            let number = tokens.is_number(close + 1);
            number.then(|| (close + 1, format!("expected an operator or `;` before `{}`", forms.text(close + 1))))
        }
        Symbol::TYPENAME | Symbol::CLASS => {
            let second = matches!(tokens.op(i.wrapping_sub(1)), Some(Op::Less | Op::Comma))
                && !tokens.parent(i).is_some_and(|up| tokens.is(up, Op::OpenParen))
                && tokens.is_name(i + 1)
                && (tokens.is_word(i + 2, Symbol::AUTO)
                    || tokens.has_class(i + 2, WordClass::BUILTIN)
                    || tokens.is_name(i + 2));
            second.then(|| (i + 2, format!("expected `,` or `>` before `{}`", forms.text(i + 2))))
        }
        _ if forms.is_number_type(i) && tokens.is_word(i.wrapping_sub(2), Symbol::TEMPLATE) => {
            let second = tokens.is(i - 1, Op::Less) && tokens.is_name(i + 1) && tokens.is_name(i + 2);
            second.then(|| (i + 2, format!("expected `,` or `>` before `{}`", forms.text(i + 2))))
        }
        _ if tokens.has_class(i, WordClass::BUILTIN) => compared(forms, i),
        _ if tokens.is_name(i) => at_name(forms, i),
        _ => None,
    }
}

fn is_outside(forms: &Forms, i: usize) -> bool {
    matches!(forms.tokens.context(i), Block::File | Block::Namespace | Block::Type)
        && forms.tokens.parent(i).is_none_or(|up| forms.tokens.is(up, Op::OpenBrace))
}

fn is_value(forms: &Forms, k: usize) -> bool {
    let tokens = forms.tokens;
    tokens.is_number(k)
        || tokens.is_literal(k)
        || matches!(tokens.op(k), Some(Op::OpenBrace | Op::Minus))
        || matches!(tokens.word(k), Some(Symbol::TRUE | Symbol::FALSE | Symbol::NULLPTR | Symbol::NEW | Symbol::THIS))
        || tokens.is(k, Op::OpenBracket) && !tokens.is(k + 1, Op::OpenBracket)
        || tokens.is(k, Op::OpenParen) && forms.is_number_type(k + 1) && tokens.is(k + 2, Op::CloseParen)
        || is_call_with_a_literal(forms, k)
}

fn is_call_with_a_literal(forms: &Forms, k: usize) -> bool {
    let tokens = forms.tokens;
    let mut name = k;
    while tokens.is_name(name) && tokens.is(name + 1, Op::Scope) {
        name += 2;
    }
    tokens.is_name(name)
        && tokens.is(name + 1, Op::OpenParen)
        && (tokens.is_number(name + 2) || tokens.is_literal(name + 2))
}

fn value_for_parameter(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    let name = open.checked_sub(1).filter(|&name| tokens.is_name(name) && is_outside(forms, name))?;
    let close = tokens.partner(open)?;
    let first = forms.first_word(name);
    let declares = !(first..name).any(|k| matches!(tokens.op(k), Some(Op::Colon | Op::Assign)));
    let in_class = tokens.context(name) == Block::Type;
    let has_body = tokens.is(close + 1, Op::OpenBrace) || in_class && tokens.is(close + 1, Op::Colon);
    if !declares || !has_body || first == name && !in_class {
        return None;
    }
    let mut k = open + 1;
    while k < close {
        if (k == open + 1 || tokens.is(k - 1, Op::Comma)) && is_value(forms, k) {
            return Some((k, format!("a parameter needs a type, but this is the value `{}`", forms.text(k))));
        }
        let angle = tokens.angle(k).filter(|_| tokens.is(k, Op::Less));
        if tokens.is(k, Op::Less) && angle.is_none() {
            return None;
        }
        let ends = tokens.partner(k).or(angle);
        k = ends.filter(|&end| end > k).unwrap_or(k) + 1;
    }
    None
}

fn empty_cast(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    let before = open.wrapping_sub(1);
    let casts = (matches!(tokens.op(before), Some(Op::Assign | Op::Comma))
        || tokens.is(before, Op::OpenParen) && tokens.is_certain_call(before)
        || tokens.is_word(before, Symbol::RETURN))
        && forms.is_number_type(open + 1)
        && tokens.is(open + 2, Op::CloseParen)
        && tokens.is(open + 3, Op::OpenParen)
        && tokens.is(open + 4, Op::CloseParen);
    casts.then(|| (open + 4, format!("the cast to `{}` needs a value", forms.text(open + 1))))
}

fn two_names(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let in_parens = tokens.is(i, Op::OpenParen) || tokens.parent(i).is_some_and(|up| tokens.is(up, Op::OpenParen));
    let ends = |k: usize| matches!(tokens.op(k), Some(Op::Comma | Op::CloseParen));
    if !in_parens {
        return None;
    }
    let mut kind = i + 1;
    while tokens.is_name(kind) && tokens.is(kind + 1, Op::Scope) {
        kind += 2;
    }
    let is_type = tokens.has_class(kind, WordClass::BUILTIN) || kind > i + 1 && tokens.is_name(kind);
    let two = is_type && tokens.is_name(kind + 1) && tokens.is_name(kind + 2);
    if two && (ends(kind + 3) || tokens.is(kind + 3, Op::Assign)) {
        return Some((kind + 2, format!("expected `,` or `)` before `{}`", forms.text(kind + 2))));
    }
    let value = tokens.is_number(i + 2) || tokens.is_literal(i + 2) && tokens.is(i.wrapping_sub(1), Op::Assign);
    let number = tokens.is(i, Op::OpenParen) && tokens.is_name(i + 1) && value && ends(i + 3);
    number.then(|| (i + 2, format!("expected an operator or `)` before `{}`", forms.text(i + 2))))
}

fn type_behind_comma(forms: &Forms, comma: usize) -> Found {
    let tokens = forms.tokens;
    let flat = tokens.parent(comma).is_none_or(|up| {
        let block = tokens.block(up);
        block.is_some_and(|block| !matches!(block, Block::Init | Block::Enum))
    });
    let in_loop = tokens.parent(comma).is_some_and(|up| {
        tokens.is(up, Op::OpenParen) && tokens.is_word(up.wrapping_sub(1), Symbol::FOR) && forms.is_checked(comma)
    });
    let name = comma + 2 + usize::from(tokens.is(comma + 2, Op::Star));
    let declares = tokens.has_class(comma + 1, WordClass::BUILTIN)
        && tokens.is_name(name)
        && matches!(tokens.op(name + 1), Some(Op::Semicolon | Op::Assign));
    let qualified = tokens.is_name(comma + 1)
        && tokens.is(comma + 2, Op::Scope)
        && tokens.has_class(tokens.head(comma), WordClass::BUILTIN)
        && forms.is_in_code(comma)
        && forms.is_checked(comma);
    if !flat && !in_loop || !declares && !qualified {
        return None;
    }
    let in_angles = (tokens.head(comma)..comma).any(|k| tokens.is(k, Op::Less));
    (!in_angles).then(|| (comma + 1, format!("expected a name after `,`, not `{}`", forms.text(comma + 1))))
}

fn is_class_body(forms: &Forms, open: usize) -> bool {
    let first = forms.tokens.word(forms.first_word(open));
    forms.tokens.block(open) == Some(Block::Type)
        && matches!(first, Some(Symbol::STRUCT | Symbol::CLASS | Symbol::TEMPLATE))
}

fn is_named_type(forms: &Forms, open: usize) -> bool {
    let first = forms.first_word(open);
    let block = forms.tokens.block(open);
    let is_type = is_class_body(forms, open)
        || block == Some(Block::Type) && forms.tokens.is_word(first, Symbol::UNION)
        || block == Some(Block::Enum) && forms.tokens.is_word(first, Symbol::ENUM);
    is_type && (first..open).any(|k| forms.tokens.is_name(k))
}

fn compared(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let starts = forms.is_in_code(i) && forms.starts_statement(i) && forms.is_checked(i);
    let sign = tokens.is(i + 1, Op::Amp) || starts && tokens.is(i + 1, Op::Star);
    let name = i + 1 + usize::from(sign);
    let wrong = tokens.op(name + 1).filter(|op| {
        matches!(op, Op::Equal | Op::PlusAssign | Op::MinusAssign | Op::StarAssign | Op::SlashAssign)
            || starts && !sign && (*op == Op::NotEqual || *op == Op::Less && tokens.angle(name + 1).is_none())
    })?;
    tokens.is_name(name).then(|| (name + 1, format!("a declaration takes its value with `=`, not `{}`", wrong.text())))
}

fn at_name(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let label = i >= 2
        && tokens.is(i - 1, Op::Colon)
        && matches!(tokens.word(i - 2), Some(Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED));
    let behind_type = |k: usize| {
        let open = tokens.partner(k.wrapping_sub(1)).filter(|_| tokens.is(k.wrapping_sub(1), Op::CloseBrace));
        open.is_some_and(|open| matches!(tokens.block(open), Some(Block::Type | Block::Enum)))
    };
    let starts = |k: usize| forms.starts_statement(k) && !behind_type(k) || label;
    let listed = tokens.parent(i).is_some_and(|up| tokens.block(up) == Some(Block::Enum));
    if listed && matches!(tokens.op(i.wrapping_sub(1)), Some(Op::OpenBrace | Op::Comma)) {
        if tokens.is(i + 1, Op::Equal) {
            return Some((i + 1, "an enumerator takes its value with `=`, not `==`".to_string()));
        }
        let keyword = tokens.has_class(i + 1, WordClass::KEYWORD) || tokens.has_class(i + 1, WordClass::VALUE);
        if keyword && tokens.is_name(i + 2) {
            return Some((i + 1, format!("expected `,` or `}}` before `{}`", forms.text(i + 1))));
        }
    }
    let object = forms.is_in_code(i)
        && forms.is_checked(i)
        && tokens.is(i + 1, Op::Equal)
        && tokens.path_start(i.wrapping_sub(1)) < i
        && tokens.is_name(i - 1)
        && forms.starts_statement(tokens.path_start(i - 1));
    if object {
        return Some((i + 1, "a declaration takes its value with `=`, not `==`".to_string()));
    }
    let read = forms.is_in_code(i)
        && forms.is_checked(i)
        && tokens.is(i + 1, Op::OpenBracket)
        && tokens.is(i + 2, Op::CloseBracket)
        && (tokens.is(i.wrapping_sub(1), Op::Assign) && tokens.is(i + 3, Op::Semicolon)
            || forms.starts_statement(i) && !behind_type(i) && tokens.is(i + 3, Op::Dot));
    if read {
        return Some((i + 2, "expected an index in `[]`".to_string()));
    }
    if !tokens.is(i + 1, Op::OpenParen) {
        let index = forms.is_in_code(i)
            && forms.is_checked(i)
            && forms.starts_statement(i)
            && !behind_type(i)
            && tokens.is(i + 1, Op::OpenBracket)
            && tokens.is(i + 2, Op::CloseBracket)
            && tokens.is(i + 3, Op::Assign);
        return index.then(|| (i + 2, "expected an index in `[]`".to_string()));
    }
    let close = tokens.partner(i + 1)?;
    if !is_outside(forms, i) {
        return None;
    }
    let is_call = tokens.is(close + 1, Op::Semicolon)
        && starts(tokens.path_start(i))
        && (tokens.is_number(i + 2) || tokens.is_literal(i + 2));
    if is_call {
        let call = "a call can stand only inside a function".to_string();
        return Some((tokens.path_start(i), call));
    }
    let explicit =
        i > 0 && matches!(tokens.word(i - 1), Some(Symbol::EXPLICIT | Symbol::INLINE)) && forms.starts_statement(i - 1);
    let brace = tokens.parent(i).filter(|&brace| is_class_body(forms, brace))?;
    if !starts(i) && !explicit {
        return None;
    }
    let points = tokens.holds_declarator(i + 1);
    let named = i + 3 == close && tokens.name(i + 2).is_some_and(|name| !forms.is_type(name));
    let body_end = tokens.partner(close + 1).filter(|_| tokens.is(close + 1, Op::OpenBrace));
    let is_value = tokens.is(close + 1, Op::Assign) || body_end.is_some_and(|end| tokens.is(end + 1, Op::Semicolon));
    if points || named && is_value {
        return None;
    }
    let number = tokens.is_number(close + 2) && forms.text(close + 2) != "0";
    if tokens.is(close + 1, Op::Assign) && (tokens.is_name(close + 2) || number) {
        return Some((close + 2, "only `0`, `default` or `delete` can follow this `=`".to_string()));
    }
    let mut head = (forms.first_word(brace)..brace).take_while(|&k| !tokens.is(k, Op::Colon));
    let is_class_name = head.any(|k| tokens.word(k) == tokens.word(i));
    let has_body = tokens.is(close + 1, Op::OpenBrace) || tokens.is(close + 1, Op::Colon);
    let name = forms.text(i);
    (has_body && !is_class_name)
        .then(|| (i, format!("`{name}` needs a return type, or a constructor the name of its class")))
}

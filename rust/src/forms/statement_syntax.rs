mod attributes;

use super::Forms;
use crate::base::tokens::{Block, WordClass};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

type Found = Option<(usize, String)>;

pub fn rule_statement_syntax(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    let ways = Ways::of(&forms);
    for i in 0..forms.tokens.len() {
        if let Some((at, message)) = attributes::misplaced(&forms, i) {
            forms.report(at, message.to_string());
            continue;
        }
        if let Some((at, message)) = foreign(&forms, i) {
            forms.report_token(at, message);
            continue;
        }
        let place = Place::of(&forms, &ways, i);
        let found = match (place, forms.tokens.op(i), forms.tokens.word(i)) {
            (_, _, Some(Symbol::TEMPLATE)) => template_in_code(&forms, i),
            (None, _, Some(_)) if forms.tokens.is_name(i) && forms.is_in_code(i) => joined_brackets(&forms, i),
            (Some(Place::Code), Some(op), _) => operator_in_code(&forms, i, op),
            (Some(Place::Code), _, Some(word)) => word_in_code(&forms, i, word),
            (Some(Place::File), _, Some(word)) if is_outside(&forms, i) => at_file_level(&forms, i, word)
                .or_else(|| read_as_function(&forms, i).filter(|_| forms.tokens.is_name(i))),
            (Some(Place::File), Some(op @ (Op::Not | Op::Decrement)), _)
                if is_outside(&forms, i) && starts(&forms, i) =>
            {
                Some((i, format!("expected a declaration, not `{}`", op.text())))
            }
            (Some(Place::Class), _, Some(word)) => in_class(&forms, i, word),
            _ => None,
        };
        if let Some((at, message)) = found {
            forms.report_token(at, message);
        }
    }
    forms.out
}

fn foreign(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let next = i + 1;
    if tokens.is(i, Op::OpenParen) {
        return tuple_as_argument(forms, i);
    }
    let word = tokens.word(i)?;
    if word == Symbol::GOTO && tokens.is_any_word(next, &[Symbol::CASE, Symbol::DEFAULT]) {
        return Some((next, "expected the name of a label after `goto`".to_string()));
    }
    if word == Symbol::DEFER && tokens.is(next, Op::OpenBrace) && starts(forms, i) {
        let is_outside = matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type);
        return is_outside.then(|| (i, "`defer` can stand only inside a function".to_string()));
    }
    out_parameter(forms, i).or_else(|| misplaced_specifier(forms, i, word)).or_else(|| type_behind_name(forms, i))
}

fn misplaced_specifier(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    if !tokens.is_name(i + 1)
        || !tokens.has_class(i, WordClass::KEYWORD)
        || !forms.facts.is_complete()
        || forms.facts.is_type(word)
        || forms.state.macros.contains(forms.text(i))
    {
        return None;
    }
    let name = forms.text(i);
    if tokens.head(i) == i && tokens.is(i + 2, Op::Semicolon) {
        if word == Symbol::MUTABLE && forms.is_in_code(i) && starts(forms, i) && forms.is_checked(i) {
            return Some((i, "`mutable` applies only to a data member".to_string()));
        }
        let member = tokens.context(i) == Block::Type;
        if (member && word == Symbol::FINAL || (member || tokens.context(i) == Block::File) && word == Symbol::OVERRIDE)
            && forms.is_checked(i)
        {
            return Some((i, format!("`{name}` follows a method's parameter list, not its return type")));
        }
    }
    if !matches!(tokens.op(i.wrapping_sub(1)), Some(Op::OpenParen | Op::Comma))
        || !matches!(tokens.op(i + 2), Some(Op::Comma | Op::CloseParen))
        || !matches!(
            word,
            Symbol::STATIC
                | Symbol::INLINE
                | Symbol::EXPLICIT
                | Symbol::MUTABLE
                | Symbol::VIRTUAL
                | Symbol::FRIEND
                | Symbol::CONSTEXPR
                | Symbol::OVERRIDE
        )
    {
        return None;
    }
    let open = tokens.parent(i)?;
    let close = tokens.partner(open)?;
    let definition = tokens.is(open, Op::OpenParen)
        && tokens.is_name(open.wrapping_sub(1))
        && tokens.block(close + 1) == Some(Block::Function)
        && !tokens.is_certain_call(open);
    (definition && forms.is_checked(i)).then(|| (i, format!("`{name}` cannot appear on a parameter")))
}

fn out_parameter(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let next = i + 1;
    let opens = matches!(tokens.op(i.wrapping_sub(1)), Some(Op::OpenParen | Op::Comma));
    let name = tokens.name(i).filter(|&name| opens && !forms.is_type(name))?;
    let typed = forms.is_number_type(next) && tokens.is_name(i + 2);
    let message = match forms.text(i) {
        "out" if tokens.is_word(next, Symbol::CONST) => "an `out` parameter cannot be `const`",
        "in" if typed => "there is no `in` for parameters; write the type alone",
        "inout" if typed => "there is no `inout` for parameters; write `out` or a reference",
        _ => return None,
    };
    let is_free = !forms.state.macros.contains(tokens.names.text(name)) && forms.is_checked(i);
    is_free.then(|| (next, message.to_string()))
}

fn tuple_as_argument(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    let last = open.checked_sub(1)?;
    if !matches!(tokens.op(last), Some(Op::Less | Op::Comma)) {
        return None;
    }
    let close = tokens.partner(open)?;
    let is_type = |k: usize| tokens.is(k - 1, Op::Comma) && tokens.parent(k) == Some(open) && forms.is_number_type(k);
    if !(open + 2..close).any(is_type) {
        return None;
    }
    const LONGEST: usize = 64;
    let mut before = (0..=last).rev().take(LONGEST).take_while(|&k| !tokens.is(k, Op::Semicolon));
    let less = before.find(|&k| tokens.angle(k) > Some(close))?;
    let is_library = tokens.is_word(less.checked_sub(3)?, Symbol::STD) && tokens.is(less - 2, Op::Scope);
    let is_direct = tokens.parent(less) == tokens.parent(open);
    (is_library && is_direct)
        .then(|| (open, "a tuple cannot be a template argument; use `std::pair` or `std::tuple`".to_string()))
}

fn type_behind_name(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let is_field = tokens.is(i + 1, Op::Colon)
        && tokens.is_name(i)
        && forms.is_in_class(i)
        && tokens.is_word(i + 2, Symbol::STD)
        && tokens.is(i + 3, Op::Scope);
    if !is_field || !forms.starts_statement(i) {
        return None;
    }
    let last = tokens.angle(i + 5).unwrap_or(i + 4);
    let written = &forms.unit.source_text[tokens.at(i + 2)..tokens.end(last)];
    tokens
        .is(last + 1, Op::Semicolon)
        .then(|| (i, format!("the type comes before the name: write `{written} {}`", forms.text(i))))
}

#[derive(Clone, Copy, PartialEq)]
enum Place {
    File,
    Class,
    Code,
}

struct Ways(Vec<[Option<Place>; 3]>);

impl Ways {
    fn of(forms: &Forms) -> Ways {
        const START: [Option<Place>; 3] = [Some(Place::File), Some(Place::Class), Some(Place::Code)];
        let tokens = forms.tokens;
        let mut ways = Vec::with_capacity(tokens.len());
        for i in 0..tokens.len() {
            let way = if matches!(tokens.op(i), Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace)) {
                let outer = tokens.parent(i).map_or(START, |up| ways[up]);
                let block = tokens.block(i);
                START.map(|place| place?.within(block).and_then(|place| outer[place as usize]))
            } else {
                START
            };
            ways.push(way);
        }
        Ways(ways)
    }
}

impl Place {
    fn of(forms: &Forms, ways: &Ways, i: usize) -> Option<Place> {
        let place = forms.tokens.parent(i).map_or(Some(Place::File), |up| ways.0[up][Place::File as usize]);
        place.filter(|_| forms.is_checked(i))
    }

    fn within(self, block: Option<Block>) -> Option<Place> {
        match (block, self) {
            (Some(Block::Lambda), _) | (Some(Block::Type), Place::Code) => None,
            (Some(Block::Type), _) => Some(Place::Class),
            (Some(Block::Function | Block::Control | Block::Block), Place::Class) => None,
            (Some(Block::Function | Block::Control | Block::Block), _) => Some(Place::Code),
            _ => Some(self),
        }
    }
}

fn template_in_code(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    if !starts(forms, i) || !tokens.is(i + 1, Op::Less) {
        return None;
    }
    if !forms.is_in_code(i) {
        let class = tokens.parent(i)?;
        let end = tokens.angle(i + 1)?;
        if !forms.facts.is_complete()
            || !forms.is_in_class(i)
            || !forms.is_checked(class)
            || tokens.context(class) != Block::Function
            || !tokens.is_word(end + 1, Symbol::STATIC)
            || !tokens.is_word(end + 2, Symbol::VOID)
            || !tokens.is_name(end + 3)
            || !tokens.is(end + 4, Op::OpenParen)
            || !tokens.is_word(end + 5, Symbol::CONST)
            || !tokens.is_name(end + 6)
            || tokens.name(end + 6) != tokens.name(end - 1)
            || !tokens.is(end + 7, Op::Amp)
            || !tokens.is_name(end + 8)
            || !tokens.is(end + 9, Op::CloseParen)
        {
            return None;
        }
    }
    (!forms.is_in_dead_arm(i)).then(|| (i, "a template cannot stand inside a function".to_string()))
}

fn is_outside(forms: &Forms, i: usize) -> bool {
    forms.tokens.parent(i).is_none_or(|up| forms.tokens.block(up) == Some(Block::Namespace))
}

fn starts(forms: &Forms, i: usize) -> bool {
    let open = i.checked_sub(1).and_then(|last| forms.tokens.partner(last));
    let behind_type = open.is_some_and(|open| {
        forms.tokens.is(open, Op::OpenBrace)
            && matches!(forms.tokens.block(open), Some(Block::Type | Block::Enum | Block::Init | Block::Lambda))
    });
    forms.starts_statement(i) && !behind_type
}

fn operator_in_code(forms: &Forms, i: usize, op: Op) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    match op {
        Op::CloseParen if tokens.is(i + 1, Op::OpenBracket) && forms.facts.is_complete() => {
            let before = tokens.partner(i)?.checked_sub(1)?;
            if tokens.is(before, Op::Assign) || tokens.is_word(before, Symbol::RETURN) {
                return joined_brackets(forms, i);
            }
            None
        }
        Op::Scope if tokens.is(last, Op::OpenBracket) && tokens.word(i + 1).is_none() => {
            Some((i + 1, "expected a name after `::`".to_string()))
        }
        Op::Less if tokens.is_word(last, Symbol::RETURN) => Some((i, "expected a value before `<`".to_string())),
        Op::OpenParen if tokens.is(last, Op::Assign) && tokens.is(i + 1, Op::CloseParen) => {
            tokens.is(i + 2, Op::OpenBrace).then(|| (i, "a lambda starts with `[]`".to_string()))
        }
        Op::OpenParen if tokens.is_certain_call(i) => {
            let empty = tokens.is(i + 1, Op::OpenParen) && tokens.is(i + 2, Op::CloseParen) && tokens.is_number(i + 3);
            empty.then(|| (i + 2, "expected a value in `()`".to_string()))
        }
        Op::Question
            if tokens.ends_operand(last) && tokens.starts_operand(i + 1) && tokens.is(i + 2, Op::Semicolon) =>
        {
            Some((i + 2, "expected `:` after this value of `?`".to_string()))
        }
        Op::Colon => {
            let head = i.checked_sub(3).filter(|&head| tokens.is_word(head, Symbol::CASE))?;
            let label = tokens.is_name(head + 1) || tokens.is_number(head + 1);
            (label && tokens.is(last, Op::Colon)).then(|| (i, "one `:` ends a `case`".to_string()))
        }
        Op::Comma => {
            let head = tokens.head(i);
            let wrong = starts(forms, head)
                && head + 2 == i
                && tokens.is_name(head)
                && tokens.is_name(head + 1)
                && tokens.is_name(i + 1)
                && tokens.is(i + 2, Op::Dot);
            wrong.then(|| (i + 2, "expected `;` or `=` before `.` in a declaration".to_string()))
        }
        _ => None,
    }
}

fn word_in_code(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    let next = i + 1;
    match word {
        Symbol::WHILE => {
            let empty = tokens.is(next, Op::OpenParen) && tokens.is(i + 2, Op::CloseParen);
            empty.then(|| (i + 2, "`while` needs a condition".to_string()))
        }
        Symbol::FOR => {
            let written = tokens.is(next, Op::OpenParen)
                && tokens.is_word(i + 2, Symbol::STD)
                && tokens.is(i + 3, Op::Scope)
                && tokens.is(i + 5, Op::Less);
            let last = tokens.partner(next).filter(|_| tokens.is(next, Op::OpenParen))?;
            let test = (next..last).find(|&k| tokens.is(k, Op::Semicolon) && tokens.parent(k) == Some(next));
            if let Some(test) = test.filter(|&test| tokens.is(test + 4, Op::Semicolon)) {
                let op = tokens.op(test + 2).filter(|op| matches!(op, Op::Amp | Op::And | Op::Star));
                let declares = tokens.is_name(test + 1) && tokens.is_name(test + 3);
                return op.filter(|_| declares).map(|op| {
                    let (left, right) = (forms.text(test + 1), forms.text(test + 3));
                    let whole = format!("{left} {} {right}", op.text());
                    (test + 1, format!("the compiler reads `{whole}` here as a declaration; write `({whole})`"))
                });
            }
            let close = tokens.angle(i + 5).filter(|_| written)?;
            let list = (i + 5..close).any(|k| tokens.is(k, Op::Comma));
            let steps = (close..last).any(|k| tokens.is(k, Op::Semicolon) && tokens.parent(k) == Some(next));
            let name = format!("std::{}", forms.text(i + 4));
            (list && steps).then(|| {
                (
                    i + 5,
                    format!(
                        "a `for` with `;` cannot begin with `{name}<...>` and a comma in it; use `auto` or `using`"
                    ),
                )
            })
        }
        Symbol::ELSE => tokens.is(i.wrapping_sub(1), Op::OpenBrace).then(|| (i, "`else` without `if`".to_string())),
        Symbol::CATCH if tokens.is(next, Op::OpenBrace) => {
            Some((next, "`catch` needs `(...)` or the type it catches in parentheses".to_string()))
        }
        Symbol::CATCH => {
            let close = tokens.partner(next).filter(|_| tokens.is(next, Op::OpenParen))?;
            let comma = (next..close).find(|&k| tokens.parent(k) == Some(next) && tokens.is(k, Op::Comma))?;
            let plain =
                tokens.has_class(comma + 1, WordClass::BUILTIN) && !(next..comma).any(|k| tokens.is(k, Op::Less));
            plain.then(|| (comma, "`catch` takes one parameter".to_string()))
        }
        Symbol::RETURN if tokens.is_word(next, Symbol::STRUCT) => {
            Some((next, "expected a value after `return`, not `struct`".to_string()))
        }
        Symbol::AUTO => {
            let op = tokens.op(next).filter(|op| matches!(op, Op::Plus | Op::Or))?;
            Some((next, format!("expected a name after `auto`, not `{}`", op.text())))
        }
        Symbol::NOEXCEPT => {
            let in_value = tokens.is(i.wrapping_sub(1), Op::CloseParen)
                && tokens.is(next, Op::Star)
                && tokens.is_word(tokens.head(i), Symbol::RETURN);
            in_value.then(|| (i, "`noexcept` cannot stand here".to_string()))
        }
        Symbol::STATIC => {
            tokens.is_number(i.wrapping_sub(1)).then(|| (i, "expected an operator or `;` before `static`".to_string()))
        }
        Symbol::DEFER => {
            let counts = matches!(tokens.op(i.wrapping_sub(1)), Some(Op::Increment | Op::Decrement))
                && tokens.is_name(i.wrapping_sub(2))
                && tokens.is_name(next);
            counts.then(|| (i, "expected `;` before `defer`".to_string()))
        }
        Symbol::DELEGATE if starts(forms, i) && tokens.has_class(next, WordClass::BUILTIN) => {
            Some((i, "a `delegate` cannot be declared inside a function".to_string()))
        }
        _ if forms.is_number_type(i) || word == Symbol::VOID => type_in_code(forms, i),
        _ if tokens.is_name(i) || matches!(forms.text(i), "as" | "is") => name_in_code(forms, i),
        _ => None,
    }
}

fn type_in_code(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    if tokens.is(i + 1, Op::Dot) && tokens.word(i + 2).is_some() {
        return Some((i, format!("`{}` is a type and has no members", forms.text(i))));
    }
    if starts(forms, i) && forms.is_number_type(i + 1) && tokens.is_name(i + 2) {
        return Some((i + 1, format!("expected a name after `{}`, not `{}`", forms.text(i), forms.text(i + 1))));
    }
    let close = tokens.partner(i + 2).filter(|_| tokens.is(i + 2, Op::OpenParen));
    if starts(forms, i) && tokens.is_name(i + 1) && close.is_some_and(|close| tokens.is(close + 1, Op::OpenBrace)) {
        return Some((i + 1, "a function cannot be defined inside a function; use a lambda".to_string()));
    }
    let as_value = tokens.is(last, Op::Assign)
        && tokens.is(i + 1, Op::Semicolon)
        && !tokens.is_word(tokens.head(i), Symbol::USING)
        && tokens.has_class(tokens.head(i), WordClass::BUILTIN);
    as_value.then(|| (i, format!("`{}` is a type, not a value", forms.text(i))))
}

fn joined_brackets(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let joined = tokens.is(i + 1, Op::OpenBracket)
        && tokens.is(i + 2, Op::OpenBracket)
        && tokens.is(i + 3, Op::CloseBracket)
        && tokens.at(i + 2) == tokens.at(i + 1) + 1;
    joined.then(|| (i + 1, "`[[` starts an attribute; put a blank between the two `[`".to_string()))
}

fn name_in_code(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let text = forms.text(i);
    if let Some(found) = joined_brackets(forms, i) {
        return Some(found);
    }
    if text == "finally" && tokens.is(i.wrapping_sub(1), Op::CloseBrace) && tokens.is(i + 1, Op::OpenBrace) {
        return Some((i, "there is no `finally`".to_string()));
    }
    let cast = matches!(text, "as" | "is")
        && tokens.is_word(i.wrapping_sub(2), Symbol::RETURN)
        && tokens.is_name(i - 1)
        && forms.is_number_type(i + 1);
    cast.then(|| (i, format!("there is no `{text}` operator")))
}

fn at_file_level(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    let next = i + 1;
    let next_delegate = word == Symbol::DELEGATE
        && tokens.is(i.wrapping_sub(1), Op::CloseParen)
        && tokens.is_word(tokens.head(i), Symbol::DELEGATE);
    if !starts(forms, i) && !next_delegate {
        return None;
    }
    match word {
        Symbol::NAMESPACE if tokens.is_name(next) && tokens.is(i + 2, Op::Semicolon) => {
            Some((i + 2, "a namespace needs `{ }`".to_string()))
        }
        Symbol::IF if tokens.is(next, Op::OpenParen) => Some((i, "`if` can stand only inside a function".to_string())),
        Symbol::CONCEPT if tokens.is_name(next) && tokens.is(i + 2, Op::Assign) => {
            Some((i, "a concept needs `template<...>` before it".to_string()))
        }
        Symbol::VOID if tokens.is_word(next, Symbol::VOID) => {
            Some((next, "expected a name after `void`, not `void`".to_string()))
        }
        Symbol::DELEGATE => {
            let open = (next..tokens.len())
                .take_while(|&k| !tokens.is(k, Op::Semicolon))
                .find(|&k| tokens.is(k, Op::OpenParen))?;
            let behind = tokens.partner(open)? + 1;
            let default = (open..behind).find(|&k| tokens.parent(k) == Some(open) && tokens.is(k, Op::Assign));
            if let Some(default) = default {
                return Some((default, "a parameter of a delegate cannot have a default value".to_string()));
            }
            let wrong = tokens.op(behind).filter(|op| matches!(op, Op::OpenBrace | Op::Comma))?;
            Some((behind, format!("expected `;` after this delegate, not `{}`", wrong.text())))
        }
        Symbol::NEW => Some((i, "a statement can stand only inside a function".to_string())),
        Symbol::CONST if tokens.is_word(next, Symbol::STD) && tokens.is(i + 2, Op::Dot) => {
            Some((i + 2, "a name of `std` needs `::`, not `.`".to_string()))
        }
        _ if calls_with_member(forms, i) => Some((i, "a statement can stand only inside a function".to_string())),
        _ if tokens.is_name(i) => {
            let call =
                tokens.is(next, Op::OpenParen) && tokens.is(i + 2, Op::CloseParen) && tokens.is(i + 3, Op::Semicolon);
            let value = tokens.is(next, Op::Assign) && tokens.is_number(i + 2) && tokens.is(i + 3, Op::Semicolon);
            (call || value).then(|| (i, "a statement can stand only inside a function".to_string()))
        }
        _ => None,
    }
}

fn calls_with_member(forms: &Forms, first: usize) -> bool {
    let tokens = forms.tokens;
    let Some(k) = path_end(forms, first) else { return false };
    if tokens.is(k, Op::Dot) {
        return tokens.is_name(first) && tokens.is_name(k + 1);
    }
    let opens = matches!(tokens.op(k), Some(Op::OpenParen | Op::OpenBrace | Op::OpenBracket));
    let Some(close) = tokens.partner(k).filter(|_| opens) else { return false };
    let reads = |k: usize| matches!(tokens.op(k), Some(Op::Dot | Op::Arrow)) && !tokens.is(k + 1, Op::Dot);
    tokens.is(close + 1, Op::Semicolon) && (k..close).any(reads)
}

fn path_end(forms: &Forms, first: usize) -> Option<usize> {
    let tokens = forms.tokens;
    let mut k = first;
    loop {
        if !tokens.is_name(k) && !forms.is_number_type(k) && !tokens.is_word(k, Symbol::STATIC_CAST) {
            return None;
        }
        k += 1;
        if let Some(close) = tokens.angle(k).filter(|_| tokens.is(k, Op::Less)) {
            k = close + 1;
        }
        if !tokens.is(k, Op::Scope) {
            return Some(k);
        }
        k += 1;
    }
}

fn read_as_function(forms: &Forms, name: usize) -> Found {
    let tokens = forms.tokens;
    let (open, first) = (name + 1, name + 2);
    let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
    let head = tokens.head(name);
    let before = name.checked_sub(1).filter(|&before| before >= head)?;
    let typed = tokens.is_name(before)
        || forms.is_number_type(before)
        || matches!(tokens.op(before), Some(Op::Greater | Op::Star | Op::Amp));
    let declares = typed
        && tokens.parent(name).is_none()
        && tokens.is(close + 1, Op::Semicolon)
        && starts(forms, head)
        && (tokens.is_name(head) || forms.is_number_type(head) || tokens.is_word(head, Symbol::CONST));
    if !declares {
        return None;
    }
    let message = "outside of a function these `( )` are read as parameters; write `=` before the value";
    if tokens.is(first, Op::OpenBracket) && !tokens.is(first + 1, Op::OpenBracket) {
        return Some((first, message.to_string()));
    }
    let inner = path_end(forms, first).filter(|&k| tokens.is_name(first) && tokens.is(k - 1, Op::Greater))?;
    if tokens.is(inner, Op::OpenBrace) {
        return Some((inner, message.to_string()));
    }
    let end = tokens.partner(inner).filter(|_| tokens.is(inner, Op::OpenParen))?;
    let calls = |k: usize| {
        let starts = k == inner + 1 || tokens.is(k - 1, Op::Comma) && tokens.parent(k) == Some(inner);
        let opens = path_end(forms, k).is_some_and(|k| matches!(tokens.op(k), Some(Op::OpenParen | Op::OpenBrace)));
        starts && (opens || tokens.is_word(k, Symbol::NEW))
    };
    (inner + 1..end).find(|&k| calls(k)).map(|k| (k, message.to_string()))
}

fn in_class(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    if !starts(forms, i) || !forms.is_in_class(i) {
        return None;
    }
    if word == Symbol::STATIC && tokens.is_word(i + 1, Symbol::PROPERTY) && !tokens.is(i + 2, Op::Semicolon) {
        return Some((i, "a `property` cannot be `static`".to_string()));
    }
    if tokens.has_class(i, WordClass::BUILTIN) && word != Symbol::AUTO && tokens.is(i + 1, Op::Semicolon) {
        return Some((i + 1, format!("expected a name after `{}`", forms.text(i))));
    }
    let value =
        tokens.is_name(i) && tokens.is(i + 1, Op::Assign) && tokens.is_number(i + 2) && tokens.is(i + 3, Op::Semicolon);
    value.then(|| (i, "a statement can stand only inside a function".to_string()))
}

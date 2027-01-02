mod operands;

use super::{is_file_scope, Forms};
use crate::base::tokens::{Block, WordClass};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

type Found = Option<(usize, String)>;

const LONGEST_CHOICE: usize = 2000;
const CASTS: [Symbol; 4] = [Symbol::STATIC_CAST, Symbol::REINTERPRET_CAST, Symbol::CONST_CAST, Symbol::DYNAMIC_CAST];
const NO_NAMES: [Symbol; 13] = [
    Symbol::NEW,
    Symbol::DELETE,
    Symbol::DEFAULT,
    Symbol::UNION,
    Symbol::TEMPLATE,
    Symbol::EXPLICIT,
    Symbol::SWITCH,
    Symbol::CLASS,
    Symbol::THIS,
    Symbol::ASM,
    Symbol::CO_AWAIT,
    Symbol::CO_RETURN,
    Symbol::CO_YIELD,
];

const NO_VALUES: [Symbol; 29] = [
    Symbol::ALIGNAS,
    Symbol::FRIEND,
    Symbol::INLINE,
    Symbol::MUTABLE,
    Symbol::VIRTUAL,
    Symbol::BREAK,
    Symbol::CASE,
    Symbol::CATCH,
    Symbol::CONCEPT,
    Symbol::CONSTEVAL,
    Symbol::CONSTEXPR,
    Symbol::CONSTINIT,
    Symbol::CONTINUE,
    Symbol::DO,
    Symbol::ELSE,
    Symbol::EXPLICIT,
    Symbol::FOR,
    Symbol::NAMESPACE,
    Symbol::PRIVATE,
    Symbol::PROTECTED,
    Symbol::PUBLIC,
    Symbol::RETURN,
    Symbol::STATIC,
    Symbol::STATIC_ASSERT,
    Symbol::SWITCH,
    Symbol::TEMPLATE,
    Symbol::TRY,
    Symbol::TYPEDEF,
    Symbol::USING,
];
const NO_VALUES_BUT_CASTS: [Symbol; 6] =
    [Symbol::AUTO, Symbol::CLASS, Symbol::ENUM, Symbol::STRUCT, Symbol::UNION, Symbol::VOLATILE];
const NO_STATEMENTS: [Symbol; 5] =
    [Symbol::CONCEPT, Symbol::EXPLICIT, Symbol::PRIVATE, Symbol::PROTECTED, Symbol::PUBLIC];
const NO_MEMBERS: [Symbol; 10] = [
    Symbol::ALIGNOF,
    Symbol::BREAK,
    Symbol::CONTINUE,
    Symbol::DEFAULT,
    Symbol::DYNAMIC_CAST,
    Symbol::SIZEOF,
    Symbol::STATIC_CAST,
    Symbol::SWITCH,
    Symbol::TRY,
    Symbol::TYPEID,
];
const KEYWORD_NAMES: [Symbol; 39] = [
    Symbol::ALIGNAS,
    Symbol::INLINE,
    Symbol::NOEXCEPT,
    Symbol::ALIGNOF,
    Symbol::AUTO,
    Symbol::BREAK,
    Symbol::CASE,
    Symbol::CATCH,
    Symbol::CONSTEVAL,
    Symbol::CONSTEXPR,
    Symbol::CONSTINIT,
    Symbol::CONTINUE,
    Symbol::DECLTYPE,
    Symbol::DO,
    Symbol::DYNAMIC_CAST,
    Symbol::ELSE,
    Symbol::ENUM,
    Symbol::FALSE,
    Symbol::FOR,
    Symbol::IF,
    Symbol::NAMESPACE,
    Symbol::NULLPTR,
    Symbol::PRIVATE,
    Symbol::PROTECTED,
    Symbol::PUBLIC,
    Symbol::RETURN,
    Symbol::SIZEOF,
    Symbol::STATIC,
    Symbol::STATIC_ASSERT,
    Symbol::STATIC_CAST,
    Symbol::STRUCT,
    Symbol::THROW,
    Symbol::TRUE,
    Symbol::TRY,
    Symbol::TYPEDEF,
    Symbol::TYPEID,
    Symbol::USING,
    Symbol::VOID,
    Symbol::WHILE,
];
const DECLARES: [Symbol; 6] =
    [Symbol::CONSTEXPR, Symbol::CONSTEVAL, Symbol::CONSTINIT, Symbol::INLINE, Symbol::STATIC, Symbol::TYPEDEF];
const TYPELESS: [Symbol; 10] = [
    Symbol::VIRTUAL,
    Symbol::STATIC,
    Symbol::CONST,
    Symbol::CONSTEXPR,
    Symbol::CONSTEVAL,
    Symbol::CONSTINIT,
    Symbol::INLINE,
    Symbol::MUTABLE,
    Symbol::VOLATILE,
    Symbol::TYPEDEF,
];
const NO_VALUE_OPS: [Op; 19] = [
    Op::Greater,
    Op::GreaterEqual,
    Op::LessEqual,
    Op::Spaceship,
    Op::ShiftLeft,
    Op::ShiftRight,
    Op::Pipe,
    Op::Caret,
    Op::And,
    Op::Or,
    Op::Arrow,
    Op::Dot,
    Op::Colon,
    Op::Question,
    Op::StarAssign,
    Op::SlashAssign,
    Op::PipeAssign,
    Op::PercentAssign,
    Op::Less,
];

/// The parser refuses these in every place: in templates, generic lambdas and dead arms as well.
pub fn rule_grammar(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut forms = Forms::new(unit, state, "stmt");
    parens(&mut forms);
    let mut next = 0;
    for i in 0..forms.tokens.len() {
        if i < next {
            continue;
        }
        let found = match (forms.tokens.op(i), forms.tokens.word(i)) {
            (Some(Op::Less), _) => operands::comparison(&forms, i).or_else(|| at_operator(&forms, i, Op::Less)),
            (Some(op), _) => at_operator(&forms, i, op),
            (_, Some(word)) => at_word(&forms, i, word),
            _ => at_value(&forms, i),
        };
        let found = found.or_else(|| in_wrong_place(&forms, i)).or_else(|| cannot_follow(&forms, i));
        if is_default_lambda(&forms, i) {
            forms.report_token(i, "a `=>` lambda cannot be a default value; write `[](...) { ... }`".to_string());
            if let Some(check) = local_default_lambda(&forms, i) {
                forms.out.last_mut().unwrap().local = Some(check);
            }
        }
        if let Some(name) = joined_to_struct(&forms, i) {
            let message = format!("expected `;` before `{}`: the struct ends here", forms.text(name));
            forms.report_token(name, message);
        }
        if let Some((at, message)) = found {
            forms.report_token(at, message);
            if at == i && forms.tokens.is_word(i, Symbol::NAMESPACE) && forms.tokens.is(i + 1, Op::OpenBrace) {
                if let Some(open) = forms.tokens.parent(i).filter(|&k| forms.tokens.block(k) == Some(Block::Function)) {
                    let at = forms.tokens.at(i) as u32;
                    forms.out.last_mut().unwrap().local = Some(crate::base::LocalCheck::Syntax {
                        part: crate::base::Obligation::Namespace,
                        owner: forms.tokens.at(open) as u32,
                        target: at,
                        at,
                    });
                }
            }
            let ends = |&k: &usize| matches!(forms.tokens.op(k), Some(Op::Semicolon | Op::OpenBrace | Op::CloseBrace));
            next = (at..forms.tokens.len()).find(ends).unwrap_or(at) + 1;
        }
    }
    forms.out
}

fn joined_to_struct(forms: &Forms, i: usize) -> Option<usize> {
    let tokens = forms.tokens;
    let starts = tokens.is_word(i, Symbol::STRUCT) && forms.is_in_code(i) && tokens.is(i + 2, Op::OpenBrace);
    let close = tokens.partner(i + 2).filter(|_| starts && tokens.is_name(i + 1))?;
    let assigned = tokens.is_name(close + 1)
        && tokens.is(close + 2, Op::Assign)
        && tokens.is_number(close + 3)
        && tokens.is(close + 4, Op::Semicolon);
    let built = (i + 3..close).any(|k| tokens.word(k) == tokens.word(i + 1) || tokens.is_word(k, Symbol::USING));
    (assigned && !built).then_some(close + 1)
}

fn local_default_lambda(forms: &Forms, i: usize) -> Option<crate::base::LocalCheck> {
    let tokens = forms.tokens;
    let params = tokens.parent(i)?;
    let method = params.checked_sub(1)?;
    let class = tokens.parent(method)?;
    let end = tokens.partner(i)? + 2;
    if !forms.is_in_class(method)
        || !forms.is_in_code(class)
        || params + 4 != i
        || !tokens.is_name(params + 1)
        || !tokens.is_name(params + 2)
        || !tokens.is(end, Op::OpenBrace)
        || tokens.partner(end)? + 1 != tokens.partner(params)?
        || !tokens.is(tokens.partner(params)? + 1, Op::OpenBrace)
    {
        return None;
    }
    Some(crate::base::LocalCheck::Syntax {
        part: crate::base::Obligation::DefaultLambda,
        owner: tokens.at(class) as u32,
        target: tokens.at(method) as u32,
        at: tokens.at(i) as u32,
    })
}

fn is_default_lambda(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    let close = tokens.partner(i).filter(|_| tokens.is(i, Op::OpenParen));
    close.is_some_and(|close| tokens.is(close + 1, Op::FatArrow))
        && is_assign(forms, i.wrapping_sub(1))
        && !forms.is_in_code(i)
        && tokens.parent(i).is_some_and(|up| {
            tokens.is(up, Op::OpenParen) && tokens.is_name(up.wrapping_sub(1)) && !tokens.is_certain_call(up)
        })
}

fn in_wrong_place(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let asked = asks_for_value(forms, last);
    if let Some(op) = tokens.op(i) {
        let opened = i == 0
            || matches!(tokens.op(last), Some(Op::Semicolon | Op::OpenBrace))
            || word_before_paren(forms, last)
                .is_some_and(|head| tokens.is_any_word(head, &[Symbol::IF, Symbol::WHILE, Symbol::FOR]));
        let starts_code = opened && forms.is_in_code(i) && !body_of(forms, i, Symbol::MATCH);
        let listed = NO_VALUE_OPS.contains(&op);
        let operates = listed || matches!(op, Op::Equal | Op::NotEqual | Op::Slash | Op::Percent | Op::FatArrow);
        let indexes = tokens.is(last, Op::OpenBracket) && opens_value(forms, last);
        let wrong = indexes && (operates || matches!(op, Op::PlusAssign | Op::Comma | Op::Assign))
            || listed && (asked || opens_value(forms, last) && !matches!(op, Op::Dot | Op::Colon))
            || operates && starts_code
            || tokens.is(i, Op::FatArrow) && asked
            || starts_code && op == Op::Comma
            || op == Op::Comma && asked && !tokens.is(last, Op::Assign)
            || matches!(op, Op::Dot | Op::Colon | Op::FatArrow)
                && is_call(forms, last)
                && !tokens.is(i + 2, Op::Assign);
        if wrong {
            return got(forms, i, "a value");
        }
        let member = matches!(
            op,
            Op::Greater
                | Op::Spaceship
                | Op::ShiftRight
                | Op::Arrow
                | Op::Dot
                | Op::Comma
                | Op::Colon
                | Op::Ellipsis
                | Op::FatArrow
        );
        let behind = tokens.partner(last).is_some_and(|open| tokens.block(open) == Some(Block::Function));
        if member && (opened || behind && tokens.is(last, Op::CloseBrace)) && outside(forms, i) {
            return unexpected(forms, i);
        }
        let shifts = tokens.is(last, Op::Greater)
            && tokens.is(i.wrapping_sub(2), Op::Greater)
            && !(tokens.head(last)..last).any(|k| tokens.is(k, Op::Less))
            && finishes_value(forms, i.wrapping_sub(3));
        if op == Op::Semicolon && (shifts || ends_open(forms, last)) {
            return got(forms, i, "a value");
        }
        if op == Op::Ellipsis && is_plain(forms, i + 1) && (asked || starts_code || is_call(forms, last)) {
            return got(forms, i + 1, "`;`");
        }
        if op == Op::OpenParen && tokens.is(i + 2, Op::Comma) && forms.is_number_type(i + 1) {
            let close = tokens.partner(i)?;
            let declares = starts_code && tokens.is_name(close + 1);
            let returns = tokens.is(last, Op::Arrow)
                && tokens
                    .partner(last.wrapping_sub(1))
                    .is_some_and(|open| tokens.is(open.wrapping_sub(1), Op::CloseBracket));
            return (declares || returns).then(|| unexpected(forms, i + 1)).flatten();
        }
        let negates = matches!(op, Op::Not | Op::Tilde) && finishes_value(forms, last);
        return negates.then(|| got(forms, i, "`;` or an operator")).flatten();
    }
    let word = tokens.word(i)?;
    let next = i + 1;
    let indexes = tokens.is(last, Op::OpenBracket) && opens_value(forms, last);
    let valued = asked || is_separator(forms, last) || indexes;
    let condition = tokens.is_any_word(last.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH, Symbol::FOR]);
    if NO_VALUES.contains(&word) && (valued || is_group(forms, last) && !condition)
        || NO_VALUES_BUT_CASTS.contains(&word) && valued && tokens.is_name(next)
        || word == Symbol::THROW && is_binary(forms, last)
        || word == Symbol::DEFAULT && valued && !tokens.is(last, Op::Assign)
        || word == Symbol::NOEXCEPT && valued && is_plain(forms, next)
    {
        return got(forms, i, "a value");
    }
    if KEYWORD_NAMES.contains(&word) && is_type_word(forms, last) {
        let named = matches!(tokens.op(next), Some(Op::Assign | Op::CloseParen | Op::Comma | Op::Semicolon));
        let read_as_name = tokens.is_any_word(i, &[Symbol::ALIGNAS, Symbol::INLINE, Symbol::NOEXCEPT]);
        let at = if starts(forms, last) && forms.is_in_code(i) && !read_as_name { last } else { i };
        return named.then(|| (at, format!("`{}` is a keyword and cannot be used as a name", forms.text(i))));
    }
    let joins = tokens.has_class(i, WordClass::OPERATOR) || tokens.has_class(i, WordClass::BUILTIN);
    if tokens.has_class(i, WordClass::KEYWORD) && !joins && finishes_value(forms, last) {
        return got(forms, i, "`;` or an operator");
    }
    let opened = i == 0 || matches!(tokens.op(last), Some(Op::Semicolon | Op::OpenBrace));
    let starts_code = opened && forms.is_in_code(i);
    if word == Symbol::REQUIRES && (valued || starts_code) && is_plain(forms, next) {
        return got(forms, next, "`{`");
    }
    if word == Symbol::OPERATOR && (valued || starts_code) && tokens.is_name(next) && !tokens.is(i + 2, Op::OpenParen) {
        return got(forms, next, "an operator");
    }
    if word == Symbol::CATCH && starts_code {
        return Some((i, "`catch` without `try`".to_string()));
    }
    if tokens.is_name(next) && tokens.is(i + 2, Op::Semicolon) && starts(forms, i) && outside(forms, i) {
        if tokens.is_any_word(i, &[Symbol::CATCH, Symbol::CONCEPT, Symbol::OPERATOR]) {
            return unexpected(forms, i);
        }
        if word == Symbol::REQUIRES {
            return got(forms, i + 2, "a declaration");
        }
    }
    const VALUES: [Symbol; 7] =
        [Symbol::TRUE, Symbol::FALSE, Symbol::NULLPTR, Symbol::THIS, Symbol::FINAL, Symbol::OVERRIDE, Symbol::PROPERTY];
    if tokens.is_any_word(i, &VALUES) {
        return (valued && tokens.is_name(next)).then(|| got(forms, next, "an operator")).flatten();
    }
    if is_plain(forms, next) {
        if tokens.is_any_word(i, &[Symbol::ALIGNOF, Symbol::DECLTYPE, Symbol::TYPEID, Symbol::STATIC_ASSERT]) {
            return got(forms, next, "`(`");
        }
        if CASTS.contains(&word) {
            return got(forms, next, "`<`");
        }
    }
    if !starts(forms, i) {
        return None;
    }
    if outside(forms, i) {
        if NO_MEMBERS.contains(&word) {
            return Some((i, format!("`{}` can stand only inside a function", forms.text(i))));
        }
    } else if forms.is_in_code(i) {
        if NO_STATEMENTS.contains(&word) && !tokens.is(next, Op::Colon) {
            return unexpected(forms, i);
        }
        let expected = match word {
            Symbol::BREAK | Symbol::CONTINUE if tokens.is(next, Op::OpenBrace) => return got(forms, next, "`;`"),
            Symbol::BREAK | Symbol::CONTINUE => "`;`",
            Symbol::SWITCH | Symbol::FOR => "`(`",
            Symbol::TRY => "`{`",
            Symbol::DEFAULT => "`:`",
            _ => return unnamed(forms, i),
        };
        return is_plain(forms, next).then(|| got(forms, next, expected)).flatten();
    }
    unnamed(forms, i)
}

fn cannot_follow(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.checked_sub(1)?;
    let (op, word) = (tokens.op(i), tokens.word(i));
    let is_keyword = tokens.has_class(i, WordClass::KEYWORD)
        && !tokens.has_class(i, WordClass::OPERATOR)
        && !tokens.has_class(i, WordClass::BUILTIN);
    let turns_type = tokens.is_any_word(i, &[Symbol::CONST, Symbol::VOLATILE]);
    let up = tokens.parent(i);
    let in_code = forms.is_in_code(i);
    let calculates = matches!(
        op,
        Some(
            Op::Or
                | Op::Pipe
                | Op::Caret
                | Op::Tilde
                | Op::Not
                | Op::Greater
                | Op::LessEqual
                | Op::ShiftLeft
                | Op::Increment
                | Op::Decrement
                | Op::Dot
                | Op::Ellipsis
                | Op::FatArrow
                | Op::Slash
                | Op::Percent
                | Op::Plus
                | Op::Minus
                | Op::NotEqual
                | Op::Question
        )
    );
    if tokens.is_name(last) && i > 1 {
        let typed = forms.is_number_type(i - 2);
        let refused = calculates || is_keyword || matches!(op, Some(Op::Star | Op::Amp | Op::And));
        if typed && refused && starts(forms, i - 2) && (in_code || outside(forms, i)) {
            return got(forms, i, "`;` or `=`");
        }
        let before = tokens.op(i.wrapping_sub(3));
        let takes = up.is_some_and(|up| {
            let head = up.wrapping_sub(1);
            tokens.is(up, Op::OpenParen) && (tokens.is_name(head) || tokens.is(head, Op::CloseBracket))
        });
        let refused = refused || matches!(op, Some(Op::Less | Op::Arrow | Op::Colon)) || tokens.is_literal(i);
        let variadic = op == Some(Op::Ellipsis) && tokens.is(i + 1, Op::CloseParen);
        if typed && refused && takes && !variadic && matches!(before, Some(Op::OpenParen | Op::Comma)) {
            return got(forms, i, "`,` or `)`");
        }
        let listed = up.is_some_and(|up| tokens.block(up) == Some(Block::Enum))
            && matches!(tokens.op(i - 2), Some(Op::OpenBrace | Op::Comma));
        let refused = refused || matches!(op, Some(Op::StarAssign | Op::PlusAssign));
        let declares = tokens.is_any_word(i, &[Symbol::CONSTEXPR, Symbol::STATIC, Symbol::TYPEDEF]);
        if listed && refused && !declares {
            return got(forms, i, "`,` or `}`");
        }
        let heads = tokens.is_any_word(i - 2, &[Symbol::STRUCT, Symbol::CLASS]) && starts(forms, i - 2);
        let refused = calculates
            || is_keyword && !turns_type && !tokens.is_any_word(i, &[Symbol::FINAL, Symbol::OPERATOR])
            || matches!(op, Some(Op::Arrow | Op::Equal));
        let named = tokens.is_any_word(i, &[Symbol::OVERRIDE, Symbol::PROPERTY, Symbol::MATCH, Symbol::INTERFACE])
            && !matches!(tokens.op(i + 1), Some(Op::Colon | Op::OpenBrace));
        if heads && refused && !named {
            return got(forms, i, "`{`, `:` or `;`");
        }
    }
    if tokens.is(last, Op::CloseParen) {
        let open = tokens.partner(last)?;
        let name = open.checked_sub(1).filter(|&name| tokens.is_name(name))?;
        let ends = is_keyword || matches!(op, Some(Op::Tilde | Op::Not | Op::Colon | Op::FatArrow));
        if in_code && word == Some(Symbol::NOEXCEPT) && is_call(forms, open) && tokens.is(i + 1, Op::Star) {
            return got(forms, i, "`;` or an operator");
        }
        if ends && in_code && tokens.is_certain_call(open) && starts(forms, name) {
            return got(forms, i, "`;`");
        }
        let refused = calculates && op != Some(Op::Ellipsis)
            || matches!(op, Some(Op::Less | Op::Equal | Op::Ellipsis))
            || tokens.is_any_word(i, &[Symbol::DO, Symbol::ELSE, Symbol::MUTABLE])
            || tokens.is_number(i)
            || tokens.is_literal(i);
        let function = name > 0 && is_type_word(forms, name - 1) && starts(forms, name - 1);
        return (refused && function && is_file_scope(forms, i)).then(|| got(forms, i, "`{`")).flatten();
    }
    let around = if op == Some(Op::CloseParen) { tokens.partner(i) } else { up };
    let condition = around.is_some_and(|up| {
        tokens.is(up, Op::OpenParen)
            && tokens.is_any_word(up.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH])
    });
    let inside = is_plain(forms, last)
        && up.is_some_and(|up| is_call(forms, up) || is_group(forms, up))
        && opens_value(forms, tokens.path_start(last).wrapping_sub(1));
    let value = tokens.is_literal(i) || tokens.is_any_word(i, &[Symbol::TRUE, Symbol::FALSE, Symbol::THIS]);
    if inside && !turns_type && (is_keyword || matches!(op, Some(Op::Not | Op::Tilde)) || condition && value) {
        return got(forms, i, "`)` or an operator");
    }
    if op == Some(Op::CloseParen) && condition {
        let operand = last.wrapping_sub(1);
        let open = matches!(
            tokens.op(last),
            Some(Op::Star | Op::Amp | Op::And | Op::Pipe | Op::Caret | Op::Less | Op::Greater | Op::ShiftLeft)
                | Some(Op::Question | Op::Arrow | Op::Dot | Op::Scope)
        );
        let alone = is_plain(forms, operand) && tokens.is(operand.wrapping_sub(1), Op::OpenParen);
        return (open && alone).then(|| got(forms, i, "a value")).flatten();
    }
    let wrong =
        matches!(op, Some(Op::Greater | Op::Arrow | Op::Dot | Op::Comma | Op::Colon | Op::Ellipsis | Op::FatArrow))
            || word.is_some_and(|word| KEYWORD_NAMES.contains(&word) && !DECLARES.contains(&word));
    if in_code && wrong && forms.is_number_type(last) && starts(forms, last) {
        return unexpected(forms, last);
    }
    None
}

fn finishes_value(forms: &Forms, last: usize) -> bool {
    let tokens = forms.tokens;
    is_plain(forms, last)
        && forms.is_in_code(last)
        && asks_for_value(forms, tokens.path_start(last).wrapping_sub(1))
        && tokens.parent(last).is_none_or(|up| tokens.block(up) != Some(Block::Init))
}

fn ends_open(forms: &Forms, last: usize) -> bool {
    let open = matches!(
        forms.tokens.op(last),
        Some(
            Op::Star
                | Op::Amp
                | Op::And
                | Op::Pipe
                | Op::Caret
                | Op::Less
                | Op::Greater
                | Op::GreaterEqual
                | Op::Spaceship
                | Op::ShiftLeft
                | Op::ShiftRight
                | Op::Question
                | Op::Arrow
                | Op::Dot
                | Op::Comma
        )
    );
    let tokens = forms.tokens;
    let closes = matches!(tokens.op(last), Some(Op::Greater | Op::GreaterEqual | Op::ShiftRight))
        && (tokens.head(last)..last).any(|k| tokens.is(k, Op::Less));
    open && !closes && finishes_value(forms, last.wrapping_sub(1))
}

fn unnamed(forms: &Forms, first: usize) -> Found {
    let tokens = forms.tokens;
    let mut name = first;
    while tokens.is_any_word(name, &TYPELESS) {
        name += 1;
    }
    let inside = !outside(forms, first);
    if name == first {
        let named = tokens.is_name(first + 1) && tokens.is(first + 2, Op::Semicolon);
        return match tokens.word(first)? {
            Symbol::USING | Symbol::TYPENAME if named => got(forms, first + 1, "a complete declaration"),
            Symbol::ENUM if named && inside => unexpected(forms, first),
            _ => None,
        };
    }
    let end = name + 1;
    let ends = tokens.is(end, Op::Semicolon) || tokens.is(end, Op::Assign);
    if !tokens.is_name(name) || !ends || inside && !forms.is_in_code(first) {
        return None;
    }
    let types = tokens.is_word(first, Symbol::TYPEDEF);
    if inside && !types {
        let refused = [Symbol::STATIC, Symbol::CONST, Symbol::CONSTEXPR, Symbol::VOLATILE];
        return tokens
            .is_any_word(first, &refused)
            .then(|| (first, format!("`{}` needs a type or `auto` here", forms.text(first))));
    }
    got(forms, end, "a name")
}

fn got(forms: &Forms, i: usize, expected: &str) -> Found {
    Some((i, format!("expected {expected} before `{}`", forms.text(i))))
}

fn unexpected(forms: &Forms, i: usize) -> Found {
    Some((i, format!("`{}` cannot stand here", forms.text(i))))
}

fn starts(forms: &Forms, i: usize) -> bool {
    let labelled = i > 1
        && forms.tokens.is(i - 1, Op::Colon)
        && forms.tokens.is_any_word(i - 2, &[Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED]);
    labelled || super::starts(forms, i)
}

fn is_binary(forms: &Forms, i: usize) -> bool {
    let binary = matches!(
        forms.tokens.op(i),
        Some(
            Op::Equal
                | Op::NotEqual
                | Op::LessEqual
                | Op::Slash
                | Op::Percent
                | Op::Or
                | Op::Plus
                | Op::Minus
                | Op::PlusAssign
                | Op::MinusAssign
        )
    );
    binary && !forms.tokens.is_word(i.wrapping_sub(1), Symbol::OPERATOR)
}

fn is_assign(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    tokens.is(i, Op::Assign)
        && !tokens.is_word(i.wrapping_sub(1), Symbol::OPERATOR)
        && !tokens.is_any_word(tokens.head(i), &[Symbol::USING, Symbol::TEMPLATE, Symbol::TYPEDEF])
        && !tokens.is_any_word(i.wrapping_sub(2), &[Symbol::TYPENAME, Symbol::CLASS])
}

fn asks_for_value(forms: &Forms, i: usize) -> bool {
    is_binary(forms, i) || is_assign(forms, i) || forms.tokens.is_any_word(i, &[Symbol::RETURN, Symbol::THROW])
}

const CALL: u8 = 1;
const GROUP: u8 = 2;
const IN_ANGLES: u8 = 4;
const LONGEST_OPEN_LIST: usize = 100;

fn commas_in_angles(forms: &Forms, open: usize) -> Vec<usize> {
    let tokens = forms.tokens;
    let known = tokens.angle(open);
    let last = known.unwrap_or(tokens.len());
    let (mut commas, mut depth, mut k, mut steps) = (Vec::new(), 1, open + 1, 0);
    while k < last && depth > 0 {
        match tokens.op(k) {
            Some(Op::Comma) => commas.push(k),
            Some(Op::Less) if known.is_none() => depth += 1,
            Some(Op::Greater) if known.is_none() => depth -= 1,
            Some(Op::ShiftRight) if known.is_none() => depth -= 2,
            Some(Op::Semicolon | Op::CloseParen | Op::CloseBracket | Op::CloseBrace) => return Vec::new(),
            _ => {}
        }
        steps += 1;
        if known.is_none() && steps > LONGEST_OPEN_LIST {
            return Vec::new();
        }
        let inner = tokens.angle(k).filter(|_| known.is_some() && tokens.is(k, Op::Less));
        k = tokens.partner(k).or(inner).filter(|&close| close > k).unwrap_or(k) + 1;
    }
    commas
}

fn parens(forms: &mut Forms) {
    forms.parens = vec![0; forms.tokens.len()];
    for open in 1..forms.tokens.len() {
        if forms.tokens.is(open, Op::Less) && forms.tokens.is_name(open - 1) {
            for comma in commas_in_angles(forms, open) {
                forms.parens[comma] = IN_ANGLES;
            }
        }
    }
    for open in 0..forms.tokens.len() {
        if forms.tokens.is(open, Op::OpenParen) {
            forms.parens[open] =
                if reads_call(forms, open) { CALL } else { 0 } | if reads_group(forms, open) { GROUP } else { 0 };
        }
    }
}

fn reads_call(forms: &Forms, open: usize) -> bool {
    let tokens = forms.tokens;
    let last = open.wrapping_sub(1);
    let name = tokens.angle(last).filter(|_| tokens.is(last, Op::Greater)).map_or(last, |angle| angle.wrapping_sub(1));
    if !tokens.is_name(name) {
        return false;
    }
    let before = tokens.path_start(name).wrapping_sub(1);
    asks_for_value(forms, before)
        || is_group(forms, before)
        || is_separator(forms, before)
        || tokens.is_certain_call(open)
            && (forms.is_in_code(open) || tokens.parent(open).is_some_and(|up| is_list(forms, up)))
}

fn reads_group(forms: &Forms, open: usize) -> bool {
    let tokens = forms.tokens;
    let last = open.wrapping_sub(1);
    asks_for_value(forms, last)
        || tokens.is_any_word(last, &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH])
        || tokens.is(last, Op::Less) && forms.is_in_code(open)
        || is_separator(forms, last)
        || is_group(forms, last)
}

fn is_call(forms: &Forms, open: usize) -> bool {
    forms.parens.get(open).is_some_and(|kind| kind & CALL != 0)
}

fn is_group(forms: &Forms, open: usize) -> bool {
    forms.parens.get(open).is_some_and(|kind| kind & GROUP != 0)
}

fn is_list(forms: &Forms, open: usize) -> bool {
    forms.tokens.block(open) == Some(Block::Init) && is_assign(forms, open.wrapping_sub(1))
}

fn is_separator(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    is_call(forms, i)
        || tokens.is(i, Op::Comma)
            && forms.parens.get(i).is_none_or(|kind| kind & IN_ANGLES == 0)
            && tokens.parent(i).is_some_and(|up| is_call(forms, up) || is_list(forms, up))
}

fn opens_value(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    let index = tokens.is(i, Op::OpenBracket) && tokens.is_name(i.wrapping_sub(1)) && forms.is_in_code(i);
    asks_for_value(forms, i) || is_separator(forms, i) || is_group(forms, i) || index
}

fn is_plain(forms: &Forms, i: usize) -> bool {
    forms.tokens.is_name(i) || forms.tokens.is_number(i)
}

fn is_type_word(forms: &Forms, i: usize) -> bool {
    forms.is_number_type(i) || forms.tokens.is_word(i, Symbol::VOID)
}

fn word_before_paren(forms: &Forms, close: usize) -> Option<usize> {
    let open = forms.tokens.partner(close).filter(|_| forms.tokens.is(close, Op::CloseParen))?;
    open.checked_sub(1)
}

fn body_of(forms: &Forms, i: usize, word: Symbol) -> bool {
    forms.tokens.parent(i).is_some_and(|up| {
        forms.tokens.is(up, Op::OpenBrace)
            && up
                .checked_sub(1)
                .and_then(|close| word_before_paren(forms, close))
                .is_some_and(|before| forms.tokens.is_word(before, word))
    })
}

fn is_const_group(forms: &Forms, close: usize) -> bool {
    let open = forms.tokens.partner(close).filter(|_| forms.tokens.is(close, Op::CloseParen));
    open.is_some_and(|open| {
        open + 3 == close
            && forms.tokens.is_word(open + 1, Symbol::CONST)
            && forms.tokens.is_name(open + 2)
            && is_group(forms, open)
            && !is_group(forms, open.wrapping_sub(1))
    })
}

fn cast_before(forms: &Forms, open: usize) -> bool {
    let close = open.wrapping_sub(1);
    let angle = forms.tokens.angle(close).filter(|_| forms.tokens.is(close, Op::Greater));
    angle.is_some_and(|angle| forms.tokens.is_any_word(angle.wrapping_sub(1), &CASTS))
}

fn second_qualified_name(forms: &Forms, comma: usize) -> bool {
    let tokens = forms.tokens;
    if !tokens.is(comma + 2, Op::Scope) || !tokens.is(comma + 4, Op::Assign) || !is_file_scope(forms, comma) {
        return false;
    }
    let head = tokens.head(comma);
    let ty = head + usize::from(tokens.is_word(head, Symbol::CONST));
    let value = ty + 5;
    let simple = comma == value + 1 && tokens.is_number(value);
    let call = word_before_paren(forms, comma.wrapping_sub(1))
        .is_some_and(|name| tokens.is_name(name) && tokens.path_start(name) == value);
    (simple || call)
        && (forms.is_number_type(ty) || tokens.is_name(ty))
        && tokens.is_name(ty + 1)
        && tokens.is(ty + 2, Op::Scope)
        && tokens.is_name(ty + 3)
        && tokens.is(ty + 4, Op::Assign)
        && tokens.is_name(comma + 1)
        && tokens.is_name(comma + 3)
        && forms.parens[comma] & IN_ANGLES == 0
}

fn in_lambda_parameters(forms: &Forms, open: usize) -> bool {
    let tokens = forms.tokens;
    if !tokens.is(open, Op::OpenParen) || !tokens.is(open.wrapping_sub(1), Op::CloseBracket) {
        return false;
    }
    let Some(capture) = tokens.partner(open - 1) else { return false };
    capture + 2 == open || is_assign(forms, capture.wrapping_sub(1))
}

fn at_operator(forms: &Forms, i: usize, op: Op) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let up = tokens.parent(i);
    match op {
        Op::Equal | Op::NotEqual | Op::Slash | Op::Percent
            if asks_for_value(forms, last) || tokens.is(last, Op::OpenParen) =>
        {
            got(forms, i, "a value")
        }
        Op::Equal if i > 3 && tokens.is(i - 3, Op::Less) && tokens.is_word(i - 4, Symbol::TEMPLATE) => {
            tokens.is_name(last).then(|| got(forms, i, "`,` or `>`")).flatten()
        }
        Op::Equal | Op::NotEqual | Op::PlusAssign | Op::MinusAssign => {
            let declares = tokens.is_name(last) && i > 1 && forms.is_number_type(i - 2) && starts(forms, i - 2);
            declares.then(|| got(forms, i, "`;` or `=`")).flatten()
        }
        Op::Assign => at_assign(forms, i),
        Op::Less if starts(forms, i) && outside(forms, i) && tokens.is_word(i + 1, Symbol::TYPENAME) => {
            got(forms, i, "`template`")
        }
        Op::Less if opens_value(forms, last) => got(forms, i, "a value"),
        Op::Less if i > 1 && is_type_word(forms, i - 2) && tokens.is_name(last) && is_file_scope(forms, i) => {
            let open = tokens.angle(i)? + 1;
            let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
            let bare = starts(forms, i - 2) && tokens.is_name(i + 1) && tokens.is(close + 1, Op::OpenBrace);
            bare.then(|| got(forms, i, "`;`")).flatten()
        }
        Op::Amp if i > 2 && tokens.is(last, Op::Amp) && tokens.is_word(i - 3, Symbol::CONST) => {
            let reference = tokens.is_name(i - 2) && tokens.is_name(i + 1) && tokens.is(i + 2, Op::Assign);
            (reference && is_file_scope(forms, i) && starts(forms, i - 3)).then(|| got(forms, i, "a name")).flatten()
        }
        Op::Greater if tokens.is(last, Op::Less) && tokens.is_name(i.wrapping_sub(2)) && tokens.is_number(i + 1) => {
            got(forms, i, "a value")
        }
        Op::Dot | Op::Colon | Op::Question if tokens.is(last, Op::Question) => got(forms, i, "a value"),
        Op::Dot | Op::OpenBracket if outside(forms, last) && tokens.is_name(last) && starts(forms, last) => {
            got(forms, i, "a name")
        }
        Op::Dot if i > 1 && tokens.is_name(last) && tokens.is_word(i - 2, Symbol::NAMESPACE) => got(forms, i, "`{`"),
        Op::Dot if tokens.is(last, Op::CloseBrace) => {
            let subject = tokens.partner(last)?.checked_sub(1)?;
            let head = word_before_paren(forms, subject)?;
            let open = up.filter(|&open| tokens.is(open, Op::OpenParen) && open + 1 == head)?;
            (tokens.is_word(head, Symbol::MATCH) && tokens.is_word(open.wrapping_sub(1), Symbol::IF))
                .then(|| got(forms, i, "`)`"))
                .flatten()
        }
        Op::Question if tokens.is(i + 1, Op::OpenBrace) => unexpected(forms, i + 1),
        Op::Ellipsis if tokens.is(last, Op::OpenBracket) && opens_value(forms, last) && tokens.is_name(i + 1) => {
            got(forms, i + 1, "`]`")
        }
        Op::Ellipsis if tokens.is(i + 1, Op::OpenBrace) => {
            let head = word_before_paren(forms, last)?;
            tokens.is_word(head, Symbol::IF).then(|| unexpected(forms, i)).flatten()
        }
        Op::Ellipsis if tokens.is_name(i + 1) && tokens.is(i + 2, Op::Semicolon) && forms.is_in_code(i) => {
            let name = word_before_paren(forms, last)?;
            (tokens.is_name(name) && starts(forms, name)).then(|| got(forms, i + 1, "`;`")).flatten()
        }
        Op::Question => missing_colon(forms, i),
        Op::Semicolon | Op::CloseParen if is_const_group(forms, last) => got(forms, i, "a value"),
        Op::Semicolon if is_binary(forms, last) => got(forms, i, "a value"),
        Op::Semicolon if tokens.is(last, Op::Scope) => got(forms, i, "a name"),
        Op::Semicolon if tokens.is(last, Op::Greater) => {
            let head = tokens.angle(last).is_some_and(|open| tokens.is_word(open.wrapping_sub(1), Symbol::TEMPLATE));
            head.then(|| got(forms, i, "a declaration")).flatten()
        }
        Op::Semicolon => {
            let parameter = i > 3
                && tokens.is_name(last)
                && tokens.is_word(i - 2, Symbol::TYPENAME)
                && tokens.is(i - 3, Op::Less)
                && tokens.is_word(i - 4, Symbol::TEMPLATE);
            let head = tokens.head(i);
            let default = tokens.is_word(head, Symbol::TEMPLATE)
                && tokens.is(head + 1, Op::Less)
                && i > head + 4
                && tokens.is_any_word(i - 3, &[Symbol::CLASS, Symbol::TYPENAME])
                && tokens.is(i - 2, Op::Assign)
                && is_file_scope(forms, i);
            if parameter || default {
                return got(forms, i, "`>`");
            }
            let arm = is_plain(forms, last) && tokens.is(i.wrapping_sub(2), Op::FatArrow);
            (arm && body_of(forms, i, Symbol::MATCH)).then(|| got(forms, i, "`,` or `}`")).flatten()
        }
        Op::CloseParen if is_binary(forms, last) => got(forms, i, "a value"),
        Op::CloseParen if tokens.is(last, Op::OpenParen) => empty_parens(forms, last),
        Op::CloseBracket if is_binary(forms, last) || tokens.is(last, Op::And) => got(forms, i, "a value"),
        Op::CloseBracket if tokens.is(last, Op::OpenBracket) => {
            let name = last.checked_sub(1).filter(|&name| tokens.is_name(name))?;
            let before = tokens.path_start(name).wrapping_sub(1);
            let reads = opens_value(forms, before);
            let writes = starts(forms, name) && forms.is_in_code(i) && tokens.is(i + 1, Op::Assign);
            (reads || writes).then(|| got(forms, i, "a value")).flatten()
        }
        Op::OpenParen if tokens.is(last, Op::Dot) && tokens.is_name(i.wrapping_sub(2)) => got(forms, i, "a name"),
        Op::OpenParen if tokens.is_any_word(last, &CASTS) => got(forms, i, "`<`"),
        Op::OpenParen if tokens.is_name(last) && tokens.context(i) == Block::Enum => {
            let first = up.is_some_and(|open| open + 2 == i && tokens.block(open) == Some(Block::Enum));
            (first && tokens.is_name(tokens.partner(i)? + 1)).then(|| got(forms, i, "`}`")).flatten()
        }
        Op::OpenParen if tokens.is(last, Op::Greater) && tokens.is(i + 1, Op::CloseParen) => {
            let open = up.filter(|&open| in_lambda_parameters(forms, open))?;
            let ty = tokens.angle(last)?.checked_sub(1)?;
            let before = tokens.path_start(ty).wrapping_sub(1);
            let parameter = tokens.is_name(ty) && tokens.is(before, Op::Comma) && tokens.parent(before) == Some(open);
            let body = tokens.partner(open) == Some(i + 2) && tokens.block(i + 3) == Some(Block::Lambda);
            (parameter && body).then(|| got(forms, i, "a name")).flatten()
        }
        Op::OpenBrace => {
            if tokens.is(last, Op::OpenBrace) && body_of(forms, i, Symbol::MATCH) && tokens.is(i + 2, Op::FatArrow) {
                return unexpected(forms, i);
            }
            let decltype = tokens.is(last, Op::OpenParen)
                && tokens.is(i + 1, Op::CloseBrace)
                && tokens.is(i + 2, Op::CloseParen)
                && word_before_paren(forms, last.wrapping_sub(1))
                    .is_some_and(|head| tokens.is_word(head, Symbol::DECLTYPE));
            if decltype {
                return unexpected(forms, i);
            }
            let labelled = i > 1 && tokens.is_number(last) && tokens.is_word(i - 2, Symbol::CASE);
            if labelled && body_of(forms, i, Symbol::SWITCH) {
                return got(forms, i, "`:`");
            }
            let mut group = last;
            while tokens.is(group, Op::OpenParen) && group > 0 {
                group -= 1;
            }
            let grouped =
                group != last && (asks_for_value(forms, group) || group + 1 == last && cast_before(forms, last));
            let inner = tokens.partner(last).filter(|_| tokens.is(last, Op::CloseParen));
            let cast = inner.is_some_and(|inner| {
                let before = inner.wrapping_sub(1);
                inner + 2 == last
                    && forms.is_number_type(inner + 1)
                    && (asks_for_value(forms, before) || is_separator(forms, before))
            });
            let default = is_assign(forms, last)
                && up.is_some_and(|up| tokens.is(up, Op::OpenParen) && tokens.is(up.wrapping_sub(1), Op::CloseBracket));
            if grouped || cast || default {
                return unexpected(forms, i);
            }
            let loops = word_before_paren(forms, last).is_some_and(|before| tokens.is_word(before, Symbol::DO));
            loops.then(|| got(forms, i, "`;`")).flatten()
        }
        Op::CloseBrace if is_binary(forms, last) => got(forms, i, "a value"),
        Op::CloseBrace if tokens.is(last, Op::FatArrow) => got(forms, i, "a value"),
        Op::CloseBrace => {
            let open = tokens.partner(i)?;
            let alone = open + 2 == i && tokens.is_number(last) && tokens.is(open.wrapping_sub(1), Op::FatArrow);
            (alone && body_of(forms, open, Symbol::MATCH)).then(|| got(forms, i, "`;`")).flatten()
        }
        Op::FatArrow => at_fat_arrow(forms, i),
        Op::Colon if tokens.is(i + 1, Op::Semicolon) && tokens.is_name(last) && is_assign(forms, i.wrapping_sub(2)) => {
            got(forms, i, "`;`")
        }
        Op::Colon => at_colon(forms, i),
        Op::Comma if second_qualified_name(forms, i) => got(forms, i + 2, "`;`"),
        Op::Comma => {
            let second = |up: usize| {
                tokens.is(up, Op::OpenParen) && cast_before(forms, up) && !(up..i).any(|k| tokens.is(k, Op::Less))
            };
            if up.is_some_and(second) {
                return got(forms, i, "`)`");
            }
            let labelled = i > 1 && tokens.is_number(last) && tokens.is_word(i - 2, Symbol::CASE);
            if labelled && body_of(forms, i, Symbol::SWITCH) {
                return got(forms, i, "`:`");
            }
            if is_type_word(forms, last) && starts(forms, last) && outside(forms, i) {
                return got(forms, i, "a name");
            }
            let head = tokens.head(i);
            let again = forms.is_number_type(i + 1)
                && tokens.is_name(i + 2)
                && forms.is_number_type(head)
                && starts(forms, head)
                && forms.is_in_code(i)
                && up.is_some_and(|up| tokens.block(up).is_some())
                && !(head..i).any(|k| tokens.is(k, Op::Less));
            if again {
                return got(forms, i + 1, "a name");
            }
            let declares = tokens.is_name(i + 1)
                && tokens.is_name(i + 2)
                && matches!(tokens.op(i + 3), Some(Op::Semicolon | Op::Assign))
                && forms.is_number_type(head)
                && tokens.is_name(head + 1)
                && starts(forms, head)
                && !(head..i).any(|k| tokens.is(k, Op::Less));
            declares.then(|| got(forms, i + 2, "`;`")).flatten()
        }
        _ => None,
    }
}

fn outside(forms: &Forms, i: usize) -> bool {
    match forms.tokens.parent(i) {
        Some(up) => {
            let heads = matches!(forms.tokens.op(up.wrapping_sub(1)), Some(Op::CloseParen | Op::CloseBracket));
            !heads && matches!(forms.tokens.block(up), Some(Block::Namespace | Block::Type))
        }
        None => true,
    }
}

fn at_assign(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    if is_binary(forms, last) || is_assign(forms, last) {
        return got(forms, i, "a value");
    }
    let pure = tokens.is_number(i + 1)
        && forms.text(i + 1) != "0"
        && tokens.is(i + 2, Op::Semicolon)
        && tokens.parent(i).is_some_and(|up| tokens.block(up) == Some(Block::Type))
        && word_before_paren(forms, last).is_some_and(|name| tokens.is_name(name));
    if pure {
        return got(forms, i + 1, "`0`, `default` or `delete`");
    }
    if tokens.is_word(last, Symbol::OPERATOR) && tokens.is_number(i + 1) {
        return got(forms, i + 1, "`(`");
    }
    let name = last;
    if name == usize::MAX || !tokens.is_name(name) {
        return None;
    }
    if name > 0 && tokens.is_word(name - 1, Symbol::TYPEDEF) {
        return got(forms, i, "a name");
    }
    let in_class = tokens.parent(i).is_some_and(|up| tokens.block(up) == Some(Block::Type));
    if in_class && starts(forms, name) {
        return got(forms, i, "a name");
    }
    None
}

fn empty_parens(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    let (before, close) = (open.wrapping_sub(1), open + 1);
    if tokens.is_word(before, Symbol::ALIGNOF) {
        return unexpected(forms, close);
    }
    if matches!(tokens.op(close + 1), Some(Op::FatArrow | Op::Arrow)) {
        return None;
    }
    let cast = tokens.partner(before).filter(|_| tokens.is(before, Op::CloseParen)).is_some_and(|inner| {
        inner + 2 == before && forms.is_number_type(inner + 1) && asks_for_value(forms, inner.wrapping_sub(1))
    });
    let defers = tokens.is_word(before, Symbol::DEFER) && tokens.is(close + 1, Op::OpenBrace);
    let empty = asks_for_value(forms, before) || cast || defers || cast_before(forms, open);
    empty.then(|| got(forms, close, "a value")).flatten()
}

fn missing_colon(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let valued = is_plain(forms, last) || tokens.is_literal(last) || tokens.is(last, Op::CloseParen);
    let listed = tokens.parent(i).is_some_and(|up| tokens.block(up) == Some(Block::Init));
    if !valued
        || !tokens.starts_operand(i + 1)
        || !(forms.is_in_code(i) || is_assign(forms, i.wrapping_sub(2)) || listed)
    {
        return None;
    }
    let (mut k, mut open) = (i + 1, 1);
    while k < tokens.len().min(i + LONGEST_CHOICE) {
        match tokens.op(k) {
            Some(Op::Question) => open += 1,
            Some(Op::Colon) => open -= 1,
            Some(Op::Semicolon | Op::CloseParen | Op::CloseBracket | Op::CloseBrace) => {
                return got(forms, k, "`:` and a second value");
            }
            Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => k = tokens.partner(k)?,
            _ => {}
        }
        if open == 0 {
            return None;
        }
        k += 1;
    }
    None
}

fn at_fat_arrow(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let up = tokens.parent(i);
    if forms.is_number_type(last) && body_of(forms, i, Symbol::MATCH) {
        return unexpected(forms, last);
    }
    if tokens.is(last, Op::CloseBracket) {
        let before = tokens.partner(last)?.wrapping_sub(1);
        return asks_for_value(forms, before).then(|| got(forms, i, "`{`")).flatten();
    }
    if !is_plain(forms, last) || body_of(forms, i, Symbol::MATCH) {
        return None;
    }
    if body_of(forms, i, Symbol::SWITCH) && tokens.is_word(last.wrapping_sub(1), Symbol::CASE) {
        return got(forms, i, "`:`");
    }
    let indexes = up.is_some_and(|up| opens_value(forms, up));
    let plain = match up {
        Some(up) => tokens.block(up).is_some_and(|block| !matches!(block, Block::Init | Block::Enum)),
        None => true,
    };
    let compares = plain && (tokens.head(i)..i).any(|k| asks_for_value(forms, k));
    (indexes || compares).then(|| unexpected(forms, i)).flatten()
}

fn at_colon(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let name = i.checked_sub(1)?;
    let up = tokens.parent(i);
    let declares = i > 1 && tokens.is_name(name) && forms.is_number_type(i - 2) && starts(forms, i - 2);
    if declares && tokens.is(i + 1, Op::Assign) {
        return got(forms, i, "`;` or `=`");
    }
    if tokens.is_number(name) {
        let label = starts(forms, name) && body_of(forms, i, Symbol::SWITCH);
        let arm = matches!(tokens.op(name.wrapping_sub(1)), Some(Op::OpenBrace | Op::Comma))
            && body_of(forms, i, Symbol::MATCH);
        return if label {
            got(forms, i, "`case` in front of the value, not a bare value")
        } else {
            arm.then(|| got(forms, i, "`=>`")).flatten()
        };
    }
    if !tokens.is_name(name) {
        return None;
    }
    let listed = matches!(tokens.op(name.wrapping_sub(1)), Some(Op::OpenParen | Op::Comma));
    if let Some(up) = up.filter(|&up| listed && tokens.is(up, Op::OpenParen)) {
        let calls = is_call(forms, up);
        let declares = tokens.is_name(up.wrapping_sub(1)) && is_type_word(forms, i + 1) && !forms.is_in_code(up);
        return (calls || declares).then(|| got(forms, i, "`,` or `)`")).flatten();
    }
    let designates = up.is_some_and(|up| {
        name == up + 1
            && tokens.block(up) == Some(Block::Init)
            && is_assign(forms, up.wrapping_sub(1))
            && tokens.is_number(i + 1)
    });
    if designates {
        return got(forms, i, "`,` or `}`");
    }
    let typed = starts(forms, name)
        && is_type_word(forms, i + 1)
        && matches!(tokens.op(i + 2), Some(Op::Assign | Op::Semicolon));
    typed.then(|| unexpected(forms, i + 1)).flatten()
}

fn type_declaration(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    let name = i + 1;
    let after = i + 2;
    if !tokens.is_name(name) || !starts(forms, i) {
        return None;
    }
    if word == Symbol::INTERFACE {
        if !tokens.is(after, Op::OpenBrace) || tokens.block(after) != Some(Block::Type) {
            return None;
        }
        let following = tokens.partner(after)? + 1;
        if is_file_scope(forms, i)
            && tokens.is_word(following, Symbol::INTERFACE)
            && tokens.is_name(following + 1)
            && tokens.block(following + 2) == Some(Block::Type)
        {
            return got(forms, following, "`;`");
        }
        let ty = after + 1;
        if !is_type_word(forms, ty) || !tokens.is_name(ty + 1) {
            return None;
        }
        let end = ty + 2;
        if forms.is_in_code(i) && matches!(tokens.op(end), Some(Op::Semicolon | Op::OpenParen)) {
            return unexpected(forms, ty);
        }
        let close = tokens.partner(end).filter(|_| tokens.is(end, Op::OpenParen))?;
        return tokens.is(close + 1, Op::CloseBrace).then(|| got(forms, close + 1, "`;`")).flatten();
    }
    if word == Symbol::STRUCT
        && tokens.is(after, Op::Star)
        && tokens.is(after + 1, Op::OpenParen)
        && is_file_scope(forms, i)
    {
        let close = tokens.partner(after + 1)?;
        if tokens.is(after + 2, Op::Star)
            && tokens.is_name(after + 3)
            && tokens.is(after + 4, Op::OpenParen)
            && tokens.is(close + 1, Op::OpenParen)
        {
            return got(forms, after + 1, "a name");
        }
    }
    if tokens.is(after, Op::Colon) && (forms.is_number_type(after + 1) || tokens.is(after + 1, Op::OpenBrace)) {
        return got(forms, after + 1, "a name");
    }
    if tokens.is(after, Op::Scope) && tokens.is(after + 1, Op::OpenBrace) {
        return got(forms, after + 1, "a name");
    }
    if tokens.is_literal(after) && tokens.is(after + 1, Op::OpenBrace) {
        return unexpected(forms, after);
    }
    None
}

fn requirement_body(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let open = if tokens.is(i + 1, Op::OpenParen) { tokens.partner(i + 1)? + 1 } else { i + 1 };
    if tokens.block(open) != Some(Block::Init) {
        return None;
    }
    let first = open + 1;
    if tokens.is_word(first, Symbol::DELEGATE) && is_type_word(forms, first + 1) && tokens.is_name(first + 2) {
        return unexpected(forms, first);
    }
    let close = tokens.partner(open)?;
    if tokens.is_word(first, Symbol::REQUIRES) && tokens.ends_operand(close - 1) {
        return got(forms, close, "`;`");
    }
    None
}

fn missing_condition(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    if !forms.is_number_type(open + 1) || !tokens.is_name(open + 2) || !tokens.is(open + 3, Op::Assign) {
        return None;
    }
    let close = tokens.partner(open)?;
    let mut second = false;
    let mut k = open + 4;
    while k < close {
        if matches!(tokens.op(k), Some(Op::Semicolon | Op::Question)) {
            return None;
        }
        if tokens.is(k, Op::Comma) && forms.parens[k] != IN_ANGLES {
            second |= tokens.is_name(k + 1) && tokens.is(k + 2, Op::Assign);
        }
        k = tokens.partner(k).filter(|&end| end > k).unwrap_or(k) + 1;
    }
    second.then(|| got(forms, close, "`;`")).flatten()
}

fn binding(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let mut open = i + 1;
    if tokens.is_word(i, Symbol::AUTO) {
        if !tokens.is_word(open, Symbol::CONST) || !tokens.is(open + 1, Op::Amp) {
            return None;
        }
        open += 2;
    }
    if !tokens.is(open, Op::OpenBracket) || !tokens.is_name(open + 1) || !tokens.is(open + 2, Op::Comma) {
        return None;
    }
    let close = tokens.partner(open)?;
    (tokens.is(close + 1, Op::Assign) && starts(forms, i) && forms.is_in_code(i))
        .then(|| unexpected(forms, i))
        .flatten()
}

fn at_word(forms: &Forms, i: usize, word: Symbol) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let next = i + 1;
    if word == Symbol::NAMESPACE && tokens.is(next, Op::OpenBrace) && forms.is_in_code(i) {
        return Some((i, "the namespace `(anonymous)` cannot be defined inside a function".to_string()));
    }
    if is_word_operator(forms, i) {
        if tokens.is(last, Op::OpenBracket) && tokens.is(next, Op::Assign) {
            let close = tokens.partner(last)?;
            if tokens.is(close + 1, Op::OpenParen) {
                return got(forms, i, "a name");
            }
        }
        if tokens.is_word(last, Symbol::NAMESPACE) {
            return got(forms, i, "a name that is no keyword");
        }
        let named = matches!(tokens.op(next), Some(Op::Assign | Op::CloseParen | Op::Comma | Op::Semicolon));
        let at = if starts(forms, last) && forms.is_in_code(i) { last } else { i };
        return (named && is_type_word(forms, last))
            .then(|| (at, format!("`{}` is a keyword and cannot be used as a name", forms.text(i))));
    }
    if NO_NAMES.contains(&word) && is_type_word(forms, last) {
        return got(forms, i, "a name that is no keyword");
    }
    if matches!(forms.text(i), "as" | "is" | "in") && is_plain(forms, last) {
        let before = last.wrapping_sub(1);
        let valued = opens_value(forms, before) || tokens.parent(i).is_some_and(|up| is_group(forms, up));
        let typed = tokens.is_name(next) || is_type_word(forms, next);
        return (valued && typed).then(|| (i, format!("there is no `{}` operator", forms.text(i))));
    }
    if matches!(word, Symbol::INTERFACE | Symbol::CLASS | Symbol::STRUCT) {
        if let Some(found) = type_declaration(forms, i, word) {
            return Some(found);
        }
    }
    if tokens.is_name(i) {
        return at_name(forms, i);
    }
    if forms.is_number_type(i) || word == Symbol::AUTO {
        if let Some(found) = binding(forms, i) {
            return Some(found);
        }
    }
    if is_type_word(forms, i) {
        return at_type(forms, i);
    }
    let started = starts(forms, i);
    let statement = || {
        forms.is_in_code(i)
            && (started || word_before_paren(forms, last).is_some_and(|head| tokens.is_word(head, Symbol::IF)))
    };
    match word {
        Symbol::REQUIRES => requirement_body(forms, i),
        Symbol::OPERATOR if tokens.is(next, Op::CloseParen) => unexpected(forms, i),
        Symbol::TYPEDEF if tokens.is(next, Op::OpenBrace) => got(forms, next, "a name"),
        Symbol::TYPEDEF if forms.is_number_type(next) && tokens.is_name(i + 2) && is_file_scope(forms, i) => {
            let unsized_array = tokens.is(i + 3, Op::OpenBracket) && tokens.is(i + 4, Op::CloseBracket);
            unsized_array.then(|| unexpected(forms, i + 3)).flatten()
        }
        Symbol::TYPEID if tokens.is(next, Op::OpenParen) => {
            let after = tokens.partner(next)? + 1;
            (tokens.is(after, Op::Dot) && tokens.is_name(after + 1)).then(|| unexpected(forms, after)).flatten()
        }
        Symbol::DELEGATE if started && is_file_scope(forms, i) && tokens.is_word(next, Symbol::STRUCT) => {
            got(forms, next, "a name")
        }
        Symbol::DELEGATE if started && outside(forms, i) && tokens.is(next, Op::OpenParen) => {
            let close = tokens.partner(next)?;
            let declaration = forms.is_number_type(i + 2) && tokens.is_name(close + 1);
            declaration.then(|| got(forms, next, "a name")).flatten()
        }
        Symbol::CONST | Symbol::VOLATILE
            if tokens.is(next, Op::CloseParen)
                && tokens.is_name(last)
                && tokens.is(i.wrapping_sub(2), Op::OpenParen)
                && tokens.is_word(i.wrapping_sub(3), Symbol::IF) =>
        {
            got(forms, i, "`)`")
        }
        Symbol::CONST | Symbol::AUTO if is_changed_binding(forms, i) => {
            Some((i, "`const` and `&` cannot stand at `auto (a, b)`".to_string()))
        }
        Symbol::CONST if tokens.is_word(last, Symbol::RETURN) || is_assign(forms, last) && forms.is_in_code(i) => {
            unexpected(forms, i)
        }
        Symbol::CONST if is_separator(forms, last) => {
            let reads_argument = tokens.parent(i).is_some_and(|open| forms.text(open - 1) == "__va_arg");
            (!reads_argument).then(|| unexpected(forms, i)).flatten()
        }
        Symbol::CONST => nested_function(forms, i),
        Symbol::DEFAULT if tokens.is(next, Op::FatArrow) && body_of(forms, i, Symbol::MATCH) => unexpected(forms, i),
        Symbol::DEFAULT if tokens.is_name(last) && tokens.is(next, Op::Assign) => {
            got(forms, i, "a name that is no keyword")
        }
        Symbol::TYPENAME
            if tokens.is_name(next)
                && tokens.is_name(i + 2)
                && matches!(tokens.op(last), Some(Op::OpenParen | Op::Semicolon | Op::OpenBrace)) =>
        {
            Some((i, "`typename` belongs only before a name with `::`".to_string()))
        }
        Symbol::TYPENAME => {
            let calls = tokens.is(last, Op::Less) && tokens.is_name(i.wrapping_sub(2)) && tokens.is_name(next);
            let ends = matches!(tokens.op(i + 2), Some(Op::Greater | Op::Comma));
            (calls && ends).then(|| (i, "`typename` can stand only behind `template<`".to_string()))
        }
        Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED if started && outside(forms, i) => {
            let message = format!("`{0}` is a label: write `{0}:` on its own", forms.text(i));
            tokens.word(next).map(|_| (i, message))
        }
        Symbol::RETURN | Symbol::FOR | Symbol::IF if started && outside(forms, i) => {
            Some((i, format!("`{}` can stand only inside a function", forms.text(i))))
        }
        Symbol::FOR | Symbol::RETURN if tokens.is_word(last, Symbol::RETURN) => got(forms, i, "`;`"),
        Symbol::RETURN if tokens.is_name(last) && tokens.is_word(tokens.head(i), Symbol::RETURN) => {
            got(forms, i, "`;`")
        }
        Symbol::REGISTER if started && forms.is_in_code(i) && tokens.is_name(next) => {
            (tokens.is_name(i + 2) && tokens.is(i + 3, Op::Semicolon)).then(|| got(forms, i + 2, "`;`")).flatten()
        }
        Symbol::FOR if tokens.is(next, Op::OpenBrace) && statement() => got(forms, next, "`(`"),
        Symbol::FOR if tokens.is(next, Op::OpenParen) && forms.is_number_type(i + 2) => {
            let range = tokens.is_name(i + 3) && tokens.is(i + 4, Op::Colon);
            let close = tokens.partner(next).filter(|_| range)?;
            let semicolon = (i + 5..close).find(|&k| tokens.is(k, Op::Semicolon) && tokens.parent(k) == Some(next))?;
            got(forms, semicolon, "`)`")
        }
        Symbol::BREAK | Symbol::CONTINUE if tokens.is(next, Op::OpenBrace) && statement() => got(forms, next, "`;`"),
        Symbol::THROW if tokens.is(next, Op::OpenBrace) && statement() => unexpected(forms, next),
        Symbol::RETURN if tokens.is(next, Op::OpenBrace) && statement() => {
            let after = tokens.partner(next)? + 1;
            tokens.is_word(after, Symbol::RETURN).then(|| got(forms, after, "`;`")).flatten()
        }
        Symbol::TEMPLATE if statement() && tokens.is(next, Op::Less) => {
            let block = tokens.parent(i).is_some_and(|up| tokens.is(up, Op::OpenBrace));
            let declaration = tokens.template_end(i).is_some_and(|end| tokens.word(end + 1).is_some());
            (block && declaration).then(|| unexpected(forms, i)).flatten()
        }
        Symbol::TEMPLATE
            if statement()
                && (tokens.is(next, Op::OpenBrace) || tokens.is_name(next) && tokens.is(i + 2, Op::Semicolon)) =>
        {
            unexpected(forms, i)
        }
        Symbol::SIZEOF | Symbol::ALIGNOF if tokens.is(next, Op::OpenParen) => {
            let typed = is_type_word(forms, i + 2) || tokens.is_word(i + 2, Symbol::AUTO);
            if typed && tokens.is(i + 3, Op::OpenBracket) {
                let end = tokens.partner(next)?;
                if tokens.is(end - 1, Op::CloseBracket)
                    && tokens.is(end - 2, Op::OpenBracket)
                    && tokens.is(end - 3, Op::CloseBracket)
                {
                    return got(forms, end - 1, "a value");
                }
            }
            let generic = tokens.is(i + 4, Op::Less) && tokens.is_any_word(i + 5, &[Symbol::TYPENAME, Symbol::CLASS]);
            let declares = typed && tokens.is_name(i + 3) && (tokens.is(i + 4, Op::Assign) || generic);
            declares.then(|| unexpected(forms, i + 2)).flatten()
        }
        Symbol::TEMPLATE if tokens.is(next, Op::Less) && forms.is_in_class(i) && started => {
            let after = tokens.template_end(i)? + 1;
            tokens.is_word(after, Symbol::VIRTUAL).then(|| got(forms, after, "a declaration")).flatten()
        }
        Symbol::FRIEND | Symbol::INLINE | Symbol::VIRTUAL | Symbol::OPERATOR
            if forms.is_in_code(i) && forms.is_number_type(last) && starts(forms, last) && tokens.is_name(next) =>
        {
            unexpected(forms, i)
        }
        Symbol::CASE if tokens.is_literal(next) && tokens.is(i + 2, Op::Comma) => got(forms, i + 2, "`:`"),
        Symbol::CASE
            if tokens.is_number(next)
                && tokens.is(i + 2, Op::Ellipsis)
                && tokens.is_number(i + 3)
                && tokens.is(i + 4, Op::Colon)
                && body_of(forms, i, Symbol::SWITCH) =>
        {
            got(forms, i + 2, "`:`")
        }
        Symbol::IF | Symbol::WHILE if is_plain(forms, next) => got(forms, next, "`(`"),
        Symbol::IF if tokens.is(next, Op::OpenParen) && forms.is_in_code(i) => missing_condition(forms, next),
        Symbol::ELSE if tokens.is(last, Op::Semicolon) => {
            lone_else(forms, i).then(|| (i, "`else` without `if`".to_string()))
        }
        Symbol::DO => {
            let plain = tokens.is_name(next) && tokens.is(i + 2, Op::Semicolon);
            if plain && tokens.is_word(i + 3, Symbol::RETURN) && statement() {
                return got(forms, i + 3, "`while`");
            }
            let close = tokens.partner(next).filter(|_| tokens.is(next, Op::OpenBrace))?;
            if tokens.is_word(close + 1, Symbol::RETURN) && statement() {
                return got(forms, close + 1, "`while`");
            }
            if !tokens.is_word(close + 1, Symbol::WHILE) {
                return is_plain(forms, close + 1).then(|| got(forms, close + 1, "`while`")).flatten();
            }
            let end = tokens.partner(close + 2).filter(|_| tokens.is(close + 2, Op::OpenParen))? + 1;
            (end < tokens.len() && !tokens.is(end, Op::Semicolon)).then(|| got(forms, end, "`;`")).flatten()
        }
        Symbol::STATIC if tokens.is(next, Op::OpenBrace) => {
            if outside(forms, i) && word_before_paren(forms, last).is_some_and(|name| tokens.is_name(name)) {
                return unexpected(forms, i);
            }
            let capture = word_before_paren(forms, last).unwrap_or(last);
            let lambda = tokens.is(capture, Op::CloseBracket)
                && tokens.is(capture.wrapping_sub(1), Op::OpenBracket)
                && is_assign(forms, capture.wrapping_sub(2));
            lambda.then(|| got(forms, i, "`{`")).flatten()
        }
        Symbol::STATIC if started && forms.is_in_class(i) && tokens.is_word(next, Symbol::PROPERTY) => {
            let accessor = forms.is_number_type(i + 2) && tokens.is_name(i + 3) && tokens.is(i + 4, Op::OpenBrace);
            accessor.then(|| unexpected(forms, i + 2)).flatten()
        }
        Symbol::STATIC if started && tokens.is_word(next, Symbol::CLASS) && tokens.is_name(i + 2) => {
            let end = tokens.partner(i + 3).filter(|_| tokens.is(i + 3, Op::OpenBrace))?;
            (is_file_scope(forms, i) && tokens.is(end + 1, Op::Semicolon)).then(|| unexpected(forms, next)).flatten()
        }
        Symbol::STATIC => {
            let parameter = matches!(tokens.op(last), Some(Op::Comma | Op::OpenParen))
                && tokens.parent(i).is_some_and(|open| in_lambda_parameters(forms, open));
            if parameter && tokens.is_name(i + 2) && matches!(tokens.op(i + 3), Some(Op::Comma | Op::CloseParen)) {
                return unexpected(forms, i);
            }
            let named = tokens.is_name(next) && tokens.is(i + 2, Op::OpenParen) && started && outside(forms, i);
            let constructs = tokens.name(next).is_some_and(|name| forms.is_type(name));
            let behind = tokens.partner(i + 2).map_or(i, |close| close + 1);
            let declares =
                tokens.holds_declarator(i + 2) || matches!(tokens.op(behind), Some(Op::OpenParen | Op::Assign));
            (named && !constructs && !declares).then(|| (i + 2, format!("`{}` needs a return type", forms.text(next))))
        }
        Symbol::TEMPLATE if tokens.is_word(next, Symbol::TYPENAME) => got(forms, next, "`<`"),
        Symbol::USING if matches!(tokens.op(next), Some(Op::OpenParen | Op::OpenBrace)) => got(forms, next, "a name"),
        Symbol::USING if tokens.is_word(next, Symbol::ENUM) && forms.is_number_type(i + 2) => {
            got(forms, i + 2, "a name")
        }
        Symbol::USING if tokens.is_name(next) => {
            if tokens.is(i + 2, Op::Dot) {
                return got(forms, i + 2, "`::` or `=`");
            }
            if tokens.is(i + 2, Op::Assign) && matches!(tokens.op(i + 3), Some(Op::Amp | Op::OpenBracket)) {
                return unexpected(forms, i + 3);
            }
            let wrong = matches!(tokens.op(i + 2), Some(Op::Colon | Op::Equal)) || is_type_word(forms, i + 2);
            wrong.then(|| (next, format!("`using` needs `{} = type`", forms.text(next))))
        }
        Symbol::AUTO if tokens.is(next, Op::OpenParen) && tokens.is_name(i + 2) && tokens.is_name(i + 3) => {
            got(forms, i + 3, "`,` or `)`")
        }
        Symbol::AUTO => {
            let own = tokens.is_name(next)
                && is_assign(forms, i + 2)
                && tokens.is_word(i + 3, Symbol::SIZEOF)
                && tokens.is(i + 4, Op::OpenParen)
                && tokens.word(i + 5) == tokens.word(next)
                && tokens.is(i + 6, Op::CloseParen);
            own.then(|| (i + 5, format!("`{}` has no type before its own value is known", forms.text(next))))
        }
        Symbol::STRUCT | Symbol::CLASS
            if started && (next..i + 4).all(|k| tokens.is_name(k)) && tokens.is(i + 4, Op::OpenBrace) =>
        {
            Some((i + 3, "a base stands behind `:`".to_string()))
        }
        Symbol::MATCH if tokens.is_name(next) && tokens.is_any_word(last, &[Symbol::RETURN, Symbol::THROW]) => {
            got(forms, next, "`(`")
        }
        Symbol::MATCH if tokens.is_name(next) && tokens.is(i + 2, Op::OpenBrace) => {
            let close = tokens.partner(i + 2)?;
            let arrow = (i + 3..close).find(|&k| tokens.parent(k) == Some(i + 2) && tokens.is(k, Op::FatArrow))?;
            if started {
                got(forms, arrow, "`}`")
            } else {
                got(forms, next, "`(`")
            }
        }
        Symbol::PROPERTY if started || forms.is_in_class(i) && forms.starts_statement(i) => property(forms, i),
        _ if CASTS.contains(&word) => {
            let end = tokens.angle(next).filter(|_| tokens.is(next, Op::Less))? + 1;
            is_plain(forms, end).then(|| got(forms, end, "`(`")).flatten()
        }
        _ => None,
    }
}

fn is_word_operator(forms: &Forms, i: usize) -> bool {
    forms.tokens.has_class(i, WordClass::OPERATOR) && !matches!(forms.text(i), "as" | "is" | "in")
}

fn is_changed_binding(forms: &Forms, first: usize) -> bool {
    let tokens = forms.tokens;
    let auto = first + usize::from(tokens.is_word(first, Symbol::CONST));
    let open = auto + 1 + usize::from(matches!(tokens.op(auto + 1), Some(Op::Amp | Op::And)));
    tokens.is_word(auto, Symbol::AUTO)
        && open > first + 1
        && tokens.is(open, Op::OpenParen)
        && tokens.is_name(open + 1)
        && tokens.is(open + 2, Op::Comma)
        && tokens.partner(open).is_some_and(|close| tokens.is(close + 1, Op::Assign))
        && starts(forms, first)
        && forms.is_in_code(first)
}

fn at_name(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    let next = i + 1;
    if forms.text(i) == "vk"
        && tokens.is(next, Op::Dot)
        && tokens.is_name(i + 2)
        && !forms.facts.is_value(tokens.word(i)?)
    {
        return Some((next, "a name of `vk` needs `::`, not `.`".to_string()));
    }
    let default = tokens.is_number(last)
        && is_assign(forms, i.wrapping_sub(2))
        && tokens.parent(i).is_some_and(|up| {
            tokens.is(up, Op::OpenParen) && tokens.is_name(up.wrapping_sub(1)) && tokens.is_name(i.wrapping_sub(3))
        });
    if default {
        return got(forms, i, "`,` or `)`");
    }
    let counts = matches!(tokens.op(last), Some(Op::Increment | Op::Decrement)) && i > 1 && tokens.is_name(i - 2);
    if counts && i > 2 && forms.is_in_code(i) && (starts(forms, i - 2) || tokens.is_word(i - 3, Symbol::DEFER)) {
        return got(forms, i, "`;`");
    }
    let twice = i > 1
        && tokens.is_name(last)
        && forms.is_number_type(i - 2)
        && matches!(tokens.op(i.wrapping_sub(3)), Some(Op::OpenParen | Op::Comma))
        && matches!(tokens.op(next), Some(Op::CloseParen | Op::Comma))
        && tokens
            .parent(i)
            .is_some_and(|up| tokens.is(up, Op::OpenParen) && tokens.is(up.wrapping_sub(1), Op::CloseBracket));
    twice.then(|| got(forms, i, "`,` or `)`")).flatten()
}

fn at_type(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    if tokens.is(last, Op::OpenParen)
        && tokens.is(i.wrapping_sub(2), Op::Arrow)
        && tokens.is(i + 1, Op::Comma)
        && forms.is_number_type(i + 2)
        && tokens.is(i + 3, Op::CloseParen)
        && tokens.is(i + 4, Op::OpenBrace)
    {
        let name = word_before_paren(forms, i.wrapping_sub(3))?;
        if tokens.is_word(name.wrapping_sub(1), Symbol::AUTO) && tokens.is_name(name) {
            return got(forms, i, "`{`");
        }
    }
    if forms.is_number_type(i) && forms.is_number_type(last) {
        return got(forms, i, "a name");
    }
    if tokens.is(i + 1, Op::OpenParen)
        && tokens.is(i + 2, Op::Star)
        && tokens.is_word(i + 3, Symbol::CONST)
        && tokens.is_name(i + 4)
        && tokens.is(i + 5, Op::OpenParen)
        && is_file_scope(forms, i)
        && starts(forms, i)
    {
        let end = tokens.partner(i + 5)?;
        if tokens.is(end + 1, Op::CloseParen) && tokens.is(end + 2, Op::OpenParen) {
            return unexpected(forms, i + 3);
        }
    }
    if !tokens.is_name(i + 1) {
        return None;
    }
    let up = tokens.parent(i);
    let handed = tokens.is_word(last, Symbol::OUT) && is_separator(forms, last.wrapping_sub(1));
    let argument = is_separator(forms, last) || handed;
    let value = tokens.is_word(last, Symbol::RETURN)
        || (is_assign(forms, last) || is_binary(forms, last)) && forms.is_in_code(i);
    let condition = tokens.is_any_word(last.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH]);
    let grouped = !condition
        && is_group(forms, last)
        && tokens.partner(last).is_some_and(|close| !matches!(tokens.op(close + 1), Some(Op::FatArrow | Op::Arrow)));
    let tested = tokens.is(last, Op::OpenParen)
        && tokens.is_any_word(last.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE])
        && tokens.is(i + 2, Op::CloseParen);
    if argument || value || tested || grouped {
        return unexpected(forms, i);
    }
    let close = up.and_then(|up| tokens.partner(up))?;
    let lambda = up == Some(last)
        && tokens.is(last, Op::OpenParen)
        && is_assign(forms, last.wrapping_sub(1))
        && tokens.is(close + 1, Op::Arrow)
        && (tokens.is(close + 2, Op::OpenBrace) || tokens.is(close + 3, Op::FatArrow));
    if lambda {
        return unexpected(forms, i);
    }
    nested_function(forms, i)
}

fn nested_function(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let open = i.checked_sub(1).filter(|&open| open > 1 && tokens.is(open, Op::OpenParen))?;
    let close = tokens.partner(open)?;
    let nested = tokens.is_name(open - 1)
        && is_type_word(forms, open - 2)
        && starts(forms, open - 2)
        && forms.is_in_code(open)
        && tokens.is(close + 1, Op::OpenBrace);
    nested.then(|| (i, "a function cannot be defined inside another function; use a lambda".to_string()))
}

fn lone_else(forms: &Forms, i: usize) -> bool {
    let tokens = forms.tokens;
    if !forms.is_in_code(i) {
        return false;
    }
    let mut k = i - 1;
    while let Some(before) = k.checked_sub(1) {
        k = before;
        if matches!(tokens.op(k), Some(Op::CloseParen | Op::CloseBracket | Op::CloseBrace)) {
            let Some(open) = tokens.partner(k) else { return false };
            k = open;
            continue;
        }
        if tokens.is_any_word(k, &[Symbol::IF, Symbol::ELSE, Symbol::WHILE]) {
            return false;
        }
        if tokens.is_word(k, Symbol::CASE) || matches!(tokens.op(k), Some(Op::Semicolon | Op::OpenBrace)) {
            return k + 2 < i;
        }
    }
    false
}

fn property(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    if tokens.context(i) == Block::Type && tokens.is_name(i + 1) && tokens.is(i + 2, Op::OpenBrace) {
        let accessor = matches!(forms.text(i + 3), "get" | "set") && tokens.is(i + 4, Op::OpenBrace);
        if accessor && tokens.is_word(i + 5, Symbol::RETURN) {
            return got(forms, i + 2, "a name");
        }
    }
    if forms.is_in_class(i) {
        if forms.is_number_type(i + 1) && tokens.is(i + 2, Op::OpenParen) && tokens.is(i + 3, Op::Star) {
            let params = tokens.partner(i + 2)? + 1;
            if tokens.is(params, Op::OpenParen) && tokens.is(tokens.partner(params)? + 1, Op::OpenBrace) {
                return unexpected(forms, i + 1);
            }
        }
        if tokens.is_name(i + 1) && tokens.is(i + 2, Op::Colon) && forms.is_number_type(i + 3) {
            return unexpected(forms, i + 3);
        }
        if forms.is_number_type(i + 1) && tokens.is_name(i + 2) && tokens.is(i + 3, Op::FatArrow) {
            return got(forms, i + 3, "`{`");
        }
    }
    let ends = |&k: &usize| {
        matches!(tokens.op(k), Some(Op::OpenBrace | Op::Semicolon | Op::Assign | Op::OpenParen | Op::CloseBrace))
    };
    let open = (i + 1..tokens.len()).find(ends).filter(|&open| tokens.is(open, Op::OpenBrace))?;
    if tokens.is_word(open + 1, Symbol::RETURN) {
        return got(forms, open + 1, "`get` or `set`");
    }
    let close = tokens.partner(open)?;
    let accessor = |k: usize| {
        tokens.parent(k) == Some(open)
            && tokens.is_name(k)
            && matches!(forms.text(k), "get" | "set")
            && (k == open + 1 || tokens.is(k - 1, Op::CloseBrace))
            && (matches!(tokens.op(k + 1), Some(Op::Semicolon | Op::OpenParen | Op::FatArrow))
                || tokens.is_word(k + 1, Symbol::CONST))
    };
    for k in open + 1..close {
        if accessor(k) {
            return got(forms, k + 1, "`{`");
        }
        if tokens.is(k, Op::Semicolon) && tokens.is(k - 1, Op::CloseBrace) && tokens.parent(k) == Some(open) {
            return got(forms, k, "`get` or `set`");
        }
    }
    None
}

fn at_value(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let last = i.wrapping_sub(1);
    if tokens.is_literal(i) {
        let bare = tokens.is_name(last)
            && starts(forms, last)
            && tokens.end(last) < tokens.at(i)
            && tokens.is(i + 1, Op::Semicolon);
        if bare && is_file_scope(forms, i) {
            return got(forms, i, "a name");
        }
        return (bare && forms.is_in_code(i)).then(|| got(forms, i, "`(`")).flatten();
    }
    if !tokens.is_number(i) {
        return None;
    }
    if tokens.is(last, Op::OpenBrace) && tokens.block(last) == Some(Block::Enum) {
        return got(forms, i, "a name");
    }
    if tokens.is(last, Op::Arrow) {
        return got(forms, i, "a name");
    }
    let bare = tokens.is_name(last) && starts(forms, last) && forms.is_in_code(i);
    if bare {
        return got(forms, i, "`;` or an operator");
    }
    let sized = word_before_paren(forms, last).is_some_and(|before| tokens.is_word(before, Symbol::SIZEOF));
    let valued = || {
        let inner = tokens.partner(last).filter(|_| tokens.is(last, Op::CloseParen))?;
        let name = tokens.name(inner + 1).filter(|_| inner + 2 == last)?;
        const CONTROL: [Symbol; 5] = [Symbol::IF, Symbol::WHILE, Symbol::FOR, Symbol::SWITCH, Symbol::CONSTEXPR];
        let controls = tokens.is_any_word(inner.wrapping_sub(1), &CONTROL);
        let known = forms.facts.is_value(name) && !forms.is_type(name) && is_group(forms, inner) && !controls;
        known.then_some(())
    };
    let called = || tokens.partner(last).is_some_and(|inner| tokens.is(last, Op::CloseParen) && is_call(forms, inner));
    if sized || called() || valued().is_some() {
        return got(forms, i, "`;` or an operator");
    }
    let grouped = tokens.is_name(last)
        && tokens.is(i.wrapping_sub(2), Op::OpenParen)
        && tokens.is(i + 1, Op::CloseParen)
        && forms.is_in_code(i);
    if grouped {
        return got(forms, i, "`)` or an operator");
    }
    operands::after_group(forms, i)
}

#[cfg(test)]
mod tests {
    use super::rule_grammar;
    use crate::pp::{build, Source};

    fn lines(text: &str) -> Vec<usize> {
        let source = Source { text: Some(text), ..Source::default() };
        let (unit, state) = build(&source, false, &[]).expect("readable");
        rule_grammar(&unit, &state).into_iter().map(|f| f.line).collect()
    }

    const REFUSED: [&str; 141] = [
        "\ntemplate<class U> struct Row { U value; };",
        "\ntemplate<> void send<int32>(int32 x) { }",
        "if (int64 first = f(1, 2), second = 3\n) { }",
        "int64 bytes = alignof(\n);",
        "f(\nint64 a, 1);",
        "return\nconst n;",
        "int64 a = \nconst n;",
        "while (\nint64 n) { break; }",
        "int64 a = b +\n/ 2;",
        "if (\n== 1) { }",
        "a = n =\n< 2;",
        "a = n\n=> 2;",
        "f(n ==\n= 2);",
        "return n <\n> 2;",
        "v[n\n=> 2] = 1;",
        "\nstatic a = 1;",
        "a = static_cast<int64>\nn;",
        "a = static_cast\n(n);",
        "a = static_cast<int64>(\n);",
        "a = static_cast<int64>(1\n, 2);",
        "a = (int64)(\n);",
        "if\nn > 1 { }",
        "a = n > 1 ? 2\n;",
        "f(n > 1 ? 2, 3\n);",
        "a = p?\n.x;",
        "a = n ?\n: 2;",
        "f(a\n: 1, b: 2);",
        "P a = {x\n: 1, y: 2};",
        "defer n++\nf(1);",
        "defer (\n) { n++; }",
        "void g(\nconst int64& a) { }",
        "int64 g(\nint64 a) { return a; }",
        "a = n\nas int64;",
        "a = match\nn { 1 => 2, _ => 3 };",
        "match n { 1\n=> { n = 2; }, _ => { } };",
        "a = match (n) { 1\n: 2, _: 3 };",
        "a = match (n) { 1 =>2\n; _ => 3 };",
        "a = match (n) { 1 ->\n2, _ -> 3 };",
        "if (n > 1) n = 2; n++;\nelse n = 1;",
        "auto a = (\nint64 b) -> { return b; };",
        "auto a = [&]\n=> { return 1; };",
        "a = v[\n];",
        "a = n + (\n);",
        "do (n < 3)\n{ n++; }",
        "do { n++; }\nn < 3;",
        "do { n++; } while (n < 3)\nn = 1;",
        "switch (n) { case 1\n{ n = 1; } }",
        "switch (n) { 1\n: n = 1; break; }",
        "switch (n) { case 1: break;\nelse: break; }",
        "int64 a[2] = {1,\nconst n};",
        "int64 a[2] = {1,\nint64 n};",
        "int64 a[2] = {1, n > 1 ? 2\n};",
        "auto a = (\nint64 b) -> int64 => b;",
        "auto g = [](P b =\n{1, 2}) { return 1; };",
        "P b = ((\n{1, 2}));",
        "f((int16)\n{});",
        "a = static_cast<int64>(\n{});",
        "auto (a\nb) = g();",
        "auto x = sizeof(\nx);",
        "f(1, out\nint64 a, out int64 b);",
        "v[\n<int64>n] = 1;",
        "return 1 + (n\n=> 2);",
        "int64 n = 1; for (int64 i = 0; i < ((n)\n2); i++) { }",
        "v[n > 1 &&\n] = 1;",
        "int64 a\n:= 1;",
        "n +=\nint64 n;",
        "int64 a[2] = {1, f(\nint64 n)};",
        "return 1 + (f(\nint64 n));",
        "return 1 + (\nint64 n);",
        "return\n<int64>n;",
        "while (n\nis int64) { break; }",
        "f(v[\n]);",
        "for (int64 i = 0; i < (const n)\n; i++) { }",
        "a = vk\n.escape;",
        "a =\nstatic n;",
        "return\nbreak;",
        "f(\nnamespace n);",
        "a = 1 +\nthrow n;",
        "a =\n> n;",
        "return\n:n;",
        "a = 1 +\n&& n;",
        "f(\n|| n);",
        "\n< n;",
        "\n=> n;",
        "a = true\nn;",
        "\nint64 while = 1;",
        "a = alignof\nn;",
        "static_assert\nn;",
        "break\nn;",
        "\nprivate n;",
        "\nenum k;",
        "\nconst k;",
        "using\nk;",
        "typedef k\n;",
        "a = n\ndelete b;",
        "return n\nusing k = P;",
        "a = n *\n;",
        "return n,\n;",
        "a = b.\n;",
        "a = n\n!b;",
        "a =\nfriend n;",
        "return\ndefault;",
        "a = final\nn;",
        "\n, n;",
        "\nint64 false = 1;",
        "int64\nalignas = 1;",
        "\nint64 and = 1;",
        "\nconst auto (b, c) = g();",
        "\nauto& (b, c) = g();",
        "(\nint64, int64) b;",
        "auto g = []() -> (\nint64, int64) { return (1, 2); };",
        "assert\n1 == 1;",
        "if (1 < 2 < 3\nis b) { }",
        "a = ...\nn;",
        "return\n, n;",
        "f(\n:n);",
        "a = n >>\n;",
        "\ncatch n;",
        "a = operator\nn;",
        "a = match (n) { _ =>\n};",
        "\ntypename P b;",
        "int64 b, P\nc;",
        "int64 b\nconst 1;",
        "int64 b\n* 1;",
        "int64 b\n=> 1;",
        "f(n)\nstruct P;",
        "f(n)\n!n;",
        "f(n\ncase n);",
        "f(n\n~n);",
        "if (n\nfor) { }",
        "if (n *\n) { }",
        "if (n .\n) { }",
        "if (n\ntrue) { }",
        "if (n)\n&& n;",
        "v[\nstatic n] = 1;",
        "v[\n== n] = 1;",
        "\nint64 break b = 1;",
        "\nint64 . b;",
        "throw\n| n;",
        "throw\nstruct n;",
        "auto g = [](int64 b\n+ int64 c) { return 1; };",
    ];

    #[test]
    fn refused_in_every_place() {
        let mut wrong = Vec::new();
        let places = [
            ("void m() { ", " }"),
            ("template<class T> void m(T p) { ", " }"),
            ("template<class T> struct K { void m() { ", " } };"),
            ("auto m = [](auto p) { ", " };"),
            ("void m() { if constexpr (false) { ", " } }"),
            ("namespace o { struct K { void m() const { ", " } }; }"),
        ];
        for body in REFUSED {
            for (before, after) in places {
                let text = format!("{before}{body}{after}");
                let found = lines(&text);
                if found != [2] {
                    wrong.push((found, text));
                }
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    #[test]
    fn refused_outside() {
        let mut wrong = Vec::new();
        for text in [
            "struct S { int64 a = 1;\npublic int64 b = 1; };",
            "int64 a = 1;\npublic struct S { };",
            "struct S { static constexpr a\n= 1; };",
            "namespace o { const a\n= 1; }",
            "struct S { a\n= 1; };",
            "struct S { a\n.x = 5; };",
            "a\n[0] = 5;",
            "namespace o { static go\n(int64 a) { return a; } }",
            "void\nnew() { }",
            "struct S { int64\nunion; };",
            "struct S { void go(bool\nswitch) { } };",
            "using\na : int64;",
            "using\na int64;",
            "typedef a\n= int64;",
            "using namespace std::\n;",
            "namespace a\n.b { }",
            "int64 a(a\n: int64) { return a; }",
            "struct S { a:\nint64; };",
            "struct S { property int64 b { get\n; set; } };",
            "struct S { property int64 b { get\n() { return raw; } } };",
            "struct S { property int64 b { get\n=> raw; } };",
            "struct S { property int64 b {\nreturn raw; } };",
            "struct S {\nreturn 1; };",
            "template<typename T\n; struct A { };",
            "template\ntypename T struct A { };",
            "template<typename T>\n; struct A { };",
            "int64 g(t f =\n(int64 a) => { return a; }) { return f(1); }",
            "int64 z = v[\n];",
            "class S { int64 z = 1; public: a\n= 1; };",
            "struct S { int64 z = f(\nint64 n); };",
            "struct A { }; struct B extends\nA { };",
            "int64 operator =\n1;",
            "int64\n, bool a() { return 1; }",
            "int64 f(int64\nint64 x) { return x; }",
            "struct S { int64\nfloat64 x = 1; };",
            "void m() { struct L { int64 a = 1; }\nn = 2; }",
            "int64 a<\ntypename T>(T a) { return 1; }",
            "int64 g(int64 a = 2\nn) { return a; }",
            "struct S { int64 z = std::max<int64>(f(1)\n2); };",
            "struct S { int64 a\n== 1; };",
            "struct S { virtual int64 g() =\n1; };",
            "int64 z = n\n=> 2;",
            "\nsizeof n;",
            "\n> n;",
            "int64 g() { return 1; }\n, n;",
            "struct S { int64 a;\n: b; };",
            "struct S {\nbreak n; };",
            "inline a\n;",
            "struct S { mutable a\n; };",
            "int64 g(int64\nreturn) { return 1; }",
            "using\na;",
            "namespace\nand { }",
            "int64 g(int64\ncompl) { return 1; }",
            "int64 g(\ntypename T a) { return 1; }",
            "template<int64 N\n== 1> struct S { };",
            "struct S { int64 a, R\nb; };",
            "struct S { virtual b\n; };",
            "\nconcept b;",
            "enum k { a\n+ b };",
            "enum k { a\ncase b };",
            "struct S { int64 b\n/ 1; };",
            "struct S { int64 b\nthrow 1; };",
            "int64 b\n% 1;",
            "int64 b\nconst 1;",
            "int64 g(int64 b)\n+ { return 1; }",
            "int64 g(int64 b)\nmutable { return 1; }",
            "int64 g(int64 b\nconst int64 c) { return 1; }",
            "int64 g(int64 b\n-> int64 c) { return 1; }",
            "struct S\nstatic { int64 b; };",
            "struct S\n+ { int64 b; };",
            "int64 g(int64 a = f(a\n: 1, b: 2)) { return a; }",
        ] {
            let found = lines(text);
            if found != [2] {
                wrong.push((found, text));
            }
        }
        assert!(wrong.is_empty(), "{wrong:#?}");
    }

    #[test]
    fn long_input_stays_linear() {
        let start = std::time::Instant::now();
        for body in [
            format!("return {}1{};", "(".repeat(50_000), ")".repeat(50_000)),
            format!("return {}1{};", "f(".repeat(50_000), ")".repeat(50_000)),
            format!("return {}2{};", "n ? ".repeat(50_000), " : 1".repeat(50_000)),
            format!("{}else n = 1;", "n++; ".repeat(50_000)),
            format!("f({}1);", "n, ".repeat(50_000)),
            format!("P t[] = {{ {} }};", "{1, 2}, ".repeat(50_000)),
            format!("n = {}0;", "P{1}.a + ".repeat(50_000)),
        ] {
            lines(&format!("void m() {{ {body} }}"));
        }
        assert!(start.elapsed() < std::time::Duration::from_secs(20));
    }

    #[test]
    fn accepted() {
        for body in [
            "f((const int64)n, int64(n), (int64)2);",
            "if (n) 1; else 2; while (n) 1; if constexpr (n) 1;",
            "using F = int64 (*)(int64, int64_t); auto x = (int64_t)0; f(n, (uint8_t)1); struct S override; override.v = 1;",
            "l.push_back(std::pair<int64, const char*>(1, t)); f(1, Two<int64, const A*>{1, t}); f(g<int64, const A*>(1));",
            "H h = {std::map<int64, const E*>(), 2}; f(std::map<int64, struct S*>(), new Two<int64, enum E>());",
            "f(Two<(1 > 2), const char*>()); f(Two<1 << 2, const char*>()); f(Two<A<int64>, const A<int64>>());",
            "S** p = new ::S*; f(new ::S*); auto q = new ::S*[2];",
            "a = f(__va_arg(n, const int64*), *__va_arg(1, const int64*));",
            "a = (n > 1 ? 2 : 3);",
            "f(n > 1 ? f(1, 2) : 3, 4);",
            "a = n > 1 ? n > 2 ? 1 : 2 : 3;",
            "if (n > 1) n = 2; else n = 1;",
            "if (n > 1) for (int64 i = 0; i < 2; i++) n = 2; else n = 1;",
            "if (n > 1) if (n > 2) n = 1; else n = 2; else n = 3;",
            "if (n > 1) do n++; while (n < 9); else n = 1;",
            "do { n++; } while (n < 3);",
            "a = match (n) { 1 => 2, case 3 => 4, _ => 3, };",
            "a = match (n) { 1 => 2 _ => 3 };",
            "match (n) { 1 => { n = 2; }, _ => { } };",
            "switch (n) { case 1: { n = 1; } case (2): n = 2; }",
            "auto g = (int64 b) => { return b; };",
            "auto g = () => { return 1; };",
            "auto g = [=](int64 b) { return b; };",
            "auto g = [&] { return 1; };",
            "P b = {.x = 1, .y = 2};",
            "struct L { void go(const int64& a) { } int64 k(int64 a) { return a; } };",
            "a: n = 1;",
            "defer n++;",
            "defer { n++; }",
            "return throw 1;",
            "using t = const int64;",
            "a = sizeof(int64) * 2;",
            "static auto b = 1;",
            "int64 w[] = {1, 2};",
            "while (int64 z = f(1)) { break; }",
            "auto g = [=]<uint64 N>(const char (&s)[N]) { return 1; };",
            "a = static_cast<std::array<int64, 3>>(std::array<int64, 3>{1, 2, 3});",
            "P b = P({1, 2});",
            "f(out a, out n);",
            "f((int64 b) => { return b; });",
            "a = (P)2;",
            "a = b < (const int64)n;",
            "if (int64 z = f(1)) { }",
            "struct L { L(int64 a) { } } b = 2;",
            "struct L { int64 a = 1; } b;",
            "return throw n;",
            "return b<n - 1> + b<n - 2>;",
            "auto (b, c) = g(); auto [d, e] = g(); const auto& [h, i] = g(); auto l = (1, 2);",
            "try { } catch (...) { }",
            "a = b and not c; f(b xor c);",
            "return f<b<n>>;",
            "typename T::k c;",
            "f(n) * n; f(n) and n; f(n).b; f(n) ? n : 1; int64 b : 1;",
            "f((P const)n); a = (P const*)n; if (P const* z = nullptr) { }",
            "if (n) *b = 1; if (n) ++n; if (n) (n); while (n) -n;",
            "if (n++) { } f(b...); throw; throw -n;",
            "int64 const b = 1; int64 static c = 1; int64 constexpr d = 1;",
            "struct P b; struct P* c; struct L final { };",
            "int64 b(1); int64 c{1}; int64 d[2]; int64 e = 1, g = 2;",
            "if (using T = int64; T v = f(1)) { } switch (typedef int64 T; T v = f(1)) { default: break; }",
            "a = not true; a = n and b;",
            "a = noexcept(f(1)); auto g = [=]() mutable { return n; };",
            "auto g = [](int64 b) -> P { return b; };",
            "return sizeof n;",
            "a = -n; a = ~n; a = !n; a = ++n; a = ::n;",
            "using b = P; typedef P d; static P e; const P h = b; volatile P i;",
            "a = (struct P)n;",
            "switch (n) { case 1: break; default: break; }",
            "try { f(1); } catch (...) { }",
            "auto g = [&] { return true; }; P b = {.x = true};",
            "auto [x, y] = p; for (auto const& [a, b] : m) { }",
            "for (int32 k = a ? 1 : 2; k > 0; k--) { }",
            "auto t = typeid(int32); auto n = sizeof(int32[2][3]);",
            "struct interface { int32 value; }; interface item{1};",
            "bool b = requires { requires sizeof(int32) == 4; };",
            "if constexpr (true) { } else { }",
            "if (int64 n = f(1, b = 2)) { } if (int64 n = 1, m = 2; n < m) { }",
            "if constexpr (false) { if constexpr (flag) { x.template take<T>(); T::template call<U>(); } }",
            "if constexpr (flag) { struct Row { template<class T> T read(T x) { return x; } }; }",
            "if constexpr (false) { auto f = []<class T>(T x) { return x; }; }",
            "int32 a = alignof(int32); if (int32 n = std::get<0>(pair)) { }",
        ] {
            let text = format!("void m() {{ {body} }}");
            assert_eq!(lines(&text), [0usize; 0], "{text}");
        }
        for text in [
            "struct S { bool operator==(const S& o) const { return true; } S operator+() { return *this; } };",
            "struct S { public: int64 a = 1; private: static int64 b() { return 1; } };",
            "struct A { }; struct B : public A { };",
            "template<class T = const int64> struct S { };",
            "enum class Mode : uint32 { A, B }; using enum Mode;",
            "interface Label { int32 id(); }; struct Data : Label { int32 id() override { return 0; } };",
            "template<class T> concept C = requires(T a) { requires sizeof(a) > 2; };",
            "template<class T> void run(T a) requires (sizeof(T) > 2) { a(); }",
            "int32 (*choose(bool use_first))(int32); int32 (*const callback)(int32) = first;",
            "typedef int32 Array[4]; using Row = int32[]; static struct { int32 x; } value;",
            "struct S { property int64 b { get { return raw; } set { raw = value; } } };",
            "template struct S<int64>;",
            "void f(int64 volatile) { }",
            "template<class T, int64 N> T (&id(T (&a)[N]))[N] { return a; }",
            "void f(P b = {1, 2}) { }",
            "int64 g(int64 b) noexcept { return 1; } int64 h(int64 b[2], int64 c = 1);",
            "struct S { int64 g(int64 b) const { return 1; } int64 k : 3; bool h(int64 b) noexcept; };",
            "enum k { a = 1, b, c };",
            "int64 S::g(int64 b) { return 1; } int64 S::h = 1;",
            "struct A final { }; struct B : A { }; struct A const c; struct A operator+(A a, A b) { return a; }",
            "struct S { virtual int64 g() = 0; S(int64 a) = delete; };",
            "struct S { int64 a : 3; };",
            "struct S { S() = default; operator bool() { return true; } friend P; void g(int64 volatile) { } };",
            "int64 constexpr a = 1; int64 const b = 2;",
            "enum { k, l }; struct { int64 a; } m, o;",
            "struct S { S() = default; S(const S& o) = default; static int64 g(); };",
            "void* operator new(uint64 n, P al) { return ::operator new(n, al); }",
            "struct S { virtual bool g() const = 0; bool h() override; };",
            "template<class... T> int64 f(T... a) { return (a + ...); }",
        ] {
            assert_eq!(lines(text), [0usize; 0], "{text}");
        }
    }
}

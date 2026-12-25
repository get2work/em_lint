use super::program::{Program, Stuck};
use super::tokens::TokenKind;
use super::words::{Op, Symbol};

/// The parser of the model reads all of the language: where it finds something else, the compiler does so too.
pub fn first(program: &Program) -> Option<(usize, String)> {
    let (at, how) = first_sure(program)?;
    let wanted = match how {
        Stuck::Value => "a value",
        Stuck::Inside => "an operator or the end of the list",
        Stuck::Statement => "`;` or an operator",
        Stuck::Declaration => "`;`, `,` or `=`",
        Stuck::Parameters => "`,` or `)`",
        Stuck::Outside => "a declaration",
        Stuck::Colon => "`:`",
        Stuck::Paren => "`(`",
        Stuck::Name => "a name",
    };
    let token = program.tokens.get(at);
    let found = match token.kind {
        TokenKind::Text | TokenKind::Char => "a text".to_string(),
        _ => format!("`{}`", program.tokens.source.get(token.at as usize..token.end as usize)?),
    };
    Some((token.at as usize, format!("expected {wanted} before {found}")))
}

/// Behind a place that is not understood nothing in its statement is certain.
fn first_sure(program: &Program) -> Option<(u32, Stuck)> {
    let mut stops = program.stuck.clone();
    stops.sort_by_key(|&(at, how)| (at, how != Stuck::Parameters));
    let mut unclear = 0;
    for (at, how) in stops {
        if at < unclear {
            continue;
        }
        if is_sure(program, at, how) {
            return Some((at, how));
        }
        let tokens = &program.tokens;
        unclear = (at..tokens.len()).find(|&k| tokens.is(k, Op::Semicolon)).unwrap_or(tokens.len()) + 1;
    }
    None
}

fn is_sure(program: &Program, at: u32, how: Stuck) -> bool {
    let tokens = &program.tokens;
    if at >= tokens.len() || at == 0 {
        return false;
    }
    let last = at - 1;
    let kind = tokens.get(at).kind;
    let starts_with =
        |k: u32, start: &str| tokens.name(k).is_some_and(|name| tokens.names.text(name).starts_with(start));
    let is_defer = |back: u32| at >= back && tokens.name(at - back) == Some(Symbol::DEFER);
    let is_value = matches!(kind, TokenKind::Number | TokenKind::Text | TokenKind::Char)
        || matches!(tokens.name(at), Some(Symbol::TRUE | Symbol::FALSE | Symbol::NULLPTR));
    let in_list = matches!(tokens.get(last).kind, TokenKind::Op(Op::OpenParen | Op::Comma));
    let is_odd = match how {
        Stuck::Declaration => {
            let is_one_colon = tokens.is(at, Op::Colon)
                && at > 1
                && tokens.is(at - 2, Op::Assign)
                && matches!(tokens.get(at + 1).kind, TokenKind::Name(_));
            matches!(kind, TokenKind::Op(Op::Colon | Op::Semicolon | Op::OpenParen)) && !is_one_colon
                || tokens.is(last, Op::CloseBracket)
        }
        Stuck::Statement => tokens.is(at, Op::Scope),
        Stuck::Inside | Stuck::Parameters => is_value && in_list || tokens.is(at, Op::OpenBracket),
        Stuck::Outside => {
            matches!(kind, TokenKind::Op(Op::Arrow | Op::Colon | Op::OpenParen) | TokenKind::Text)
                || tokens.is(at, Op::Less) && !is_plain_name(program, last)
                || matches!(tokens.get(last).kind, TokenKind::Op(Op::CloseBracket | Op::Scope))
        }
        Stuck::Value | Stuck::Colon | Stuck::Paren | Stuck::Name => false,
    };
    !(is_odd
        || tokens.is(at, Op::Ellipsis)
        || tokens.is(last, Op::Greater) && how != Stuck::Parameters
        || tokens.name(last) == Some(Symbol::OPERATOR)
        || tokens.name(last) == Some(Symbol::CONST) && matches!(kind, TokenKind::Name(_))
        || at > 1 && tokens.name(at - 2) == Some(Symbol::TYPENAME)
        || starts_with(last, "__")
        || at > 1 && starts_with(at - 2, "_Pragma")
        || (1..4).any(is_defer))
}

/// `int64 f<T>(T a)`: only a specialization has `<` behind its name.
fn is_plain_name(program: &Program, name: u32) -> bool {
    let tokens = &program.tokens;
    let mut first = name;
    while first > 0 {
        match tokens.get(first - 1).kind {
            TokenKind::Op(Op::Semicolon | Op::OpenBrace | Op::CloseBrace) => break,
            TokenKind::Name(Symbol::TEMPLATE | Symbol::FRIEND | Symbol::OPERATOR) => return false,
            TokenKind::Name(_) => first -= 1,
            _ => return false,
        }
    }
    first < name
}

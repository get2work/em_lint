use super::{Block, Op, Reader, State, Symbol, WordClass};
use crate::base::HashMap;

#[derive(Default)]
pub(super) struct Declarators {
    templates: HashMap<Symbol, Symbol>,
}

impl Declarators {
    pub(super) fn read(&mut self, reader: &mut Reader, state: &State, i: usize, word: Symbol) {
        let tokens = reader.tokens;
        if !reader.facts.is_complete() || tokens.head(i) != i {
            return;
        }
        let file = tokens.parent(i).is_none();
        if !file && !reader.is_block(tokens.parent(i), Block::Namespace) {
            return;
        }
        if file
            && word == Symbol::TEMPLATE
            && tokens.is(i + 1, Op::Less)
            && tokens.is_name(i + 3)
            && tokens.is(i + 4, Op::Greater)
            && tokens.is_any_word(i + 5, &[Symbol::STRUCT, Symbol::CLASS])
            && tokens.is(i + 7, Op::OpenBrace)
        {
            if let (Some(param), Some(name)) = (tokens.word(i + 2), tokens.name(i + 6)) {
                self.templates.insert(name, param);
            }
            return;
        }
        if file && tokens.is(i + 1, Op::Less) && self.templates.get(&word) == Some(&Symbol::BOOL) {
            let Some(end) = tokens.template_end(i) else { return };
            if tokens.is_number(end + 1)
                && tokens.is(end + 2, Op::Greater)
                && tokens.is_name(end + 3)
                && tokens.is(end + 4, Op::Semicolon)
                && !external(reader, state, i)
            {
                reader.tell("stmt", end + 1, format!("expected identifier got {}", reader.described(end + 1)));
            }
            return;
        }
        let open = i + 2;
        if !tokens.is(open, Op::OpenParen) || !tokens.is_name(i + 1) || !is_type(reader, i) {
            return;
        }
        let Some(close) = tokens.partner(open) else { return };
        let arg = open + 1;
        let Some(name) = tokens.name(arg) else { return };
        if external(reader, state, arg) || external(reader, state, i + 1) {
            return;
        }
        if file && tokens.is(close + 1, Op::OpenBrace) && !reader.facts.is_type(name) {
            if value_parameter(reader, state, arg, close) {
                reader.tell("stmt", close + 1, reader.got(close + 1));
            }
        } else if !file
            && tokens.is(close + 1, Op::Semicolon)
            && matches!(self.templates.get(&name), Some(&Symbol::TYPENAME | &Symbol::CLASS))
        {
            if let Some(at) = initializer_argument(reader, arg, close) {
                reader.tell("stmt", at, format!("expected , got {}", reader.described(at)));
            }
        }
    }
}

fn external(reader: &Reader, state: &State, i: usize) -> bool {
    let name = reader.tokens.text(reader.unit, i);
    state.allowed.contains(name) || state.macros.contains(name) || state.api.contains(name)
}

fn is_type(reader: &Reader, i: usize) -> bool {
    let tokens = reader.tokens;
    tokens.has_class(i, WordClass::BUILTIN) || tokens.name(i).is_some_and(|name| reader.facts.is_type(name))
}

fn value_parameter(reader: &Reader, state: &State, arg: usize, close: usize) -> bool {
    let tokens = reader.tokens;
    let Some([decl]) = state.file_scope.get(tokens.text(reader.unit, arg)).map(Vec::as_slice) else { return false };
    let start = tokens.count_before(decl.offset);
    if start >= arg || !tokens.has_class(start, WordClass::NUMBER) || tokens.word(start + 1) != tokens.word(arg) {
        return false;
    }
    if close == arg + 1 {
        return reader.is_any(start + 2, &[Op::Assign, Op::Semicolon]);
    }
    close == arg + 3
        && tokens.is(arg + 1, Op::OpenParen)
        && tokens.is(arg + 2, Op::CloseParen)
        && tokens.is(start + 2, Op::OpenParen)
        && tokens.is(start + 3, Op::CloseParen)
        && tokens.is(start + 4, Op::OpenBrace)
}

fn initializer_argument(reader: &Reader, arg: usize, close: usize) -> Option<usize> {
    let tokens = reader.tokens;
    let open = arg + 4;
    if !tokens.is(arg + 1, Op::Less)
        || !is_type(reader, arg + 2)
        || !tokens.is(arg + 3, Op::Greater)
        || !tokens.is(open, Op::OpenParen)
    {
        return None;
    }
    let end = tokens.partner(open)?;
    if !tokens.is(end + 1, Op::Dot)
        || !tokens.is_name(end + 2)
        || !tokens.is(end + 3, Op::OpenParen)
        || tokens.partner(end + 3)? + 1 != close
    {
        return None;
    }
    let kind = tokens.word(arg + 2);
    let braced = tokens.word(open + 1) == kind && tokens.is(open + 2, Op::OpenBrace);
    let cast = tokens.is(open + 1, Op::OpenParen)
        && tokens.word(open + 2) == kind
        && tokens.has_class(open + 2, WordClass::NUMBER)
        && tokens.is(open + 3, Op::CloseParen)
        && tokens.is_number(open + 4);
    (braced || cast).then_some(open + 2)
}

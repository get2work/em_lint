use super::{got, is_assign, Forms, Found};
use crate::base::opinion::names_a_type;
use crate::base::tokens::{Block, WordClass};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::types::{Owner, TyKind};
use crate::model::words::{Op, Symbol};
use crate::names::absent_from_std;

fn added(forms: &Forms, i: usize) -> bool {
    let name = forms.text(i);
    forms.state.allowed.contains(name) || forms.state.macros.contains(name)
}

pub(super) fn after_group(forms: &Forms, i: usize) -> Found {
    let tokens = forms.tokens;
    let open = i.checked_sub(3)?;
    if !tokens.is(open, Op::OpenParen) || !tokens.is(i - 1, Op::CloseParen) || !forms.facts.is_complete() {
        return None;
    }
    let before = open.checked_sub(1)?;
    let query = tokens.is(before, Op::OpenParen)
        && tokens.is(i + 1, Op::CloseParen)
        && tokens.is_any_word(
            before.wrapping_sub(1),
            &[Symbol::SIZEOF, Symbol::DECLTYPE, Symbol::TYPEID, Symbol::NOEXCEPT, Symbol::EXPLICIT],
        );
    let statement = tokens.is(i + 1, Op::Semicolon)
        && (is_assign(forms, before) || forms.is_in_code(open) && forms.starts_statement(open));
    if !query && !statement {
        return None;
    }
    let name = open + 1;
    let word = tokens.name(name)?;
    let text = forms.text(name);
    if forms.is_type(word)
        || forms.facts.is_value(word)
        || tokens.has_class(name, WordClass::VALUE)
        || added(forms, name)
        || forms.state.known.contains(text)
        || forms.state.api.contains(text)
        || !absent_from_std(text)
        || names_a_type(forms.unit, tokens.at(name))
    {
        return None;
    }
    let dead = crate::flow::dead_code(forms.unit, forms.state);
    let at = tokens.at(name);
    if dead.in_unused_class_template(at) || dead.is_discarded(at) {
        return None;
    }
    got(forms, i, if query { "`)` or an operator" } else { "`;` or an operator" })
}

fn fixed_value(forms: &Forms, path: String, ends: bool) -> bool {
    let Some(model) = crate::model::Analysis::wait(forms.unit).ok().flatten() else { return false };
    model.ask(move |typer| match typer.library.find(&path) {
        Some(LibraryName::Function(k)) if ends => {
            let set = typer.library.functions(k, &mut typer.types);
            set.complete && !set.list.is_empty() && set.list.iter().all(|one| one.templates == 0)
        }
        Some(name @ LibraryName::Constant(_)) => {
            let ty = typer.library.constant(name, &mut typer.types);
            let TyKind::Class(Owner::Library(k), _) = typer.types.kind(ty.id) else { return false };
            typer.library.parameter_count(k) == (0, Some(0))
        }
        _ => false,
    }) == Some(true)
}

fn in_free_function(forms: &Forms, at: usize) -> bool {
    let tokens = forms.tokens;
    let Some(body) = tokens.parent(at) else { return false };
    let head = tokens.head(body);
    tokens.block(body) == Some(Block::Function)
        && tokens.parent(body).is_none()
        && tokens.has_class(head, WordClass::BUILTIN)
        && tokens.is_name(head + 1)
        && tokens.is(head + 2, Op::OpenParen)
        && tokens.partner(head + 2) == body.checked_sub(1)
}

struct Numbers(HashMap<Symbol, usize>);

fn file_number(forms: &Forms, word: Symbol, at: usize) -> bool {
    let tokens = forms.tokens;
    let numbers = forms.unit.cached(|| {
        let mut names = HashMap::default();
        for i in 1..tokens.len() {
            if tokens.parent(i).is_none()
                && tokens.head(i) == i - 1
                && forms.is_number_type(i - 1)
                && tokens.is(i + 1, Op::Assign)
            {
                if let Some(name) = tokens.name(i) {
                    names.entry(name).or_insert(i);
                }
            }
        }
        Numbers(names)
    });
    numbers.0.get(&word).is_some_and(|&declared| declared < at)
}

pub(super) fn comparison(forms: &Forms, open: usize) -> Found {
    let tokens = forms.tokens;
    let name = open.checked_sub(1)?;
    let arg = open + 1;
    let end = open + 3;
    if !tokens.is(arg + 1, Op::Greater)
        || !matches!(tokens.op(end), Some(Op::Semicolon | Op::Scope))
        || tokens.word(arg).is_none()
        || !forms.facts.is_complete()
    {
        return None;
    }
    let word = tokens.name(name)?;
    let first = tokens.path_start(name);
    let before = first.checked_sub(1)?;
    if added(forms, name) || added(forms, arg) || added(forms, first) {
        return None;
    }
    let ends = tokens.is(end, Op::Semicolon);
    if first == name {
        if ends
            && in_free_function(forms, first)
            && (is_assign(forms, before) || forms.starts_statement(first))
            && forms.facts.is_number(word)
            && tokens.name(arg).is_some_and(|ty| forms.facts.is_single_struct(ty))
            && forms.is_checked(first)
            && file_number(forms, word, first)
        {
            return got(forms, end, "a value");
        }
        return None;
    }
    if first + 2 != name
        || !tokens.is_word(first, Symbol::STD)
        || forms.facts.is_space(Symbol::STD)
        || forms.facts.is_type(Symbol::STD)
        || forms.facts.is_value(Symbol::STD)
    {
        return None;
    }
    let path = format!("std::{}", forms.text(name));
    if forms.state.allowed.contains(&path) {
        return None;
    }
    if forms.is_number_type(arg)
        && (ends || tokens.is(end, Op::Scope) && tokens.is_name(end + 1) && tokens.is(end + 2, Op::Semicolon))
        && is_assign(forms, before)
        && forms.is_in_code(first)
        && forms.is_checked(first)
        && fixed_value(forms, path, ends)
    {
        return got(forms, arg, "a value");
    }
    let initializer = ends
        && tokens.is(before, Op::Assign)
        && tokens.is_word(before.wrapping_sub(2), Symbol::BOOL)
        && tokens.is_word(tokens.head(first), Symbol::TEMPLATE);
    if initializer && tokens.name(arg).is_some_and(|ty| forms.facts.is_type(ty)) && absent_from_std(forms.text(name)) {
        return got(forms, end, "a value");
    }
    None
}

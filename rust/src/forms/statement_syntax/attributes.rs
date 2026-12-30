use super::{is_outside, Block, Forms, Op, Symbol};

pub(super) fn misplaced(forms: &Forms, i: usize) -> Option<(usize, &'static str)> {
    let tokens = forms.tokens;
    let next = i + 1;
    if !matches!(tokens.op(next), Some(Op::OpenParen | Op::Comma | Op::CloseParen))
        || !tokens.is_name(i)
        || tokens.at(next) == tokens.end(i)
        || !forms.facts.is_complete()
    {
        return None;
    }
    let gap = forms.unit.source_text.get(tokens.end(i)..tokens.at(next))?.trim_start();
    if !gap.starts_with("[[") || !gap.trim_end().ends_with("]]") || !forms.is_checked(i) {
        return None;
    }
    let ty = i.checked_sub(1)?;
    let function = tokens.is(next, Op::OpenParen);
    let open = if function {
        if !forms.is_number_type(ty) && !tokens.is_word(ty, Symbol::VOID) {
            return None;
        }
        next
    } else {
        if !forms.is_number_type(ty) || !matches!(tokens.op(ty.checked_sub(1)?), Some(Op::OpenParen | Op::Comma)) {
            return None;
        }
        tokens.parent(i)?
    };
    let name = open.checked_sub(1)?;
    if !tokens.is(open, Op::OpenParen)
        || !is_outside(forms, open)
        || !tokens.is_name(name)
        || tokens.is_certain_call(open)
        || tokens.block(tokens.partner(open)? + 1) != Some(Block::Function)
        || forms.state.macros.contains(forms.text(name))
        || forms.state.macros.contains(forms.text(i))
    {
        return None;
    }
    let at = tokens.at(next) - gap.len();
    let message = if function {
        "an attribute cannot follow the function name"
    } else {
        "an attribute cannot follow the parameter name"
    };
    Some((at, message))
}

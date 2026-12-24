use super::roles::{declares, enclosing, name_role, Role};
use super::text::last_word;
use super::undeclared::Report;
use crate::base::tokens::{Facts, TokenIndex};
use crate::base::{byte_at, State, Unit};
use crate::flow::{call_at, matching_bracket, skip_space, token_at, word_index};
use crate::model::words::{Op, Symbol};

pub fn reads_type_early(unit: &Unit, at: usize) -> bool {
    const ELABORATED: [Symbol; 5] = [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::ENUM, Symbol::FRIEND];
    let tokens = TokenIndex::of(unit);
    let i = token_at(tokens, at);
    let first = tokens.head(i);
    let is_word = |k: usize, words: &[Symbol]| tokens.word(k).is_some_and(|word| words.contains(&word));
    if is_word(i.wrapping_sub(1), &ELABORATED) {
        return false;
    }
    if !tokens.is_word(first, Symbol::TEMPLATE) || !tokens.is(first + 1, Op::Less) {
        return true;
    }
    let Some(close) = tokens.angle(first + 1).filter(|&close| close < i) else { return false };
    let in_bases = is_word(close + 1, &ELABORATED[..2])
        && (close..i).any(|k| tokens.is(k, Op::Colon))
        && !(close..i).any(|k| tokens.is(k, Op::OpenBrace));
    !in_bases
}

pub(super) struct EarlyNames<'u> {
    unit: &'u Unit,
    report: Report<'u>,
}

impl<'u> EarlyNames<'u> {
    pub fn new(unit: &'u Unit, state: &'u State) -> EarlyNames<'u> {
        EarlyNames { unit, report: Report::new(unit, state) }
    }

    pub fn reads(&self, name: &str, start: usize, at: usize) -> bool {
        let text = self.unit.text.as_str();
        let (end, open) = (at + name.len(), call_at(text, at + name.len()));
        let open_angle = start + text[start..at].find('<').unwrap_or(0);
        let header = matching_bracket(text, open_angle, b'<', b'>', text.len());
        let role = match name_role(self.unit, at, name.len()) {
            Role::Binding if !declares(self.unit, at, name.len()) => Role::Use,
            role => role,
        };
        let is_result = text[..at].trim_end().strip_suffix("->").is_some_and(|rest| rest.trim_end().ends_with(')'));
        if at < header || role == Role::Label || role == Role::Member && !is_result {
            return false;
        }
        let head = &text[header + 1..at];
        let is_concept = last_word(text[..skip_space(text, header + 1, at)].trim_end()) == "concept"
            || head.trim_start().starts_with("concept");
        let next = skip_space(text, end, text.len());
        if is_concept {
            return byte_at(text, next) == b'<' && head.trim_end().ends_with('=') && self.is_concept(name);
        }
        let names = &TokenIndex::of(self.unit).names;
        if open.is_none() && names.find(name).is_some_and(|name| Facts::of(self.unit).is_type(name)) {
            return reads_type_early(self.unit, at);
        }
        let is_value = head.find(['=', '(', '{', ';']).is_some_and(|k| head.as_bytes()[k] == b'=')
            && !head.trim_start().starts_with("using");
        if is_value || self.is_in_constraint(at) {
            return !(open.is_some() && self.report.has_dependent_argument(end));
        }
        role == Role::Use && byte_at(text, next) != b':' && !self.report.waits_for_arguments(name, open.is_some(), at)
    }

    fn is_concept(&self, name: &str) -> bool {
        let text = self.unit.text.as_str();
        word_index(&self.unit.text).sites(name).any(|at| last_word(text[..at].trim_end()) == "concept")
    }

    fn is_in_constraint(&self, at: usize) -> bool {
        let (text, mut end) = (self.unit.text.as_str(), at);
        while let Some(open) = enclosing(self.unit, end).filter(|&open| byte_at(text, open) == b'(') {
            if let Some(before) = text[..open].trim_end().strip_suffix("requires") {
                let before = before.trim_end();
                return before.ends_with([')', '>']) || matches!(last_word(before), "const" | "noexcept" | "override");
            }
            end = open;
        }
        false
    }
}

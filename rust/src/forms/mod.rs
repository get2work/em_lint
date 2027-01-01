#[cfg(test)]
mod answers;
mod classes;
mod grammar;
mod literals;
mod places;
mod statement_syntax;
mod statements;
mod syntax;
mod templates;
#[cfg(test)]
mod tests;
mod words;

pub use classes::rule_class_forms;
pub use grammar::rule_grammar;
pub use literals::rule_literal;
pub use statement_syntax::rule_statement_syntax;
pub use statements::rule_statement_forms;
pub use syntax::rule_syntax_forms;
pub use templates::rule_template_forms;
pub use words::rule_reserved_names;

use crate::base::tokens::{Block, Facts, TokenIndex};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

const NUMBERS: [Symbol; 13] = [
    Symbol::BOOL,
    Symbol::CHAR,
    Symbol::WCHAR,
    Symbol::INT8,
    Symbol::INT16,
    Symbol::INT32,
    Symbol::INT64,
    Symbol::UINT8,
    Symbol::UINT16,
    Symbol::UINT32,
    Symbol::UINT64,
    Symbol::FLOAT32,
    Symbol::FLOAT64,
];

struct TemplateHeads(Vec<bool>);

fn template_heads(tokens: &TokenIndex) -> TemplateHeads {
    let mut found: Vec<bool> = Vec::with_capacity(tokens.len());
    for i in 0..tokens.len() {
        let is_head = tokens.is_word(first_word(tokens, i), Symbol::TEMPLATE);
        found.push(is_head || tokens.parent(i).is_some_and(|up| found[up]));
    }
    TemplateHeads(found)
}

fn first_word(tokens: &TokenIndex, i: usize) -> usize {
    let mut first = tokens.head(i);
    while matches!(tokens.word(first), Some(Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED))
        && tokens.is(first + 1, Op::Colon)
    {
        first += 2;
    }
    first
}

fn is_file_scope(forms: &Forms, i: usize) -> bool {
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

struct Forms<'u> {
    unit: &'u Unit,
    state: &'u State,
    tokens: &'u TokenIndex,
    facts: &'u Facts,
    rule: &'static str,
    parens: Vec<u8>,
    out: Vec<Finding>,
}

impl<'u> Forms<'u> {
    fn new(unit: &'u Unit, state: &'u State, rule: &'static str) -> Forms<'u> {
        Forms {
            unit,
            state,
            tokens: TokenIndex::of(unit),
            facts: Facts::of(unit),
            rule,
            parens: Vec::new(),
            out: Vec::new(),
        }
    }

    fn report(&mut self, at: usize, message: String) {
        let (file, line) = self.unit.at(self.unit.line_of(at));
        self.out.push(Finding::new(self.rule, file, line, message).with_offsets(vec![at]));
    }

    fn report_token(&mut self, i: usize, message: String) {
        self.report(self.tokens.at(i), message);
    }

    fn text(&self, i: usize) -> &'u str {
        self.tokens.text(self.unit, i)
    }

    fn first_from(&self, at: usize) -> usize {
        let (mut low, mut high) = (0, self.tokens.len());
        while low < high {
            let middle = (low + high) / 2;
            if self.tokens.at(middle) < at {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        low
    }

    fn is_number_type(&self, i: usize) -> bool {
        self.tokens.word(i).is_some_and(|word| NUMBERS.contains(&word))
    }

    fn is_type(&self, name: Symbol) -> bool {
        const LIBRARY: [Symbol; 13] = [
            Symbol::INT8_T,
            Symbol::INT16_T,
            Symbol::INT32_T,
            Symbol::INT64_T,
            Symbol::UINT8_T,
            Symbol::UINT16_T,
            Symbol::UINT32_T,
            Symbol::UINT64_T,
            Symbol::SIZE_T,
            Symbol::PTRDIFF_T,
            Symbol::INTPTR_T,
            Symbol::UINTPTR_T,
            Symbol::NULLPTR_T,
        ];
        self.facts.is_type(name) || LIBRARY.contains(&name)
    }

    fn starts_statement(&self, i: usize) -> bool {
        i == 0 || matches!(self.tokens.op(i - 1), Some(Op::Semicolon | Op::OpenBrace | Op::CloseBrace))
    }

    fn is_in_code(&self, i: usize) -> bool {
        matches!(self.tokens.context(i), Block::Function | Block::Lambda | Block::Control | Block::Block)
    }

    fn is_in_class(&self, i: usize) -> bool {
        self.tokens.parent(i).is_some_and(|brace| {
            self.tokens.block(brace) == Some(Block::Type)
                && matches!(self.tokens.word(self.first_word(brace)), Some(Symbol::STRUCT | Symbol::CLASS))
        })
    }

    fn first_word(&self, i: usize) -> usize {
        first_word(self.tokens, i)
    }

    fn is_checked(&self, i: usize) -> bool {
        let at = self.tokens.at(i);
        let TemplateHeads(heads) = self.unit.cached(|| template_heads(self.tokens));
        !self.facts.in_dead_code(at)
            && !self.facts.in_template(at)
            && !self.facts.in_generic_lambda(at)
            && !heads.get(i).copied().unwrap_or(false)
    }

    fn only_function(&self, name: Symbol) -> Option<usize> {
        let tokens = self.tokens;
        let text = tokens.names.text(name);
        if self.state.api.contains(text) || self.state.macros.contains(text) {
            return None;
        }
        let mut found = None;
        for i in (0..tokens.len()).filter(|&i| tokens.is_word(i, name)) {
            let angle = tokens.angle(i + 1).filter(|_| tokens.is(i + 1, Op::Less));
            let paren = angle.unwrap_or(i) + 1;
            let close = tokens.partner(paren).filter(|_| tokens.is(paren, Op::OpenParen));
            let is_operand = self.is_in_code(i)
                && tokens.is(i.wrapping_sub(1), Op::OpenParen)
                && matches!(tokens.word(i.wrapping_sub(2)), Some(Symbol::SIZEOF | Symbol::ALIGNOF));
            if is_operand || self.is_in_code(i) && tokens.is_certain_call(paren) {
                continue;
            }
            let body = close.map(|close| close + 1).filter(|&body| tokens.block(body) == Some(Block::Function));
            if found.is_some() || body.is_none() || angle.is_some() || tokens.parent(i).is_some() || i == 0 {
                return None;
            }
            if tokens.is(i - 1, Op::Scope) {
                return None;
            }
            found = Some(paren);
        }
        found
    }
}

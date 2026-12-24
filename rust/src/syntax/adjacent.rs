use std::cell::OnceCell;

use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{Finding, HashMap, HashSet, State, Unit};
use crate::model::words::{Op, Symbol};

const SHOWN_MAX: usize = 24;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Second {
    Name,
    Value,
    Type,
    Const,
    Word,
}

pub(super) struct Reader<'u> {
    pub unit: &'u Unit,
    pub tokens: &'u TokenIndex,
    pub facts: &'u Facts,
    pub found: Vec<Finding>,
    pub last_excluded: Option<usize>,
    pub told: HashSet<usize>,
    choices: HashSet<usize>,
    numbers: OnceCell<HashSet<Symbol>>,
    with_statements: OnceCell<HashSet<usize>>,
    terms: HashSet<usize>,
}

const CALCULATIONS: &[Op] = &[
    Op::Plus,
    Op::Minus,
    Op::Star,
    Op::Slash,
    Op::Percent,
    Op::And,
    Op::Or,
    Op::Equal,
    Op::NotEqual,
    Op::LessEqual,
    Op::GreaterEqual,
];
const OPERAND: &[Second] = &[Second::Name, Second::Value];
const STATEMENT: &[Second] = &[Second::Name, Second::Value, Second::Type, Second::Word];

struct Place {
    up: Option<usize>,
    is_flat: bool,
    is_enum: bool,
    is_call: bool,
    is_loop: bool,
    is_test: bool,
    is_index: bool,
}

impl<'u> Reader<'u> {
    pub fn new(unit: &'u Unit) -> Reader<'u> {
        Reader {
            unit,
            tokens: TokenIndex::of(unit),
            facts: Facts::of(unit),
            found: Vec::new(),
            last_excluded: None,
            told: HashSet::default(),
            choices: HashSet::default(),
            terms: HashSet::default(),
            numbers: OnceCell::new(),
            with_statements: OnceCell::new(),
        }
    }

    pub fn tell(&mut self, rule: &'static str, i: usize, message: impl Into<String>) {
        let at = self.tokens.at(i);
        let (file, line) = self.unit.at(self.unit.line_of(at));
        let message = message.into();
        let above = i > 0 && self.tokens.line(self.unit, i - 1) < self.tokens.line(self.unit, i);
        let hint = (above && message.starts_with("expected ; got "))
            .then(|| "add `;` at the end of the statement before this line".to_string());
        self.found.push(Finding::new(rule, &**file, line, message).with_hint(hint).with_offsets(vec![at]));
    }

    pub fn described(&self, i: usize) -> &'u str {
        if self.tokens.is_literal(i) {
            let text = self.tokens.text(self.unit, i);
            return match text.as_bytes() {
                [b'\'', ..] => "char",
                [b'L', b'"', ..] => "wstring",
                _ => "string",
            };
        }
        match self.tokens.word(i) {
            Some(Symbol::TRUE | Symbol::FALSE) => "bool",
            Some(Symbol::NULLPTR) => "null",
            Some(Symbol::THIS) => "keyword",
            Some(Symbol::DELEGATE) => "identifier",
            None if self.tokens.op(i).is_some() => self.tokens.text(self.unit, i),
            _ => self.tokens.described(self.unit, i),
        }
    }

    pub fn got(&self, i: usize) -> String {
        format!("expected ; got {}", self.described(i))
    }

    pub fn is_flat(&self, up: Option<usize>) -> bool {
        up.is_none_or(|up| self.tokens.block(up).is_some_and(|block| !matches!(block, Block::Init | Block::Enum)))
    }

    pub fn second(&self, i: usize) -> Option<Second> {
        let tokens = self.tokens;
        if tokens.is_number(i) || tokens.is_literal(i) {
            return Some(Second::Value);
        }
        let word = tokens.word(i)?;
        if tokens.symbol_has_class(word, WordClass::BUILTIN) {
            return Some(Second::Type);
        }
        const VALUES: [Symbol; 10] = [
            Symbol::TRUE,
            Symbol::FALSE,
            Symbol::NULLPTR,
            Symbol::THIS,
            Symbol::NEW,
            Symbol::SIZEOF,
            Symbol::STATIC_CAST,
            Symbol::REINTERPRET_CAST,
            Symbol::CONST_CAST,
            Symbol::ALIGNOF,
        ];
        match word {
            _ if VALUES.contains(&word) => Some(Second::Value),
            _ if tokens.symbol_has_class(word, WordClass::VALUE) || !tokens.starts_operand(i) => None,
            _ if tokens.is_name(i) => Some(Second::Name),
            Symbol::CONST => Some(Second::Const),
            Symbol::RETURN | Symbol::BREAK | Symbol::IF | Symbol::ELSE => Some(Second::Word),
            _ => None,
        }
    }

    pub fn may_end_bare(&self, last: usize) -> bool {
        const WORDS: [Symbol; 4] = [Symbol::CONST, Symbol::OVERRIDE, Symbol::FINAL, Symbol::NOEXCEPT];
        let tokens = self.tokens;
        let (equals, before) = (last.wrapping_sub(1), last.wrapping_sub(2));
        let open = tokens.partner(last).filter(|_| tokens.is(last, Op::CloseParen));
        open.is_some_and(|open| tokens.is_word(tokens.head(open.wrapping_sub(1)), Symbol::DELEGATE)) && !self.runs(last)
            || tokens.is(equals, Op::Assign)
                && (self.is_any_word(last, &[Symbol::DEFAULT, Symbol::DELETE])
                    || tokens.text(self.unit, last) == "0"
                        && tokens.context(last) == Block::Type
                        && (tokens.is(before, Op::CloseParen) || self.is_any_word(before, &WORDS)))
    }

    pub fn is_finished(&self, last: usize, next: usize) -> bool {
        let tokens = self.tokens;
        let up = tokens.parent(last);
        let dotted = tokens.is(next, Op::Dot);
        let listed = up.is_some_and(|up| tokens.block(up) == Some(Block::Init));
        if listed && up == tokens.parent(next) {
            return dotted && tokens.is(next + 2, Op::Assign) && tokens.ends_operand(last);
        }
        let same = up == tokens.parent(next) && self.is_flat(up);
        let mut path = next;
        while tokens.is_name(path) && tokens.is(path + 1, Op::Scope) {
            path += 2;
        }
        let names_member_type = path > next && tokens.is(path, Op::Star);
        if !same || names_member_type || self.may_end_bare(last) || tokens.is_literal(last) && tokens.is_literal(next) {
            return false;
        }
        let closes = self.is_any(last, &[Op::CloseBracket, Op::CloseParen]);
        let head = tokens.head(tokens.partner(last).filter(|_| closes).unwrap_or(last));
        self.declares_object(head, last)
            || !dotted && self.second(next).is_some() && (self.assigns(head, last) || self.is_call(last))
    }

    fn runs(&self, i: usize) -> bool {
        !matches!(self.tokens.context(i), Block::File | Block::Namespace | Block::Type)
    }

    fn is_call(&self, last: usize) -> bool {
        let open = self.tokens.partner(last).filter(|_| self.tokens.is(last, Op::CloseParen));
        open.is_some_and(|open| self.tokens.is_certain_call(open)) && self.runs(last)
    }

    fn declares_object(&self, head: usize, last: usize) -> bool {
        let tokens = self.tokens;
        let mut name = last;
        while self.is_any(name, &[Op::CloseBracket, Op::CloseParen]) {
            if tokens.is(name, Op::CloseParen) && !self.runs(name) {
                return false;
            }
            let Some(open) = tokens.partner(name).filter(|&open| open > head) else { return false };
            name = open - 1;
        }
        let before = tokens.path_start(name).wrapping_sub(1);
        tokens.is_name(name)
            && before >= head
            && before < name
            && !tokens.is(before + 1, Op::Scope)
            && (tokens.is_name(before)
                || tokens.has_class(before, WordClass::BUILTIN)
                || tokens.is(before, Op::Greater) && tokens.angle(before).is_some_and(|open| tokens.is_name(open - 1))
                || tokens.is(before, Op::Comma) && tokens.is_name(head + 1))
            && !tokens.is_word(head, Symbol::USING)
    }

    fn assigns(&self, head: usize, last: usize) -> bool {
        let tokens = self.tokens;
        let (mut k, mut found) = (head, false);
        while k < last {
            let closes = tokens.partner(k).or_else(|| tokens.angle(k).filter(|_| tokens.is(k, Op::Less)));
            if tokens.is(k, Op::Assign) && !tokens.is_word(k.wrapping_sub(1), Symbol::OPERATOR) {
                if k + 1 < last && self.may_end_bare(k + 1) {
                    return false;
                }
                found = true;
            }
            let end = closes.filter(|&close| close > k).unwrap_or(k);
            let captures = tokens.partner(k.wrapping_sub(1)).filter(|_| tokens.is(k, Op::Less));
            let opens_lambda = captures
                .is_some_and(|open| tokens.is(open, Op::OpenBracket) && !tokens.ends_operand(open.wrapping_sub(1)));
            if end > last || opens_lambda && end == k {
                return false;
            }
            k = end + 1;
        }
        found && !tokens.is_word(head, Symbol::USING) && self.ends_value(last)
    }

    fn is_number_name(&self, name: Symbol) -> bool {
        let tokens = self.tokens;
        let is_alias = |k| tokens.is_word(tokens.head(k), Symbol::TYPEDEF);
        let named = |k| tokens.name(k).filter(|_| tokens.has_class(k - 1, WordClass::NUMBER) && !is_alias(k));
        self.numbers.get_or_init(|| (1..tokens.len()).filter_map(named).collect()).contains(&name)
    }

    pub fn is_finished_before(&self, at: usize) -> bool {
        let next = self.tokens.count_before(at);
        next > 0 && next < self.tokens.len() && self.is_finished(next - 1, next)
    }

    fn ends_value(&self, last: usize) -> bool {
        let tokens = self.tokens;
        if !self.is_any(last, &[Op::CloseParen, Op::CloseBracket]) {
            return tokens.ends_operand(last);
        }
        let Some(open) = tokens.partner(last) else { return false };
        let before = open.wrapping_sub(1);
        if tokens.is_name(before) || tokens.is(before, Op::Greater) && tokens.angle(before).is_some() {
            return true;
        }
        let inner = open + 1;
        tokens.is(last, Op::CloseParen)
            && self.is_any(before, &[Op::Assign, Op::Plus, Op::Minus, Op::Star, Op::Slash, Op::Comma])
            && if inner + 1 == last {
                tokens.is_number(inner) || tokens.name(inner).is_some_and(|name| self.is_number_name(name))
            } else {
                let calculates = |k: usize| {
                    self.is_any(k, CALCULATIONS) && tokens.ends_operand(k - 1) && tokens.starts_operand(k + 1)
                };
                (inner + 1..last - 1).any(calculates)
            }
    }

    pub fn is_any(&self, i: usize, ops: &[Op]) -> bool {
        self.tokens.op(i).is_some_and(|op| ops.contains(&op))
    }

    pub fn is_any_word(&self, i: usize, words: &[Symbol]) -> bool {
        self.tokens.word(i).is_some_and(|word| words.contains(&word))
    }

    pub fn ends_assigned_index(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let last = tokens.partner(i).filter(|_| tokens.is(i, Op::CloseBracket)).and_then(|open| open.checked_sub(1));
        last.filter(|&last| tokens.is_name(last)).is_some_and(|last| {
            let equals = tokens.path_start(last).wrapping_sub(1);
            tokens.is(equals, Op::Assign)
                && !tokens.is_word(equals.wrapping_sub(1), Symbol::OPERATOR)
                && !tokens.is_word(tokens.head(i), Symbol::USING)
        })
    }

    fn after_bracket(&self, i: usize, place: &Place) -> &'static [Second] {
        let tokens = self.tokens;
        let Some(last) = tokens.partner(i).and_then(|open| open.checked_sub(1)) else { return &[] };
        if tokens.is(i, Op::CloseBracket) {
            let index = tokens.is_name(last) || self.is_any(last, &[Op::CloseParen, Op::CloseBracket]);
            return match index && (place.is_call || place.is_index) {
                true => OPERAND,
                _ if place.is_flat && self.ends_assigned_index(i) => &[Second::Name],
                _ => &[],
            };
        }
        let is_deferred = tokens.is_word(tokens.path_start(last).wrapping_sub(1), Symbol::DEFER);
        let is_call = tokens.is_certain_call(last + 1) || is_deferred;
        if !tokens.is_name(last) || !is_call || tokens.text(self.unit, last).starts_with("__") {
            return &[];
        }
        let runs = !matches!(tokens.context(last + 1), Block::File | Block::Namespace | Block::Type);
        match (place.is_call, place.is_flat && runs) {
            (true, _) => OPERAND,
            _ if self.is_listed(place) => OPERAND,
            (_, true) => STATEMENT,
            _ => &[],
        }
    }

    fn is_listed(&self, place: &Place) -> bool {
        let tokens = self.tokens;
        let with_statements = || {
            let ends = (0..tokens.len()).filter(|&k| tokens.is(k, Op::Semicolon));
            ends.filter_map(|k| tokens.parent(k)).collect()
        };
        let has_statements = |up: &usize| self.with_statements.get_or_init(with_statements).contains(up);
        place.up.is_some_and(|up| tokens.block(up) == Some(Block::Init) && !has_statements(&up))
    }

    fn after_element(&self, i: usize, place: &Place) -> &'static [Second] {
        let tokens = self.tokens;
        let made = tokens.partner(i).filter(|_| tokens.is(i, Op::CloseBrace));
        let is_made = made.is_some_and(|open| {
            tokens.block(open) == Some(Block::Init)
                && (tokens.is_name(open.wrapping_sub(1)) || self.starts_element(open))
        });
        let is_name = tokens.is_name(i) && !tokens.has_class(i, WordClass::VALUE) && self.starts_element(i);
        match (is_made || is_name) && self.is_listed(place) {
            true => OPERAND,
            false => &[],
        }
    }

    fn starts_element(&self, i: usize) -> bool {
        self.is_any(i.wrapping_sub(1), &[Op::OpenBrace, Op::Comma])
    }

    fn after_literal(&self, i: usize, place: &Place) -> &'static [Second] {
        let tokens = self.tokens;
        let glued = tokens.is_literal(i) && (tokens.is_literal(i + 1) || tokens.end(i) == tokens.at(i + 1));
        if glued || self.is_any_word(i.wrapping_sub(1), &[Symbol::EXTERN, Symbol::OPERATOR, Symbol::ASM]) {
            return &[];
        }
        if place.is_flat {
            return if self.may_end_bare(i) { &[] } else { STATEMENT };
        }
        if place.is_enum {
            return &[Second::Name];
        }
        let Some(up) = place.up else { return &[] };
        if tokens.is(up, Op::OpenParen) && !place.is_call && !place.is_loop && !place.is_test {
            let default = tokens.is_name(up.wrapping_sub(1)) && tokens.is(i.wrapping_sub(1), Op::Assign);
            return if default { &[Second::Type] } else { &[] };
        }
        if tokens.is(up, Op::OpenBracket) && !place.is_index {
            &[]
        } else {
            OPERAND
        }
    }

    fn opens_parameters(&self, open: usize) -> bool {
        let tokens = self.tokens;
        let last = open.wrapping_sub(1);
        if tokens.is_name(last) {
            return true;
        }
        let Some(inner) = tokens.partner(last).filter(|_| self.is_any(last, &[Op::CloseParen, Op::CloseBracket]))
        else {
            return false;
        };
        let before = inner.wrapping_sub(1);
        if tokens.is(inner, Op::OpenParen) {
            tokens.is(inner + 1, Op::Star)
        } else {
            self.is_any(before, &[Op::Assign, Op::OpenParen, Op::Comma]) || tokens.is_word(before, Symbol::RETURN)
        }
    }

    fn after_parameter(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let mut q = i.wrapping_sub(1);
        while self.is_any(q, &[Op::Amp, Op::Star, Op::And]) || tokens.is_word(q, Symbol::CONST) {
            q = q.wrapping_sub(1);
        }
        if let Some(open) = tokens.angle(q).filter(|_| tokens.is(q, Op::Greater)) {
            q = open.wrapping_sub(1);
        }
        let is_type = tokens.is_name(q) || tokens.has_class(q, WordClass::BUILTIN);
        if !is_type || tokens.is_word(q, Symbol::OUT) {
            return false;
        }
        q = tokens.path_start(q).wrapping_sub(1);
        while tokens.is_word(q, Symbol::CONST) {
            q = q.wrapping_sub(1);
        }
        self.is_any(q, &[Op::OpenParen, Op::Comma])
    }

    fn refused_after(&self, i: usize, place: &Place) -> &'static [Second] {
        let tokens = self.tokens;
        if self.is_any(i, &[Op::CloseParen, Op::CloseBracket]) {
            return self.after_bracket(i, place);
        }
        if tokens.is_number(i) || tokens.is_literal(i) {
            return self.after_literal(i, place);
        }
        let is_prefix = matches!(tokens.text(self.unit, i), "u8" | "u" | "U" | "LR" | "u8R" | "uR" | "UR")
            && tokens.is_literal(i + 1)
            && tokens.end(i) == tokens.at(i + 1);
        if is_prefix || !tokens.is_name(i) || tokens.has_class(i, WordClass::VALUE) {
            return &[];
        }
        let start = tokens.path_start(i);
        let (before, behind) = (start.wrapping_sub(1), start.wrapping_sub(2));
        let member = tokens.is(before, Op::Dot)
            || tokens.is(before, Op::Arrow) && (tokens.is_name(behind) || tokens.is(behind, Op::CloseBracket));
        if member {
            return match (place.is_call, place.is_flat) {
                (true, _) => OPERAND,
                (_, true) => STATEMENT,
                _ => &[],
            };
        }
        if self.is_any(before, &[Op::Assign, Op::Not, Op::Question])
            || self.is_any_word(before, &[Symbol::RETURN, Symbol::THROW])
            || self.choices.contains(&before)
        {
            return match (place.is_flat, place.is_loop) {
                _ if place.is_enum && tokens.is(before, Op::Assign) => &[Second::Name],
                _ if tokens.is_word(behind, Symbol::OPERATOR) => &[],
                (true, _) => STATEMENT,
                (_, true) => OPERAND,
                _ => &[],
            };
        }
        if place.is_flat && self.terms.contains(&before) {
            return &[Second::Name];
        }
        let Some(up) = place.up else { return &[] };
        let last = up.wrapping_sub(1);
        let first = tokens.is(before, Op::OpenParen);
        if place.is_call && (first || tokens.is(before, Op::Comma)) {
            return OPERAND;
        }
        if place.is_test && first {
            return if tokens.is(i + 2, Op::CloseParen) { &[Second::Name] } else { &[] };
        }
        if tokens.is(up, Op::OpenBracket) && self.is_any(before, &[Op::OpenBracket, Op::Comma]) {
            let binding = tokens.is_word(last, Symbol::AUTO)
                || self.is_any(last, &[Op::Amp, Op::And]) && tokens.is_word(up.wrapping_sub(2), Symbol::AUTO);
            return if binding { &[Second::Name] } else { &[] };
        }
        if place.is_enum && self.is_any(before, &[Op::OpenBrace, Op::Comma]) {
            return &[Second::Name];
        }
        if start != i || !tokens.is(up, Op::OpenParen) || !self.opens_parameters(up) || !self.after_parameter(i) {
            return &[];
        }
        if tokens.is_name(i + 2) && self.is_any(i + 3, &[Op::Comma, Op::CloseParen, Op::Assign]) {
            &[Second::Type, Second::Const, Second::Name]
        } else {
            &[Second::Type, Second::Const]
        }
    }

    fn starts_arm(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let body = tokens.parent(i).filter(|&up| tokens.is(up, Op::OpenBrace));
        let paren = body.and_then(|up| tokens.partner(up.wrapping_sub(1)));
        paren.is_some_and(|paren| tokens.is_word(paren.wrapping_sub(1), Symbol::MATCH))
    }

    fn place(&self, i: usize) -> Place {
        let tokens = self.tokens;
        let up = tokens.parent(i);
        let last = up.map_or(usize::MAX, |up| up.wrapping_sub(1));
        let opened = |op: Op| up.is_some_and(|up| tokens.is(up, op));
        Place {
            up,
            is_flat: self.is_flat(up),
            is_enum: up.is_some_and(|up| tokens.block(up) == Some(Block::Enum)),
            is_call: up.is_some_and(|up| tokens.is_certain_call(up)),
            is_loop: opened(Op::OpenParen) && tokens.is_word(last, Symbol::FOR),
            is_test: opened(Op::OpenParen) && self.is_any_word(last, &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH]),
            is_index: opened(Op::OpenBracket)
                && (tokens.is_name(last) || self.is_any(last, &[Op::CloseParen, Op::CloseBracket])),
        }
    }

    fn find_choices(&mut self) {
        const OPERATORS: [Op; 11] = [
            Op::Plus,
            Op::Minus,
            Op::Star,
            Op::Slash,
            Op::Percent,
            Op::Equal,
            Op::NotEqual,
            Op::LessEqual,
            Op::GreaterEqual,
            Op::And,
            Op::Or,
        ];
        let mut waiting: HashMap<(Option<usize>, usize), usize> = HashMap::default();
        let mut assigned: HashSet<(Option<usize>, usize)> = HashSet::default();
        for i in 0..self.tokens.len() {
            let place = (self.tokens.parent(i), self.tokens.head(i));
            let last = i.wrapping_sub(1);
            if self.tokens.is(i, Op::Assign) && !self.is_any_word(last, &[Symbol::OPERATOR]) {
                assigned.insert(place);
            } else if self.is_any(i, &OPERATORS)
                && (self.tokens.is_name(last) || self.tokens.is_number(last))
                && assigned.contains(&place)
                && !self.tokens.is_word(place.1, Symbol::USING)
            {
                self.terms.insert(i);
            } else if self.tokens.is(i, Op::Question) {
                *waiting.entry(place).or_default() += 1;
            } else if self.tokens.is(i, Op::Colon) {
                if let Some(count) = waiting.get_mut(&place).filter(|count| **count > 0) {
                    *count -= 1;
                    self.choices.insert(i);
                }
            }
        }
    }

    fn is_member_pointer(&self, class: usize) -> bool {
        let mut k = class;
        while self.tokens.is_name(k) && self.tokens.is(k + 1, Op::Scope) {
            if self.tokens.is(k + 2, Op::Star) {
                return true;
            }
            k += 2;
        }
        false
    }

    fn shown(&self, i: usize) -> &'u str {
        let text = self.tokens.text(self.unit, i);
        if !self.tokens.is_literal(i) {
            return text;
        }
        let line = text.split('\n').next().unwrap_or(text);
        line.char_indices().nth(SHOWN_MAX).map_or(line, |(end, _)| &line[..end])
    }

    fn operands(&mut self) {
        let mut done: HashSet<(bool, usize)> = HashSet::default();
        for i in 0..self.tokens.len().saturating_sub(1) {
            let Some(kind) = self.second(i + 1) else { continue };
            let place = self.place(i + 1);
            let is_refused =
                self.refused_after(i, &place).contains(&kind) || self.after_element(i, &place).contains(&kind);
            if !is_refused || self.is_member_pointer(i + 1) || self.starts_arm(i + 1) {
                continue;
            }
            let bracket = place.up.filter(|&up| !self.tokens.is(up, Op::OpenBrace));
            if !done.insert(bracket.map_or((false, self.tokens.head(i)), |up| (true, up))) {
                continue;
            }
            if place.is_flat || place.is_loop {
                let asks = self.tokens.word(i).is_some()
                    && self.tokens.is(self.tokens.path_start(i).wrapping_sub(1), Op::Question);
                let wanted = if asks { ':' } else { ';' };
                self.tell("stmt", i + 1, format!("expected {wanted} got {}", self.described(i + 1)));
                continue;
            }
            let closer = match place.up.and_then(|up| self.tokens.op(up)) {
                Some(Op::OpenParen) => ')',
                Some(Op::OpenBracket) => ']',
                _ => '}',
            };
            self.separator(i + 1, closer);
        }
    }

    fn separator(&mut self, i: usize, closer: char) {
        let message = format!("expected `,` or `{closer}` before `{}`", self.shown(i));
        self.tell("separator", i, message);
    }

    fn template_arguments(&mut self) {
        let mut open = None;
        for i in 0..self.tokens.len() {
            match self.tokens.op(i) {
                Some(Op::Less) => open = Some(i),
                Some(Op::Comma) if self.is_any(i + 1, &[Op::Comma, Op::Greater]) => {}
                Some(Op::Semicolon | Op::OpenBrace | Op::CloseBrace | Op::OpenParen | Op::CloseParen) => {
                    open = None;
                    continue;
                }
                _ => continue,
            }
            let empty = !self.tokens.is(i, Op::Less) || self.tokens.is(i + 1, Op::Comma);
            let of_std = open.is_some_and(|open| {
                self.tokens.is(open.wrapping_sub(2), Op::Scope)
                    && self.tokens.is_word(open.wrapping_sub(3), Symbol::STD)
            });
            if empty && of_std {
                let next = self.tokens.text(self.unit, i + 1);
                self.tell("separator", i + 1, format!("empty template argument before `{next}`"));
            }
        }
    }

    fn square_list(&mut self, open: usize, in_call: bool) {
        let tokens = self.tokens;
        let before = open - 1;
        let starts = tokens.is(before, Op::Assign) && !tokens.is_word(before.wrapping_sub(1), Symbol::OPERATOR)
            || tokens.is_word(before, Symbol::RETURN)
            || in_call && self.is_any(before, &[Op::OpenParen, Op::Comma]);
        let Some(close) = tokens.partner(open).filter(|_| starts) else { return };
        let is_value = tokens.is_number(open + 1) || tokens.is_literal(open + 1);
        if is_value
            || self.is_any(close + 1, &[Op::Semicolon, Op::Comma, Op::CloseParen])
                && !tokens.is(open + 1, Op::OpenBracket)
        {
            self.tell("stmt", open, "`[` starts a lambda here; a list of values is written in `{ }`");
        }
    }

    fn starts_capture(&self, k: usize) -> bool {
        let first = |k: usize| self.is_any(k.wrapping_sub(1), &[Op::OpenBracket, Op::Comma]);
        first(k) || self.tokens.is(k.wrapping_sub(1), Op::Amp) && first(k.wrapping_sub(1))
    }

    fn lists(&mut self) {
        let tokens = self.tokens;
        const TYPES: [Symbol; 2] = [Symbol::TYPENAME, Symbol::CLASS];
        for i in 1..tokens.len() {
            if self.is_any_word(i, &TYPES)
                && tokens.is_name(i - 1)
                && self.is_any_word(i.wrapping_sub(2), &TYPES)
                && self.is_any(i.wrapping_sub(3), &[Op::Less, Op::Comma])
            {
                self.separator(i, '>');
            }
            if !tokens.is(i, Op::OpenBracket) {
                continue;
            }
            let in_call = tokens.parent(i).is_some_and(|up| tokens.is_certain_call(up));
            self.square_list(i, in_call);
            if in_call
                && tokens.is_number(i - 1)
                && tokens.is(i + 1, Op::CloseBracket)
                && tokens.is(i + 2, Op::OpenParen)
            {
                self.separator(i, ')');
            }
            let is_argument = in_call && tokens.is(i - 1, Op::Comma);
            if !is_argument && !tokens.is(i - 1, Op::Assign) {
                continue;
            }
            let after = |close: &usize| self.is_any(close + 1, &[Op::OpenParen, Op::OpenBrace]);
            let Some(close) = tokens.partner(i).filter(after) else { continue };
            let second = (i + 1..close).find(|&k| {
                let next = tokens.is_name(k + 1) || !is_argument && tokens.is(k + 1, Op::Amp) && tokens.is_name(k + 2);
                let next = next && !(is_argument && tokens.is(k - 1, Op::Amp));
                next && tokens.is_name(k) && tokens.parent(k) == Some(i) && self.starts_capture(k)
            });
            if let Some(k) = second {
                self.separator(k + 1, ']');
            }
        }
    }
}

pub fn rule_adjacent(unit: &Unit, _state: &State) -> Vec<Finding> {
    let mut reader = Reader::new(unit);
    reader.find_choices();
    reader.operands();
    reader.template_arguments();
    reader.lists();
    reader.found
}

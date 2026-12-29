use std::cell::OnceCell;

use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{Finding, HashSet, State, Unit};
use crate::flow::{dead_code, DeadCode};
use crate::model::words::{Op, Symbol};
use crate::names::in_unread_default;

const ONE: &[&str] = &["deque", "list", "optional", "queue", "set", "shared_ptr", "stack", "unordered_set", "vector"];
const TWO: &[&str] = &["array", "map", "pair", "unordered_map"];
const ANY: &[&str] = &["unique_ptr", "variant"];
const EMPTY_GLOBALS: &[&str] = &["map", "pair", "vector"];
const GLOBALS: &[&str] =
    &["array", "deque", "map", "optional", "pair", "set", "shared_ptr", "unordered_map", "variant", "vector"];
const INITIALIZED: &[(&str, &[Op])] = &[
    ("array", &[Op::Assign, Op::OpenBrace]),
    ("deque", &[Op::Assign]),
    ("list", &[Op::Assign]),
    ("map", &[Op::Assign]),
    ("optional", &[Op::Assign, Op::OpenBrace, Op::OpenParen]),
    ("pair", &[Op::Assign, Op::OpenBrace, Op::OpenParen]),
    ("set", &[Op::Assign]),
    ("shared_ptr", &[Op::Assign]),
    ("unique_ptr", &[Op::Assign]),
    ("variant", &[Op::Assign]),
    ("vector", &[Op::Assign, Op::OpenBrace, Op::OpenParen]),
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Own {
    Plain,
    Template { least: usize, most: Option<usize> },
    Unsure,
}

struct Check<'u> {
    unit: &'u Unit,
    state: &'u State,
    tokens: &'u TokenIndex,
    dead: &'u DeadCode,
    derived: OnceCell<HashSet<Symbol>>,
    out: Vec<Finding>,
}

pub fn rule_template_args(unit: &Unit, state: &State) -> Vec<Finding> {
    let tokens = TokenIndex::of(unit);
    let dead = dead_code(unit, state);
    let mut check = Check { unit, state, tokens, dead, derived: OnceCell::new(), out: Vec::new() };
    let own = own_types(tokens, Facts::of(unit));
    for i in 0..tokens.len() {
        let Some(name) = tokens.name(i) else { continue };
        if tokens.is(i.wrapping_sub(1), Op::Scope) {
            if tokens.is_word(i.wrapping_sub(2), Symbol::STD) && tokens.path_start(i) == i - 2 {
                check.library(i);
            }
        } else if let Some(own) = own.get(name.0 as usize).copied().flatten() {
            check.own(i, own);
        }
    }
    check.out
}

fn derived_types(tokens: &TokenIndex) -> HashSet<Symbol> {
    let heads = tokens.blocks().filter(|&(_, block)| block == Block::Type).map(|(brace, _)| tokens.head(brace)..brace);
    let is_class = |k: &usize| tokens.is_any_word(*k, &[Symbol::STRUCT, Symbol::CLASS]);
    let named = |mut head: std::ops::Range<usize>| {
        let class = head.clone().rev().find(is_class)?;
        head.start = class;
        head.any(|k| tokens.is(k, Op::Colon)).then(|| tokens.name(class + 1)).flatten()
    };
    heads.filter_map(named).collect()
}

fn own_types(tokens: &TokenIndex, facts: &Facts) -> Vec<Option<Own>> {
    let mut out: Vec<Option<Own>> = Vec::new();
    let mut add = |name: Symbol, own: Own| {
        let place = name.0 as usize;
        if place >= out.len() {
            out.resize(place + 1, None);
        }
        let known = *out[place].get_or_insert(own);
        if known != own {
            out[place] = Some(Own::Unsure);
        }
    };
    for i in 0..tokens.len() {
        match tokens.word(i) {
            Some(Symbol::STRUCT | Symbol::CLASS) => {
                let Some(name) = tokens.name(i + 1) else { continue };
                let uses = tokens.is_name(i + 2) || [Op::Star, Op::Amp].iter().any(|&op| tokens.is(i + 2, op));
                if !uses {
                    let own = if facts.is_value(name) { Own::Unsure } else { own_type(tokens, i) };
                    add(name, own);
                }
            }
            Some(Symbol::UNION) if tokens.is(i + 2, Op::OpenBrace) && tokens.is_name(i + 1) && tokens.head(i) == i => {
                if let Some(name) = tokens.name(i + 1) {
                    add(name, if facts.is_value(name) { Own::Unsure } else { Own::Plain });
                }
            }
            Some(Symbol::INTERFACE) if tokens.is(i + 2, Op::OpenBrace) && tokens.head(i) == i => {
                const AFTER_VALUE: [Op; 4] = [Op::Assign, Op::Semicolon, Op::Comma, Op::CloseParen];
                let Some(name) = tokens.name(i + 1) else { continue };
                let is_value = |k| tokens.name(k) == Some(name) && AFTER_VALUE.iter().any(|&op| tokens.is(k + 1, op));
                add(name, if (0..tokens.len()).any(is_value) { Own::Unsure } else { Own::Plain });
            }
            Some(
                Symbol::USING | Symbol::ENUM | Symbol::UNION | Symbol::INTERFACE | Symbol::TYPENAME | Symbol::CONCEPT,
            ) => {
                if let Some(name) = tokens.name(i + 1) {
                    add(name, Own::Unsure);
                }
            }
            Some(name) if tokens.is(i + 1, Op::OpenParen) => {
                let guides = tokens.partner(i + 1).is_some_and(|close| tokens.is(close + 1, Op::Arrow));
                if guides {
                    add(name, Own::Unsure);
                }
            }
            _ => {}
        }
    }
    out
}

fn own_type(tokens: &TokenIndex, i: usize) -> Own {
    let defines = [Op::OpenBrace, Op::Colon, Op::Semicolon].iter().any(|&op| tokens.is(i + 2, op))
        || tokens.is_word(i + 2, Symbol::FINAL);
    let inside = [Op::Less, Op::Comma].iter().any(|&op| tokens.is(i.wrapping_sub(1), op));
    if !defines || inside || tokens.is_word(i.wrapping_sub(1), Symbol::ENUM) {
        return Own::Unsure;
    }
    if !tokens.is_word(tokens.head(i), Symbol::TEMPLATE) {
        // `template<typename T> requires requires(T a) { a.x; } struct S`, `template<int32 N = int32{ 3 }> struct S`
        let behind = tokens.is(i.wrapping_sub(1), Op::CloseBrace).then(|| tokens.partner(i - 1)).flatten();
        let is_constrained = behind.is_some_and(|open| tokens.is_word(tokens.head(open), Symbol::TEMPLATE));
        return if is_constrained || tokens.word(tokens.head(i)).is_none() { Own::Unsure } else { Own::Plain };
    }
    let (open, close) = (tokens.head(i) + 1, i - 1);
    if !tokens.is(open, Op::Less) || !tokens.is(close, Op::Greater) {
        return Own::Unsure;
    }
    let (mut count, mut given, mut pack, mut depth) = (1, 0, false, 0);
    let mut k = open + 1;
    while k < close {
        match tokens.op(k) {
            Some(Op::Less) => depth += 1,
            Some(Op::Greater) if depth == 0 => return Own::Unsure,
            Some(Op::Greater) => depth -= 1,
            Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => k = tokens.partner(k).unwrap_or(close),
            Some(Op::Comma) if depth == 0 => count += 1,
            Some(Op::Assign) if depth == 0 => given += 1,
            Some(Op::Ellipsis) => pack = true,
            _ => {}
        }
        k += 1;
    }
    if depth != 0 {
        return Own::Unsure;
    }
    if given > 0 && tokens.is(i + 2, Op::Semicolon) {
        return Own::Unsure;
    }
    Own::Template { least: if pack { 0 } else { count - given }, most: (!pack).then_some(count) }
}

impl Check<'_> {
    fn library(&mut self, i: usize) {
        let text = self.tokens.text(self.unit, i);
        let count = if TWO.contains(&text) || text == "is_same_v" {
            Some(2)
        } else if ONE.contains(&text) {
            Some(1)
        } else if ANY.contains(&text) {
            None
        } else {
            return;
        };
        let open = i + 1;
        if !self.tokens.is(open, Op::Less) {
            let first = i - 2 - usize::from(self.tokens.is_word(i.wrapping_sub(3), Symbol::STATIC));
            let placed = self.is_local(i) || self.is_field(i) || self.is_global(i) && GLOBALS.contains(&text);
            if self.is_bare(first, i) && placed {
                self.report(i, format!("class template `std::{text}` needs its template arguments"));
            }
            return;
        }
        let Some(close) = self.tokens.angle(open) else {
            if self.is_unclosed(open) {
                self.tell(open, format!("expected `>` to close the template arguments of `std::{text}`"));
            }
            return;
        };
        match self.arguments(open, close) {
            Some(0) if text != "is_same_v" && self.lacks_all(text, close) => {
                self.report(open, format!("class template `std::{text}` needs its template arguments"));
            }
            Some(given) if given > 0 && count.is_some_and(|count| count != given) => {
                let count = count.unwrap_or(0);
                self.report_count(
                    open,
                    format!("template `std::{text}` takes {count} template argument(s), got {given}"),
                );
            }
            _ => {}
        }
    }

    fn is_inside_of(&self, i: usize) -> bool {
        let (tokens, name) = (self.tokens, self.tokens.name(i));
        let mut up = tokens.parent(i);
        while let Some(open) = up {
            // A class also has the bare name of a template its base comes from, however far above.
            let is_derived = |k: usize| {
                let derived = self.derived.get_or_init(|| derived_types(tokens));
                tokens.name(k).is_some_and(|name| derived.contains(&name))
            };
            let is_owner = |&k: &usize| {
                let end = tokens.angle(k + 1).filter(|_| tokens.is(k + 1, Op::Less)).unwrap_or(k);
                (tokens.name(k) == name || is_derived(k))
                    && (tokens.is(end + 1, Op::Scope)
                        || tokens.is_word(k.wrapping_sub(1), Symbol::STRUCT)
                        || tokens.is_word(k.wrapping_sub(1), Symbol::CLASS))
            };
            if tokens.is(open, Op::OpenBrace) && (tokens.head(open)..open).any(|k| is_owner(&k)) {
                return true;
            }
            up = tokens.parent(open);
        }
        false
    }

    fn own(&mut self, i: usize, own: Own) {
        const BEFORE: [Op; 3] = [Op::Dot, Op::Arrow, Op::Tilde];
        const WORDS: [Symbol; 5] = [Symbol::STRUCT, Symbol::CLASS, Symbol::ENUM, Symbol::UNION, Symbol::FRIEND];
        let (tokens, before, open) = (self.tokens, i.wrapping_sub(1), i + 1);
        let named = tokens.word(before).is_some_and(|word| WORDS.contains(&word));
        if own == Own::Unsure || named || tokens.op(before).is_some_and(|op| BEFORE.contains(&op)) {
            return;
        }
        let name = tokens.text(self.unit, i);
        if !tokens.is(open, Op::Less) {
            let placed = self.is_local(i) || self.is_field(i) || self.is_global(i);
            if matches!(own, Own::Template { least: 1.., .. })
                && !self.is_inside_of(i)
                && (self.is_bare(i, i) && placed || self.is_base(open) && tokens.is(open, Op::OpenBrace))
            {
                self.report_count(i, format!("class template `{name}` needs its template arguments"));
            }
            return;
        }
        let Some(close) = tokens.angle(open) else { return };
        let Own::Template { least, most } = own else {
            if self.names_a_type(i, close) && !in_unread_default(self.unit, self.state, tokens.at(i)) {
                self.report(open, format!("`{name}` is not a template"));
            }
            return;
        };
        match self.arguments(open, close) {
            Some(0) if least > 0 && self.lacks_own(i, close) => {
                self.report(open, format!("class template `{name}` needs its template arguments"));
            }
            Some(given) if given > 0 && self.is_wrong(given, least, most, i, close) => {
                let most = most.unwrap_or(0);
                let wanted = if least == most { most.to_string() } else { format!("{least} to {most}") };
                let message = format!("template `{name}` takes {wanted} template argument(s), got {given}");
                if least == most {
                    self.report_count(open, message);
                } else {
                    self.report(open, message);
                }
            }
            _ => {}
        }
    }

    fn arguments(&self, open: usize, close: usize) -> Option<usize> {
        let tokens = self.tokens;
        let (mut count, mut k) = (usize::from(close > open + 1), open + 1);
        while k < close {
            k = match tokens.op(k) {
                Some(Op::Less) => tokens.angle(k)?,
                Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => tokens.partner(k)?,
                Some(Op::Ellipsis) => return None,
                Some(Op::Comma) => {
                    count += 1;
                    k
                }
                _ => k,
            } + 1;
        }
        Some(count)
    }

    fn declares(&self, last: usize) -> bool {
        self.tokens.is_name(last + 1) && self.tokens.is(last + 2, Op::Semicolon)
    }

    fn is_bare(&self, first: usize, last: usize) -> bool {
        self.declares(last) && self.tokens.head(first) == first
    }

    fn is_local(&self, i: usize) -> bool {
        let up = self.tokens.parent(i).and_then(|up| self.tokens.block(up));
        up.is_some_and(|block| matches!(block, Block::Function | Block::Control | Block::Lambda | Block::Block))
    }

    fn is_field(&self, i: usize) -> bool {
        self.tokens.parent(i).is_some_and(|up| self.tokens.block(up) == Some(Block::Type))
    }

    fn is_global(&self, i: usize) -> bool {
        self.tokens.parent(i).is_none() && self.tokens.context(i) == Block::File
    }

    fn lacks_all(&self, text: &str, close: usize) -> bool {
        let initialized = || {
            let op = self.tokens.op(close + 2).filter(|_| self.tokens.is_name(close + 1));
            op.is_some_and(|op| INITIALIZED.iter().any(|&(name, ops)| name == text && ops.contains(&op)))
        };
        self.is_local(close) && (self.declares(close) || initialized())
            || self.declares(close) && (self.is_field(close) || self.is_global(close) && EMPTY_GLOBALS.contains(&text))
            || self.lacks_element(text, close)
    }

    fn lacks_element(&self, text: &str, close: usize) -> bool {
        let tokens = self.tokens;
        let first = close - 4;
        let (is_vector, is_map) = (text == "vector", text == "map");
        let is_nested = [Op::Less, Op::Comma].iter().any(|&op| tokens.is(first.wrapping_sub(1), op))
            && tokens.is(close + 1, Op::Greater)
            && tokens.angle(close + 1).is_some_and(|open| {
                tokens.path_start(open - 1) + 2 == open - 1 && tokens.is_word(open.wrapping_sub(3), Symbol::STD)
            });
        let is_global = self.is_global(close)
            && tokens.is_name(close + 1)
            && tokens.is(close + 2, Op::Assign)
            && tokens.is(close + 3, Op::OpenBrace);
        (is_vector || text == "set") && is_nested
            || (is_vector || is_map) && (is_global || self.returns(first, close) || self.is_value(first, close))
            || is_vector && self.is_base(close - 1) && tokens.is(close + 1, Op::OpenBrace)
    }

    fn returns(&self, first: usize, close: usize) -> bool {
        let tokens = self.tokens;
        self.is_global(close)
            && tokens.head(first) == first
            && tokens.is_name(close + 1)
            && tokens.is(close + 2, Op::OpenParen)
            && tokens.partner(close + 2).is_some_and(|end| tokens.is(end + 1, Op::OpenBrace))
    }

    fn is_value(&self, first: usize, close: usize) -> bool {
        let tokens = self.tokens;
        self.is_local(close)
            && tokens.is(first.wrapping_sub(1), Op::Assign)
            && tokens.is(close + 1, Op::OpenParen)
            && tokens.is(close + 2, Op::CloseParen)
    }

    fn is_own_place(&self, i: usize, close: usize) -> bool {
        let is_base = self.is_base(i + 1) && self.tokens.is(close + 1, Op::OpenBrace);
        is_base || self.returns(i, close) || self.is_value(i, close)
    }

    fn lacks_own(&self, i: usize, close: usize) -> bool {
        let initialized = [Op::OpenBrace, Op::Assign].iter().any(|&op| self.tokens.is(close + 2, op));
        self.declares(close) && (self.is_local(close) || self.is_field(close) || self.is_global(close))
            || self.is_local(close) && self.tokens.is_name(close + 1) && initialized
            || self.is_own_place(i, close)
    }

    fn is_wrong(&self, given: usize, least: usize, most: Option<usize>, i: usize, close: usize) -> bool {
        let tokens = self.tokens;
        let after = |k: usize, ops: &[Op]| tokens.op(k).is_some_and(|op| ops.contains(&op));
        let is_type = || {
            let name = close + 1 + usize::from(tokens.is(close + 1, Op::Amp));
            let is_alias = tokens.is(close + 1, Op::Semicolon) && tokens.is_word(i.wrapping_sub(3), Symbol::USING);
            let is_local = self.is_local(close) && after(close + 2, &[Op::Semicolon, Op::OpenBrace, Op::Assign]);
            let is_placed = (self.is_field(close) || self.is_global(close)) && tokens.is(close + 2, Op::Semicolon);
            is_alias
                || tokens.is_name(close + 1) && (is_local || is_placed)
                || tokens.is_name(name) && self.is_parameter(i) && after(name + 1, &[Op::CloseParen, Op::Comma])
                || self.is_element(i, close)
                || self.is_own_place(i, close)
                || self.is_measured(i, close)
        };
        most.is_some_and(|most| given > most) || given < least && is_type()
    }

    fn is_parameter(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let is_const = tokens.is_word(i.wrapping_sub(1), Symbol::CONST);
        let first =
            [Op::OpenParen, Op::Comma].iter().any(|&op| tokens.is(i.wrapping_sub(1 + usize::from(is_const)), op));
        first && tokens.parent(i).is_some_and(|up| tokens.is(up, Op::OpenParen) && self.is_global(up))
    }

    fn is_measured(&self, i: usize, close: usize) -> bool {
        self.tokens.is(close + 1, Op::CloseParen) && self.tokens.is_word(i.wrapping_sub(2), Symbol::SIZEOF)
    }

    fn is_element(&self, i: usize, close: usize) -> bool {
        let tokens = self.tokens;
        let open = i.wrapping_sub(1);
        self.is_local(i)
            && tokens.is(open, Op::Less)
            && tokens.angle(open) == Some(close + 1)
            && tokens.is_word(open.wrapping_sub(3), Symbol::STD)
    }

    fn is_base(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let first = tokens.path_start(i.wrapping_sub(1));
        let head = tokens.head(i);
        tokens.is(first.wrapping_sub(1), Op::Colon)
            && first == head + 3
            && [Symbol::STRUCT, Symbol::CLASS].iter().any(|&word| tokens.is_word(head, word))
    }

    fn names_a_type(&self, i: usize, close: usize) -> bool {
        const AFTER_TYPE: [Op; 4] = [Op::Star, Op::Greater, Op::Semicolon, Op::OpenBrace];
        const AFTER_NAME: [Op; 3] = [Op::Semicolon, Op::OpenBrace, Op::CloseParen];
        const LOCAL: [Op; 2] = [Op::Assign, Op::OpenParen];
        let tokens = self.tokens;
        let by_reference = tokens.is(close + 1, Op::Amp) && tokens.is_name(close + 2) && self.is_parameter(i);
        let starts = || self.is_local(i) && tokens.head(i) == i;
        let after = |i: usize, ops: &[Op]| self.tokens.op(i).is_some_and(|op| ops.contains(&op));
        let is_value = self.tokens.is(i.wrapping_sub(1), Op::Assign);
        after(close + 1, &AFTER_TYPE) && (is_value || !self.tokens.is(close + 1, Op::OpenBrace))
            || self.is_measured(i, close)
            || by_reference
            || tokens.is_name(close + 1) && (self.returns(i, close) || after(close + 2, &LOCAL) && starts())
            || tokens.is_name(close + 1)
                && after(close + 2, &AFTER_NAME)
                && (tokens.parent(i).is_some_and(|up| tokens.is(up, Op::OpenParen))
                    || self.is_local(i)
                    || self.is_field(i)
                    || self.is_global(i) && tokens.is(close + 2, Op::Semicolon))
    }

    fn is_unclosed(&self, open: usize) -> bool {
        let tokens = self.tokens;
        let (mut depth, mut closed, mut simple) = (0i64, false, true);
        let has_braces =
            |k: usize| tokens.is(k, Op::OpenBrace) && tokens.has_class(k.wrapping_sub(1), WordClass::BUILTIN);
        for k in open..tokens.len() {
            if has_braces(k) {
                return false;
            }
            match tokens.op(k) {
                Some(Op::Less) => depth += 1,
                Some(Op::Greater) => {
                    depth -= 1;
                    closed = true;
                }
                Some(Op::GreaterEqual | Op::ShiftRightAssign) => return false,
                Some(Op::Semicolon) => return !closed || depth > 0 && simple,
                Some(Op::OpenBrace) => return !closed,
                Some(Op::CloseParen) if tokens.partner(k).is_none_or(|start| start < open) => return !closed,
                Some(Op::CloseBrace) => return false,
                Some(Op::Scope | Op::Comma | Op::Star | Op::Amp) => {}
                Some(_) => simple = false,
                None => simple &= tokens.word(k).is_some() || tokens.is_number(k),
            }
        }
        false
    }

    fn is_checked(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let at = tokens.at(i);
        let is_live = !self.dead.is_uninstantiated(at) && self.dead.looks_up_names(at);
        if !is_live {
            return false;
        }
        let up = tokens.parent(i);
        let in_sizeof = up.is_some_and(|up| up > 0 && tokens.is_word(up - 1, Symbol::SIZEOF));
        let in_used_class = || self.is_field(i) && !self.dead.in_unused_class_template(at);
        if !self.dead.checks_types(at) && !(in_sizeof && !self.dead.is_generic(at)) && !in_used_class() {
            return false;
        }
        let mut first = i;
        while let Some(up) = tokens.parent(first).filter(|&up| !tokens.is(up, Op::OpenBrace)) {
            let end = tokens.partner(up).unwrap_or(up);
            if (up..end).any(|k| tokens.is_word(k, Symbol::AUTO)) {
                return false;
            }
            first = up;
        }
        const HEADS: [Symbol; 3] = [Symbol::TEMPLATE, Symbol::STRUCT, Symbol::CLASS];
        self.is_base(i)
            || self.is_base(i + 1)
            || !tokens.word(tokens.head(first)).is_some_and(|word| HEADS.contains(&word))
    }

    fn report_count(&mut self, i: usize, message: String) {
        let before = self.out.len();
        self.report(i, message);
        if let Some(finding) = self.out.get_mut(before) {
            finding.local = Some(crate::base::LocalCheck::AccessorCount);
        }
    }

    fn report(&mut self, i: usize, message: String) {
        if self.is_checked(i) {
            self.tell(i, message);
        }
    }

    fn tell(&mut self, i: usize, message: String) {
        let (file, line) = self.unit.at(self.tokens.line(self.unit, i));
        self.out.push(Finding::new("separator", file, line, message).with_offsets(vec![self.tokens.at(i)]));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<String> {
        let unit = Unit::new(text, "x.em").unwrap();
        rule_template_args(&unit, &State::default()).into_iter().map(|one| one.message).collect()
    }

    #[test]
    fn wrong_lists() {
        for (text, message) in [
            ("std::vector<int32, int32> v = { 1 };", "template `std::vector` takes 1 template argument(s), got 2"),
            ("std::array<std::pair<int32, bool>> v;", "template `std::array` takes 2 template argument(s), got 1"),
            ("void f() { std::pair<int32> v(1, 2); }", "template `std::pair` takes 2 template argument(s), got 1"),
            ("void f() { std::map v; }", "class template `std::map` needs its template arguments"),
            ("void f() { std::optional<> v = 1; }", "class template `std::optional` needs its template arguments"),
            ("std::vector v;", "class template `std::vector` needs its template arguments"),
            ("struct S { std::stack<> v; };", "class template `std::stack` needs its template arguments"),
            ("void f() { std::set<> v = { 1 }; }", "class template `std::set` needs its template arguments"),
            ("std::set v;", "class template `std::set` needs its template arguments"),
            ("std::shared_ptr v;", "class template `std::shared_ptr` needs its template arguments"),
            ("std::map<> v = { };", "class template `std::map` needs its template arguments"),
            ("std::map<> f() { return {}; }", "class template `std::map` needs its template arguments"),
            ("void f() { auto v = std::map<>(); }", "class template `std::map` needs its template arguments"),
            ("void f() { std::map<int32, std::set<>> v; }", "class template `std::set` needs its template arguments"),
            ("struct D : std::vector<> { };", "class template `std::vector` needs its template arguments"),
            ("struct D : std::map<int32> { };", "template `std::map` takes 2 template argument(s), got 1"),
            ("template<typename T> struct S { }; struct D : S<> { };", "class template `S` needs its template arguments"),
            ("template<typename T> struct S { }; struct D : S { };", "class template `S` needs its template arguments"),
            ("template<typename T> struct S { }; S<> f() { return {}; }", "class template `S` needs its template arguments"),
            ("template<typename T> struct S { }; void f() { auto s = S<>(); }", "class template `S` needs its template arguments"),
            ("template<typename T, typename U> struct S { }; struct D : S<int32> { };", "template `S` takes 2 template argument(s), got 1"),
            ("template<typename T, typename U> struct S { }; S<int32> f() { return {}; }", "template `S` takes 2 template argument(s), got 1"),
            ("template<typename T, typename U> struct S { }; void f() { auto s = S<int32>(); }", "template `S` takes 2 template argument(s), got 1"),
            ("template<typename T, typename U> struct S { }; void f() { int64 n = sizeof(S<int32>); }", "template `S` takes 2 template argument(s), got 1"),
            ("template<typename T> struct S { }; template<typename T> struct D { S<> s; }; void f() { D<int32> d; }", "class template `S` needs its template arguments"),
            ("template<typename T> struct S { }; template<typename T> struct D { S<T, T> s; }; void f() { D<int32> d; }", "template `S` takes 1 template argument(s), got 2"),
            ("interface S { void m(); }; void f() { S<int32>* s = nullptr; }", "`S` is not a template"),
            ("interface S { void m(); }; void f(S<int32>* s) { }", "`S` is not a template"),
            (
                "void f() { std::map<int32, std::vector<>> v; }",
                "class template `std::vector` needs its template arguments",
            ),
            ("std::vector<> f() { return {}; }", "class template `std::vector` needs its template arguments"),
            ("struct S : std::vector<int32, int32> { };", "template `std::vector` takes 1 template argument(s), got 2"),
            ("template<typename T> struct S { }; S s;", "class template `S` needs its template arguments"),
            (
                "template<typename T, typename U> struct S { }; using a_t = S<int32>;",
                "template `S` takes 2 template argument(s), got 1",
            ),
            (
                "template<typename T, typename U> struct S { }; void f(const S<int32>& s) { }",
                "template `S` takes 2 template argument(s), got 1",
            ),
            (
                "template<typename T, typename U> struct S { }; void f() { std::vector<S<int32>> v; }",
                "template `S` takes 2 template argument(s), got 1",
            ),
            ("struct S { }; S<int32> f() { return S(); }", "`S` is not a template"),
            ("struct S { }; void f(const S<int32>& s) { }", "`S` is not a template"),
            ("struct S { }; int64 n = sizeof(S<int32>);", "`S` is not a template"),
            ("union S { int32 a; }; void f() { S<int32> s; }", "`S` is not a template"),
            ("struct S { }; void f(S<int32> s) { }", "`S` is not a template"),
            ("struct S { }; void f() { std::vector<S<int32>> v; }", "`S` is not a template"),
            (
                "template<typename T> void f(T t) { std::map<int32> m; } void g() { f(1); }",
                "template `std::map` takes 2 template argument(s), got 1",
            ),
            ("int64 n = sizeof(std::map<int32>);", "template `std::map` takes 2 template argument(s), got 1"),
            (
                "template<typename T> struct S; template<typename T> struct S { }; S<int32, 1> s;",
                "template `S` takes 1 template argument(s), got 2",
            ),
            ("void f(std::vector<int32 v);", "expected `>` to close the template arguments of `std::vector`"),
            (
                "template<typename T, int32 N = (1 > 0)> struct S { }; S<int32, 1, 2> s;",
                "template `S` takes 1 to 2 template argument(s), got 3",
            ),
        ] {
            assert_eq!(found(text), [message], "{text}");
        }
    }

    #[test]
    fn possible_lists() {
        for text in [
            "std::array<int32, N + 1> v; std::map<int32, f_t(int32, int32)> m; std::tuple<> t;",
            "using a_t = std::vector<>; void f(const std::vector<>& v) { } void g() { std::tuple v; }",
            "enum e_t { A }; void f() { e_t<int32> e; }",
            "template<typename T> struct S { }; S() -> S<int32>; S s;",
            "template<typename T> struct S { }; template<typename T> struct S<T*> { }; S<int32, 1> s;",
            "template<typename... T> struct S { }; S<> s; S t;",
            "template<typename T> struct S { S* next; std::map<T> m; }; template<typename T> void f(std::map<T> m);",
            "struct S { int32 a; }; void f(int32 S, int32 b, int32 c) { g(S < b, c > (1)); }",
            "void f(auto a, std::map<int32> b) { }",
            "template<typename T> struct S { }; template<typename T> struct D { S<T, T> s; };",
            "struct S { }; struct D : S<int32> { }; void f() { auto s = S<int32>(); }",
            "template<typename T> struct S { }; using a_t = S<>; void f(const S<>& s) { }",
            "template<typename T> struct S { void f() { std::map<int32> m; } };",
            "std::tuple v; std::tuple<> w; std::set<> s; namespace n { std::vector v; }",
        ] {
            assert_eq!(found(text), [""; 0], "{text}");
        }
    }
}

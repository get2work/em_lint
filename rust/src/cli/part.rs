use std::cell::OnceCell;

use super::places::{names_in, Places};
use crate::base::tokens::{Block, Facts, TokenIndex};
use crate::base::{Declared, Finding, HashMap, HashSet, State, Unit, IDENT};
use crate::model::words::{Op, Symbol};
use crate::names::declares;
use crate::pp::OpenBranches;

const SYNTAX_RULES: &[&str] = &["stmt", "separator", "balance"];
/// Their messages do not always name the class whose size or members they are about.
const WHOLE_TYPE_RULES: &[&str] = &["class", "constant"];
const ENUM_RULES: &[&str] = &["constant", "switch"];
const CONTROL: [Symbol; 5] = [Symbol::IF, Symbol::FOR, Symbol::WHILE, Symbol::SWITCH, Symbol::DO];

/// In a file without `main` every name that nothing explains may be a macro of the file that includes it.
struct Part<'u> {
    unit: &'u Unit,
    state: &'u State,
    places: Places<'u>,
    tokens: &'u TokenIndex,
    macros: Vec<usize>,
    /// `each(k, 3) stmt`: a loop, or a call without its `;`.
    calls: Vec<usize>,
    blocks: Vec<usize>,
    open: HashSet<&'u str>,
    holders: HashSet<&'u str>,
    enums: HashSet<&'u str>,
}

pub fn trust_the_including_file(unit: &Unit, state: &State, guessed: &mut [Finding], proven: &mut [Finding]) {
    let mut left: Vec<&mut Finding> = guessed.iter_mut().chain(proven).filter(|f| !f.advisory).collect();
    if left.is_empty() {
        return;
    }
    let part = Part::new(unit, state);
    let branches = state.cached(OpenBranches::default);
    for f in &mut left {
        f.advisory = part.depends_on_a_macro(f, branches);
    }
    if branches.lines.is_empty() && branches.skipped.is_empty() && branches.uses.is_empty() {
        return;
    }
    let is_open = |one: &Declared| branches.holds(unit.line_of(one.offset));
    let declared = state.file_scope.iter().filter(|(_, all)| all.iter().any(is_open));
    let mut declared: HashSet<&str> = declared.map(|(name, _)| name.as_str()).collect();
    declared.extend(branches.uses.iter().flat_map(|&row| part.declared_in(row)));
    for f in left.into_iter().filter(|f| !f.advisory) {
        f.advisory = part.is_in_branch(branches, &declared, f);
    }
}

fn is_upper(name: &str) -> bool {
    name.len() > 1 && name.bytes().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == b'_')
}

fn words(message: &str) -> impl Iterator<Item = &str> {
    let end = [" (declared at", " (first declared at"].iter().filter_map(|mark| message.find(mark)).min();
    IDENT.find_iter(&message[..end.unwrap_or(message.len())]).map(|word| word.as_str())
}

impl<'u> Part<'u> {
    fn new(unit: &'u Unit, state: &'u State) -> Part<'u> {
        let places = Places::new(unit);
        let tokens = places.tokens;
        let (open, holders, enums) = (HashSet::default(), HashSet::default(), HashSet::default());
        let (macros, calls, blocks) = (Vec::new(), Vec::new(), Vec::new());
        let mut part = Part { unit, state, places, tokens, macros, calls, blocks, open, holders, enums };
        part.read_macros();
        part.read_enums();
        part
    }

    fn text(&self, i: usize) -> &'u str {
        self.tokens.text(self.unit, i)
    }

    fn is_unexplained(&self, i: usize) -> bool {
        let (tokens, state, name) = (self.tokens, self.state, self.text(i));
        let is_call = tokens.is(i + 1, Op::OpenParen);
        tokens.is_name(i)
            && !matches!(tokens.op(i.wrapping_sub(1)), Some(Op::Scope | Op::Dot | Op::Arrow | Op::Tilde))
            && !tokens.is(i + 1, Op::Scope)
            && !state.file_scope.contains_key(name)
            && (is_call || !state.known.contains(name))
            && !state.macros.contains(name)
            && !state.api.contains(name)
    }

    /// `Thing v;` or `Thing* go();` with a type of the including file.
    fn is_type_of_a_declaration(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let mut k = i + 1;
        if tokens.is(k, Op::Less) {
            let Some(close) = tokens.angle(k) else { return false };
            k = close + 1;
        }
        while matches!(tokens.op(k), Some(Op::Star | Op::Amp | Op::And)) || tokens.is_word(k, Symbol::CONST) {
            k += 1;
        }
        const AFTER: [Op; 7] =
            [Op::Semicolon, Op::Assign, Op::Comma, Op::OpenParen, Op::OpenBrace, Op::OpenBracket, Op::Colon];
        let is_named = tokens.is_name(k) && tokens.op(tokens.path_end(k) + 1).is_some_and(|op| AFTER.contains(&op));
        is_named || tokens.is_word(k, Symbol::OPERATOR)
    }

    /// `each(k, 3)` with a `k` that does not exist can only be a macro that declares it.
    fn introduces_a_name(&self, open: usize, close: usize) -> bool {
        let ends = |k: usize| matches!(self.tokens.op(k), Some(Op::Comma | Op::OpenParen | Op::CloseParen));
        (open + 1..close).any(|k| ends(k - 1) && ends(k + 1) && self.is_unexplained(k))
    }

    fn read_macros(&mut self) {
        let (tokens, facts) = (self.tokens, Facts::of(self.unit));
        let mut open_blocks: HashSet<usize> = HashSet::default();
        let mut open_heads: HashSet<usize> = HashSet::default();
        let mut after_macro = None;
        let ends_a_type = |close: usize| {
            let block = tokens.partner(close).and_then(|open| tokens.block(open));
            matches!(block, Some(Block::Type | Block::Enum))
        };
        for i in 0..tokens.len() {
            if !self.is_unexplained(i) {
                continue;
            }
            let last = i.wrapping_sub(1);
            let is_access = tokens.is(last, Op::Colon)
                && tokens.is_any_word(i.wrapping_sub(2), &[Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED]);
            let starts = i == 0
                || is_access
                || after_macro == Some(i)
                || matches!(tokens.op(last), Some(Op::Semicolon | Op::OpenBrace))
                || tokens.is(last, Op::CloseBrace) && !(tokens.is(i + 1, Op::Semicolon) && ends_a_type(last));
            let block = tokens.context(i);
            let is_code = matches!(block, Block::Lambda | Block::Control | Block::Function | Block::Block);
            let starts = starts
                || is_code
                    && (tokens.is(last, Op::CloseParen) || tokens.is_any_word(last, &[Symbol::ELSE, Symbol::DO]));
            let close = tokens.partner(i + 1).filter(|_| tokens.is(i + 1, Op::OpenParen));
            let next = close.map_or(i + 1, |close| close + 1);
            let begins = tokens.word(next).is_some() || tokens.is_number(next);
            let is_macro = starts
                && match block {
                    Block::Type | Block::File | Block::Namespace => match close {
                        Some(_) => {
                            !tokens.holds_declarator(i + 1) && !tokens.name(i).is_some_and(|name| facts.is_type(name))
                        }
                        None => !self.is_type_of_a_declaration(i),
                    },
                    _ if is_code => match close {
                        _ if tokens.is(next, Op::OpenBrace) => true,
                        Some(_) if tokens.is_any_word(next, &CONTROL) => true,
                        Some(close) => begins && self.introduces_a_name(i + 1, close),
                        None => begins && !self.is_type_of_a_declaration(i),
                    },
                    _ => false,
                };
            if is_macro {
                after_macro = Some(next);
                if block == Block::Type {
                    open_blocks.extend(tokens.parent(i));
                } else if tokens.is(next, Op::OpenBrace) {
                    self.blocks.push(i);
                } else {
                    open_heads.insert(next);
                }
            } else if starts && is_code && close.is_some() && begins {
                self.calls.push(i);
            }
            if is_macro || is_upper(self.text(i)) {
                self.macros.push(i);
            }
        }
        self.read_classes(&open_blocks, &open_heads);
    }

    fn read_classes(&mut self, open_blocks: &HashSet<usize>, open_heads: &HashSet<usize>) {
        let tokens = self.tokens;
        const HEADS: [Symbol; 4] = [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::INTERFACE];
        let mut classes: Vec<(&str, usize, usize)> = Vec::new();
        for (brace, _) in tokens.blocks().filter(|&(_, block)| block == Block::Type) {
            let head = tokens.head(brace);
            let Some(word) = (head..brace).rev().find(|&k| tokens.is_any_word(k, &HEADS)) else { continue };
            let bases = (word..brace).find(|&k| tokens.is(k, Op::Colon)).unwrap_or(brace);
            let Some(name) = (word + 1..bases).find(|&k| tokens.is_name(k) && !self.is_attribute(k, bases)) else {
                continue;
            };
            let name = self.text(name);
            if open_blocks.contains(&brace) || (head..=word).any(|k| open_heads.contains(&k)) {
                self.open.insert(name);
            }
            classes.push((name, bases, brace));
        }
        loop {
            let count = self.open.len();
            for &(name, bases, brace) in &classes {
                if (bases..brace).any(|k| tokens.is_name(k) && self.open.contains(self.text(k))) {
                    self.open.insert(name);
                }
            }
            if self.open.len() == count {
                break;
            }
        }
        if self.open.is_empty() {
            return;
        }
        for (name, _, brace) in classes {
            let end = tokens.partner(brace).unwrap_or(brace);
            if (brace..end).any(|k| tokens.is_name(k) && self.open.contains(self.text(k))) {
                self.holders.insert(name);
            }
        }
    }

    /// `class API_EXPORT S {`
    fn is_attribute(&self, k: usize, end: usize) -> bool {
        (k + 1..end).any(|next| self.tokens.is_name(next)) && self.is_unexplained(k)
    }

    fn name_counts(&self) -> HashMap<&'u str, usize> {
        let mut counts = HashMap::default();
        for i in (0..self.tokens.len()).filter(|&i| self.tokens.is_name(i)) {
            *counts.entry(self.text(i)).or_insert(0) += 1;
        }
        counts
    }

    fn read_enums(&mut self) {
        let tokens = self.tokens;
        let counts = OnceCell::<HashMap<&str, usize>>::new();
        for (brace, _) in tokens.blocks().filter(|&(_, block)| block == Block::Enum) {
            let Some(end) = tokens.partner(brace) else { continue };
            let mut names = Vec::new();
            let mut is_open = false;
            for k in (brace + 1..end).filter(|&k| tokens.is_name(k) && tokens.parent(k) == Some(brace)) {
                if !matches!(tokens.op(k - 1), Some(Op::OpenBrace | Op::Comma | Op::CloseParen))
                    && !tokens.is_name(k - 1)
                {
                    continue;
                }
                let is_alone = || counts.get_or_init(|| self.name_counts()).get(self.text(k)) == Some(&1);
                let ends = matches!(tokens.op(k + 1), Some(Op::Comma | Op::CloseBrace));
                is_open |= tokens.is(k + 1, Op::OpenParen)
                    || tokens.is_name(k + 1)
                    || ends && is_upper(self.text(k)) && is_alone();
                if is_open {
                    names.push(self.text(k));
                }
            }
            if is_open {
                let head = tokens.head(brace);
                names.extend((head..brace).filter(|&k| tokens.is_name(k)).map(|k| self.text(k)));
                self.enums.extend(names);
            }
        }
    }

    fn depends_on_a_macro(&self, finding: &Finding, branches: &OpenBranches) -> bool {
        let line = self.places.on_line(&finding.file, finding.line);
        if finding.rule == "balance" {
            return !self.macros.is_empty();
        }
        let named = |names: &HashSet<&str>| words(&finding.message).any(|word| names.contains(word));
        if SYNTAX_RULES.contains(&finding.rule) {
            return self.is_near(&self.macros, &line)
                || finding.message.contains(" outside of a loop") && self.is_near(&self.calls, &line)
                || finding.message.ends_with(" is not a template") && named(&self.open);
        }
        let on_line = |names: &HashSet<&str>| line.iter().any(|&i| names.contains(self.text(i)));
        named(&self.open)
            || WHOLE_TYPE_RULES.contains(&finding.rule)
                && [&self.open, &self.holders].iter().any(|names| named(names) || on_line(names))
            || ENUM_RULES.contains(&finding.rule) && (named(&self.enums) || on_line(&self.enums))
            || finding.rule == "return"
                && finding.message.starts_with("control reaches the end")
                && self.may_leave(&line, branches)
            || finding.rule == "scope"
                && finding.message.contains(" is already declared")
                && line.iter().any(|&i| i > 0 && self.is_unexplained(i - 1) && self.is_named(finding, i))
            || line.iter().any(|&i| self.is_in_a_block(finding, i))
    }

    fn is_named(&self, finding: &Finding, i: usize) -> bool {
        names_in(&finding.message).iter().any(|&(_, name)| name == self.text(i))
    }

    fn is_near(&self, macros: &[usize], line: &[usize]) -> bool {
        let tokens = self.tokens;
        let (Some(&first), Some(&last)) = (line.first(), line.last()) else { return false };
        let item = |i: usize| tokens.head(std::iter::successors(Some(i), |&k| tokens.parent(k)).last().unwrap_or(i));
        let start = item(first);
        let start = start.checked_sub(1).map_or(start, item);
        macros.get(macros.partition_point(|&i| i < start)).is_some_and(|&i| i <= last)
    }

    fn may_leave(&self, line: &[usize], branches: &OpenBranches) -> bool {
        let tokens = self.tokens;
        let Some(&first) = line.first() else { return false };
        let last = line[line.len() - 1];
        let opens = |&k: &usize| tokens.is(k, Op::OpenBrace);
        let own = (first..=last).filter(opens).filter_map(|k| tokens.partner(k)).max();
        let end = own.or_else(|| (last..tokens.len()).find(opens).and_then(|k| tokens.partner(k))).unwrap_or(last);
        let next = self.macros.partition_point(|&i| i < first);
        let (from, to) = (tokens.line(self.unit, first), tokens.line(self.unit, end));
        let use_at = branches.uses.partition_point(|&row| row < from);
        self.macros.get(next).is_some_and(|&i| i < end) || branches.uses.get(use_at).is_some_and(|&row| row <= to)
    }

    /// `with(x) { x.go(); }`: the macro may declare another `x`.
    fn is_in_a_block(&self, finding: &Finding, i: usize) -> bool {
        let tokens = self.tokens;
        self.blocks.iter().any(|&start| {
            let close = tokens.partner(start + 1).filter(|_| tokens.is(start + 1, Op::OpenParen));
            let Some(close) = close.filter(|&close| close < i) else { return false };
            tokens.partner(close + 1).is_some_and(|end| i < end)
                && (start + 2..close).any(|k| tokens.is_name(k) && self.text(k) == self.text(i))
                && (self.is_named(finding, i) || finding.offsets.is_empty() || finding.offsets.contains(&tokens.at(i)))
        })
    }

    fn declared_in(&self, row: usize) -> impl Iterator<Item = &'u str> + '_ {
        let (unit, tokens) = (self.unit, self.tokens);
        let start = |row: usize| unit.starts.get(row).map_or(tokens.len(), |&at| tokens.count_before(at));
        let names = (start(row)..start(row + 1)).filter(|&i| tokens.is_name(i));
        names.filter(|&i| declares(unit, tokens.at(i), tokens.end(i) - tokens.at(i))).map(|i| self.text(i))
    }

    fn is_in_branch(&self, branches: &OpenBranches, declared: &HashSet<&str>, finding: &Finding) -> bool {
        let unit = self.unit;
        let rows = match finding.offsets.as_slice() {
            [] => self.places.rows(&finding.file, finding.line).collect(),
            offsets => offsets.iter().map(|&at| unit.line_of(at)).collect::<Vec<_>>(),
        };
        let is_told = |name: &str| declared.contains(name) || branches.skipped.contains(name);
        let words = names_in(&finding.message);
        let mut words = words.iter().flat_map(|(_, name)| IDENT.find_iter(name));
        !rows.is_empty() && rows.iter().all(|&row| branches.holds(row))
            || words.any(|word| is_told(word.as_str()))
            || !declared.is_empty()
                && self.places.on_line(&finding.file, finding.line).iter().any(|&i| declared.contains(self.text(i)))
    }
}

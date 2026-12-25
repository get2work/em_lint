use std::cell::OnceCell;

use super::places::{names_in, Places};
use crate::api::{host_type, is_host_enumerator, NAMESPACES};
use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{Declared, Finding, HashMap, HashSet, State, Unit, IDENT, NUMERIC};
use crate::model::words::{Op, Symbol};
use crate::names::declares;
use crate::pp::OpenBranches;

const SYNTAX_RULES: &[&str] = &["stmt", "separator", "balance"];
/// Their messages do not always name the class whose size or members they are about.
const WHOLE_TYPE_RULES: &[&str] = &["class", "constant"];
const ENUM_RULES: &[&str] = &["constant", "switch"];
const OF_A_FRAGMENT: &[&str] = &[
    " can stand only inside a function",
    " cannot stand here",
    "expected a declaration before ",
    " is no member function and cannot be ",
    " must be a member function",
];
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
    declared: HashSet<&'u str>,
    open: HashSet<&'u str>,
    holders: HashSet<&'u str>,
    enums: HashSet<&'u str>,
    steps: Vec<usize>,
    unsure: HashSet<&'u str>,
    has_members: bool,
}

struct Statement<'u> {
    first: usize,
    value: usize,
    has_brackets: bool,
    is_deduced: bool,
    declared: Vec<&'u str>,
}

pub fn trust_the_including_file(unit: &Unit, state: &State, guessed: &mut [Finding], proven: &mut [Finding]) {
    let mut left: Vec<&mut Finding> = guessed.iter_mut().chain(proven).filter(|f| !f.advisory).collect();
    if left.is_empty() {
        return;
    }
    let branches = state.cached(OpenBranches::default);
    let part = Part::new(unit, state, branches);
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
    fn new(unit: &'u Unit, state: &'u State, branches: &OpenBranches) -> Part<'u> {
        let places = Places::new(unit);
        let tokens = places.tokens;
        let (open, holders, enums) = (HashSet::default(), HashSet::default(), HashSet::default());
        let (macros, calls, blocks, steps) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let (declared, unsure) = (HashSet::default(), HashSet::default());
        let mut part = Part {
            unit,
            state,
            places,
            tokens,
            macros,
            calls,
            blocks,
            declared,
            open,
            holders,
            enums,
            steps,
            unsure,
            has_members: false,
        };
        part.read_declared();
        part.read_macros();
        part.read_enums();
        part.read_unsure(branches);
        part.has_members = part.holds_members();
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

    fn is_free_word(&self, i: usize) -> bool {
        self.tokens.is_name(i) || self.tokens.word(i).is_some() && matches!(self.text(i), "as" | "is" | "in")
    }

    fn is_foreign(&self, i: usize) -> bool {
        let (tokens, state, name) = (self.tokens, self.state, self.text(i));
        let is_of_the_host = || {
            host_type(name).is_some()
                || is_host_enumerator(name)
                || NAMESPACES.iter().any(|one| one.name == name)
                || state.api.contains(name) && tokens.is(i + 1, Op::OpenParen)
        };
        let is_accessor = matches!(name, "get" | "set")
            && (tokens.context(i) == Block::Type || matches!(tokens.op(i + 1), Some(Op::OpenBrace | Op::FatArrow)));
        self.is_free_word(i)
            && !name.starts_with("__")
            && !NUMERIC.contains(name.strip_suffix("_t").unwrap_or(name))
            && !matches!(name, "size_t" | "value")
            && !(name == "out" && tokens.word(i + 1).is_some())
            && !tokens.has_class(i, WordClass::VALUE)
            && !is_accessor
            && !matches!(tokens.op(i.wrapping_sub(1)), Some(Op::Scope | Op::Dot | Op::Arrow | Op::Tilde))
            && !tokens.is(i + 1, Op::Scope)
            && !tokens.is_word(i.wrapping_sub(1), Symbol::NAMESPACE)
            && !self.declared.contains(name)
            && !state.macros.contains(name)
            && !is_of_the_host()
    }

    /// `known` and the names of the file also hold `vec_of` from `static vec_of(int64) all;`.
    fn read_declared(&mut self) {
        for i in 0..self.tokens.len() {
            let name = self.text(i);
            if self.is_free_word(i) && !self.declared.contains(name) && self.is_declared(i) {
                self.declared.insert(name);
            }
        }
    }

    fn is_declared(&self, i: usize) -> bool {
        const NAMED: [Symbol; 10] = [
            Symbol::TYPENAME,
            Symbol::GOTO,
            Symbol::STRUCT,
            Symbol::CLASS,
            Symbol::UNION,
            Symbol::INTERFACE,
            Symbol::ENUM,
            Symbol::USING,
            Symbol::NAMESPACE,
            Symbol::CONCEPT,
        ];
        let (unit, tokens, facts) = (self.unit, self.tokens, Facts::of(self.unit));
        let (last, next) = (i.wrapping_sub(1), i + 1);
        if tokens.word(next).is_some() && !tokens.is_word(next, Symbol::FINAL) || tokens.is(next, Op::Scope) {
            return false;
        }
        let is_enumerator = tokens.context(i) == Block::Enum
            && matches!(tokens.op(last), Some(Op::OpenBrace | Op::Comma))
            && matches!(tokens.op(next), Some(Op::CloseBrace | Op::Comma | Op::Assign));
        if tokens.is_any_word(last, &NAMED) || is_enumerator || self.names_an_object_of_a_type(i) {
            return true;
        }
        const SPECIFIERS: [Symbol; 5] =
            [Symbol::CONST, Symbol::STATIC, Symbol::INLINE, Symbol::CONSTEXPR, Symbol::VIRTUAL];
        const BEFORE_A_TYPE: [Op; 7] =
            [Op::Semicolon, Op::OpenBrace, Op::CloseBrace, Op::OpenParen, Op::Comma, Op::Less, Op::Colon];
        let is_mark = |&k: &usize| {
            matches!(tokens.op(k), Some(Op::Star | Op::Amp | Op::And)) || tokens.is_any_word(k, &SPECIFIERS)
        };
        let Some(k) = (0..tokens.path_start(i)).rev().find(|k| !is_mark(k)) else { return false };
        let is_code = !matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type);
        let close = tokens.partner(next).filter(|_| tokens.is(next, Op::OpenParen));
        let is_call =
            is_code && close.is_some_and(|close| !matches!(tokens.op(close + 1), Some(Op::Semicolon | Op::Comma)));
        if tokens.word(k).is_some() {
            let is_type = tokens.has_class(k, WordClass::BUILTIN)
                || tokens.is_any_word(k, &[Symbol::AUTO, Symbol::VOID])
                || tokens.name(k).is_some_and(|name| facts.is_type(name) || host_type(self.text(k)).is_some())
                || tokens.path_start(k) < k;
            let starts = |k: usize| match (tokens.word(k), tokens.op(k)) {
                (Some(word), _) => SPECIFIERS.contains(&word),
                (None, op) => op.is_none_or(|op| BEFORE_A_TYPE.contains(&op)),
            };
            let is_unknown_type = || {
                tokens.is_name(k)
                    && !tokens.has_class(k, WordClass::VALUE)
                    && !self.declared.contains(self.text(k))
                    && starts(k.wrapping_sub(1))
            };
            let is_body = close.is_some_and(|close| tokens.is(close + 1, Op::OpenBrace));
            return is_type && (!is_call || is_body) || !is_call && is_unknown_type();
        }
        let ends_a_type = tokens.is(k, Op::Ellipsis) || tokens.is(k, Op::Greater) && tokens.angle(k).is_some();
        ends_a_type && !is_call
            || !(is_call || tokens.is(last, Op::Comma) && close.is_some() && !is_code)
                && tokens.word(last).is_none()
                && declares(unit, tokens.at(i), tokens.end(i) - tokens.at(i))
    }

    fn names_an_object_of_a_type(&self, i: usize) -> bool {
        let (tokens, last) = (self.tokens, i.wrapping_sub(1));
        let block =
            tokens.partner(last).filter(|_| tokens.is(last, Op::CloseBrace)).and_then(|open| tokens.block(open));
        matches!(block, Some(Block::Type | Block::Enum))
            && !tokens.is(i + 1, Op::OpenParen)
            && tokens.word(i + 1).is_none()
    }

    fn is_in_a_list(&self, brace: usize) -> bool {
        let up = self.tokens.parent(brace);
        self.tokens.block(brace) != Some(Block::Lambda) && up.is_some_and(|up| !self.holds_statements(up))
    }

    fn is_loose(&self, i: usize) -> bool {
        let (tokens, last) = (self.tokens, i.wrapping_sub(1));
        let follows_a_value = tokens.ends_operand(last)
            || matches!(tokens.op(last), Some(Op::CloseParen | Op::CloseBracket))
            || tokens.is_word(last, Symbol::RETURN);
        let is_parameter = tokens.is_name(i + 1)
            && tokens.is(i + 2, Op::CloseParen)
            && matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type);
        self.is_foreign(i) && (follows_a_value || !(is_parameter || self.is_type_of_a_declaration(i)))
    }

    fn holds_statements(&self, open: usize) -> bool {
        self.tokens.block(open).is_some_and(|block| block != Block::Init)
    }

    fn outermost(&self, i: usize) -> usize {
        let up = |&k: &usize| self.tokens.parent(k).filter(|&open| !self.holds_statements(open));
        std::iter::successors(Some(i), up).last().unwrap_or(i)
    }

    fn statement(&self, i: usize) -> Vec<usize> {
        let (tokens, last, mut out) = (self.tokens, self.outermost(i), Vec::new());
        let (mut k, level) = (tokens.head(last), tokens.parent(last));
        while k < tokens.len() {
            let ends = tokens.is(k, Op::Semicolon) && tokens.parent(k) == level
                || tokens.is(k, Op::CloseBrace) && tokens.partner(k) == level
                || k > last && self.holds_statements(k) && tokens.block(k) != Some(Block::Lambda);
            if ends && k >= last {
                break;
            }
            out.push(k);
            k = tokens.partner(k).filter(|_| self.holds_statements(k)).unwrap_or(k) + 1;
        }
        out
    }

    fn is_in_a_foreign_call(&self, i: usize) -> bool {
        let mut around = std::iter::successors(self.tokens.parent(i), |&open| self.tokens.parent(open));
        around.any(|open| self.tokens.is(open, Op::OpenParen) && self.is_foreign(open.wrapping_sub(1)))
    }

    fn follows_a_foreign_name(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let mut place = Some(i);
        while let Some(at) = place {
            let mut k = at;
            loop {
                if self.is_foreign(k) {
                    return true;
                }
                let Some(last) = k.checked_sub(1) else { break };
                k = match tokens.op(last) {
                    Some(Op::Semicolon | Op::Comma | Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => break,
                    Some(Op::CloseBrace) => match tokens.partner(last) {
                        Some(open) if self.is_in_a_list(open) || !self.holds_statements(open) => open,
                        _ => break,
                    },
                    Some(Op::CloseParen | Op::CloseBracket) => tokens.partner(last).unwrap_or(last),
                    _ => last,
                };
            }
            let closes = matches!(tokens.op(at), Some(Op::CloseParen | Op::CloseBracket | Op::CloseBrace));
            let open = if closes { tokens.partner(at) } else { None }.or_else(|| tokens.parent(at));
            place = open.filter(|&open| self.is_in_a_list(open) || !self.holds_statements(open));
        }
        self.is_in_a_foreign_call(i)
    }

    fn read_statement(&self, i: usize) -> Statement<'u> {
        const NAMED: [Symbol; 6] =
            [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::INTERFACE, Symbol::ENUM, Symbol::USING];
        const DEDUCED: [Symbol; 6] =
            [Symbol::AUTO, Symbol::CONST, Symbol::CONSTEXPR, Symbol::DECLTYPE, Symbol::USING, Symbol::TYPEDEF];
        let (unit, tokens, all) = (self.unit, self.tokens, self.statement(i));
        let is_declared = |&i: &usize| {
            tokens.is_name(i)
                && !tokens.is(i + 1, Op::Scope)
                && (tokens.is_any_word(i.wrapping_sub(1), &NAMED)
                    || declares(unit, tokens.at(i), tokens.end(i) - tokens.at(i)))
        };
        let has_brackets = all.iter().any(|&k| tokens.is(k, Op::OpenBracket) || self.text(k) == "array");
        Statement {
            first: all.first().copied().unwrap_or(i),
            value: all.iter().copied().find(|&k| tokens.is(k, Op::Assign)).unwrap_or(usize::MAX),
            has_brackets,
            is_deduced: has_brackets || all.iter().any(|&k| tokens.is_any_word(k, &DEDUCED)),
            declared: all.iter().copied().filter(is_declared).map(|i| self.text(i)).collect(),
        }
    }

    fn may_change_a_declaration(&self, i: usize, statement: &Statement) -> bool {
        let tokens = self.tokens;
        const ALIASES: [Symbol; 4] = [Symbol::USING, Symbol::TYPEDEF, Symbol::DELEGATE, Symbol::TEMPLATE];
        if tokens.is_any_word(statement.first, &ALIASES) {
            return true;
        }
        let is_code = !matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type);
        let around = std::iter::successors(tokens.parent(i), |&open| tokens.parent(open));
        let mut around = around.take_while(|&open| !self.holds_statements(open));
        around.any(|open| {
            let last = open.wrapping_sub(1);
            if !tokens.is(open, Op::OpenParen) {
                return statement.has_brackets;
            }
            tokens.is(last, Op::CloseBracket)
                || tokens.partner(last).is_some_and(|open| tokens.holds_declarator(open))
                || !is_code && open < statement.value
        })
    }

    fn read_unsure(&mut self, branches: &OpenBranches) {
        let (unit, tokens) = (self.unit, self.tokens);
        let mut statements: HashMap<usize, Statement> = HashMap::default();
        let mut names: Vec<&str> = Vec::new();
        for i in (0..tokens.len()).filter(|&i| self.is_loose(i)) {
            let last = self.outermost(i);
            let statement = statements.entry(tokens.head(last)).or_insert_with(|| self.read_statement(i));
            if self.may_change_a_declaration(i, statement) {
                names.append(&mut statement.declared);
                let constructed = last.wrapping_sub(1);
                names.extend(tokens.is_name(constructed).then(|| self.text(constructed)));
            }
        }
        let start = |row: usize| unit.starts.get(row).map_or(tokens.len(), |&at| tokens.count_before(at));
        let rows = branches.lines.iter().copied().chain(branches.uses.iter().map(|&row| (row, row + 1)));
        let gaps = branches.gaps.iter().map(|&row| start(row)).filter(|&i| i < tokens.len());
        let mut seen = HashSet::default();
        for i in rows.flat_map(|(first, end)| start(first)..start(end)).chain(gaps) {
            let head = tokens.head(self.outermost(i));
            names.append(&mut statements.entry(head).or_insert_with(|| self.read_statement(i)).declared);
            let closed = tokens.partner(i).filter(|_| tokens.is(i, Op::CloseBrace));
            let Some(open) = closed.or_else(|| tokens.parent(i)) else { continue };
            if matches!(tokens.block(open), Some(Block::Type | Block::Enum)) && seen.insert(open) {
                names.append(&mut self.read_statement(open).declared);
                if tokens.block(open) == Some(Block::Enum) {
                    let end = tokens.partner(open).unwrap_or(open);
                    names.extend((open..end).filter(|&k| tokens.is_name(k)).map(|k| self.text(k)));
                }
            }
        }
        if names.is_empty() {
            return;
        }
        let mut sites: HashMap<&str, Vec<usize>> = HashMap::default();
        for i in (0..tokens.len()).filter(|&i| tokens.is_name(i)) {
            sites.entry(self.text(i)).or_default().push(i);
        }
        while let Some(name) = names.pop() {
            if !self.unsure.insert(name) {
                continue;
            }
            for &i in sites.get(name).into_iter().flatten() {
                let head = tokens.head(self.outermost(i));
                let statement = statements.entry(head).or_insert_with(|| self.read_statement(i));
                if statement.is_deduced || i < statement.value {
                    names.append(&mut statement.declared);
                }
            }
        }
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
            if starts && is_code && self.is_foreign(i) && (close.is_some() || tokens.is(next, Op::Semicolon)) {
                self.steps.push(i);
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

    fn outermost_block(&self, i: usize) -> Option<Block> {
        let tokens = self.tokens;
        let around = std::iter::successors(tokens.parent(i), |&open| tokens.parent(open));
        let blocks = around.map(|open| tokens.block(open).unwrap_or(Block::File));
        blocks.filter(|&block| block != Block::Namespace).last()
    }

    fn holds_members(&self) -> bool {
        const AFTER: [Symbol; 3] = [Symbol::CONST, Symbol::OVERRIDE, Symbol::FINAL];
        let tokens = self.tokens;
        (1..tokens.len()).any(|k| {
            let is_mark = tokens.is_any_word(k, &AFTER) || matches!(tokens.op(k), Some(Op::Amp | Op::And));
            is_mark && tokens.is(k - 1, Op::CloseParen) && self.outermost_block(k).is_none()
        })
    }

    fn is_of_a_fragment(&self, finding: &Finding, places: &[usize]) -> bool {
        let message = finding.message.as_str();
        let stands_free = || places.iter().any(|&i| self.outermost_block(i).is_none());
        let is_loose = |&i: &usize| matches!(self.outermost_block(i), None | Some(Block::Block | Block::Control));
        message.starts_with("there is no `this` outside ")
            || OF_A_FRAGMENT.iter().any(|text| message.contains(text)) && stands_free()
            || finding.rule == "redeclared" && self.has_members && stands_free()
            || message.contains(" outside of a ") && places.iter().any(is_loose)
    }

    fn may_follow_a_foreign_if(&self, i: usize) -> bool {
        let first = self.tokens.parent(i).map_or(0, |open| open + 1);
        (first..i).any(|k| self.is_foreign(k))
    }

    fn depends_on_a_macro(&self, finding: &Finding, branches: &OpenBranches) -> bool {
        let line = self.places.on_line(&finding.file, finding.line);
        if finding.rule == "balance" {
            return !(self.macros.is_empty() && self.calls.is_empty() && self.steps.is_empty());
        }
        let places: Vec<usize> = match finding.offsets.as_slice() {
            [] => line.clone(),
            offsets => offsets.iter().map(|&at| self.tokens.count_before(at)).collect(),
        };
        if self.is_of_a_fragment(finding, &places)
            || finding.message.starts_with("`else` without `if`")
                && places.iter().any(|&i| self.may_follow_a_foreign_if(i))
        {
            return true;
        }
        let named = |names: &HashSet<&str>| words(&finding.message).any(|word| names.contains(word));
        if SYNTAX_RULES.contains(&finding.rule) {
            let needs_a_block = [" outside of a ", " only inside a "].iter().any(|text| finding.message.contains(text));
            return self.is_near(&self.macros, &line)
                || needs_a_block && self.follows_a_step(&line)
                || finding.message.starts_with("template ") && self.reads_a_foreign_name(finding, &places)
                || places.iter().any(|&i| self.follows_a_foreign_name(i) || self.is_beside_a_lone_enumerator(i))
                || finding.message.ends_with(" is not a template") && named(&self.open)
                || finding.offsets.iter().any(|&at| self.may_bring_its_end(self.tokens.count_before(at)));
        }
        let on_line = |names: &HashSet<&str>| line.iter().any(|&i| names.contains(self.text(i)));
        named(&self.open)
            || self.reads_a_foreign_name(finding, &places)
            || self.names_a_type_of_the_host(finding)
            || WHOLE_TYPE_RULES.contains(&finding.rule)
                && [&self.open, &self.holders].iter().any(|names| named(names) || on_line(names))
            || ENUM_RULES.contains(&finding.rule) && (named(&self.enums) || on_line(&self.enums))
            || finding.rule == "return"
                && finding.message.starts_with("control reaches the end")
                && self.may_leave(&line, branches)
            || finding.rule == "scope"
                && finding.message.contains(" is already declared")
                && (self.follows_a_step(&line)
                    || line.iter().any(|&i| i > 0 && self.is_unexplained(i - 1) && self.is_named(finding, i)))
            || finding.message.contains(" is no suffix: ")
            || line.iter().any(|&i| self.is_in_a_block(finding, i))
    }

    fn is_beside_a_lone_enumerator(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let is_alone = |&k: &usize| {
            tokens.is_name(k) && (0..tokens.len()).filter(|&n| tokens.word(n) == tokens.word(k)).count() == 1
        };
        tokens.context(i) == Block::Enum && [i, i.wrapping_sub(1)].iter().any(is_alone)
    }

    fn reads_a_foreign_name(&self, finding: &Finding, places: &[usize]) -> bool {
        let is_unsure = |k: usize| self.tokens.is_name(k) && self.unsure.contains(self.text(k));
        words(&finding.message).any(|word| self.unsure.contains(word))
            || places.iter().any(|&i| {
                self.is_in_a_foreign_call(i) || self.statement(i).into_iter().any(|k| self.is_loose(k) || is_unsure(k))
            })
    }

    fn names_a_type_of_the_host(&self, finding: &Finding) -> bool {
        let message = finding.message.as_str();
        let called = message.split(' ').filter(|word| word.contains("()"));
        let quoted = message.split('`').skip(1).step_by(2);
        let is_free = |text: &str, start: usize, name: &str| {
            !text[..start].ends_with(['.', ':', '>']) && host_type(name).is_some() && !self.declared.contains(name)
        };
        called.chain(quoted).any(|text| IDENT.find_iter(text).any(|word| is_free(text, word.start(), word.as_str())))
    }

    fn follows_a_step(&self, line: &[usize]) -> bool {
        let tokens = self.tokens;
        let body = |i: usize| {
            let around = std::iter::successors(tokens.parent(i), |&open| tokens.parent(open));
            let is_outer = |&open: &usize| matches!(tokens.context(open), Block::File | Block::Namespace | Block::Type);
            around.take_while(|&open| tokens.block(open) != Some(Block::Type)).find(is_outer)
        };
        let Some(&last) = line.last() else { return false };
        let own: HashSet<_> = line.iter().filter_map(|&i| body(i)).collect();
        self.steps.iter().chain(&self.calls).any(|&i| i < last && body(i).is_some_and(|body| own.contains(&body)))
    }

    fn may_bring_its_end(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let Some(last) = i.checked_sub(1) else { return false };
        let name = tokens.partner(last).filter(|_| tokens.is(last, Op::CloseParen)).unwrap_or(i).wrapping_sub(1);
        let in_list = tokens.parent(i).is_some_and(|up| tokens.block(up) == Some(Block::Init));
        let is_macro = |k: usize| self.is_unexplained(k) && !tokens.is(k + 1, Op::OpenBrace);
        in_list && (is_macro(name) || is_macro(i))
            || tokens.is_word(name.wrapping_sub(1), Symbol::DEFER) && is_macro(name)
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
        let is_inside = |places: &[usize]| places.get(places.partition_point(|&i| i < first)).is_some_and(|&i| i < end);
        let (from, to) = (tokens.line(self.unit, first), tokens.line(self.unit, end));
        let use_at = branches.uses.partition_point(|&row| row < from);
        is_inside(&self.macros) || is_inside(&self.calls) || branches.uses.get(use_at).is_some_and(|&row| row <= to)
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

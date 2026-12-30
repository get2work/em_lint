use std::cell::OnceCell;

use super::homes::Homes;
use super::undeclared::{in_generic_lambda, in_plain_default};
use super::unknown::Unknown;
use crate::base::patterns::Words;
use crate::base::tokens::{Block, TokenIndex, WordClass};
use crate::base::{Finding, HashMap, HashSet, State, Unit};
use crate::flow::dead_code;
use crate::model::words::{Op, Symbol};

static NUMBER_WORDS: Words = Words::new("unsigned signed long short");
static ONE_TYPE: Words = Words::new(
    "vector set unordered_set array optional unique_ptr shared_ptr deque list queue stack numeric_limits make_unique \
     make_shared",
);
static ONLY_TYPES: Words = Words::new("map unordered_map pair variant tuple is_same_v");
static KEEPS_NO_VALUES: Words = Words::new("make_unique make_shared is_same_v");

const REFERENCES: [Op; 3] = [Op::Star, Op::Amp, Op::And];
const CASTS: [Symbol; 4] = [Symbol::STATIC_CAST, Symbol::REINTERPRET_CAST, Symbol::CONST_CAST, Symbol::DYNAMIC_CAST];
const ACCESS: [Symbol; 3] = [Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED];

pub fn rule_unknown_type(unit: &Unit, state: &State) -> Vec<Finding> {
    let unknown = Unknown::new(unit, state);
    if !unknown.is_ready() || unknown.facts.is_open {
        return Vec::new();
    }
    let mut types = Types::new(unknown);
    types.read_all();
    let mut findings = types.unknown.findings();
    for finding in &mut findings {
        if !finding.advisory && finding.offsets.iter().all(|at| types.missing.contains(at)) {
            finding.local = Some(crate::base::LocalCheck::MissingType);
        }
    }
    findings
}

fn concepts(tokens: &TokenIndex) -> HashSet<Symbol> {
    const TYPES: [Symbol; 6] =
        [Symbol::STRUCT, Symbol::CLASS, Symbol::ENUM, Symbol::UNION, Symbol::USING, Symbol::TYPENAME];
    let names = |heads: &[Symbol]| -> HashSet<Symbol> {
        let is_head = |i: &usize| tokens.word(*i).is_some_and(|word| heads.contains(&word));
        (0..tokens.len()).filter(is_head).filter_map(|i| tokens.name(i + 1)).collect()
    };
    let mut out = names(&[Symbol::CONCEPT]);
    if !out.is_empty() {
        let types = names(&TYPES);
        out.retain(|name| !types.contains(name));
    }
    out
}

fn type_parameters(tokens: &TokenIndex) -> HashMap<Symbol, Vec<bool>> {
    let mut out: HashMap<Symbol, Vec<bool>> = HashMap::default();
    for i in (0..tokens.len()).filter(|&i| tokens.is_word(i, Symbol::TEMPLATE) && tokens.is(i + 1, Op::Less)) {
        let (mut kinds, mut depth, mut k, mut starts) = (Vec::new(), 0, i + 1, false);
        while k < tokens.len() && !tokens.is(k, Op::Semicolon) && !tokens.is(k, Op::OpenBrace) {
            depth += i32::from(tokens.is(k, Op::Less)) - i32::from(tokens.is(k, Op::Greater));
            if depth == 0 {
                break;
            }
            if starts {
                let is_type = tokens.is_word(k, Symbol::TYPENAME) || tokens.is_word(k, Symbol::CLASS);
                kinds.push(is_type && !tokens.is(k + 1, Op::Ellipsis));
            }
            starts = depth == 1 && (tokens.is(k, Op::Comma) || k == i + 1);
            k += 1;
        }
        let is_name = |&n: &usize| {
            tokens.is_name(n)
                && (tokens.is(n + 1, Op::OpenParen) || tokens.is(n + 1, Op::OpenBrace) || tokens.is(n + 1, Op::Colon))
        };
        let is_end = |&n: &usize| !tokens.is(n, Op::Semicolon) && !tokens.is(n, Op::Assign);
        if let Some(name) = (k + 1..tokens.len()).take_while(is_end).find(is_name).and_then(|n| tokens.name(n)) {
            let same = out.entry(name).or_insert_with(|| kinds.clone());
            if *same != kinds {
                same.clear();
            }
        }
    }
    out
}

fn outer_values(tokens: &TokenIndex) -> HashSet<Symbol> {
    const TYPES: [Symbol; 8] = [
        Symbol::STRUCT,
        Symbol::CLASS,
        Symbol::UNION,
        Symbol::ENUM,
        Symbol::INTERFACE,
        Symbol::USING,
        Symbol::TYPEDEF,
        Symbol::DELEGATE,
    ];
    const BEHIND: [Op; 6] = [Op::OpenParen, Op::Assign, Op::Semicolon, Op::OpenBracket, Op::OpenBrace, Op::Comma];
    let names_a_type = |i: usize| {
        let head = tokens.head(i);
        let list = tokens.template_end(head).filter(|_| tokens.is_word(head, Symbol::TEMPLATE));
        tokens.is_any_word(list.map_or(head, |end| end + 1), &TYPES)
    };
    let is_value = |&i: &usize| match tokens.context(i) {
        Block::Enum => true,
        Block::File | Block::Namespace => {
            tokens.op(i + 1).is_some_and(|op| BEHIND.contains(&op))
                && !tokens.is(i.wrapping_sub(1), Op::Scope)
                && !names_a_type(i)
                && !tokens.parent(i).is_some_and(|open| tokens.is(open, Op::OpenParen))
        }
        _ => false,
    };
    (0..tokens.len()).filter(is_value).filter_map(|i| tokens.name(i)).collect()
}

struct Types<'u> {
    unknown: Unknown<'u>,
    homes: Homes,
    type_parameters: HashMap<Symbol, Vec<bool>>,
    concepts: HashSet<Symbol>,
    outer_values: OnceCell<HashSet<Symbol>>,
    missing: HashSet<usize>,
}

impl<'u> Types<'u> {
    fn new(unknown: Unknown<'u>) -> Types<'u> {
        let tokens = unknown.tokens;
        let (homes, type_parameters) = (Homes::of(tokens), type_parameters(tokens));
        Types {
            unknown,
            homes,
            type_parameters,
            concepts: concepts(tokens),
            outer_values: OnceCell::new(),
            missing: HashSet::default(),
        }
    }

    fn read_all(&mut self) {
        for i in 0..self.unknown.tokens.len() {
            self.read(i);
        }
    }

    fn is(&self, i: usize, op: Op) -> bool {
        self.unknown.tokens.is(i, op)
    }

    fn is_any(&self, i: usize, ops: &[Op]) -> bool {
        self.unknown.tokens.op(i).is_some_and(|op| ops.contains(&op))
    }

    fn is_word(&self, i: usize, words: &[Symbol]) -> bool {
        self.unknown.tokens.word(i).is_some_and(|word| words.contains(&word))
    }

    /// The compiler takes an unknown `S` that a template names for a parameter, even in `using a = S;`.
    fn may_be_a_parameter(&self, name: Symbol) -> bool {
        let tokens = self.unknown.tokens;
        self.unknown.text(name).len() == 1
            && (0..tokens.len()).any(|k| tokens.name(k) == Some(name) && self.is_generic(k))
    }

    fn is_in_used_class(&self, i: usize) -> bool {
        let (tokens, dead) = (self.unknown.tokens, dead_code(self.unknown.unit, self.unknown.state));
        let up = if self.is(i, Op::Colon) {
            (i..tokens.len()).find(|&k| self.is(k, Op::OpenBrace))
        } else {
            tokens.parent(i)
        };
        up.is_some_and(|up| {
            let at = tokens.at(up) + 1;
            tokens.block(up) == Some(Block::Type) && dead.in_class_template(at) && !dead.in_unused_class_template(at)
        })
    }

    fn is_generic(&self, i: usize) -> bool {
        dead_code(self.unknown.unit, self.unknown.state).is_generic(self.unknown.tokens.at(i))
    }

    fn read(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let before = i.wrapping_sub(1);
        let Some(word) = tokens.word(i) else {
            match tokens.op(i) {
                Some(Op::Colon) => self.read_bases(i),
                Some(Op::Assign)
                    if self.is_word(i.wrapping_sub(2), &[Symbol::TYPENAME, Symbol::CLASS])
                        && self.is_any(i.wrapping_sub(3), &[Op::Less, Op::Comma]) =>
                {
                    self.judge_default(i + 1);
                }
                Some(Op::Arrow) if self.is_function_result(i) => self.judge(i + 1),
                Some(Op::Less) => self.read_arguments(i),
                _ => {}
            }
            return;
        };
        match word {
            Symbol::SIZEOF | Symbol::ALIGNOF | Symbol::TYPEID
                if self.is(i + 1, Op::OpenParen) && self.is_any(i + 3, &[Op::CloseParen, Op::Star]) =>
            {
                if tokens.name(i + 2).is_some_and(|name| !self.is_value(name)) {
                    self.judge_operand(i + 2);
                }
            }
            _ if self.unknown.text(word) == "property"
                && tokens.is_name(i + 2)
                && self.is(i + 3, Op::OpenBrace)
                && tokens.context(i) == Block::Type
                && !self.is_generic(i) =>
            {
                self.judge(i + 1);
            }
            Symbol::OFFSETOF if self.is(i + 1, Op::OpenParen) => self.judge_operand(i + 2),
            Symbol::NEW if self.is_lambda_default(i) => self.judge_where(i + 1, true),
            Symbol::NEW => self.judge_operand(i + 1),
            Symbol::USING if self.is(i + 2, Op::Assign) => {
                if !self.is(before, Op::Greater)
                    && (!self.is_generic(i) || self.is_in_used_class(i))
                    && !self.unknown.is_unused(i)
                    && !tokens.name(i + 3).is_some_and(|name| self.may_be_a_parameter(name))
                {
                    self.judge(i + 3);
                }
            }
            Symbol::TYPEDEF | Symbol::DELEGATE => self.judge(i + 1),
            Symbol::OPERATOR if self.is(i + 2, Op::OpenParen) && self.is_read_operator(i) => self.judge(i + 1),
            Symbol::CATCH if self.is(i + 1, Op::OpenParen) => self.judge(i + 2),
            Symbol::ENUM if !self.unknown.is_unused(i) => {
                const ENDS: [Op; 4] = [Op::OpenBrace, Op::Semicolon, Op::Colon, Op::CloseParen];
                let end = (i + 1..tokens.len()).find(|&k| self.is_any(k, &ENDS)).unwrap_or(i);
                if self.is(end, Op::Colon) {
                    self.judge(end + 1);
                }
            }
            _ if CASTS.contains(&word) && self.is(i + 1, Op::Less) => self.judge_operand(i + 2),
            _ => self.read_name(i, word),
        }
    }

    fn is_value(&self, name: Symbol) -> bool {
        self.unknown.facts.is_value(name) || self.unknown.state.known.contains(self.unknown.text(name))
    }

    /// `auto f() -> nope_t { }`: the same type is not looked up behind a lambda or in a template.
    fn is_function_result(&self, arrow: usize) -> bool {
        let tokens = self.unknown.tokens;
        let first = tokens.head(arrow);
        let open = (first..arrow).find(|&k| self.is(k, Op::OpenParen) && tokens.is_name(k.wrapping_sub(1)));
        self.is(arrow - 1, Op::CloseParen)
            && self.is_any(arrow + 2, &[Op::OpenBrace, Op::Semicolon])
            && matches!(tokens.context(arrow), Block::File | Block::Namespace | Block::Type)
            && !self.is_word(first, &[Symbol::TEMPLATE])
            && !self.is_generic(arrow)
            && open.is_some_and(|open| !self.takes_auto(open))
    }

    fn is_free_function(&self, name: Symbol) -> bool {
        let tokens = self.unknown.tokens;
        (0..tokens.len()).any(|k| {
            tokens.name(k) == Some(name)
                && self.is(k + 1, Op::OpenParen)
                && matches!(tokens.context(k), Block::File | Block::Namespace)
        })
    }

    fn judge_default(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let first = tokens.head(i);
        let is_own = (first..i).any(|k| tokens.name(k).is_some() && tokens.name(k) == tokens.name(i))
            || tokens.name(i).is_some_and(|name| self.is_free_function(name));
        if !is_own {
            self.judge_where(i, self.is_word(first, &[Symbol::TEMPLATE]));
        }
    }

    /// `[](nope_t a) { }`: only in unused code does the compiler look up the parameters of a lambda nobody calls.
    fn is_read_lambda_parameter(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let Some(open) = tokens.parent(i).filter(|&up| self.is(up, Op::OpenParen)) else { return false };
        self.is(open.wrapping_sub(1), Op::CloseBracket)
            && self.is_any(i - 1, &[Op::OpenParen, Op::Comma])
            && tokens.is_name(i + 1)
            && self.is_any(i + 2, &[Op::Comma, Op::CloseParen])
            && tokens.partner(open).is_some_and(|close| self.is(close + 1, Op::OpenBrace))
            && !self.takes_auto(open)
            && self.unknown.is_unused(i)
            && !in_generic_lambda(self.unknown.unit, tokens.at(open))
    }

    fn is_lambda_default(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let Some(open) = tokens.parent(i).filter(|&up| self.is(up, Op::OpenParen)) else { return false };
        self.is(i.wrapping_sub(1), Op::Assign)
            && self.is(open.wrapping_sub(1), Op::CloseBracket)
            && tokens.partner(open).is_some_and(|close| self.is(close + 1, Op::OpenBrace))
            && self.unknown.facts.is_complete()
            && !self.takes_auto(open)
            && !self.unknown.is_unused(i)
            && !self.is_generic(i)
            && !in_generic_lambda(self.unknown.unit, tokens.at(open))
    }

    fn takes_auto(&self, open: usize) -> bool {
        let close = self.unknown.tokens.partner(open).unwrap_or(open);
        (open..close).any(|k| self.is_word(k, &[Symbol::AUTO]))
    }

    fn read_bases(&mut self, colon: usize) {
        const BEFORE_BASE: [Symbol; 4] = [Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED, Symbol::VIRTUAL];
        let tokens = self.unknown.tokens;
        if !tokens.is_name(colon.wrapping_sub(1))
            || !self.is_word(colon.wrapping_sub(2), &[Symbol::STRUCT, Symbol::CLASS])
            || self.is(colon.wrapping_sub(3), Op::Greater) && !self.is_in_used_class(colon)
            || self.unknown.is_unused(colon)
        {
            return;
        }
        let mut k = colon + 1;
        while k < tokens.len() && !self.is_any(k, &[Op::OpenBrace, Op::Semicolon]) {
            if self.is_any(k - 1, &[Op::Colon, Op::Comma]) || self.is_word(k - 1, &BEFORE_BASE) {
                self.judge(k);
            }
            k = tokens.angle(k).filter(|&end| end > k).unwrap_or(k) + 1;
        }
    }

    fn read_arguments(&mut self, open: usize) {
        let tokens = self.unknown.tokens;
        let (Some(close), Some(name)) = (tokens.angle(open), tokens.name(open.wrapping_sub(1))) else { return };
        let text = self.unknown.text(name);
        let is_std = self.is(open.wrapping_sub(2), Op::Scope) && self.is_word(open.wrapping_sub(3), &[Symbol::STD]);
        let (kinds, keeps_values) = if is_std {
            let kinds = if ONE_TYPE.contains(text) { Some(vec![true]) } else { None };
            let kinds = kinds.or_else(|| ONLY_TYPES.contains(text).then(|| vec![true; 8]));
            (kinds, !KEEPS_NO_VALUES.contains(text))
        } else {
            let is_instance =
                self.is_word(tokens.head(open), &[Symbol::TEMPLATE]) && !self.is(tokens.head(open) + 1, Op::Less);
            let own =
                !is_instance && !self.is(open.wrapping_sub(2), Op::Scope) && !self.is(open.wrapping_sub(2), Op::Dot);
            (self.type_parameters.get(&name).filter(|_| own).cloned(), true)
        };
        let Some(kinds) = kinds else { return };
        let is_generic = self.is_generic(open) && !self.is_in_used_class(open);
        if keeps_values && (self.unknown.is_unused(open) || is_generic) {
            return;
        }
        let (mut index, mut k) = (0, open + 1);
        while k < close {
            if self.is_any(k - 1, &[Op::Less, Op::Comma]) && kinds.get(index) == Some(&true) {
                if tokens.is_word(k, Symbol::DECLTYPE) {
                    self.read_address(k);
                }
                self.judge_operand(k);
            }
            index += usize::from(self.is(k, Op::Comma));
            k = tokens.angle(k).or(tokens.partner(k)).filter(|&end| end > k).unwrap_or(k) + 1;
        }
    }

    fn read_address(&mut self, i: usize) {
        let (tokens, facts) = (self.unknown.tokens, self.unknown.facts);
        if !tokens.is(i + 1, Op::OpenParen)
            || !tokens.is(i + 2, Op::Amp)
            || !facts.is_complete()
            || tokens.context(i) != Block::File
            || self.is_generic(i)
            || self.unknown.is_skipped(i)
        {
            return;
        }
        let Some(close) = tokens.partner(i + 1) else { return };
        if !self.is_any(close + 1, &[Op::Comma, Op::Greater]) || !self.is(i + 4, Op::Scope) {
            return;
        }
        let mut name = String::new();
        for k in i + 3..close {
            if (k - i) % 2 == 0 {
                if !tokens.is(k, Op::Scope) {
                    return;
                }
            } else {
                let Some(part) = tokens.name(k) else { return };
                if facts.is_type(part)
                    || facts.is_value(part)
                    || facts.is_space(part)
                    || self.unknown.is_added(self.unknown.text(part))
                {
                    return;
                }
            }
            name.push_str(tokens.text(self.unknown.unit, k));
        }
        let Some(model) = crate::model::Analysis::wait(self.unknown.unit).ok().flatten() else { return };
        let query = name.clone();
        let ambiguous = model.ask(move |typer| {
            use crate::model::library::LibraryName;
            let Some(LibraryName::Function(k)) = typer.library.find(&query) else { return false };
            let set = typer.library.functions(k, &mut typer.types);
            let Some(first) = set.list.first() else { return false };
            let parameters = &typer.types.signature(first.signature).params;
            set.complete
                && set.list.iter().all(|one| {
                    one.templates == 0
                        && typer.types.signature(one.signature).params.iter().all(|&ty| !typer.is_open(ty))
                })
                && set.list.iter().any(|one| &typer.types.signature(one.signature).params != parameters)
        });
        if ambiguous == Some(true) {
            let what = format!(
                "cannot determine the type of `decltype(&{name})` as a template argument: `{name}` is overloaded"
            );
            self.unknown.tell(i, what, true, None);
        }
    }

    fn is_type_position(&self, i: usize, word: Symbol) -> bool {
        let tokens = self.unknown.tokens;
        let local = matches!(tokens.context(i), Block::Function | Block::Control | Block::Block);
        let contextual = matches!(word, Symbol::MATCH | Symbol::PROPERTY | Symbol::ALIGNAS)
            || word == Symbol::FINAL && tokens.context(i) != Block::Type;
        if tokens.head(i) == i && self.is(i + 2, Op::Semicolon) {
            return contextual
                || word == Symbol::FRIEND && tokens.context(i) == Block::File
                || local && matches!(word, Symbol::FRIEND | Symbol::VIRTUAL | Symbol::INLINE | Symbol::OVERRIDE);
        }
        contextual
            && self.is_any(i.wrapping_sub(1), &[Op::OpenParen, Op::Comma])
            && self.is_any(i + 2, &[Op::CloseParen, Op::Comma])
            && tokens.parent(i).is_some_and(|open| self.is(open, Op::OpenParen) && self.heads_a_function(open))
    }

    fn read_name(&mut self, i: usize, word: Symbol) {
        let tokens = self.unknown.tokens;
        let before = i.wrapping_sub(1);
        if self.is_any(before, &[Op::Scope, Op::Dot, Op::Arrow]) || self.is(i + 1, Op::Scope) {
            return;
        }
        if !tokens.is_name(i) {
            if tokens.is_name(i + 1)
                && self.is_type_position(i, word)
                && !self.is_generic(i)
                && !self.unknown.is_type(word)
                && !self.unknown.is_skipped(i)
            {
                self.unknown.tell(i, format!("unknown type `{}`", self.unknown.text(word)), true, None);
            }
            return;
        }
        if NUMBER_WORDS.contains(self.unknown.text(word))
            && !self.unknown.facts.is_value(word)
            && tokens.word(i + 1).is_some_and(|next| !tokens.symbol_has_class(next, WordClass::OPERATOR))
        {
            self.judge(i);
            return;
        }
        if self.concepts.contains(&word)
            && tokens.is_name(i + 1)
            && self.declares(i)
            && !self.is_generic(i)
            && !self.unknown.is_skipped(i)
        {
            let what = format!("unknown type `{}`", self.unknown.text(word));
            let hint = "a concept is no type; write `auto` behind it".to_string();
            self.unknown.tell(i, what, true, Some(hint));
            return;
        }
        let known = self.unknown.is_type(word) && self.homes.hides(tokens, i, word).is_none();
        if !known && self.is_read_lambda_parameter(i) {
            self.judge_where(i, true);
        } else if !known && (self.declares(i) || self.makes_a_value(i, word)) {
            self.judge(i);
        }
    }

    fn makes_a_value(&self, i: usize, word: Symbol) -> bool {
        self.is(i + 1, Op::OpenBrace)
            && self.unknown.tokens.block(i + 1) == Some(Block::Init)
            && (self.is_any(i.wrapping_sub(1), &[Op::Assign, Op::OpenParen, Op::Comma])
                || self.is_word(i.wrapping_sub(1), &[Symbol::RETURN, Symbol::THROW]))
            && !self.is_value(word)
            && !self.unknown.facts.is_type(word)
    }

    fn declares(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let last = if self.is(i + 1, Op::Less) { tokens.angle(i + 1).unwrap_or(i) } else { i };
        let mut end = last;
        while self.is_any(end + 1, &REFERENCES) || self.is_word(end + 1, &[Symbol::CONST]) {
            end += 1;
        }
        let name = end + 1;
        let is_operator = self.is_word(name, &[Symbol::OPERATOR]);
        let is_pointer = self.is(name, Op::OpenParen) && self.is(name + 1, Op::Star) && tokens.is_name(name + 2);
        let mut start = i;
        while start > 0 && tokens.has_class(start - 1, WordClass::QUALIFIER) {
            start -= 1;
        }
        let mut first = tokens.head(i);
        while self.is_word(first, &ACCESS) && self.is(first + 1, Op::Colon) {
            first += 2;
        }
        let up = tokens.parent(i);
        let block = up.filter(|&up| self.is(up, Op::OpenBrace)).and_then(|up| tokens.block(up));
        let in_statement = up.is_none() || block.is_some_and(|block| !matches!(block, Block::Init | Block::Enum));
        if start == first && in_statement && !self.is_nested_in_template(i) {
            if is_pointer {
                return end == i
                    && self.is(name + 3, Op::CloseParen)
                    && self.is(name + 4, Op::OpenParen)
                    && !self.may_multiply(i);
            }
            if is_operator {
                return self.is_read_operator(name);
            }
            if !tokens.is_name(name) || self.is_template_result(i, name) {
                return false;
            }
            const AFTER_PLAIN: [Op; 7] =
                [Op::Semicolon, Op::Assign, Op::OpenParen, Op::OpenBrace, Op::OpenBracket, Op::Comma, Op::Scope];
            if end == last {
                return self.is_any(name + 1, &AFTER_PLAIN);
            }
            let outside = matches!(block, None | Some(Block::Namespace | Block::Type));
            return self.is_any(name + 1, &[Op::Assign, Op::OpenBrace, Op::Semicolon]) && !self.may_multiply(i)
                || outside && self.is_any(name + 1, &AFTER_PLAIN[..6]);
        }
        let Some(up) = up.filter(|&up| self.is(up, Op::OpenParen) && tokens.is_name(name)) else { return false };
        if start == up + 1 && self.is_word(up.wrapping_sub(1), &[Symbol::FOR, Symbol::IF]) {
            const AFTER_LOOP_NAME: [Op; 5] = [Op::Assign, Op::Colon, Op::Semicolon, Op::OpenBrace, Op::OpenParen];
            return self.is_any(name + 1, if end == last { &AFTER_LOOP_NAME } else { &AFTER_LOOP_NAME[..2] })
                && (end == last || !self.may_multiply(i));
        }
        self.is_any(start - 1, &[Op::OpenParen, Op::Comma])
            && self.is_any(name + 1, &[Op::Comma, Op::CloseParen, Op::Assign, Op::OpenBracket])
            && self.heads_a_function(up)
    }

    /// In a class template the compiler reads the result type of an operator with a body only.
    fn is_read_operator(&self, operator: usize) -> bool {
        let tokens = self.unknown.tokens;
        if !self.is_generic(operator) {
            return true;
        }
        let Some(open) = (operator + 1..operator + 4).find(|&k| self.is(k, Op::OpenParen)) else { return false };
        tokens.context(operator) == Block::Type
            && !self.takes_auto(open)
            && tokens.partner(open).is_some_and(|close| self.has_body(close))
    }

    fn is_nested_in_template(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let is_type = |brace: Option<usize>| brace.filter(|&brace| tokens.block(brace) == Some(Block::Type));
        self.is_generic(i) && is_type(tokens.parent(i)).is_some_and(|brace| is_type(tokens.parent(brace)).is_some())
    }

    /// The compiler reads the result type of a function template only with its arguments.
    fn is_template_result(&self, i: usize, name: usize) -> bool {
        let tokens = self.unknown.tokens;
        if !self.is(name + 1, Op::OpenParen)
            || !matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type)
        {
            return false;
        }
        let has_body = tokens.partner(name + 1).is_some_and(|close| self.has_body(close));
        self.is_generic(i) && !has_body && !self.is_in_used_class(i) || self.takes_auto(name + 1)
    }

    fn has_body(&self, close: usize) -> bool {
        let tokens = self.unknown.tokens;
        let is_body =
            |i: usize| self.is(i, Op::OpenBrace) && matches!(tokens.block(i), Some(Block::Function | Block::Lambda));
        (close + 1..close + 8).take_while(|&i| !self.is(i, Op::Semicolon)).any(is_body)
    }

    fn may_multiply(&self, left: usize) -> bool {
        let tokens = self.unknown.tokens;
        let value = tokens.name(left).is_some_and(|name| self.unknown.facts.is_value(name));
        let pointer = self.is(left + 1, Op::Star)
            && tokens.is_name(left + 2)
            && self.is(left + 3, Op::Assign)
            && tokens.is_word(left + 4, Symbol::NULLPTR)
            && self.is(left + 5, Op::Semicolon);
        value
            && !(pointer
                && self.is_generic(left)
                && self.unknown.facts.is_complete()
                && crate::base::opinion::is_undeclared(self.unknown.unit, tokens.at(left)))
    }

    fn heads_a_function(&self, open: usize) -> bool {
        const TAIL_WORDS: [Symbol; 4] = [Symbol::CONST, Symbol::NOEXCEPT, Symbol::OVERRIDE, Symbol::MUTABLE];
        let tokens = self.unknown.tokens;
        let Some(close) = tokens.partner(open) else { return false };
        let in_initializers = self.is(open.wrapping_sub(2), Op::Comma)
            || self.is(open.wrapping_sub(2), Op::Colon) && !self.is_word(open.wrapping_sub(3), &ACCESS);
        if self.is_any(open.wrapping_sub(1), &[Op::CloseBracket, Op::Greater])
            || tokens.is_certain_call(open)
            || in_initializers
        {
            return false;
        }
        let is_pure = self.is(close + 1, Op::Assign) && self.is(close + 3, Op::Semicolon);
        let is_const_method = tokens.context(open) == Block::Type
            && tokens.is_word(close + 1, Symbol::CONST)
            && self.is(close + 2, Op::Semicolon);
        if self.is(close + 1, Op::Semicolon) || is_pure || is_const_method {
            return matches!(tokens.context(open), Block::File | Block::Namespace | Block::Type)
                && (!self.is_generic(open) || self.is_in_used_class(open));
        }
        (self.is_any(close + 1, &[Op::OpenBrace, Op::Arrow, Op::Colon]) || self.is_word(close + 1, &TAIL_WORDS))
            && self.has_body(close)
    }

    /// `size x;` compiles in unused code because some enum has a `size`: there any visible name will do.
    fn is_named_somewhere(&self, name: Symbol) -> bool {
        self.unknown.listed.is_open_anywhere(self.unknown.text(name))
            || self.unknown.facts.is_space(name)
            || self.outer_values.get_or_init(|| outer_values(self.unknown.tokens)).contains(&name)
    }

    /// `nope_t f();` in a function
    fn is_local_prototype(&self, name: usize) -> bool {
        let (tokens, open) = (self.unknown.tokens, name + 1);
        let Some(close) = tokens.partner(open).filter(|_| self.is(open, Op::OpenParen)) else { return false };
        let is_code = !matches!(tokens.context(name), Block::File | Block::Namespace | Block::Type);
        let is_list = close == open + 1 || tokens.name(open + 1).is_some_and(|first| !self.is_value(first));
        is_code && is_list && tokens.is_name(name) && self.is(close + 1, Op::Semicolon)
    }

    fn may_stay_unread(&self, i: usize) -> bool {
        let (unit, tokens) = (self.unknown.unit, self.unknown.tokens);
        let (at, dead) = (tokens.at(i), dead_code(unit, self.unknown.state));
        let in_list =
            |open: usize| self.is(open, Op::OpenParen) && self.heads_a_function(open) && self.takes_auto(open);
        !dead.checks_types(at)
            || dead.in_class_template(at) && tokens.context(i) == Block::Type
            || self.unknown.is_unused(i)
            || in_generic_lambda(unit, at)
            || tokens.parent(i).is_some_and(in_list)
            || std::iter::successors(Some(i), |&k| tokens.parent(k).filter(|&open| self.is(open, Op::OpenParen)))
                .any(|k| (tokens.head(k)..k).any(|k| self.is_word(k, &[Symbol::TEMPLATE])))
    }

    /// Operands, casts and template arguments are looked up in the default arguments of plain functions too.
    fn judge_operand(&mut self, i: usize) {
        let at = self.unknown.tokens.at(i.min(self.unknown.tokens.len() - 1));
        let is_checked = in_plain_default(self.unknown.unit, self.unknown.state, at);
        self.judge_where(i, is_checked);
    }

    fn judge(&mut self, i: usize) {
        self.judge_where(i, false);
    }

    fn judge_where(&mut self, mut i: usize, is_checked: bool) {
        const BEFORE_TYPE: [Symbol; 11] = [
            Symbol::CONST,
            Symbol::TYPENAME,
            Symbol::STRUCT,
            Symbol::CLASS,
            Symbol::ENUM,
            Symbol::STATIC,
            Symbol::CONSTEXPR,
            Symbol::INLINE,
            Symbol::MUTABLE,
            Symbol::VOLATILE,
            Symbol::EXTERN,
        ];
        while self.is_word(i, &BEFORE_TYPE) {
            i += 1;
        }
        let tokens = self.unknown.tokens;
        let Some(name) = tokens.name(i) else { return };
        if self.is(i + 1, Op::Scope) || self.is(i.wrapping_sub(1), Op::Scope) {
            return;
        }
        let text = self.unknown.text(name);
        let hidden = if self.unknown.is_foreign(text) { None } else { self.homes.hides(tokens, i, name) };
        if hidden.is_none() && self.unknown.is_type(name) || !is_checked && self.unknown.is_skipped(i) {
            return;
        }
        if hidden.is_none() && self.is_generic(i) && self.may_be_a_parameter(name) {
            return;
        }
        if self.may_stay_unread(i) && (self.is_named_somewhere(name) || self.is_local_prototype(i + 1)) {
            return;
        }
        if hidden.is_none() && tokens.is_name(i + 1) && !self.is_named_somewhere(name) {
            self.missing.insert(tokens.at(i));
        }
        let hint = hidden.filter(|space| !space.is_empty()).map(|space| format!("it is declared as `{space}{text}`"));
        self.unknown.tell(i, format!("unknown type `{text}`"), true, hint);
    }
}

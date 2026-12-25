use super::brackets::{in_span, merge_spans, span_index, SpanIndex};
use super::generic::{called_bodies, constexpr_arms, generic_bodies};
use super::maps::HashMap;
use super::patterns::Words;
use super::unit::Unit;
use crate::decl::type_definition_counts;
use crate::flow::lambda_definitions;
use crate::model::tokens::{Symbols, Token, TokenKind, Tokens};
use crate::model::words::{Op, Symbol};
use crate::names::unevaluated_spans;

const NONE: u32 = u32::MAX;

static STATEMENT_WORDS: Words = Words::new(
    "return if else for while do switch case default break continue goto try catch throw defer using namespace template \
     struct class enum union static_assert typedef delegate public private protected import",
);
static QUALIFIERS: Words = Words::new(
    "const constexpr static inline mutable explicit virtual volatile extern consteval constinit friend typename struct \
     class enum union",
);
static WORD_OPERATORS: Words = Words::new("and or not bitand bitor xor compl and_eq or_eq xor_eq not_eq in is as");
static BUILTIN_TYPES: Words = Words::new(
    "void bool char wchar wchar_t int8 int16 int32 int64 uint8 uint16 uint32 uint64 aint8 aint16 aint32 aint64 float32 \
     float64 float double int auto __m128 __m128d __m128i __m256 __m256d __m256i __m512 __m512d __m512i",
);
static OTHER_KEYWORDS: Words = Words::new(
    "new delete sizeof alignof offsetof decltype typeid operator override final noexcept requires concept alignas \
     static_cast reinterpret_cast const_cast dynamic_cast __bit_cast property interface match co_await co_yield \
     co_return asm export register thread_local",
);
static NUMBER_TYPES: Words =
    Words::new("bool char wchar int8 int16 int32 int64 uint8 uint16 uint32 uint64 float32 float64 float double int");
static VALUE_WORDS: Words = Words::new("true false nullptr null this");
static NO_OPERAND: Words = Words::new("override final noexcept mutable requires operator");
static LISTED_NAMESPACES: Words = Words::new("render kernel vk filesystem this_thread numbers");

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WordClass(u16);

impl WordClass {
    pub const KEYWORD: WordClass = WordClass(1);
    pub const STATEMENT: WordClass = WordClass(1 << 1);
    pub const QUALIFIER: WordClass = WordClass(1 << 2);
    pub const OPERATOR: WordClass = WordClass(1 << 3);
    pub const BUILTIN: WordClass = WordClass(1 << 4);
    pub const NUMBER: WordClass = WordClass(1 << 5);
    pub const VALUE: WordClass = WordClass(1 << 6);
    pub const NO_OPERAND: WordClass = WordClass(1 << 7);

    fn of(word: &str) -> WordClass {
        let named = [
            (&STATEMENT_WORDS, WordClass::STATEMENT),
            (&QUALIFIERS, WordClass::QUALIFIER),
            (&WORD_OPERATORS, WordClass::OPERATOR),
            (&BUILTIN_TYPES, WordClass::BUILTIN),
            (&OTHER_KEYWORDS, WordClass(0)),
        ];
        let others = [
            (&NUMBER_TYPES, WordClass::NUMBER),
            (&VALUE_WORDS, WordClass::VALUE),
            (&NO_OPERAND, WordClass::NO_OPERAND),
        ];
        let mut class = 0;
        for (_, bits) in named.iter().filter(|(words, _)| words.contains(word)) {
            class |= bits.0 | WordClass::KEYWORD.0;
        }
        for (_, bits) in others.iter().filter(|(words, _)| words.contains(word)) {
            class |= bits.0;
        }
        WordClass(class)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Block {
    File,
    Namespace,
    Type,
    Enum,
    Init,
    Lambda,
    Control,
    Function,
    Block,
}

#[derive(Default)]
pub struct TokenIndex {
    list: Vec<Token>,
    pub names: Symbols,
    classes: Vec<WordClass>,
    partners: Vec<u32>,
    parents: Vec<u32>,
    heads: Vec<u32>,
    angles: Vec<u32>,
    paths: Vec<u32>,
    braces: Vec<u32>,
    blocks: HashMap<u32, Block>,
    calls: Vec<bool>,
}

fn some(place: u32) -> Option<usize> {
    (place != NONE).then_some(place as usize)
}

const NAMESPACE_WORD: u8 = 1;
const ENUM_WORD: u8 = 2;
const TYPE_WORD: u8 = 4;
const OPERATOR_WORD: u8 = 8;
const REQUIRES_WORD: u8 = 16;
const NAMES_TOO: [Symbol; 2] = [Symbol::INTERFACE, Symbol::PROPERTY];

struct Reader {
    out: TokenIndex,
    open: Vec<u32>,
    seen: Vec<u8>,
    squares: Vec<u32>,
    last_square: u32,
    last_assign: u32,
    frames: Vec<Vec<u32>>,
    frame: Vec<u32>,
}

impl TokenIndex {
    pub fn of(unit: &Unit) -> &TokenIndex {
        unit.cached(|| TokenIndex::build(unit))
    }

    fn build(unit: &Unit) -> TokenIndex {
        let raw = Tokens::shared(unit);
        let names = raw.names.clone();
        let words = raw.list.iter().filter_map(|token| match token.kind {
            TokenKind::Name(Symbol(id)) => Some(id + 1),
            _ => None,
        });
        let classes = (0..words.max().unwrap_or(0)).map(|id| WordClass::of(names.text(Symbol(id)))).collect();
        let size = raw.list.len();
        let places = || Vec::with_capacity(size);
        let mut reader = Reader {
            out: TokenIndex {
                names,
                classes,
                list: Vec::with_capacity(size),
                partners: places(),
                parents: places(),
                heads: places(),
                angles: places(),
                paths: places(),
                braces: places(),
                calls: Vec::with_capacity(size),
                blocks: HashMap::default(),
            },
            open: Vec::new(),
            seen: Vec::with_capacity(size),
            squares: Vec::with_capacity(size),
            last_square: NONE,
            last_assign: NONE,
            frames: Vec::new(),
            frame: Vec::new(),
        };
        let masked = unit.text.as_bytes();
        let mut k = 0;
        while k < size {
            let mut token = raw.list[k];
            k += 1;
            if matches!(token.kind, TokenKind::Text | TokenKind::Char)
                && masked[token.at as usize].is_ascii_whitespace()
            {
                continue;
            }
            if token.kind == TokenKind::Op(Op::Greater) {
                if let Some((op @ (Op::GreaterEqual | Op::ShiftRightAssign), count)) = raw.operator(k as u32 - 1) {
                    k += count as usize - 1;
                    token = Token { end: raw.list[k - 1].end, kind: TokenKind::Op(op), ..token };
                }
            }
            reader.add(token);
        }
        reader.out
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub fn get(&self, i: usize) -> Option<Token> {
        self.list.get(i).copied()
    }

    pub fn count_before(&self, at: usize) -> usize {
        self.list.partition_point(|token| (token.at as usize) < at)
    }

    pub fn at(&self, i: usize) -> usize {
        self.list.get(i).map_or_else(|| self.last_end(), |token| token.at as usize)
    }

    pub fn end(&self, i: usize) -> usize {
        self.list.get(i).map_or_else(|| self.last_end(), |token| token.end as usize)
    }

    fn last_end(&self) -> usize {
        self.list.last().map_or(0, |token| token.end as usize)
    }

    pub fn text<'u>(&self, unit: &'u Unit, i: usize) -> &'u str {
        self.list.get(i).map_or("", |token| &unit.source_text[token.at as usize..token.end as usize])
    }

    pub fn line(&self, unit: &Unit, i: usize) -> usize {
        unit.line_of(self.at(i))
    }

    pub fn word(&self, i: usize) -> Option<Symbol> {
        match self.list.get(i)?.kind {
            TokenKind::Name(word) => Some(word),
            _ => None,
        }
    }

    pub fn op(&self, i: usize) -> Option<Op> {
        match self.list.get(i)?.kind {
            TokenKind::Op(op) => Some(op),
            _ => None,
        }
    }

    pub fn is(&self, i: usize, op: Op) -> bool {
        self.op(i) == Some(op)
    }

    pub fn is_word(&self, i: usize, word: Symbol) -> bool {
        self.word(i) == Some(word)
    }

    pub fn is_number(&self, i: usize) -> bool {
        self.list.get(i).is_some_and(|token| token.kind == TokenKind::Number)
    }

    pub fn is_literal(&self, i: usize) -> bool {
        self.list.get(i).is_some_and(|token| matches!(token.kind, TokenKind::Text | TokenKind::Char))
    }

    pub fn has_class(&self, i: usize, class: WordClass) -> bool {
        self.word(i).is_some_and(|word| self.symbol_has_class(word, class))
    }

    pub fn symbol_has_class(&self, word: Symbol, class: WordClass) -> bool {
        self.classes.get(word.0 as usize).is_some_and(|known| known.0 & class.0 != 0)
    }

    pub fn name(&self, i: usize) -> Option<Symbol> {
        self.word(i).filter(|&word| !self.symbol_has_class(word, WordClass::KEYWORD))
    }

    pub fn is_name(&self, i: usize) -> bool {
        self.name(i).is_some()
    }

    pub fn partner(&self, i: usize) -> Option<usize> {
        some(*self.partners.get(i)?)
    }

    pub fn path_end(&self, i: usize) -> usize {
        let mut end = i;
        loop {
            let next = self.angle(end + 1).filter(|_| self.is(end + 1, Op::Less)).unwrap_or(end) + 1;
            if !self.is(next, Op::Scope) || !self.is_name(next + 1) {
                return end;
            }
            end = next + 1;
        }
    }

    fn declarator_star(&self, open: usize) -> Option<usize> {
        let star = self.is(open, Op::OpenParen).then(|| {
            (open + 1..).find(|&k| !self.is(k, Op::Scope) && !(self.is_name(k) && self.is(k + 1, Op::Scope)))
        })??;
        self.is_any(star, &[Op::Star, Op::Amp, Op::And]).then_some(star)
    }

    fn typedef_names(&self, typedef: usize) -> (Vec<Symbol>, usize) {
        let (mut out, mut last, mut k) = (Vec::new(), None, typedef + 1);
        while k < self.len() && !self.is(k, Op::Semicolon) {
            let mut end = self.partner(k);
            if self.is(k, Op::Comma) {
                out.extend(last.take());
            } else if let Some(star) = self.declarator_star(k) {
                last = (star..end.unwrap_or(k)).find_map(|at| self.name(at)).or(last);
            } else if self.is(k, Op::Less) {
                end = self.angle(k);
            } else {
                last = self.name(k).or(last);
            }
            k = end.filter(|&end| end > k).unwrap_or(k) + 1;
        }
        out.extend(last);
        (out, k)
    }

    pub fn parent(&self, i: usize) -> Option<usize> {
        some(*self.parents.get(i)?)
    }

    pub fn head(&self, i: usize) -> usize {
        self.heads.get(i).map_or(i, |&head| head as usize)
    }

    pub fn angle(&self, i: usize) -> Option<usize> {
        some(*self.angles.get(i)?)
    }

    /// The `>` of the list behind the `template` at `i`, also if a default argument stands in it.
    pub fn template_end(&self, i: usize) -> Option<usize> {
        let (mut depth, mut k) = (0, i + 1);
        loop {
            match self.op(k) {
                Some(Op::Less) => depth += 1,
                Some(Op::Greater) => depth -= 1,
                Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => k = self.partner(k)?,
                Some(Op::Semicolon) => return None,
                _ if k >= self.len() => return None,
                _ => {}
            }
            if depth <= 0 {
                return (k > i + 1).then_some(k);
            }
            k += 1;
        }
    }

    /// `T (*p)`, `T (&r)` or `T (S::*p)`: these parentheses hold a name, no parameters.
    pub fn holds_declarator(&self, open: usize) -> bool {
        let mut k = open + 1;
        while self.is_name(k) && self.is(k + 1, Op::Scope) {
            k += 2;
        }
        self.is(k, Op::Star) || k == open + 1 && self.is_any(k, &[Op::Amp, Op::And])
    }

    pub fn path_start(&self, i: usize) -> usize {
        self.paths.get(i).map_or(i, |&start| start as usize)
    }

    pub fn block(&self, brace: usize) -> Option<Block> {
        self.blocks.get(&(brace as u32)).copied()
    }

    pub fn blocks(&self) -> impl Iterator<Item = (usize, Block)> + '_ {
        (0..self.len()).filter(|&i| self.is(i, Op::OpenBrace)).filter_map(|i| Some((i, self.block(i)?)))
    }

    pub fn context(&self, i: usize) -> Block {
        self.braces.get(i).and_then(|&brace| self.blocks.get(&brace)).copied().unwrap_or(Block::File)
    }

    pub fn is_certain_call(&self, paren: usize) -> bool {
        self.calls.get(paren).copied().unwrap_or(false)
    }

    pub fn ends_operand(&self, i: usize) -> bool {
        self.is_number(i) || self.is_literal(i) || self.is_name(i) || self.has_class(i, WordClass::VALUE)
    }

    pub fn starts_operand(&self, i: usize) -> bool {
        self.is_number(i)
            || self.is_literal(i)
            || self.word(i).is_some_and(|word| {
                !self.symbol_has_class(word, WordClass::OPERATOR) && !self.symbol_has_class(word, WordClass::NO_OPERAND)
            })
    }

    pub fn described(&self, unit: &Unit, i: usize) -> &'static str {
        if self.is_literal(i) {
            "string"
        } else if self.is_number(i) {
            if self.text(unit, i).contains('.') {
                "float"
            } else {
                "integer"
            }
        } else if self.has_class(i, WordClass::KEYWORD) {
            "keyword"
        } else {
            "identifier"
        }
    }

    fn is_any(&self, i: usize, ops: &[Op]) -> bool {
        self.op(i).is_some_and(|op| ops.contains(&op))
    }

    pub fn is_any_word(&self, i: usize, words: &[Symbol]) -> bool {
        self.word(i).is_some_and(|word| words.contains(&word))
    }
}

const STARTS: [Op; 5] = [Op::Semicolon, Op::OpenBrace, Op::CloseBrace, Op::OpenParen, Op::OpenBracket];
const BEHIND_VALUE: [Op; 22] = [
    Op::Greater,
    Op::ShiftLeft,
    Op::ShiftRight,
    Op::Spaceship,
    Op::And,
    Op::Caret,
    Op::Comma,
    Op::Dot,
    Op::Arrow,
    Op::Question,
    Op::Colon,
    Op::Assign,
    Op::Plus,
    Op::Slash,
    Op::Percent,
    Op::Equal,
    Op::NotEqual,
    Op::Less,
    Op::LessEqual,
    Op::GreaterEqual,
    Op::Or,
    Op::Pipe,
];
const CLOSES: [Op; 2] = [Op::CloseParen, Op::CloseBracket];
const IN_ANGLES: [Op; 6] = [Op::Comma, Op::Scope, Op::Star, Op::Amp, Op::And, Op::Ellipsis];
const BEFORE_CALL: [Op; 24] = [
    Op::Assign,
    Op::Plus,
    Op::Minus,
    Op::Slash,
    Op::Percent,
    Op::Not,
    Op::Equal,
    Op::NotEqual,
    Op::LessEqual,
    Op::GreaterEqual,
    Op::And,
    Op::Or,
    Op::Question,
    Op::ShiftLeft,
    Op::PlusAssign,
    Op::MinusAssign,
    Op::StarAssign,
    Op::SlashAssign,
    Op::PercentAssign,
    Op::AmpAssign,
    Op::PipeAssign,
    Op::CaretAssign,
    Op::ShiftLeftAssign,
    Op::ShiftRightAssign,
];

impl Reader {
    fn add(&mut self, token: Token) {
        let i = self.out.list.len();
        let before = i.wrapping_sub(1);
        self.out.list.push(token);
        self.out.partners.push(NONE);
        self.out.angles.push(NONE);
        self.out.calls.push(false);

        let closed = self.out.is(before, Op::CloseBrace).then(|| self.out.partner(before)).flatten();
        // In a list every entry has its own head: rules walk back to it from each token.
        let ends_entry = self.out.is(i, Op::Comma)
            && self.open.last().is_some_and(|&list| self.out.block(list as usize) == Some(Block::Init));
        let value = closed.filter(|&open| {
            self.out.block(open) == Some(Block::Init)
                && (self.out.is_any(i, &BEHIND_VALUE) && !ends_entry
                    || self.out.is_word(self.out.head(open), Symbol::TEMPLATE))
        });
        let (head, seen) = if let Some(open) = value {
            (self.out.heads[open], self.seen[open])
        } else if i == 0 || self.out.is_any(before, &STARTS) {
            (i as u32, 0)
        } else if let (true, Some(open)) = (self.out.is_any(before, &CLOSES), self.out.partner(before)) {
            (self.out.heads[open], self.seen[open])
        } else {
            (self.out.heads[before], self.seen[before] | self.level_word(before))
        };
        self.out.heads.push(head);
        self.seen.push(seen);
        self.squares.push(self.last_square);

        let path = if !self.out.is(before, Op::Scope) {
            i as u32
        } else if self.out.is_name(i.wrapping_sub(2)) || self.out.is_any_word(i.wrapping_sub(2), &NAMES_TOO) {
            self.out.paths[i - 2]
        } else {
            before as u32
        };
        self.out.paths.push(path);

        if self.ends_angles(i) {
            self.frame.clear();
        }
        let TokenKind::Op(op) = token.kind else {
            self.place();
            if token.kind == TokenKind::Other {
                self.frame.clear();
            }
            return;
        };
        if matches!(op, Op::CloseParen | Op::CloseBracket | Op::CloseBrace) {
            self.close(i, op);
        }
        self.place();
        match op {
            Op::OpenParen | Op::OpenBracket | Op::OpenBrace => {
                if op == Op::OpenParen {
                    self.out.calls[i] = self.certain_call(i);
                }
                if op == Op::OpenBrace {
                    let block = self.classify(i);
                    self.out.blocks.insert(i as u32, block);
                    self.frame.clear();
                }
                self.open.push(i as u32);
                self.frames.push(std::mem::take(&mut self.frame));
            }
            Op::Less => self.frame.push(i as u32),
            Op::Greater => {
                if let Some(open) = self.frame.pop() {
                    self.out.angles[open as usize] = i as u32;
                    self.out.angles[i] = open;
                }
            }
            _ if IN_ANGLES.contains(&op) => {}
            Op::CloseParen | Op::CloseBracket if self.out.partners[i] != NONE => {}
            _ => self.frame.clear(),
        }
        match op {
            Op::Assign => self.last_assign = i as u32,
            Op::CloseBracket => self.last_square = i as u32,
            _ => {}
        }
    }

    fn ends_angles(&self, i: usize) -> bool {
        const SUFFIXES: [Op; 3] = [Op::Star, Op::Amp, Op::And];
        const AFTER_SUFFIX: [Op; 6] = [Op::Greater, Op::Comma, Op::Star, Op::Amp, Op::And, Op::Ellipsis];
        self.out.is_any(i.wrapping_sub(1), &SUFFIXES)
            && !self.out.is_any(i.wrapping_sub(2), &[Op::Less, Op::Comma])
            && !self.out.is_any(i, &AFTER_SUFFIX)
            && !self.out.is_word(i, Symbol::CONST)
    }

    fn level_word(&self, i: usize) -> u8 {
        match self.out.word(i) {
            Some(Symbol::NAMESPACE) => NAMESPACE_WORD,
            Some(Symbol::ENUM) => ENUM_WORD,
            Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::INTERFACE | Symbol::PROPERTY) => TYPE_WORD,
            Some(Symbol::OPERATOR) => OPERATOR_WORD,
            Some(Symbol::REQUIRES) => REQUIRES_WORD,
            _ => 0,
        }
    }

    fn close(&mut self, i: usize, op: Op) {
        let wanted = match op {
            Op::CloseParen => Op::OpenParen,
            Op::CloseBracket => Op::OpenBracket,
            _ => Op::OpenBrace,
        };
        let Some(&open) = self.open.last() else { return };
        if !self.out.is(open as usize, wanted) {
            return;
        }
        self.open.pop();
        self.out.partners[open as usize] = i as u32;
        self.out.partners[i] = open;
        self.frame = self.frames.pop().unwrap_or_default();
    }

    fn place(&mut self) {
        let parent = self.open.last().copied().unwrap_or(NONE);
        self.out.parents.push(parent);
        let brace = match some(parent) {
            Some(open) if !self.out.is(open, Op::OpenBrace) => self.out.braces[open],
            _ => parent,
        };
        self.out.braces.push(brace);
    }

    fn is_type(&self, from: usize, to: usize) -> bool {
        let out = &self.out;
        let (mut k, mut depth, mut ended) = (from, 0, false);
        while k < to && !out.is_word(k, Symbol::REQUIRES) {
            match out.op(k) {
                Some(Op::Less) => depth += 1,
                Some(Op::Greater) => depth -= 1,
                Some(Op::ShiftRight) => depth -= 2,
                Some(Op::Scope | Op::Star | Op::Amp | Op::And | Op::OpenParen | Op::OpenBracket) => {}
                Some(_) if depth <= 0 => return false,
                None if depth <= 0 && ended && out.is_name(k) => return false,
                _ => {}
            }
            ended = !out.is(k, Op::Scope)
                && !out.is_any_word(k, &[Symbol::TYPENAME, Symbol::STRUCT, Symbol::CLASS, Symbol::CONST]);
            k = out.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
        }
        from < to && depth <= 0
    }

    fn is_tail(&self, k: usize) -> bool {
        const AFTER_HEAD: [Symbol; 8] = [
            Symbol::CONST,
            Symbol::VOLATILE,
            Symbol::NOEXCEPT,
            Symbol::OVERRIDE,
            Symbol::FINAL,
            Symbol::MUTABLE,
            Symbol::CONSTEXPR,
            Symbol::CONSTEVAL,
        ];
        self.out.is_any(k, &[Op::Amp, Op::And]) || self.out.is_any_word(k, &AFTER_HEAD)
    }

    /// `auto f(T a)` or `[](T a)` in front of `arrow`, but not `m.find(a)`.
    fn ends_parameters(&self, arrow: usize, first: usize) -> bool {
        let out = &self.out;
        let before = |close: usize| out.partner(close).map(|open| open.wrapping_sub(1));
        let (mut close, mut name) = (arrow, None);
        while close > first {
            close -= 1;
            name = before(close).filter(|_| out.is(close, Op::CloseParen));
            match name.filter(|&name| out.is_word(name, Symbol::NOEXCEPT)) {
                Some(word) => close = word,
                None if self.is_tail(close) => {}
                None => break,
            }
        }
        let name = name.unwrap_or(close);
        let name = out.angle(name).filter(|_| out.is(name, Op::Greater)).map_or(name, |open| open.wrapping_sub(1));
        if out.is(name, Op::CloseBracket) {
            return before(name).is_some_and(|value| !out.is_name(value) && !out.is_any(value, &CLOSES));
        }
        let declared = (first..name).rev().find(|&k| out.is_word(k, Symbol::AUTO));
        declared.is_some_and(|auto| !(auto..name).any(|k| out.is(k, Op::Assign)))
    }

    fn head_close(&self, i: usize, first: usize) -> Option<usize> {
        const IN_TYPE: [Op; 6] = [Op::Scope, Op::Star, Op::Amp, Op::And, Op::OpenParen, Op::OpenBracket];
        let out = &self.out;
        let has_condition = self.seen[i] & REQUIRES_WORD != 0;
        let (mut end, mut k, mut depth) = (i, i - 1, 0);
        while k > first {
            match out.op(k) {
                Some(Op::CloseParen | Op::CloseBracket) => k = out.partner(k).unwrap_or(k),
                Some(Op::Arrow) => {
                    if self.is_type(k + 1, i) && self.ends_parameters(k, first) {
                        end = k;
                    }
                    break;
                }
                Some(Op::Greater) => depth += 1,
                Some(Op::ShiftRight) => depth += 2,
                Some(Op::Less) => depth -= 1,
                Some(op) if depth <= 0 && !has_condition && !IN_TYPE.contains(&op) => break,
                _ => {}
            }
            k = k.saturating_sub(1);
        }
        k = end - 1;
        while k > first && !out.is_any(k, &CLOSES) && (has_condition || self.is_tail(k)) {
            k -= 1;
        }
        let mut tail = (k + 1..end).take_while(|&n| !out.is_word(n, Symbol::REQUIRES));
        (out.is_any(k, &CLOSES) && out.partner(k).is_some() && tail.all(|n| self.is_tail(n))).then_some(k)
    }

    /// `struct A final : B {` defines a type; `struct A operator+(A a) {` and `struct A a, b{` only name one.
    fn defined(&self, first: usize, i: usize) -> Option<Block> {
        const KINDS: [Symbol; 6] =
            [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::ENUM, Symbol::INTERFACE, Symbol::PROPERTY];
        const SPECIFIERS: [Symbol; 8] = [
            Symbol::STATIC,
            Symbol::CONST,
            Symbol::CONSTEXPR,
            Symbol::INLINE,
            Symbol::EXTERN,
            Symbol::EXPORT,
            Symbol::FRIEND,
            Symbol::TYPEDEF,
        ];
        let out = &self.out;
        let behind = |k: usize| out.partner(k).filter(|&end| end > k).unwrap_or(k) + 1;
        let is_argument = |from: usize| {
            let (mut depth, mut k) = (0, from);
            while k < i {
                depth += match out.op(k) {
                    Some(Op::Less) => 1,
                    Some(Op::Greater) => -1,
                    Some(Op::ShiftRight) => -2,
                    _ => 0,
                };
                k = behind(k);
            }
            depth > 0
        };
        let mut kind = first;
        while kind < i && !out.is_any_word(kind, &KINDS) {
            kind = behind(kind);
        }
        let (word, before, mut k) = (out.word(kind).filter(|_| kind < i)?, kind.wrapping_sub(1), kind + 1);
        let is_free = if NAMES_TOO.contains(&word) {
            out.word(k).is_some()
                && (kind == first
                    || out.is_any_word(before, &SPECIFIERS)
                    || out.is_any(before, &[Op::Colon, Op::CloseBracket, Op::CloseParen]))
        } else {
            kind == first
                || !out.is_any_word(before, &[Symbol::RETURN, Symbol::NEW, Symbol::THROW]) && !out.is(before, Op::Arrow)
        };
        if !is_free {
            return None;
        }
        if word == Symbol::PROPERTY {
            return (k + 1 < i && out.word(i - 1).is_some()).then_some(Block::Type);
        }
        k += usize::from(word == Symbol::ENUM && out.is_any_word(k, &[Symbol::CLASS, Symbol::STRUCT]));
        while out.is(k, Op::OpenBracket) || out.is_word(k, Symbol::ALIGNAS) {
            k = behind(k + usize::from(out.is_word(k, Symbol::ALIGNAS)));
        }
        let block = if word == Symbol::ENUM { Block::Enum } else { Block::Type };
        if out.word(k).is_some() {
            k += 1;
            loop {
                if out.is(k, Op::Scope) {
                    k += 2;
                } else if out.is(k, Op::Less) {
                    let Some(end) = out.angle(k) else { return (!is_argument(k)).then_some(block) };
                    k = end + 1;
                } else {
                    break;
                }
            }
            k += usize::from(out.is_word(k, Symbol::FINAL));
        }
        (k == i || out.is(k, Op::Colon) && !is_argument(k)).then_some(block)
    }

    fn classify(&self, i: usize) -> Block {
        let out = &self.out;
        let (mut first, words, last) = (out.head(i), self.seen[i], i.wrapping_sub(1));
        let since = |place: u32, start: usize| some(place).is_some_and(|place| place >= start);
        while out.is_any_word(first, &[Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED])
            && out.is(first + 1, Op::Colon)
        {
            first += 2;
        }
        let close = if first < i { self.head_close(i, first) } else { None };
        let open = close.and_then(|close| out.partner(close));
        let is_name = |k: usize| {
            out.is_name(k) || out.is_any_word(k, &NAMES_TOO) || out.is_any_word(k, &[Symbol::OVERRIDE, Symbol::FINAL])
        };
        let named = close.is_some_and(|close| out.is(close, Op::CloseParen))
            && open.is_some_and(|open| is_name(open.wrapping_sub(1)) && !out.holds_declarator(open));
        let mut declared = first;
        while let Some(end) = out.is_word(declared, Symbol::TEMPLATE).then(|| out.template_end(declared)).flatten() {
            declared = end + 1;
        }
        let assigns = since(self.last_assign, declared);
        if out.is_word(last, Symbol::REQUIRES) {
            return Block::Init;
        }
        if words & NAMESPACE_WORD != 0 {
            return Block::Namespace;
        }
        if words & (ENUM_WORD | TYPE_WORD) != 0 && !named && !assigns {
            if let Some(block) = self.defined(declared, i) {
                return block;
            }
        }
        let outer = out.parent(i).map(|up| out.block(up).unwrap_or(Block::Init));
        if first >= i || out.is_any(last, &[Op::Semicolon, Op::OpenBrace, Op::CloseBrace, Op::Colon]) {
            let after_list = out.is(last, Op::CloseBrace)
                && out.partner(last).is_some_and(|open| out.block(open) == Some(Block::Init));
            return match outer {
                Some(Block::Init) => Block::Init,
                None | Some(Block::Namespace | Block::Type) if after_list => Block::Function,
                _ => Block::Block,
            };
        }
        if out.is(last, Op::FatArrow)
            || out.is_any_word(last, &[Symbol::ELSE, Symbol::DO, Symbol::TRY, Symbol::DEFER, Symbol::CONSTEVAL])
        {
            return Block::Control;
        }
        if first == last
            && outer == Some(Block::Type)
            && out.word(last).is_some_and(|word| ["get", "set"].contains(&out.names.text(word)))
        {
            return Block::Function;
        }
        let (Some(close), Some(open)) = (close, open) else {
            return Block::Init;
        };
        let (q, behind) = (open.wrapping_sub(1), open.wrapping_sub(2));
        let either = |yes: bool, block: Block| if yes { block } else { Block::Init };
        if out.is(close, Op::CloseBracket) {
            if out.is(q, Op::CloseParen) {
                return either(out.is(behind, Op::CloseParen), Block::Function);
            }
            let value = out.is_name(q)
                || out.has_class(q, WordClass::BUILTIN)
                || out.is_any(q, &[Op::CloseBracket, Op::Greater]);
            return either(!value, Block::Lambda);
        }
        if let Some(square) = out.partner(q).filter(|_| out.is(q, Op::CloseBracket)) {
            let b = square.wrapping_sub(1);
            if out.is_any_word(b, &[Symbol::OPERATOR, Symbol::NEW, Symbol::DELETE]) {
                return Block::Function;
            }
            return either(!out.is_name(b) && !out.is_any(b, &CLOSES), Block::Lambda);
        }
        if out.is(q, Op::Greater) && since(self.squares[open], first) {
            return Block::Lambda;
        }
        const CONTROL: [Symbol; 6] =
            [Symbol::IF, Symbol::WHILE, Symbol::FOR, Symbol::SWITCH, Symbol::CATCH, Symbol::CONSTEXPR];
        if out.is_any_word(q, &CONTROL) {
            return Block::Control;
        }
        if let Some(inner) = out.partner(q).filter(|_| out.is(q, Op::CloseParen)) {
            let takes = out.partner(behind).filter(|_| out.is(behind, Op::CloseParen));
            let function = takes.is_some_and(|open| !out.is(open.wrapping_sub(1), Op::CloseParen))
                || out.is_word(inner.wrapping_sub(1), Symbol::OPERATOR);
            return either(function, Block::Function);
        }
        if out.is_word(q, Symbol::REQUIRES) {
            const BEFORE_REQUIRES: [Symbol; 5] =
                [Symbol::CONST, Symbol::VOLATILE, Symbol::NOEXCEPT, Symbol::OVERRIDE, Symbol::FINAL];
            let trailing =
                out.is_any(behind, &[Op::CloseParen, Op::Amp, Op::And]) || out.is_any_word(behind, &BEFORE_REQUIRES);
            return either(trailing, Block::Function);
        }
        let is_constrained = words & REQUIRES_WORD != 0 && out.is_any(q, &[Op::And, Op::Or]);
        let function = named
            || is_constrained
            || out.is_word(behind, Symbol::OPERATOR)
            || out.is_word(q, Symbol::NOEXCEPT)
            || out.is(q, Op::Greater)
            || out.is_any(q, &[Op::Amp, Op::Star, Op::And]) && words & OPERATOR_WORD != 0;
        either(function, Block::Function)
    }

    fn certain_call(&self, paren: usize) -> bool {
        const CASTS: [Symbol; 4] =
            [Symbol::STATIC_CAST, Symbol::REINTERPRET_CAST, Symbol::CONST_CAST, Symbol::DYNAMIC_CAST];
        let out = &self.out;
        let last = paren.wrapping_sub(1);
        let start = if out.is_name(last) {
            out.path_start(last)
        } else {
            let Some(open) = out.angle(last).filter(|&open| open > 0 && out.is(last, Op::Greater)) else {
                return false;
            };
            if out.is_any_word(open - 1, &CASTS) {
                return true;
            }
            out.path_start(open - 1)
        };
        let before = start.wrapping_sub(1);
        if out.is(before, Op::Dot) {
            return true;
        }
        if out.is(before, Op::Arrow) {
            return !out.is(start.wrapping_sub(2), Op::CloseParen);
        }
        let context = out.context(paren);
        if matches!(context, Block::File | Block::Namespace | Block::Type | Block::Enum) {
            return out.is(before, Op::Assign);
        }
        if out.is_any(before, &BEFORE_CALL)
            || out.is_any_word(before, &[Symbol::RETURN, Symbol::THROW, Symbol::CASE, Symbol::ELSE, Symbol::DO])
        {
            return true;
        }
        match out.op(before) {
            Some(Op::Semicolon | Op::OpenBrace) => true,
            Some(Op::CloseBrace) => context != Block::Init,
            Some(op @ (Op::OpenParen | Op::Comma)) => match out.parent(start) {
                Some(up) if out.is(up, Op::OpenParen) => {
                    out.is_certain_call(up)
                        || op == Op::OpenParen
                            && out.is_any_word(up.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE, Symbol::SWITCH])
                }
                Some(up) => out.block(up) == Some(Block::Init),
                None => false,
            },
            Some(Op::CloseParen) => out.partner(before).is_some_and(|open| {
                out.is_any_word(open.wrapping_sub(1), &[Symbol::IF, Symbol::WHILE, Symbol::FOR, Symbol::SWITCH])
            }),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Passing {
    Value,
    Pointer,
    Reference,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Returned {
    pub name: Option<Symbol>,
    pub passing: Passing,
}

#[derive(Default)]
pub struct Facts {
    known: Vec<u8>,
    pub returns: HashMap<Symbol, Vec<Returned>>,
    pub enums: HashMap<Symbol, Vec<Symbol>>,
    pub opened: Vec<Symbol>,
    pub has_main: bool,
    pub is_open: bool,
    pub has_import: bool,
    dead: SpanIndex,
    generic: SpanIndex,
    loose: SpanIndex,
}

const TYPE: u8 = 1;
const SPACE: u8 = 2;
const VALUE: u8 = 4;
const NUMBER: u8 = 8;
const OTHER_VALUE: u8 = 16;
const SINGLE_STRUCT: u8 = 32;

impl Facts {
    pub fn of(unit: &Unit) -> &Facts {
        unit.cached(|| Facts::build(unit, TokenIndex::of(unit)))
    }

    pub fn is_complete(&self) -> bool {
        self.has_main && !self.is_open
    }

    pub fn is_type(&self, name: Symbol) -> bool {
        self.has(name, TYPE)
    }

    pub fn is_space(&self, name: Symbol) -> bool {
        self.has(name, SPACE)
    }

    pub fn is_value(&self, name: Symbol) -> bool {
        self.has(name, VALUE)
    }

    pub fn is_number(&self, name: Symbol) -> bool {
        self.has(name, NUMBER) && !self.has(name, OTHER_VALUE | TYPE)
    }

    pub fn is_single_struct(&self, name: Symbol) -> bool {
        self.has(name, SINGLE_STRUCT)
    }

    pub fn in_dead_code(&self, at: usize) -> bool {
        in_span(&self.dead, at)
    }

    pub fn in_template(&self, at: usize) -> bool {
        in_span(&self.generic, at)
    }

    pub fn in_generic_lambda(&self, at: usize) -> bool {
        in_span(&self.loose, at)
    }

    fn build(unit: &Unit, tokens: &TokenIndex) -> Facts {
        let has_main = super::has_entry_point(unit);
        let mut out = Facts { known: vec![0; tokens.classes.len()], has_main, ..Facts::default() };
        out.read_spans(unit);
        out.read_types(tokens);
        out.read_values(tokens);
        out.read_enums(tokens);
        out.read_spaces(tokens);
        for (name, count) in type_definition_counts(&unit.text) {
            if count == 1 {
                out.mark(tokens.names.find(name), SINGLE_STRUCT);
            }
        }
        out
    }

    fn has(&self, name: Symbol, bits: u8) -> bool {
        self.known.get(name.0 as usize).is_some_and(|known| known & bits != 0)
    }

    fn mark(&mut self, name: Option<Symbol>, bits: u8) {
        if let Some(known) = name.and_then(|name| self.known.get_mut(name.0 as usize)) {
            *known |= bits;
        }
    }

    fn read_spans(&mut self, unit: &Unit) {
        let text = &unit.text;
        let called = &called_bodies(unit).called;
        let mut dead = unevaluated_spans(text);
        dead.extend(constexpr_arms(text).iter().filter(|arm| arm.live == Some(false)).map(|arm| (arm.start, arm.end)));
        let mut generic = Vec::new();
        for (k, body) in generic_bodies(unit).iter().enumerate() {
            generic.push((body.open, body.close));
            if !called.contains(&k) {
                dead.push((body.open, body.close));
            }
        }
        let mut loose = Vec::new();
        for lambda in lambda_definitions(text, 0, text.len()).into_iter().filter(|lambda| lambda.generic) {
            dead.push((lambda.body, lambda.stop));
            loose.push((lambda.start, lambda.stop));
        }
        self.dead = span_index(merge_spans(dead));
        self.generic = span_index(merge_spans(generic));
        self.loose = span_index(merge_spans(loose));
    }

    fn read_types(&mut self, tokens: &TokenIndex) {
        let (mut template_end, mut typedef_end, mut alias) = (0, 0, Alias::default());
        for i in 0..tokens.len() {
            match tokens.word(i) {
                Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::ENUM | Symbol::INTERFACE) => {
                    let mut j = i + 1;
                    while tokens.is_any_word(j, &[Symbol::STRUCT, Symbol::CLASS, Symbol::ALIGNAS]) {
                        let aligned = tokens.is_word(j, Symbol::ALIGNAS) && tokens.is(j + 1, Op::OpenParen);
                        j = tokens.partner(j + 1).filter(|_| aligned).unwrap_or(j) + 1;
                    }
                    self.mark(tokens.word(j), TYPE);
                    self.mark(tokens.word(tokens.path_end(j)), TYPE);
                }
                Some(Symbol::TYPENAME | Symbol::CONCEPT) if !tokens.is(i + 2, Op::Scope) => {
                    self.mark(tokens.word(i + 1), TYPE);
                }
                Some(Symbol::USING) if !tokens.is_any_word(i + 1, &[Symbol::NAMESPACE, Symbol::ENUM]) => {
                    let mut j = i + 1;
                    while tokens.is(j + 1, Op::Scope) {
                        j += 2;
                    }
                    self.mark(tokens.word(j), TYPE);
                }
                Some(Symbol::DELEGATE) => self.mark(alias.name(tokens, i), TYPE),
                Some(Symbol::TYPEDEF) if i >= typedef_end => {
                    let (names, end) = tokens.typedef_names(i);
                    names.into_iter().for_each(|name| self.mark(Some(name), TYPE));
                    typedef_end = end;
                }
                Some(Symbol::NAMESPACE) => {
                    let mut j = i + 1;
                    while tokens.is_name(j) {
                        self.mark(tokens.word(j), SPACE);
                        if !tokens.is(j + 1, Op::Scope) {
                            break;
                        }
                        j += 2;
                    }
                }
                Some(Symbol::TEMPLATE) if i >= template_end && tokens.is(i + 1, Op::Less) => {
                    let (mut depth, mut j) = (1, i + 2);
                    while depth > 0
                        && j < tokens.len()
                        && !tokens.is_any(j, &[Op::Semicolon, Op::OpenBrace, Op::CloseBrace])
                    {
                        depth += i32::from(tokens.is(j, Op::Less)) - i32::from(tokens.is(j, Op::Greater));
                        let is_named = tokens.is_any(j + 1, &[Op::Comma, Op::Greater, Op::Assign])
                            && !tokens.is_any(j - 1, &[Op::Assign, Op::Scope]);
                        if depth == 1 && is_named {
                            self.mark(tokens.word(j), TYPE);
                        }
                        j += 1;
                    }
                    template_end = j;
                }
                None if tokens.is(i, Op::Ellipsis) => self.mark(tokens.name(i + 1), TYPE),
                _ => {}
            }
        }
    }

    fn read_values(&mut self, tokens: &TokenIndex) {
        const AFTER_VALUE: [Op; 7] =
            [Op::Assign, Op::Semicolon, Op::Comma, Op::CloseParen, Op::OpenBracket, Op::OpenBrace, Op::Colon];
        const BEFORE_VALUE: [Op; 6] = [Op::Star, Op::Amp, Op::And, Op::Greater, Op::OpenBracket, Op::Comma];
        for i in 0..tokens.len() {
            if tokens.is(i, Op::OpenParen) && tokens.context(i) != Block::Init {
                self.read_return(tokens, i);
            }
            let Some(name) = tokens.name(i) else { continue };
            let before = i.wrapping_sub(1);
            let typed = tokens.word(before).is_some_and(|word| !tokens.symbol_has_class(word, WordClass::STATEMENT));
            let deduced = tokens.is(before, Op::CloseParen)
                && tokens.partner(before).is_some_and(|open| tokens.is_word(open.wrapping_sub(1), Symbol::DECLTYPE));
            if !tokens.is_any(i + 1, &AFTER_VALUE) || !typed && !deduced && !tokens.is_any(before, &BEFORE_VALUE) {
                continue;
            }
            self.mark(Some(name), VALUE);
            let behind = i.wrapping_sub(2);
            let is_type = tokens.is(behind, Op::Greater)
                || tokens.has_class(behind, WordClass::BUILTIN)
                || tokens.word(behind).is_some_and(|word| self.is_type(word));
            if tokens.is(before, Op::And) && !is_type {
                continue;
            }
            let plain = !tokens.is_any(i + 1, &[Op::OpenBracket, Op::Colon]);
            let from_literal = tokens.is_word(before, Symbol::AUTO)
                && tokens.is(i + 1, Op::Assign)
                && tokens.is_number(i + 2)
                && tokens.is_any(i + 3, &[Op::Semicolon, Op::Comma]);
            let number = tokens.has_class(before, WordClass::NUMBER) && plain || from_literal;
            self.mark(Some(name), if number { NUMBER } else { OTHER_VALUE });
        }
    }

    fn read_return(&mut self, tokens: &TokenIndex, paren: usize) {
        let Some(name) = paren.checked_sub(1).and_then(|last| tokens.name(last)) else {
            return;
        };
        let (mut k, mut passing) = (tokens.path_start(paren - 1).wrapping_sub(1), None);
        loop {
            let found = match tokens.op(k) {
                Some(Op::Star) => Passing::Pointer,
                Some(Op::Amp | Op::And) => Passing::Reference,
                _ if tokens.is_word(k, Symbol::CONST) => {
                    k = k.wrapping_sub(1);
                    continue;
                }
                _ => break,
            };
            passing.get_or_insert(found);
            k = k.wrapping_sub(1);
        }
        let kind = tokens.word(k).filter(|&word| {
            !tokens.symbol_has_class(word, WordClass::STATEMENT)
                && !tokens.symbol_has_class(word, WordClass::OPERATOR)
                && ![Symbol::NEW, Symbol::DELETE, Symbol::SIZEOF].contains(&word)
        });
        if kind.is_none() && !tokens.is(k, Op::Greater) {
            return;
        }
        let returned = Returned { name: kind, passing: passing.unwrap_or(Passing::Value) };
        let all = self.returns.entry(name).or_default();
        if !all.contains(&returned) {
            all.push(returned);
        }
    }

    fn read_enums(&mut self, tokens: &TokenIndex) {
        let (mut counts, mut alias) = (HashMap::<Symbol, u32>::default(), Alias::default());
        let (mut body_end, mut typedef_end) = (0, 0);
        for i in 0..tokens.len() {
            let Some(word) = tokens.word(i) else { continue };
            let name = match word {
                Symbol::TYPEDEF if i >= typedef_end => {
                    let (names, end) = tokens.typedef_names(i);
                    names.into_iter().for_each(|name| *counts.entry(name).or_default() += 1);
                    typedef_end = end;
                    continue;
                }
                Symbol::DELEGATE => alias.name(tokens, i),
                Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::ENUM | Symbol::INTERFACE | Symbol::USING
                    if !tokens.is_word(i.wrapping_sub(1), Symbol::ENUM) =>
                {
                    let scoped = tokens.is_any_word(i + 1, &[Symbol::CLASS, Symbol::STRUCT]);
                    tokens.word(i + 1 + usize::from(scoped))
                }
                _ => continue,
            };
            let Some(name) = name else { continue };
            *counts.entry(name).or_default() += 1;
            if word != Symbol::ENUM || i < body_end || tokens.symbol_has_class(name, WordClass::KEYWORD) {
                continue;
            }
            let mut k = i + 1;
            while k < tokens.len() && !tokens.is_any(k, &[Op::OpenBrace, Op::Semicolon]) {
                k += 1;
            }
            body_end = k;
            let Some(close) = tokens.partner(k).filter(|_| tokens.is(k, Op::OpenBrace)) else {
                continue;
            };
            body_end = close;
            let members = (k + 1..close)
                .filter(|&n| tokens.is_any(n - 1, &[Op::OpenBrace, Op::Comma]))
                .filter_map(|n| tokens.word(n));
            self.enums.insert(name, members.collect());
        }
        self.enums.retain(|name, _| counts.get(name) == Some(&1));
    }

    fn read_spaces(&mut self, tokens: &TokenIndex) {
        let (mut own, mut opened) = (Vec::new(), Vec::new());
        for i in 0..tokens.len() {
            match tokens.word(i) {
                Some(Symbol::NAMESPACE) => {
                    let mut j = i + 1 + usize::from(tokens.is(i + 1, Op::Scope));
                    while tokens.is(j + 1, Op::Scope) {
                        j += 2;
                    }
                    let Some(name) = tokens.word(j) else { continue };
                    if tokens.is(j + 1, Op::OpenBrace) {
                        own.push(name);
                    } else if tokens.is_word(i.wrapping_sub(1), Symbol::USING) {
                        opened.push(name);
                    }
                }
                Some(Symbol::IMPORT) if tokens.head(i) == i => {
                    self.is_open = true;
                    self.has_import = true;
                }
                _ => {}
            }
        }
        own.sort_unstable();
        for name in opened {
            if LISTED_NAMESPACES.contains(tokens.names.text(name)) {
                self.opened.push(name);
            } else if own.binary_search(&name).is_err() {
                self.is_open = true;
            }
        }
        self.opened.sort_unstable();
        self.opened.dedup();
    }
}

#[derive(Default)]
struct Alias {
    from: usize,
    stop: usize,
    name: Option<usize>,
}

impl Alias {
    fn name(&mut self, tokens: &TokenIndex, i: usize) -> Option<Symbol> {
        if i < self.from || i >= self.stop {
            (self.from, self.name) = (i, None);
            let mut j = i + 1;
            while j < tokens.len() && !tokens.is(j, Op::Semicolon) {
                const POINTERS: [Op; 3] = [Op::Star, Op::Amp, Op::And];
                if tokens.is(j, Op::OpenParen) && tokens.is_any(j + 1, &POINTERS) {
                    j += 2;
                    while tokens.is_any(j, &POINTERS) || tokens.is_word(j, Symbol::CONST) {
                        j += 1;
                    }
                    self.name = tokens.is_name(j).then_some(j);
                    break;
                }
                if tokens.is_any(j, &[Op::OpenParen, Op::OpenBracket]) {
                    break;
                }
                if tokens.is_name(j) {
                    self.name = Some(j);
                }
                j = tokens.partner(j).filter(|_| tokens.is(j, Op::OpenBrace)).unwrap_or(j) + 1;
            }
            self.stop = j;
        }
        self.name.filter(|&at| at > i).and_then(|at| tokens.word(at))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(text: &str) -> Unit {
        Unit::new(text, "a.em").expect("readable")
    }

    fn blocks(text: &str) -> Vec<Block> {
        TokenIndex::of(&unit(text)).blocks().map(|(_, block)| block).collect()
    }

    fn place(tokens: &TokenIndex, unit: &Unit, text: &str, nth: usize) -> usize {
        (0..tokens.len()).filter(|&i| tokens.text(unit, i) == text).nth(nth).expect("a token")
    }

    #[test]
    fn numbers_end_before_literals() {
        let unit = unit("void g() { a = 1\"x\"; b; } [[dll(\"k\", \"f\")]] void h();");
        let tokens = TokenIndex::of(&unit);
        let texts: Vec<_> = (0..tokens.len()).map(|i| tokens.text(&unit, i)).collect();
        assert_eq!(texts[5..12], ["a", "=", "1", "\"x\"", ";", "b", ";"]);
        assert_eq!(texts[13..], ["void", "h", "(", ")", ";"]);
    }

    #[test]
    fn kinds_of_blocks() {
        use Block::{Control, Enum, Function, Init, Lambda, Namespace, Type};
        assert_eq!(blocks("namespace a::b { struct S : T { }; enum class e { A }; }"), [Namespace, Type, Enum]);
        assert_eq!(
            blocks("struct alignas(16) S { }; struct S f() const { } enum e g() { }"),
            [Type, Function, Function]
        );
        assert_eq!(
            blocks("void f() { struct S b{1}; class n::S b{1}; struct S final { }; }"),
            [Function, Init, Init, Type]
        );
        assert_eq!(blocks("V override(int64 i) { } struct V final(int64 i) { }"), [Function, Function]);
        assert_eq!(blocks("template<class A, class B = int32> struct P { P(A x) { } };"), [Type, Function]);
        assert_eq!(blocks("template<int32 N = (1 > 2)> int32 f() { } auto a = S<1>{ };"), [Function, Init]);
        assert_eq!(blocks("struct S { void a() && { } void b() const& noexcept { } };"), [Type, Function, Function]);
        assert_eq!(
            blocks("struct S { T& operator[](int32 i) { } void operator()() { } };"),
            [Type, Function, Function]
        );
        assert_eq!(
            blocks("struct S { S() : a{1}, b{} { } S(int32 x) : a(x) { } };"),
            [Type, Init, Init, Function, Function]
        );
        assert_eq!(
            blocks("int64 (*f)(int64) {g}; int64 (*h())[3] { } int64 (*r[2])[3] = {a};"),
            [Init, Function, Init]
        );
        assert_eq!(
            blocks("void f() { S (*p){nullptr}; S (S::*m){nullptr}; int32 (*(*q)(int32))(int32){pick}; } int32 (*f(int32 a))(int32) { }"),
            [Function, Init, Init, Init, Function]
        );
        assert_eq!(blocks("auto f() -> int64 (S::*)(int64) const { }"), [Function]);
        for body in [
            "m.find(1)->second = P{3, 4};",
            "vec2 d = s.me()->pos + vec2{1, 2};",
            "auto d = s.me()->pos * vec2{1, 2};",
            "auto d = s.me()->pos < vec2{1, 2};",
            "auto d = s.me()->ok && vec2{1, 2};",
            "auto d = s.me()->ok ? vec2{1, 2} : a;",
            "if (e.get()->pos == vec2{0, 0}) return;",
            "return a[0]->pos - vec2{1, 2};",
        ] {
            assert_eq!(blocks(&format!("void f() {{ {body} }}")), [Function, Init], "{body}");
        }
        for head in [
            "auto f(int32 a = 1) -> std::vector<int32>",
            "auto S<int32>::f() const noexcept(true) -> std::array<int32, 1 << 2>",
            "template<class T = int32> static constexpr auto f(T a) -> decltype(a.x)",
            "auto operator+(A a, A b) -> A",
            "auto f() const -> const struct A* const",
            "template<class T> auto f(T a) -> typename T::type requires C<T>",
        ] {
            assert_eq!(blocks(&format!("{head} {{ }}")), [Function], "{head}");
        }
        for head in [
            "[] -> A",
            "[]() -> int32",
            "[]<class T>(T a) mutable -> A::B&",
            "[=](A a) noexcept -> A<B>*",
            "[&](A a) mutable noexcept -> A",
        ] {
            assert_eq!(blocks(&format!("void f() {{ auto g = {head} {{ }}; }}")), [Function, Lambda], "{head}");
        }
        assert_eq!(blocks("void f() { auto h = [](int32 a) -> int32 { }; k([] { }); }"), [Function, Lambda, Lambda]);
        assert_eq!(
            blocks("void f() { auto h = [](int32 a) constexpr { }; auto k = [] mutable constexpr -> int32 { }; }"),
            [Function, Lambda, Lambda]
        );
        assert_eq!(blocks("void f() { p = new int32[2]{1, 2}; return (S){1}; }"), [Function, Init, Init]);
        assert_eq!(
            blocks("void f() { if consteval { } else { } for (;;) { } }"),
            [Function, Control, Control, Control]
        );
        assert_eq!(blocks("void f() { match (a) { 1 => { } } { } }"), [Function, Init, Control, Block::Block]);
        assert_eq!(
            blocks("concept C = requires(T a) { { a } -> D; }; void f() requires (C<T>) { }"),
            [Init, Init, Function]
        );
        assert_eq!(blocks("property int32 p { get { } set { } }"), [Type, Function, Function]);
        assert_eq!(
            blocks("struct A { const struct A& operator[](int32 i) const { } struct A operator()(int32 i) { } };"),
            [Type, Function, Function]
        );
        assert_eq!(
            blocks("void f() { struct A a(1), b{2}; struct A c, d{1}, e = {3}, g{4}; const struct A* p{nullptr}; }"),
            [Function, Init, Init, Init, Init, Init]
        );
        assert_eq!(
            blocks("enum E operator+(enum E a, enum E b) { } enum class [[x]] F : uint8 { G };"),
            [Function, Enum]
        );
        assert_eq!(
            blocks("struct S { S(int32 k) : property{k}, interface{k} { } int32 interface() override { } };"),
            [Type, Init, Init, Function, Function]
        );
        assert_eq!(
            blocks(
                "struct interface { interface(int32 a) { } }; interface I : J { }; static property A::B q { get { } }"
            ),
            [Type, Function, Type, Type, Function]
        );
        assert_eq!(
            blocks("template<> struct A<int32>::B final : C { }; union { int32 a; }; typedef struct { int32 a; } T;"),
            [Type, Type, Type]
        );
        assert_eq!(
            blocks("template<class T> requires C<T> struct A { }; [[x]] struct D { }; label: struct B { int32 a; } b;"),
            [Type, Type, Type]
        );
    }

    #[test]
    fn a_value_in_braces_ends_no_statement() {
        let unit = unit("struct A { A() : x{1}, y(2) { } }; void f() { S a{1}, b(2); S{1}.c = 1; if (a) { } b = 1; }");
        let tokens = TokenIndex::of(&unit);
        let head = |text, nth| tokens.text(&unit, tokens.head(place(tokens, &unit, text, nth)));
        assert_eq!([head("y", 0), head("b", 0), head("c", 0), head("b", 1)], ["A", "S", "S", "b"]);
        assert_eq!(
            blocks("struct A : S<int32{ 3 }>, B<1<<2> { int32 f() { } }; template<> struct S<int32{ 3 }> { };"),
            [Block::Init, Block::Type, Block::Function, Block::Init, Block::Type]
        );
        assert_eq!(
            blocks("template<int32 N = int32{ 3 }> struct S { }; template<class T> requires requires(T a) { a.x; } struct S { }; int32 b;"),
            [Block::Init, Block::Type, Block::Init, Block::Type]
        );
        assert_eq!(
            blocks("template<class T> int32 f(T a) requires requires(T b) { b.x; } { } template<class T> T v{1}; void g() { }"),
            [Block::Init, Block::Function, Block::Init, Block::Function]
        );
        for test in ["requires { a.x; }", "(1 < 2) && requires { a.x; }", "requires { a.x; } || (1 < 2)"] {
            assert_eq!(
                blocks(&format!(
                    "struct S {{ template<class T> int32 f(T a) const requires {test} {{ }} int32 b; }}; \
                     template<class T> requires {test} struct R {{ }};"
                )),
                [Block::Type, Block::Init, Block::Function, Block::Init, Block::Type],
                "{test}"
            );
        }
    }

    #[test]
    fn template_lists() {
        let unit = unit("a<b<int32>> x; m < 24 && (k >> 2) > 0; v<T&&, (1 > 2)> y; p <= q > r;");
        let tokens = TokenIndex::of(&unit);
        let angle = |nth| tokens.angle(place(tokens, &unit, "<", nth)).map(|end| tokens.at(end));
        assert_eq!([angle(0), angle(1), angle(2), angle(3)], [Some(10), Some(9), None, Some(53)]);
        assert_eq!(tokens.angle(place(tokens, &unit, ">", 7)), None);
    }

    #[test]
    fn certain_calls() {
        let unit =
            unit("int32 f(int32 a); int32 g = f(1); void h() { f(k(2)); T x(3); y = b.c<int32>(4); if (d(5)) e(6); }");
        let tokens = TokenIndex::of(&unit);
        let calls: Vec<_> =
            (0..tokens.len()).filter(|&i| tokens.is_certain_call(i)).map(|i| tokens.text(&unit, i + 1)).collect();
        assert_eq!(calls, ["1", "k", "2", "4", "5", "6"]);
    }

    #[test]
    fn statements_and_paths() {
        let unit = unit("void f() { a::b::c(1, d); x = y[2] + z; }");
        let tokens = TokenIndex::of(&unit);
        let (c, d, z) = (place(tokens, &unit, "c", 0), place(tokens, &unit, "d", 0), place(tokens, &unit, "z", 0));
        assert_eq!(tokens.text(&unit, tokens.path_start(c)), "a");
        assert_eq!(tokens.text(&unit, tokens.head(d)), "1");
        assert_eq!(tokens.text(&unit, tokens.head(z)), "x");
        assert_eq!((tokens.context(d), tokens.context(0)), (Block::Function, Block::File));
    }

    #[test]
    fn facts() {
        let unit = unit(
            "typedef int64 (*fn_t)(int64); typedef struct { int32 q; } rec_t; delegate void cb_t(int32 z); \
             namespace n { render::color c; } struct alignas(8) S { int32 m; }; struct R { }; enum e_t { A, B = 2 }; \
             int32*& r(); const S& s(); void t(const std::string& u) { auto v = 5; auto w = u; } using namespace n; \
             using namespace render; int64 main() { }",
        );
        let (tokens, facts) = (TokenIndex::of(&unit), Facts::of(&unit));
        let name = |text: &str| tokens.names.find(text).expect("a name");
        let types: Vec<_> = ["fn_t", "rec_t", "cb_t", "S", "e_t", "q", "render"]
            .into_iter()
            .filter(|one| facts.is_type(name(one)))
            .collect();
        assert_eq!(types, ["fn_t", "rec_t", "cb_t", "S", "e_t"]);
        assert!(facts.is_space(name("n")) && !facts.is_space(name("S")) && facts.is_single_struct(name("R")));
        assert!(facts.is_number(name("v")) && facts.is_number(name("m")) && !facts.is_number(name("w")));
        let passing = |text: &str| facts.returns[&name(text)][0].passing;
        assert_eq!(
            (passing("r"), passing("s"), passing("t")),
            (Passing::Reference, Passing::Reference, Passing::Value)
        );
        assert_eq!(facts.enums[&name("e_t")], [name("A"), name("B")]);
        assert_eq!((facts.is_complete(), &facts.opened[..]), (true, &[name("render")][..]));
    }

    #[test]
    fn opaque_namespaces() {
        let open = |text: &str| Facts::of(&unit(text)).is_open;
        assert!(open("using namespace std;") && open("import x;") && open("using namespace a::other;"));
        assert!(!open("namespace a::other { } using namespace a::other;") && !open("int32 import = 1;"));
    }

    #[test]
    fn places_behind_the_last_token() {
        let unit = unit("int32 a;");
        let tokens = TokenIndex::of(&unit);
        assert_eq!([tokens.at(3), tokens.end(3), tokens.head(3), tokens.path_start(3)], [8, 8, 3, 3]);
    }
}

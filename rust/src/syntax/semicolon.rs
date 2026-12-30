mod declarator;

use super::adjacent::{Reader, Second};
use crate::base::tokens::{Block, WordClass};
use crate::base::{Finding, State, Unit};
use crate::model::words::{Op, Symbol};

const LAST: &str = "expected ; got }";

impl Reader<'_> {
    fn is_line_start(&self, i: usize) -> bool {
        let first = i - usize::from(i > 0 && self.tokens.is_word(i - 1, Symbol::CONST));
        first == 0 || self.is_any(first - 1, &[Op::Semicolon, Op::OpenBrace, Op::CloseBrace])
    }

    fn is_block(&self, brace: Option<usize>, block: Block) -> bool {
        brace.is_some_and(|brace| self.tokens.block(brace) == Some(block))
    }

    fn before_lambda_head(&self, i: usize) -> Option<usize> {
        let head = i.checked_sub(1).filter(|&close| self.tokens.is(close, Op::CloseParen));
        let square = head.and_then(|close| self.tokens.partner(close)).and_then(|open| open.checked_sub(1));
        let open = square.filter(|&square| self.tokens.is(square, Op::CloseBracket));
        open.and_then(|square| self.tokens.partner(square)).and_then(|open| open.checked_sub(1))
    }

    fn assigned_lambda_body(&self, open: usize) -> bool {
        let head = self.tokens.head(open);
        let mut k = open.wrapping_sub(1);
        while k > head && k < open {
            let partner = self.tokens.partner(k).filter(|_| self.is_any(k, &[Op::CloseParen, Op::CloseBracket]));
            if let Some(partner) = partner {
                k = partner;
                let before = k.wrapping_sub(1);
                if self.tokens.is(k, Op::OpenBracket)
                    && (k == head
                        || self.is_any(before, &[Op::Assign, Op::OpenParen, Op::Comma])
                        || self.tokens.is_word(before, Symbol::RETURN))
                {
                    break;
                }
            }
            k = k.wrapping_sub(1);
        }
        self.tokens.is(k.wrapping_sub(1), Op::Assign)
    }

    fn ends_assigned(&self, close: usize) -> bool {
        let tokens = self.tokens;
        let Some((open, block)) = tokens.partner(close).and_then(|open| Some((open, tokens.block(open)?))) else {
            return false;
        };
        let last = open.wrapping_sub(1);
        match block {
            Block::Lambda => self.assigned_lambda_body(open),
            Block::Init if tokens.is_name(last) => tokens.is(tokens.path_start(last).wrapping_sub(1), Op::Assign),
            Block::Init => tokens.is(last, Op::Assign),
            _ => false,
        }
    }

    fn loop_head(&mut self, open: usize, close: usize) {
        let (mut parts, mut questions, mut k) = (Vec::new(), 0, open + 1);
        while k < close {
            match self.tokens.op(k) {
                Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => k = self.tokens.partner(k).unwrap_or(k),
                Some(Op::Question) => questions += 1,
                Some(Op::Colon) if questions == 0 => return,
                Some(Op::Colon) => questions -= 1,
                Some(Op::Semicolon) => parts.push(k),
                _ => {}
            }
            k += 1;
        }
        if parts.len() < 2 {
            self.tell("stmt", close, "expected ; got ) - a `for` head needs two `;`");
        } else if let Some(&third) = parts.get(2) {
            self.tell("stmt", third, "expected ) got ;");
        }
    }

    fn stray_else(&mut self, i: usize) {
        let tokens = self.tokens;
        let ends = i >= 2 && tokens.is(i - 1, Op::Semicolon) && tokens.is(i - 2, Op::CloseBrace);
        let Some(last) = ends.then(|| tokens.partner(i - 2)).flatten().and_then(|open| open.checked_sub(1)) else {
            return;
        };
        let head = tokens.partner(last).filter(|_| tokens.is(last, Op::CloseParen));
        if tokens.is_word(last, Symbol::ELSE)
            || head
                .is_some_and(|open| self.is_any_word(open.wrapping_sub(1), &[Symbol::IF, Symbol::FOR, Symbol::WHILE]))
        {
            self.tell("stmt", i, "`else` without `if`: remove the `;` before it");
        }
    }

    fn declares(&self, i: usize) -> bool {
        const HEADS: [Symbol; 6] =
            [Symbol::ENUM, Symbol::USING, Symbol::EXTERN, Symbol::NAMESPACE, Symbol::TYPEDEF, Symbol::DELEGATE];
        self.is_any_word(i, &HEADS)
            || self.tokens.is_word(i, Symbol::CONSTEXPR) && self.second(i + 1) == Some(Second::Type)
    }

    fn prototype(&mut self, close: usize) {
        let tokens = self.tokens;
        let Some(name) =
            tokens.partner(close).and_then(|open| open.checked_sub(1)).filter(|&name| tokens.is_name(name))
        else {
            return;
        };
        let up = tokens.parent(close);
        let (head, start) = (tokens.head(name), tokens.path_start(name));
        let refused = self.last_excluded.is_some_and(|at| at >= head);
        if up.is_some() && !self.is_block(up, Block::Namespace) && !self.is_block(up, Block::Type)
            || refused
            || (head..start).any(|k| tokens.is_word(k, Symbol::DELEGATE))
            || head >= start
            || tokens.text(self.unit, name).starts_with("__")
        {
            return;
        }
        let mut next = close + 1;
        if tokens.is_word(next, Symbol::CONST) && self.second(next + 1) == Some(Second::Type) {
            next += 1;
        }
        let follows = match self.second(next) {
            Some(Second::Type) => true,
            Some(Second::Word) => self.is_any_word(next, &[Symbol::RETURN, Symbol::IF]),
            Some(Second::Name) => tokens.is(next + 1, Op::OpenParen) || tokens.is_name(next + 1),
            _ => self.is_any_word(next, &[Symbol::STRUCT, Symbol::TEMPLATE]) || self.declares(next),
        };
        if follows {
            self.tell("stmt", next, format!("expected {{ got {}", self.described(next)));
        }
    }

    fn semicolon(&mut self, i: usize) {
        const TESTS: [Symbol; 4] = [Symbol::IF, Symbol::WHILE, Symbol::SWITCH, Symbol::CONSTEXPR];
        const OTHERS: [Symbol; 3] = [Symbol::FOR, Symbol::CATCH, Symbol::REQUIRES];
        let tokens = self.tokens;
        let up = tokens.parent(i);
        match up {
            Some(up) if self.told.contains(&up) => {}
            Some(up) if tokens.is(up, Op::OpenBracket) => {
                self.told.insert(up);
                self.tell("stmt", i, "expected ] got ;");
            }
            Some(up) if tokens.is(up, Op::OpenParen) => {
                let last = up.wrapping_sub(1);
                let allowed = self.is_any_word(last, &TESTS) && !tokens.is(i + 1, Op::CloseParen);
                if !allowed && !self.is_any_word(last, &OTHERS) {
                    self.told.insert(up);
                    self.tell("stmt", i, "expected ) got ;");
                }
            }
            _ if self
                .before_lambda_head(i)
                .is_some_and(|before| tokens.is(before, Op::Assign) || tokens.is_word(before, Symbol::RETURN)) =>
            {
                self.tell("stmt", i, "expected { got ; - a lambda needs a body");
            }
            _ if self.is_block(up, Block::Enum) => self.tell("separator", i, "expected } got ;"),
            _ => {}
        }
    }

    fn array_type(&mut self, open: usize) {
        let tokens = self.tokens;
        let Some(kind) = open.checked_sub(1).filter(|&kind| {
            tokens.has_class(kind, WordClass::NUMBER)
                && !self.is_any_word(kind, &[Symbol::WCHAR, Symbol::FLOAT, Symbol::DOUBLE, Symbol::INT])
        }) else {
            return;
        };
        let Some(close) = tokens.partner(open).filter(|&close| tokens.is_name(close + 1)) else { return };
        if self.is_line_start(kind) || self.is_any(kind.wrapping_sub(1), &[Op::OpenParen, Op::Comma]) {
            let (kind, name) = (tokens.text(self.unit, kind), tokens.text(self.unit, close + 1));
            self.tell("stmt", open, format!("write `{kind} {name}[...]`, not `{kind}[...] {name}`"));
        }
    }

    fn is_class_head(&self, mut i: usize) -> bool {
        if self.tokens.is_word(i, Symbol::TEMPLATE) && self.tokens.is(i + 1, Op::Less) {
            i = self.tokens.angle(i + 1).map_or(i, |close| close + 1);
        }
        self.is_any_word(i, &[Symbol::STRUCT, Symbol::CLASS, Symbol::UNION])
    }

    fn enum_end(&mut self, i: usize) {
        let tokens = self.tokens;
        let next = i + 1;
        const HEADS: [Symbol; 5] = [Symbol::STATIC, Symbol::TEMPLATE, Symbol::STRUCT, Symbol::IF, Symbol::RETURN];
        if tokens.is_word(next, Symbol::DELEGATE) {
            if tokens.has_class(next + 1, WordClass::BUILTIN) {
                self.tell("stmt", next + 1, "expected ; got keyword");
            }
        } else if tokens.has_class(next, WordClass::BUILTIN) || self.is_any_word(next, &HEADS) || self.declares(next) {
            self.tell("stmt", i, "expected ; after definition of this enum");
        } else if tokens.is_word(next, Symbol::CONST) && tokens.has_class(next + 1, WordClass::BUILTIN) {
            self.tell("stmt", next + 1, "expected identifier got keyword");
        } else if tokens.is_name(next) && tokens.is_name(next + 1) {
            self.tell("stmt", next + 1, "expected ; got identifier");
        }
    }

    fn ends_assigning_arm(&self, open: usize, last: usize) -> bool {
        let tokens = self.tokens;
        let head = tokens.head(last);
        let word = tokens.parent(open).and_then(|arms| tokens.partner(arms.wrapping_sub(1)));
        let word = word.and_then(|head| head.checked_sub(1)).filter(|&word| tokens.is_word(word, Symbol::MATCH));
        let ends = [Op::Semicolon, Op::OpenBrace, Op::CloseBrace];
        word.is_some_and(|word| word == 0 || self.is_any(word - 1, &ends))
            && tokens.is(open.wrapping_sub(1), Op::FatArrow)
            && head > open
            && tokens.is_name(head)
            && tokens.is(head + 1, Op::Assign)
            && tokens.ends_operand(last)
    }

    fn block_end(&mut self, i: usize) {
        let tokens = self.tokens;
        let Some((open, block)) = tokens.partner(i).and_then(|open| Some((open, tokens.block(open)?))) else {
            return;
        };
        let (last, before) = (i - 1, open.wrapping_sub(1));
        let runs = match block {
            Block::Function | Block::Control | Block::Lambda => !tokens.is(before, Op::FatArrow),
            Block::Block => self.is_any(before, &[Op::Semicolon, Op::OpenBrace, Op::CloseBrace]),
            _ => false,
        };
        if block == Block::Enum {
            self.enum_end(i);
        } else if last == open || self.may_end_bare(last) {
            // The compiler asks for no `;` here.
        } else if runs {
            let done = [Op::Semicolon, Op::CloseBrace, Op::Colon, Op::CloseBracket];
            if !self.is_any(last, &done)
                || tokens.is(last, Op::CloseBrace) && self.ends_assigned(last)
                || self.ends_assigned_index(last)
            {
                self.tell("stmt", i, LAST);
            }
        } else if self.ends_assigning_arm(open, last)
            || block == Block::Type
                && !self.is_any(last, &[Op::Semicolon, Op::CloseBrace, Op::Colon])
                && self.is_class_head(tokens.head(open))
        {
            self.tell("stmt", i, LAST);
        }
        let follows = match self.second(i + 1) {
            Some(Second::Name | Second::Type) => true,
            Some(Second::Word) => !tokens.is_word(i + 1, Symbol::ELSE),
            _ => false,
        };
        if follows && self.is_flat(tokens.parent(i)) && self.ends_assigned(i) {
            self.tell("stmt", i + 1, self.got(i + 1));
        }
    }

    fn label_end(&mut self, i: usize) {
        let tokens = self.tokens;
        const ENDS: [Op; 3] = [Op::Semicolon, Op::OpenBrace, Op::CloseBrace];
        let block = tokens.partner(i).and_then(|open| tokens.block(open));
        if i < 2
            || !tokens.is(i - 1, Op::Colon)
            || !matches!(block, Some(Block::Function | Block::Control | Block::Lambda | Block::Block))
        {
            return;
        }
        let plain = tokens.is_name(i - 2) && self.is_any(i.wrapping_sub(3), &ENDS);
        let label = if plain || tokens.is_word(i - 2, Symbol::DEFAULT) {
            Some(i - 2)
        } else {
            let label = (0..i - 1).rev().take_while(|&k| !self.is_any(k, &ENDS) && !tokens.is(k, Op::Colon));
            label.into_iter().find(|&k| tokens.is_word(k, Symbol::CASE))
        };
        if let Some(label) = label {
            self.tell("stmt", label, "a label must be followed by a statement");
        }
    }

    fn using(&mut self, i: usize) {
        let mut j = i + 1;
        while self.tokens.is(j + 1, Op::Scope) {
            j += 2;
        }
        let follows = matches!(self.second(j + 1), Some(Second::Type | Second::Name))
            || self.is_any_word(j + 1, &[Symbol::STRUCT, Symbol::IF, Symbol::RETURN])
            || self.declares(j + 1);
        if j > i + 1 && self.tokens.is_name(i + 1) && self.tokens.is_name(j) && follows {
            self.tell("stmt", j + 1, self.got(j + 1));
        }
    }

    fn bases(&mut self, colon: usize) {
        const ACCESS: [Symbol; 4] = [Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED, Symbol::VIRTUAL];
        let first = |k: usize| self.is_any(k - 1, &[Op::Colon, Op::Comma]);
        let end = |&k: &usize| k < self.tokens.len() && !self.is_any(k, &[Op::OpenBrace, Op::Semicolon]);
        let next = |&k: &usize| {
            let angle = self.tokens.angle(k).filter(|_| self.tokens.is(k, Op::Less));
            Some(angle.or_else(|| self.tokens.partner(k)).filter(|&close| close > k).unwrap_or(k) + 1)
        };
        let two = std::iter::successors(Some(colon + 1), next).take_while(end).find(|&k| {
            self.tokens.is_name(k)
                && self.tokens.is_name(k + 1)
                && (first(k) || self.is_any_word(k - 1, &ACCESS) && first(k - 1))
        });
        if let Some(k) = two {
            self.tell("stmt", k + 1, "expected { got identifier");
        }
    }

    fn word(&mut self, i: usize, word: Symbol) {
        let tokens = self.tokens;
        match word {
            Symbol::FOR => {
                if let Some(close) = tokens.partner(i + 1).filter(|_| tokens.is(i + 1, Op::OpenParen)) {
                    self.loop_head(i + 1, close);
                }
            }
            Symbol::ELSE => self.stray_else(i),
            Symbol::USING => self.using(i),
            Symbol::STRUCT | Symbol::CLASS if tokens.is(i + 2, Op::Colon) && tokens.is_name(i + 1) => {
                self.bases(i + 2);
            }
            Symbol::REQUIRES => self.last_excluded = Some(i),
            _ if tokens.symbol_has_class(word, WordClass::BUILTIN) => {
                let second = self.second(i + 2).is_some_and(|second| second != Second::Const)
                    && !tokens.is_word(i + 2, Symbol::ELSE);
                if second && tokens.is_name(i + 1) && self.is_line_start(i) && self.is_flat(tokens.parent(i)) {
                    self.tell("stmt", i + 2, self.got(i + 2));
                }
            }
            _ => {}
        }
    }

    fn operator(&mut self, i: usize, op: Op) {
        let tokens = self.tokens;
        match op {
            Op::Semicolon => self.semicolon(i),
            Op::CloseParen => self.prototype(i),
            Op::OpenBracket => self.array_type(i),
            Op::CloseBrace => {
                self.label_end(i);
                self.block_end(i);
            }
            Op::OpenBrace if tokens.block(i) == Some(Block::Block) => {
                let up = tokens.parent(i);
                if up.is_none() || self.is_block(up, Block::Type) || self.is_block(up, Block::Namespace) {
                    self.tell("stmt", i, "expected a declaration before `{`");
                }
            }
            Op::Assign => self.last_excluded = Some(i),
            Op::FatArrow => {
                let argument = |before: usize| {
                    let up = tokens.parent(before + 1);
                    up.is_some_and(|up| tokens.is(up, Op::OpenParen))
                        && self.is_any(before, &[Op::OpenParen, Op::Comma])
                };
                if self.before_lambda_head(i).is_some_and(|before| tokens.is(before, Op::Assign) || argument(before)) {
                    self.tell("stmt", i, "expected { got =>");
                }
            }
            Op::Dot if tokens.is(i + 1, Op::Dot) => self.tell("stmt", i + 1, "expected identifier got ."),
            Op::Comma
                if tokens.is(i + 1, Op::Comma)
                    && tokens.is_name(i + 2)
                    && self.is_block(tokens.parent(i), Block::Enum) =>
            {
                self.tell("separator", i, "expected identifier got ,");
            }
            _ => {}
        }
    }
}

pub fn rule_semicolon(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut reader = Reader::new(unit);
    let mut declarations = declarator::Declarators::default();
    for i in 0..reader.tokens.len() {
        if let Some(word) = reader.tokens.word(i) {
            declarations.read(&mut reader, state, i, word);
            reader.word(i, word);
        } else if let Some(op) = reader.tokens.op(i) {
            reader.operator(i, op);
        }
    }
    reader.found
}

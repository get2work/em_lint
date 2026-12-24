use super::adjacent::{Reader, Second};
use crate::base::tokens::Block;
use crate::base::{Finding, HashMap, State, Unit};
use crate::model::words::{Op, Symbol};

const DEPTH_MAX: usize = 200;

#[derive(Clone, Copy, Default)]
struct Around {
    in_loop: bool,
    in_switch: bool,
    leaves_defer: bool,
    in_defer: bool,
    depth: usize,
}

impl Reader<'_> {
    fn skip_statement(&self, mut i: usize) -> usize {
        while i < self.tokens.len() {
            match self.tokens.op(i) {
                Some(Op::Semicolon) => return i + 1,
                Some(Op::CloseBrace) => return i,
                Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => match self.tokens.partner(i) {
                    Some(close) => i = close,
                    None => return self.tokens.len(),
                },
                _ => {}
            }
            i += 1;
        }
        i + 1
    }

    fn after_head(&self, open: usize) -> usize {
        let close = self.tokens.partner(open).filter(|_| self.tokens.is(open, Op::OpenParen));
        close.map_or(self.tokens.len(), |close| close + 1)
    }

    fn walk_block(&mut self, mut i: usize, end: usize, around: Around) {
        while i < end {
            let next = self.walk_statement(i, end, around);
            if next <= i {
                return;
            }
            i = next;
        }
    }

    fn walk_body(&mut self, i: usize, end: usize, around: Around) -> usize {
        match self.tokens.partner(i).filter(|_| self.tokens.is(i, Op::OpenBrace)) {
            Some(close) => {
                self.walk_block(i + 1, close, around);
                close + 1
            }
            None => self.walk_statement(i, end, around),
        }
    }

    fn walk_statement(&mut self, mut i: usize, end: usize, mut around: Around) -> usize {
        let tokens = self.tokens;
        around.depth += 1;
        if around.depth > DEPTH_MAX {
            return end;
        }
        const NO_LABEL: [Symbol; 2] = [Symbol::PUBLIC, Symbol::PRIVATE];
        loop {
            if tokens.is_word(i, Symbol::CASE) {
                i = (i..end).find(|&k| tokens.is(k, Op::Colon)).unwrap_or(end) + 1;
            } else if tokens.word(i).is_some_and(|word| !NO_LABEL.contains(&word)) && tokens.is(i + 1, Op::Colon) {
                i += 2;
            } else {
                break;
            }
            if i >= end {
                break;
            }
        }
        if i >= end {
            return end;
        }
        let Some(word) = tokens.word(i) else {
            if tokens.block(i) != Some(Block::Block) {
                return self.skip_statement(i);
            }
            let Some(close) = tokens.partner(i) else { return end };
            self.walk_block(i + 1, close, around);
            return close + 1;
        };
        match word {
            Symbol::IF | Symbol::WHILE | Symbol::FOR | Symbol::SWITCH | Symbol::CATCH | Symbol::CONSTEXPR => {
                let head = i + 1 + usize::from(tokens.is_word(i + 1, Symbol::CONSTEXPR));
                let inside = Around {
                    in_loop: around.in_loop || matches!(word, Symbol::WHILE | Symbol::FOR),
                    in_switch: around.in_switch || word == Symbol::SWITCH,
                    ..around
                };
                let next = self.walk_body(self.after_head(head), end, inside);
                if word == Symbol::IF && tokens.is_word(next, Symbol::ELSE) {
                    return self.walk_body(next + 1, end, around);
                }
                next
            }
            Symbol::ELSE => self.walk_body(i + 1, end, around),
            Symbol::DEFER => {
                let inside = Around {
                    in_loop: false,
                    in_switch: false,
                    leaves_defer: around.in_loop || around.in_switch,
                    in_defer: true,
                    ..around
                };
                self.walk_body(i + 1, end, inside)
            }
            Symbol::DO | Symbol::TRY => {
                let in_loop = around.in_loop || word == Symbol::DO;
                let mut next = self.walk_body(i + 1, end, Around { in_loop, ..around });
                while word == Symbol::TRY && next < end && tokens.is_word(next, Symbol::CATCH) {
                    next = self.walk_body(self.after_head(next + 1), end, around);
                }
                if word == Symbol::DO {
                    self.loop_end(next, end)
                } else {
                    next
                }
            }
            Symbol::BREAK | Symbol::CONTINUE if tokens.is(i + 1, Op::Semicolon) => {
                let allowed = around.in_loop || around.in_switch && word == Symbol::BREAK;
                let is_open = around.in_defer && !(around.leaves_defer && word == Symbol::BREAK);
                if !allowed && !is_open && !self.facts.in_dead_code(tokens.at(i)) {
                    let message = match word {
                        _ if around.in_defer => "`break` cannot leave a `defer` block",
                        Symbol::BREAK => "`break` outside of a loop or switch",
                        _ => "`continue` outside of a loop",
                    };
                    self.tell("stmt", i, message);
                }
                i + 2
            }
            _ => self.skip_statement(i),
        }
    }

    fn loop_end(&mut self, i: usize, end: usize) -> usize {
        let head = self.tokens.is_word(i, Symbol::WHILE) && self.tokens.is(i + 1, Op::OpenParen);
        if let Some(close) = self.tokens.partner(i + 1).filter(|_| head) {
            let next = close + 1;
            let follows = matches!(self.second(next), Some(Second::Name | Second::Value | Second::Word))
                || self.is_any(next, &[Op::OpenBrace, Op::Increment]);
            if next < end && follows {
                self.tell("stmt", next, self.got(next));
                return next;
            }
        }
        self.skip_statement(i)
    }

    fn labels(&mut self) {
        let tokens = self.tokens;
        let mut jumps = Vec::new();
        let mut functions: Vec<Option<usize>> = Vec::with_capacity(tokens.len());
        let mut labels: HashMap<Symbol, Vec<usize>> = HashMap::default();
        for i in 0..tokens.len() {
            functions.push(tokens.parent(i).and_then(|up| match tokens.block(up) {
                Some(Block::Function) => Some(up),
                _ => functions[up],
            }));
            if tokens.is_word(i, Symbol::GOTO) {
                jumps.push(i);
            } else if let Some(name) = tokens.name(i).filter(|_| tokens.is(i + 1, Op::Colon)) {
                labels.entry(name).or_default().push(i);
            }
        }
        for i in jumps {
            let (Some(open), Some(name)) = (functions[i], tokens.name(i + 1)) else { continue };
            let Some(close) = tokens.partner(open) else { continue };
            let next = labels.get(&name).and_then(|places| places.get(places.partition_point(|&at| at < open)));
            let at = tokens.at(i);
            let unused = self.facts.in_dead_code(at) && self.facts.in_template(at);
            if next.is_none_or(|&at| at > close) && !unused {
                let name = tokens.text(self.unit, i + 1);
                self.tell("stmt", i, format!("goto names undefined label `{name}`"));
            }
        }
    }
}

pub fn rule_jumps(unit: &Unit, _state: &State) -> Vec<Finding> {
    let mut reader = Reader::new(unit);
    for (open, block) in reader.tokens.blocks() {
        if let (Block::Function | Block::Lambda, Some(close)) = (block, reader.tokens.partner(open)) {
            reader.walk_block(open + 1, close, Around::default());
        }
    }
    reader.labels();
    reader.found
}

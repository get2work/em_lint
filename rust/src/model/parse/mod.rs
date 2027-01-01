mod expr;
mod literal;
mod skim;
mod stmt;
#[cfg(test)]
mod tests;
mod ty;

pub use skim::CONCEPTS;
pub use ty::{Declarator, Tail};

use std::cell::RefCell;

use super::library::Library;
use super::program::{Flags, Live, Program, ScopeId, ScopeKind, Stuck};
use super::syntax::List;
use super::tokens::{Token, TokenKind};
use super::words::{Op, Symbol};
use crate::base::HashMap;

const DEPTH_MAX: u32 = 200;

pub struct Parser<'p> {
    pub program: &'p mut Program,
    pub library: &'p Library,
    pub at: u32,
    pub end: u32,
    pub scope: ScopeId,
    pub live: Live,
    pending: Vec<u32>,
    depth: u32,
    spelled: Vec<(Symbol, Op)>,
    known: Option<Known>,
    doubtful: bool,
    /// The specifiers behind the last type: `int32 static n;`
    pub trailing: Flags,
}

type Known = RefCell<HashMap<(ScopeId, Symbol, Symbol, bool), Option<bool>>>;

const SPELLED: [(&str, Op); 11] = [
    ("and", Op::And),
    ("or", Op::Or),
    ("not", Op::Not),
    ("xor", Op::Caret),
    ("bitand", Op::Amp),
    ("bitor", Op::Pipe),
    ("compl", Op::Tilde),
    ("not_eq", Op::NotEqual),
    ("and_eq", Op::AmpAssign),
    ("or_eq", Op::PipeAssign),
    ("xor_eq", Op::CaretAssign),
];

impl<'p> Parser<'p> {
    pub fn new(program: &'p mut Program, library: &'p Library, tokens: (u32, u32), scope: ScopeId) -> Parser<'p> {
        let (at, end) = tokens;
        let spelled = SPELLED.iter().filter_map(|&(text, op)| Some((program.tokens.names.find(text)?, op))).collect();
        Parser {
            program,
            library,
            at,
            end,
            scope,
            live: Live::Always,
            pending: Vec::new(),
            depth: 0,
            spelled,
            known: None,
            doubtful: false,
            trailing: Flags::default(),
        }
    }

    pub fn token(&self) -> Token {
        self.token_at(0)
    }

    pub fn token_at(&self, ahead: u32) -> Token {
        let k = self.at + ahead;
        let token = self.program.tokens.get(k);
        if k < self.end {
            token
        } else {
            Token { end: token.at, kind: TokenKind::End, ..token }
        }
    }

    fn kind(&self, k: u32) -> TokenKind {
        if k < self.end {
            self.program.tokens.get(k).kind
        } else {
            TokenKind::End
        }
    }

    fn offset(&self) -> u32 {
        self.program.tokens.get(self.at).at
    }

    fn end_before(&self, k: u32) -> u32 {
        self.program.tokens.get(k.saturating_sub(1)).end
    }

    pub fn name(&self) -> Option<Symbol> {
        match self.token().kind {
            TokenKind::Name(name) => Some(name),
            _ => None,
        }
    }

    pub fn is(&self, op: Op) -> bool {
        self.kind(self.at) == TokenKind::Op(op)
    }

    pub fn take(&mut self, op: Op) -> bool {
        let found = self.is(op);
        self.at += u32::from(found);
        found
    }

    pub fn take_word(&mut self, word: Symbol) -> bool {
        let found = self.kind(self.at) == TokenKind::Name(word);
        self.at += u32::from(found);
        found
    }

    pub fn operator(&self) -> Option<(Op, u32)> {
        if let TokenKind::Name(_) = self.kind(self.at) {
            return self.spelled_operator(self.at).map(|op| (op, 1));
        }
        self.program.tokens.operator(self.at).filter(|(_, count)| self.at + count <= self.end)
    }

    fn is_type_name(&self, names: &[Symbol], global: bool, list: bool) -> Option<bool> {
        let ask = || self.program.is_type_name(names, global, list, self.scope, self.library);
        let (Some(known), false, &[first, ref rest @ ..]) = (&self.known, global, names) else { return ask() };
        if rest.len() > 1 {
            return ask();
        }
        let mut home = self.scope;
        loop {
            let scope = self.program.scope_of(home);
            if !matches!(scope.kind, ScopeKind::Block | ScopeKind::Function) {
                break;
            }
            let plain = !scope.unsure && scope.opened.is_empty() && scope.named(first).next().is_none();
            let (true, Some(parent)) = (plain, scope.parent) else { return ask() };
            home = parent;
        }
        let key = (home, first, rest.first().copied().unwrap_or(Symbol::NONE), list);
        if let Some(&answer) = known.borrow().get(&key) {
            return answer;
        }
        let answer = ask();
        known.borrow_mut().insert(key, answer);
        answer
    }

    fn spelled_operator(&self, k: u32) -> Option<Op> {
        let TokenKind::Name(name) = self.kind(k) else { return None };
        self.spelled.iter().find(|(word, _)| *word == name).map(|&(_, op)| op)
    }

    pub fn closing(&self) -> Option<u32> {
        self.partner(self.at)
    }

    fn partner(&self, k: u32) -> Option<u32> {
        self.program.tokens.partner(k).filter(|&close| close > k && close < self.end)
    }

    fn inside<T>(&mut self, close: u32, read: impl FnOnce(&mut Self) -> T) -> (T, bool) {
        let end = std::mem::replace(&mut self.end, close);
        self.at += 1;
        let result = read(self);
        let complete = self.at == close;
        if !complete {
            self.program.unread.push((self.at, close));
            self.program.stuck.push((self.at, Stuck::Inside));
        }
        (self.at, self.end) = (close + 1, end);
        (result, complete)
    }

    fn deeper<T>(&mut self, read: impl FnOnce(&mut Self) -> Option<T>) -> Option<T> {
        if self.depth >= DEPTH_MAX {
            return None;
        }
        self.depth += 1;
        let result = read(self);
        self.depth -= 1;
        result
    }

    fn list_from(&mut self, mark: usize) -> List {
        self.program.add_list(self.pending.drain(mark..))
    }
}

pub fn bodies(program: &mut Program, library: &Library) {
    program.exprs.reserve(program.tokens.len() as usize / 2);
    let mut parser = Parser::new(program, library, (0, 0), Program::FILE);
    parser.known = Some(Known::default());
    let mut k = 0;
    while k < parser.program.decls.len() {
        parser.delayed(k);
        k += 1;
    }
}

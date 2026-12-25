use super::skim::{is_builtin, is_free_name, is_specifier};
use super::ty::Declarator;
use super::Parser;
use crate::model::index;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Init, ScopeId, ScopeKind, Stuck};
use crate::model::syntax::{ExprId, ExprKind, List, Span, StmtId, StmtKind, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

struct Branch {
    start: u32,
    first: Option<StmtId>,
    test: Option<ExprId>,
    yes: StmtId,
    constant: bool,
}

struct Head {
    first: Option<StmtId>,
    test: Option<ExprId>,
}

impl Parser<'_> {
    fn finished(&mut self, kind: StmtKind, start: u32) -> StmtId {
        let end = self.end_before(self.at).max(start);
        self.program.stmt(kind, Span { start, end })
    }

    pub fn statement(&mut self) -> StmtId {
        self.deeper(|parser| Some(parser.read_statement())).unwrap_or_else(|| self.opaque_statement())
    }

    fn read_statement(&mut self) -> StmtId {
        let start = self.offset();
        match self.token().kind {
            TokenKind::Op(Op::OpenBrace) => self.block(),
            TokenKind::Op(Op::Semicolon) => {
                self.at += 1;
                self.finished(StmtKind::Quiet, start)
            }
            TokenKind::Name(word) if word.is_reserved() => self.reserved_statement(word, start),
            TokenKind::Name(word) => {
                if self.kind(self.at + 1) == TokenKind::Op(Op::Colon) {
                    self.at += 2;
                    return self.finished(StmtKind::Quiet, start);
                }
                match word {
                    Symbol::DEFER if self.is_defer() => {
                        self.at += 1;
                        let inner = self.substatement();
                        self.finished(StmtKind::Defer(inner), start)
                    }
                    Symbol::DELEGATE | Symbol::INTERFACE if is_free_name(self.kind(self.at + 1)) => {
                        self.declared_by_index()
                    }
                    Symbol::DELEGATE if matches!(self.kind(self.at + 1), TokenKind::Name(_)) => {
                        self.declared_by_index()
                    }
                    Symbol::MATCH if self.is_match() => {
                        let value = self.expression();
                        self.take(Op::Semicolon);
                        self.finished(StmtKind::Expr(value), start)
                    }
                    _ => self.simple(),
                }
            }
            _ => self.simple(),
        }
    }

    fn is_defer(&self) -> bool {
        match self.kind(self.at + 1) {
            TokenKind::Name(_)
            | TokenKind::Op(Op::OpenBrace | Op::Increment | Op::Decrement | Op::Star | Op::Scope) => true,
            TokenKind::Op(Op::OpenParen | Op::Minus | Op::Amp | Op::Not | Op::Tilde) => !self.is_visible(Symbol::DEFER),
            _ => false,
        }
    }

    fn reserved_statement(&mut self, word: Symbol, start: u32) -> StmtId {
        match word {
            Symbol::RETURN | Symbol::THROW => {
                self.at += 1;
                let whole = self.closing().is_some_and(|close| self.kind(close + 1) == TokenKind::Op(Op::Semicolon));
                let nested = self.kind(self.at + 1) == TokenKind::Op(Op::OpenParen);
                let value = if self.is(Op::Semicolon) || self.at == self.end { None } else { Some(self.expression()) };
                if !self.ends_statement() {
                    return self.opaque_statement();
                }
                if let Some(value) = value.filter(|_| !(whole && nested)) {
                    self.count_values(value, whole);
                }
                let kind = if word == Symbol::THROW { StmtKind::Throw(value) } else { StmtKind::Return(value) };
                self.finished(kind, start)
            }
            Symbol::IF => self.if_statement(),
            Symbol::FOR => self.for_statement(),
            Symbol::WHILE => {
                self.at += 1;
                let outer = self.scope;
                let Some(head) = self.head() else { return self.unreadable(outer) };
                let body = self.substatement();
                self.scope = outer;
                self.finished(StmtKind::While { first: head.first, test: head.test, body }, start)
            }
            Symbol::DO => {
                self.at += 1;
                let body = self.substatement();
                if !self.take_word(Symbol::WHILE) {
                    return self.opaque_statement();
                }
                let Some(close) = self.closing().filter(|_| self.is(Op::OpenParen)) else {
                    return self.opaque_statement();
                };
                let (test, _) = self.inside(close, |parser| parser.expression());
                self.take(Op::Semicolon);
                self.finished(StmtKind::Do { body, test }, start)
            }
            Symbol::SWITCH => {
                self.at += 1;
                let outer = self.scope;
                let Some(head) = self.head() else { return self.unreadable(outer) };
                let body = self.substatement();
                self.scope = outer;
                self.finished(StmtKind::Switch { first: head.first, test: head.test, body }, start)
            }
            Symbol::CASE | Symbol::DEFAULT => {
                self.at += 1;
                let value = (word == Symbol::CASE).then(|| self.expression());
                if !self.take(Op::Colon) {
                    self.program.stuck.push((self.at, Stuck::Colon));
                    return self.opaque_statement();
                }
                self.finished(StmtKind::Case(value), start)
            }
            Symbol::TRY => self.try_statement(),
            Symbol::BREAK | Symbol::CONTINUE | Symbol::GOTO => {
                if word == Symbol::GOTO && self.kind(self.at + 1) == TokenKind::Number {
                    self.program.stuck.push((self.at + 1, Stuck::Name));
                }
                while self.at < self.end && !self.take(Op::Semicolon) {
                    self.at += 1;
                }
                self.finished(StmtKind::Quiet, start)
            }
            Symbol::STATIC_ASSERT => {
                self.at += 1;
                let Some(close) = self.closing().filter(|_| self.is(Op::OpenParen)) else {
                    return self.opaque_statement();
                };
                let (test, _) = self.inside(close, |parser| {
                    let test = parser.assignment();
                    parser.at = parser.end;
                    test
                });
                self.take(Op::Semicolon);
                self.finished(StmtKind::Assert(test), start)
            }
            Symbol::USING | Symbol::TYPEDEF | Symbol::NAMESPACE | Symbol::TEMPLATE => self.declared_by_index(),
            Symbol::STRUCT | Symbol::CLASS | Symbol::ENUM | Symbol::UNION if self.defines_type() => {
                self.declared_by_index()
            }
            _ if self.leads_to_new_type() => self.declared_by_index(),
            _ => self.simple(),
        }
    }

    fn defines_type(&self) -> bool {
        let mut k = self.at + 1;
        while matches!(self.kind(k), TokenKind::Name(Symbol::STRUCT | Symbol::CLASS)) {
            k += 1;
        }
        let named = is_free_name(self.kind(k));
        if named {
            k = self.skim_type(k).map_or(k + 1, |one| one.end);
        }
        matches!(self.kind(k), TokenKind::Op(Op::OpenBrace | Op::Colon | Op::Semicolon))
            || named && self.kind(k) == TokenKind::Name(Symbol::FINAL)
    }

    fn declared_by_index(&mut self) -> StmtId {
        let (start, from) = (self.offset(), self.at);
        index::declaration(self);
        if self.at == from {
            return self.opaque_statement();
        }
        self.finished(StmtKind::Quiet, start)
    }

    fn unreadable(&mut self, scope: ScopeId) -> StmtId {
        let result = self.opaque_statement();
        self.scope = scope;
        result
    }

    fn ends_statement(&mut self) -> bool {
        self.take(Op::Semicolon) || self.at == self.end
    }

    fn simple(&mut self) -> StmtId {
        let start = self.offset();
        let from = self.at;
        match self.is_declaration() {
            Some(true) => self.local_statement().unwrap_or_else(|| {
                self.at = from;
                self.opaque_statement()
            }),
            Some(false) => {
                let value = self.expression();
                if self.ends_statement() {
                    return self.finished(StmtKind::Expr(value), start);
                }
                self.program.stuck.push((self.at, Stuck::Statement));
                self.opaque_statement()
            }
            None => self.opaque_statement(),
        }
    }

    fn local_statement(&mut self) -> Option<StmtId> {
        let (start, scope) = (self.offset(), self.scope);
        let (mark, first) = (self.pending.len(), self.program.decls.len());
        let kind = self.declaration_kind();
        if kind.is_none() || !self.ends_statement() {
            self.program.stuck.push((self.at, Stuck::Declaration));
            if is_free_name(self.token().kind) {
                self.program.forget(first);
            }
            self.pending.truncate(mark);
            self.scope = scope;
            return None;
        }
        Some(self.finished(kind?, start))
    }

    fn declaration_kind(&mut self) -> Option<StmtKind> {
        let flags = self.specifiers();
        let plain = self.plain_type()?;
        let flags = flags.with(self.trailing);
        if let Some(bindings) = self.bindings(plain, flags) {
            let (locals, _) = bindings?;
            let value = match self.token().kind {
                TokenKind::Op(Op::Assign) => {
                    self.at += 1;
                    self.assignment()
                }
                TokenKind::Op(Op::OpenParen | Op::OpenBrace) => {
                    let close = self.closing()?;
                    self.inside(close, |parser| parser.assignment()).0
                }
                _ => return None,
            };
            return Some(StmtKind::Bindings { locals, value });
        }
        let mark = self.pending.len();
        loop {
            let found = self.declarator(plain).filter(|found| found.path.is_some())?;
            if let Some(decl) = self.local(found, flags) {
                self.pending.push(decl.0);
            }
            if !self.take(Op::Comma) {
                break;
            }
        }
        let locals = self.list_from(mark);
        Some(if locals.is_empty() { StmtKind::Quiet } else { StmtKind::Local(locals) })
    }

    fn local(&mut self, found: Declarator, flags: Flags) -> Option<DeclId> {
        let part = found.path.and_then(|path| self.program.path(path).last().copied());
        let name = part.map_or(Symbol::NONE, |part| part.name);
        if let Some(params) = found.params {
            let inner = self.scope;
            self.scope = self.program.scope_of(inner).parent.unwrap_or(inner);
            let tail = self.tail();
            let decl = Decl::new(DeclKind::Function, name, found.at, self.scope);
            let id = self.program.declare(Decl {
                inner: Some(inner),
                ty: Some(tail.result.unwrap_or(found.ty)),
                params,
                flags: flags.with(if found.variadic { Flags::VARIADIC } else { Flags::default() }),
                live: self.live,
                ..decl
            });
            self.program.scopes[inner.0 as usize].owner = Some(id);
            return None;
        }
        let decl = Decl::new(DeclKind::Variable, name, found.at, self.scope);
        let id = self.program.declare(Decl { ty: Some(found.ty), flags, live: self.live, ..decl });
        let init = self.initializer();
        self.program.decls[id.0 as usize].init = init;
        Some(id)
    }

    fn initializer(&mut self) -> Init {
        match self.token().kind {
            TokenKind::Op(Op::Assign) => {
                self.at += 1;
                Init::Value(self.assignment())
            }
            TokenKind::Op(Op::OpenParen) => Init::Paren(self.arguments()),
            TokenKind::Op(Op::OpenBrace) => Init::Braces(self.braces()),
            _ => Init::None,
        }
    }

    fn bindings(&mut self, plain: TypeNodeId, flags: Flags) -> Option<Option<(List, TypeNodeId)>> {
        let (open, ..) = self.skim_pointers(self.at);
        let list = match self.kind(open) {
            TokenKind::Op(Op::OpenBracket) => true,
            TokenKind::Op(Op::OpenParen) => {
                let closed = self.partner(open)?;
                !self.opens_declarator(open)
                    && is_free_name(self.kind(open + 1))
                    && self.kind(open + 2) == TokenKind::Op(Op::Comma)
                    && self.kind(closed + 1) == TokenKind::Op(Op::Assign)
            }
            _ => false,
        };
        if !list {
            return None;
        }
        let ty = self.pointers(plain);
        let Some(close) = self.closing() else { return Some(None) };
        let mark = self.pending.len();
        let ((), complete) = self.inside(close, |parser| {
            while let Some(name) = parser.name().filter(|name| !name.is_reserved()) {
                let decl = Decl::new(DeclKind::Binding, name, parser.offset(), parser.scope);
                let id = parser.program.declare(Decl { ty: Some(ty), flags, live: parser.live, ..decl });
                parser.pending.push(id.0);
                parser.at += 1;
                if !parser.take(Op::Comma) {
                    return;
                }
            }
        });
        let locals = self.list_from(mark);
        Some(complete.then_some((locals, ty)))
    }

    fn open_scope(&mut self) {
        self.scope = self.program.scope(ScopeKind::Block, Some(self.scope), None);
    }

    fn head(&mut self) -> Option<Head> {
        if !self.is(Op::OpenParen) {
            self.program.stuck.push((self.at, Stuck::Paren));
            return None;
        }
        let close = self.closing()?;
        let (head, complete) = self.inside(close, |parser| {
            let mut first = None;
            let split = parser.next_at_top(parser.at, Op::Semicolon);
            if let Some(split) = split {
                parser.open_scope();
                first = Some(parser.init_statement(split));
            }
            if parser.is_declaration() != Some(true) {
                return Some(Head { first, test: Some(parser.expression()) });
            }
            if split.is_none() {
                parser.open_scope();
            }
            let start = parser.offset();
            let kind = parser.declaration_kind()?;
            let last = parser.finished(kind, start);
            let Some(before) = first else { return Some(Head { first: Some(last), test: None }) };
            match (parser.program.stmt_kind(before), kind) {
                (StmtKind::Local(a), StmtKind::Local(b)) => {
                    let all: Vec<DeclId> = parser.program.list(a).chain(parser.program.list(b)).collect();
                    let all = parser.program.add_list(all);
                    Some(Head { first: Some(parser.finished(StmtKind::Local(all), start)), test: None })
                }
                (StmtKind::Quiet, _) => Some(Head { first: Some(last), test: None }),
                _ => None,
            }
        });
        head.filter(|_| complete)
    }

    fn init_statement(&mut self, split: u32) -> StmtId {
        let end = std::mem::replace(&mut self.end, split + 1);
        let first = self.statement();
        (self.at, self.end) = (split + 1, end);
        first
    }

    fn next_at_top(&self, from: u32, op: Op) -> Option<u32> {
        let mut k = from;
        while k < self.end {
            if self.kind(k) == TokenKind::Op(op) {
                return Some(k);
            }
            k = self.partner(k).unwrap_or(k) + 1;
        }
        None
    }

    fn if_statement(&mut self) -> StmtId {
        let outer = self.scope;
        let mut branches: Vec<Branch> = Vec::new();
        let mut no = None;
        loop {
            let start = self.offset();
            self.at += 1;
            let mut constant = self.take_word(Symbol::CONSTEXPR);
            let mut head = None;
            if self.is(Op::Not) || self.name() == Some(Symbol::CONSTEVAL) {
                self.take(Op::Not);
                if self.take_word(Symbol::CONSTEVAL) {
                    constant = true;
                    let test = self.program.expr(ExprKind::Opaque, Span { start, end: self.end_before(self.at) });
                    head = Some(Head { first: None, test: Some(test) });
                }
            } else {
                head = self.head();
            }
            let Some(head) = head else {
                no = Some(self.opaque_statement());
                break;
            };
            let yes = self.substatement();
            branches.push(Branch { start, first: head.first, test: head.test, yes, constant });
            if !self.take_word(Symbol::ELSE) {
                break;
            }
            if self.name() != Some(Symbol::IF) {
                no = Some(self.substatement());
                break;
            }
        }
        self.scope = outer;
        while let Some(Branch { start, first, test, yes, constant }) = branches.pop() {
            no = Some(self.finished(StmtKind::If { first, test, yes, no, constant }, start));
        }
        no.unwrap_or_else(|| self.opaque_statement())
    }

    fn substatement(&mut self) -> StmtId {
        let start = self.offset();
        let labelled = |kind: TokenKind, next: TokenKind| {
            matches!(kind, TokenKind::Name(Symbol::CASE | Symbol::DEFAULT))
                || is_free_name(kind) && next == TokenKind::Op(Op::Colon)
        };
        let outer = self.scope;
        let first = self.token().kind;
        let result = if labelled(first, self.kind(self.at + 1)) {
            let mark = self.pending.len();
            self.open_scope();
            loop {
                let label = labelled(self.token().kind, self.kind(self.at + 1));
                let one = self.statement();
                self.pending.push(one.0);
                if !label || self.at >= self.end {
                    break;
                }
            }
            let list = self.list_from(mark);
            self.finished(StmtKind::Block(list), start)
        } else {
            let may_declare = match first {
                TokenKind::Name(word) => {
                    !word.is_reserved()
                        || is_builtin(word)
                        || is_specifier(word)
                        || matches!(word, Symbol::AUTO | Symbol::CONST | Symbol::DECLTYPE | Symbol::TYPENAME)
                }
                _ => false,
            };
            if may_declare && self.is_declaration() != Some(false) {
                self.open_scope();
            }
            self.statement()
        };
        self.scope = outer;
        result
    }

    fn for_statement(&mut self) -> StmtId {
        let (start, outer) = (self.offset(), self.scope);
        self.at += 1;
        let open = self.at;
        let Some(close) = self.closing().filter(|_| self.is(Op::OpenParen)) else { return self.opaque_statement() };
        let end = std::mem::replace(&mut self.end, close);
        let split = self.next_at_top(self.at + 1, Op::Semicolon);
        let last = split.and_then(|split| self.next_at_top(split + 1, Op::Semicolon));
        let colon = self.next_at_top(split.unwrap_or(self.at) + 1, Op::Colon);
        self.end = end;
        self.open_scope();
        let kind = match (split, last, colon) {
            (Some(split), Some(last), _) => self.classic_for(close, split, last),
            (_, None, Some(colon)) => self.each_for(close, split, colon),
            _ => None,
        };
        let result = match kind {
            Some(kind) => self.finished(kind, start),
            None => {
                self.at = close + 1;
                self.program.declare_unsure(self.scope, open..close);
                self.substatement();
                self.finished(StmtKind::Opaque, start)
            }
        };
        self.scope = outer;
        result
    }

    fn classic_for(&mut self, close: u32, split: u32, last: u32) -> Option<StmtKind> {
        let (parts, _) = self.inside(close, |parser| {
            let first = if parser.at == split { None } else { Some(parser.init_statement(split)) };
            parser.at = split + 1;
            let mut test = None;
            if parser.at < last {
                let end = std::mem::replace(&mut parser.end, last);
                test = parser.declared_condition(last).or_else(|| Some(parser.expression()));
                if parser.at < last {
                    test = Some(parser.give_up());
                }
                parser.end = end;
            }
            parser.at = last + 1;
            let step = (parser.at < parser.end).then(|| parser.expression());
            (first, test, step)
        });
        let (first, test, step) = parts;
        let body = self.substatement();
        Some(StmtKind::For { first, test, step, body })
    }

    /// `for (...; bool ok = i < 3; ...)`; the compiler takes one variable there.
    fn declared_condition(&mut self, last: u32) -> Option<ExprId> {
        let (from, first, mark) = (self.at, self.program.decls.len(), self.program.stuck.len());
        if self.is_declaration() != Some(true) {
            return None;
        }
        let read = self.declaration_kind().is_some() && self.at == last && self.program.decls.len() == first + 1;
        match self.program.decls.last().map(|decl| decl.init) {
            Some(Init::Value(value)) if read => Some(value),
            _ => {
                self.at = from;
                self.program.stuck.truncate(mark);
                None
            }
        }
    }

    fn each_for(&mut self, close: u32, split: Option<u32>, colon: u32) -> Option<StmtKind> {
        let (parts, complete) = self.inside(close, |parser| {
            if let Some(split) = split {
                let first = parser.init_statement(split);
                parser.pending.push(first.0);
            }
            let scope = parser.scope;
            let end = std::mem::replace(&mut parser.end, colon);
            let flags = parser.specifiers();
            let read = parser.plain_type().and_then(|plain| match parser.bindings(plain, flags) {
                Some(found) => found.map(|(locals, _)| (locals, true)),
                None => {
                    let found = parser.declarator(plain).filter(|found| found.params.is_none())?;
                    let id = parser.local(found, flags)?;
                    Some((parser.program.add_list([id]), false))
                }
            });
            let read = read.filter(|_| parser.at == colon);
            (parser.at, parser.end) = (colon + 1, end);
            let around = parser.program.scope_of(scope).parent.filter(|_| split.is_none());
            parser.scope = around.unwrap_or(scope);
            let range = parser.expression();
            parser.scope = scope;
            read.map(|(locals, bindings)| (locals, bindings, range))
        });
        let first = split.is_some().then(|| self.pending.pop()).flatten().map(StmtId);
        let (locals, bindings, range) = parts.filter(|_| complete)?;
        let start = self.program.expr_span(range).start;
        let body = self.substatement();
        let each = StmtKind::Each { locals, bindings, range, body };
        let Some(first) = first else { return Some(each) };
        let each = self.finished(each, start);
        Some(StmtKind::Block(self.program.add_list([first, each])))
    }

    fn try_statement(&mut self) -> StmtId {
        let start = self.offset();
        self.at += 1;
        if !self.is(Op::OpenBrace) {
            return self.opaque_statement();
        }
        let body = self.block();
        let mark = self.pending.len();
        while self.take_word(Symbol::CATCH) {
            let handler = self.handler();
            self.pending.push(handler.0);
        }
        let handlers = self.list_from(mark);
        self.finished(StmtKind::Try { body, handlers }, start)
    }

    fn handler(&mut self) -> StmtId {
        let (start, outer, open) = (self.offset(), self.scope, self.at);
        let Some(close) = self.closing().filter(|_| self.is(Op::OpenParen)) else { return self.opaque_statement() };
        self.open_scope();
        let mark = self.pending.len();
        let (local, complete) = self.inside(close, |parser| {
            if parser.take(Op::Ellipsis) {
                return None;
            }
            let flags = parser.specifiers();
            let plain = parser.plain_type()?;
            let found = parser.declarator(plain)?;
            parser.local(found, flags)
        });
        match local {
            Some(local) if complete => {
                let locals = self.program.add_list([local]);
                let first = self.finished(StmtKind::Local(locals), start);
                self.pending.push(first.0);
            }
            None if complete => {}
            _ => self.program.declare_unsure(self.scope, open..close),
        }
        let body = if self.is(Op::OpenBrace) { self.block() } else { self.opaque_statement() };
        self.pending.push(body.0);
        let list = self.list_from(mark);
        self.scope = outer;
        self.finished(StmtKind::Block(list), start)
    }

    fn count_values(&mut self, value: ExprId, whole: bool) {
        let (mut count, mut at) = (1, value);
        while let ExprKind::Binary { op: Op::Comma, left, .. } = self.program.expr_kind(at) {
            (count, at) = (count + 1, left);
        }
        if count > 1 || matches!(self.program.expr_kind(value), ExprKind::Literal(_)) {
            self.program.yields.insert(value, if whole { count } else { 1 });
        }
    }

    pub fn block(&mut self) -> StmtId {
        let Some(close) = self.closing() else { return self.opaque_statement() };
        let start = self.offset();
        let end = std::mem::replace(&mut self.end, close);
        self.at += 1;
        let list = self.statements();
        (self.at, self.end) = (close + 1, end);
        self.finished(StmtKind::Block(list), start)
    }

    fn statements(&mut self) -> List {
        let outer = self.scope;
        self.open_scope();
        let mark = self.pending.len();
        while self.at < self.end {
            let one = self.statement();
            self.pending.push(one.0);
        }
        self.scope = outer;
        self.list_from(mark)
    }

    pub fn opaque_statement(&mut self) -> StmtId {
        let (from, start) = (self.at, self.offset());
        while self.at < self.end {
            let kind = self.token().kind;
            let close = self.closing();
            self.at = close.unwrap_or(self.at) + 1;
            let ends = match kind {
                TokenKind::Op(Op::Semicolon) => true,
                TokenKind::Op(Op::OpenBrace) => close.is_some() && matches!(self.token().kind, TokenKind::Name(_)),
                _ => false,
            };
            if ends {
                break;
            }
        }
        self.program.declare_unsure(self.scope, from..self.at);
        self.finished(StmtKind::Opaque, start)
    }

    pub(super) fn delayed(&mut self, k: usize) {
        let decl = self.program.decls[k];
        let Some((from, to)) = decl.tokens else { return };
        (self.at, self.end, self.live) = (from, to, decl.live);
        self.scope = decl.inner.unwrap_or(decl.scope);
        let start = self.offset();
        match decl.kind {
            DeclKind::Variable
            | DeclKind::Field
            | DeclKind::Enumerator
            | DeclKind::Parameter
            | DeclKind::ValueParameter => {
                if let Some(first) = self.program.list::<DeclId>(decl.templates).next() {
                    self.scope = self.program.decl(first).scope;
                }
                self.program.decls[k].init = self.initializer();
            }
            DeclKind::Assert | DeclKind::Concept => {
                let test = self.assignment();
                self.program.decls[k].constraint = Some(test);
            }
            _ if decl.body.is_some() => {}
            _ => {
                if self.is(Op::Colon) {
                    self.program.decls[k].inits = self.member_inits();
                }
                let list = self.statements();
                self.program.decls[k].body = Some(self.finished(StmtKind::Block(list), start));
            }
        }
    }

    fn member_inits(&mut self) -> List {
        self.at += 1;
        let mark = self.pending.len();
        loop {
            let start = self.offset();
            let path = self.path_in(super::ty::PathIn::Type);
            let braces = self.is(Op::OpenBrace);
            let open = braces || self.is(Op::OpenParen);
            let (Some(path), true) = (path, open) else { break };
            let args = self.arguments();
            let one = self
                .program
                .expr(ExprKind::MemberInit { path, args, braces }, Span { start, end: self.end_before(self.at) });
            self.pending.push(one.0);
            self.take(Op::Ellipsis);
            if !self.take(Op::Comma) {
                break;
            }
        }
        let list = self.list_from(mark);
        while self.at < self.end && !self.take(Op::OpenBrace) {
            self.at = self.closing().filter(|_| !self.is(Op::OpenBrace)).unwrap_or(self.at) + 1;
        }
        list
    }
}

use super::skim::is_builtin;
use super::ty::PathIn;
use super::Parser;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Init, Live, ScopeId, ScopeKind, Stuck};
use crate::model::syntax::{
    Arm, CastKind, Constant, ExprId, ExprKind, List, Literal, Match, Path, Span, StmtKind, TypeNode, TypeNodeId,
};
use crate::model::tokens::TokenKind;
use crate::model::types::{Binding, Number};
use crate::model::words::{Op, Symbol};

fn precedence(op: Op) -> u8 {
    match op {
        Op::Or => 1,
        Op::And => 2,
        Op::Pipe => 3,
        Op::Caret => 4,
        Op::Amp => 5,
        Op::Equal | Op::NotEqual => 6,
        Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual => 7,
        Op::Spaceship => 8,
        Op::ShiftLeft | Op::ShiftRight => 9,
        Op::Plus | Op::Minus => 10,
        Op::Star | Op::Slash | Op::Percent => 11,
        Op::DotStar | Op::ArrowStar => 12,
        _ => 0,
    }
}

impl Parser<'_> {
    fn made(&mut self, kind: ExprKind, start: u32) -> ExprId {
        let end = self.end_before(self.at).max(start);
        self.program.expr(kind, Span { start, end })
    }

    pub fn expression(&mut self) -> ExprId {
        let start = self.offset();
        let mut left = self.assignment();
        while self.take(Op::Comma) {
            let right = self.assignment();
            left = self.made(ExprKind::Binary { op: Op::Comma, left, right }, start);
        }
        left
    }

    pub fn assignment(&mut self) -> ExprId {
        self.deeper(|parser| Some(parser.read_assignment())).unwrap_or_else(|| self.give_up())
    }

    fn read_assignment(&mut self) -> ExprId {
        let start = self.offset();
        let left = self.binary(1);
        let Some((op, count)) = self.operator() else { return left };
        if op == Op::Question {
            self.at += 1;
            let yes = self.expression();
            if !self.take(Op::Colon) {
                return self.give_up();
            }
            let no = self.assignment();
            return self.made(ExprKind::Conditional { test: left, yes, no }, start);
        }
        if op != Op::Assign && op.without_assign().is_none() {
            return left;
        }
        self.at += count;
        let value = self.assignment();
        self.made(ExprKind::Assign { op, target: left, value }, start)
    }

    fn binary(&mut self, least: u8) -> ExprId {
        let start = self.offset();
        let mut left = self.unary();
        while let Some((op, count)) = self.operator() {
            let own = precedence(op);
            if own < least || own == 0 {
                break;
            }
            self.at += count;
            let right = self.binary(own + 1);
            left = self.made(ExprKind::Binary { op, left, right }, start);
        }
        left
    }

    fn unary(&mut self) -> ExprId {
        let start = self.offset();
        let op = match self.token().kind {
            TokenKind::Op(op) => op,
            TokenKind::Name(_) => match self.spelled_operator(self.at) {
                Some(op) => op,
                None => return self.postfix(),
            },
            _ => return self.postfix(),
        };
        match op {
            Op::Plus | Op::Minus | Op::Not | Op::Tilde | Op::Star | Op::Amp | Op::Increment | Op::Decrement => {
                self.at += 1;
                let value = self.operand();
                self.made(ExprKind::Unary { op, value, postfix: false }, start)
            }
            Op::OpenParen if self.is_arrow_lambda() => {
                let lambda = self.lambda();
                self.postfix_of(lambda, start)
            }
            Op::OpenParen => match self.cast_here() {
                Some(true) => self.plain_cast(),
                Some(false) => self.postfix(),
                None => self.skip_unclear(),
            },
            _ => self.postfix(),
        }
    }

    fn operand(&mut self) -> ExprId {
        self.deeper(|parser| Some(parser.unary())).unwrap_or_else(|| self.give_up())
    }

    fn cast_here(&self) -> Option<bool> {
        let Some(close) = self.closing() else { return Some(false) };
        let certain = match self.kind(close + 1) {
            TokenKind::Name(_) | TokenKind::Number | TokenKind::Text | TokenKind::Char => true,
            TokenKind::Op(Op::Not | Op::Tilde) => true,
            TokenKind::Op(
                Op::OpenParen
                | Op::OpenBrace
                | Op::OpenBracket
                | Op::Plus
                | Op::Minus
                | Op::Star
                | Op::Amp
                | Op::Increment
                | Op::Decrement
                | Op::Scope,
            ) => false,
            _ => return Some(false),
        };
        self.holds_type(close).or(certain.then_some(true))
    }

    fn plain_cast(&mut self) -> ExprId {
        let start = self.offset();
        let Some(close) = self.closing() else { return self.give_up() };
        let mark = self.program.stuck.len();
        let (Some(ty), true) = self.inside(close, |parser| parser.type_id()) else {
            self.program.stuck.truncate(mark);
            return self.skip_unclear();
        };
        let value = self.operand();
        self.made(ExprKind::Cast { kind: CastKind::Plain, ty, value }, start)
    }

    fn is_arrow_lambda(&self) -> bool {
        self.closing().is_some_and(|close| self.kind(close + 1) == TokenKind::Op(Op::FatArrow))
    }

    fn postfix(&mut self) -> ExprId {
        let start = self.offset();
        let value = self.primary();
        self.postfix_of(value, start)
    }

    fn postfix_of(&mut self, mut value: ExprId, start: u32) -> ExprId {
        loop {
            let TokenKind::Op(op) = self.token().kind else { return value };
            let kind = match op {
                Op::OpenParen => {
                    let mark = self.program.stuck.len();
                    let tokens = &self.program.tokens;
                    let is_builtin = tokens
                        .name(self.at.wrapping_sub(1))
                        .is_some_and(|name| tokens.names.text(name).starts_with("__"));
                    let args = self.arguments();
                    if is_builtin {
                        self.program.stuck.truncate(mark);
                    }
                    ExprKind::Call { callee: value, args }
                }
                Op::OpenBracket => {
                    let mark = self.program.stuck.len();
                    let args = self.arguments();
                    let tokens = &self.program.tokens;
                    let is_range = |at: u32| tokens.is(at, Op::Colon) && !tokens.is(at + 1, Op::CloseBracket);
                    if self.program.stuck[mark..].iter().any(|&(at, _)| is_range(at)) {
                        self.program.stuck.truncate(mark);
                    }
                    ExprKind::Index { base: value, args }
                }
                Op::Dot | Op::Arrow => {
                    self.at += 1;
                    self.take_word(Symbol::TEMPLATE);
                    let Some(path) = self.path_in(PathIn::Member) else { return self.give_up() };
                    ExprKind::Member { base: value, path, arrow: op == Op::Arrow }
                }
                Op::Increment | Op::Decrement => {
                    self.at += 1;
                    ExprKind::Unary { op, value, postfix: true }
                }
                _ => return value,
            };
            value = self.made(kind, start);
        }
    }

    fn primary(&mut self) -> ExprId {
        let start = self.offset();
        match self.token().kind {
            TokenKind::Number | TokenKind::Text | TokenKind::Char => self.literal(),
            TokenKind::Name(word) if word.is_reserved() => self.reserved(word, start),
            TokenKind::Name(Symbol::MATCH) if self.is_match() => {
                let (from, end, scope, mark) = (self.at, self.end, self.scope, self.pending.len());
                let stops = self.program.stuck.len();
                if let Some(found) = self.deeper(|parser| parser.read_match()) {
                    let expr = self.made(ExprKind::Opaque, start);
                    self.program.matches.insert(expr, found);
                    return expr;
                }
                (self.at, self.end, self.scope) = (from, end, scope);
                self.pending.truncate(mark);
                self.program.stuck.truncate(stops);
                self.at = self.partner(self.at + 1).and_then(|close| self.partner(close + 1)).unwrap_or(self.at) + 1;
                self.made(ExprKind::Opaque, start)
            }
            TokenKind::Name(Symbol::OFFSETOF)
                if self.kind(self.at + 1) == TokenKind::Op(Op::OpenParen) && !self.is_visible(Symbol::OFFSETOF) =>
            {
                self.at = self.partner(self.at + 1).unwrap_or(self.at) + 1;
                self.made(ExprKind::SizeOf, start)
            }
            TokenKind::Name(Symbol::NULL) if !self.is_visible(Symbol::NULL) => {
                self.at += 1;
                self.made(ExprKind::Literal(Literal::Null), start)
            }
            TokenKind::Name(_) | TokenKind::Op(Op::Scope) => self.named(),
            TokenKind::Op(Op::OpenParen) => {
                let Some(close) = self.closing() else { return self.give_up() };
                let mark = self.program.stuck.len();
                let (value, complete) = self.inside(close, |parser| parser.expression());
                if self.program.stuck[mark..].iter().any(|&(at, _)| self.program.tokens.is(at, Op::Ellipsis)) {
                    self.program.stuck.truncate(mark);
                }
                if complete {
                    value
                } else {
                    self.made(ExprKind::Opaque, start)
                }
            }
            TokenKind::Op(Op::OpenBrace) => self.braces(),
            TokenKind::Op(Op::OpenBracket) => self.lambda(),
            _ => self.give_up(),
        }
    }

    pub(super) fn is_match(&self) -> bool {
        self.kind(self.at + 1) == TokenKind::Op(Op::OpenParen)
            && self.partner(self.at + 1).is_some_and(|close| self.kind(close + 1) == TokenKind::Op(Op::OpenBrace))
    }

    fn read_match(&mut self) -> Option<Match> {
        self.at += 1;
        let close = self.closing()?;
        let (test, complete) = self.inside(close, |parser| parser.expression());
        let close = self.closing().filter(|_| complete)?;
        let (arms, complete) = self.inside(close, |parser| {
            let mut arms = Vec::new();
            while parser.at < parser.end {
                parser.pattern()?;
                if parser.is(Op::OpenBrace) {
                    arms.push(Arm::Block(parser.block()));
                    parser.take(Op::Comma);
                } else {
                    arms.push(Arm::Value(parser.assignment()));
                    if !parser.take(Op::Comma) {
                        break;
                    }
                }
            }
            Some(arms)
        });
        arms.filter(|_| complete).map(|arms| Match { test, arms })
    }

    /// A single name could be a new variable, so only numbers, texts, `_` and `A::b` are read.
    fn pattern(&mut self) -> Option<()> {
        self.take_word(Symbol::CASE);
        loop {
            self.take(Op::Minus);
            match self.token().kind {
                TokenKind::Number | TokenKind::Text | TokenKind::Char => self.at += 1,
                TokenKind::Name(Symbol::TRUE | Symbol::FALSE) => self.at += 1,
                TokenKind::Name(word) if self.program.tokens.names.text(word) == "_" => self.at += 1,
                TokenKind::Name(word) if !word.is_reserved() && self.kind(self.at + 1) == TokenKind::Op(Op::Scope) => {
                    self.path_in(PathIn::Expression)?;
                }
                TokenKind::Name(Symbol::DEFAULT) => {
                    self.program.stuck.push((self.at, Stuck::Value));
                    return None;
                }
                _ => return None,
            }
            if !self.take(Op::Pipe) {
                return self.take(Op::FatArrow).then_some(());
            }
        }
    }

    fn named(&mut self) -> ExprId {
        let start = self.offset();
        let Some(path) = self.path_in(PathIn::Expression) else { return self.give_up() };
        let braces = self.is(Op::OpenBrace);
        if (braces || self.is(Op::OpenParen)) && self.path_is_type(path).unwrap_or(braces) {
            let ty = self.program.type_node(TypeNode::Named { path, scope: self.scope });
            return self.constructed(ty, start);
        }
        self.made(ExprKind::Name { path, scope: self.scope }, start)
    }

    fn path_is_type(&self, path: Path) -> Option<bool> {
        let parts = self.program.path(path);
        let mut names = [Symbol::NONE; 8];
        for (name, part) in names.iter_mut().zip(parts) {
            *name = part.name;
        }
        self.is_type_name(&names[..parts.len()], path.global, parts.last().is_some_and(|part| part.args.is_some()))
    }

    fn constructed(&mut self, ty: TypeNodeId, start: u32) -> ExprId {
        let braces = self.is(Op::OpenBrace);
        if !(braces || self.is(Op::OpenParen)) {
            return self.give_up();
        }
        let args = self.arguments();
        self.made(ExprKind::Construct { ty, args, braces }, start)
    }

    fn reserved(&mut self, word: Symbol, start: u32) -> ExprId {
        let literal = match word {
            Symbol::TRUE => Some(Literal::Number(Number::Bool, Some(Constant::Int(1)))),
            Symbol::FALSE => Some(Literal::Number(Number::Bool, Some(Constant::Int(0)))),
            Symbol::NULLPTR => Some(Literal::Null),
            _ => None,
        };
        if let Some(literal) = literal {
            self.at += 1;
            return self.made(ExprKind::Literal(literal), start);
        }
        match word {
            Symbol::THIS => {
                self.at += 1;
                self.made(ExprKind::This, start)
            }
            Symbol::STATIC_CAST => self.named_cast(CastKind::Static),
            Symbol::REINTERPRET_CAST => self.named_cast(CastKind::Reinterpret),
            Symbol::CONST_CAST => self.named_cast(CastKind::Const),
            Symbol::DYNAMIC_CAST => self.named_cast(CastKind::Dynamic),
            Symbol::SIZEOF | Symbol::ALIGNOF => self.size_of(),
            Symbol::NEW => self.new_expression(),
            Symbol::DELETE => {
                self.at += 1;
                let array = self.is(Op::OpenBracket) && self.kind(self.at + 1) == TokenKind::Op(Op::CloseBracket);
                self.at += if array { 2 } else { 0 };
                let value = self.operand();
                self.made(ExprKind::Delete { value, array }, start)
            }
            Symbol::TYPEID if self.kind(self.at + 1) == TokenKind::Op(Op::OpenParen) => {
                self.at = self.partner(self.at + 1).unwrap_or(self.at) + 1;
                let expr = self.made(ExprKind::Opaque, start);
                self.program.homes.insert(expr, self.scope);
                expr
            }
            Symbol::NOEXCEPT if self.kind(self.at + 1) == TokenKind::Op(Op::OpenParen) => {
                self.at += 1;
                let checked = self.closing().map(|close| self.inside(close, |parser| parser.expression()).0);
                let right = self.made(ExprKind::Literal(Literal::Number(Number::Bool, None)), start);
                match checked {
                    Some(left) => self.made(ExprKind::Binary { op: Op::Comma, left, right }, start),
                    None => right,
                }
            }
            Symbol::REQUIRES => self.requires_expression(),
            Symbol::THROW => {
                self.at += 1;
                if !matches!(self.token().kind, TokenKind::End | TokenKind::Op(Op::Colon | Op::Semicolon | Op::Comma)) {
                    self.assignment();
                }
                self.made(ExprKind::Opaque, start)
            }
            Symbol::OPERATOR => self.named(),
            Symbol::DECLTYPE | Symbol::TYPENAME | Symbol::AUTO | Symbol::CONST => self.typed(start),
            _ if is_builtin(word) => self.typed(start),
            _ => self.give_up(),
        }
    }

    fn typed(&mut self, start: u32) -> ExprId {
        let Some(ty) = self.plain_type() else { return self.give_up() };
        if self.program.node(ty) == TypeNode::Opaque && !(self.is(Op::OpenParen) || self.is(Op::OpenBrace)) {
            return self.made(ExprKind::Opaque, start);
        }
        self.constructed(ty, start)
    }

    fn named_cast(&mut self, kind: CastKind) -> ExprId {
        let start = self.offset();
        self.at += 1;
        let Some(end) = self.skip_angles(self.at, false) else { return self.give_up() };
        let (ty, complete) = self.inside(end - 1, |parser| parser.type_id());
        let close = self.closing().filter(|_| self.is(Op::OpenParen));
        let (Some(ty), true, Some(close)) = (ty, complete, close) else { return self.give_up() };
        let (value, complete) = self.inside(close, |parser| parser.expression());
        let value = if complete { value } else { self.made(ExprKind::Opaque, start) };
        self.made(ExprKind::Cast { kind, ty, value }, start)
    }

    fn size_of(&mut self) -> ExprId {
        let start = self.offset();
        self.at += 1;
        self.take(Op::Ellipsis);
        match self.closing().filter(|_| self.is(Op::OpenParen)) {
            Some(close) if self.kind(close + 1) != TokenKind::Op(Op::Dot) => self.at = close + 1,
            _ => {
                self.operand();
            }
        }
        let expr = self.made(ExprKind::SizeOf, start);
        self.program.homes.insert(expr, self.scope);
        expr
    }

    fn new_expression(&mut self) -> ExprId {
        let start = self.offset();
        self.at += 1;
        if self.is(Op::OpenParen) {
            let Some(close) = self.closing() else { return self.give_up() };
            self.at = close + 1;
        }
        let Some(plain) = self.plain_type() else { return self.give_up() };
        let mut ty = self.pointers(plain);
        let mut size = None;
        if let Some(close) = self.closing().filter(|_| self.is(Op::OpenBracket)) {
            if close == self.at + 1 {
                self.program.unread.push((self.at, close));
                let start = self.offset();
                self.at = close + 1;
                size = Some(self.made(ExprKind::Opaque, start));
            } else {
                size = Some(self.inside(close, |parser| parser.expression()).0);
            }
            while let Some(close) = self.closing().filter(|_| self.is(Op::OpenBracket)) {
                let (more, _) = self.inside(close, |parser| parser.expression());
                ty = self.program.type_node(TypeNode::Array(ty, Some(more)));
            }
        }
        let braces = self.is(Op::OpenBrace);
        let args = (braces || self.is(Op::OpenParen)).then(|| self.arguments());
        self.made(ExprKind::New { ty, args, braces, size }, start)
    }

    pub fn arguments(&mut self) -> List {
        let mark = self.pending.len();
        match self.closing() {
            Some(close) => {
                self.inside(close, |parser| parser.items());
            }
            None => {
                let rest = self.opaque();
                self.pending.push(rest.0);
            }
        }
        self.list_from(mark)
    }

    fn items(&mut self) {
        while self.at < self.end {
            let (start, outer) = (self.offset(), std::mem::take(&mut self.doubtful));
            let named = if self.is(Op::Dot) { self.designated() } else { None };
            let mut value = named.unwrap_or_else(|| self.assignment());
            if self.take(Op::Ellipsis) {
                value = self.made(ExprKind::Expand(value), start);
            }
            if self.at < self.end && !self.is(Op::Comma) {
                value = self.give_up();
            }
            if std::mem::replace(&mut self.doubtful, outer) {
                value = self.made(ExprKind::Expand(value), start);
            }
            self.pending.push(value.0);
            if !self.take(Op::Comma) {
                self.at = self.end;
            }
        }
    }

    pub fn braces(&mut self) -> ExprId {
        let start = self.offset();
        if self.closing().is_none() {
            return self.give_up();
        }
        let designated = self.kind(self.at + 1) == TokenKind::Op(Op::Dot);
        let items = self.arguments();
        self.made(ExprKind::Braces { items, designated }, start)
    }

    fn designated(&mut self) -> Option<ExprId> {
        let start = self.offset();
        self.at += 1;
        let name = self.name()?;
        self.at += 1;
        if !self.take(Op::Assign) && !self.is(Op::OpenBrace) {
            return None;
        }
        let value = self.assignment();
        Some(self.made(ExprKind::Designated { name, value }, start))
    }

    pub fn path(&mut self) -> Option<Path> {
        self.path_in(PathIn::Expression)
    }

    pub fn opaque(&mut self) -> ExprId {
        let start = self.token().at;
        self.program.unread.push((self.at, self.end));
        self.at = self.end;
        let span = Span { start, end: self.token().at };
        self.program.expr(ExprKind::Opaque, span)
    }

    pub(super) fn give_up(&mut self) -> ExprId {
        self.program.stuck.push((self.at, Stuck::Value));
        self.skip_unclear()
    }

    fn skip_unclear(&mut self) -> ExprId {
        let (start, from) = (self.offset(), self.at);
        while self.at < self.end && !matches!(self.token().kind, TokenKind::Op(Op::Comma | Op::Semicolon)) {
            self.at = self.closing().unwrap_or(self.at) + 1;
        }
        self.program.unread.push((from, self.at));
        self.made(ExprKind::Opaque, start)
    }

    pub(super) fn requires_expression(&mut self) -> ExprId {
        let (start, outer) = (self.offset(), self.scope);
        self.at += 1;
        let mut params = List::default();
        if self.is(Op::OpenParen) {
            match self.parameters() {
                Some((list, _)) => params = list,
                None => self.at = self.closing().unwrap_or(self.at) + 1,
            }
        }
        let Some(close) = self.closing().filter(|_| self.is(Op::OpenBrace)) else {
            self.scope = outer;
            return self.give_up();
        };
        let mark = self.pending.len();
        self.inside(close, |parser| {
            while parser.at < parser.end {
                parser.requirement();
                while parser.at < parser.end && !parser.take(Op::Semicolon) {
                    parser.at = parser.closing().unwrap_or(parser.at) + 1;
                }
            }
        });
        let items = self.list_from(mark);
        let expr = self.made(ExprKind::Requires { params, items }, start);
        self.program.homes.insert(expr, self.scope);
        self.scope = outer;
        expr
    }

    fn requirement(&mut self) {
        let item = match self.token().kind {
            TokenKind::Name(Symbol::TYPENAME) => return,
            TokenKind::Name(Symbol::REQUIRES) if self.kind(self.at + 1) != TokenKind::Op(Op::OpenBrace) => {
                self.at += 1;
                self.expression()
            }
            TokenKind::Op(Op::OpenBrace) => match self.closing() {
                Some(close) => self.inside(close, |parser| parser.expression()).0,
                None => self.give_up(),
            },
            _ => self.expression(),
        };
        self.pending.push(item.0);
    }

    fn lambda(&mut self) -> ExprId {
        let start = self.offset();
        let (outer, live, end) = (self.scope, self.live, self.end);
        let mark = self.pending.len();
        let read =
            self.deeper(
                |parser| {
                    if parser.is(Op::OpenParen) {
                        parser.read_arrow_lambda()
                    } else {
                        parser.read_lambda()
                    }
                },
            );
        (self.scope, self.live, self.end) = (outer, live, end);
        match read {
            Some(function) => self.made(ExprKind::Lambda(function), start),
            None => {
                self.pending.truncate(mark);
                self.give_up()
            }
        }
    }

    fn read_lambda(&mut self) -> Option<DeclId> {
        let close = self.closing()?;
        let decl = Decl { live: self.live, ..Decl::new(DeclKind::Lambda, Symbol::NONE, self.offset(), self.scope) };
        let function = self.program.declare(decl);
        let scope = self.program.scope(ScopeKind::Function, Some(self.scope), Some(function));
        let mark = self.pending.len();
        let (_, complete) = self.inside(close, |parser| {
            while parser.at < parser.end {
                let capture = parser.capture(scope)?;
                parser.pending.push(capture.0);
                if !parser.take(Op::Comma) {
                    break;
                }
            }
            Some(())
        });
        let inits = self.list_from(mark);
        if !complete {
            return None;
        }
        self.scope = scope;
        let templates = if self.is(Op::Less) { self.template_parameters()? } else { List::default() };
        let mut tail = self.tail();
        let (mut params, mut variadic) = (List::default(), false);
        if self.is(Op::OpenParen) {
            (params, variadic) = self.parameters_in(scope)?;
            tail = self.tail();
        }
        if !self.is(Op::OpenBrace) {
            return None;
        }
        if !templates.is_empty() || self.program.list::<DeclId>(params).any(|param| self.is_generic(param)) {
            self.live = Live::WhenInstantiated;
        }
        let ty = tail.result.unwrap_or_else(|| self.program.type_node(TypeNode::Auto));
        let live = self.live;
        let body = self.block();
        let decl = &mut self.program.decls[function.0 as usize];
        (decl.inner, decl.ty, decl.body, decl.live) = (Some(scope), Some(ty), Some(body), live);
        (decl.params, decl.templates, decl.inits) = (params, templates, inits);
        decl.constraint = tail.constraint;
        decl.flags = tail.flags.with(if variadic { Flags::VARIADIC } else { Flags::default() });
        Some(function)
    }

    fn read_arrow_lambda(&mut self) -> Option<DeclId> {
        let decl = Decl { live: self.live, ..Decl::new(DeclKind::Lambda, Symbol::NONE, self.offset(), self.scope) };
        let (function, outer) = (self.program.declare(decl), self.scope);
        let scope = self.program.scope(ScopeKind::Function, Some(outer), Some(function));
        let (params, _) = self.parameters_in(scope)?;
        if self.program.list::<DeclId>(params).any(|param| self.is_generic(param)) {
            self.live = Live::WhenInstantiated;
        }
        self.take(Op::FatArrow);
        let (start, first) = (self.offset(), self.program.exprs.len());
        let body = if self.is(Op::OpenBrace) {
            self.block()
        } else {
            let value = self.assignment();
            let span = Span { start, end: self.end_before(self.at) };
            let result = self.program.stmt(StmtKind::Return(Some(value)), span);
            let list = self.program.add_list([result]);
            self.program.stmt(StmtKind::Block(list), span)
        };
        let captures = (first..self.program.exprs.len()).any(|k| self.is_outer_local(k, outer));
        let mark = self.pending.len();
        if captures {
            let all = self.made(ExprKind::Capture { name: None, by_reference: false, value: None }, start);
            self.pending.push(all.0);
        }
        let (inits, ty) = (self.list_from(mark), self.program.type_node(TypeNode::Auto));
        let live = self.live;
        let decl = &mut self.program.decls[function.0 as usize];
        (decl.inner, decl.ty, decl.body, decl.live) = (Some(scope), Some(ty), Some(body), live);
        (decl.params, decl.inits) = (params, inits);
        Some(function)
    }

    fn is_outer_local(&self, expr: usize, outer: ScopeId) -> bool {
        let path = match self.program.exprs[expr].0 {
            ExprKind::Name { path, .. } if path.end == path.start + 1 => path,
            ExprKind::This => return true,
            _ => return false,
        };
        let name = self.program.path(path)[0].name;
        let mut next = Some(outer);
        while let Some(scope) = next.map(|scope| self.program.scope_of(scope)) {
            if !matches!(scope.kind, ScopeKind::Block | ScopeKind::Function) {
                return false;
            }
            if scope.named(name).next().is_some() {
                return true;
            }
            next = scope.parent;
        }
        false
    }

    fn is_generic(&self, param: DeclId) -> bool {
        let mut ty = self.program.decl(param).ty;
        while let Some(id) = ty {
            ty = match self.program.node(id) {
                TypeNode::Auto => return true,
                TypeNode::Const(inner)
                | TypeNode::Pointer(inner)
                | TypeNode::Reference(inner, _)
                | TypeNode::Array(inner, _) => Some(inner),
                _ => None,
            };
        }
        self.program.decl(param).flags.has(Flags::PACK)
    }

    fn capture(&mut self, inner: ScopeId) -> Option<ExprId> {
        let start = self.offset();
        if self.take(Op::Assign) {
            return Some(self.made(ExprKind::Capture { name: None, by_reference: false, value: None }, start));
        }
        if self.is(Op::Star) && self.kind(self.at + 1) == TokenKind::Name(Symbol::THIS) {
            self.at += 2;
            let name = Some(Symbol::THIS);
            return Some(self.made(ExprKind::Capture { name, by_reference: false, value: None }, start));
        }
        let by_reference = self.take(Op::Amp);
        self.take(Op::Ellipsis);
        let at = self.offset();
        let name = match self.token().kind {
            TokenKind::Name(Symbol::THIS) => Symbol::THIS,
            TokenKind::Name(name) if !name.is_reserved() => name,
            TokenKind::End | TokenKind::Op(Op::Comma) if by_reference => {
                return Some(self.made(ExprKind::Capture { name: None, by_reference, value: None }, start));
            }
            _ => return None,
        };
        self.at += 1;
        self.take(Op::Ellipsis);
        let mut value = None;
        if self.take(Op::Assign) || self.is(Op::OpenBrace) || self.is(Op::OpenParen) {
            let init = self.assignment();
            value = Some(init);
            let mut ty = self.program.type_node(TypeNode::Auto);
            if by_reference {
                ty = self.program.type_node(TypeNode::Reference(ty, Binding::Lvalue));
            }
            let decl = Decl::new(DeclKind::Variable, name, at, inner);
            self.program.declare(Decl { ty: Some(ty), init: Init::Value(init), live: self.live, ..decl });
        }
        let by_reference = by_reference || name == Symbol::THIS;
        Some(self.made(ExprKind::Capture { name: Some(name), by_reference, value }, start))
    }
}

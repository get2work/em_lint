use super::skim::{is_builtin, is_free_name, is_specifier};
use super::Parser;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, ScopeId, ScopeKind, Stuck};
use crate::model::syntax::{ExprId, ExprKind, List, Part, Path, Span, TypeNode, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::types::Binding;
use crate::model::words::{Op, Symbol};

const PARTS_MAX: usize = 8;
const NOTHING: Part = Part { name: Symbol::NONE, at: 0, args: None };

#[derive(Clone, Copy, Debug)]
pub struct Declarator {
    pub path: Option<Path>,
    pub at: u32,
    pub ty: TypeNodeId,
    pub params: Option<List>,
    pub variadic: bool,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct Tail {
    pub flags: Flags,
    pub result: Option<TypeNodeId>,
    pub constraint: Option<ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PathIn {
    Type,
    Expression,
    Member,
    Declarator,
}

impl Parser<'_> {
    pub fn specifiers(&mut self) -> Flags {
        let mut flags = Flags::default();
        while let Some(word) = self.name() {
            let flag = match word {
                Symbol::STATIC => Flags::STATIC,
                Symbol::CONSTEXPR => Flags::CONSTEXPR,
                Symbol::CONSTEVAL => Flags::CONSTEVAL.with(Flags::CONSTEXPR),
                Symbol::INLINE => Flags::INLINE,
                Symbol::MUTABLE => Flags::MUTABLE,
                Symbol::VIRTUAL => Flags::VIRTUAL,
                Symbol::FRIEND => Flags::FRIEND,
                Symbol::EXTERN => {
                    if self.token_at(1).kind == TokenKind::Text {
                        self.at += 1;
                    }
                    Flags::EXTERN
                }
                Symbol::EXPLICIT | Symbol::ALIGNAS => {
                    let mut sure = true;
                    if self.token_at(1).kind == TokenKind::Op(Op::OpenParen) {
                        // `explicit(sizeof(T) > 4)` depends on `T`.
                        sure = self.token_at(2).kind == TokenKind::Name(Symbol::TRUE)
                            && self.token_at(3).kind == TokenKind::Op(Op::CloseParen);
                        self.at = self.partner(self.at + 1).unwrap_or(self.at);
                    }
                    if word == Symbol::EXPLICIT && sure {
                        Flags::EXPLICIT
                    } else {
                        Flags::default()
                    }
                }
                Symbol::THREAD_LOCAL | Symbol::REGISTER | Symbol::CONSTINIT | Symbol::EXPORT => Flags::default(),
                _ => break,
            };
            flags = flags.with(flag);
            self.at += 1;
        }
        flags
    }

    pub fn plain_type(&mut self) -> Option<TypeNodeId> {
        let mut constant = false;
        let mut node = loop {
            match self.token().kind {
                TokenKind::Name(Symbol::CONST) => constant = true,
                TokenKind::Name(
                    Symbol::VOLATILE | Symbol::TYPENAME | Symbol::STRUCT | Symbol::CLASS | Symbol::ENUM | Symbol::UNION,
                ) => {}
                TokenKind::Name(Symbol::AUTO) => {
                    self.at += 1;
                    break TypeNode::Auto;
                }
                TokenKind::Name(Symbol::DECLTYPE) => break self.decltype()?,
                TokenKind::Op(Op::OpenParen) => {
                    let close = self.closing()?;
                    let count = self.types_within(close);
                    let results = count.and_then(|_| self.result_types(close));
                    self.at = close + 1;
                    self.trailing = Flags::default();
                    let ty = self.program.type_node(TypeNode::Opaque);
                    if let Some(count) = count {
                        self.program.several.insert(ty, count);
                    }
                    if let Some(results) = results {
                        self.program.results.insert(ty, results);
                    }
                    return Some(ty);
                }
                TokenKind::Name(word) if is_builtin(word) => {
                    let part = Part { name: word, at: self.offset(), args: None };
                    self.at += 1;
                    break TypeNode::Named { path: self.program.add_path([part], false), scope: self.scope };
                }
                TokenKind::Name(_) | TokenKind::Op(Op::Scope) => {
                    break TypeNode::Named { path: self.path_in(PathIn::Type)?, scope: self.scope };
                }
                _ => return None,
            }
            self.at += 1;
        };
        let (mut trailing, mut constraint) = (Flags::default(), None);
        loop {
            match self.name() {
                Some(Symbol::CONST) => constant = true,
                Some(Symbol::VOLATILE) => {}
                Some(word) if is_specifier(word) => {
                    trailing = trailing.with(match word {
                        Symbol::STATIC => Flags::STATIC,
                        Symbol::CONSTEXPR => Flags::CONSTEXPR,
                        Symbol::INLINE => Flags::INLINE,
                        Symbol::MUTABLE => Flags::MUTABLE,
                        Symbol::EXTERN => Flags::EXTERN,
                        _ => Flags::default(),
                    });
                }
                Some(Symbol::AUTO) => match node {
                    TypeNode::Named { path, scope } => (node, constraint) = (TypeNode::Auto, Some((path, scope))),
                    _ => break,
                },
                _ => break,
            }
            self.at += 1;
        }
        self.trailing = trailing;
        let ty = self.program.type_node(node);
        if let Some(constraint) = constraint {
            self.program.constrained.insert(ty, constraint);
        }
        Some(if constant { self.program.type_node(TypeNode::Const(ty)) } else { ty })
    }

    fn result_types(&mut self, close: u32) -> Option<List> {
        let mark = self.pending.len();
        self.at += 1;
        loop {
            let read = self.plain_type().map(|plain| self.pointers(plain));
            let Some(ty) = read else { break };
            self.pending.push(ty.0);
            if !self.take(Op::Comma) {
                break;
            }
        }
        if self.at != close {
            self.pending.truncate(mark);
            return None;
        }
        Some(self.list_from(mark))
    }

    fn types_within(&self, close: u32) -> Option<u32> {
        let (mut count, mut depth) = (1, 0);
        for at in self.at + 1..close {
            match self.kind(at) {
                TokenKind::Op(Op::Less) => depth += 1,
                TokenKind::Op(Op::Greater) => depth -= 1,
                TokenKind::Op(Op::Comma) if depth == 0 => count += 1,
                TokenKind::Op(Op::Comma | Op::Scope | Op::Star | Op::Amp) | TokenKind::Name(_) => {}
                _ => return None,
            }
        }
        (count > 1 && depth == 0).then_some(count)
    }

    fn decltype(&mut self) -> Option<TypeNode> {
        self.at += 1;
        let close = self.closing()?;
        let auto = self.token_at(1).kind == TokenKind::Name(Symbol::AUTO) && close == self.at + 2;
        let (value, _) = self.inside(close, |parser| {
            if auto {
                parser.at = parser.end;
                return None;
            }
            Some(parser.expression())
        });
        let mut node = value.map_or(TypeNode::Opaque, TypeNode::Decltype);
        while self.is(Op::Scope) && is_free_name(self.token_at(1).kind) {
            self.at += 2;
            node = TypeNode::Opaque;
        }
        Some(node)
    }

    /// What stands in `sizeof(...)`, if it is certainly a type.
    pub(in crate::model) fn sized_type(&mut self) -> Option<TypeNodeId> {
        let skimmed = self.skim_type(self.at)?;
        self.names_a_type(&skimmed).filter(|&is_type| is_type)?;
        self.type_id()
    }

    /// The concept behind `->` in `{ a.size() } -> std::same_as<int64>;`
    pub(in crate::model) fn condition(&mut self) -> Option<ExprId> {
        let start = self.offset();
        let path = self.path_in(PathIn::Type)?;
        let span = Span { start, end: self.end_before(self.at) };
        Some(self.program.expr(ExprKind::Name { path, scope: self.scope }, span))
    }

    pub fn type_id(&mut self) -> Option<TypeNodeId> {
        let plain = self.plain_type()?;
        let declarator = self.declarator_in(plain, false)?;
        Some(declarator.ty)
    }

    pub fn declarator(&mut self, plain: TypeNodeId) -> Option<Declarator> {
        self.declarator_in(plain, true)
    }

    pub fn pointers(&mut self, plain: TypeNodeId) -> TypeNodeId {
        let mut ty = plain;
        loop {
            let node = match self.token().kind {
                TokenKind::Op(Op::Star) => TypeNode::Pointer(ty),
                TokenKind::Op(Op::Amp) => TypeNode::Reference(ty, Binding::Lvalue),
                TokenKind::Op(Op::And) => TypeNode::Reference(ty, Binding::Rvalue),
                TokenKind::Name(Symbol::CONST) if ty != plain => TypeNode::Const(ty),
                TokenKind::Name(Symbol::VOLATILE) if ty != plain => {
                    self.at += 1;
                    continue;
                }
                _ => match self.member_pointer(self.at) {
                    Some(star) => {
                        self.at = star;
                        TypeNode::Opaque
                    }
                    None => return ty,
                },
            };
            self.at += 1;
            ty = self.program.type_node(node);
        }
    }

    fn declarator_in(&mut self, plain: TypeNodeId, named: bool) -> Option<Declarator> {
        self.deeper(|parser| parser.read_declarator(plain, named))
    }

    fn read_declarator(&mut self, plain: TypeNodeId, named: bool) -> Option<Declarator> {
        let ty = self.pointers(plain);
        let mut out = Declarator { path: None, at: self.offset(), ty, params: None, variadic: false };
        if self.is(Op::OpenParen) {
            let single = named && is_free_name(self.token_at(1).kind) && self.closing() == Some(self.at + 2);
            if !single && self.opens_declarator(self.at) {
                return self.nested_declarator(ty, named);
            }
            if single {
                self.at += 1;
                let path = self.path_in(PathIn::Declarator)?;
                (out.at, out.path) = (self.program.path(path).last()?.at, Some(path));
                self.at += 1;
            }
        }
        if named
            && out.path.is_none()
            && (is_free_name(self.token().kind) || matches!(self.name(), Some(Symbol::OPERATOR)) || self.is(Op::Scope))
        {
            let path = self.path_in(PathIn::Declarator)?;
            out.at = self.program.path(path).last()?.at;
            out.path = Some(path);
        }
        if self.is(Op::OpenParen) {
            let function = !named || self.holds_parameters(self.at)?;
            if !function {
                return Some(out);
            }
            if out.path.is_some() {
                let mark = self.program.stuck.len();
                let in_code = self.program.scope_of(self.scope).kind == ScopeKind::Block;
                let read = self.parameters();
                if in_code {
                    self.program.stuck.truncate(mark);
                }
                let (params, variadic) = read?;
                (out.params, out.variadic) = (Some(params), variadic);
                return Some(out);
            }
        }
        out.ty = self.suffixes(ty)?;
        Some(out)
    }

    fn nested_declarator(&mut self, ty: TypeNodeId, named: bool) -> Option<Declarator> {
        let (open, close, end) = (self.at, self.closing()?, self.end);
        self.at = close + 1;
        let ty = self.suffixes(ty)?;
        let after = std::mem::replace(&mut self.at, open + 1);
        self.end = close;
        let inner = self.declarator_in(ty, named);
        let complete = self.at == close;
        (self.at, self.end) = (after, end);
        inner.filter(|_| complete)
    }

    fn suffixes(&mut self, ty: TypeNodeId) -> Option<TypeNodeId> {
        if self.is(Op::OpenParen) {
            if self.holds_parameters(self.at) == Some(false) {
                return Some(ty);
            }
            let scope = self.scope;
            let read = self.parameters();
            self.scope = scope;
            let (params, variadic) = read?;
            let tail = self.tail();
            // `= 0` gives a pointer to a function its value, it does not make it pure.
            if [Flags::PURE, Flags::DEFAULTED, Flags::DELETED].into_iter().any(|flag| tail.flags.has(flag)) {
                self.at -= 2;
            }
            let types: Vec<TypeNodeId> =
                self.program.list::<DeclId>(params).filter_map(|param| self.program.decl(param).ty).collect();
            let params = self.program.add_list(types);
            let result = tail.result.unwrap_or(ty);
            return Some(self.program.type_node(TypeNode::Function { result, params, variadic }));
        }
        let mark = self.pending.len();
        while self.is(Op::OpenBracket) {
            let Some(close) = self.closing() else {
                self.pending.truncate(mark);
                return None;
            };
            let empty = close == self.at + 1;
            let (size, _) = self.inside(close, |parser| if empty { u32::MAX } else { parser.expression().0 });
            self.pending.push(size);
        }
        let mut ty = ty;
        while self.pending.len() > mark {
            let size = self.pending.pop().filter(|&size| size != u32::MAX).map(ExprId);
            ty = self.program.type_node(TypeNode::Array(ty, size));
        }
        Some(ty)
    }

    pub fn tail(&mut self) -> Tail {
        let mut tail = Tail::default();
        loop {
            let flag = match self.token().kind {
                TokenKind::Name(Symbol::CONST) => Flags::CONST,
                TokenKind::Name(Symbol::MUTABLE) => Flags::MUTABLE,
                TokenKind::Name(Symbol::CONSTEXPR) => Flags::CONSTEXPR,
                TokenKind::Name(Symbol::CONSTEVAL) => Flags::CONSTEVAL.with(Flags::CONSTEXPR),
                TokenKind::Name(Symbol::STATIC) => Flags::STATIC,
                TokenKind::Name(Symbol::OVERRIDE) => Flags::OVERRIDE,
                TokenKind::Name(Symbol::FINAL) => Flags::FINAL,
                TokenKind::Name(Symbol::VOLATILE) => Flags::default(),
                TokenKind::Op(Op::Amp) => Flags::LVALUE_ONLY,
                TokenKind::Op(Op::And) => Flags::RVALUE_ONLY,
                TokenKind::Name(Symbol::NOEXCEPT) => {
                    if self.token_at(1).kind == TokenKind::Op(Op::OpenParen) {
                        self.at = self.partner(self.at + 1).unwrap_or(self.at);
                    }
                    Flags::default()
                }
                TokenKind::Name(Symbol::REQUIRES) => {
                    tail.constraint = self.requires_clause();
                    continue;
                }
                TokenKind::Op(Op::Arrow) => {
                    let start = self.at;
                    self.at += 1;
                    let plain = self.plain_type();
                    let Some(plain) = plain else {
                        self.at = start;
                        break;
                    };
                    let result = self.pointers(plain);
                    tail.result = Some(result);
                    if self.is(Op::OpenParen) && self.opens_declarator(self.at) {
                        tail.result = self.nested_declarator(result, false).map(|one| one.ty).or(tail.result);
                    }
                    continue;
                }
                TokenKind::Op(Op::Assign) => {
                    let flag = match self.token_at(1).kind {
                        TokenKind::Name(Symbol::DEFAULT) => Flags::DEFAULTED,
                        TokenKind::Name(Symbol::DELETE) => Flags::DELETED,
                        TokenKind::Number => Flags::PURE,
                        _ => break,
                    };
                    tail.flags = tail.flags.with(flag);
                    self.at += 2;
                    break;
                }
                _ => break,
            };
            tail.flags = tail.flags.with(flag);
            self.at += 1;
        }
        tail
    }

    pub fn requires_clause(&mut self) -> Option<ExprId> {
        let start = self.offset();
        if !self.take_word(Symbol::REQUIRES) {
            return None;
        }
        let mut all: Option<ExprId> = None;
        let mut op = Op::And;
        loop {
            let from = self.offset();
            let one = match self.token().kind {
                TokenKind::Op(Op::OpenParen) => {
                    let close = self.closing()?;
                    if self.kind(close - 1) == TokenKind::Op(Op::Ellipsis) {
                        self.at = close + 1;
                        let fold =
                            self.program.expr(ExprKind::Opaque, Span { start: from, end: self.end_before(close) });
                        self.program.homes.insert(fold, self.scope);
                        fold
                    } else {
                        self.inside(close, |parser| parser.expression()).0
                    }
                }
                TokenKind::Name(Symbol::REQUIRES) => self.requires_expression(),
                _ => {
                    let path = self.path_in(PathIn::Type)?;
                    let span = Span { start: from, end: self.end_before(self.at) };
                    self.program.expr(ExprKind::Name { path, scope: self.scope }, span)
                }
            };
            let span = Span { start, end: self.end_before(self.at) };
            all = Some(match all {
                Some(left) => self.program.expr(ExprKind::Binary { op, left, right: one }, span),
                None => one,
            });
            match self.token().kind {
                TokenKind::Op(next @ (Op::And | Op::Or)) => op = next,
                _ => return all,
            }
            self.at += 1;
        }
    }

    pub fn parameters(&mut self) -> Option<(List, bool)> {
        self.closing()?;
        let scope = self.program.scope(ScopeKind::Function, Some(self.scope), None);
        self.parameters_in(scope)
    }

    pub(super) fn parameters_in(&mut self, scope: ScopeId) -> Option<(List, bool)> {
        let close = self.closing()?;
        let outer = std::mem::replace(&mut self.scope, scope);
        let mark = self.pending.len();
        let mut stopped = 0;
        let (variadic, complete) = self.inside(close, |parser| {
            if parser.end == parser.at + 1 && parser.take_word(Symbol::VOID) {
                return false;
            }
            while parser.at < parser.end {
                if parser.take(Op::Ellipsis) {
                    return true;
                }
                stopped = parser.at;
                let Some(param) = parser.parameter() else { return false };
                stopped = parser.at;
                parser.pending.push(param.0);
                if parser.is(Op::Ellipsis) {
                    continue;
                }
                if !parser.take(Op::Comma) || parser.at == parser.end {
                    return false;
                }
            }
            false
        });
        let params = self.list_from(mark);
        let ended = self.kind(close - 1) != TokenKind::Op(Op::Comma);
        if !(complete && ended) {
            self.program.stuck.push((stopped, Stuck::Parameters));
            self.scope = outer;
            return None;
        }
        Some((params, variadic))
    }

    fn parameter(&mut self) -> Option<DeclId> {
        let mut flags = Flags::default();
        self.take_word(Symbol::THIS);
        if self.name() == Some(Symbol::OUT)
            && matches!(self.token_at(1).kind, TokenKind::Name(_) | TokenKind::Op(Op::Scope))
        {
            flags = Flags::OUT;
            self.at += 1;
        }
        flags = flags.with(self.specifiers());
        let plain = self.plain_type()?;
        let mut plain = self.pointers(plain);
        if self.is(Op::Ellipsis) {
            self.at += 1;
            flags = flags.with(Flags::PACK);
            let written = std::mem::replace(&mut plain, self.program.type_node(TypeNode::Opaque));
            self.program.expanded.insert(plain, written);
        }
        let found = self.declarator_in(plain, true)?;
        let ty = match found.params {
            Some(params) => {
                self.scope = self.program.scope_of(self.scope).parent?;
                let types: Vec<TypeNodeId> =
                    self.program.list::<DeclId>(params).filter_map(|param| self.program.decl(param).ty).collect();
                let params = self.program.add_list(types);
                self.program.type_node(TypeNode::Function { result: found.ty, params, variadic: found.variadic })
            }
            None => found.ty,
        };
        let name =
            found.path.and_then(|path| self.program.path(path).last().copied()).map_or(Symbol::NONE, |part| part.name);
        let tokens = self.is(Op::Assign).then(|| self.skip_initializer());
        let decl = Decl::new(DeclKind::Parameter, name, found.at, self.scope);
        Some(self.program.declare(Decl { ty: Some(ty), flags, tokens, live: self.live, ..decl }))
    }

    pub fn skip_initializer(&mut self) -> (u32, u32) {
        let from = self.at;
        while self.at < self.end {
            match self.token().kind {
                TokenKind::Op(Op::Comma | Op::Semicolon | Op::CloseParen | Op::CloseBracket | Op::CloseBrace) => break,
                TokenKind::Op(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => {
                    self.at = self.closing().unwrap_or(self.at);
                }
                TokenKind::Op(Op::Less) if self.at > from && self.opens_arguments_behind(self.at) => {
                    self.at = self.skip_angles(self.at, false).map_or(self.at, |end| end - 1);
                }
                _ => {}
            }
            self.at += 1;
        }
        (from, self.at)
    }

    fn opens_arguments_behind(&self, at: u32) -> bool {
        self.program.tokens.name(at - 1).is_some_and(|name| {
            let member = matches!(self.kind(at.wrapping_sub(2)), TokenKind::Op(Op::Dot | Op::Arrow | Op::Scope));
            self.opens_arguments(&[name], false, member && self.kind(at - 2) != TokenKind::Op(Op::Scope)) != Some(false)
        })
    }

    pub fn template_parameters(&mut self) -> Option<List> {
        let close = self.skip_angles(self.at, true)? - 1;
        let mark = self.pending.len();
        let ((), complete) = self.inside(close, |parser| {
            while parser.at < parser.end {
                let Some(param) = parser.template_parameter() else { return };
                parser.pending.push(param.0);
                if !parser.take(Op::Comma) {
                    return;
                }
            }
        });
        let params = self.list_from(mark);
        complete.then_some(params)
    }

    fn template_parameter(&mut self) -> Option<DeclId> {
        let mut decl = Decl { live: self.live, ..Decl::new(DeclKind::TypeParameter, Symbol::NONE, 0, self.scope) };
        if self.take_word(Symbol::TEMPLATE) {
            let outer = self.scope;
            self.scope = self.program.scope(ScopeKind::Function, Some(outer), None);
            let inner = self.template_parameters();
            self.scope = outer;
            decl.templates = inner?;
        }
        let typed = self.name() == Some(Symbol::TYPENAME) && {
            let skimmed = self.skim_type(self.at + 1);
            skimmed.is_some_and(|one| is_free_name(self.kind(self.skim_pointers(one.end).0)))
        };
        if matches!(self.name(), Some(Symbol::TYPENAME | Symbol::CLASS)) && !typed {
            self.at += 1;
        } else {
            let skimmed = self.skim_type(self.at)?;
            let named = is_free_name(self.kind(skimmed.end)) || self.kind(skimmed.end) == TokenKind::Op(Op::Ellipsis);
            let is_type = skimmed.certain || !named || self.names_a_type(&skimmed) == Some(true);
            if is_type && !(named && self.names_a_concept(&skimmed)) {
                return self.value_parameter(decl);
            }
            let start = self.offset();
            let path = self.path_in(PathIn::Type)?;
            let span = Span { start, end: self.end_before(self.at) };
            decl.constraint = Some(self.program.expr(ExprKind::Name { path, scope: self.scope }, span));
        }
        if self.take(Op::Ellipsis) {
            decl.flags = Flags::PACK;
        }
        decl.at = self.offset();
        if let Some(name) = self.name().filter(|name| !name.is_reserved()) {
            decl.name = name;
            self.at += 1;
        }
        if self.take(Op::Assign) {
            decl.ty = Some(self.type_id()?);
        }
        Some(self.program.declare(decl))
    }

    fn value_parameter(&mut self, decl: Decl) -> Option<DeclId> {
        let plain = self.plain_type()?;
        let mut flags = decl.flags;
        let plain = self.pointers(plain);
        if self.take(Op::Ellipsis) {
            flags = Flags::PACK;
        }
        let found = self.declarator_in(plain, true)?;
        let part = found.path.and_then(|path| self.program.path(path).last().copied());
        let tokens = self.is(Op::Assign).then(|| self.skip_initializer());
        Some(self.program.declare(Decl {
            kind: DeclKind::ValueParameter,
            name: part.map_or(Symbol::NONE, |part| part.name),
            at: found.at,
            ty: Some(found.ty),
            flags,
            tokens,
            ..decl
        }))
    }

    pub(super) fn path_in(&mut self, place: PathIn) -> Option<Path> {
        let mut parts = [NOTHING; PARTS_MAX];
        let mut count = 0;
        let global = self.take(Op::Scope);
        loop {
            let at = self.offset();
            let TokenKind::Name(word) = self.token().kind else {
                if self.is(Op::Tilde) && place != PathIn::Type {
                    self.at += 1;
                    self.path_end_of_destructor()?;
                    *parts.get_mut(count)? = Part { name: Symbol::DESTRUCTOR, at, args: None };
                    count += 1;
                    break;
                }
                return None;
            };
            let mut name = word;
            if word == Symbol::OPERATOR && place != PathIn::Type {
                name = self.operator_name()?;
            } else if word.is_reserved() {
                return None;
            } else {
                self.at += 1;
            }
            *parts.get_mut(count)? = Part { name, at, args: None };
            count += 1;
            if self.is(Op::Less) {
                let opens = match place {
                    PathIn::Type | PathIn::Declarator => true,
                    PathIn::Expression | PathIn::Member => {
                        let mut names = [Symbol::NONE; PARTS_MAX];
                        for (name, part) in names.iter_mut().zip(&parts[..count]) {
                            *name = part.name;
                        }
                        let opens = self.opens_arguments(&names[..count], global, place == PathIn::Member);
                        if opens.is_none() {
                            let end = self.skip_angles(self.at, false)?;
                            self.program.unread.push((self.at, end));
                            (self.at, self.doubtful) = (end, true);
                            return None;
                        }
                        opens == Some(true)
                    }
                };
                if opens {
                    parts[count - 1].args = Some(self.template_arguments()?);
                }
            }
            if !self.is(Op::Scope) || self.token_at(1).kind == TokenKind::Op(Op::Star) {
                break;
            }
            self.at += 1;
            self.take_word(Symbol::TEMPLATE);
        }
        Some(self.program.add_path(parts[..count].iter().copied(), global))
    }

    fn path_end_of_destructor(&mut self) -> Option<()> {
        let skimmed = self.skim_type(self.at)?;
        self.at = skimmed.end;
        Some(())
    }

    fn operator_name(&mut self) -> Option<Symbol> {
        self.at += 1;
        let (op, count) = match self.token().kind {
            TokenKind::Op(Op::OpenParen) => (Op::Call, 2),
            TokenKind::Op(Op::OpenBracket) => (Op::Index, 2),
            TokenKind::Text => {
                self.at += 1;
                let name = self.name()?;
                self.at += 1;
                return Some(name);
            }
            TokenKind::Name(Symbol::NEW | Symbol::DELETE) => {
                self.at += 1;
                if self.is(Op::OpenBracket) {
                    self.at += 2;
                }
                return Some(Symbol::OPERATOR);
            }
            TokenKind::Op(_) => self.operator()?,
            _ => return None,
        };
        self.at += count;
        Some(Symbol::operator(op))
    }

    pub(super) fn template_arguments(&mut self) -> Option<List> {
        let close = self.skip_angles(self.at, false)? - 1;
        let mark = self.pending.len();
        let ((), complete) = self.inside(close, |parser| {
            while parser.at < parser.end {
                let argument = parser.template_argument();
                parser.pending.push(argument.0);
                if !parser.take(Op::Comma) {
                    return;
                }
            }
        });
        let list = self.list_from(mark);
        complete.then_some(list)
    }

    fn template_argument(&mut self) -> TypeNodeId {
        let read = self.deeper(|parser| {
            if parser.starts_type_argument() {
                parser.type_id()
            } else {
                let value = parser.assignment();
                Some(parser.program.type_node(TypeNode::Value(value)))
            }
        });
        let known = read.filter(|_| self.at == self.end || self.is(Op::Comma));
        known.unwrap_or_else(|| {
            self.skip_initializer();
            self.program.type_node(TypeNode::Opaque)
        })
    }

    fn starts_type_argument(&self) -> bool {
        let Some(skimmed) = self.skim_type(self.at) else { return false };
        let (after, pointers, _) = self.skim_pointers(skimmed.end);
        match self.kind(after) {
            TokenKind::End | TokenKind::Op(Op::Comma | Op::Ellipsis) => {
                pointers > 0 || self.names_a_type(&skimmed) != Some(false)
            }
            TokenKind::Op(Op::OpenParen) if self.opens_declarator(after) && self.partner(after) == Some(after + 2) => {
                true
            }
            TokenKind::Op(Op::OpenParen | Op::OpenBracket) => self.names_a_type(&skimmed) == Some(true),
            _ => false,
        }
    }
}

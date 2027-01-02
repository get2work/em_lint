use super::Parser;
use crate::model::library::LibraryName;
use crate::model::program::{Decl, DeclKind, Extent, Flags, Found, ScopeKind};
use crate::model::syntax::{List, Part, TypeNode};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

const ANGLES_MAX: u32 = 2000;
const PATH_MAX: usize = 8;

#[derive(Clone, Copy)]
pub(super) struct Names {
    list: [Symbol; PATH_MAX],
    count: usize,
    global: bool,
    member: bool,
}

pub(super) const NO_NAMES: Names = Names { list: [Symbol::NONE; PATH_MAX], count: 0, global: false, member: false };

impl Names {
    fn slice(&self) -> &[Symbol] {
        &self.list[..self.count]
    }

    fn push(&mut self, name: Symbol) -> bool {
        let room = self.count < PATH_MAX;
        if room {
            self.list[self.count] = name;
            self.count += 1;
        }
        room
    }
}

pub const CONCEPTS: [&str; 9] = [
    "convertible_to",
    "destructible",
    "equality_comparable",
    "floating_point",
    "integral",
    "same_as",
    "signed_integral",
    "totally_ordered",
    "unsigned_integral",
];

#[derive(Clone, Copy)]
pub(super) struct Skimmed {
    pub end: u32,
    pub certain: bool,
    pub list: bool,
    auto: bool,
    names: Names,
}

pub(super) fn is_builtin(word: Symbol) -> bool {
    (Symbol::INT8.0..=Symbol::AINT64.0).contains(&word.0)
        || matches!(word, Symbol::BOOL | Symbol::CHAR | Symbol::VOID | Symbol::WCHAR)
}

impl Parser<'_> {
    /// `static const struct { ... } a = ...;`
    pub fn leads_to_new_type(&self) -> bool {
        let mut k = self.at;
        while matches!(self.kind(k), TokenKind::Name(word) if word == Symbol::CONST || is_specifier(word)) {
            k += 1;
        }
        let word = self.kind(k);
        if k == self.at
            || !matches!(word, TokenKind::Name(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::ENUM))
        {
            return false;
        }
        k += 1;
        if word == TokenKind::Name(Symbol::ENUM)
            && matches!(self.kind(k), TokenKind::Name(Symbol::STRUCT | Symbol::CLASS))
        {
            k += 1;
        }
        k += u32::from(is_free_name(self.kind(k)));
        matches!(self.kind(k), TokenKind::Op(Op::OpenBrace | Op::Colon))
            || self.kind(k) == TokenKind::Name(Symbol::FINAL)
    }
}

pub(super) fn is_specifier(word: Symbol) -> bool {
    matches!(
        word,
        Symbol::STATIC
            | Symbol::CONSTEXPR
            | Symbol::INLINE
            | Symbol::MUTABLE
            | Symbol::VIRTUAL
            | Symbol::EXPLICIT
            | Symbol::FRIEND
            | Symbol::EXTERN
            | Symbol::THREAD_LOCAL
            | Symbol::REGISTER
            | Symbol::CONSTINIT
            | Symbol::CONSTEVAL
            | Symbol::EXPORT
    )
}

pub(super) fn is_free_name(kind: TokenKind) -> bool {
    matches!(kind, TokenKind::Name(name) if !name.is_reserved())
}

impl Parser<'_> {
    pub(super) fn skim_type(&self, from: u32) -> Option<Skimmed> {
        let mut out = Skimmed { end: from, certain: false, list: false, auto: false, names: NO_NAMES };
        loop {
            match self.kind(out.end) {
                TokenKind::Name(Symbol::ALIGNAS) => {
                    out.end = self.partner(out.end + 1)? + 1;
                    out.certain = true;
                }
                TokenKind::Name(word) if !word.is_reserved() => {
                    self.skim_path(&mut out)?;
                    break;
                }
                TokenKind::Op(Op::Scope) => {
                    out.names.global = true;
                    out.end += 1;
                    self.skim_path(&mut out)?;
                    break;
                }
                TokenKind::Name(Symbol::DECLTYPE) => {
                    out.end = self.partner(out.end + 1)? + 1;
                    out.certain = true;
                    while self.kind(out.end) == TokenKind::Op(Op::Scope) && is_free_name(self.kind(out.end + 1)) {
                        out.end += 2;
                    }
                    break;
                }
                TokenKind::Name(word) if word == Symbol::AUTO || is_builtin(word) => {
                    out.auto = word == Symbol::AUTO;
                    out.certain = true;
                    out.end += 1;
                    break;
                }
                TokenKind::Name(word)
                    if is_specifier(word)
                        || matches!(
                            word,
                            Symbol::CONST
                                | Symbol::VOLATILE
                                | Symbol::TYPENAME
                                | Symbol::STRUCT
                                | Symbol::CLASS
                                | Symbol::ENUM
                                | Symbol::UNION
                        ) =>
                {
                    out.certain = true;
                    out.end += 1;
                }
                _ => return None,
            }
        }
        while let TokenKind::Name(word) = self.kind(out.end) {
            if !(matches!(word, Symbol::CONST | Symbol::VOLATILE | Symbol::AUTO) || is_specifier(word)) {
                break;
            }
            out.auto |= word == Symbol::AUTO;
            out.certain = true;
            out.end += 1;
        }
        Some(out)
    }

    fn skim_path(&self, out: &mut Skimmed) -> Option<()> {
        loop {
            let TokenKind::Name(name) = self.kind(out.end) else { return None };
            if name.is_reserved() || !out.names.push(name) {
                return None;
            }
            out.end += 1;
            if self.kind(out.end) == TokenKind::Op(Op::Less) {
                let Some(end) = self.skip_angles(out.end, false) else { return Some(()) };
                out.end = end;
                out.list = true;
            }
            if self.kind(out.end) != TokenKind::Op(Op::Scope) || self.kind(out.end + 1) == TokenKind::Op(Op::Star) {
                return Some(());
            }
            out.end += 1;
            if self.kind(out.end) == TokenKind::Name(Symbol::TEMPLATE) {
                out.end += 1;
            }
        }
    }

    pub(super) fn skim_pointers(&self, from: u32) -> (u32, u32, bool) {
        let (mut k, mut count, mut double) = (from, 0, false);
        loop {
            match self.kind(k) {
                TokenKind::Op(Op::Star | Op::Amp) => count += 1,
                TokenKind::Op(Op::And) => (count, double) = (count + 1, true),
                TokenKind::Name(Symbol::CONST | Symbol::VOLATILE) if count > 0 => {}
                _ => match self.member_pointer(k) {
                    Some(star) => (count, k) = (count + 1, star),
                    None => return (k, count, double),
                },
            }
            k += 1;
        }
    }

    pub(super) fn member_pointer(&self, from: u32) -> Option<u32> {
        let mut k = from;
        while is_free_name(self.kind(k)) {
            k += 1;
            if self.kind(k) == TokenKind::Op(Op::Less) {
                k = self.skip_angles(k, false)?;
            }
            if self.kind(k) != TokenKind::Op(Op::Scope) {
                return None;
            }
            k += 1;
            if self.kind(k) == TokenKind::Op(Op::Star) {
                return Some(k);
            }
        }
        None
    }

    pub(super) fn skip_angles(&self, from: u32, defaults: bool) -> Option<u32> {
        if self.kind(from) != TokenKind::Op(Op::Less) {
            return None;
        }
        let mut k = from + 1;
        let (mut open, mut uncertain) = (1, 0);
        let mut fallback = None;
        while k < self.end && k - from < ANGLES_MAX {
            match self.kind(k) {
                TokenKind::Op(Op::Less) => match self.compares(k) {
                    Some(true) => {}
                    Some(false) => open += 1,
                    None => uncertain += 1,
                },
                TokenKind::Op(Op::Greater) if open > 1 => open -= 1,
                TokenKind::Op(Op::Greater) => {
                    let next = self.kind(k + 1);
                    if self.program.tokens.operator(k).is_some_and(|(op, _)| op == Op::GreaterEqual) {
                        fallback = Some(k + 1);
                        k += 1;
                    } else if uncertain == 0
                        || is_free_name(next)
                        || matches!(next, TokenKind::Op(Op::OpenParen | Op::OpenBrace))
                    {
                        return Some(k + 1);
                    } else {
                        // `Outer<List<3>>` needs another close; `Flag<List < 3>` does not.
                        fallback = Some(k + 1);
                        uncertain -= 1;
                    }
                }
                TokenKind::Op(Op::OpenParen | Op::OpenBracket | Op::OpenBrace) => {
                    let Some(close) = self.partner(k) else { break };
                    k = close;
                }
                TokenKind::Op(Op::Assign) if defaults => {}
                TokenKind::Op(Op::And | Op::Or) if defaults || self.follows_a_type(from) => {}
                TokenKind::Op(Op::And)
                    if !matches!(
                        self.kind(k + 1),
                        TokenKind::Op(Op::Comma | Op::Greater | Op::Ellipsis | Op::CloseParen)
                    ) =>
                {
                    break
                }
                TokenKind::Op(
                    Op::Semicolon | Op::CloseParen | Op::CloseBracket | Op::CloseBrace | Op::Assign | Op::Or,
                ) => break,
                _ => {}
            }
            k += 1;
        }
        fallback
    }

    fn follows_a_type(&self, k: u32) -> bool {
        let TokenKind::Name(name) = self.kind(k - 1) else { return false };
        !name.is_reserved()
            && self.kind(k.wrapping_sub(2)) != TokenKind::Op(Op::Scope)
            && self.is_type_name(&[name], false, false) == Some(true)
    }

    fn compares(&self, less: u32) -> Option<bool> {
        let name = match self.kind(less - 1) {
            TokenKind::Number | TokenKind::Char | TokenKind::Op(Op::CloseParen) => return Some(true),
            TokenKind::Name(name)
                if !name.is_reserved() && self.kind(less.wrapping_sub(2)) != TokenKind::Op(Op::Scope) =>
            {
                name
            }
            _ => return Some(false),
        };
        let at = self.program.tokens.get(less).at;
        let Found::Decl(id) = self.program.find(&[name], false, self.scope, at, self.library) else {
            return Some(false);
        };
        let decl = self.program.decl(id);
        if decl.is_type() || matches!(decl.kind, DeclKind::Concept | DeclKind::Unsure) || !decl.templates.is_empty() {
            return Some(false);
        }
        if self.is_type_name(&[name], false, true) != Some(true) {
            return Some(true);
        }
        let TokenKind::Name(arg) = self.kind(less + 1) else { return None };
        let ends = matches!(self.kind(less + 2), TokenKind::Op(Op::Greater | Op::Comma));
        (ends && self.is_type_name(&[arg], false, false) == Some(true)).then_some(false)
    }

    pub(super) fn names_a_type(&self, skimmed: &Skimmed) -> Option<bool> {
        if skimmed.certain {
            return Some(true);
        }
        self.is_type_name(skimmed.names.slice(), skimmed.names.global, skimmed.list)
    }

    /// The library lists the concepts of `std` as types.
    pub(super) fn names_a_concept(&self, skimmed: &Skimmed) -> bool {
        matches!(skimmed.names.slice(), &[Symbol::STD, name] if CONCEPTS.contains(&self.program.tokens.names.text(name)))
            && !skimmed.auto
            && self.kind(skimmed.end) != TokenKind::Op(Op::Ellipsis)
    }

    pub(in crate::model) fn is_visible(&self, name: Symbol) -> bool {
        let at = self.program.tokens.get(self.at).at;
        matches!(self.program.find(&[name], false, self.scope, at, self.library), Found::Decl(_) | Found::Functions(_))
    }

    /// None: `m.Ring<4>::put(3)` and `both(p.x < 3, 4 > ::low)` look the same if some class is called `x`.
    pub(super) fn opens_arguments(&self, parts: &[Symbol], global: bool, member: bool) -> Option<bool> {
        let Some(end) = self.skip_angles(self.at, false) else { return Some(false) };
        let next = self.kind(end);
        let glued = self.program.tokens.operator(end - 1).is_some_and(|(op, _)| op == Op::GreaterEqual);
        if glued || matches!(next, TokenKind::Name(_) | TokenKind::Number | TokenKind::Text | TokenKind::Char) {
            return Some(false);
        }
        if member && next == TokenKind::Op(Op::Scope) {
            let name = parts.last().copied().unwrap_or(Symbol::NONE);
            let is_known = self.program.type_names.contains(&name)
                || self.library.type_named(&format!("std::{}", self.program.tokens.names.text(name))).is_some();
            let is_plain = !is_known && self.program.extent == Extent::Whole;
            return match self.lists_a_type(self.at, end - 1) {
                true => is_known.then_some(true),
                false if is_known && self.calls_direct_base(name, end) => Some(true),
                false => is_plain.then_some(false),
            };
        }
        if member {
            return Some(next == TokenKind::Op(Op::OpenParen) && self.looks_like_types(end - 1));
        }
        let at = self.program.tokens.get(self.at).at;
        Some(match self.program.find(parts, global, self.scope, at, self.library) {
            Found::Decl(decl) => {
                let decl = self.program.decl(decl);
                match decl.kind {
                    DeclKind::Variable | DeclKind::Field if !decl.templates.is_empty() => true,
                    DeclKind::Variable
                    | DeclKind::Field
                    | DeclKind::Parameter
                    | DeclKind::Binding
                    | DeclKind::Enumerator
                        if global || parts.len() > 1 =>
                    {
                        self.is_type_name(parts, global, true) == Some(true)
                    }
                    DeclKind::Variable
                    | DeclKind::Field
                    | DeclKind::Parameter
                    | DeclKind::Binding
                    | DeclKind::Enumerator => {
                        matches!(next, TokenKind::Op(Op::OpenParen | Op::OpenBrace))
                            && self.is_type_name(parts, false, true) == Some(true)
                            && self.lists_a_type(self.at, end - 1)
                            && !self.crosses_empty_capture(decl)
                    }
                    DeclKind::ValueParameter => false,
                    DeclKind::Unsure => self.looks_like_types(end - 1),
                    _ => true,
                }
            }
            Found::Functions(_) => true,
            Found::Library(LibraryName::Type(k)) if self.library.parameter_count(k).1 != Some(0) => true,
            Found::Library(_) | Found::Nothing | Found::Unknown => self.looks_like_types(end - 1),
        })
    }

    /// Adds this token to the path that leads to it; the lists of template arguments in between are skipped.
    pub(super) fn follow_path(&self, path: &mut Names) {
        match self.token().kind {
            // `[]() -> std::map<A, B> { ... }`: the arrow in front of a longer path names no member.
            TokenKind::Op(Op::Scope) => (path.global, path.member) = (path.global || path.count == 0, false),
            TokenKind::Name(Symbol::TEMPLATE) => {}
            TokenKind::Name(name) => {
                let mut before = self.at.wrapping_sub(1);
                if self.kind(before) == TokenKind::Name(Symbol::TEMPLATE) {
                    before = before.wrapping_sub(1);
                }
                let member = match self.kind(before) {
                    TokenKind::Op(Op::Dot) => true,
                    TokenKind::Op(Op::Arrow) => !self.gives_result(before),
                    _ => false,
                };
                if self.kind(before) != TokenKind::Op(Op::Scope) {
                    *path = Names { member, ..NO_NAMES };
                }
                path.push(name);
            }
            _ => *path = NO_NAMES,
        }
    }

    /// `[](int64 a) -> map<A, B> { ... }`
    fn gives_result(&self, arrow: u32) -> bool {
        let before = arrow.wrapping_sub(1);
        match self.kind(before) {
            TokenKind::Name(word) => word != Symbol::THIS && word.is_reserved(),
            TokenKind::Op(Op::CloseParen) => self.program.tokens.partner(before).is_some_and(|open| {
                let head = self.kind(open.wrapping_sub(1));
                matches!(head, TokenKind::Op(Op::CloseBracket) | TokenKind::Name(Symbol::NOEXCEPT))
            }),
            _ => false,
        }
    }

    pub(super) fn path_opens_arguments(&self, path: &Names) -> bool {
        path.count > 0 && self.opens_arguments(path.slice(), path.global, path.member) != Some(false)
    }

    fn crosses_empty_capture(&self, decl: &Decl) -> bool {
        if decl.flags.has(Flags::STATIC.with(Flags::EXTERN)) {
            return false;
        }
        let mut next = Some(self.scope);
        let mut closed = false;
        while let Some(id) = next {
            let scope = self.program.scope_of(id);
            if !matches!(scope.kind, ScopeKind::Block | ScopeKind::Function) {
                return false;
            }
            if id == decl.scope {
                return closed;
            }
            if let Some(owner) = scope.owner {
                let lambda = self.program.decl(owner);
                if lambda.kind != DeclKind::Lambda {
                    return false;
                }
                let tokens = &self.program.tokens;
                let open = tokens.at_offset(lambda.at);
                closed |= tokens.is(open, Op::OpenBracket) && tokens.is(open + 1, Op::CloseBracket);
            }
            next = scope.parent;
        }
        false
    }

    fn calls_direct_base(&self, name: Symbol, end: u32) -> bool {
        if self.at < 3
            || self.kind(self.at - 2) != TokenKind::Op(Op::Dot)
            || self.kind(end + 2) != TokenKind::Op(Op::OpenParen)
            || (self.at + 1..end - 1).any(|k| self.kind(k) == TokenKind::Op(Op::Comma))
        {
            return false;
        }
        let TokenKind::Name(object) = self.kind(self.at - 3) else { return false };
        let at = self.program.tokens.get(self.at - 3).at;
        let Found::Decl(id) = self.program.find(&[object], false, self.scope, at, self.library) else { return false };
        let local = self.program.decl(id);
        if local.kind != DeclKind::Variable || self.program.scope_of(local.scope).kind != ScopeKind::Block {
            return false;
        }
        let Some(TypeNode::Named { path, scope }) = local.ty.map(|ty| self.program.node(ty)) else { return false };
        let Found::Decl(class) = self.program.find_path(path, scope, self.library) else { return false };
        let Some(inner) = self.program.decl(class).inner else { return false };
        let &[base] = self.program.bases_of(class) else { return false };
        let TypeNode::Named { path, .. } = self.program.node(base.ty) else { return false };
        self.program.scope_of(inner).named(name).next().is_none()
            && self.program.path(path).last().is_some_and(|part| part.name == name && part.args.is_some())
    }

    fn lists_a_type(&self, open: u32, close: u32) -> bool {
        let mut k = open + 1;
        while k < close {
            if let Some(skimmed) = self.skim_type(k) {
                let (after, pointers, _) = self.skim_pointers(skimmed.end);
                let ends = after == close || self.kind(after) == TokenKind::Op(Op::Comma);
                if ends && (pointers > 0 || self.names_a_type(&skimmed) == Some(true)) {
                    return true;
                }
            }
            while k < close && self.kind(k) != TokenKind::Op(Op::Comma) {
                let list = if self.kind(k) == TokenKind::Op(Op::Less) { self.skip_angles(k, false) } else { None };
                k = list.unwrap_or_else(|| self.partner(k).unwrap_or(k) + 1);
            }
            k += 1;
        }
        false
    }

    fn looks_like_types(&self, close: u32) -> bool {
        let mut k = self.at + 1;
        while k < close {
            let first = self.kind(k);
            if matches!(first, TokenKind::Number | TokenKind::Char)
                || matches!(first, TokenKind::Name(Symbol::TRUE | Symbol::FALSE | Symbol::SIZEOF))
            {
                while k < close && self.kind(k) != TokenKind::Op(Op::Comma) {
                    k = self.partner(k).unwrap_or(k) + 1;
                }
            } else {
                let Some(skimmed) = self.skim_type(k) else { return false };
                k = self.skim_pointers(skimmed.end).0;
                while let TokenKind::Op(Op::OpenParen | Op::OpenBracket | Op::Ellipsis)
                | TokenKind::Name(Symbol::CONST | Symbol::NOEXCEPT) = self.kind(k)
                {
                    k = self.partner(k).unwrap_or(k) + 1;
                }
                if k == skimmed.end && self.names_a_type(&skimmed) == Some(false) && !self.is_constant(&skimmed) {
                    return false;
                }
            }
            if k < close && self.kind(k) != TokenKind::Op(Op::Comma) {
                return false;
            }
            k += 1;
        }
        true
    }

    fn names_a_parameter(&self, open: u32) -> bool {
        let TokenKind::Name(name) = self.kind(open + 1) else { return false };
        let in_class = self.program.scope_of(self.scope).kind == ScopeKind::Class;
        let find = || self.program.find(&[name], false, self.scope, u32::MAX, self.library);
        !name.is_reserved() && self.partner(open) == Some(open + 2) && (in_class || find() == Found::Nothing)
    }

    fn is_unknown(&self, skimmed: &Skimmed) -> bool {
        let names = &skimmed.names;
        let find = || self.program.find(names.slice(), names.global, self.scope, u32::MAX, self.library);
        self.known.is_some() && names.count == 1 && find() == Found::Nothing
    }

    fn is_constant(&self, skimmed: &Skimmed) -> bool {
        let names = &skimmed.names;
        let at = self.program.tokens.get(self.at).at;
        match self.program.find(names.slice(), names.global, self.scope, at, self.library) {
            Found::Decl(decl) => {
                let decl = self.program.decl(decl);
                match decl.kind {
                    DeclKind::Variable | DeclKind::Field => decl.ty.is_some_and(|ty| {
                        use crate::model::syntax::TypeNode;
                        decl.flags.has(Flags::CONSTEXPR) || matches!(self.program.node(ty), TypeNode::Const(_))
                    }),
                    DeclKind::Parameter | DeclKind::Binding => false,
                    _ => true,
                }
            }
            _ => true,
        }
    }

    fn takes_a_type_first(&mut self, name: Symbol) -> bool {
        let part = Part { name, at: self.offset(), args: Some(List::default()) };
        let path = self.program.add_path([part], false);
        let found = self.program.find_type_path(path, self.scope, self.library);
        self.program.parts.pop();
        match found {
            Found::Decl(id) => {
                let mut params = self.program.list(self.program.decl(id).templates);
                params.next().is_some_and(|id| self.program.decl(id).kind == DeclKind::TypeParameter)
            }
            Found::Library(LibraryName::Type(_)) => true,
            _ => false,
        }
    }

    fn local_value(&self, name: Symbol) -> bool {
        let Some(id) = self.program.scope_of(self.scope).named(name).next() else { return false };
        let decl = self.program.decl(id);
        if !matches!(decl.kind, DeclKind::Variable | DeclKind::Binding | DeclKind::Parameter)
            || decl.at >= self.offset()
        {
            return false;
        }
        let Some(mut ty) = decl.ty else { return true };
        for _ in 0..super::DEPTH_MAX {
            match self.program.node(ty) {
                TypeNode::Const(inner)
                | TypeNode::Pointer(inner)
                | TypeNode::Reference(inner, _)
                | TypeNode::Array(inner, _) => ty = inner,
                TypeNode::Named { path, .. } => return self.program.path(path).iter().all(|part| part.args.is_none()),
                _ => return true,
            }
        }
        false
    }

    fn compares_local(&mut self, skimmed: &Skimmed, after: u32) -> bool {
        let &[head] = skimmed.names.slice() else { return false };
        if skimmed.names.global
            || skimmed.end <= self.at + 3
            || self.compares(self.at + 1).is_some()
            || self.lists_a_type(self.at + 1, skimmed.end - 1)
        {
            return false;
        }
        let TokenKind::Name(name) = self.kind(after) else { return false };
        let local = match self.kind(after + 1) {
            TokenKind::Op(Op::Assign | Op::OpenBrace) => return false,
            TokenKind::Op(Op::Comma) => {
                let next = self.kind(after + 2);
                let declarator = is_free_name(next)
                    || matches!(next, TokenKind::Op(Op::Star | Op::Amp | Op::And | Op::OpenParen | Op::Scope));
                if !declarator {
                    return true;
                }
                self.local_value(name)
            }
            TokenKind::Op(Op::Semicolon | Op::OpenBracket) => self.local_value(name),
            TokenKind::Op(Op::OpenParen) => false,
            _ => return true,
        };
        if let Some(arg) = self.skim_type(self.at + 2) {
            let possible_type = match self.kind(arg.end) {
                TokenKind::Op(Op::OpenParen) => {
                    self.opens_declarator(arg.end)
                        || (!local || self.partner(arg.end) != Some(arg.end + 1))
                            && self.holds_parameters(arg.end) != Some(false)
                }
                TokenKind::Op(Op::OpenBracket | Op::Ellipsis) => true,
                TokenKind::Op(Op::Greater | Op::Comma) => !local,
                _ => false,
            };
            if possible_type && self.names_a_type(&arg) != Some(false) {
                return false;
            }
        }
        local || self.takes_a_type_first(head)
    }

    pub fn is_declaration(&mut self) -> Option<bool> {
        let Some(skimmed) = self.skim_type(self.at) else { return Some(false) };
        let (after, pointers, double) = self.skim_pointers(skimmed.end);
        let next = self.kind(after);
        // `A<(1 > 0) && (2 > 1)> a;`: the end of the list was not found.
        let open_list = !skimmed.list && self.kind(skimmed.end) == TokenKind::Op(Op::Less);
        if open_list && self.names_a_type(&skimmed) == Some(true) {
            return None;
        }
        if self.spelled_operator(self.at).or_else(|| self.spelled_operator(after)).is_some() {
            return Some(false);
        }
        let named = is_free_name(next) || next == TokenKind::Name(Symbol::OPERATOR);
        if skimmed.certain {
            return Some(match next {
                TokenKind::Op(Op::OpenBrace | Op::Scope) => false,
                TokenKind::Op(Op::OpenParen) if pointers == 0 && !skimmed.auto => {
                    self.opens_declarator(after) || self.holds_one_name(after)
                }
                _ => true,
            });
        }
        if named {
            if skimmed.list && !double {
                if self.compares_local(&skimmed, after) {
                    return Some(false);
                }
                return Some(self.names_a_type(&skimmed) != Some(false));
            }
            if pointers == 0 {
                return Some(true);
            }
            let known = self.names_a_type(&skimmed);
            let assigned = matches!(self.kind(after + 1), TokenKind::Op(Op::Assign | Op::OpenBrace));
            return known.or(if double && !assigned { Some(false) } else { assigned.then_some(true) });
        }
        if next != TokenKind::Op(Op::OpenParen) {
            return Some(pointers == 0 && next == TokenKind::Op(Op::Ellipsis) && is_free_name(self.kind(after + 1)));
        }
        let close = self.partner(after)?;
        if pointers > 0 {
            return Some(self.names_a_type(&skimmed) == Some(true));
        }
        let more = matches!(self.kind(close + 1), TokenKind::Op(Op::OpenParen | Op::OpenBracket | Op::Assign));
        if self.opens_declarator(after) {
            let known = self.names_a_type(&skimmed);
            let ends = matches!(self.kind(close + 1), TokenKind::Op(Op::Semicolon | Op::OpenBrace));
            return if more || ends && known == Some(true) { known } else { Some(false) };
        }
        if after + 2 == close && is_free_name(self.kind(after + 1)) && self.names_a_type(&skimmed) == Some(true) {
            return None;
        }
        Some(false)
    }

    fn holds_one_name(&self, open: u32) -> bool {
        is_free_name(self.kind(open + 1))
            && self.partner(open) == Some(open + 2)
            && matches!(
                self.kind(open + 3),
                TokenKind::Op(Op::Semicolon | Op::Assign | Op::Comma | Op::OpenParen | Op::OpenBrace)
            )
    }

    pub(super) fn opens_declarator(&self, open: u32) -> bool {
        matches!(self.kind(open + 1), TokenKind::Op(Op::Star | Op::Amp | Op::And))
            || self.member_pointer(open + 1).is_some()
    }

    pub(super) fn holds_type(&self, close: u32) -> Option<bool> {
        let Some(skimmed) = self.skim_type(self.at + 1) else { return Some(false) };
        let (mut after, pointers, _) = self.skim_pointers(skimmed.end);
        let mut nested = false;
        while matches!(self.kind(after), TokenKind::Op(Op::OpenParen | Op::OpenBracket)) && after < close {
            if !(skimmed.certain || self.opens_declarator(after)) {
                return Some(false);
            }
            nested = true;
            after = self.partner(after)? + 1;
        }
        if after != close {
            return Some(false);
        }
        if skimmed.certain && !nested || pointers > 0 {
            return Some(true);
        }
        self.names_a_type(&skimmed)
    }

    pub(super) fn holds_parameters(&self, open: u32) -> Option<bool> {
        let close = self.partner(open)?;
        let after = self.kind(close + 1);
        if close == open + 1
            || matches!(after, TokenKind::Op(Op::OpenBrace | Op::Arrow))
            || matches!(
                after,
                TokenKind::Name(Symbol::CONST | Symbol::NOEXCEPT | Symbol::OVERRIDE | Symbol::FINAL | Symbol::REQUIRES)
            )
        {
            return Some(true);
        }
        if self.kind(open + 1) == TokenKind::Op(Op::Ellipsis) {
            return Some(true);
        }
        let mut k = open + 1;
        let mut unsure = false;
        while k < close {
            match self.starts_parameter(k) {
                None => unsure = true,
                known => return known,
            }
            while k < close && self.kind(k) != TokenKind::Op(Op::Comma) {
                let list = if self.kind(k) == TokenKind::Op(Op::Less) { self.skip_angles(k, false) } else { None };
                k = list.unwrap_or_else(|| self.partner(k).unwrap_or(k) + 1);
            }
            k += 1;
        }
        if unsure {
            None
        } else {
            Some(false)
        }
    }

    /// `int64 a(int64(*p->q));`: a parameter has no `->`, `.` or operator behind its name.
    fn reads_through(&self, open: u32) -> bool {
        let mut k = open + 1;
        while matches!(self.kind(k), TokenKind::Op(Op::Star | Op::Amp | Op::And) | TokenKind::Name(Symbol::CONST)) {
            k += 1;
        }
        let ends = [Op::CloseParen, Op::OpenParen, Op::OpenBracket, Op::Scope, Op::Comma, Op::Less];
        is_free_name(self.kind(k)) && matches!(self.kind(k + 1), TokenKind::Op(op) if !ends.contains(&op))
    }

    fn starts_parameter(&self, from: u32) -> Option<bool> {
        let out = self.kind(from) == TokenKind::Name(Symbol::OUT) && matches!(self.kind(from + 1), TokenKind::Name(_));
        let Some(skimmed) = self.skim_type(from + u32::from(out)) else { return Some(false) };
        let (after, pointers, _) = self.skim_pointers(skimmed.end);
        if self.spelled_operator(after).is_some() {
            return Some(false);
        }
        match self.kind(after) {
            TokenKind::Op(Op::OpenBrace | Op::Scope) => Some(false),
            TokenKind::Op(Op::OpenParen) if skimmed.certain && pointers == 0 => {
                Some(self.opens_declarator(after) && !self.reads_through(after) || self.names_a_parameter(after))
            }
            TokenKind::Op(Op::OpenParen) if self.opens_declarator(after) => self.names_a_type(&skimmed),
            TokenKind::Op(Op::OpenParen) => Some(false),
            _ if skimmed.certain => Some(true),
            TokenKind::Name(name) if !name.is_reserved() && pointers == 0 => Some(true),
            TokenKind::Op(Op::Ellipsis) if is_free_name(self.kind(after + 1)) => Some(true),
            TokenKind::Name(_) | TokenKind::Op(Op::Comma | Op::CloseParen | Op::Assign | Op::Ellipsis) => {
                self.names_a_type(&skimmed).or_else(|| self.is_unknown(&skimmed).then_some(false))
            }
            _ => Some(false),
        }
    }
}

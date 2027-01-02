mod class;
mod find;
mod function;
#[cfg(test)]
mod tests;
mod using;

use super::library::Library;
use super::parse::Parser;
use super::program::{Access, Decl, DeclId, DeclKind, Flags, Live, Program, ScopeId, ScopeKind, Stuck};
use super::syntax::{ExprId, List, TypeNode, TypeNodeId};
use super::tokens::TokenKind;
use super::words::{Op, Symbol};

/// Position of the entry in `Scope.opened` of the file that lists the functions found through their arguments.
pub(super) const ARGUMENT_DEPENDENT: u32 = u32::MAX;
const DEPTH: u32 = 100;
const SAME_NAME: usize = 256;

pub fn declare_file(program: &mut Program, library: &Library) {
    let end = program.tokens.len();
    let mut parser = Parser::new(program, library, (0, end), Program::FILE);
    Reader::new(&mut parser).members();
    list_functions_of_types(program);
}

pub fn declaration(parser: &mut Parser) {
    let live = live_in(parser.program, parser.scope);
    let mut reader = Reader::new(parser);
    reader.live = live;
    reader.one();
}

fn live_in(program: &Program, scope: ScopeId) -> Live {
    let mut next = Some(scope);
    while let Some(scope) = next {
        let here = program.scope_of(scope);
        if here.owner.is_some_and(|owner| program.decl(owner).live == Live::WhenInstantiated) {
            return Live::WhenInstantiated;
        }
        next = here.parent;
    }
    Live::Always
}

#[derive(Clone, Copy, Default)]
struct Header {
    scope: Option<ScopeId>,
    outer: Option<ScopeId>,
    templates: List,
    special: bool,
    constraint: Option<ExprId>,
}

struct Reader<'r, 'p> {
    parser: &'r mut Parser<'p>,
    home: ScopeId,
    class: Option<DeclId>,
    access: Access,
    live: Live,
    header: Header,
    depth: u32,
    lead: Lead,
}

/// What stands before `struct { ... } a;`
#[derive(Clone, Copy, Default)]
struct Lead {
    flags: Flags,
    constant: bool,
}

impl<'r, 'p> Reader<'r, 'p> {
    fn new(parser: &'r mut Parser<'p>) -> Reader<'r, 'p> {
        Reader {
            home: parser.scope,
            parser,
            class: None,
            access: Access::Public,
            live: Live::Always,
            header: Header::default(),
            depth: 0,
            lead: Lead::default(),
        }
    }

    fn at(&self) -> u32 {
        self.parser.token().at
    }

    fn name_at(&self, ahead: u32) -> Option<Symbol> {
        match self.parser.token_at(ahead).kind {
            TokenKind::Name(name) => Some(name),
            _ => None,
        }
    }

    fn is_at(&self, ahead: u32, op: Op) -> bool {
        self.parser.token_at(ahead).kind == TokenKind::Op(op)
    }

    fn close(&mut self) -> bool {
        match self.parser.closing() {
            Some(end) => {
                self.parser.at = end + 1;
                true
            }
            None => false,
        }
    }

    fn add(&mut self, decl: Decl) -> DeclId {
        let decl = Decl {
            access: self.access,
            live: if decl.live == Live::Always { self.live } else { decl.live },
            constraint: decl.constraint.or(self.header.constraint),
            ..decl
        };
        self.parser.program.declare(decl)
    }

    /// Definitions outside of their class: `find` must not see them beside the declaration in the class.
    fn add_unlisted(&mut self, decl: Decl) -> DeclId {
        let program = &mut *self.parser.program;
        program.decls.push(decl);
        DeclId(program.decls.len() as u32 - 1)
    }

    fn members(&mut self) {
        while self.parser.at < self.parser.end {
            let before = self.parser.at;
            self.one();
            if self.parser.at <= before {
                self.parser.at = before + 1;
            }
        }
    }

    fn one(&mut self) {
        self.home = self.parser.scope;
        self.header = Header::default();
        let start = self.parser.at;
        if !self.read() {
            if self.is_plain(start) {
                self.parser.program.stuck.push((self.parser.at, Stuck::Outside));
            }
            self.parser.at = start;
            self.give_up(start);
        }
        self.parser.scope = self.home;
    }

    /// `using a::operator+;`, `int32 typedef T;` and `delegate d;` with a type `delegate` compile, but are not read here.
    fn is_plain(&self, start: u32) -> bool {
        const UNREAD: [Symbol; 8] = [
            Symbol::USING,
            Symbol::TYPEDEF,
            Symbol::OPERATOR,
            Symbol::PROPERTY,
            Symbol::DELEGATE,
            Symbol::INTERFACE,
            Symbol::REQUIRES,
            Symbol::ALIGNAS,
        ];
        let tokens = &self.parser.program.tokens;
        !(start..=self.parser.at).any(|k| tokens.name(k).is_some_and(|name| UNREAD.contains(&name)))
    }

    fn give_up(&mut self, start: u32) {
        while self.parser.at < self.parser.end {
            match self.parser.token().kind {
                TokenKind::Op(Op::Semicolon) => {
                    self.parser.at += 1;
                    break;
                }
                TokenKind::Op(Op::OpenBrace) => {
                    if !self.close() {
                        self.parser.at = self.parser.end;
                    }
                    if !matches!(self.parser.token().kind, TokenKind::Op(Op::Semicolon | Op::Comma | Op::Assign)) {
                        break;
                    }
                }
                TokenKind::Op(Op::OpenParen | Op::OpenBracket) => {
                    if !self.close() {
                        self.parser.at += 1;
                    }
                }
                _ => self.parser.at += 1,
            }
        }
        self.parser.program.declare_unsure(self.home, start..self.parser.at);
    }

    fn read(&mut self) -> bool {
        let parser = &mut *self.parser;
        let word = match parser.token().kind {
            TokenKind::Op(Op::Semicolon) => {
                parser.at += 1;
                return true;
            }
            TokenKind::Op(Op::Tilde | Op::Scope | Op::OpenParen) => return self.simple(),
            TokenKind::Name(word) => word,
            _ => return false,
        };
        let next = self.name_at(1);
        match word {
            Symbol::NAMESPACE => self.namespace(false),
            Symbol::INLINE if next == Some(Symbol::NAMESPACE) => {
                self.parser.at += 1;
                self.namespace(true)
            }
            Symbol::USING => self.using(),
            Symbol::TYPEDEF => self.typedef(),
            Symbol::TEMPLATE => self.template(),
            Symbol::CONCEPT => self.concept(),
            Symbol::STATIC_ASSERT => self.assertion(),
            Symbol::FRIEND => self.friend(),
            Symbol::EXTERN if self.parser.token_at(1).kind == TokenKind::Text => self.linkage(),
            Symbol::PUBLIC | Symbol::PROTECTED | Symbol::PRIVATE if self.is_at(1, Op::Colon) => {
                self.access = match word {
                    Symbol::PUBLIC => Access::Public,
                    Symbol::PROTECTED => Access::Protected,
                    _ => Access::Private,
                };
                self.parser.at += 2;
                true
            }
            Symbol::IMPORT if self.is_import() => self.import(),
            Symbol::DELEGATE if next.is_some() || self.is_at(1, Op::Scope) => self.delegate(),
            Symbol::PROPERTY if self.class.is_some() && next.is_some() => self.property(),
            _ if self.is_class_word(0) => self.class_or_variable(None),
            Symbol::ENUM => self.enumeration(None),
            _ if self.parser.leads_to_new_type() => self.new_type_behind_specifiers(),
            _ => self.simple(),
        }
    }

    fn new_type_behind_specifiers(&mut self) -> bool {
        let mut lead = Lead { flags: self.parser.specifiers(), constant: false };
        while self.parser.take_word(Symbol::CONST) {
            lead = Lead { flags: lead.flags.with(self.parser.specifiers()), constant: true };
        }
        self.lead = lead;
        let read = match self.name_at(0) {
            Some(Symbol::ENUM) => self.enumeration(None),
            _ => self.class_or_variable(None),
        };
        self.lead = Lead::default();
        read
    }

    fn variables_of_new_type(&mut self, plain: TypeNodeId) -> bool {
        let Lead { mut flags, mut constant } = self.lead;
        loop {
            let before = self.parser.at;
            constant |= self.parser.take_word(Symbol::CONST);
            self.parser.take_word(Symbol::VOLATILE);
            flags = flags.with(self.parser.specifiers());
            if self.parser.at == before {
                break;
            }
        }
        let plain = if constant { self.parser.program.type_node(TypeNode::Const(plain)) } else { plain };
        self.declarators(plain, flags)
    }

    fn is_class_word(&self, ahead: u32) -> bool {
        match self.name_at(ahead) {
            Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION) => true,
            Some(Symbol::INTERFACE) => {
                self.name_at(ahead + 1).is_some()
                    && !self.parser.is_visible(Symbol::INTERFACE)
                    && (self.is_at(ahead + 2, Op::OpenBrace)
                        || self.is_at(ahead + 2, Op::Colon)
                        || self.is_at(ahead + 2, Op::Semicolon)
                        || self.name_at(ahead + 2) == Some(Symbol::FINAL))
            }
            _ => false,
        }
    }

    fn nested(&mut self, scope: ScopeId, class: Option<DeclId>, access: Access, live: Live) -> bool {
        let Some(close) = self.parser.closing().filter(|_| self.depth < DEPTH) else { return false };
        let (end, around, home) = (self.parser.end, self.parser.scope, self.home);
        self.parser.at += 1;
        self.parser.end = close;
        self.parser.scope = scope;
        let mut inner = Reader {
            parser: &mut *self.parser,
            home: scope,
            class,
            access,
            live,
            header: Header::default(),
            depth: self.depth + 1,
            lead: Lead::default(),
        };
        inner.members();
        self.parser.at = close + 1;
        self.parser.end = end;
        self.parser.scope = around;
        self.home = home;
        true
    }

    fn namespace(&mut self, inline: bool) -> bool {
        self.parser.at += 1;
        let Some(first) = self.name_at(0) else {
            let scope = self.parser.program.scope(ScopeKind::Namespace, Some(self.home), None);
            let at = self.at();
            self.parser.program.open(self.home, scope, at);
            return self.nested(scope, None, Access::Public, self.live);
        };
        if self.is_at(1, Op::Assign) {
            return self.namespace_alias(first);
        }
        let mut scope = self.home;
        loop {
            let inline = self.parser.take_word(Symbol::INLINE) || inline;
            let Some(name) = self.name_at(0) else { return false };
            let at = self.at();
            self.parser.at += 1;
            scope = self.space(scope, name, at, inline);
            if !self.parser.take(Op::Scope) {
                break;
            }
        }
        self.nested(scope, None, Access::Public, self.live)
    }

    fn space(&mut self, around: ScopeId, name: Symbol, at: u32, inline: bool) -> ScopeId {
        let program = &mut *self.parser.program;
        let known = program.known_space(around, name);
        let is_declared = |id| program.decl(id).kind == DeclKind::Namespace;
        if let Some(scope) = known.filter(|_| program.scope_of(around).named(name).any(is_declared)) {
            return scope;
        }
        let decl = program.declare(Decl::new(DeclKind::Namespace, name, at, around));
        let scope = known.unwrap_or_else(|| program.scope(ScopeKind::Namespace, Some(around), Some(decl)));
        program.scopes[scope.0 as usize].owner = Some(decl);
        program.decls[decl.0 as usize].inner = Some(scope);
        if inline {
            program.decls[decl.0 as usize].flags = Flags::INLINE;
            program.open(around, scope, at);
        }
        scope
    }

    fn linkage(&mut self) -> bool {
        self.parser.at += 2;
        if !self.parser.is(Op::OpenBrace) {
            return self.read();
        }
        self.nested(self.home, None, Access::Public, self.live)
    }

    fn assertion(&mut self) -> bool {
        self.parser.at += 1;
        let Some(close) = self.parser.closing() else { return false };
        self.parser.at += 1;
        let at = self.at();
        let tokens = self.parser.skip_initializer();
        self.add(Decl { tokens: Some(tokens), ..Decl::new(DeclKind::Assert, Symbol::NONE, at, self.parser.scope) });
        self.parser.at = close + 1;
        self.parser.take(Op::Semicolon);
        true
    }

    fn concept(&mut self) -> bool {
        self.parser.at += 1;
        let (Some(name), at) = (self.name_at(0), self.at()) else { return false };
        self.parser.at += 1;
        if !self.parser.take(Op::Assign) {
            return false;
        }
        let start = self.parser.at;
        let end = self.semicolon(start);
        let scope = self.parser.scope;
        let id = self.add(Decl {
            tokens: Some((start, end)),
            templates: self.header.templates,
            live: Live::WhenInstantiated,
            inner: self.header.scope,
            ..Decl::new(DeclKind::Concept, name, at, self.home)
        });
        self.own_header(id);
        self.parser.at = end + 1;
        self.parser.scope = scope;
        true
    }

    fn template(&mut self) -> bool {
        if !self.is_at(1, Op::Less) {
            self.parser.at = self.semicolon(self.parser.at) + 1;
            return true;
        }
        let around = self.parser.scope;
        let mut parent = around;
        while self.name_at(0) == Some(Symbol::TEMPLATE) {
            self.parser.at += 1;
            let scope = self.parser.program.scope(ScopeKind::Function, Some(parent), None);
            self.parser.scope = scope;
            self.parser.live = Live::WhenInstantiated;
            let Some(templates) = self.parser.template_parameters() else { return false };
            self.header = Header {
                scope: Some(scope),
                outer: self.header.scope,
                templates,
                special: templates.is_empty(),
                constraint: self.header.constraint,
            };
            parent = scope;
            if self.name_at(0) == Some(Symbol::REQUIRES) {
                self.header.constraint = self.parser.requires_clause();
            }
        }
        let live = std::mem::replace(&mut self.live, Live::WhenInstantiated);
        if self.header.special && self.header.outer.is_none() {
            self.live = live;
        }
        let read = match self.name_at(0) {
            Some(Symbol::USING | Symbol::CONCEPT | Symbol::FRIEND | Symbol::DELEGATE) => self.read(),
            _ if self.is_class_word(0) => self.read(),
            _ => self.simple(),
        };
        self.live = live;
        read
    }

    fn own_header(&mut self, decl: DeclId) {
        for scope in [self.header.scope, self.header.outer].into_iter().flatten() {
            self.parser.program.scopes[scope.0 as usize].owner = Some(decl);
        }
    }

    fn semicolon(&self, from: u32) -> u32 {
        let tokens = &self.parser.program.tokens;
        let mut k = from;
        while k < self.parser.end && !tokens.is(k, Op::Semicolon) {
            k = tokens.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
        }
        k.min(self.parser.end)
    }

    fn angle_end(&self, open: u32, end: u32) -> Option<u32> {
        let tokens = &self.parser.program.tokens;
        let (mut depth, mut k) = (0u32, open);
        while k < end {
            match tokens.get(k).kind {
                TokenKind::Op(Op::Less) => depth += 1,
                TokenKind::Op(Op::Greater) => {
                    depth -= 1;
                    if depth == 0 {
                        return Some(k + 1);
                    }
                }
                TokenKind::Op(Op::OpenParen | Op::OpenBracket) => k = tokens.partner(k).filter(|&p| p > k)?,
                TokenKind::Op(Op::Comma | Op::Scope | Op::Star | Op::Amp | Op::And | Op::Ellipsis | Op::Minus)
                | TokenKind::Name(_)
                | TokenKind::Number => {}
                _ => return None,
            }
            k += 1;
        }
        None
    }

    fn named_node(&mut self, name: Symbol, at: u32) -> TypeNodeId {
        let scope = self.home;
        let program = &mut *self.parser.program;
        let path = program.add_path([super::syntax::Part { name, at, args: None }], false);
        program.type_node(TypeNode::Named { path, scope })
    }
}

fn list_functions_of_types(program: &mut Program) {
    let spaces: Vec<ScopeId> = (0..program.scopes.len() as u32)
        .map(ScopeId)
        .filter(|&id| program.scope_of(id).kind == ScopeKind::Namespace)
        .filter(|&id| program.scope_of(id).decls().any(|decl| program.decl(decl).is_type()))
        .collect();
    let mut listed = Vec::new();
    for space in spaces {
        for id in program.scope_of(space).decls() {
            let decl = program.decl(id);
            if decl.kind == DeclKind::Function {
                listed.push((decl.name, space));
            }
        }
    }
    for id in program.scope_of(Program::FILE).decls() {
        let decl = program.decl(id);
        if decl.kind == DeclKind::Function && decl.flags.has(Flags::FRIEND) {
            listed.push((decl.name, Program::FILE));
        }
    }
    listed.sort_unstable();
    listed.dedup();
    if listed.is_empty() {
        return;
    }
    let list = program.scope(ScopeKind::Namespace, None, None);
    program.scopes[Program::FILE.0 as usize].opened.push((list, ARGUMENT_DEPENDENT));
    for (name, space) in listed {
        program.declare(Decl { inner: Some(space), ..Decl::new(DeclKind::Unsure, name, 0, list) });
    }
}

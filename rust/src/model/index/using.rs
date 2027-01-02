use super::Reader;
use crate::model::library::{Library, LibraryName};
use crate::model::program::{Decl, DeclKind, Flags, Found, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Part, Path, TypeNode};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

impl Program {
    pub fn open_namespace(&mut self, scope: ScopeId, path: Path, at: u32, library: &Library) {
        let inner = match self.find_path(path, scope, library) {
            Found::Decl(id) => self.namespace_of(id, library, 0),
            Found::Library(LibraryName::Namespace(_)) => {
                let names: Vec<Part> = self.path(path).to_vec();
                Some(self.library_space(&names))
            }
            _ => None,
        };
        match inner {
            Some(inner) => {
                let opened = &self.scope_of(scope).opened;
                if !opened.iter().any(|&(one, before)| one == inner && before <= at) {
                    self.open(scope, inner, at);
                }
            }
            None => self.leave_open(scope),
        }
    }

    fn namespace_of(&mut self, id: crate::model::program::DeclId, library: &Library, depth: u32) -> Option<ScopeId> {
        let decl = *self.decl(id);
        match (decl.kind, decl.ty.map(|ty| self.node(ty))) {
            (DeclKind::Namespace, _) => decl.inner,
            (DeclKind::NamespaceAlias, Some(TypeNode::Named { path, scope })) if depth < 8 => {
                match self.find_path(path, scope, library) {
                    Found::Decl(next) => self.namespace_of(next, library, depth + 1),
                    Found::Library(LibraryName::Namespace(_)) => {
                        let names: Vec<Part> = self.path(path).to_vec();
                        Some(self.library_space(&names))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn library_space(&mut self, path: &[Part]) -> ScopeId {
        let mut around = Program::FILE;
        self.has_open_space = true;
        for part in path {
            if let Some(scope) = self.known_space(around, part.name) {
                around = scope;
                continue;
            }
            let decl = Decl::new(DeclKind::Namespace, part.name, part.at, around);
            self.decls.push(decl);
            let id = crate::model::program::DeclId(self.decls.len() as u32 - 1);
            around = self.scope(ScopeKind::Namespace, Some(around), Some(id));
            self.decls[id.0 as usize].inner = Some(around);
            self.library_spaces.push(id);
        }
        around
    }

    pub(super) fn known_space(&self, around: ScopeId, name: Symbol) -> Option<ScopeId> {
        let opened = self.library_spaces.iter().copied().filter(|&id| {
            let decl = self.decl(id);
            decl.scope == around && decl.name == name
        });
        self.scope_of(around).named(name).chain(opened).find_map(|id| {
            let decl = self.decl(id);
            decl.inner.filter(|_| decl.kind == DeclKind::Namespace)
        })
    }

    pub fn open_enum(&mut self, scope: ScopeId, path: Path, at: u32, library: &Library) {
        let mut found = self.find_path(path, scope, library);
        for _ in 0..8 {
            let Found::Decl(id) = found else { break };
            let decl = *self.decl(id);
            match (decl.kind, decl.inner, decl.ty.map(|ty| self.node(ty))) {
                (DeclKind::Enum, Some(inner), _) => {
                    let names: Vec<Symbol> = self.scope_of(inner).decls().map(|one| self.decl(one).name).collect();
                    for name in names {
                        self.declare(Decl { inner: Some(inner), ..Decl::new(DeclKind::Using, name, at, scope) });
                    }
                    return;
                }
                (DeclKind::Alias, _, Some(TypeNode::Named { path, scope })) => {
                    found = self.find_path(path, scope, library);
                }
                _ => break,
            }
        }
        self.leave_open(scope);
    }
}

impl Reader<'_, '_> {
    fn plain_path(&mut self) -> Option<Path> {
        let node = self.parser.plain_type()?;
        match self.parser.program.node(node) {
            TypeNode::Named { path, .. } => Some(path),
            _ => None,
        }
    }

    pub(super) fn namespace_alias(&mut self, name: Symbol) -> bool {
        let at = self.at();
        self.parser.at += 2;
        let Some(path) = self.plain_path() else { return false };
        let ty = self.parser.program.type_node(TypeNode::Named { path, scope: self.home });
        self.add(Decl { ty: Some(ty), ..Decl::new(DeclKind::NamespaceAlias, name, at, self.home) });
        self.parser.take(Op::Semicolon)
    }

    pub(super) fn using(&mut self) -> bool {
        let at = self.at();
        self.parser.at += 1;
        if self.parser.take_word(Symbol::NAMESPACE) {
            let Some(path) = self.plain_path() else {
                self.parser.program.leave_open(self.home);
                return false;
            };
            self.parser.program.open_namespace(self.home, path, at, self.parser.library);
            return self.parser.take(Op::Semicolon);
        }
        if self.parser.take_word(Symbol::ENUM) {
            let Some(path) = self.plain_path() else { return false };
            self.parser.program.open_enum(self.home, path, at, self.parser.library);
            return self.parser.take(Op::Semicolon);
        }
        if let (Some(name), true) = (self.name_at(0), self.is_at(1, Op::Assign)) {
            return self.alias(name);
        }
        loop {
            self.parser.take_word(Symbol::TYPENAME);
            let Some(path) = self.plain_path() else { return false };
            let ty = self.parser.program.type_node(TypeNode::Named { path, scope: self.home });
            let (last, constructors) = match *self.parser.program.path(path) {
                [.., before, last] => (last, before.name == last.name),
                _ => return false,
            };
            let name = if constructors && self.class.is_some() { Symbol::CONSTRUCTOR } else { last.name };
            self.add(Decl { ty: Some(ty), ..Decl::new(DeclKind::Using, name, last.at, self.home) });
            if !self.parser.take(Op::Comma) {
                break;
            }
        }
        self.parser.take(Op::Semicolon)
    }

    fn alias(&mut self, name: Symbol) -> bool {
        let at = self.at();
        self.parser.at += 2;
        let ty = self.parser.type_id();
        let read = ty.is_some() && self.parser.is(Op::Semicolon);
        let ty = match ty {
            Some(ty) if read => ty,
            _ => self.parser.program.type_node(TypeNode::Opaque),
        };
        let templates = self.header.templates;
        let id = self.add(Decl { ty: Some(ty), templates, ..Decl::new(DeclKind::Alias, name, at, self.home) });
        self.own_header(id);
        self.parser.at = self.semicolon(self.parser.at) + 1;
        true
    }

    pub(super) fn typedef(&mut self) -> bool {
        self.parser.at += 1;
        if self.is_class_word(0) || self.name_at(0) == Some(Symbol::ENUM) {
            let start = self.parser.at;
            let end = self.semicolon(start);
            let brace = (start..end).find(|&k| self.parser.program.tokens.is(k, Op::OpenBrace));
            if let Some(brace) = brace {
                return self.typedef_of_new_type(brace, end);
            }
            self.parser.at += 1;
        }
        let first = self.parser.program.decls.len();
        let Some(plain) = self.parser.plain_type() else { return false };
        let read = self.aliases(plain);
        if !read {
            self.parser.program.forget(first);
        }
        read
    }

    fn typedef_of_new_type(&mut self, brace: u32, end: u32) -> bool {
        let Some(last) = self.parser.program.tokens.partner(brace).map(|close| close + 1).filter(|&last| last < end)
        else {
            return false;
        };
        if last + 1 < end {
            return self.typedef_of_several(last, end);
        }
        let Some(name) = self.parser.program.tokens.name(last) else { return false };
        let at = self.parser.program.tokens.get(last).at;
        let start = self.parser.at;
        let old = std::mem::replace(&mut self.parser.end, last);
        let count = self.parser.program.decls.len();
        let read = if self.name_at(0) == Some(Symbol::ENUM) {
            self.enumeration(Some((name, at)))
        } else {
            self.class_or_variable(Some((name, at)))
        };
        self.parser.end = old;
        if !read || self.parser.at < last && self.parser.at <= start {
            return false;
        }
        self.parser.at = end + 1;
        let own = self.parser.program.decls.get(count).map(|decl| (decl.name, decl.at));
        if let Some((written, place)) = own.filter(|&(written, _)| written != name) {
            let ty = self.named_node(written, place);
            self.add(Decl { ty: Some(ty), ..Decl::new(DeclKind::Alias, name, at, self.home) });
        }
        true
    }

    /// `typedef struct A { ... } B, *C;`
    fn typedef_of_several(&mut self, last: u32, end: u32) -> bool {
        let first = self.parser.program.tokens.name(last).map(|name| (name, self.parser.program.tokens.get(last).at));
        let named = first.filter(|_| self.parser.program.tokens.is(last + 1, Op::Comma));
        let old = std::mem::replace(&mut self.parser.end, last);
        let count = self.parser.program.decls.len();
        let read =
            if self.name_at(0) == Some(Symbol::ENUM) { self.enumeration(named) } else { self.class_or_variable(named) };
        self.parser.end = old;
        let Some((written, place)) = self.parser.program.decls.get(count).map(|decl| (decl.name, decl.at)) else {
            return false;
        };
        if !read || written == Symbol::NONE {
            return false;
        }
        let plain = self.named_node(written, place);
        let renamed = named.is_some_and(|(name, _)| name == written);
        self.parser.at = if renamed { last + 2 } else { last };
        self.parser.at <= end && self.aliases(plain)
    }

    fn aliases(&mut self, plain: crate::model::syntax::TypeNodeId) -> bool {
        loop {
            let Some(declarator) = self.parser.declarator(plain) else { return false };
            self.parser.scope = self.home;
            let last = declarator.path.and_then(|path| self.parser.program.path(path).last().copied());
            let Some(name) = last else { return false };
            let ty = match declarator.params {
                Some(params) => self.parser.program.function_node(declarator.ty, params, declarator.variadic),
                None => declarator.ty,
            };
            self.add(Decl { ty: Some(ty), ..Decl::new(DeclKind::Alias, name.name, name.at, self.home) });
            if !self.parser.take(Op::Comma) {
                return self.parser.take(Op::Semicolon);
            }
        }
    }

    pub(super) fn is_import(&self) -> bool {
        let next = self.parser.token_at(1).kind;
        next == TokenKind::Text
            || matches!(next, TokenKind::Name(_))
                && (self.is_at(2, Op::Semicolon)
                    || self.is_at(2, Op::Dot)
                    || self.parser.token_at(2).kind == TokenKind::End
                    || !self.is_at(2, Op::Assign) && !self.is_at(2, Op::OpenParen) && self.new_line(2)
                    || self.name_at(2).is_some_and(|word| self.parser.program.tokens.names.text(word) == "as"))
    }

    fn new_line(&self, ahead: u32) -> bool {
        let (before, next) = (self.parser.token_at(ahead - 1), self.parser.token_at(ahead));
        self.parser.program.tokens.source.get(before.end as usize..next.at as usize).is_some_and(|t| t.contains('\n'))
    }

    pub(super) fn import(&mut self) -> bool {
        self.parser.at += 1;
        let (mut name, mut at) = (self.name_at(0), self.at());
        if self.parser.token().kind == TokenKind::Text {
            let token = self.parser.token();
            let text = self.parser.program.tokens.source.get(token.at as usize..token.end as usize).unwrap_or("");
            let file = text.trim_matches('"').rsplit(['/', '\\']).next().unwrap_or("");
            let stem = file.split('.').next().unwrap_or("").to_string();
            name = (!stem.is_empty()).then(|| self.parser.program.tokens.names.add(&stem));
        }
        self.parser.at += 1;
        while self.parser.take(Op::Dot) {
            name = self.name_at(0);
            self.parser.at += 1;
        }
        if self.name_at(0).is_some_and(|word| self.parser.program.tokens.names.text(word) == "as") {
            (name, at) = (self.name_at(1), self.parser.token_at(1).at);
            self.parser.at += 2;
        }
        self.parser.take(Op::Semicolon);
        self.parser.program.leave_open(self.home);
        if let Some(name) = name {
            self.add(Decl { flags: Flags::INCOMPLETE, ..Decl::new(DeclKind::Import, name, at, self.home) });
        }
        true
    }
}

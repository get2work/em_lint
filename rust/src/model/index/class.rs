use super::{Reader, SAME_NAME};
use crate::model::program::{Access, Base, Decl, DeclId, DeclKind, Flags, Found, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{List, Part, TypeNode, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

impl Reader<'_, '_> {
    pub(super) fn class_or_variable(&mut self, named: Option<(Symbol, u32)>) -> bool {
        let word = self.name_at(0);
        let start = self.parser.at;
        self.parser.at += 1;
        while self.name_at(0) == Some(Symbol::ALIGNAS) {
            self.parser.at += 1;
            if !self.close() {
                return false;
            }
        }
        if self.name_at(0).is_none() {
            return self.unnamed_class(word, named);
        }
        let tag = self.parser.at;
        let Some(name) = self.class_name() else { return false };
        let is_final = self.parser.take_word(Symbol::FINAL);
        let defines = self.parser.is(Op::OpenBrace) || self.parser.is(Op::Colon);
        if !defines && !self.parser.is(Op::Semicolon) {
            self.parser.at = tag;
            return self.simple();
        }
        let mut flags = Flags::default();
        for (given, flag) in [
            (is_final, Flags::FINAL),
            (word == Some(Symbol::UNION), Flags::UNION),
            (word == Some(Symbol::INTERFACE), Flags::INTERFACE),
            (name.args.is_some(), Flags::SPECIALIZED),
        ] {
            if given {
                flags = flags.with(flag);
            }
        }
        let default = if word == Some(Symbol::CLASS) { Access::Private } else { Access::Public };
        let class = self.class_decl(name, flags, defines);
        if !defines {
            self.parser.at += 1;
            return true;
        }
        if !self.class_body(class, default) {
            return false;
        }
        if self.parser.take(Op::Semicolon) {
            return true;
        }
        if start == self.parser.at || self.parser.token().kind == TokenKind::End {
            return true;
        }
        let plain = self.named_node(name.part.name, name.part.at);
        self.variables_of_new_type(plain)
    }

    fn class_name(&mut self) -> Option<ClassName> {
        let mut scope = self.home;
        loop {
            let (name, at) = (self.name_at(0).filter(|name| !name.is_reserved())?, self.at());
            let part = Part { name, at, args: None };
            if self.is_at(1, Op::Less) {
                let node = self.parser.plain_type()?;
                let TypeNode::Named { path, .. } = self.parser.program.node(node) else { return None };
                let last = *self.parser.program.path(path).last()?;
                return Some(ClassName { part: Part { args: None, ..last }, args: last.args, scope });
            }
            self.parser.at += 1;
            if !self.parser.take(Op::Scope) {
                return Some(ClassName { part, args: None, scope });
            }
            let found = self.parser.program.find(&[name], false, scope, at, self.parser.library);
            let Found::Decl(owner) = found else { return None };
            scope = self.parser.program.decl(owner).inner?;
        }
    }

    fn class_decl(&mut self, name: ClassName, flags: Flags, defines: bool) -> DeclId {
        let ClassName { part, args, scope } = name;
        let program = &mut *self.parser.program;
        let known = program.scope_of(scope).named(part.name).take(SAME_NAME).find(|&id| {
            let decl = program.decl(id);
            decl.kind == DeclKind::Class
                && !decl.flags.has(Flags::SPECIALIZED)
                && !decl.flags.has(Flags::FRIEND)
                && args.is_none()
                && (decl.flags.has(Flags::INCOMPLETE) || !defines)
        });
        let id = known.unwrap_or_else(|| {
            self.add(Decl {
                arguments: args,
                flags: flags.with(Flags::INCOMPLETE),
                ..Decl::new(DeclKind::Class, part.name, part.at, scope)
            })
        });
        let templates = self.header.templates;
        let constraint = self.header.constraint;
        if known.is_none() || defines {
            self.own_header(id);
        }
        let program = &mut *self.parser.program;
        let decl = &mut program.decls[id.0 as usize];
        if known.is_none() || defines {
            decl.templates = templates;
            decl.constraint = constraint;
        }
        if defines {
            if known.is_some() {
                program.completed.insert(id, part.at);
            }
            decl.flags = flags;
            decl.live = self.live;
            let around = self.header.scope.unwrap_or(scope);
            let inner = program.scope(ScopeKind::Class, Some(around), Some(id));
            program.decls[id.0 as usize].inner = Some(inner);
            if self.header.scope.is_some() && scope != self.home {
                self.move_header(scope);
            }
        }
        id
    }

    pub(super) fn move_header(&mut self, around: ScopeId) {
        if let Some(outermost) = self.header.outer.or(self.header.scope) {
            self.parser.program.scopes[outermost.0 as usize].parent = Some(around);
        }
    }

    fn class_body(&mut self, class: DeclId, default: Access) -> bool {
        if self.parser.take(Op::Colon) {
            let start = self.parser.program.bases.len() as u32;
            loop {
                let base = self.base(default);
                self.parser.program.bases.push(base);
                if !self.parser.take(Op::Comma) {
                    break;
                }
            }
            let end = self.parser.program.bases.len() as u32;
            self.parser.program.decls[class.0 as usize].bases = (start, end);
        }
        let Some(inner) = self.parser.program.decl(class).inner else { return false };
        if self.nested(inner, Some(class), default, self.live) {
            return true;
        }
        self.parser.program.scopes[inner.0 as usize].unsure = true;
        false
    }

    fn base(&mut self, default: Access) -> Base {
        let (mut access, mut is_virtual) = (default, false);
        loop {
            match self.name_at(0) {
                Some(Symbol::VIRTUAL) => is_virtual = true,
                Some(Symbol::PUBLIC) => access = Access::Public,
                Some(Symbol::PROTECTED) => access = Access::Protected,
                Some(Symbol::PRIVATE) => access = Access::Private,
                _ => break,
            }
            self.parser.at += 1;
        }
        let read = self.parser.plain_type();
        let ends = self.parser.is(Op::Comma) || self.parser.is(Op::OpenBrace);
        let ty = match read {
            Some(ty) if ends => ty,
            _ => {
                while self.parser.at < self.parser.end && !self.parser.is(Op::Comma) && !self.parser.is(Op::OpenBrace) {
                    self.parser.at += 1;
                }
                self.parser.program.type_node(TypeNode::Opaque)
            }
        };
        Base { ty, access, is_virtual }
    }

    fn unnamed_class(&mut self, word: Option<Symbol>, named: Option<(Symbol, u32)>) -> bool {
        let Some(close) = self.parser.closing().filter(|_| self.parser.is(Op::OpenBrace)) else { return false };
        let default = if word == Some(Symbol::CLASS) { Access::Private } else { Access::Public };
        if let Some((name, at)) = named {
            let part = Part { name, at, args: None };
            let class = self.class_decl(ClassName { part, args: None, scope: self.home }, Flags::default(), true);
            return self.class_body(class, default);
        }
        let ends = self.parser.program.tokens.is(close + 1, Op::Semicolon) || close + 1 >= self.parser.end;
        if ends {
            if let Some(class) = self.class {
                let decl = &mut self.parser.program.decls[class.0 as usize];
                decl.flags = decl.flags.with(Flags::ANONYMOUS);
            }
            return self.nested(self.home, self.class, self.access, self.live);
        }
        let flags = Flags::ANONYMOUS.with(if word == Some(Symbol::UNION) { Flags::UNION } else { Flags::default() });
        let id = self.add(Decl { flags, ..Decl::new(DeclKind::Class, Symbol::NONE, self.at(), self.home) });
        let inner = self.parser.program.scope(ScopeKind::Class, Some(self.home), Some(id));
        self.parser.program.decls[id.0 as usize].inner = Some(inner);
        if !self.nested(inner, Some(id), default, self.live) {
            return false;
        }
        let plain = self.parser.program.type_node(TypeNode::Opaque);
        self.variables_of_new_type(plain)
    }

    pub(super) fn enumeration(&mut self, named: Option<(Symbol, u32)>) -> bool {
        let start = self.parser.at;
        self.parser.at += 1;
        let scoped = matches!(self.name_at(0), Some(Symbol::CLASS | Symbol::STRUCT));
        self.parser.at += u32::from(scoped);
        let mut flags = if scoped { Flags::SCOPED } else { Flags::default() };
        let mut name = named;
        let mut scope = self.home;
        if let Some(written) = self.name_at(0) {
            name = Some((written, self.at()));
            self.parser.at += 1;
            while self.parser.take(Op::Scope) {
                let (outer, at) = name.expect("just read");
                let found = self.parser.program.find(&[outer], false, scope, at, self.parser.library);
                let Found::Decl(owner) = found else { return false };
                let (Some(inner), Some(last)) = (self.parser.program.decl(owner).inner, self.name_at(0)) else {
                    return false;
                };
                scope = inner;
                name = Some((last, self.at()));
                self.parser.at += 1;
            }
        }
        let mut base = None;
        if self.parser.take(Op::Colon) {
            base = self.parser.plain_type();
            if base.is_none() {
                return false;
            }
        }
        let defines = self.parser.is(Op::OpenBrace);
        if !defines && !self.parser.is(Op::Semicolon) {
            self.parser.at = start + 1 + u32::from(scoped);
            return self.simple();
        }
        if name.is_none() {
            flags = flags.with(Flags::ANONYMOUS);
        }
        let (name, at) = name.unwrap_or((Symbol::NONE, self.at()));
        let program = &*self.parser.program;
        let known = program.scope_of(scope).named(name).take(SAME_NAME).find(|&id| {
            let decl = program.decl(id);
            decl.kind == DeclKind::Enum && (decl.flags.has(Flags::INCOMPLETE) || !defines)
        });
        let id = known.unwrap_or_else(|| {
            let decl = Decl::new(DeclKind::Enum, name, at, scope);
            self.add(Decl { flags: flags.with(Flags::INCOMPLETE), ty: base, ..decl })
        });
        if !defines {
            self.parser.at += 1;
            return true;
        }
        let program = &mut *self.parser.program;
        let inner = program.scope(ScopeKind::Enum, Some(scope), Some(id));
        let decl = &mut program.decls[id.0 as usize];
        decl.inner = Some(inner);
        decl.flags = flags;
        decl.ty = decl.ty.or(base);
        self.enumerators(inner, scope, scoped);
        if self.parser.take(Op::Semicolon) || self.parser.token().kind == TokenKind::End || named.is_some() {
            return true;
        }
        let plain = if name == Symbol::NONE {
            self.parser.program.type_node(TypeNode::Opaque)
        } else {
            self.named_node(name, at)
        };
        self.variables_of_new_type(plain)
    }

    fn enumerators(&mut self, inner: ScopeId, around: ScopeId, scoped: bool) {
        let Some(close) = self.parser.closing() else {
            self.parser.program.scopes[inner.0 as usize].unsure = true;
            self.parser.at = self.parser.end;
            return;
        };
        self.parser.at += 1;
        while self.parser.at < close {
            let (name, at) = (self.name_at(0), self.at());
            self.parser.at += 1;
            let Some(name) = name else { continue };
            let tokens = self.parser.is(Op::Assign).then(|| self.parser.skip_initializer());
            self.add(Decl { tokens, ..Decl::new(DeclKind::Enumerator, name, at, inner) });
            if !scoped {
                self.add(Decl { inner: Some(inner), ..Decl::new(DeclKind::Using, name, at, around) });
            }
            self.parser.take(Op::Comma);
        }
        self.parser.at = close + 1;
    }

    pub(super) fn property(&mut self) -> bool {
        self.parser.at += 1;
        let Some(plain) = self.parser.plain_type() else { return false };
        let Some(declarator) = self.parser.declarator(plain) else { return false };
        self.parser.scope = self.home;
        let name = declarator.path.and_then(|path| self.parser.program.path(path).last().copied());
        let (Some(name), Some(close)) = (name, self.parser.closing()) else { return false };
        if !self.parser.is(Op::OpenBrace) || declarator.params.is_some() {
            return false;
        }
        let decl = Decl::new(DeclKind::Property, name.name, name.at, self.home);
        let id = self.add(Decl { ty: Some(declarator.ty), ..decl });
        let (mut reads, mut writes, mut mentions) = (false, false, false);
        self.parser.at += 1;
        while self.parser.at < close {
            let (word, at) = (self.name_at(0), self.at());
            self.parser.at += 1;
            let text = word.map(|word| self.parser.program.tokens.names.text(word));
            writes |= text == Some("set");
            mentions |= text == Some("get");
            reads |= text == Some("get") && self.parser.is(Op::OpenBrace);
            if self.parser.is(Op::OpenBrace) {
                self.accessor(word, at, declarator.ty);
                if !self.close() {
                    break;
                }
            }
        }
        self.parser.at = close + 1;
        let flags = &mut self.parser.program.decls[id.0 as usize].flags;
        if reads {
            *flags = flags.with(if writes { Flags::PLAIN_GETTER } else { Flags::PLAIN_GETTER.with(Flags::READ_ONLY) });
        } else if writes && !mentions {
            *flags = flags.with(Flags::NO_GETTER);
        }
        true
    }

    fn accessor(&mut self, word: Option<Symbol>, at: u32, ty: TypeNodeId) {
        let Some(close) = self.parser.closing() else { return };
        let program = &mut *self.parser.program;
        let value = program.tokens.names.add("value");
        let is_set = word.is_some_and(|word| program.tokens.names.text(word) == "set");
        let scope = program.scope(ScopeKind::Function, Some(self.home), None);
        let params = if is_set {
            let value = program.declare(Decl { ty: Some(ty), ..Decl::new(DeclKind::Parameter, value, at, scope) });
            program.add_list([value])
        } else {
            List::default()
        };
        let result = if is_set { void(program) } else { ty };
        let decl = Decl {
            ty: Some(result),
            params,
            inner: Some(scope),
            access: self.access,
            live: self.live,
            tokens: Some((self.parser.at + 1, close)),
            ..Decl::new(DeclKind::Function, word.unwrap_or(Symbol::NONE), at, self.home)
        };
        let id = self.add_unlisted(decl);
        self.parser.program.scopes[scope.0 as usize].owner = Some(id);
    }

    pub(super) fn friend(&mut self) -> bool {
        let start = self.parser.at;
        self.parser.at += 1;
        let of_enum =
            self.name_at(0) == Some(Symbol::ENUM) && self.name_at(1).is_some() && !self.is_at(2, Op::Semicolon);
        if of_enum {
            return self.friend_function();
        }
        if self.is_class_word(0) || self.name_at(0) == Some(Symbol::ENUM) {
            self.parser.at += 1;
            return self.friend_type();
        }
        let end = self.semicolon(start);
        let tokens = &self.parser.program.tokens;
        if (start..end).all(|k| !tokens.is(k, Op::OpenParen)) {
            return self.friend_type();
        }
        self.friend_function()
    }

    fn friend_type(&mut self) -> bool {
        let Some(ty) = self.parser.plain_type() else { return false };
        let last = match self.parser.program.node(ty) {
            TypeNode::Named { path, .. } => self.parser.program.path(path).last().copied(),
            _ => None,
        };
        let Some(last) = last.filter(|_| self.parser.take(Op::Semicolon)) else { return false };
        let decl = Decl::new(DeclKind::Class, last.name, last.at, self.home);
        self.add(Decl { ty: Some(ty), flags: Flags::FRIEND.with(Flags::INCOMPLETE), ..decl });
        true
    }

    fn friend_function(&mut self) -> bool {
        let class_scope = self.home;
        let first = self.parser.program.decls.len();
        let space = self.enclosing_space(class_scope);
        let (class, access) = (self.class.take(), self.access);
        self.home = space;
        self.access = Access::Public;
        let read = self.simple();
        self.home = class_scope;
        self.class = class;
        self.access = access;
        let program = &mut *self.parser.program;
        for k in first..program.decls.len() {
            let decl = program.decls[k];
            if matches!(decl.kind, DeclKind::Function | DeclKind::Operator(_)) && decl.scope == space {
                program.decls[k].flags = decl.flags.with(Flags::FRIEND);
                let mark = Decl::new(decl.kind, decl.name, decl.at, class_scope);
                program.declare(Decl {
                    flags: Flags::FRIEND.with(Flags::FORWARD),
                    live: Live::WhenInstantiated,
                    ..mark
                });
            }
        }
        read
    }

    fn enclosing_space(&self, from: ScopeId) -> ScopeId {
        let program = &self.parser.program;
        let mut next = Some(from);
        while let Some(scope) = next {
            let here = program.scope_of(scope);
            if matches!(here.kind, ScopeKind::File | ScopeKind::Namespace) {
                return scope;
            }
            next = here.parent;
        }
        Program::FILE
    }
}

#[derive(Clone, Copy)]
pub(super) struct ClassName {
    part: Part,
    args: Option<List>,
    scope: ScopeId,
}

fn void(program: &mut Program) -> TypeNodeId {
    let part = Part { name: Symbol::VOID, at: 0, args: None };
    let path = program.add_path([part], false);
    program.type_node(TypeNode::Named { path, scope: Program::FILE })
}

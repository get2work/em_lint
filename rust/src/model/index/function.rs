use super::{Reader, SAME_NAME};
use crate::model::parse::Tail;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Part, Path, Span, TypeNode, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

struct Special {
    kind: DeclKind,
    owner: Vec<Part>,
    global: bool,
    at: u32,
    token: u32,
}

#[derive(Clone, Copy)]
struct Target {
    scope: ScopeId,
    class: Option<DeclId>,
    arguments: Option<List>,
    listed: bool,
    known: bool,
}

struct Function {
    kind: DeclKind,
    name: Symbol,
    at: u32,
    ty: Option<TypeNodeId>,
    params: List,
    flags: Flags,
    arguments: Option<List>,
    operator_owner: Option<TypeNodeId>,
}

impl Program {
    pub(super) fn function_node(&mut self, result: TypeNodeId, params: List, variadic: bool) -> TypeNodeId {
        let types: Vec<TypeNodeId> = self.list::<DeclId>(params).filter_map(|param| self.decl(param).ty).collect();
        let params = self.add_list(types);
        self.type_node(TypeNode::Function { result, params, variadic })
    }

    pub(in crate::model) fn has_same_parameters(&self, a: DeclId, b: DeclId) -> bool {
        let types = |id: DeclId| self.list::<DeclId>(self.decl(id).params).map(|param| self.decl(param).ty);
        self.decl(a).flags.has(Flags::CONST) == self.decl(b).flags.has(Flags::CONST)
            && types(a).zip(types(b)).all(|pair| matches!(pair, (Some(a), Some(b)) if self.is_same_spelling(a, b)))
    }

    fn is_same_spelling(&self, a: TypeNodeId, b: TypeNodeId) -> bool {
        match (self.node(a), self.node(b)) {
            (TypeNode::Named { path: a, .. }, TypeNode::Named { path: b, .. }) => {
                let (Some(a), Some(b)) = (self.path(a).last(), self.path(b).last()) else { return false };
                let args =
                    |part: &Part| part.args.map_or_else(Vec::new, |args| self.list::<TypeNodeId>(args).collect());
                let (x, y) = (args(a), args(b));
                a.name == b.name && x.len() == y.len() && x.into_iter().zip(y).all(|(a, b)| self.is_same_spelling(a, b))
            }
            (TypeNode::Const(a), TypeNode::Const(b))
            | (TypeNode::Pointer(a), TypeNode::Pointer(b))
            | (TypeNode::Array(a, _), TypeNode::Array(b, _)) => self.is_same_spelling(a, b),
            (TypeNode::Reference(a, x), TypeNode::Reference(b, y)) => x == y && self.is_same_spelling(a, b),
            _ => false,
        }
    }

    pub(in crate::model) fn auto_leaf(&self, mut ty: TypeNodeId) -> Option<TypeNodeId> {
        loop {
            ty = match self.node(ty) {
                TypeNode::Auto => return Some(ty),
                TypeNode::Const(inner)
                | TypeNode::Pointer(inner)
                | TypeNode::Reference(inner, _)
                | TypeNode::Array(inner, _) => inner,
                _ => return None,
            };
        }
    }
}

impl Reader<'_, '_> {
    pub(super) fn simple(&mut self) -> bool {
        let flags = self.parser.specifiers();
        self.parser.live = self.live;
        if let Some(special) = self.special() {
            return self.special_member(special, flags);
        }
        let Some(plain) = self.parser.plain_type() else { return false };
        let late = self.parser.trailing.with(self.parser.specifiers());
        self.declarators(plain, flags.with(late))
    }

    fn special(&self) -> Option<Special> {
        let tokens = &self.parser.program.tokens;
        let mut k = self.parser.at;
        let global = tokens.is(k, Op::Scope);
        k += u32::from(global);
        let mut owner: Vec<Part> = Vec::new();
        let found = |kind, owner, token: u32| Some(Special { kind, owner, global, at: tokens.get(token).at, token });
        loop {
            if tokens.is(k, Op::Tilde) && tokens.name(k + 1).is_some() {
                return found(DeclKind::Destructor, owner, k);
            }
            let name = tokens.name(k)?;
            if name == Symbol::OPERATOR {
                let conversion = !matches!(tokens.get(k + 1).kind, TokenKind::Op(op) if op != Op::Scope)
                    && !matches!(tokens.name(k + 1), Some(Symbol::NEW | Symbol::DELETE))
                    && tokens.get(k + 1).kind != TokenKind::Text;
                return if conversion { found(DeclKind::Conversion, owner, k) } else { None };
            }
            if name.is_reserved() {
                return None;
            }
            let next = if tokens.is(k + 1, Op::Less) { self.angle_end(k + 1, self.parser.end)? } else { k + 1 };
            if tokens.is(next, Op::OpenParen) {
                let class = self.class.map(|class| self.parser.program.decl(class).name);
                let same = owner.last().map_or(class, |last| Some(last.name)) == Some(name);
                let function_pointer = tokens.is(next + 1, Op::Star)
                    && tokens.partner(next).is_some_and(|close| tokens.is(close + 1, Op::OpenParen));
                return if same && !function_pointer { found(DeclKind::Constructor, owner, k) } else { None };
            }
            if !tokens.is(next, Op::Scope) {
                return None;
            }
            owner.push(Part { name, at: tokens.get(k).at, args: (next > k + 1).then(List::default) });
            k = next + 1;
        }
    }

    fn special_member(&mut self, special: Special, flags: Flags) -> bool {
        let Special { kind, owner, global, at, token } = special;
        let target = if owner.is_empty() { self.own_target() } else { self.target(&owner, global) };
        let operator_owner = (kind == DeclKind::Conversion && self.special_operator(target)).then(|| {
            let end = std::mem::replace(&mut self.parser.end, token - 1);
            let scope = std::mem::replace(&mut self.parser.scope, self.home);
            let node = self.parser.plain_type().filter(|_| self.parser.at == self.parser.end);
            self.parser.end = end;
            self.parser.scope = scope;
            node.unwrap_or_else(|| self.parser.program.type_node(TypeNode::Opaque))
        });
        self.parser.at = token + 1;
        self.enter(target);
        let (mut name, mut ty) = (Symbol::CONSTRUCTOR, None);
        match kind {
            DeclKind::Destructor => {
                name = Symbol::DESTRUCTOR;
                self.parser.at += 1;
            }
            DeclKind::Conversion => {
                name = Symbol::CONVERSION;
                let Some(plain) = self.parser.plain_type() else { return false };
                ty = Some(self.parser.pointers(plain));
            }
            _ => {}
        }
        if self.parser.is(Op::Less) {
            match self.angle_end(self.parser.at, self.parser.end) {
                Some(end) => self.parser.at = end,
                None => return false,
            }
        }
        let Some((params, variadic)) = self.parser.parameters() else { return false };
        let flags = if variadic { flags.with(Flags::VARIADIC) } else { flags };
        self.function(Function { kind, name, at, ty, params, flags, arguments: None, operator_owner }, target)
            && (self.parser.take(Op::Semicolon) || self.ended_by_body() || self.ended_by_word())
    }

    fn special_operator(&self, target: Target) -> bool {
        self.header.special && target.class.is_some() && !target.listed
    }

    fn ended_by_word(&self) -> bool {
        let (tokens, at) = (&self.parser.program.tokens, self.parser.at);
        at > 1
            && tokens.is(at - 2, Op::Assign)
            && (matches!(tokens.name(at - 1), Some(Symbol::DEFAULT | Symbol::DELETE))
                || tokens.get(at - 1).kind == TokenKind::Number)
    }

    fn ended_by_body(&self) -> bool {
        self.parser.at > 0 && self.parser.program.tokens.is(self.parser.at - 1, Op::CloseBrace)
    }

    fn own_target(&self) -> Target {
        Target { scope: self.home, class: self.class, arguments: None, listed: true, known: true }
    }

    fn target(&self, owner: &[Part], global: bool) -> Target {
        let program = &*self.parser.program;
        let names: Vec<Symbol> = owner.iter().map(|part| part.name).collect();
        let at = owner.first().map_or(0, |part| part.at);
        let mut found = program.find(&names, global, self.home, at, self.parser.library);
        for aliases in 0..8 {
            let Found::Decl(id) = found else { break };
            let decl = program.decl(id);
            match (decl.kind, decl.inner, decl.ty.map(|ty| program.node(ty))) {
                (DeclKind::Class, Some(scope), _) => {
                    let known = owner.iter().all(|part| part.args.is_none());
                    let arguments = match owner.split_last() {
                        Some((last, front)) if aliases == 0 && front.iter().all(|part| part.args.is_none()) => {
                            last.args
                        }
                        _ => None,
                    };
                    return Target { scope, class: Some(id), arguments, listed: false, known };
                }
                (DeclKind::Namespace, Some(scope), _) => {
                    return Target { scope, class: None, arguments: None, listed: false, known: true };
                }
                (DeclKind::Alias | DeclKind::NamespaceAlias, _, Some(TypeNode::Named { path, scope })) => {
                    found = program.find_path(path, scope, self.parser.library);
                }
                _ => break,
            }
        }
        Target { scope: self.home, class: None, arguments: None, listed: false, known: false }
    }

    fn enter(&mut self, target: Target) {
        if target.listed {
            return;
        }
        match self.header.scope {
            Some(_) => self.move_header(target.scope),
            None => self.parser.scope = target.scope,
        }
    }

    pub(super) fn declarators(&mut self, plain: TypeNodeId, flags: Flags) -> bool {
        let around = self.header.scope.unwrap_or(self.home);
        loop {
            self.parser.scope = around;
            let Some(declarator) = self.parser.declarator(plain) else { return false };
            let owner = declarator.path.map(|path| self.owner_of(path));
            let last = declarator.path.and_then(|path| self.parser.program.path(path).last().copied());
            let target = match owner {
                Some((owner, global)) if !owner.is_empty() => self.target(&owner, global),
                _ => self.own_target(),
            };
            let name = last.map_or(Symbol::NONE, |part| part.name);
            if let Some(params) = declarator.params {
                let kind = name.as_operator().map_or(DeclKind::Function, DeclKind::Operator);
                let operator_owner = declarator
                    .path
                    .filter(|_| kind == DeclKind::Operator(Op::Arrow) && self.special_operator(target))
                    .map(|mut path| {
                        path.end -= 1;
                        self.parser.program.type_node(TypeNode::Named { path, scope: self.home })
                    });
                let mut flags = if declarator.variadic { flags.with(Flags::VARIADIC) } else { flags };
                if last.is_some_and(|part| part.args.is_some()) {
                    flags = flags.with(Flags::SPECIALIZED);
                }
                let arguments = target.arguments.filter(|_| {
                    let home = self.parser.program.scope_of(self.home);
                    kind == DeclKind::Function
                        && self.header.special
                        && self.header.outer.is_none()
                        && self.live == Live::Always
                        && !flags.has(Flags::SPECIALIZED)
                        && matches!(home.kind, ScopeKind::File | ScopeKind::Namespace)
                });
                if !target.listed && (self.header.scope.is_none() || arguments.is_some()) {
                    let inner = self.parser.scope;
                    self.parser.program.scopes[inner.0 as usize].parent = Some(target.scope);
                } else {
                    self.enter(target);
                }
                let function = Function {
                    kind,
                    name,
                    at: declarator.at,
                    ty: Some(declarator.ty),
                    params,
                    flags,
                    arguments,
                    operator_owner,
                };
                let inner = self.parser.scope;
                if !self.function(function, target) {
                    return false;
                }
                if self.ended_by_body() {
                    if self.header.special
                        && self.header.outer.is_none()
                        && target.listed
                        && self.home == Program::FILE
                        && kind == DeclKind::Function
                    {
                        let p = &mut *self.parser.program;
                        if let Some(id) = p.scope_of(inner).owner {
                            p.free_specializations.push((id, last.and_then(|part| part.args)));
                        }
                    }
                    return true;
                }
                // The compiler asks for no `;` behind `= default`, `= delete` and `= 0`.
                if self.ended_by_word() {
                    self.parser.take(Op::Semicolon);
                    return true;
                }
            } else {
                let first = self.parser.program.decls.len();
                if !self.variable(name, declarator.at, declarator.ty, flags, target) {
                    return false;
                }
                if let Some(decl) = self.parser.program.decls.get_mut(first) {
                    decl.arguments = last.and_then(|part| part.args);
                }
            }
            if !self.parser.take(Op::Comma) {
                return self.parser.take(Op::Semicolon) || self.parser.token().kind == TokenKind::End;
            }
        }
    }

    fn owner_of(&self, path: Path) -> (Vec<Part>, bool) {
        let parts = self.parser.program.path(path);
        (parts[..parts.len().saturating_sub(1)].to_vec(), path.global)
    }

    fn variable(&mut self, name: Symbol, at: u32, ty: TypeNodeId, mut flags: Flags, target: Target) -> bool {
        if self.class.is_some() && self.parser.take(Op::Colon) {
            flags = flags.with(Flags::BIT_FIELD);
            let start = self.parser.at;
            while !matches!(
                self.parser.token().kind,
                TokenKind::End | TokenKind::Op(Op::Comma | Op::Semicolon | Op::Assign | Op::OpenBrace)
            ) {
                self.parser.at += 1;
            }
            if self.parser.at == start {
                return false;
            }
        } else if name == Symbol::NONE {
            return false;
        }
        let kind = if self.class.is_some() { DeclKind::Field } else { DeclKind::Variable };
        let starts = matches!(self.parser.token().kind, TokenKind::Op(Op::Assign | Op::OpenParen | Op::OpenBrace));
        let tokens = starts.then(|| self.parser.skip_initializer());
        let first = self.parser.program.decls.len();
        let decl = Decl {
            ty: Some(ty),
            flags,
            tokens,
            templates: self.header.templates,
            ..Decl::new(kind, name, at, target.scope)
        };
        if target.listed {
            self.add(decl);
        } else {
            let live = if target.known { self.live_of(target) } else { Live::WhenInstantiated };
            self.add_unlisted(Decl { live, ..decl });
        }
        match self.parser.token().kind {
            TokenKind::End | TokenKind::Op(Op::Comma | Op::Semicolon) => true,
            TokenKind::Name(next) if !next.is_reserved() => {
                self.parser.program.forget(first);
                false
            }
            _ => false,
        }
    }

    fn live_of(&self, target: Target) -> Live {
        let class = target.class.map(|class| self.parser.program.decl(class));
        match class {
            Some(class) if class.live != Live::Always || !class.templates.is_empty() => Live::WhenInstantiated,
            _ => self.live,
        }
    }

    fn both_constraints(&mut self, head: Option<ExprId>, tail: Option<ExprId>) -> Option<ExprId> {
        let (Some(left), Some(right)) = (head, tail) else { return tail.or(head) };
        let program = &mut *self.parser.program;
        let span = program.expr_span(right);
        Some(program.expr(ExprKind::Binary { op: Op::And, left, right }, span))
    }

    fn function(&mut self, function: Function, target: Target) -> bool {
        let Function { kind, name, at, ty, params, flags, arguments, operator_owner } = function;
        let inner = self.parser.scope;
        let Tail { flags: more, result, constraint } = self.parser.tail();
        let flags = flags.with(more);
        let mut decl = Decl {
            ty: result.or(ty),
            params,
            arguments,
            templates: self.header.templates,
            constraint: self.both_constraints(self.header.constraint, constraint),
            inner: Some(inner),
            access: self.access,
            flags,
            live: if target.known { self.live_of(target) } else { Live::WhenInstantiated },
            ..Decl::new(kind, name, at, target.scope)
        };
        if self.parser.is(Op::Colon) && kind == DeclKind::Constructor {
            decl.tokens = self.constructor_body();
            if decl.tokens.is_none() {
                return false;
            }
        } else if self.parser.is(Op::OpenBrace) {
            let open = self.parser.at;
            if !self.close() {
                return false;
            }
            decl.tokens = Some((open + 1, self.parser.at - 1));
        } else if self.parser.take_word(Symbol::TRY) {
            while !self.parser.is(Op::OpenBrace) {
                if self.parser.token().kind == TokenKind::End {
                    return false;
                }
                self.parser.at += 1;
            }
            loop {
                if !self.close() {
                    return false;
                }
                if !self.parser.take_word(Symbol::CATCH) || !self.close() {
                    break;
                }
            }
        } else {
            decl.flags = decl.flags.with(Flags::FORWARD);
        }
        let id = if target.listed { self.parser.program.declare(decl) } else { self.add_unlisted(decl) };
        if !target.listed {
            self.join_with_declaration(id);
        }
        if let Some(owner) = operator_owner {
            self.parser.program.operator_owners.push((id, owner));
        }
        self.parser.program.scopes[inner.0 as usize].owner = Some(id);
        self.own_header(id);
        self.name_deduced_parameters(id, inner);
        true
    }

    fn constructor_body(&mut self) -> Option<(u32, u32)> {
        let start = self.parser.at;
        self.parser.at += 1;
        loop {
            while !matches!(
                self.parser.token().kind,
                TokenKind::End | TokenKind::Op(Op::OpenParen | Op::OpenBrace | Op::Semicolon | Op::Less)
            ) {
                self.parser.at += 1;
            }
            if self.parser.is(Op::Less) {
                self.parser.at = self.angle_end(self.parser.at, self.parser.end)?;
            }
            self.close().then_some(())?;
            self.parser.take(Op::Ellipsis);
            if !self.parser.take(Op::Comma) {
                break;
            }
        }
        self.parser.is(Op::OpenBrace).then_some(())?;
        self.close().then_some((start, self.parser.at - 1))
    }

    fn join_with_declaration(&mut self, id: DeclId) {
        let program = &mut *self.parser.program;
        let decl = *program.decl(id);
        let same: Vec<DeclId> = program
            .scope_of(decl.scope)
            .named(decl.name)
            .take(SAME_NAME)
            .filter(|&other| {
                let other = program.decl(other);
                other.kind == decl.kind && other.params.len() == decl.params.len()
            })
            .collect();
        let in_class = program.scope_of(decl.scope).kind == ScopeKind::Class;
        if in_class && !same.is_empty() && same.iter().all(|&other| program.decl(other).flags.has(Flags::STATIC)) {
            program.decls[id.0 as usize].flags = decl.flags.with(Flags::STATIC);
        }
        let own: Vec<DeclId> = program.list(decl.params).collect();
        if own.iter().all(|&param| program.decl(param).tokens.is_none()) {
            return;
        }
        let mut fitting = same.into_iter().filter(|&other| program.has_same_parameters(id, other));
        let (Some(only), None) = (fitting.next(), fitting.next()) else { return };
        let params: Vec<DeclId> = program.list(program.decl(only).params).collect();
        for (own, declared) in own.into_iter().zip(params) {
            if program.decl(own).tokens.is_some() {
                let flags = program.decl(declared).flags.with(Flags::DEFAULTED);
                program.decls[declared.0 as usize].flags = flags;
            }
        }
    }

    fn name_deduced_parameters(&mut self, id: DeclId, scope: ScopeId) {
        let program = &mut *self.parser.program;
        let params: Vec<DeclId> = program.list(program.decl(id).params).collect();
        let mut added = Vec::new();
        for param in params {
            let Some(leaf) = program.decl(param).ty.and_then(|ty| program.auto_leaf(ty)) else { continue };
            let at = program.decl(param).at;
            let name = program.tokens.names.add(&format!("<auto {}>", added.len()));
            let live = Live::WhenInstantiated;
            let constraint = program
                .constrained
                .get(&leaf)
                .copied()
                .map(|(path, scope)| program.expr(ExprKind::Name { path, scope }, Span { start: at, end: at }));
            let parameter = Decl::new(DeclKind::TypeParameter, name, at, scope);
            added.push(program.declare(Decl { live, constraint, ..parameter }));
            let path = program.add_path([Part { name, at, args: None }], false);
            program.type_nodes[leaf.0 as usize] = TypeNode::Named { path, scope };
        }
        if added.is_empty() {
            return;
        }
        let old: Vec<DeclId> = program.list(program.decl(id).templates).collect();
        let templates = program.add_list(old.into_iter().chain(added));
        let decl = &mut program.decls[id.0 as usize];
        decl.templates = templates;
        decl.live = Live::WhenInstantiated;
    }

    pub(super) fn delegate(&mut self) -> bool {
        self.parser.at += 1;
        let Some(plain) = self.parser.plain_type() else { return false };
        let Some(declarator) = self.parser.declarator(plain) else { return false };
        let inner = self.parser.scope;
        let last = declarator.path.and_then(|path| self.parser.program.path(path).last().copied());
        let (Some(name), Some(params)) = (last, declarator.params) else { return false };
        let decl = Decl::new(DeclKind::Delegate, name.name, name.at, self.home);
        let id = self.add(Decl {
            ty: Some(declarator.ty),
            params,
            inner: Some(inner),
            templates: self.header.templates,
            flags: if declarator.variadic { Flags::VARIADIC } else { Flags::default() },
            ..decl
        });
        self.parser.program.scopes[inner.0 as usize].owner = Some(id);
        self.own_header(id);
        self.parser.take(Op::Semicolon);
        true
    }
}

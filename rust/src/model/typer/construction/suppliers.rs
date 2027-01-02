use super::{Call, Choice, Init, OtherOwners, Place, Shape, Typer, Value};
use crate::base::{HashMap, HashSet};
use crate::model::library::LibraryName;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init as Written, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::tokens::TokenKind;
use crate::model::types::{Binding, Number, Owner, QTy};
use crate::model::words::Symbol;

impl Typer {
    pub(super) fn factory_type(&self, callee: ExprId) -> Option<(DeclId, u32)> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let [space, function] = p.path(path) else { return None };
        if path.global || space.name != Symbol::STD || space.args.is_some() {
            return None;
        }
        let node = p.list(function.args.filter(|args| args.len() == 1)?).next()?;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.find_path(path, scope, &self.library) else { return None };
        (part.name == p.decl(id).name && part.args.is_none()).then_some((id, part.at))
    }

    fn isolated_producer(&self, locals: List, dormant: bool) -> Option<(Symbol, u32)> {
        let p = &self.program;
        let id = p.list(locals).next()?;
        let decl = p.decl(id);
        let block = p.scope_of(decl.scope);
        let Written::Value(expr) = decl.init else { return None };
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        if locals.len() != 1
            || decl.kind != DeclKind::Variable
            || block.kind != ScopeKind::Block
            || !block.named(decl.name).eq([id])
            || block.unsure
            || !block.opened.is_empty()
            || decl.flags != Flags::default()
            || !args.is_empty()
            || !(dormant || p.node(decl.ty?) == TypeNode::Auto && self.name_count(decl.name) == 1)
        {
            return None;
        }
        let (class, at) = self.factory_type(callee)?;
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        matches!(self.library.function_name(k), "std::make_unique" | "std::make_shared")
            .then_some((p.decl(class).name, at))
    }

    pub(super) fn isolated_count(&self, name: Symbol) -> usize {
        let counts = self.isolated_owners.get_or_init(|| {
            let p = &self.program;
            let mut counts = HashMap::default();
            let mut sites = HashSet::default();
            let suffixes: HashSet<_> = p.tokens.list.iter().filter_map(|token| {
                if token.kind != TokenKind::Number {
                    return None;
                }
                let text = p.tokens.source.get(token.at as usize..token.end as usize)?;
                p.tokens.names.find(&text[text.find('_')?..])
            }).collect();
            for f in &p.decls {
                if f.scope != Program::FILE
                    || f.kind != DeclKind::Function
                    || f.arguments.is_some()
                    || f.constraint.is_some()
                    || f.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
                {
                    continue;
                }
                let Some(StmtKind::Block(stmts)) = f.body.map(|body| p.stmt_kind(body)) else { continue };
                let dormant = !f.templates.is_empty()
                    && !f.name.is_reserved()
                    && !matches!(f.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
                    && p.tokens.name(p.tokens.at_offset(f.at)) == Some(f.name)
                    && self.name_count(f.name) == 1
                    && !suffixes.contains(&f.name)
                    && matches!(f.ty.map(|ty| p.node(ty)), Some(TypeNode::Named { path, .. }) if matches!(p.path(path), [part] if part.name == Symbol::VOID));
                for stmt in p.list(stmts) {
                    let StmtKind::Local(locals) = p.stmt_kind(stmt) else { continue };
                    if let Some((source, at)) = self.isolated_producer(locals, dormant) {
                        if sites.insert(at) {
                            *counts.entry(source).or_default() += 1;
                        }
                    }
                }
            }
            counts
        });
        counts.get(&name).copied().unwrap_or(0)
    }

    fn owner_record(&self, ty: TypeNodeId, owner: &str) -> Option<DeclId> {
        let args = self.written_container(ty, owner)?;
        if args.len() != 1 {
            return None;
        }
        self.written_record(self.program.list(args).next()?)
    }

    fn sole_owner_use(&self, expr: ExprId) -> Option<&Decl> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let local = p.decl(id);
        let uses = self.name_uses(local.name);
        (part.name == local.name
            && !p.reaches(local.scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            })
            && !path.global
            && part.args.is_none()
            && local.flags == Flags::default()
            && local.at < part.at
            && uses.count == 2
            && uses.last == [local.at, part.at])
        .then_some(local)
    }

    pub(in crate::model::typer) fn direct_owner_local(&self, expr: ExprId) -> Option<&Decl> {
        let p = &self.program;
        let local = self.sole_owner_use(expr)?;
        let ExprKind::Name { scope, .. } = p.expr_kind(expr) else { return None };
        let body = p.decl(self.context.function?).body?;
        let StmtKind::Local(locals) = self.direct_statement(body, local.at)? else { return None };
        let id = p.list(locals).next()?;
        (locals.len() == 1
            && p.found(expr, &self.library) == Found::Decl(id)
            && !self.inactive_locals.contains(&id)
            && local.kind == DeclKind::Variable
            && local.scope == scope
            && local.live == Live::Always
            && self.checked_caller(scope, self.start(expr)))
        .then_some(local)
    }

    pub(super) fn fresh_shared(&self, expr: ExprId) -> Option<DeclId> {
        self.fresh_owner(expr, "std::make_shared")
    }

    fn fresh_owner(&self, expr: ExprId, factory: &str) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        if !args.is_empty() || self.library.function_name(k) != factory {
            return None;
        }
        Some(self.factory_type(callee)?.0)
    }

    fn raw_owner_source(&self, expr: ExprId, f: &Decl) -> Option<DeclId> {
        let p = &self.program;
        if let ExprKind::New { ty, args: Some(args), braces: false, size: None } = p.expr_kind(expr) {
            return self.written_record(ty).filter(|_| args.is_empty());
        }
        let param = self.sole_owner_use(expr)?;
        let TypeNode::Pointer(to) = p.node(param.ty?) else { return None };
        if param.kind != DeclKind::Parameter
            || param.init != Written::None
            || self.name_count(f.name) != 1
            || f.name.is_reserved()
            || matches!(f.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
            || p.tokens.name(p.tokens.at_offset(f.at)) != Some(f.name)
        {
            return None;
        }
        self.written_record(to)
    }

    fn stored_owner(&self, ty: TypeNodeId) -> Option<(DeclId, &'static str)> {
        ["std::shared_ptr", "std::unique_ptr"].into_iter().find_map(|kind| Some((self.owner_record(ty, kind)?, kind)))
    }

    pub(in crate::model::typer) fn written_owner(&self, node: TypeNodeId, to: QTy) -> bool {
        self.stored_owner(node).is_some_and(|(id, kind)| {
            self.is_of(to, kind) && self.owned_class(to).and_then(|of| self.concrete_record(of)) == Some(id)
        })
    }

    fn released_owner(&self, expr: ExprId, f: &Decl) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
        let [method] = p.path(path) else { return None };
        let source = self.sole_owner_use(base)?;
        let Written::Value(init) = source.init else { return None };
        let StmtKind::Local(locals) = self.direct_statement(f.body?, source.at)? else { return None };
        if !args.is_empty()
            || method.args.is_some()
            || p.tokens.names.text(method.name) != "release"
            || source.kind != DeclKind::Variable
            || locals.len() != 1
            || p.node(source.ty?) != TypeNode::Auto
        {
            return None;
        }
        self.fresh_owner(init, "std::make_unique")
    }

    fn forwarded_owner(&self, local: &Decl, expr: ExprId) -> Option<(DeclId, DeclId, DeclId)> {
        let p = &self.program;
        let (class, args) = match (p.node(local.ty?), p.expr_kind(expr)) {
            (TypeNode::Auto, ExprKind::Call { callee, args }) => {
                let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
                if self.library.function_name(k) != "std::make_unique" {
                    return None;
                }
                (self.factory_type(callee)?.0, args)
            }
            (TypeNode::Pointer(of), ExprKind::New { ty, args: Some(args), braces: false, size: None })
                if self.written_record(of)? == self.written_record(ty)? =>
            {
                (self.written_record(ty)?, args)
            }
            _ => return None,
        };
        if args.len() != 1 {
            return None;
        }
        let source = self.fresh_owner(p.list(args).next()?, "std::make_unique")?;
        let owner = p.decl(class);
        let mut ctors = p.scope_of(owner.inner?).named(Symbol::CONSTRUCTOR);
        let ctor = p.decl(ctors.next()?);
        if owner.kind != DeclKind::Class
            || !p.bases_of(class).is_empty()
            || owner.at >= local.at
            || ctors.next().is_some()
            || ctor.kind != DeclKind::Constructor
            || ctor.params.len() != 1
            || ctor.flags != Flags::default()
            || ctor.live != Live::Always
        {
            return None;
        }
        let param = p.decl(p.list(ctor.params).next()?);
        Some((source, self.owner_record(param.ty?, "std::unique_ptr")?, class))
    }

    fn other_owner_use(
        &self,
        f: &Decl,
        stmt: StmtKind,
        direct: &mut Option<(TypeNodeId, Number)>,
        forwarded: &mut Option<DeclId>,
    ) -> Option<(DeclId, DeclId, &'static str)> {
        let p = &self.program;
        if let StmtKind::Expr(expr) = stmt {
            let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
            let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
            let [method] = p.path(path) else { return None };
            if method.args.is_some() || p.tokens.names.text(method.name) != "reset" || args.len() != 1 {
                return None;
            }
            let local = self.sole_owner_use(base)?;
            if local.kind != DeclKind::Variable || p.scope_of(local.scope).kind != ScopeKind::Block {
                return None;
            }
            let (target, kind) = self.stored_owner(local.ty?)?;
            return Some((self.raw_owner_source(p.list(args).next()?, f)?, target, kind));
        }
        let StmtKind::Local(locals) = stmt else { return None };
        let local = p.decl(p.list(locals).next()?);
        if locals.len() != 1
            || p.scope_of(local.scope).kind != ScopeKind::Block
            || local.kind != DeclKind::Variable
            || local.flags != Flags::default()
            || p.reaches(local.scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            })
        {
            return None;
        }
        let ty = local.ty?;
        match local.init {
            Written::Paren(args) if args.len() == 1 => {
                let (target, kind) = self.stored_owner(ty)?;
                let arg = p.list(args).next()?;
                let source = if kind == "std::unique_ptr" && matches!(p.expr_kind(arg), ExprKind::Call { .. }) {
                    self.released_owner(arg, f)?
                } else {
                    self.raw_owner_source(arg, f)?
                };
                Some((source, target, kind))
            }
            Written::Paren(args) if args.len() == 2 => {
                let mut args = p.list(args);
                let ExprKind::Literal(Literal::Number(number, Some(_))) = p.expr_kind(args.next()?) else {
                    return None;
                };
                if number.is_float() || number == Number::Bool {
                    return None;
                }
                *direct = Some((ty, number));
                let item = if let Some(parts) = self.written_container(ty, "std::pair") {
                    let mut nodes = p.list(parts);
                    let TypeNode::Named { path, .. } = p.node(nodes.next()?) else { return None };
                    if parts.len() != 2
                        || !matches!(p.path(path), [part] if part.args.is_none() && Number::named(p.tokens.names.text(part.name)) == Some(number))
                    {
                        return None;
                    }
                    nodes.next()?
                } else {
                    let parts = self.written_container(ty, "std::vector")?;
                    if parts.len() != 1 {
                        return None;
                    }
                    p.list(parts).next()?
                };
                let (target, kind) = self.stored_owner(item)?;
                let factory = if kind == "std::unique_ptr" {
                    self.written_container(ty, "std::pair")?;
                    "std::make_unique"
                } else {
                    "std::make_shared"
                };
                Some((self.fresh_owner(args.next()?, factory)?, target, kind))
            }
            Written::Value(expr) => {
                if let Some((source, target, class)) = self.forwarded_owner(local, expr) {
                    *forwarded = Some(class);
                    return Some((source, target, "std::unique_ptr"));
                }
                if let Some(target) = self.owner_record(ty, "std::weak_ptr") {
                    let source = self.sole_owner_use(expr)?;
                    let Written::Value(init) = source.init else { return None };
                    let StmtKind::Local(names) = self.direct_statement(f.body?, source.at)? else { return None };
                    if names.len() != 1
                        || source.kind != DeclKind::Variable
                        || source.scope != local.scope
                        || p.node(source.ty?) != TypeNode::Auto
                    {
                        return None;
                    }
                    return Some((self.fresh_shared(init)?, target, "std::shared_ptr"));
                }
                let target = self.owner_record(ty, "std::shared_ptr")?;
                if let Some(source) = self.fresh_owner(expr, "std::make_unique") {
                    return Some((source, target, "std::unique_ptr"));
                }
                let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
                let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
                if self.library.function_name(k) != "std::static_pointer_cast"
                    || args.len() != 1
                    || self.factory_type(callee)?.0 != target
                {
                    return None;
                }
                Some((self.fresh_shared(p.list(args).next()?)?, target, "std::shared_ptr"))
            }
            _ => None,
        }
    }

    pub(super) fn other_owner_uses(
        &mut self,
        key: (DeclId, DeclId),
        from: QTy,
        to: QTy,
        uses: usize,
        known: usize,
    ) -> bool {
        let counts = self.other_owners.get_or_init(|| {
            let p = &self.program;
            let mut counts = HashMap::default();
            let mut seen = HashSet::default();
            for f in &p.decls {
                if f.kind != DeclKind::Function
                    || f.scope != Program::FILE
                    || !f.templates.is_empty()
                    || f.arguments.is_some()
                    || f.constraint.is_some()
                    || f.flags != Flags::default()
                {
                    continue;
                }
                let Some(StmtKind::Block(stmts)) = f.body.map(|body| p.stmt_kind(body)) else { continue };
                for stmt in p.list(stmts) {
                    let (mut direct, mut forwarded) = (None, None);
                    if let Some(key) = self.other_owner_use(f, p.stmt_kind(stmt), &mut direct, &mut forwarded) {
                        if seen.insert(stmt) {
                            let other = counts.entry(key).or_insert_with(OtherOwners::default);
                            other.count += 1;
                            other.direct.extend(direct);
                            other.forwarded.extend(forwarded);
                        }
                    }
                }
            }
            counts
        });
        let kind = if self.is_of(to, "std::unique_ptr") { "std::unique_ptr" } else { "std::shared_ptr" };
        let Some(other) = counts.get(&(key.0, key.1, kind)) else { return false };
        if uses != known + other.count {
            return false;
        }
        let direct = other.direct.clone();
        for class in other.forwarded.clone() {
            let made = self.types.class(Owner::Script(class), &[]).plain();
            if self.concrete_record(made) != Some(class) {
                return false;
            }
            let set = self.constructors(made);
            let Some(ctor) = self.fixed_constructor(&set, 1) else { return false };
            if self.types.signature(ctor.signature).params[..] != [to] {
                return false;
            }
        }
        for (ty, number) in direct {
            let ty = self.resolve(ty);
            let set = self.constructors(ty);
            let args = [Value::temporary(QTy::number(number), Shape::Literal), Value::temporary(from, Shape::Call)];
            let Choice::One { candidate, .. } = self.choose(&set, Call::constructor(&args, Init::Direct)) else {
                return false;
            };
            let sig = self.types.signature(candidate.signature);
            if !set.complete
                || candidate.templates != 0
                || sig.variadic
                || sig.params.len() != args.len()
                || self.types.referred(sig.params[1]) != (to.with_const(true), Some(Binding::Lvalue))
            {
                return false;
            }
        }
        true
    }

    pub(super) fn owner_source(&self, arg: &Value) -> Option<DeclId> {
        if arg.place == Place::Temporary {
            return self.owned_temporary(arg);
        }
        let p = &self.program;
        let expr = arg.expr?;
        let name = match p.expr_kind(expr) {
            ExprKind::Call { callee, args } if arg.place == Place::Moved && args.len() == 1 => {
                let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
                if !self.checked_call(callee) || self.library.function_name(k) != "std::move" {
                    return None;
                }
                p.list(args).next()?
            }
            ExprKind::Name { .. } if self.is_of(arg.ty, "std::shared_ptr") => expr,
            _ => return None,
        };
        let ExprKind::Name { scope, path } = p.expr_kind(name) else { return None };
        let Found::Decl(id) = p.found(name, &self.library) else { return None };
        let local = p.decl(id);
        let Written::Value(init) = local.init else { return None };
        let body = p.decl(self.context.function?).body?;
        let StmtKind::Local(locals) = self.direct_statement(body, local.at)? else { return None };
        let source = self.values[init.0 as usize]?;
        if locals.len() != 1
            || p.list::<DeclId>(locals).next()? != id
            || local.scope != scope
            || local.kind != DeclKind::Variable
            || local.flags != Flags::default()
            || local.live != Live::Always
            || p.node(local.ty?) != TypeNode::Auto
            || self.name_uses(local.name).last != [local.at, self.start(name)]
            || source.ty != arg.ty
            || self.start(init) >= self.start(expr)
            || self.inactive_locals.contains(&id)
            || !matches!(p.path(path), [part] if part.name == local.name && part.args.is_none())
        {
            return None;
        }
        self.owned_temporary(&source)
    }

    fn written_string(&self, ty: TypeNodeId) -> Option<()> {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(ty) else { return None };
        let [space, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
        (space.name == Symbol::STD
            && space.args.is_none()
            && part.args.is_none()
            && self.library.type_name(k) == "std::string")
            .then_some(())
    }

    fn other_text_source(&self, expr: ExprId) -> Option<()> {
        let p = &self.program;
        if let ExprKind::Construct { ty, args, braces: false } = p.expr_kind(expr) {
            self.written_string(ty)?;
            let arg = p.list(args).next()?;
            return (args.len() == 1
                && matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Text { wide: false, .. })))
            .then_some(());
        }
        let mut arg = expr;
        if let ExprKind::Call { callee, args } = p.expr_kind(expr) {
            let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
            if !matches!(p.path(path), [space, part] if space.name == Symbol::STD && space.args.is_none() && part.args.is_none())
                || args.len() != 1
            {
                return None;
            }
            arg = p.list(args).next()?;
            let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
            if self.library.function_name(k) != "std::move" {
                return None;
            }
        }
        let ExprKind::Name { path, scope } = p.expr_kind(arg) else { return None };
        let Found::Decl(id) = p.found(arg, &self.library) else { return None };
        let decl = p.decl(id);
        let block = p.scope_of(scope);
        let parent = block.parent?;
        let f = p.decl(p.scope_of(parent).owner?);
        if !matches!(p.path(path), [part] if part.name == decl.name && part.args.is_none())
            || block.kind != ScopeKind::Block
            || block.unsure
            || !block.opened.is_empty()
            || f.kind != DeclKind::Function
            || f.scope != Program::FILE
            || !f.templates.is_empty()
            || f.arguments.is_some()
            || f.constraint.is_some()
            || decl.flags != Flags::default()
            || decl.at >= self.start(arg)
            || decl.live != Live::Always
            || !(decl.kind == DeclKind::Parameter && decl.scope == parent
                || decl.kind == DeclKind::Variable && decl.scope == scope)
        {
            return None;
        }
        match p.node(decl.ty?) {
            TypeNode::Named { .. } => self.written_string(decl.ty?),
            TypeNode::Pointer(to) if arg == expr && decl.kind == DeclKind::Parameter => {
                let TypeNode::Const(to) = p.node(to) else { return None };
                let TypeNode::Named { path, .. } = p.node(to) else { return None };
                matches!(p.path(path), [part] if part.name == Symbol::CHAR && part.args.is_none()).then_some(())
            }
            _ => None,
        }
    }

    fn forwarded_parameter(&self, expr: ExprId) -> Option<&Decl> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        let f = p.decl(p.scope_of(decl.scope).owner?);
        (decl.kind == DeclKind::Parameter
            && decl.flags == Flags::default()
            && decl.init == Written::None
            && decl.live == Live::Always
            && p.scope_of(scope).parent == Some(decl.scope)
            && !path.global
            && matches!(p.path(path), [part] if part.name == decl.name && part.args.is_none())
            && f.kind == DeclKind::Function
            && f.templates.is_empty()
            && f.constraint.is_none()
            && f.arguments.is_none()
            && f.flags == Flags::default())
        .then_some(decl)
    }

    pub(super) fn shared_slots(&self, args: List, shared: &mut super::supply::Shared) -> Option<()> {
        let p = &self.program;
        if args.len() == 2 {
            let mut inputs = p.list(args);
            let text = inputs.next()?;
            let count = inputs.next()?;
            if matches!(p.expr_kind(text), ExprKind::Name { .. }) {
                let source = self.forwarded_parameter(text)?;
                let other = self.forwarded_parameter(count)?;
                let TypeNode::Reference(inner, Binding::Lvalue) = p.node(source.ty?) else { return None };
                let TypeNode::Const(inner) = p.node(inner) else { return None };
                self.written_string(inner)?;
                let TypeNode::Named { path, .. } = p.node(other.ty?) else { return None };
                if source.scope != other.scope
                    || !matches!(p.path(path), [part] if part.args.is_none() && Number::named(p.tokens.names.text(part.name)) == Some(Number::Int32))
                {
                    return None;
                }
                shared.paired = true;
                return Some(());
            }
        }
        let mut text = None;
        for expr in p.list(args) {
            match p.expr_kind(expr) {
                ExprKind::Literal(Literal::Text { wide: false, .. }) if text.is_none() => text = Some(expr),
                ExprKind::Literal(Literal::Number(Number::Int32, _)) if args.len() == 2 => {}
                _ if args.len() == 1 => {
                    self.other_text_source(expr)?;
                    shared.ordinary = true;
                    return Some(());
                }
                _ => return None,
            }
        }
        let text = text?;
        if shared.first.is_none_or(|old| self.start(text) < self.start(old)) {
            shared.first = Some(text);
        }
        Some(())
    }

    pub(super) fn first_shared_text(&self, name: Symbol, class: DeclId, expr: ExprId, params: &[QTy]) -> Option<bool> {
        if self.name_count(name) == 1 {
            return Some(false);
        }
        let index = self.shared_sources();
        let target = index.shared.get(&class)?;
        let local = target.paired || index.shared.len() > 1;
        if target.unknown
            || target.first != Some(expr)
            || index.factories.len() != self.name_count(name)
            || local && self.shared_local(expr).is_none()
        {
            return None;
        }
        if target.ordinary || target.paired {
            let (&param, rest) = params.split_first()?;
            if target.ordinary && !rest.is_empty() || target.paired && rest != [QTy::INT32] {
                return None;
            }
            let (ty, binding) = self.types.referred(param);
            if !ty.constant || binding != Some(Binding::Lvalue) || !self.is_of(ty, "std::string") {
                return None;
            }
        }
        Some(local)
    }
}

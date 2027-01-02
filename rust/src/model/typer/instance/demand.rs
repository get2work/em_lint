use super::{
    ArgsId, Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, HashSet, Init, Known, Live, Number, Op,
    Owner, QTy, ScopeKind, Symbol, TyKind, TypeNode, Typer,
};
use crate::model::program::Program;
use crate::model::syntax::StmtKind;

impl Typer {
    pub(crate) fn default_calls(&self) -> super::HashMap<u32, Vec<u32>> {
        self.instances.omitted.clone()
    }

    pub(crate) fn demanded_bodies(&self) -> HashSet<u32> {
        self.instances.demanded.clone()
    }

    pub(in crate::model::typer) fn record_demand(&mut self) {
        let specialized = !self.instances.known.is_empty()
            && self.program.decls.iter().any(|decl| {
                decl.kind == DeclKind::Class && decl.flags.has(Flags::SPECIALIZED) && decl.templates.is_empty()
            });
        let sizes = !self.instances.known.is_empty()
            && self.program.exprs.iter().any(|&(kind, span)| {
                if kind != ExprKind::SizeOf {
                    return false;
                }
                let tokens = &self.program.tokens;
                let end = tokens.at_offset(span.end);
                let start = tokens.at_offset(span.start);
                end >= 3
                    && (tokens.is(end - 3, Op::OpenBracket) && tokens.is(end - 2, Op::CloseBracket)
                        || tokens.name(end - 3) == Some(Symbol::SIZEOF) && tokens.is(end - 2, Op::OpenParen)
                        || start > 0
                            && tokens.name(start - 1) == Some(Symbol::RETURN)
                            && tokens.name(start) == Some(Symbol::SIZEOF)
                            && start + 4 < end
                            && tokens.name(start + 4) == Some(Symbol::NEW))
            });
        let bindings = !self.program.several.is_empty()
            && !self.instances.known.is_empty()
            && self.program.stmts.iter().any(|(stmt, _)| matches!(stmt, StmtKind::Bindings { .. }));
        let generic = |decl: &Decl| decl.kind == DeclKind::Lambda && decl.live == Live::WhenInstantiated;
        if self.program.extent != Extent::Whole
            || !bindings && !specialized && !sizes && !self.program.decls.iter().any(generic)
            || self.program.scope_of(Program::FILE).unsure
            || !self.has_main()
            || !self.program.stuck.is_empty()
            || !self.program.unread.is_empty()
        {
            return;
        }
        let mut sites = HashSet::default();
        let mut seen = HashSet::default();
        let mut queries = HashSet::default();
        for index in 0..self.program.decls.len() {
            let caller = self.program.decls[index];
            if caller.scope != Program::FILE
                || caller.kind != DeclKind::Function
                || caller.live != Live::Always
                || !caller.templates.is_empty()
                || caller.flags.has(Flags::SPECIALIZED)
            {
                continue;
            }
            let Some(body) = caller.body else { continue };
            let StmtKind::Block(list) = self.program.stmt_kind(body) else { continue };
            for k in list.start..list.end {
                match self.program.stmt_kind(self.program.lists[k as usize].into()) {
                    StmtKind::Local(locals) => {
                        sites.extend(self.program.list(locals).filter_map(|id| self.lambda_destination(id)))
                    }
                    StmtKind::Expr(expr) if bindings || specialized || sizes => {
                        let direct = self.direct_instance(expr);
                        if bindings && caller.arguments.is_none() && caller.constraint.is_none() {
                            if let Some(instance) = self.binding_instance(expr, direct) {
                                self.instances.binding_calls.insert(instance);
                            }
                        }
                        let Some(instance) = direct else {
                            if sizes {
                                queries.extend(self.direct_size_call(expr));
                            }
                            continue;
                        };
                        if seen.insert(instance) && specialized {
                            let (function, args) = instance;
                            self.instance_objects(function, args, &mut sites);
                        }
                    }
                    StmtKind::Return(Some(expr)) if sizes => {
                        queries.extend(self.direct_instance(expr));
                        break;
                    }
                    StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                    _ => {}
                }
            }
        }
        self.instances.demanded = sites;
        if sizes {
            seen.extend(queries);
            self.instances.direct = seen;
        }
    }

    fn lambda_destination(&self, id: DeclId) -> Option<u32> {
        let decl = self.program.decl(id);
        let Init::Value(expr) = decl.init else { return None };
        let ExprKind::Lambda(function) = self.program.expr_kind(expr) else { return None };
        let lambda = self.program.decl(function);
        let Known::Yes(target) = self.declared[id.0 as usize] else { return None };
        let TyKind::Pointer(of) = self.types.kind(target.id) else { return None };
        let TyKind::Function(signature) = self.types.kind(of.id) else { return None };
        let signature = self.types.signature(signature);
        let plain = |param: DeclId| {
            let param = self.program.decl(param);
            param.init == Init::None
                && !param.flags.has(Flags::PACK)
                && param.ty.is_some_and(|ty| self.program.node(ty) == TypeNode::Auto)
        };
        if decl.live != Live::Always
            || self.program.scope_of(decl.scope).unsure
            || self.is_open(target)
            || signature.variadic
            || signature.params.iter().any(|&ty| self.types.referred(ty).1.is_some())
            || lambda.ty.is_none_or(|node| self.program.node(node) != TypeNode::Auto)
            || signature.params.len() != lambda.params.len()
            || lambda.live != Live::WhenInstantiated
            || lambda.flags.has(Flags::VARIADIC)
            || !lambda.templates.is_empty()
            || lambda.constraint.is_some()
            || self.has_captures(function)
            || !self.program.list(lambda.params).all(plain)
        {
            return None;
        }
        Some(self.program.stmts[lambda.body?.0 as usize].1.start)
    }

    pub(in crate::model) fn callback_instance(&mut self, expr: ExprId) -> Option<(DeclId, DeclId, ArgsId)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        if args.len() != 1 || self.values[expr.0 as usize]?.ty != QTy::VOID {
            return None;
        }
        let called = self.values[callee.0 as usize]?;
        let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
        let set = self.types.set(set);
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        if !set.complete
            || one.templates != 1
            || self.types.signature(one.signature).result != QTy::VOID
            || self.program.scope_of(self.program.decl(id).scope).kind != ScopeKind::Class
        {
            return None;
        }
        let arg = self.program.list::<ExprId>(args).next()?;
        let ty = match self.program.expr_kind(arg) {
            ExprKind::Lambda(lambda) => self.types.id(TyKind::Closure(lambda)).plain(),
            ExprKind::Name { .. } => self.values[arg.0 as usize]?.ty,
            _ => return None,
        };
        let TyKind::Closure(lambda) = self.types.kind(ty.id) else { return None };
        let bound = self.types.arguments(&[ty]);
        self.callback_demanded(id, bound).then_some((id, lambda, bound))
    }

    pub(in crate::model) fn invoked_with_number(&mut self, lambda: DeclId, number: Number) -> bool {
        let ty = self.types.id(TyKind::Number(number)).plain();
        let bound = self.types.arguments(&[ty]);
        self.instances.known.contains(&(lambda, bound))
    }

    pub(in crate::model) fn callback_demanded(&mut self, method: DeclId, args: ArgsId) -> bool {
        self.instances.known.contains(&(method, args)) && self.is_head_certain(method)
    }

    fn direct_instance(&mut self, expr: ExprId) -> Option<(DeclId, ArgsId)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let [part] = self.program.path(path) else { return None };
        let called = self.values[callee.0 as usize]?;
        let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
        let set = self.types.set(set);
        let &[one] = &set.list[..] else { return None };
        let id = one.decl?;
        let decl = self.program.decl(id);
        if !set.complete
            || one.templates == 0
            || one.on_object
            || path.global
            || part.args.is_some()
            || decl.kind != DeclKind::Function
            || decl.scope != Program::FILE
            || decl.at >= part.at
            || decl.constraint.is_some()
            || decl.params.len() != args.len()
            || decl.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
            || !self.program.scope_of(decl.scope).named(decl.name).eq([id])
            || self.program.reaches(scope, |scope| self.program.scope_of(scope).unsure)
            || !self.is_head_certain(id)
        {
            return None;
        }
        let values =
            self.program.list::<ExprId>(args).map(|arg| self.values[arg.0 as usize]).collect::<Option<Vec<_>>>()?;
        if values
            .iter()
            .any(|arg| self.is_open(arg.ty) || !matches!(arg.shape, super::Shape::Literal | super::Shape::Name))
        {
            return None;
        }
        let bound = self.deduced_arguments(&one, &[], &values).yes()?;
        let instance = (id, self.types.arguments(&bound));
        self.instances.known.contains(&instance).then_some(instance)
    }

    fn binding_instance(&mut self, expr: ExprId, direct: Option<(DeclId, ArgsId)>) -> Option<(DeclId, ArgsId)> {
        use crate::model::syntax::{Constant, Literal};
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        let arg = p.list::<ExprId>(args).next()?;
        let ExprKind::Literal(Literal::Number(n, Some(Constant::Int(_)))) = p.expr_kind(arg) else { return None };
        if args.len() != 1
            || n == Number::Bool
            || n.is_float()
            || path.global
            || part.args.is_some()
            || p.reaches(scope, |id| {
                let block = p.scope_of(id);
                block.unsure || !block.opened.is_empty() || block.named(Symbol::STD).next().is_some()
            })
        {
            return None;
        }
        if let Some((id, bound)) = direct {
            let function = p.decl(id);
            return (function.templates.len() == 1
                && self.types.args(bound)[..] == [QTy::number(n)]
                && !self.library.has_function_somewhere(p.tokens.names.text(function.name))
                && self.selected_function(callee, &[self.values[arg.0 as usize]?]) == Some(id))
            .then_some((id, bound));
        }
        let Found::Decl(var) = p.found(callee, &self.library) else { return None };
        let local = p.decl(var);
        let Init::Value(init) = local.init else { return None };
        let ExprKind::Lambda(id) = p.expr_kind(init) else { return None };
        let lambda = p.decl(id);
        let param = p.decl(p.list(lambda.params).next()?);
        if local.scope != scope
            || local.at >= part.at
            || local.kind != DeclKind::Variable
            || local.live != Live::Always
            || self.inactive_locals.contains(&var)
            || !p.scope_of(scope).named(local.name).eq([var])
            || p.node(local.ty?) != TypeNode::Auto
            || lambda.live != Live::WhenInstantiated
            || self.has_captures(id)
            || !lambda.templates.is_empty()
            || lambda.constraint.is_some()
            || lambda.params.len() != 1
            || param.init != Init::None
            || param.flags.has(Flags::PACK)
            || p.node(param.ty?) != TypeNode::Auto
            || self.types.kind(self.values[callee.0 as usize]?.ty.id) != TyKind::Closure(id)
        {
            return None;
        }
        let instance = (id, self.types.arguments(&[QTy::number(n)]));
        self.instances.known.contains(&instance).then_some(instance)
    }

    pub(in crate::model) fn selected_size_call(&self, id: DeclId, callee: ExprId, args: ArgsId) -> bool {
        let Some(value) = self.values[callee.0 as usize] else { return false };
        let TyKind::Functions(set) = self.types.kind(value.ty.id) else { return false };
        let set = self.types.set(set);
        set.complete
            && matches!(&*set.list, [one] if one.decl == Some(id) && one.templates == 1 && !one.on_object)
            && self.instances.known.contains(&(id, args))
    }

    fn direct_size_call(&mut self, expr: ExprId) -> Option<(DeclId, ArgsId)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        if !args.is_empty() || self.is_open(self.values[expr.0 as usize]?.ty) {
            return None;
        }
        let called = self.values[callee.0 as usize]?;
        let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
        let set = self.types.set(set);
        let &[one] = &set.list[..] else { return None };
        let id = one.decl?;
        let decl = *self.program.decl(id);
        if !set.complete
            || decl.kind != DeclKind::Function
            || decl.at >= self.start(callee)
            || decl.constraint.is_some()
            || !decl.params.is_empty()
            || decl.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED).with(Flags::STATIC))
            || !self.program.scope_of(decl.scope).named(decl.name).eq([id])
            || !self.is_head_certain(id)
        {
            return None;
        }
        let bound = match self.program.expr_kind(callee) {
            ExprKind::Name { path, .. } if decl.scope == Program::FILE && decl.templates.len() == 1 => {
                let [part] = self.program.path(path) else { return None };
                let args = part.args.filter(|args| args.len() == 1)?;
                let node = self.program.list(args).next()?;
                let TypeNode::Named { path, .. } = self.program.node(node) else { return None };
                let [name] = self.program.path(path) else { return None };
                let number = Number::named(self.program.tokens.names.text(name.name))?;
                self.types.arguments(&[QTy::number(number)])
            }
            ExprKind::Member { base, arrow: false, .. } if one.on_object && decl.templates.is_empty() => {
                let Found::Decl(local) = self.program.found(base, &self.library) else { return None };
                let local = self.program.decl(local);
                let object = self.objects.get(&callee)?;
                let TyKind::Class(Owner::Script(class), args) = self.types.kind(object.ty.id) else { return None };
                let owner = self.program.decl(class);
                if local.kind != DeclKind::Variable
                    || local.init != Init::None
                    || self.program.scope_of(local.scope).kind != ScopeKind::Block
                    || owner.inner != Some(decl.scope)
                    || owner.scope != Program::FILE
                    || owner.templates.is_empty()
                    || self.program.is_specialised(class)
                {
                    return None;
                }
                args
            }
            _ => return None,
        };
        self.instances.known.contains(&(id, bound)).then_some((id, bound))
    }

    fn instance_objects(&mut self, id: DeclId, args: ArgsId, sites: &mut HashSet<u32>) {
        let Some(body) = self.program.decl(id).body else { return };
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return };
        for k in list.start..list.end {
            match self.program.stmt_kind(self.program.lists[k as usize].into()) {
                StmtKind::Local(locals) => {
                    for n in locals.start..locals.end {
                        let local = *self.program.decl(DeclId(self.program.lists[n as usize]));
                        sites.extend(self.specialized_object(local, args));
                    }
                }
                StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                _ => {}
            }
        }
    }

    fn specialized_object(&mut self, local: Decl, args: ArgsId) -> Option<u32> {
        if local.kind != DeclKind::Variable
            || local.flags.has(Flags::EXTERN)
            || local.init != Init::None
            || self.program.scope_of(local.scope).kind != ScopeKind::Block
            || self.program.scope_of(local.scope).unsure
        {
            return None;
        }
        let TypeNode::Named { path, scope } = self.program.node(local.ty?) else { return None };
        let [part] = self.program.path(path) else { return None };
        let written = part.args?;
        let Found::Decl(primary) = self.program.find_path(path, scope, &self.library) else { return None };
        let decl = self.program.decl(primary);
        if decl.kind != DeclKind::Class
            || !self.program.is_specialised(primary)
            || decl.templates.len() != written.len()
            || self.program.list::<DeclId>(decl.templates).any(|id| {
                let param = self.program.decl(id);
                param.kind != DeclKind::TypeParameter || param.flags.has(Flags::PACK) || param.constraint.is_some()
            })
            || decl.constraint.is_some()
        {
            return None;
        }
        let nodes: Vec<_> = self.program.list(written).collect();
        let actual = self.types.args(args).clone();
        let mut types = Vec::new();
        let mut dependent = false;
        for node in nodes {
            let TypeNode::Named { path, .. } = self.program.node(node) else { return None };
            if !matches!(self.program.path(path), [name] if name.args.is_none()) {
                return None;
            }
            let ty = self.resolve(node);
            dependent |= self.types.is_generic(ty);
            types.push(self.types.substitute(ty, &actual));
        }
        if !dependent {
            return None;
        }
        let ty = self.specialised_class(primary, &types, 0);
        let TyKind::Class(Owner::Script(owner), _) = self.types.kind(ty.id) else { return None };
        let class = self.program.decl(owner);
        (class.flags.has(Flags::SPECIALIZED)
            && class.templates.is_empty()
            && class.inner.is_some()
            && class.at < local.at)
            .then_some(class.at)
    }
}

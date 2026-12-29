use super::{
    ArgsId, Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, HashSet, Init, Known, Live, Op, Owner,
    ScopeKind, TyKind, TypeNode, Typer,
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
                end >= 3 && tokens.is(end - 3, Op::OpenBracket) && tokens.is(end - 2, Op::CloseBracket)
            });
        let generic = |decl: &Decl| decl.kind == DeclKind::Lambda && decl.live == Live::WhenInstantiated;
        if self.program.extent != Extent::Whole
            || !specialized && !sizes && !self.program.decls.iter().any(generic)
            || self.program.scope_of(Program::FILE).unsure
            || !self.has_main()
            || !self.program.stuck.is_empty()
            || !self.program.unread.is_empty()
        {
            return;
        }
        let mut sites = HashSet::default();
        let mut seen = HashSet::default();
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
                    StmtKind::Expr(expr) if specialized || sizes => {
                        let Some(instance) = self.direct_instance(expr) else { continue };
                        if seen.insert(instance) && specialized {
                            let (function, args) = instance;
                            self.instance_objects(function, args, &mut sites);
                        }
                    }
                    StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque => break,
                    _ => {}
                }
            }
        }
        self.instances.demanded = sites;
        if sizes {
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

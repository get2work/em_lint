use super::{
    Access, Call, Candidate, Choice, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Live, Number, Op,
    Overloads, Owner, Place, Program, QTy, Start, TyKind, TypeNode, TypeNodeId, Typer, Value,
};
use crate::model::syntax::StmtKind;
use crate::model::typer::Known;

impl Typer {
    pub(super) fn indirect_argument(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<Choice> {
        let [candidate] = set.list[..] else { return None };
        let called = call.object?;
        if !matches!(self.types.kind(called.ty.id), TyKind::Closure(_) | TyKind::Delegate(_))
            || !set.complete
            || candidate.templates != 0
            || !call.explicit.is_empty()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.program.extent != Extent::Whole
            || !self.has_main()
            || !self.program.unread.is_empty()
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        match self.program.expr_kind(callee) {
            ExprKind::Lambda(_) => {}
            ExprKind::Call { callee: factory, args } if args.is_empty() => {
                let id = self.single_function(factory)?;
                if self.types.signature(id).result.id != called.ty.id {
                    return None;
                }
            }
            ExprKind::Name { .. } if self.is_local_name(callee) => {
                let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
                let decl = self.program.decl(id);
                if decl.flags.has(Flags::STATIC) || decl.flags.has(Flags::EXTERN) {
                    return None;
                }
            }
            _ => return None,
        }
        let sig = self.types.signature(candidate.signature).clone();
        if !self.fixed_signature(candidate.signature)
            || sig.params.len() != call.args.len()
            || call
                .args
                .iter()
                .any(|arg| self.is_open(arg.ty) || arg.expr.is_some_and(|id| self.several_results(id).is_some()))
        {
            return None;
        }
        for (index, (&to, arg)) in sig.params.iter().zip(call.args).enumerate() {
            let target = self.types.referred(to).0.without_const();
            if target.id != arg.ty.id
                && self.needs_specialization(target, arg)
                && self.only_conversion_site(callee, arg)
            {
                return Some(Choice::Argument { candidate, index: index as u16, to });
            }
        }
        None
    }

    fn indirect_owner_parameter(&self, callee: ExprId, candidate: Candidate) -> Option<TypeNodeId> {
        let p = &self.program;
        let called = self.values[callee.0 as usize]?;
        let kind = self.types.kind(called.ty.id);
        let target = match p.expr_kind(callee) {
            ExprKind::Lambda(id) if kind == TyKind::Closure(id) => id,
            ExprKind::Construct { ty, args, braces: false } if args.is_empty() => {
                self.owner_operator(called.ty, ty, candidate)?
            }
            ExprKind::Name { scope, .. } => {
                let Found::Decl(id) = p.found(callee, &self.library) else { return None };
                let decl = p.decl(id);
                if decl.kind == DeclKind::Parameter {
                    let TyKind::Delegate(delegate) = kind else { return None };
                    if decl.flags != Flags::default()
                        || decl.init != Start::None
                        || decl.live != Live::Always
                        || p.scope_of(scope).parent != Some(decl.scope)
                        || self.written_record(decl.ty?)? != delegate
                    {
                        return None;
                    }
                    delegate
                } else {
                    let local = self.direct_owner_local(callee)?;
                    let written = local.ty?;
                    match (kind, local.init) {
                        (TyKind::Closure(lambda), Start::Value(init))
                            if p.node(written) == TypeNode::Auto && p.expr_kind(init) == ExprKind::Lambda(lambda) =>
                        {
                            lambda
                        }
                        (TyKind::Delegate(delegate), Start::Value(init))
                            if self.written_record(written)? == delegate
                                && self.single_function(init)? == candidate.signature =>
                        {
                            delegate
                        }
                        (TyKind::Class(..), Start::None) => self.owner_operator(called.ty, written, candidate)?,
                        (TyKind::Pointer(_) | TyKind::Function(_) | TyKind::Functions(_), Start::Value(init)) => {
                            let Found::Functions(ids) = p.found(init, &self.library) else { return None };
                            let [function] = ids[..] else { return None };
                            let f = p.decl(function);
                            if f.scope != Program::FILE
                                || f.at >= local.at
                                || f.kind != DeclKind::Function
                                || !p.scope_of(f.scope).named(f.name).eq([function])
                                || self.single_function(init)? != candidate.signature
                            {
                                return None;
                            }
                            match p.node(written) {
                                TypeNode::Auto => function,
                                TypeNode::Pointer(of) => {
                                    let TypeNode::Function { params, variadic: false, .. } = p.node(of) else {
                                        return None;
                                    };
                                    return p.list(params).next();
                                }
                                _ => return None,
                            }
                        }
                        _ => return None,
                    }
                }
            }
            _ => return None,
        };
        let decl = p.decl(target);
        if decl.params.len() != 1
            || !decl.templates.is_empty()
            || decl.arguments.is_some()
            || decl.constraint.is_some()
            || decl.live != Live::Always
            || decl.flags.has(Flags::STATIC.with(Flags::FRIEND).with(Flags::DELETED))
            || decl.kind == DeclKind::Delegate && decl.scope != Program::FILE
        {
            return None;
        }
        let param = p.decl(p.list(decl.params).next()?);
        (param.flags == Flags::default() && param.init == Start::None).then_some(param.ty?)
    }

    fn owner_operator(&self, ty: QTy, written: TypeNodeId, candidate: Candidate) -> Option<DeclId> {
        let p = &self.program;
        let id = candidate.decl?;
        let method = p.decl(id);
        let class = self.written_record(written)?;
        (candidate.on_object
            && method.kind == DeclKind::Operator(Op::Call)
            && method.access == Access::Public
            && method.flags == Flags::default()
            && method.body.is_some()
            && self.forwarding_record(ty)? == method.scope
            && p.decl(class).inner == Some(method.scope))
        .then_some(id)
    }

    pub(super) fn indirect_owner(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        candidate: Candidate,
    ) -> Option<QTy> {
        let [arg] = call.args else { return None };
        if !set.complete
            || set.list[..] != [candidate]
            || candidate.library.is_some()
            || candidate.templates != 0
            || !call.explicit.is_empty()
            || !self.context.in_body_prefix
            || self.asked != 0
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
            || !self.in_plain_function()
            || self.is_constrained(&candidate)
            || !self.fixed_signature(candidate.signature)
        {
            return None;
        }
        let sig = self.types.signature(candidate.signature);
        let [to] = sig.params[..] else { return None };
        if sig.required != 1 || to == arg.ty {
            return None;
        }
        if self.is_of(to, "std::variant") || self.is_of(to, "std::optional") {
            let p = &self.program;
            let ExprKind::Name { scope, .. } = p.expr_kind(callee) else { return None };
            let StmtKind::Expr(expr) = self.forwarding_statement(callee, scope)? else { return None };
            let local = self.direct_owner_local(callee)?;
            let ty = self.indirect_owner_parameter(callee, candidate)?;
            if !matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee) {
                return None;
            }
            let target = match local.init {
                Start::Value(init) if p.node(local.ty?) == TypeNode::Auto => match p.expr_kind(init) {
                    ExprKind::Lambda(lambda) if self.is_of(to, "std::optional") => lambda,
                    ExprKind::Name { .. } if self.is_of(to, "std::variant") => {
                        let Found::Functions(ids) = p.found(init, &self.library) else { return None };
                        let [id] = ids[..] else { return None };
                        if self.name_count(p.decl(id).name) != 2 {
                            return None;
                        }
                        id
                    }
                    _ => return None,
                },
                Start::None if self.is_of(to, "std::variant") => {
                    let class = self.written_record(local.ty?)?;
                    if !self.isolated_record(class, 2) {
                        return None;
                    }
                    candidate.decl?
                }
                _ => return None,
            };
            let param = p.decl(p.list(p.decl(target).params).next()?);
            if param.ty != Some(ty) || self.name_count(param.name) != 1 {
                return None;
            }
            self.unsupplied_slot(arg, to, ty)?;
            let at = self.start(arg.expr?);
            self.conversion_sites.insert(at);
            self.statement_sites.insert((at, "call-type"), self.start(expr));
            return Some(to);
        }
        if arg.place != Place::Temporary || self.owned_class(arg.ty).is_none() || self.owned_class(to).is_none() {
            return None;
        }
        let p = &self.program;
        let ExprKind::Call { callee: make, args } = p.expr_kind(arg.expr?) else { return None };
        let ExprKind::Name { scope, .. } = p.expr_kind(make) else { return None };
        let StmtKind::Expr(expr) = self.forwarding_statement(callee, scope)? else { return None };
        if !args.is_empty()
            || !matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee)
            || !self.written_owner(self.indirect_owner_parameter(callee, candidate)?, to)
            || !self.needs_specialization(to, arg)
        {
            return None;
        }
        self.missing_owner_instance(call.args, std::iter::once(to), true)?;
        Some(to)
    }

    pub(in crate::model::typer) fn needs_specialization(&mut self, target: QTy, arg: &Value) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(target.id) else { return false };
        let source = self.types.kind(arg.ty.id);
        match self.library.type_name(k) {
            "std::variant" => self.types.args(args).iter().any(|ty| ty.id == arg.ty.id),
            "std::any" => matches!(source, TyKind::Number(_)),
            "std::pair" => matches!(source, TyKind::Class(Owner::Library(other), _) if other == k),
            "std::unique_ptr" | "std::shared_ptr" | "std::weak_ptr" => {
                let [of] = self.types.args(args)[..] else { return false };
                if !self.is_script_class(of) {
                    return false;
                }
                if let TyKind::Pointer(own) = source {
                    return of.id != own.id
                        && self.is_script_class(own)
                        && arg
                            .expr
                            .is_some_and(|id| matches!(self.program.expr_kind(id), ExprKind::New { size: None, .. }));
                }
                let TyKind::Class(Owner::Library(owner), parts) = source else { return false };
                let [own] = self.types.args(parts)[..] else { return false };
                if !self.is_script_class(own) {
                    return false;
                }
                let set = self.constructors(target);
                set.complete
                    && set.list.iter().any(|one| {
                        let sig = self.types.signature(one.signature);
                        let [param] = sig.params[..] else { return false };
                        let kind = self.types.kind(self.types.referred(param).0.id);
                        one.templates > 0
                            && !one.explicit
                            && matches!(kind, TyKind::Class(Owner::Library(id), _) if id == owner)
                    })
            }
            _ => false,
        }
    }

    // An ordinary call or initializer, even a later one, can instantiate the missing converting constructor.
    fn only_conversion_site(&self, callee: ExprId, arg: &Value) -> bool {
        let Some(expr) = arg.expr else { return false };
        let source = self.program.expr_span(expr);
        let known = |id: ExprId| self.values.get(id.0 as usize).copied().flatten();
        let scalar = |id| known(id).is_some_and(|v| self.number_of(v.ty).is_some());
        let (before, after) = self.program.exprs.split_at(callee.0 as usize);
        for &(kind, span) in before.iter().rev().chain(after) {
            match kind {
                ExprKind::Call { callee: other, args } if other != callee && !args.is_empty() => {
                    if span != source {
                        return false;
                    }
                }
                ExprKind::Construct { .. } | ExprKind::New { .. } if span == source => {}
                ExprKind::New { args, .. } if args.is_none_or(|args| args.is_empty()) => {}
                ExprKind::Assign { target, .. } if scalar(target) => {}
                ExprKind::Construct { .. }
                | ExprKind::MemberInit { .. }
                | ExprKind::New { .. }
                | ExprKind::Binary { .. }
                | ExprKind::Cast { .. }
                | ExprKind::Assign { .. }
                | ExprKind::Opaque => return false,
                _ => {}
            }
        }
        let direct = |ty| match self.program.node(ty) {
            TypeNode::Auto => true,
            TypeNode::Named { path, .. } => matches!(self.program.path(path), [part] if {
                let name = self.program.tokens.names.text(part.name);
                name == "void" || Number::named(name).is_some()
            }),
            _ => false,
        };
        for (i, decl) in self.program.decls.iter().enumerate() {
            if self.number_of(arg.ty).is_some() && decl.body.is_some() && decl.ty.is_some_and(|ty| !direct(ty)) {
                return false;
            }
            let value = match decl.init {
                Start::None => continue,
                Start::Value(id) => id,
                _ => return false,
            };
            if matches!(self.program.expr_kind(value), ExprKind::Lambda(_)) || self.single_function(value).is_some() {
                continue;
            }
            let same = matches!((self.declared.get(i), known(value)),
                (Some(Known::Yes(to)), Some(from)) if !self.is_open(*to) && to.id == from.ty.id);
            if !decl.ty.is_some_and(direct) && !same {
                return false;
            }
        }
        self.program.stmts.iter().all(|&(stmt, _)| {
            let StmtKind::Return(Some(id)) = stmt else { return true };
            matches!(self.program.expr_kind(id), ExprKind::Literal(_))
                || self.single_function(id).is_some()
                || scalar(id)
        })
    }
}

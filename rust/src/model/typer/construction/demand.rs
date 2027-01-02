use super::{
    Access, Callee, Candidate, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Literal, Live, Op, Overloads,
    Place, Problem, Program, QTy, ScopeId, Shape, StmtKind, Symbol, TyKind, TypeNode, Typer, Value, Written,
};
use crate::model::typer::{Call, Known};
use crate::model::types::ArgsId;

impl Typer {
    fn owner_scope(&self, scope: ScopeId) -> bool {
        let p = &self.program;
        p.extent == Extent::Whole
            && p.unread.is_empty()
            && p.stuck.is_empty()
            && !self.instances.querying
            && self.instances.active_default.is_none()
            && self.instances.element.is_none()
            && self.asked == 0
            && self.context.live == Live::Always
            && !self.context.behind_return
            && !self.context.after_exit
            && self.context.lambda.is_none()
            && p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| {
                let entry = p.decl(id);
                entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
            })
            && !p.reaches(scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            })
    }

    pub(in crate::model::typer) fn selected_owner_pointer(
        &mut self,
        set: &Overloads,
        call: Call,
        bound: ArgsId,
        id: DeclId,
    ) -> bool {
        let ([arg], [pointer], [only]) = (call.args, &self.types.args(bound)[..], &set.list[..]) else { return false };
        let TyKind::Pointer(of) = self.types.kind(pointer.id) else { return false };
        let Some(signature) = arg.expr.and_then(|expr| self.single_function(expr)) else { return false };
        if call.object.is_some()
            || !call.explicit.is_empty()
            || !self.in_plain_function()
            || self.types.kind(of.id) != TyKind::Function(signature)
            || self.is_constrained(only)
            || !self.context.in_body_prefix
            || self.context.after_exit
            || self.asked != 0
        {
            return false;
        }
        // Deduction decays a single named function before binding the template parameter.
        let args = [Value::temporary(*pointer, Shape::Name)];
        self.rank_call(set, Call { args: &args, ..call }, None).1 == Some(id)
    }

    pub(in crate::model::typer) fn owner_call(
        &mut self,
        expr: ExprId,
        id: DeclId,
        bound: ArgsId,
        candidate: &Candidate,
        call: Call,
    ) -> Option<()> {
        if !self.context.in_body_prefix
            || !self.in_plain_function()
            || !call.explicit.is_empty()
            || self.types.args(bound).len() != 1
        {
            return None;
        }
        let p = &self.program;
        let f = p.decl(id);
        let ExprKind::Call { callee, .. } = p.expr_kind(expr) else { return None };
        let caller = p.decl(self.context.function?);
        if f.kind != DeclKind::Function
            || f.flags != Flags::default()
            || f.constraint.is_some()
            || f.arguments.is_some()
            || f.at >= self.start(expr)
            || self.types.signature(candidate.signature).result != QTy::VOID
            || self.direct_statement(caller.body?, self.start(expr)) != Some(StmtKind::Expr(expr))
            || caller.constraint.is_some()
            || caller.flags.has(Flags::FRIEND)
        {
            return None;
        }
        let ty = self.types.args(bound)[0];
        match (p.expr_kind(callee), call.object, call.args) {
            (ExprKind::Name { scope, .. }, None, [arg]) if f.scope == Program::FILE => {
                let template = p.list(f.templates).next()?;
                let param = p.decl(p.list(f.params).next()?);
                let TypeNode::Named { path, .. } = p.node(param.ty?) else { return None };
                if f.templates.len() != 1
                    || f.params.len() != 1
                    || p.decl(template).kind != DeclKind::TypeParameter
                    || !matches!(p.path(path), [part] if part.name == p.decl(template).name && part.args.is_none())
                    || !self.checked_call(callee)
                    || !self.owner_scope(scope)
                    || !matches!(p.found(callee,&self.library), Found::Functions(ids) if ids[..] == [id])
                    || p.may_find_by_argument(f.name, None)
                    || p.tokens.names.text(f.name).starts_with('_')
                {
                    return None;
                }
                if self.number_of(ty).is_none() || ty != arg.ty || arg.shape != Shape::Literal {
                    let arg = arg.expr?;
                    let ExprKind::Name { .. } = p.expr_kind(arg) else { return None };
                    if self.name_count(f.name) != 2 || !self.checked_call(arg) {
                        return None;
                    }
                    match self.types.kind(ty.id) {
                        TyKind::Pointer(of)
                            if self.types.kind(of.id) == TyKind::Function(self.single_function(arg)?) => {}
                        TyKind::Delegate(_)
                            if self.values[arg.0 as usize]?.ty == ty && self.direct_owner_local(arg).is_some() => {}
                        _ => return None,
                    }
                }
            }
            (ExprKind::Member { base, path, arrow: false }, Some(object), []) if candidate.on_object => {
                let class = self.numeric_record(object.ty)?;
                let Found::Decl(receiver) = p.found(base, &self.library) else { return None };
                let local = p.decl(receiver);
                let StmtKind::Local(locals) = self.direct_statement(caller.body?, local.at)? else { return None };
                let TypeNode::Named { path: written, .. } = p.node(local.ty?) else { return None };
                if !p.list::<DeclId>(locals).eq([receiver])
                    || self.inactive_locals.contains(&receiver)
                    || local.kind != DeclKind::Variable
                    || local.flags != Flags::default()
                    || local.live != Live::Always
                    || local.at >= self.start(expr)
                    || self.declared[receiver.0 as usize] != Known::Yes(object.ty)
                    || !self.owner_scope(local.scope)
                    || local.init != Written::None
                    || !self.checked_call(base)
                    || !matches!(p.path(written), [part] if part.name == p.decl(class).name && part.args.is_some())
                    || !matches!(p.path(path), [part] if part.name == f.name && part.args.is_none())
                    || p.decl(class).inner != Some(f.scope)
                    || f.access != Access::Public
                    || !f.params.is_empty()
                    || !f.templates.is_empty()
                {
                    return None;
                }
            }
            _ => return None,
        }
        if (f.scope != Program::FILE || !self.has_library_function(f.name)) && self.is_head_certain(id) {
            self.instances.owner_calls.insert((id, bound), expr);
        }
        Some(())
    }

    pub(in crate::model::typer) fn demanded_owner(&mut self, stmt: StmtKind) -> Option<(u32, Problem)> {
        if self.context.after_exit || self.context.behind_return || self.context.lambda.is_some() {
            return None;
        }
        if let Some(args) = self.context.arguments {
            let function = self.context.function?;
            let &site = self.instances.owner_calls.get(&(function, args))?;
            let issue = match stmt {
                StmtKind::Local(locals) if locals.len() == 1 => {
                    let id = self.program.list(locals).next()?;
                    self.owner_initializer(id)
                }
                StmtKind::Expr(expr) => self.instance_sink(expr, site),
                _ => None,
            }?;
            return Some(self.statement_issue(issue, issue.0));
        }
        if !self.in_plain_function() {
            return None;
        }
        let p = &self.program;
        match stmt {
            StmtKind::Local(locals) if locals.len() == 1 => {
                let id: DeclId = p.list(locals).next()?;
                let local = p.decl(id);
                if local.init != Written::None || local.flags != Flags::default() || local.live != Live::Always {
                    return None;
                }
                let Known::Yes(ty) = self.declared[id.0 as usize] else { return None };
                let class = self.concrete_record(ty)?;
                let owner = p.decl(class);
                let field = p.scope_of(owner.inner?).decls().next()?;
                let member = p.decl(field);
                if member.kind != DeclKind::Field
                    || member.init == Written::None
                    || self.name_count(owner.name) != 2
                    || self.name_count(local.name) != 1
                        && !matches!(member.init, Written::Value(expr) if matches!(p.expr_kind(expr),ExprKind::Call {..}))
                    || self.written_record(local.ty?)? != class
                    || !self.checked_caller(local.scope, local.at)
                    || self.inactive_locals.contains(&id)
                {
                    return None;
                }
                let site = owner.at;
                let issue = self.owner_initializer(field)?;
                Some(self.statement_issue(issue, site))
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
                if !args.is_empty() || self.values[expr.0 as usize]?.ty != QTy::VOID {
                    return None;
                }
                let TyKind::Closure(id) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
                let lambda = p.decl(id);
                let local = self.direct_owner_local(callee)?;
                let Written::Value(init) = local.init else { return None };
                let StmtKind::Block(list) = p.stmt_kind(lambda.body?) else { return None };
                if p.node(local.ty?) != TypeNode::Auto
                    || p.expr_kind(init) != ExprKind::Lambda(id)
                    || self.has_captures(id)
                    || !lambda.params.is_empty()
                    || lambda.live != Live::Always
                    || lambda.flags != Flags::default()
                    || lambda.constraint.is_some()
                    || !lambda.templates.is_empty()
                    || !self.checked_call(callee)
                {
                    return None;
                }
                let site = lambda.at;
                for k in list.start..list.end {
                    let stmt = self.program.lists[k as usize].into();
                    let StmtKind::Local(locals) = self.program.stmt_kind(stmt) else { break };
                    if locals.len() == 1 {
                        let local = self.program.list(locals).next()?;
                        if let Some(issue) = self.owner_initializer(local) {
                            return Some(self.statement_issue(issue, site));
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    pub(in crate::model::typer) fn stored_alternatives(&mut self, id: DeclId) -> Option<(u32, Problem)> {
        let local = self.program.decl(id);
        let Known::Yes(to) = self.declared[id.0 as usize] else { return None };
        if !self.variant_vector(to) || local.live != Live::Always {
            return None;
        }
        let site = match local.kind {
            DeclKind::Variable if local.scope == Program::FILE => local.at,
            DeclKind::Field => {
                let owner = self.program.decl(self.context.class?);
                if self.name_count(owner.name) != 1 {
                    return None;
                }
                owner.at
            }
            _ => return None,
        };
        let issue = self.owner_initializer(id)?;
        Some(self.statement_issue(issue, site))
    }

    fn owner_initializer(&mut self, id: DeclId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let local = *p.decl(id);
        let Written::Value(expr) = local.init else { return None };
        if !matches!(p.expr_kind(expr), ExprKind::Braces { .. } | ExprKind::Call { .. })
            || local.flags != Flags::default()
            || !local.templates.is_empty()
            || self.inactive_locals.contains(&id)
            || !self.owner_scope(local.scope)
            || !p.scope_of(local.scope).named(local.name).eq([id])
            || self.name_count(local.name) != 1
        {
            return None;
        }
        if local.kind == DeclKind::Field {
            let class = p.scope_of(local.scope).owner?;
            let owner = p.decl(class);
            let open = p.tokens.at_offset(owner.at) + 1;
            if owner.scope != Program::FILE
                || owner.live != Live::Always
                || !owner.templates.is_empty()
                || owner.arguments.is_some()
                || owner.constraint.is_some()
                || !p.bases_of(class).is_empty()
                || owner.flags.has(Flags::INCOMPLETE.with(Flags::UNION).with(Flags::INTERFACE))
                || !p.tokens.is(open, Op::OpenBrace)
                || !p.tokens.is(p.tokens.partner(open)? + 1, Op::Semicolon)
                || !p.scope_of(local.scope).decls().eq([id])
            {
                return None;
            }
        } else if local.kind != DeclKind::Variable {
            return None;
        }
        if let ExprKind::Call { callee, args } = p.expr_kind(expr) {
            let value = self.values[expr.0 as usize]?;
            let &(name, made) = self.instances.text_sites.get(&(expr, self.context.arguments))?;
            let arg = p.list::<ExprId>(args).next()?;
            if args.len() != 1
                || !matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Text { wide: false, .. }))
                || self.owned_class(value.ty)? != made
                || self.factory_type(callee)?.0 != self.concrete_record(made)?
                || !(p.node(local.ty?) == TypeNode::Auto && local.kind == DeclKind::Variable
                    || self.declared[id.0 as usize] == Known::Yes(value.ty) && self.written_owner(local.ty?, value.ty))
            {
                return None;
            }
            return self.text_forwarding_problem(expr, name, made, &[self.values[arg.0 as usize]?]);
        }
        let ExprKind::Braces { items, designated: false } = p.expr_kind(expr) else { return None };
        let Known::Yes(to) = self.declared[id.0 as usize] else { return None };
        let variant = self.variant_vector(to);
        if !(variant || self.shared_vector(to)) || to.constant || self.is_open(to) || !(1..=2).contains(&items.len()) {
            return None;
        }
        let written = self.written_container(local.ty?, "std::vector")?;
        let item = p.list(written).next()?;
        let next = p.tokens.at_offset(p.expr_span(expr).end);
        if written.len() != 1
            || !p.tokens.is(next, Op::Semicolon)
            || !p.tokens.is(p.tokens.at_offset(local.at).checked_sub(1)?, Op::Greater)
        {
            return None;
        }
        let args = p.list::<ExprId>(items).map(|arg| self.values[arg.0 as usize]).collect::<Option<Vec<_>>>()?;
        let set = self.constructors(to);
        let (element, false) = self.list_element(to)? else { return None };
        if !set.complete || element.constant || args.iter().any(|v| v.place != Place::Temporary || v.ty == element) {
            return None;
        }
        if variant {
            self.alternative_entries(to, element, item, &local, &args, &set)?;
        } else {
            if !self.written_owner(item, element) || !args.iter().all(|arg| arg.shape == Shape::Call) {
                return None;
            }
            self.owner_conversions(&args, std::iter::repeat(element), true, Self::factory_owner)?;
        }
        Some((
            self.start(expr),
            Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: args.len() as u16 },
        ))
    }

    fn instance_sink(&mut self, expr: ExprId, site: ExprId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { scope, path } = p.expr_kind(callee) else { return None };
        let Found::Decl(id) = p.found(callee, &self.library) else { return None };
        let sink = p.decl(id);
        let called = self.values[callee.0 as usize]?;
        let arg = p.list::<ExprId>(args).next()?;
        let value = self.values[arg.0 as usize]?;
        if args.len() != 1
            || value.shape != Shape::Call
            || value.place != Place::Temporary
            || !self.is_of(value.ty, "std::unique_ptr")
            || !self.owner_scope(scope)
            || sink.flags != Flags::default()
            || sink.at >= self.start(callee)
            || self.name_count(sink.name) != 2
            || path.global
            || !matches!(p.path(path), [part] if part.name == sink.name && part.args.is_none())
        {
            return None;
        }
        let (target, signature) = match sink.kind {
            DeclKind::Variable => {
                let Written::Value(init) = sink.init else { return None };
                let ExprKind::Lambda(lambda) = p.expr_kind(init) else { return None };
                let body = p.decl(self.context.function?).body?;
                let StmtKind::Local(locals) = self.direct_statement(body, sink.at)? else { return None };
                if sink.scope != scope
                    || p.node(sink.ty?) != TypeNode::Auto
                    || self.has_captures(lambda)
                    || self.types.kind(called.ty.id) != TyKind::Closure(lambda)
                    || !p.list::<DeclId>(locals).eq([id])
                    || !self.bodies.contains_key(&lambda)
                    || self.inactive_locals.contains(&id)
                {
                    return None;
                }
                (lambda, self.signature(lambda).yes()?)
            }
            DeclKind::Parameter => {
                let f = p.decl(self.context.function?);
                let ExprKind::Call { args, .. } = p.expr_kind(site) else { return None };
                let input = p.list(args).next()?;
                if !p.list::<DeclId>(f.params).eq([id])
                    || sink.init != Written::None
                    || p.scope_of(scope).parent != Some(sink.scope)
                    || [called.ty] != self.types.args(self.context.arguments?)[..]
                {
                    return None;
                }
                match self.types.kind(called.ty.id) {
                    TyKind::Pointer(of) => {
                        let Found::Functions(ids) = p.found(input, &self.library) else { return None };
                        let [function] = ids[..] else { return None };
                        let function_decl = p.decl(function);
                        let sig = self.single_function(input)?;
                        if function_decl.scope != Program::FILE
                            || !p.scope_of(Program::FILE).named(function_decl.name).eq([function])
                            || function_decl.at >= self.start(input)
                            || self.types.kind(of.id) != TyKind::Function(sig)
                        {
                            return None;
                        }
                        (function, sig)
                    }
                    TyKind::Delegate(delegate) => {
                        let Found::Decl(var) = p.found(input, &self.library) else { return None };
                        let local = p.decl(var);
                        let Written::Value(init) = local.init else { return None };
                        if self.written_record(local.ty?)? != delegate {
                            return None;
                        }
                        (delegate, self.single_function(init)?)
                    }
                    _ => return None,
                }
            }
            _ => return None,
        };
        if self.signature(target).yes()? != signature {
            return None;
        }
        let target = self.program.decl(target);
        if target.flags != Flags::default()
            || target.params.len() != 1
            || !target.templates.is_empty()
            || target.constraint.is_some()
            || target.arguments.is_some()
        {
            return None;
        }
        let param = self.program.decl(self.program.list(target.params).next()?);
        let sig = self.types.signature(signature);
        let [to] = sig.params[..] else { return None };
        let (ty, param, name) = (param.ty?, param.name, self.program.decl(id).name);
        if sig.required != 1
            || sig.variadic
            || value.ty == to
            || !self.written_owner(ty, to)
            || !self.needs_specialization(to, &value)
        {
            return None;
        }
        self.owner_conversions(&[value], std::iter::once(to), true, Self::factory_owner)?;
        Some((
            self.start(arg),
            Problem::Argument {
                callee: Callee::Value(name),
                member: Symbol::NONE,
                index: 0,
                param,
                from: value.ty,
                to,
            },
        ))
    }
}

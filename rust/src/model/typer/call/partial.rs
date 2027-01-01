use super::{
    Binding, Callee, DeclKind, ExprId, ExprKind, Found, Init, LibraryName, Literal, Number, Op, Overloads, Owner,
    Problem, QTy, StmtKind, Symbol, TyKind, Typer, Value,
};

impl Typer {
    fn unopposed_statement(&self, callee: ExprId) -> Option<Symbol> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        if path.global
            || part.args.is_some()
            || !self.context.in_body_prefix
            || self.asked != 0
            || self.instances.querying
            || self.instances.element.is_some()
            || !p.stuck.is_empty()
            || p.reaches(scope, |id| p.scope_of(id).named(part.name).next().is_some())
            || p.may_find_by_argument(part.name, None)
        {
            return None;
        }
        let StmtKind::Expr(expr) = self.forwarding_statement(callee, scope)? else { return None };
        matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee).then_some(part.name)
    }

    pub(super) fn vector_endpoint(&self, arg: &Value, method: Symbol) -> Option<Value> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(arg.expr?) else { return None };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return None };
        let [part] = self.program.path(path) else { return None };
        let vector = self.values[base.0 as usize]?;
        let TyKind::Class(_, items) = self.types.kind(vector.ty.id) else { return None };
        (args.is_empty()
            && part.args.is_none()
            && part.name == method
            && self.is_open_name(base)
            && self.is_vector(vector.ty)
            && !vector.ty.constant
            && self.types.args(items)[..] == [self.element_of(arg)?.ty])
        .then_some(vector)
    }

    pub(super) fn associated_count(&self, callee: ExprId, set: &Overloads, args: &[Value]) -> Option<Problem> {
        let [one] = set.list[..] else { return None };
        let lib @ LibraryName::Function(k) = one.library? else { return None };
        let sig = self.types.signature(one.signature);
        let n = sig.params.len();
        if set.complete || one.templates == 0 || n == args.len() || sig.variadic || sig.required as usize != n {
            return None;
        }
        let name = self.library.function_name(k);
        let api = crate::api::function(name)?;
        let first = self.types.referred(*sig.params.first()?);
        if api.ranges != [(n, Some(n))]
            || self.types.kind(first.0.id) != TyKind::Parameter(0)
            || self.program.tokens.names.text(self.unopposed_statement(callee)?) != name.strip_prefix("std::")?
            || args.iter().any(|arg| self.is_open(arg.ty))
        {
            return None;
        }
        let standard = |ty| self.is_of(ty, "std::string") || self.number_of(ty).is_some();
        let sequence = |arg: &Value| {
            let Found::Decl(id) = self.program.found(arg.expr?, &self.library) else { return None };
            let decl = self.program.decl(id);
            if decl.kind != DeclKind::Parameter || self.program.scope_of(decl.scope).owner != self.context.function {
                return None;
            }
            let TyKind::Class(_, list) = self.types.kind(arg.ty.id) else { return None };
            (self.is_of(arg.ty, "std::string")
                || self.is_vector(arg.ty) && matches!(self.types.args(list)[..], [item] if standard(item)))
            .then_some(id)
        };
        let iterator = |arg: &Value, method| sequence(&self.vector_endpoint(arg, method)?);
        match (args, &sig.params[..]) {
            ([source, extra], [_]) if first.1 == Some(Binding::Lvalue) && self.integer_literal(extra.expr?) => {
                sequence(source)?;
            }
            ([source], [a, b, ..]) if a == b || first.1 == Some(Binding::Lvalue) => {
                sequence(source).or_else(|| iterator(source, Symbol::BEGIN))?;
            }
            ([a, b], [x, y, _])
                if x == y && a.ty == b.ty && iterator(a, Symbol::BEGIN)? == iterator(b, Symbol::END)? => {}
            _ => return None,
        }
        Some(Problem::Count {
            callee: Callee::Library(lib),
            member: Symbol::NONE,
            given: args.len() as u16,
            least: sig.required,
            most: Some(sig.required),
        })
    }

    pub(super) fn missing_receiver(&mut self, callee: ExprId, set: &Overloads, args: &[Value]) -> Option<Problem> {
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        if set.complete || set.list.len() < 2 || args.iter().any(|arg| self.is_open(arg.ty)) {
            return None;
        }
        let p = &self.program;
        let receiver = match args {
            [receiver] => receiver,
            [receiver, text]
                if matches!(p.expr_kind(text.expr?), ExprKind::Literal(Literal::Text { wide: false, .. })) =>
            {
                receiver
            }
            _ => return None,
        };
        let address = match (p.expr_kind(receiver.expr?), self.types.kind(receiver.ty.id)) {
            (ExprKind::Literal(Literal::Null), TyKind::Null)
            | (ExprKind::Literal(Literal::Text { wide: false, .. }), TyKind::Array(..)) => None,
            (ExprKind::Unary { op: Op::Amp, value, .. }, TyKind::Pointer(to)) => {
                let Found::Decl(id) = p.found(value, &self.library) else { return None };
                let decl = p.decl(id);
                if decl.kind != DeclKind::Parameter
                    || p.scope_of(decl.scope).owner != self.context.function
                    || self.values[value.0 as usize]?.ty != to
                    || !self.free_operator_decls(Symbol::operator(Op::Amp)).is_empty()
                {
                    return None;
                }
                Some(to)
            }
            _ => return None,
        };
        let api = crate::api::function(self.library.function_name(k))?;
        if !api.source.is_perception()
            || api.ranges != [(args.len(), Some(args.len()))]
            || self.program.tokens.names.text(self.unopposed_statement(callee)?) != api.name
            || self.program.found(callee, &self.library) != Found::Library(lib)
        {
            return None;
        }
        let mut covers_address = address.is_none();
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            if one.library != Some(lib)
                || one.templates != 0
                || sig.variadic
                || sig.required as usize != args.len()
                || sig.params.len() != args.len()
            {
                return None;
            }
            let target = sig.params[0];
            let TyKind::Class(Owner::Library(owner), _) = self.types.kind(target.id) else { return None };
            let text = match sig.params[..] {
                [_] => self.is_of(sig.result, "std::string"),
                [_, input] if sig.result == QTy::VOID => {
                    let (ty, binding) = self.types.referred(input);
                    binding == Some(Binding::Lvalue) && ty.constant && self.is_of(ty, "std::string")
                        || matches!(self.types.kind(input.id), TyKind::Pointer(of) if of.constant && self.number_of(of) == Some(Number::Char))
                }
                _ => false,
            };
            if !text
                || !self.is_value_of_host(target)
                || !self.library.is_answered(owner, "convert")
                || !self.convert(receiver, target, Init::Argument).is_no()
            {
                return None;
            }
            covers_address |= address == Some(target);
        }
        covers_address.then_some(Problem::NoOverload {
            callee: Callee::Library(lib),
            member: Symbol::NONE,
            given: args.len() as u16,
        })
    }
}

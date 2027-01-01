use super::{
    Call, Choice, ExprId, ExprKind, Extent, Flags, Found, Live, Number, Overloads, Owner, QTy, Start, TyKind, TypeNode,
    Typer, Value,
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

use super::{
    Call, Choice, DeclKind, ExprId, ExprKind, Flags, Found, Literal, Live, Number, Overloads, Place, Program, QTy,
    Shape, Start, StmtKind, TyKind, TypeNode, Typer, Value,
};
use crate::model::quirks;
use crate::model::syntax::Constant;
use crate::model::types::Binding;

impl Typer {
    fn mismatched_pointer(&self, arg: &Value, to: QTy) -> bool {
        let Some(expr) = arg.expr else { return false };
        let TyKind::Pointer(target) = self.types.kind(to.id) else { return false };
        let Some(wanted) = self.number_of(target) else { return false };
        match self.types.kind(arg.ty.id) {
            TyKind::Array(own, _) => {
                wanted == Number::Char
                    && own.id == target.id
                    && !target.constant
                    && (own.constant || arg.ty.constant)
                    && matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
            }
            TyKind::Pointer(own) if arg.place == Place::Object && self.is_local_name(expr) => {
                let Some(given) = self.number_of(own) else { return false };
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
                let d = self.program.decl(id);
                given != wanted
                    && !matches!(given, Number::Bool | Number::Wchar)
                    && !matches!(wanted, Number::Bool | Number::Wchar)
                    && !given.is_float()
                    && !wanted.is_float()
                    && given.bits() == wanted.bits()
                    && !own.constant
                    && !target.constant
                    && d.at < self.start(expr)
                    && d.live == Live::Always
                    && d.flags == Flags::default()
                    && d.ty.is_some_and(|ty| matches!(self.program.node(ty), TypeNode::Pointer(_)))
            }
            _ => false,
        }
    }

    fn field_argument(&mut self, callee: ExprId, set: &Overloads, call: Call, choice: &Choice) -> Option<Choice> {
        let Choice::Argument { candidate, index, .. } = *choice else { return None };
        let called = call.object?;
        let TyKind::Delegate(id) = self.types.kind(called.ty.id) else { return None };
        let p = &self.program;
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        let bad = usize::from(index);
        let first = *call.args.get(bad)?;
        let signature = std::rc::Rc::clone(self.types.signature(candidate.signature));
        let owner = self.forwarding_record(self.values[base.0 as usize]?.ty)?;
        let field_id = p.scope_of(owner).named(part.name).next()?;
        let field = p.decl(field_id);
        if candidate.decl != Some(id)
            || bad + 1 >= call.args.len()
            || called.shape != Shape::Field
            || part.args.is_some()
            || !self.is_local_name(base)
            || field.kind != DeclKind::Field
            || !p.scope_of(owner).named(part.name).eq([field_id])
            || field.flags != Flags::default()
            || self.written_record(field.ty?)? != id
            || self.number_of(*signature.params.get(bad)?).is_none()
            || !matches!(p.expr_kind(first.expr?), ExprKind::Literal(Literal::Text { wide: false, .. }))
        {
            return None;
        }
        let (target, member) = self.callee_of(set, part.name);
        let problem = self.choice_problem(choice, target, member, call)?;
        if !quirks::silent(self, &problem, &[first, *called]) {
            return None;
        }
        for (i, (&to, arg)) in signature.params.iter().zip(call.args).enumerate().skip(bad + 1) {
            let (target, binding) = self.types.referred(to);
            if binding == Some(Binding::Lvalue)
                && target.constant
                && self.is_of(target, "std::string")
                && matches!(
                    self.program.expr_kind(arg.expr?),
                    ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(1..))))
                )
                && self.argument_sequence(arg, to, call.how).is_no()
            {
                return Some(Choice::Argument { candidate, index: u16::try_from(i).ok()?, to });
            }
        }
        None
    }

    pub(super) fn singleton_refusal(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
    ) -> Option<Choice> {
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        if call.args.is_empty()
            || !set.complete
            || one.templates != 0
            || one.library.is_some()
            || !call.explicit.is_empty()
            || !self.context.in_body_prefix
            || self.context.after_exit
            || self.asked != 0
            || self.instances.element.is_some()
            || !self.fixed_signature(one.signature)
        {
            return None;
        }
        let p = &self.program;
        let d = p.decl(id);
        let signature = self.types.signature(one.signature);
        if !matches!(
            (d.kind, choice),
            (DeclKind::Delegate, Choice::Argument { .. }) | (DeclKind::Function, Choice::One { .. })
        ) || d.kind == DeclKind::Function
            && !signature.params.iter().any(|ty| matches!(self.types.kind(ty.id), TyKind::Pointer(_)))
            || d.scope != Program::FILE
            || d.live != Live::Always
            || d.at >= self.start(callee)
            || d.constraint.is_some()
            || d.arguments.is_some()
            || d.flags.has(Flags::SPECIALIZED.with(Flags::DELETED).with(Flags::FRIEND))
            || signature.required as usize != call.args.len()
            || signature.params.len() != call.args.len()
            || !p.scope_of(Program::FILE).named(d.name).eq([id])
        {
            return None;
        }
        let scope = match p.expr_kind(callee) {
            ExprKind::Name { scope, .. } => scope,
            ExprKind::Member { base, .. } if d.kind == DeclKind::Delegate => {
                let ExprKind::Name { scope, .. } = p.expr_kind(base) else { return None };
                scope
            }
            _ => return None,
        };
        let root = match self.forwarding_statement(callee, scope)? {
            StmtKind::Expr(root)
            | StmtKind::Return(Some(root))
            | StmtKind::If { test: Some(root), constant: false, .. } => root,
            StmtKind::Local(locals) if locals.len() == 1 => {
                let Start::Value(init) = p.decl(p.list(locals).next()?).init else { return None };
                init
            }
            _ => return None,
        };
        if root != expr {
            return None;
        }
        match *choice {
            Choice::Argument { candidate, .. } if candidate == one => self.field_argument(callee, set, call, choice),
            Choice::One { candidate, .. }
                if candidate == one && call.object.is_none() && d.kind == DeclKind::Function =>
            {
                let (index, (&to, _)) = signature
                    .params
                    .iter()
                    .zip(call.args)
                    .enumerate()
                    .find(|&(_, (&to, arg))| self.mismatched_pointer(arg, to))?;
                if !self.checked_call(callee)
                    || self.single_function(callee)? != one.signature
                    || !matches!(p.found(callee, &self.library), Found::Functions(ids) if ids == [id])
                    || p.may_find_by_argument(d.name, None)
                    || self.has_library_function(d.name)
                {
                    return None;
                }
                Some(Choice::Argument { candidate, index: u16::try_from(index).ok()?, to })
            }
            _ => None,
        }
    }
}

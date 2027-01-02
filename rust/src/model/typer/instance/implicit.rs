use super::{
    Call, Candidate, DeclKind, ExprId, ExprKind, Flags, Found, Init, Known, Live, Op, Overloads, Owner, QTy, Shape,
    StmtKind, TyKind, Typer, Value,
};
use crate::model::program::{Access, Program};
use crate::model::typer::{Init as How, Place};

impl Typer {
    fn implicit_site(&self, value: &Value) -> Option<(ExprId, StmtKind)> {
        if value.shape != Shape::Name
            || value.place != Place::Object
            || value.ty.constant
            || !self.context.in_body_prefix && self.instances.empty_test.is_none()
            || self.context.after_exit
            || self.instances.querying
            || self.asked != 0
            || !self.plain_operator_body()
            || !self.program.stuck.is_empty()
        {
            return None;
        }
        let expr = value.expr?;
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let d = p.decl(id);
        if !self.checked_call(expr)
            || d.kind != DeclKind::Variable
            || d.live != Live::Always
            || d.flags != Flags::default()
            || d.init != Init::None
            || d.at >= part.at
            || !p.scope_of(d.scope).named(d.name).eq([id])
            || self.inactive_locals.contains(&id)
            || d.scope != scope && d.scope != Program::FILE
            || self.declared[id.0 as usize] != Known::Yes(value.ty)
        {
            return None;
        }
        let body = p.decl(self.context.function?).body?;
        Some((expr, self.direct_statement(body, part.at)?))
    }

    pub(in crate::model::typer) fn implicit_method(
        &mut self,
        value: &Value,
        set: &Overloads,
        result: QTy,
    ) -> Option<()> {
        let [one] = set.list[..] else { return None };
        if !set.complete || !one.on_object || one.templates != 0 || one.first != 1 || self.is_open(value.ty) {
            return None;
        }
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(value.ty.id) else { return None };
        let (expr, stmt) = self.implicit_site(value)?;
        let p = &self.program;
        let owner = p.decl(class);
        let id = one.decl?;
        let method = p.decl(id);
        let signature = self.types.signature(one.signature);
        let template = p.decl(crate::model::rules::template_parameter(p, owner)?);
        if template.kind != DeclKind::TypeParameter
            || owner.scope != Program::FILE
            || owner.flags != Flags::default()
            || !p.scope_of(owner.scope).named(owner.name).eq([class])
            || !p.bases_of(class).is_empty()
            || owner.inner != Some(method.scope)
            || !p.scope_of(method.scope).named(method.name).eq([id])
            || method.live != Live::WhenInstantiated
            || method.access != Access::Public
            || method.at >= self.start(expr)
            || method.body.is_none()
            || method.constraint.is_some()
            || method.arguments.is_some()
            || method.flags.0 & !Flags::CONST.with(Flags::EXPLICIT).0 != 0
            || !signature.params.is_empty()
            || signature.result != result
            || signature.variadic
        {
            return None;
        }
        let selected = match (method.kind, stmt) {
            (DeclKind::Operator(Op::Arrow), StmtKind::Expr(member)) => {
                matches!(p.expr_kind(member), ExprKind::Member { base, arrow: true, path } if base == expr
                    && !path.global && matches!(p.path(path), [part] if part.args.is_none()))
            }
            (DeclKind::Conversion, StmtKind::If { first: None, test: Some(test), constant: false, .. }) => {
                test == expr && result == QTy::BOOL
            }
            (DeclKind::Conversion, StmtKind::Local(vars)) if vars.len() == 1 && !one.explicit => {
                let id = p.list(vars).next()?;
                let local = p.decl(id);
                local.kind == DeclKind::Variable
                    && local.init == Init::Value(expr)
                    && local.flags == Flags::default()
                    && local.live == Live::Always
                    && self.declared[id.0 as usize] == Known::Yes(result)
            }
            _ => false,
        };
        if selected && self.is_head_certain(id) {
            if let StmtKind::If { yes, no: None, .. } = stmt {
                if matches!(self.program.stmt_kind(yes), StmtKind::Block(list) if list.is_empty()) {
                    self.instances.empty_test = Some(expr);
                }
            }
            let call = Call { object: Some(value), explicit: &[], args: &[], how: How::Argument };
            self.need_instance(set, &one, call);
        }
        Some(())
    }

    pub(in crate::model::typer) fn implicit_equality(
        &mut self,
        set: &Overloads,
        candidate: &Candidate,
        args: &[Value],
    ) -> Option<()> {
        let [left, right] = args else { return None };
        if !set.complete
            || set.list.len() != 1
            || set.list[0].templates != 1
            || candidate.on_object
            || !self.is_script_class(left.ty)
            || self.number_of(right.ty).is_none()
        {
            return None;
        }
        let (lhs, StmtKind::Expr(expr)) = self.implicit_site(left)? else { return None };
        let p = &self.program;
        if p.expr_kind(expr) != (ExprKind::Binary { op: Op::Equal, left: lhs, right: right.expr? }) {
            return None;
        }
        let id = candidate.decl?;
        let d = p.decl(id);
        let sig = self.types.signature(candidate.signature);
        if d.kind != DeclKind::Operator(Op::Equal)
            || d.scope != Program::FILE
            || d.flags != Flags::default()
            || p.decl(crate::model::rules::template_parameter(p, d)?).kind != DeclKind::TypeParameter
            || d.body.is_none()
            || d.at >= self.start(expr)
            || !p.scope_of(d.scope).named(d.name).eq([id])
            || p.may_find_by_argument(d.name, None)
            || sig.params[..] != [left.ty, right.ty]
            || sig.result != QTy::BOOL
            || sig.variadic
            || !self.is_head_certain(id)
            || !self.has_no_bases_or_conversions(left.ty)
        {
            return None;
        }
        let call = Call { object: None, explicit: &[], args, how: How::Argument };
        self.need_instance(set, candidate, call);
        Some(())
    }
}

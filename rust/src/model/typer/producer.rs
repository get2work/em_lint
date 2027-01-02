use super::{Place, Shape, Typer, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Init, Live, Program};
use crate::model::syntax::{ExprId, ExprKind, Literal, StmtKind, TypeNode};
use crate::model::types::{Binding, QTy, TyKind};
use crate::model::words::{Op, Symbol};

static OPERAND_SOURCE: Kind = Kind {
    rule: "operand",
    text: "`{name}` cannot deduce the template arguments of {type} from this result; store it in a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Source {
    Free,
    Friend,
    Member,
}

impl Typer {
    pub(super) fn deduction_site(&self, expr: ExprId) -> Option<StmtKind> {
        let p = &self.program;
        let f = p.decl(self.context.function?);
        if !self.checks_index_use()
            || self.context.after_exit
            || self.context.lambda.is_some()
            || self.instances.element.is_some()
            || self.instances.querying
            || self.instances.active_default.is_some()
            || self.asked != 0
            || !p.unread.is_empty()
            || !p.stuck.is_empty()
            || p.scope_of(Program::FILE).unsure
            || !p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| {
                let entry = p.decl(id);
                entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
            })
            || f.kind != DeclKind::Function
            || f.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
            || f.constraint.is_some()
        {
            return None;
        }
        self.direct_statement(f.body?, self.start(expr))
    }

    pub(super) fn statement_value(&self, stmt: StmtKind) -> Option<ExprId> {
        match stmt {
            StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => Some(expr),
            StmtKind::Local(locals) if locals.len() == 1 => {
                let local = self.program.decl(self.program.list(locals).next()?);
                let Init::Value(expr) = local.init else { return None };
                (local.kind == DeclKind::Variable && local.flags == Flags::default()).then_some(expr)
            }
            _ => None,
        }
    }

    fn operand_parameter(&self, expr: ExprId) -> Option<QTy> {
        let p = &self.program;
        let v = self.values[expr.0 as usize]?;
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let d = p.decl(id);
        let TypeNode::Reference(inner, Binding::Lvalue) = p.node(d.ty?) else { return None };
        (v.expr == Some(expr)
            && v.place == Place::Object
            && v.shape == Shape::Name
            && v.ty.constant
            && d.kind == DeclKind::Parameter
            && p.scope_of(d.scope).owner == self.context.function
            && matches!(p.node(inner), TypeNode::Const(_)))
        .then_some(v.ty.without_const())
    }

    fn class_operation(&mut self, op: Op, ty: QTy, other: Option<QTy>) -> Option<Source> {
        let (id, args) = self.class_of(ty)?;
        let class = *self.program.decl(id);
        let (&scalar, sizes) = args.split_first()?;
        if sizes.is_empty()
            || self.number_of(scalar).is_none()
            || !sizes.iter().all(|s| matches!(self.types.kind(s.id), TyKind::Constant(_)))
            || !self.program.bases_of(id).is_empty()
            || self.program.scope_of(class.inner?).unsure
            || class.scope != Program::FILE
            || class.templates.len() != args.len()
            || class.constraint.is_some()
            || !self.program.list::<DeclId>(class.templates).enumerate().all(|(i, param)| {
                let d = self.program.decl(param);
                let kind = if i == 0 { DeclKind::TypeParameter } else { DeclKind::ValueParameter };
                d.kind == kind && d.constraint.is_none() && !d.flags.has(Flags::PACK)
            })
            || self.program.is_specialised(id)
            || !self.has_no_conversions(ty)
            || self.written_operators(op) != 1
        {
            return None;
        }
        let set = self.operators(op, ty, other);
        let [one] = set.list[..] else { return None };
        let decl = self.program.decl(one.decl?);
        let sig = self.types.signature(one.signature);
        let p = &self.program;
        let arity = 1 + usize::from(other.is_some()) - usize::from(one.on_object);
        if !set.complete
            || decl.kind != DeclKind::Operator(op)
            || decl.body.is_none()
            || decl.access != Access::Public
            || decl.params.len() != arity
            || sig.required as usize != arity
            || sig.params.len() != arity
            || self.is_constrained(&one)
            || self.has_follower(&one)
        {
            return None;
        }
        let same_ref = |param| self.types.referred(param) == (sig.result.with_const(true), Some(Binding::Lvalue));
        if one.on_object {
            let param = p.decl(p.list(decl.templates).next()?);
            return (op == Op::Star
                && other == Some(ty)
                && decl.flags == Flags::CONST
                && decl.scope == class.inner?
                && one.templates == 1
                && param.kind == DeclKind::ValueParameter
                && param.flags == Flags::default()
                && same_ref(*sig.params.first()?)
                && self.class_of(sig.result)?.0 == id
                && self.types.is_generic(sig.result))
            .then_some(Source::Member);
        }
        if decl.scope != Program::FILE || !matches!(sizes, [_]) || op == Op::Star && other != Some(scalar) {
            return None;
        }
        let (record, arguments) = self.class_of(sig.result)?;
        if record != id
            || sig.result.constant
            || arguments.len() != args.len()
            || !arguments.iter().enumerate().all(|(i, t)| self.types.kind(t.id) == TyKind::Parameter(i as u16))
        {
            return None;
        }
        if decl.flags == Flags::FRIEND && decl.templates.is_empty() {
            let owner = p.scope_of(class.inner?);
            let mark = p.decl(owner.named(decl.name).next()?);
            let name = |node| {
                let TypeNode::Named { path, .. } = p.node(node) else { return None };
                let [part] = p.path(path) else { return None };
                (!path.global && part.args.is_none()).then_some(part.name)
            };
            if mark.at != decl.at || !mark.flags.has(Flags::FRIEND) || name(decl.ty?)? != class.name {
                return None;
            }
            for (k, arg) in p.list::<DeclId>(decl.params).enumerate() {
                let node = p.decl(arg).ty?;
                if k == 1 && op == Op::Star {
                    if name(node)? != p.decl(p.list(class.templates).next()?).name {
                        return None;
                    }
                } else {
                    let TypeNode::Reference(base, Binding::Lvalue) = p.node(node) else { return None };
                    let TypeNode::Const(inner) = p.node(base) else { return None };
                    if name(inner)? != class.name {
                        return None;
                    }
                }
            }
            return Some(Source::Friend);
        }
        (decl.flags == Flags::default()
            && one.templates == 2
            && p.decl(p.list(decl.templates).nth(1)?).kind == DeclKind::ValueParameter
            && same_ref(sig.params[0])
            && match op {
                Op::Plus => same_ref(*sig.params.get(1)?),
                Op::Star => sig.params.get(1) == arguments.first(),
                Op::Minus => true,
                _ => false,
            })
        .then_some(Source::Free)
    }

    pub(super) fn computed_class(&mut self, value: &Value) -> Option<(QTy, Source)> {
        let expr = value.expr?;
        let ExprKind::Binary { op: op @ (Op::Plus | Op::Star), left, right } = self.program.expr_kind(expr) else {
            return None;
        };
        let ty = self.operand_parameter(left)?;
        if self.operand_parameter(right)? != ty || value.shape != Shape::Computed {
            return None;
        }
        let source = self.class_operation(op, ty, Some(ty))?;
        let valid = match source {
            Source::Friend => value.ty.is_unknown(),
            Source::Member | Source::Free => value.ty == ty && value.place == Place::Temporary,
        };
        valid.then_some((ty, source))
    }

    fn scaled_friend(&mut self, mut expr: ExprId, mut before: u32) -> Option<QTy> {
        let mut factor = None;
        loop {
            let p = &self.program;
            if let Found::Decl(id) = p.found(expr, &self.library) {
                let d = p.decl(id);
                let Init::Value(init) = d.init else { return None };
                if d.at >= before
                    || d.flags != Flags::default()
                    || p.node(d.ty?) != TypeNode::Auto
                    || self.statement_value(self.deduction_site(init)?) != Some(init)
                {
                    return None;
                }
                before = d.at;
                expr = init;
            }
            let ExprKind::Binary { op: Op::Star, left, right } = p.expr_kind(expr) else { return None };
            let scalar = self.values[right.0 as usize]?;
            if !self.values[expr.0 as usize]?.ty.is_unknown()
                || !matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(n, _)) if n.is_float())
                || factor.is_some_and(|ty| ty != scalar.ty)
            {
                return None;
            }
            if let Some(ty) = self.operand_parameter(left) {
                return (self.class_operation(Op::Star, ty, Some(scalar.ty))? == Source::Friend).then_some(ty);
            }
            if factor.is_some() {
                return None;
            }
            factor = Some(scalar.ty);
            expr = left;
        }
    }

    pub(super) fn missing_operand_source(
        &mut self,
        expr: ExprId,
        op: Op,
        left: &Value,
        right: Option<&Value>,
    ) -> Option<()> {
        if !matches!(op, Op::Plus | Op::Star | Op::Minus)
            || !(left.ty.is_unknown() || self.is_script_class(left.ty))
            || !self.context.in_body_prefix
            || !self.plain_operator_body()
            || self.statement_value(self.deduction_site(expr)?) != Some(expr)
        {
            return None;
        }
        let ty = match (op, right) {
            (Op::Plus, Some(b)) if left.ty.is_unknown() && b.ty.is_unknown() => {
                let at = self.start(expr);
                let ty = self.scaled_friend(left.expr?, at)?;
                if self.scaled_friend(b.expr?, at)? != ty || self.class_operation(op, ty, Some(ty))? != Source::Friend {
                    return None;
                }
                ty
            }
            (Op::Minus, None) | (Op::Star, Some(Value { shape: Shape::Literal, .. })) => {
                let (ty, producer) = self.computed_class(left)?;
                if producer == Source::Member || self.class_operation(op, ty, right.map(|v| v.ty))? != producer {
                    return None;
                }
                ty
            }
            _ => return None,
        };
        let parts = Parts { names: [Symbol::operator(op), Symbol::NONE], types: [Some(ty), None], ..Parts::default() };
        let at = self.start(expr);
        let before = self.reports.len();
        self.report(at, Problem::Other { kind: &OPERAND_SOURCE, parts }, &[]);
        self.mark_statement(before, at);
        Some(())
    }
}

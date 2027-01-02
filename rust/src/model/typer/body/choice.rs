use super::{
    Answer, Constant, Decl, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Kind, Literal, Live, Number, Op, Owner,
    Parts, Place, Problem, Program, QTy, ScopeKind, Shape, SignatureId, StmtId, StmtKind, Symbol, TyKind, TypeNode,
    Typer, Value,
};
use crate::base::LocalCheck;
use crate::model::program::Access;
use crate::model::syntax::Arm;
use crate::model::typer::operator::MATCH_ARMS;
use crate::model::typer::{Known, Relation};

impl Typer {
    fn fixed_choice(&mut self, expr: ExprId) -> Option<SignatureId> {
        let ExprKind::Lambda(id) = self.program.expr_kind(expr) else { return self.choice_function(expr) };
        let decl = *self.program.decl(id);
        if !self.bodies.contains_key(&id)
            || decl.constraint.is_some()
            || !decl.templates.is_empty()
            || decl.live != Live::Always
        {
            return None;
        }
        let signature = self.closure(id).yes()?;
        let result = self.types.signature(signature).result;
        (self.fixed_signature(signature)
            && self.choice_parameters(decl.params, signature)
            && (self.number_of(result).is_some() || result == QTy::VOID))
            .then_some(signature)
    }

    pub(super) fn callable_result(&mut self, yes: ExprId, no: ExprId) -> Answer<()> {
        let p = &self.program;
        match (p.expr_kind(yes), p.expr_kind(no)) {
            (ExprKind::Name { .. }, ExprKind::Name { .. }) => {}
            (ExprKind::Lambda(a), ExprKind::Lambda(b)) if !self.has_captures(a) && !self.has_captures(b) => {}
            (ExprKind::Lambda(a), ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n))))) => {
                let lambda = p.decl(a);
                let capture = p.list(lambda.inits).next().map(|id| p.expr_kind(id));
                if n > 0
                    && lambda.params.is_empty()
                    && lambda.inits.len() == 1
                    && matches!(capture, Some(ExprKind::Capture { name: None, by_reference: true, value: None }))
                    && self.fixed_choice(yes).is_some()
                {
                    return Answer::No;
                }
                return Answer::Unknown;
            }
            _ => return Answer::Unknown,
        }
        let (Some(left), Some(right)) = (self.fixed_choice(yes), self.fixed_choice(no)) else { return Answer::Unknown };
        if self.types.function_type(left) == self.types.function_type(right) {
            Answer::Yes(())
        } else {
            Answer::No
        }
    }

    fn result_body(&self, local: &Decl, matched: bool) -> Option<u32> {
        let p = &self.program;
        let block = p.scope_of(local.scope);
        let id = p.scope_of(block.parent?).owner?;
        let f = p.decl(id);
        let owner = p.scope_of(f.scope);
        let tokens = &p.tokens;
        let open = tokens.partner(f.tokens?.1)?;
        let StmtKind::Local(locals) = self.direct_statement(f.body?, local.at)? else { return None };
        if f.kind != DeclKind::Function
            || f.live != Live::Always
            || self.context.function != Some(id)
            || !self.bodies.contains_key(&id)
            || !f.templates.is_empty()
            || f.constraint.is_some()
            || !tokens.is(open, Op::OpenBrace)
            || locals.len() != 1
            || local.flags != Flags::default()
            || block.unsure
            || !block.opened.is_empty()
            || block.kind != ScopeKind::Block
            || owner.unsure
            || !owner.opened.is_empty()
        {
            return None;
        }
        if f.scope == Program::FILE {
            if !matched && !f.flags.has(Flags::SPECIALIZED) {
                let name = tokens.at_offset(local.at);
                if name < 3 || tokens.name(name - 3) != Some(Symbol::RETURN) || !tokens.is(name - 2, Op::Semicolon) {
                    return None;
                }
            }
        } else {
            let class = p.decl(owner.owner?);
            if owner.kind != ScopeKind::Class
                || p.scope_of(class.scope).kind != ScopeKind::Block
                || class.arguments.is_some()
                || !class.templates.is_empty()
                || !p.bases_of(owner.owner?).is_empty()
                || f.arguments.is_some()
                || !owner.named(f.name).eq([id])
            {
                return None;
            }
        }
        Some(tokens.get(open).at)
    }

    pub(super) fn check_callable_result(&mut self, local: &Decl, expr: ExprId, before: usize) {
        if self.program.extent != Extent::Whole
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.live != Live::Always
            || !self.program.stuck.is_empty()
            || !self.program.unread.is_empty()
        {
            return;
        }
        let (body, at) = match self.program.expr_kind(expr) {
            ExprKind::Conditional { yes, no, test } => {
                let [report] = &self.reports[before..] else { return };
                let Problem::Arms { yes: left, no: right } = report.problem else { return };
                let Some(body) = self.result_body(local, false) else { return };
                let at = self.start(yes);
                let known = |id: ExprId, ty| self.values[id.0 as usize].is_some_and(|v| v.ty == ty);
                if report.at != at
                    || report.local.is_some()
                    || !known(yes, left)
                    || !known(no, right)
                    || !known(test, QTy::BOOL)
                    || !self.callable_result(yes, no).is_no()
                {
                    return;
                }
                (body, at)
            }
            ExprKind::Opaque if self.reports.len() == before && self.program.matches.contains_key(&expr) => {
                let Some(body) = self.result_body(local, true) else { return };
                let Some((left, right)) = self.mixed_match(expr) else { return };
                let at = self.start(expr);
                let parts = Parts { types: [Some(left.ty), Some(right.ty)], ..Parts::default() };
                if !self.report(at, Problem::Other { kind: &MATCH_ARMS, parts }, &[left, right]) {
                    return;
                }
                (body, at)
            }
            _ => return,
        };
        self.reports[before].local = Some(LocalCheck::CommonResult { body, at });
    }

    fn mixed_match(&mut self, expr: ExprId) -> Option<(Value, Value)> {
        if self.context.after_exit || self.context.behind_return || !self.has_main() || self.instances.querying {
            return None;
        }
        let found = self.program.matches.get(&expr)?;
        self.number_of(self.values[found.test.0 as usize]?.ty)?;
        let mut lambda = None;
        let mut scalar = None;
        for arm in &found.arms {
            let Arm::Value(id) = *arm else { return None };
            let value = self.values[id.0 as usize]?;
            if self.is_open(value.ty) {
                return None;
            }
            match self.program.expr_kind(id) {
                ExprKind::Lambda(f) if !self.has_captures(f) && lambda.is_none() => lambda = Some((id, value)),
                ExprKind::Literal(Literal::Number(Number::Float64 | Number::Int32, Some(n)))
                    if !matches!(n, Constant::Int(0)) =>
                {
                    scalar.get_or_insert((id, value));
                }
                _ => return None,
            }
        }
        let (id, closure) = lambda?;
        let (other, number) = scalar?;
        self.fixed_choice(id)?;
        Some(if self.start(id) < self.start(other) { (closure, number) } else { (number, closure) })
    }

    fn shared_object(&self, expr: ExprId) -> Option<(Value, QTy)> {
        let p = &self.program;
        let value = self.values[expr.0 as usize]?;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(value.ty.id) else { return None };
        let &[inner] = self.types.args(args).as_ref() else { return None };
        let (class, args) = self.class_of(inner)?;
        let target = p.decl(class);
        (value.place == Place::Object
            && value.shape == Shape::Name
            && !value.ty.constant
            && self.library.type_name(k) == "std::shared_ptr"
            && !inner.constant
            && args.is_empty()
            && target.scope == Program::FILE
            && target.templates.is_empty()
            && target.arguments.is_none()
            && !path.global
            && p.path(path).len() == 1
            && decl.scope == scope
            && decl.at < self.start(expr)
            && decl.kind == DeclKind::Variable
            && p.scope_of(scope).kind == ScopeKind::Block
            && p.scope_of(scope).named(decl.name).eq([id])
            && matches!(p.node(decl.ty?), TypeNode::Named { .. })
            && matches!(self.declared[id.0 as usize], Known::Yes(ty) if ty == value.ty))
        .then_some((value, inner))
    }

    pub(super) fn shared_choice(&mut self, expr: ExprId, target: Option<QTy>) -> Option<(u32, Problem)> {
        let ExprKind::Conditional { yes, no, test } = self.program.expr_kind(expr) else { return None };
        if self.values[test.0 as usize]?.ty.id != QTy::BOOL.id
            || !self.plain_operator_body()
            || self.context.after_exit
            || self.instances.querying
            || !self.program.stuck.is_empty()
        {
            return None;
        }
        let (left, own) = self.shared_object(yes)?;
        let (right, base) = self.shared_object(no)?;
        if target.is_some_and(|to| to != right.ty)
            || left.ty == right.ty
            || !matches!(
                self.relation(own, base).yes()?,
                Relation::Base { access: Access::Public, ambiguous: false, .. }
            )
        {
            return None;
        }
        Some((self.start(yes), Problem::Arms { yes: left.ty, no: right.ty }))
    }

    pub(super) fn check_case_entry(&mut self, body: StmtId) {
        static BRANCH_CASE: Kind = Kind {
            rule: "switch",
            text: "a switch cannot jump into a branch of `if constexpr`",
            live: &[Live::Always],
            silent: None,
        };
        let p = &self.program;
        let Some(id) = self.context.function else { return };
        let f = p.decl(id);
        if f.scope != Program::FILE
            || f.kind != DeclKind::Function
            || f.constraint.is_some()
            || f.flags.has(Flags::SPECIALIZED)
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
            || !self.has_main()
            || self.context.arguments.is_some() && !self.checks_definition(id)
        {
            return;
        }
        let StmtKind::Block(list) = p.stmt_kind(body) else { return };
        for k in list.start..list.end {
            let stmt = self.program.lists[k as usize];
            let (kind, _) = self.program.stmts[stmt as usize];
            let StmtKind::If { first: None, test: Some(test), yes, no, constant: true } = kind else { continue };
            for arm in [Some(yes), no].into_iter().flatten() {
                let StmtKind::Block(items) = self.program.stmt_kind(arm) else { continue };
                let label = self
                    .program
                    .list::<StmtId>(items)
                    .find(|&item| matches!(self.program.stmt_kind(item), StmtKind::Case(_)));
                let Some(label) = label else { continue };
                if self.selected_size(test).is_some() {
                    let at = self.program.stmts[label.0 as usize].1.start;
                    self.report(at, Problem::Other { kind: &BRANCH_CASE, parts: Parts::default() }, &[]);
                    return;
                }
            }
        }
    }

    pub(super) fn shared_read(&mut self, expr: ExprId) -> Option<(u32, Problem)> {
        let ExprKind::Assign { op: Op::Assign, value, .. } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Member { base, arrow: true, .. } = self.program.expr_kind(value) else { return None };
        self.shared_choice(base, None)
    }

    fn void_choice(&self, expr: ExprId, before: usize) -> Option<LocalCheck> {
        let [report] = &self.reports[before..] else { return None };
        let Problem::Arms { yes: QTy::VOID, no: QTy::INT32 } = report.problem else { return None };
        let p = &self.program;
        let ExprKind::Conditional { test, yes, no } = p.expr_kind(expr) else { return None };
        let ExprKind::Call { args, .. } = p.expr_kind(yes) else { return None };
        let called = self.plain_result_call(yes)?;
        let f = p.decl(called);
        let at = self.start(yes);
        let body = self.checked_body(at)?;
        (report.at == at
            && report.local.is_none()
            && !self.context.after_exit
            && args.is_empty()
            && f.params.is_empty()
            && f.at < at
            && f.flags == Flags::default()
            && p.scope_of(Program::FILE).named(f.name).eq([called])
            && !self.library.has_function_somewhere(p.tokens.names.text(f.name))
            && matches!(p.expr_kind(test), ExprKind::Literal(Literal::Number(Number::Bool, Some(Constant::Int(1)))))
            && matches!(p.expr_kind(no), ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(_))))))
        .then_some(LocalCheck::CommonResult { body, at })
    }

    pub(super) fn deferred_choice(&self, inner: StmtId, before: usize) -> Option<LocalCheck> {
        let p = &self.program;
        let StmtKind::Expr(expr) = p.stmt_kind(inner) else { return None };
        let ExprKind::Cast { value, ty, .. } = p.expr_kind(expr) else { return None };
        let TypeNode::Named { path, .. } = p.node(ty) else { return None };
        let [part] = p.path(path) else { return None };
        if let Some(lambda) = self.context.lambda {
            self.field_statement(lambda, self.start(value))?;
        }
        let body = p.decl(self.context.lambda.or(self.context.function)?).body?;
        if self.direct_statement(body, self.start(value))? != StmtKind::Defer(inner)
            || part.name != Symbol::VOID
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
        {
            return None;
        }
        self.void_choice(value, before)
    }

    pub(super) fn constructor_choice(&self, local: &Decl, expr: ExprId, to: QTy, before: usize) -> Option<LocalCheck> {
        if before == self.reports.len()
            || !self.context.in_body_prefix
            || self.context.lambda.is_some()
            || local.kind != DeclKind::Variable
            || self.program.decl(self.context.function?).kind != DeclKind::Constructor
            || self.number_of(to).is_none()
        {
            return None;
        }
        self.void_choice(expr, before)
    }
}

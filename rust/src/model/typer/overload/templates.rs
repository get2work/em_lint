mod requirements;

use std::cmp::Ordering;

use super::{Fit, Sequence, Trial};
use crate::model::library::LibraryName;
use crate::model::problem::Problem;
use crate::model::program::{Access, Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::quirks;
use crate::model::syntax::{ExprId, ExprKind, Literal, TypeNode};
use crate::model::typer::bases::Lookup;
use crate::model::typer::{Call, Choice, Context, Place, Typer};
use crate::model::types::{Binding, Candidate, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

impl Typer {
    fn direct_template_call(&mut self, callee: ExprId, call: Call, decl: &Decl, count: usize) -> bool {
        let [arg] = call.args else { return false };
        if !call.explicit.is_empty() || self.is_open(arg.ty) || self.context.behind_return || self.asked != 0 {
            return false;
        }
        let Some(expr) = arg.expr else { return false };
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let Found::Decl(local) = self.program.found(expr, &self.library) else { return false };
                let local = self.program.decl(local);
                if local.kind != DeclKind::Variable
                    || !local.ty.is_some_and(|ty| matches!(self.program.node(ty), TypeNode::Named { .. }))
                {
                    return false;
                }
            }
            ExprKind::Literal(Literal::Number(..)) => {}
            _ => return false,
        }
        let around = self.program.scope_of(decl.scope);
        if around.unsure || around.named(decl.name).count() != count {
            return false;
        }
        match self.program.expr_kind(callee) {
            ExprKind::Name { path, .. } => {
                matches!(self.program.path(path), [part] if part.name == decl.name)
                    && decl.scope == Program::FILE
                    && call.object.is_none()
                    && self.checked_call(callee)
                    && !self.program.may_find_by_argument(decl.name, None)
                    && !self.has_library_function(decl.name)
            }
            ExprKind::Member { base, path, arrow: false } => {
                let ExprKind::Name { scope, .. } = self.program.expr_kind(base) else { return false };
                let Some((class, args)) = call.object.and_then(|value| self.class_of(value.ty)) else { return false };
                let owner = self.program.decl(class);
                matches!(self.program.path(path), [part] if part.name == decl.name && part.args.is_none())
                    && around.kind == ScopeKind::Class
                    && owner.scope == Program::FILE
                    && owner.inner == Some(decl.scope)
                    && owner.templates.is_empty()
                    && owner.arguments.is_none()
                    && args.is_empty()
                    && self.program.bases_of(class).is_empty()
                    && self.checked_caller(scope, self.start(callee))
            }
            _ => false,
        }
    }

    fn unary_template(&self, one: &Candidate) -> Option<(Decl, Decl, Option<Binding>)> {
        let id = one.decl?;
        let decl = *self.program.decl(id);
        let sig = self.types.signature(one.signature);
        let [param] = sig.params[..] else { return None };
        let (of, binding) = self.types.referred(param);
        let enabled = one.templates == 2
            && self.first_enabling(&decl) == Some(1)
            && self.program.list::<DeclId>(decl.templates).nth(1).is_some_and(|id| {
                let last = self.program.decl(id);
                last.kind == DeclKind::TypeParameter && last.constraint.is_none() && last.init == Init::None
            });
        if (one.templates != 1 && !enabled)
            || one.first != 0
            || sig.variadic
            || sig.required != 1
            || decl.kind != DeclKind::Function
            || decl.body.is_none()
            || decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::STATIC))
            || self.returns_several(id)
            || self.candidate_has_pack(one)
            || self.has_follower(one)
            || self.types.kind(of.id) != TyKind::Parameter(0)
            || binding == Some(Binding::Rvalue)
            || binding.is_none() && of.constant
        {
            return None;
        }
        let template = *self.program.decl(self.program.list(decl.templates).next()?);
        (template.kind == DeclKind::TypeParameter && template.ty.is_none() && template.init == Init::None)
            .then_some((decl, template, binding))
    }

    fn repeated_type_tie(&mut self, callee: ExprId, call: Call, trials: &[Trial], sequences: &[Sequence]) -> bool {
        let [a, b] = trials else { return false };
        let [x, y] = call.args else { return false };
        if x.ty.id != y.ty.id
            || self.number_of(x.ty).is_none()
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.context.behind_return
            || self.asked != 0
            || !self.checked_call(callee)
            || self.has_follower(&a.written) == self.has_follower(&b.written)
        {
            return false;
        }
        trials.iter().all(|trial| {
            let one = trial.written;
            let Some(id) = one.decl else { return false };
            let decl = *self.program.decl(id);
            let sig = self.types.signature(one.signature);
            let [left, right] = sig.params[..] else { return false };
            if trial.fit != Fit::Yes
                || !trial.is_compared
                || !sequences[trial.sequences.clone()].iter().all(Sequence::is_exact)
                || one.templates != 1
                || one.first != 0
                || self.candidate_has_pack(&one)
                || self.is_constrained(&one)
                || sig.variadic
                || sig.required != 2
                || left != right
                || left.constant
                || self.types.kind(left.id) != TyKind::Parameter(0)
                || decl.scope != Program::FILE
                || decl.kind != DeclKind::Function
                || decl.body.is_none()
                || decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
                || self.returns_several(id)
                || self.program.scope_of(decl.scope).named(decl.name).count() != trials.len()
                || self.program.may_find_by_argument(decl.name, None)
                || self.has_library_function(decl.name)
            {
                return false;
            }
            let Some(template) = self.program.list::<DeclId>(decl.templates).next() else { return false };
            let template = self.program.decl(template);
            if template.kind != DeclKind::TypeParameter || template.ty.is_some() || template.init != Init::None {
                return false;
            }
            let mut params = self.program.list::<DeclId>(decl.params);
            let (Some(first), Some(second)) = (params.next(), params.next()) else { return false };
            let node = |param| self.program.decl(param).ty.map(|ty| self.program.node(ty));
            let own = |node| matches!(node, Some(TypeNode::Named { path, .. })
                if !path.global && matches!(self.program.path(path), [part] if part.name == template.name && part.args.is_none()));
            own(node(first)) && match node(second) {
                Some(TypeNode::Decltype(expr)) => matches!(self.program.expr_kind(expr), ExprKind::Name { .. })
                    && self.program.found(expr, &self.library) == Found::Decl(first),
                other => own(other),
            }
        })
    }

    fn auto_tie(&mut self, callee: ExprId, call: Call, trials: &[Trial], sequences: &[Sequence]) -> bool {
        let [arg] = call.args else { return false };
        if self.instances.element.is_some()
            || self.asked != 0
            || self.number_of(arg.ty).is_none()
            || !arg.expr.is_some_and(|id| matches!(self.program.expr_kind(id), ExprKind::Literal(Literal::Number(..))))
        {
            return false;
        }
        let mut templates = trials.iter().filter(|t| t.written.templates == 1);
        let (Some(a), Some(b), None) = (templates.next(), templates.next(), templates.next()) else { return false };
        let (a, b) = if self.is_constrained(&a.written) { (a, b) } else { (b, a) };
        if !self.is_constrained(&a.written) || self.is_constrained(&b.written) {
            return false;
        }
        let Some((first, left, None)) = self.unary_template(&a.written) else { return false };
        let Some((second, right, binding)) = self.unary_template(&b.written) else { return false };
        let member = call.object.is_some();
        let tokens = &self.program.tokens;
        let span = self.program.expr_span(callee);
        let Some(prev) = tokens.at_offset(span.start).checked_sub(1) else { return false };
        let open = tokens.at_offset(span.end);
        if !(tokens.is(prev, Op::Semicolon) || tokens.is(prev, Op::OpenBrace))
            || !tokens.is(open, Op::OpenParen)
            || !tokens.partner(open).is_some_and(|end| tokens.is(end + 1, Op::Semicolon))
        {
            return false;
        }
        for t in trials {
            let Some(id) = t.written.decl else { return false };
            let decl = self.program.decl(id);
            let sig = self.types.signature(t.written.signature);
            let Some(param) = self.program.list::<DeclId>(decl.params).next() else { return false };
            if decl.scope != first.scope
                || decl.name != first.name
                || decl.kind != DeclKind::Function
                || decl.flags != Flags::default()
                || decl.constraint.is_some()
                || decl.body.is_none()
                || decl.at >= span.start
                || decl.params.len() != 1
                || sig.required != 1
                || self.program.decl(param).flags != Flags::default()
                || t.written.on_object != member
                || t.drops_const
                || self.returns_several(id)
            {
                return false;
            }
            match t.written.templates {
                1 if t.fit == Fit::Yes && t.is_compared => {}
                0 if member
                    && matches!(t.fit, Fit::No(Some((0, ty))) if !self.is_open(ty))
                    && !self.is_constrained(&t.written) => {}
                _ => return false,
            }
        }
        let generated = |decl: &Decl, template: &Decl| {
            self.program.list::<DeclId>(decl.params).next().is_some_and(|p| self.program.decl(p).at == template.at)
        };
        let fallback = self.types.signature(b.written.signature);
        if !generated(&second, &right) || self.is_open(fallback.result) {
            return false;
        }
        if let Some(object) = call.object {
            let ExprKind::Member { base, .. } = self.program.expr_kind(callee) else { return false };
            let Found::Decl(id) = self.program.found(base, &self.library) else { return false };
            let receiver = self.program.decl(id);
            if object.place != Place::Object
                || object.ty.constant
                || receiver.kind != DeclKind::Variable
                || !receiver.ty.is_some_and(|ty| matches!(self.program.node(ty), TypeNode::Named { .. }))
                || !generated(&first, &left)
                || left.constraint.is_none()
                || binding != Some(Binding::Lvalue)
                || !self.types.referred(fallback.params[0]).0.constant
                || self.types.signature(a.written.signature).result != fallback.result
            {
                return false;
            }
        } else {
            let Some(TypeNode::Named { path, .. }) = first.ty.map(|ty| self.program.node(ty)) else { return false };
            let [_, name] = self.program.path(path) else { return false };
            let Some(args) = name.args.filter(|args| args.len() == 2) else { return false };
            let Some(result) = self.program.list(args).nth(1) else { return false };
            let TypeNode::Named { path, .. } = self.program.node(result) else { return false };
            let Some(number) = self.number_of(fallback.result) else { return false };
            let [part] = self.program.path(path) else { return false };
            if left.constraint.is_some()
                || binding.is_some()
                || part.args.is_some()
                || tokens.names.text(part.name) != number.text()
            {
                return false;
            }
        }
        let (x, y) = (sequences[a.sequences.start], sequences[b.sequences.start]);
        x.is_exact()
            && y.is_exact()
            && x.compare(&y) == Some(Ordering::Equal)
            && self.direct_template_call(callee, call, &first, trials.len())
    }

    pub(super) fn template_tie(
        &mut self,
        callee: ExprId,
        call: Call,
        trials: &[Trial],
        sequences: &[Sequence],
    ) -> bool {
        if trials.len() >= 2 && self.auto_tie(callee, call, trials, sequences) {
            return true;
        }
        let [a, b] = trials else { return false };
        if call.args.len() == 2 {
            return self.repeated_type_tie(callee, call, trials, sequences);
        }
        if call.args.len() != 1
            || trials.iter().any(|t| t.written.templates == 0 || t.drops_const || matches!(t.fit, Fit::No(_)))
            || a.is_const != b.is_const
        {
            return false;
        }
        let Some((first, left, binding)) = self.unary_template(&a.written) else { return false };
        let Some((second, right, other)) = self.unary_template(&b.written) else { return false };
        if first.scope != second.scope
            || first.name != second.name
            || binding == other
            || first.constraint.is_some()
            || second.constraint.is_some()
        {
            return false;
        }
        let (value, reference) = if binding.is_none() { (left, right) } else { (right, left) };
        if reference.constraint.is_some()
            || value.constraint.is_some() && !a.written.on_object
            || trials
                .iter()
                .any(|t| !self.is_constrained(&t.written) && t.written.decl.is_none_or(|id| !self.is_head_certain(id)))
        {
            return false;
        }
        if !self.direct_template_call(callee, call, &first, trials.len()) {
            return false;
        }
        let mut step = |trial: &Trial| {
            if trial.fit == Fit::Yes && trial.is_compared {
                return sequences.get(trial.sequences.start).copied();
            }
            let one = trial.written;
            if one.templates != 2 || self.constraint_refuses(&one, call.args, call) != Some(None) {
                return None;
            }
            let id = self.deduce(&Candidate { templates: 1, ..one }, &[], call.args).yes()?;
            let param = self.types.signature(id).params[0];
            self.sequence(&call.args[0], param, call.how, false).yes()
        };
        matches!((step(a), step(b)), (Some(x), Some(y)) if x.is_exact() && y.is_exact() && x.compare(&y) == Some(Ordering::Equal))
    }

    pub(in crate::model::typer) fn refused_member_test(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
    ) -> Option<QTy> {
        let ([one], [arg]) = (&set.list[..], call.args) else { return None };
        if !set.complete || one.templates != 1 || one.on_object || arg.place != Place::Object || arg.ty.constant {
            return None;
        }
        let test = self.program.decl(one.decl?).constraint?;
        let (decl, template, Some(Binding::Lvalue)) = self.unary_template(one)? else { return None };
        if template.constraint.is_some() || !self.direct_template_call(callee, call, &decl, 1) {
            return None;
        }
        let program = &self.program;
        let ExprKind::Requires { params, items } = program.expr_kind(test) else { return None };
        let item = program.list(items).next().filter(|_| items.len() == 1)?;
        let tokens = &program.tokens;
        let span = program.expr_span(item);
        let end = tokens.at_offset(span.end);
        let close = tokens.at_offset(program.expr_span(test).end).checked_sub(1)?;
        if !tokens.is(end, Op::Semicolon)
            || end + 1 != close
            || !tokens.is(close, Op::CloseBrace)
            || tokens.partner(close)? + 1 != tokens.at_offset(span.start)
        {
            return None;
        }
        let param = program.list(params).next().filter(|_| params.len() == 1)?;
        let own = program.list(decl.templates).next()?;
        let node = program.decl(param).ty?;
        let node = match program.node(node) {
            TypeNode::Reference(of, Binding::Lvalue) => {
                let TypeNode::Const(inner) = program.node(of) else { return None };
                inner
            }
            _ => node,
        };
        let TypeNode::Named { path, scope } = program.node(node) else { return None };
        let ExprKind::Call { callee: member, args } = program.expr_kind(item) else { return None };
        let ExprKind::Member { base, path: method, arrow: false } = program.expr_kind(member) else { return None };
        let &[part] = program.path(method) else { return None };
        if program.find_path(path, scope, &self.library) != Found::Decl(own)
            || program.found(base, &self.library) != Found::Decl(param)
            || part.args.is_some()
            || method.global
        {
            return None;
        }
        let ty = arg.ty;
        match self.types.kind(ty.id) {
            TyKind::Class(Owner::Script(id), _) if args.is_empty() => {
                let class = program.decl(id);
                let inner = program.scope_of(class.inner?);
                let method = program.decl(inner.named(part.name).next()?);
                if class.scope != Program::FILE
                    || !class.templates.is_empty()
                    || class.arguments.is_some()
                    || inner.unsure
                    || !program.bases_of(id).is_empty()
                    || inner.named(part.name).count() != 1
                    || method.kind != DeclKind::Function
                    || method.access != Access::Private
                    || !method.params.is_empty()
                    || !method.templates.is_empty()
                {
                    return None;
                }
                (!self.has_friends(id)).then_some(ty)
            }
            TyKind::Class(Owner::Library(_), _) if self.is_of(ty, "std::vector") || self.is_of(ty, "std::string") => {
                let value = program.list(args).next().filter(|_| args.len() == 1)?;
                let missing = Problem::NoMember { base: ty, name: part.name, call: true };
                (matches!(program.expr_kind(value), ExprKind::Literal(Literal::Number(..)))
                    && matches!(self.lookup(ty, part.name), Lookup::Nothing)
                    && !quirks::silent(self, &missing, call.args))
                .then_some(ty)
            }
            _ => None,
        }
    }

    pub(in crate::model::typer) fn unchecked_requirement(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
    ) -> bool {
        let ([one], Choice::One { candidate, .. }) = (&set.list[..], choice) else { return false };
        if !set.complete || one.templates != 1 || candidate.templates != 0 || candidate.decl != one.decl {
            return false;
        }
        let Some(test) = one.decl.and_then(|id| self.program.decl(id).constraint) else { return false };
        let Some((decl, template, None)) = self.unary_template(one) else { return false };
        if template.constraint.is_some() || !self.direct_template_call(callee, call, &decl, 1) {
            return false;
        }
        let [ty] = self.types.signature(candidate.signature).params[..] else { return false };
        if self.is_open(ty) || ty.id != call.args[0].ty.id {
            return false;
        }
        let (requirement, guard) = match self.program.expr_kind(test) {
            ExprKind::Binary { op: op @ (Op::And | Op::Or), left, right } => (right, Some((left, op == Op::And))),
            _ => (test, None),
        };
        let ExprKind::Requires { params, items } = self.program.expr_kind(requirement) else { return false };
        let Some(item) = self.program.list(items).next().filter(|_| items.len() == 1) else { return false };
        let ExprKind::Call { callee: member, args } = self.program.expr_kind(item) else { return false };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(member) else { return false };
        if !args.is_empty() || !matches!(self.program.path(path), [part] if part.args.is_none()) {
            return false;
        }
        let tokens = &self.program.tokens;
        let span = self.program.expr_span(item);
        let first = tokens.at_offset(span.start);
        let end = tokens.at_offset(span.end);
        if !tokens.is(first.wrapping_sub(1), Op::OpenBrace)
            || !tokens.is(end, Op::Semicolon)
            || !tokens.is(end + 1, Op::CloseBrace)
        {
            return false;
        }
        let (found, source) = match self.program.expr_kind(base) {
            ExprKind::Name { .. } if one.on_object || guard.is_some() || !params.is_empty() => {
                (self.program.found(base, &self.library), decl.params)
            }
            ExprKind::Call { callee, args } if args.is_empty() => {
                (self.program.found(callee, &self.library), decl.templates)
            }
            ExprKind::Construct { ty, args, braces: false } if args.is_empty() => {
                let TypeNode::Named { path, scope } = self.program.node(ty) else { return false };
                (self.program.find_path(path, scope, &self.library), decl.templates)
            }
            _ => return false,
        };
        let Found::Decl(id) = found else { return false };
        if self.program.list(source).next() != Some(id) {
            return false;
        }
        let Some((guard, needed)) = guard else { return true };
        let arguments = Some(self.types.arguments(&[ty]));
        let context = Context { arguments, live: Live::Always, ..Context::default() };
        self.within(context, |typer| typer.without_instances(|typer| typer.holds(guard))) == Some(needed)
    }

    pub(in crate::model::typer) fn uncheckable_call(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
    ) -> bool {
        let ([one], Choice::One { candidate, .. }, [arg]) = (&set.list[..], choice, call.args) else { return false };
        if one.templates != 1 || candidate.templates != 0 || one.decl != candidate.decl || !set.complete {
            return false;
        }
        let Some(test) = one.decl.and_then(|id| self.program.decl(id).constraint) else { return false };
        let Some((decl, template, None)) = self.unary_template(one) else { return false };
        if !one.on_object && self.has_library_function(decl.name) {
            return false;
        }
        let program = &self.program;
        let ExprKind::Name { path, .. } = program.expr_kind(callee) else { return false };
        let &[part] = program.path(path) else { return false };
        let [ty] = self.types.signature(candidate.signature).params[..] else { return false };
        if template.constraint.is_some()
            || !call.explicit.is_empty()
            || part.name != decl.name
            || part.args.is_some()
            || path.global
            || decl.at >= part.at
            || program.scope_of(decl.scope).named(decl.name).count() != 1
            || self.context.live != Live::Always
            || self.context.behind_return
            || self.asked != 0
            || self.is_open(ty)
            || ty.id != arg.ty.id
        {
            return false;
        }
        let tokens = &program.tokens;
        let k = tokens.at_offset(part.at);
        let Some(prev) = k.checked_sub(1) else { return false };
        if !(tokens.name(prev) == Some(Symbol::RETURN)
            || tokens.is(prev, Op::OpenBrace)
            || tokens.is(prev, Op::CloseBrace)
            || tokens.is(prev, Op::Semicolon))
            || !tokens.is(k + 1, Op::OpenParen)
            || !tokens.partner(k + 1).is_some_and(|end| tokens.is(end + 1, Op::Semicolon))
        {
            return false;
        }
        if one.on_object {
            let Some(owner) = self.context.class else { return false };
            let Some(caller) = self.context.function.map(|id| program.decl(id)) else { return false };
            let class = program.decl(owner);
            if class.inner != Some(decl.scope)
                || class.scope != Program::FILE
                || !class.templates.is_empty()
                || !program.bases_of(owner).is_empty()
                || program.scope_of(decl.scope).unsure
                || caller.scope != decl.scope
                || caller.kind != DeclKind::Function
                || caller.flags != Flags::default()
                || caller.live != Live::Always
                || self.context.arguments.is_some()
                || self.context.lambda.is_some()
                || program.extent != crate::model::program::Extent::Whole
            {
                return false;
            }
        } else if decl.scope != Program::FILE
            || !self.checked_call(callee)
            || program.may_find_by_argument(decl.name, None)
        {
            return false;
        }
        if matches!(self.types.kind(ty.id), TyKind::Closure(_)) {
            return self.needs_lambda_member(test, &template);
        }
        let Some((params, item)) = program.single_requirement(test) else { return false };
        if !params.is_empty() {
            return false;
        }
        if program.expr_kind(item) == ExprKind::SizeOf {
            let start = tokens.at_offset(self.start(item));
            return tokens.name(start) == Some(Symbol::SIZEOF)
                && tokens.is(start + 1, Op::OpenParen)
                && tokens.name(start + 2) == Some(template.name)
                && tokens.partner(start + 1) == Some(start + 3)
                && matches!(self.types.kind(ty.id), TyKind::Number(_));
        }
        let ExprKind::Call { callee: member, args } = program.expr_kind(item) else { return false };
        let ExprKind::Member { base, path, arrow: false } = program.expr_kind(member) else { return false };
        if !args.is_empty() || !matches!(program.path(path), [part] if part.args.is_none()) {
            return false;
        }
        if one.on_object {
            let Found::Decl(id) = program.found(base, &self.library) else { return false };
            return program.list(decl.params).next() == Some(id);
        }
        let ExprKind::Call { callee: make, args } = program.expr_kind(base) else { return false };
        let Found::Library(LibraryName::Function(id)) = program.found(make, &self.library) else { return false };
        let ExprKind::Name { path, .. } = program.expr_kind(make) else { return false };
        let [_, function] = program.path(path) else { return false };
        let Some(node) = function.args.filter(|list| list.len() == 1).and_then(|list| program.list(list).next()) else {
            return false;
        };
        let TypeNode::Named { path, scope } = program.node(node) else { return false };
        let Some(own) = program.list(decl.templates).next() else { return false };
        args.is_empty()
            && self.library.function_name(id) == "std::declval"
            && program.find_path(path, scope, &self.library) == Found::Decl(own)
    }

    fn needs_lambda_member(&self, test: ExprId, template: &Decl) -> bool {
        let program = &self.program;
        let ExprKind::Name { path, .. } = program.expr_kind(test) else { return false };
        let [part] = program.path(path) else { return false };
        let Some(node) = part.args.filter(|args| args.len() == 1).and_then(|args| program.list(args).next()) else {
            return false;
        };
        let TypeNode::Named { path, .. } = program.node(node) else { return false };
        let Found::Decl(id) = program.found(test, &self.library) else { return false };
        let concept = program.decl(id);
        if concept.kind != DeclKind::Concept
            || concept.templates.len() != 1
            || concept.scope != Program::FILE
            || program.scope_of(concept.scope).named(concept.name).count() != 1
            || !matches!(program.path(path), [name] if name.name == template.name && name.args.is_none())
        {
            return false;
        }
        let Some((params, item)) = concept.constraint.and_then(|test| program.single_requirement(test)) else {
            return false;
        };
        let Some(param) = program.list(params).next().filter(|_| params.len() == 1) else { return false };
        let Some(TypeNode::Named { path, scope }) = program.decl(param).ty.map(|ty| program.node(ty)) else {
            return false;
        };
        let Some(own) = program.list(concept.templates).next() else { return false };
        let ExprKind::Call { callee, args } = program.expr_kind(item) else { return false };
        let ExprKind::Member { base, arrow: false, .. } = program.expr_kind(callee) else { return false };
        args.is_empty()
            && program.decl(own).kind == DeclKind::TypeParameter
            && program.decl(own).constraint.is_none()
            && program.find_path(path, scope, &self.library) == Found::Decl(own)
            && program.found(base, &self.library) == Found::Decl(param)
    }
}

impl Typer {
    pub(super) fn fixed_tie(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        trials: &[Trial],
        sequences: &[Sequence],
    ) -> bool {
        let [a, b] = trials else { return false };
        let explicit = !call.explicit.is_empty();
        if !explicit && a.written.on_object == b.written.on_object
            || call.args.is_empty()
            || self.context.behind_return
            || self.types.signature(a.written.signature).params == self.types.signature(b.written.signature).params
            || call.args.iter().any(|v| self.number_of(v.ty).is_none())
            || call.explicit.iter().any(|&ty| self.is_open(ty))
            || trials.iter().any(|t| t.fit != Fit::Yes || t.drops_const || !t.is_compared)
            || !sequences[a.sequences.clone()]
                .iter()
                .zip(&sequences[b.sequences.clone()])
                .all(|(x, y)| x.is_certain() && y.is_certain() && x.compare(y) == Some(Ordering::Equal))
        {
            return false;
        }
        let Some(id) = a.written.decl else { return false };
        let first = *self.program.decl(id);
        let scope = self.program.scope_of(first.scope);
        if scope.unsure || scope.named(first.name).count() != set.list.len() {
            return false;
        }
        match self.program.expr_kind(callee) {
            ExprKind::Name { path, scope } if explicit && first.scope == Program::FILE && call.object.is_none() => {
                if !matches!(self.program.path(path), [part] if part.name == first.name)
                    || !self.checked_caller(scope, self.start(callee))
                    || self.program.may_find_by_argument(first.name, None)
                    || self.has_library_function(first.name)
                {
                    return false;
                }
            }
            ExprKind::Member { base, arrow: false, .. } if !explicit => {
                let Some((class, args)) = call.object.and_then(|v| self.class_of(v.ty)) else { return false };
                if scope.owner != Some(class)
                    || !args.is_empty()
                    || !self.program.bases_of(class).is_empty()
                    || !self.program.decl(class).templates.is_empty()
                    || !self.checked_call(base)
                {
                    return false;
                }
            }
            _ => return false,
        }
        set.list.iter().all(|one| {
            let Some(id) = one.decl else { return false };
            let decl = *self.program.decl(id);
            let sig = self.types.signature(one.signature);
            decl.kind == DeclKind::Function
                && decl.name == first.name
                && decl.scope == first.scope
                && decl.body.is_some()
                && decl.constraint.is_none()
                && !self.returns_several(id)
                && !decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
                && one.templates as usize == call.explicit.len()
                && !sig.variadic
                && !self.is_constrained(one)
                && sig.params.iter().all(|&ty| self.number_of(ty).is_some())
                && (!explicit || self.is_head_certain(id))
        })
    }

    pub(super) fn beats_missing_packs(&mut self, callee: ExprId, set: &Overloads, id: DeclId, call: Call) -> bool {
        let chosen = *self.program.decl(id);
        if chosen.scope != Program::FILE
            || !chosen.templates.is_empty()
            || !call.explicit.is_empty()
            || call.object.is_some()
            || call.args.is_empty()
            || !self.checked_call(callee)
            || self.has_library_function(chosen.name)
            || self.program.may_find_by_argument(chosen.name, None)
        {
            return false;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        if list.len() <= set.list.len()
            || list.len() > super::MOST
            || self.program.scope_of(chosen.scope).named(chosen.name).count() != list.len()
            || !set.list.iter().all(|one| one.decl.is_some_and(|id| list.contains(&id)))
        {
            return false;
        }
        let Some(one) = set.list.iter().find(|one| one.decl == Some(id)) else { return false };
        let sig = self.types.signature(one.signature).clone();
        if sig.variadic || sig.params.len() < call.args.len() {
            return false;
        }
        for &other in list.iter() {
            if set.list.iter().any(|one| one.decl == Some(other)) {
                continue;
            }
            let decl = *self.program.decl(other);
            if decl.scope != chosen.scope
                || decl.name != chosen.name
                || decl.kind != DeclKind::Function
                || decl.params.len() != 1
                || decl.templates.len() != 1
                || decl.body.is_none()
                || decl.constraint.is_some()
                || !self.is_head_certain(other)
                || self.returns_several(other)
            {
                return false;
            }
            let Some(pack) = self.program.list::<DeclId>(decl.templates).next() else { return false };
            let Some(param) = self.program.list::<DeclId>(decl.params).next() else { return false };
            let template = self.program.decl(pack);
            let parameter = self.program.decl(param);
            let Some(&node) = parameter.ty.and_then(|node| self.program.expanded.get(&node)) else { return false };
            let TypeNode::Reference(of, Binding::Lvalue) = self.program.node(node) else { return false };
            let TypeNode::Named { path, .. } = self.program.node(of) else { return false };
            if template.kind != DeclKind::TypeParameter
                || !template.flags.has(Flags::PACK)
                || !parameter.flags.has(Flags::PACK)
                || !matches!(self.program.path(path), [part] if part.name == template.name && part.args.is_none())
            {
                return false;
            }
        }
        // A deduced T& cannot bind a temporary. On objects its best binding preserves cv.
        call.args.iter().zip(&sig.params).all(|(arg, &param)| {
            if !self.is_script_class(arg.ty) || self.types.referred(param).0.id != arg.ty.id {
                return false;
            }
            if arg.place != Place::Object {
                return true;
            }
            let target = self.types.reference(arg.ty, Binding::Lvalue);
            let Some(own) = self.sequence(arg, param, call.how, false).yes() else { return false };
            let Some(best) = self.sequence(arg, target, call.how, false).yes() else { return false };
            matches!(own.compare(&best), Some(Ordering::Less | Ordering::Equal))
        })
    }
}

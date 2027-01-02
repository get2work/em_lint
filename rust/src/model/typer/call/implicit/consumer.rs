mod callback;

use super::{
    Binding, Call, Callee, Candidate, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Init, Kind, LibraryName, Live,
    Number, Op, Overloads, Parts, Problem, Program, QTy, Shape, Start, StmtKind, Symbol, TyKind, TypeNode, Typer,
    Value,
};
use crate::model::typer::{Choice, Rank};
use crate::model::types::Owner;

static DELEGATE_ARITY: Kind = Kind {
    rule: "convert",
    text: "no overload of `{name}::{name2}` has the parameter count of {type}",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(in crate::model::typer) fn delegate_overloads(&mut self, delegate: DeclId, expr: ExprId) -> Option<Problem> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let &[space, part] = p.path(path) else { return None };
        let StmtKind::Local(locals) = self.forwarding_statement(expr, scope)? else { return None };
        let local = p.decl(p.list(locals).next()?);
        let TypeNode::Named { path, scope: written } = p.node(local.ty?) else { return None };
        let [name] = p.path(path) else { return None };
        let target = p.decl(delegate);
        if locals.len() != 1
            || local.init != Start::Value(expr)
            || local.flags != Flags::default()
            || local.live != Live::Always
            || local.scope != scope
            || path.global
            || name.args.is_some()
            || name.name != target.name
            || target.scope != Program::FILE
            || target.flags != Flags::default()
            || !target.templates.is_empty()
            || p.find_path(path, written, &self.library) != Found::Decl(delegate)
            || !self.context.in_body_prefix
            || self.instances.querying
            || !p.stuck.is_empty()
        {
            return None;
        }
        let TyKind::Functions(index) = self.types.kind(self.values[expr.0 as usize]?.ty.id) else { return None };
        let supplied = self.types.set(index).clone();
        let [early, late] = supplied.list[..] else { return None };
        let ids = [early.decl?, late.decl?];
        if !matches!(p.found(expr, &self.library), Found::Functions(v) if v == [ids[0]])
            || !matches!(p.find(&[space.name, part.name], false, scope, u32::MAX, &self.library), Found::Functions(v) if v == ids)
        {
            return None;
        }
        let set = self.candidates(&ids, &[]);
        if set.list != supplied.list {
            return None;
        }
        let pair = self.namespace_pair(expr, &set)?;
        let id = self.signature(delegate).yes()?;
        let wanted = self.types.signature(id);
        if !self.fixed_signature(id)
            || wanted.params.len() != usize::from(wanted.required)
            || !wanted.params.iter().all(|&ty| self.number_of(ty).is_some())
            || pair.iter().any(|one| {
                let sig = self.types.signature(one.signature);
                sig.params.len() == wanted.params.len() || sig.result != wanted.result
            })
        {
            return None;
        }
        let ty = self.types.id(TyKind::Delegate(delegate)).plain();
        let parts = Parts { names: [space.name, part.name], types: [Some(ty), None], ..Parts::default() };
        Some(Problem::Other { kind: &DELEGATE_ARITY, parts })
    }

    pub(in crate::model::typer::call) fn consumer_problem(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
        selected: Option<DeclId>,
    ) -> Option<(u32, Problem)> {
        let last = call.args.last()?;
        let callback = matches!(self.types.kind(last.ty.id), TyKind::Closure(_));
        let fold = set.complete
            && call.args.len() == 3
            && matches!(set.list.first().and_then(|one| one.library),
            Some(LibraryName::Function(k)) if self.library.function_name(k) == "std::accumulate");
        let void_argument = call.args.len() == 1 && last.ty == QTy::VOID && last.shape == Shape::Call;
        let numeric = set.complete && call.args.len() == 1 && (last.ty.is_unknown() || self.is_value_of_host(last.ty));
        if !(callback || fold || void_argument || numeric)
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.asked != 0
            || self.instances.element.is_some()
            || self.instances.querying
            || !self.program.stuck.is_empty()
            || !self.checked_call(callee)
        {
            return None;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let part = *self.program.path(path).last()?;
        match self.forwarding_statement(expr, scope)? {
            StmtKind::Expr(statement) if expr == statement => {}
            StmtKind::Local(locals) if (callback || fold || void_argument) && locals.len() == 1 => {
                let local = self.program.decl(self.program.list(locals).next()?);
                if local.init != Start::Value(expr) || local.live != Live::Always || local.flags != Flags::default() {
                    return None;
                }
            }
            _ => return None,
        }
        if void_argument {
            let issue = self.void_format(callee, set, last)?;
            return Some(self.statement_issue(issue, self.start(expr)));
        }
        if callback || fold {
            let Choice::One { candidate, .. } = *choice else { return None };
            if callback && set.complete {
                if let Some(problem) = self.tuple_callback(callee, set, call.args, candidate, selected) {
                    return Some(problem);
                }
            }
            let issue = self.algorithm_obligation(callee, set, call.args, candidate)?;
            return Some(self.statement_issue(issue, self.start(expr)));
        }
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        if !self.is_open_name(callee)
            || self.program.found(callee, &self.library) != Found::Library(lib)
            || self.program.reaches(scope, |id| self.program.scope_of(id).named(part.name).next().is_some())
            || self.program.may_find_by_argument(part.name, None)
            || !set.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.library == Some(lib)
                    && one.templates == 0
                    && sig.required == 1
                    && sig.params.len() == 1
                    && self.fixed_signature(one.signature)
            })
        {
            return None;
        }
        let callee = Callee::Library(lib);
        let member = Symbol::NONE;
        let problem = match choice {
            Choice::Unknown if last.ty.is_unknown() && self.library.function_name(k) == "println" => {
                let possible = self.numeric_results(last.expr?)?;
                for one in set.list.iter() {
                    let to = self.types.signature(one.signature).params[0];
                    for ty in possible {
                        let input = Value::temporary(ty, Shape::Call);
                        if !self.convert(&input, to, Init::Argument).is_no() {
                            return None;
                        }
                    }
                }
                Problem::NoOverload { callee, member, given: 1 }
            }
            Choice::One { candidate, .. }
                if candidate.library == Some(lib)
                    && !self.is_open_overload(&Choice::Ambiguous, callee, call.args)
                    && self.vector_number_tie(set, last).is_some() =>
            {
                Problem::Ambiguous { callee, member }
            }
            _ => return None,
        };
        Some((part.at, problem))
    }

    fn vector_number_tie(&mut self, set: &Overloads, arg: &Value) -> Option<()> {
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(arg.ty.id) else { return None };
        // The host ties these conversions before the model would promote bool to int32.
        let conversions = self.conversions(arg.ty);
        let [one] = conversions.list[..] else { return None };
        let sig = self.types.signature(one.signature);
        if !matches!(self.library.type_name(k), "vec2" | "vec4")
            || !self.library.is_complete(LibraryName::Type(k))
            || !conversions.complete
            || one.explicit
            || one.templates != 0
            || !sig.params.is_empty()
            || !sig.constant
            || sig.result != QTy::BOOL
        {
            return None;
        }
        match self.program.expr_kind(arg.expr?) {
            ExprKind::Name { .. } if self.is_local_name(arg.expr?) => {
                let Found::Decl(id) = self.program.found(arg.expr?, &self.library) else { return None };
                let input = self.program.decl(id);
                if input.flags != Flags::default() || input.live != Live::Always || self.has_auto(input.ty?) {
                    return None;
                }
            }
            ExprKind::Construct { args, braces: false, .. } if args.is_empty() => {}
            _ => return None,
        }
        let expected = [Number::Float32, Number::Float64, Number::Int32, Number::Int64, Number::Uint32, Number::Uint64];
        if expected.len() != set.list.len()
            || !expected.into_iter().all(|number| {
                let result = if number == Number::Float32 { number } else { Number::Float64 };
                set.list.iter().any(|one| {
                    let sig = self.types.signature(one.signature);
                    sig.params[0] == QTy::number(number) && sig.result == QTy::number(result)
                })
            })
        {
            return None;
        }
        for one in set.list.iter() {
            let param = self.types.signature(one.signature).params[0];
            let step = self.argument_sequence(arg, param, Init::Argument).yes()?;
            if !step.is_certain() || step.rank != Rank::User {
                return None;
            }
        }
        Some(())
    }
}

impl Typer {
    fn consumed_expression(&self, expr: ExprId) -> Option<ExprId> {
        let p = &self.program;
        let ExprKind::Name { scope, .. } = p.expr_kind(expr) else { return Some(expr) };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        let Start::Value(init) = decl.init else { return None };
        let StmtKind::Local(list) = self.forwarding_statement(init, scope)? else { return None };
        (decl.kind == DeclKind::Variable
            && decl.scope == scope
            && decl.flags == Flags::default()
            && decl.live == Live::Always
            && decl.at < self.start(expr)
            && p.node(decl.ty?) == TypeNode::Auto
            && p.list::<DeclId>(list).eq([id])
            && self.name_count(decl.name) == 2)
            .then_some(init)
    }

    fn numeric_results(&mut self, source: ExprId) -> Option<[QTy; 2]> {
        let expr = self.consumed_expression(source)?;
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let TyKind::Functions(index) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let set = self.types.set(index).clone();
        if args.len() != 2 || !set.complete || !self.checked_call(callee) {
            return None;
        }
        let mut items = p.list::<ExprId>(args);
        let (a, b) = (items.next()?, items.next()?);
        drop(items);
        let values = [self.values[a.0 as usize]?, self.values[b.0 as usize]?];
        let types = values.map(|value| value.ty);
        let long = QTy::number(Number::Int64);
        let real = QTy::number(Number::Float64);
        if !types.contains(&long) || !types.contains(&real) {
            return None;
        }
        let mut fitting = set.list.iter().filter(|one| {
            let sig = self.types.signature(one.signature);
            sig.required <= 2 && (sig.variadic || sig.params.len() >= 2)
        });
        let one = *fitting.next()?;
        let sig = self.types.signature(one.signature);
        let [x, y] = sig.params[..] else { return None };
        if fitting.next().is_some() || sig.required != 2 || sig.variadic || one.on_object || one.first != 0 {
            return None;
        }
        if one.templates == 2 && sig.result.is_unknown() {
            self.returned_parameters(callee, &one, &values)?;
            return Some(types);
        }
        let (result, binding) = self.types.referred(sig.result);
        if one.templates != 1 || x != y || x != sig.result || self.types.kind(result.id) != TyKind::Parameter(0) {
            return None;
        }
        if let Some(lib @ LibraryName::Function(k)) = one.library {
            if self.is_open_name(callee)
                || !matches!(self.library.function_name(k), "std::min" | "std::max")
                || binding != Some(Binding::Lvalue)
                || !result.constant
                || self.program.found(callee, &self.library) != Found::Library(lib)
                || !set.list.iter().all(|c| c.library == Some(lib))
            {
                return None;
            }
        } else {
            let id = self.checked_template(callee, &one, 2)?;
            if set.list.len() != 1 || binding.is_some() || !self.plain_parameters(id, false) {
                return None;
            }
        }
        // Retry only for this consumer; the counted type is not the type of the inner expression.
        let mut counted = values;
        for arg in &mut counted {
            if self.local_number(arg.expr?) == Some(long) {
                continue;
            }
            *arg = self.associated_number(arg)?;
        }
        let id = self.deduce(&one, &[], &counted).yes()?;
        (self.types.referred(self.types.signature(id).result).0.without_const() == long).then_some(types)
    }

    fn returned_parameters(&mut self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<()> {
        let id = self.checked_template(callee, one, 2)?;
        let p = &self.program;
        let f = *p.decl(id);
        if f.flags != Flags::default()
            || p.node(f.ty?) != TypeNode::Auto
            || !self.plain_parameters(id, false)
            || !p.list::<DeclId>(f.templates).zip(p.list(f.params)).all(|(a, b)| p.decl(a).at == p.decl(b).at)
            || !args.iter().all(|arg| arg.expr.and_then(|e| self.local_number(e)) == Some(arg.ty))
        {
            return None;
        }
        let StmtKind::Block(body) = p.stmt_kind(f.body?) else { return None };
        let StmtKind::Return(Some(expr)) = p.stmt_kind(p.list(body).next()?) else { return None };
        let ExprKind::Conditional { test, yes, no } = p.expr_kind(expr) else { return None };
        let ExprKind::Binary { op: Op::Less | Op::Greater, left, right } = p.expr_kind(test) else { return None };
        let refers = |e| {
            let Found::Decl(id) = p.found(e, &self.library) else { return None };
            Some(id)
        };
        if body.len() != 1
            || !p.list::<DeclId>(f.params).eq([refers(yes)?, refers(no)?])
            || !p.list::<DeclId>(f.params).eq([refers(left)?, refers(right)?])
            || self.selected_function(callee, args) != Some(id)
        {
            return None;
        }
        Some(())
    }

    fn associated_number(&mut self, value: &Value) -> Option<Value> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(value.expr?) else { return None };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let source = p.list::<ExprId>(args).next()?;
        let input = self.values[source.0 as usize]?;
        let Found::Decl(local) = p.found(source, &self.library) else { return None };
        let vector = p.decl(local);
        let TypeNode::Named { path, scope } = p.node(vector.ty?) else { return None };
        let [space, name] = p.path(path) else { return None };
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
        let TyKind::Class(_, list) = self.types.kind(input.ty.id) else { return None };
        let TyKind::Functions(index) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let set = self.types.set(index);
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let f = *p.decl(id);
        if args.len() != 1
            || !self.checked_call(callee)
            || !self.is_local_name(source)
            || vector.flags != Flags::default()
            || vector.live != Live::Always
            || space.name != Symbol::STD
            || name.args?.len() != 1
            || self.library.type_name(k) != "std::vector"
            || !self.is_vector(input.ty)
            || self.types.args(list)[..] != [value.ty]
            || !set.complete
            || one.templates != 1
            || one.first != 0
            || f.scope != Program::FILE
            || f.flags != Flags::default()
            || f.body.is_none()
            || f.constraint.is_some()
            || !self.required_types(id)
            || !matches!(p.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || !p.scope_of(f.scope).named(part.name).eq([id])
            || p.may_find_by_argument(part.name, None)
            || self.library.find(p.tokens.names.text(part.name)).is_some()
            || self.selected_function(callee, &[input]) != Some(id)
        {
            return None;
        }
        let sig = self.types.signature(one.signature);
        let [param] = sig.params[..] else { return None };
        let (vector, Some(Binding::Lvalue)) = self.types.referred(param) else { return None };
        let TyKind::Class(_, args) = self.types.kind(vector.id) else { return None };
        if sig.required != 1
            || !vector.constant
            || !self.is_vector(vector)
            || self.types.args(args)[..] != [sig.result]
            || self.types.kind(sig.result.id) != TyKind::Parameter(0)
        {
            return None;
        }
        let LibraryName::Function(k) = self.library_beside_arguments(part.name, &[input])? else { return None };
        let other = self.library.functions(k, &mut self.types);
        let [alternative] = other.list[..] else { return None };
        let target = self.types.signature(alternative.signature);
        let long = QTy::number(Number::Int64);
        if !other.complete
            || alternative.templates != 0
            || target.variadic
            || target.required != 1
            || target.result != long
        {
            return None;
        }
        let retry = self.types.substitute_signature(one.signature, &[long]);
        (retry == alternative.signature).then_some(Value::temporary(long, Shape::Call))
    }
}

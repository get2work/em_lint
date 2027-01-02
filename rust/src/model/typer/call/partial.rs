mod lookup;

use std::cmp::Ordering;
use std::rc::Rc;

use super::{
    Answer, Binding, Call, Callee, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, HashSet, Init, LibraryName,
    Literal, Live, Member, Number, Op, Overloads, Owner, Problem, QTy, Start, StmtKind, Symbol, TyKind, Typer, Value,
};
use crate::model::typer::Rank;

impl Typer {
    fn unopposed_statement(&self, callee: ExprId) -> Option<Symbol> {
        let (name, StmtKind::Expr(expr)) = self.unopposed_site(callee)? else { return None };
        matches!(self.program.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee)
            .then_some(name)
    }

    fn unopposed_site(&self, callee: ExprId) -> Option<(Symbol, StmtKind)> {
        self.site_beside(callee, None)
    }

    fn site_beside(&self, callee: ExprId, besides: Option<super::ScopeId>) -> Option<(Symbol, StmtKind)> {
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
            || p.may_find_by_argument(part.name, besides)
        {
            return None;
        }
        Some((part.name, self.forwarding_statement(callee, scope)?))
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

    pub(super) fn vector_range(&self, first: &Value, last: &Value) -> Option<DeclId> {
        let start = self.vector_endpoint(first, Symbol::BEGIN)?;
        let stop = self.vector_endpoint(last, Symbol::END)?;
        let Found::Decl(id) = self.program.found(start.expr?, &self.library) else { return None };
        (self.program.found(stop.expr?, &self.library) == Found::Decl(id)).then_some(id)
    }

    fn sequence_parameter(&self, arg: &Value) -> Option<DeclId> {
        let Found::Decl(id) = self.program.found(arg.expr?, &self.library) else { return None };
        let decl = self.program.decl(id);
        if decl.kind != DeclKind::Parameter || self.program.scope_of(decl.scope).owner != self.context.function {
            return None;
        }
        let TyKind::Class(_, list) = self.types.kind(arg.ty.id) else { return None };
        let standard = |ty| self.is_of(ty, "std::string") || self.number_of(ty).is_some();
        (self.is_of(arg.ty, "std::string")
            || self.is_vector(arg.ty) && matches!(self.types.args(list)[..], [item] if standard(item)))
        .then_some(id)
    }

    pub(super) fn associated_offset(&mut self, callee: ExprId, set: &Overloads, args: &[Value]) -> Option<Problem> {
        let [begin, offset] = args else { return None };
        let [short, long] = set.list[..] else { return None };
        let lib @ LibraryName::Function(k) = short.library? else { return None };
        let name = self.library.function_name(k);
        let a = self.types.signature(short.signature);
        let b = self.types.signature(long.signature);
        let [it, distance] = b.params[..] else { return None };
        if set.complete
            || long.library != Some(lib)
            || short.templates != 1
            || long.templates != 1
            || a.variadic
            || b.variadic
            || a.required != 1
            || b.required != 2
            || a.params[..] != [it]
            || a.result != it
            || b.result != it
            || self.types.kind(it.id) != TyKind::Parameter(0)
            || distance != QTy::number(Number::Int64)
            || crate::api::function(name)?.ranges != [(1, Some(2))]
            || self.program.tokens.names.text(self.unopposed_statement(callee)?) != name.strip_prefix("std::")?
            || !matches!(self.program.expr_kind(offset.expr?), ExprKind::Literal(Literal::Text { wide: false, .. }))
            || self.is_open(offset.ty)
            || self.is_open(begin.ty)
        {
            return None;
        }
        self.sequence_parameter(&self.vector_endpoint(begin, Symbol::BEGIN)?)?;
        self.convert(offset, distance, Init::Argument).is_no().then_some(Problem::NoOverload {
            callee: Callee::Library(lib),
            member: Symbol::NONE,
            given: 2,
        })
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
        let iterator = |arg: &Value, method| self.sequence_parameter(&self.vector_endpoint(arg, method)?);
        match (args, &sig.params[..]) {
            ([source, extra], [_]) if first.1 == Some(Binding::Lvalue) && self.integer_literal(extra.expr?) => {
                self.sequence_parameter(source)?;
            }
            ([source], [a, b, ..]) if a == b || first.1 == Some(Binding::Lvalue) => {
                self.sequence_parameter(source).or_else(|| iterator(source, Symbol::BEGIN))?;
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

    pub(super) fn tied_unsigned_member(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<()> {
        let (arg, key) = match call.args {
            [arg] => (arg, None),
            [key, arg]
                if matches!(
                    self.program.expr_kind(key.expr?),
                    ExprKind::Literal(Literal::Text { wide: false, .. })
                ) =>
            {
                (arg, Some(key))
            }
            _ => return None,
        };
        if arg.ty != QTy::number(Number::Uint64)
            || !set.complete
            || !call.explicit.is_empty()
            || !self.context.in_body_prefix
            || !self.program.stuck.is_empty()
            || self.asked != 0
            || self.instances.element.is_some()
        {
            return None;
        }
        let p = &self.program;
        let Found::Decl(id) = p.found(arg.expr?, &self.library) else { return None };
        let input = p.decl(id);
        let local = match input.kind {
            DeclKind::Variable => self.is_local_name(arg.expr?),
            DeclKind::Parameter => p.scope_of(input.scope).owner == self.context.function,
            _ => false,
        };
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let ExprKind::Name { scope, .. } = p.expr_kind(base) else { return None };
        let StmtKind::Expr(expr) = self.forwarding_statement(callee, scope)? else { return None };
        let object = call.object?;
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.ty.id) else { return None };
        let method = crate::api::method(self.library.type_name(k), p.tokens.names.text(part.name))?;
        let n = call.args.len();
        if !self.is_local_name(base)
            || object.expr != Some(base)
            || part.args.is_some()
            || !matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee)
            || method.ranges != [(n, Some(n))]
            || !self.library.is_complete(LibraryName::Type(k))
            || !self.library.is_answered(k, "call")
            || !local
            || input.live != Live::Always
            || input.flags.has(Flags::STATIC.with(Flags::EXTERN))
            || self.has_auto(input.ty?)
        {
            return None;
        }
        let Member::Methods(methods) = self.member(object, part.name, false).yes()? else { return None };
        if !methods.complete || methods.list != set.list {
            return None;
        }
        let mut signed = HashSet::default();
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            if one.library != Some(LibraryName::Type(k))
                || !one.on_object
                || one.templates != 0
                || !sig.constant
                || sig.variadic
                || sig.required as usize != n
                || sig.params.len() != n
                || sig.result != QTy::VOID
            {
                return None;
            }
            let to = sig.params[n - 1];
            let prefix = sig.params[0];
            if let Some(text) = key {
                if !self.argument_sequence(text, prefix, Init::Argument).yes()?.is_exact() {
                    continue;
                }
            }
            if matches!(self.number_of(to), Some(Number::Int32 | Number::Int64))
                && self.convert(arg, to, Init::Argument).yes() == Some(Rank::Standard)
            {
                signed.insert(to);
            }
        }
        (signed.len() == 2).then_some(())
    }

    fn fixed_host_call(&mut self, name: Symbol, k: u16, set: &Overloads, args: &[Value]) -> bool {
        set.list == self.library.functions(k, &mut self.types).list
            && self.library_beside_arguments(name, args).is_none()
            && set.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.library == Some(LibraryName::Function(k))
                    && one.decl.is_none()
                    && one.templates == 0
                    && !one.on_object
                    && !one.explicit
                    && !sig.constant
                    && !sig.variadic
                    && sig.required as usize == args.len()
                    && sig.params.len() == args.len()
                    && !self.is_open(sig.result)
                    && sig.params.iter().all(|&ty| !self.is_open(ty))
            })
    }

    fn host_handle(&mut self, ty: QTy) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(ty.id) else { return false };
        if ty.constant
            || !self.types.args(args).is_empty()
            || !self.is_value_of_host(ty)
            || !self.library.is_complete(LibraryName::Type(k))
            || !crate::api::is_api_type(self.library.type_name(k))
            || !self.library.is_answered(k, "convert")
        {
            return false;
        }
        let constructors = self.constructors(ty);
        let [a, b] = constructors.list[..] else { return false };
        constructors.complete
            && a.signature != b.signature
            && [a, b].iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.library == Some(LibraryName::Type(k))
                    && !one.explicit
                    && !one.on_object
                    && one.templates == 0
                    && !sig.constant
                    && !sig.variadic
                    && sig.required as usize == sig.params.len()
                    && sig.result == QTy::VOID
                    && (sig.params.is_empty() || sig.params[..] == [QTy::number(Number::Int64)])
            })
    }

    fn text_alternatives(&self, a: QTy, b: QTy) -> Option<(QTy, QTy)> {
        let letter = QTy::number(Number::Char).with_const(true);
        let pointer = |ty: QTy| self.types.kind(ty.id) == TyKind::Pointer(letter);
        let (ptr, class) = if pointer(a) { (a, b) } else { (b, a) };
        let (of, binding) = self.types.referred(class);
        (pointer(ptr) && binding == Some(Binding::Lvalue) && of.constant && self.is_of(of, "std::string"))
            .then_some((ptr, class))
    }

    fn prefers_pointer(&mut self, arg: &Value, ptr: QTy, class: QTy) -> Option<()> {
        let direct = self.argument_sequence(arg, ptr, Init::Argument).yes()?;
        let copy = self.argument_sequence(arg, class, Init::Argument).yes()?;
        (direct.is_exact() && copy.rank == Rank::User && direct.compare(&copy) == Some(Ordering::Less)).then_some(())
    }

    fn tied_receivers(&mut self, set: &Overloads, arg: &Value, text: Option<&Value>) -> Option<()> {
        let expr = arg.expr?;
        let empty = match self.program.expr_kind(expr) {
            ExprKind::Braces { items, designated: false } if items.is_empty() => true,
            ExprKind::Name { .. } if self.is_local_name(expr) && arg.ty == QTy::number(Number::Int64) => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                let decl = self.program.decl(id);
                if decl.live != Live::Always
                    || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
                    || self.has_auto(decl.ty?)
                {
                    return None;
                }
                false
            }
            _ if self.integer_literal(expr) && self.is_zero_literal(arg) => false,
            _ => return None,
        };
        let mut targets = HashSet::default();
        let mut first = None;
        for group in set.list.chunks(if text.is_some() { 2 } else { 1 }) {
            let sig = self.types.signature(group[0].signature);
            let target = sig.params[0];
            match (text, group) {
                (None, [_]) if self.is_of(sig.result, "std::string") => {}
                (Some(text), [_, other]) if sig.result == QTy::VOID => {
                    let other = self.types.signature(other.signature);
                    if other.result != sig.result || other.params[0] != target {
                        return None;
                    }
                    let (ptr, class) = self.text_alternatives(sig.params[1], other.params[1])?;
                    self.prefers_pointer(text, ptr, class)?;
                }
                _ => return None,
            }
            if !targets.insert(target) || !self.host_handle(target) {
                return None;
            }
            let step = self.argument_sequence(arg, target, Init::Argument).yes()?;
            if step.rank != Rank::User
                || !empty && (!step.is_certain() || step.compare(first.get_or_insert(step)) != Some(Ordering::Equal))
            {
                return None;
            }
        }
        (targets.len() > 1).then_some(())
    }

    fn addressed_parameter(&mut self, arg: &Value) -> Option<QTy> {
        let p = &self.program;
        let ExprKind::Unary { op: Op::Amp, value, .. } = p.expr_kind(arg.expr?) else { return None };
        let TyKind::Pointer(to) = self.types.kind(arg.ty.id) else { return None };
        let Found::Decl(id) = p.found(value, &self.library) else { return None };
        let decl = p.decl(id);
        (decl.kind == DeclKind::Parameter
            && p.scope_of(decl.scope).owner == self.context.function
            && self.values[value.0 as usize]?.ty == to
            && self.free_operator_decls(Symbol::operator(Op::Amp)).is_empty())
        .then_some(to)
    }

    fn factory_site(&mut self, callee: ExprId, site: StmtKind, result: QTy) -> Option<()> {
        let p = &self.program;
        let (expr, id) = match site {
            StmtKind::Expr(expr) => match p.expr_kind(expr) {
                ExprKind::Assign { op: Op::Assign, target, value } => {
                    let Found::Decl(id) = p.found(target, &self.library) else { return None };
                    (value, Some(id))
                }
                _ => (expr, None),
            },
            StmtKind::Local(locals) if locals.len() == 1 => {
                let id = p.list(locals).next()?;
                let Start::Value(value) = p.decl(id).init else { return None };
                (value, Some(id))
            }
            _ => return None,
        };
        let ExprKind::Call { callee: target, .. } = p.expr_kind(expr) else { return None };
        if let Some(id) = id {
            let decl = p.decl(id);
            if decl.kind != DeclKind::Variable
                || decl.live != Live::Always
                || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
                || self.resolve(decl.ty?) != result
            {
                return None;
            }
        }
        (callee == target).then_some(())
    }

    fn factory_argument(
        &mut self,
        callee: ExprId,
        site: StmtKind,
        result: &str,
        set: &Overloads,
        args: &[Value],
    ) -> Option<Problem> {
        let [a, b] = set.list[..] else { return None };
        let called = Callee::Library(a.library?);
        let [a, b] = [a, b].map(|one| Rc::clone(self.types.signature(one.signature)));
        if a.result != b.result || !self.is_of(a.result, result) || !self.host_handle(a.result) {
            return None;
        }
        self.factory_site(callee, site, a.result)?;
        let mut text = false;
        let mut handle = false;
        let mut refusal = None;
        for (index, ((&x, &y), arg)) in a.params.iter().zip(&b.params).zip(args).enumerate() {
            let expr = arg.expr?;
            let source = self.program.expr_kind(expr);
            if x != y {
                if text {
                    return None;
                }
                text = true;
                let (ptr, class) = self.text_alternatives(x, y)?;
                if self.integer_literal(expr)
                    && !self.is_zero_literal(arg)
                    && self.convert(arg, ptr, Init::Argument).is_no()
                    && self.convert(arg, class, Init::Argument).is_no()
                {
                    refusal =
                        Some(Problem::NoOverload { callee: called, member: Symbol::NONE, given: args.len() as u16 });
                } else if matches!(source, ExprKind::Literal(Literal::Text { wide: false, .. })) || arg.ty == ptr {
                    self.prefers_pointer(arg, ptr, class)?;
                } else {
                    return None;
                }
                continue;
            }
            let slot = self.host_handle(x);
            handle |= slot;
            match self.argument_sequence(arg, x, Init::Argument) {
                Answer::Yes(seq) if seq.is_certain() && seq.rank < Rank::User => continue,
                Answer::No => {}
                _ => return None,
            }
            let TyKind::Class(Owner::Library(owner), _) = self.types.kind(x.id) else { return None };
            if !self.is_value_of_host(x)
                || !self.library.is_answered(owner, "convert")
                || !self.constructors(x).complete
            {
                return None;
            }
            match source {
                ExprKind::Literal(Literal::Null) => {}
                ExprKind::Literal(Literal::Text { wide: false, .. }) if slot => {}
                ExprKind::Unary { op: Op::Amp, .. } if slot && self.addressed_parameter(arg)? == x => {}
                ExprKind::Literal(Literal::Number(Number::Float64, _)) if !slot => {}
                ExprKind::Name { .. } if !slot && self.is_local_name(expr) && self.is_value_of_host(arg.ty) => {
                    let conversions = self.conversions(arg.ty);
                    if !conversions.complete || !conversions.list.is_empty() {
                        return None;
                    }
                }
                _ => return None,
            }
            refusal.get_or_insert(Problem::Argument {
                callee: called,
                member: Symbol::NONE,
                index: index as u16,
                param: Symbol::NONE,
                from: arg.ty,
                to: x,
            });
        }
        refusal.filter(|_| text && handle)
    }

    pub(super) fn missing_receiver(&mut self, callee: ExprId, set: &Overloads, args: &[Value]) -> Option<Problem> {
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        if set.complete || set.list.len() < 2 || args.iter().any(|arg| self.is_open(arg.ty)) {
            return None;
        }
        let api = crate::api::function(self.library.function_name(k))?;
        if !api.source.is_perception() || api.ranges != [(args.len(), Some(args.len()))] {
            return None;
        }
        let (name, site) = self.unopposed_site(callee)?;
        let p = &self.program;
        if p.tokens.names.text(name) != api.name || p.found(callee, &self.library) != Found::Library(lib) {
            return None;
        }
        if let Some(result) = api.result {
            if !self.fixed_host_call(name, k, set, args) {
                return None;
            }
            return self.factory_argument(callee, site, result, set, args);
        }
        let StmtKind::Expr(expr) = site else { return None };
        if !matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee) {
            return None;
        }
        let receiver = match args {
            [receiver] => receiver,
            [receiver, text]
                if matches!(p.expr_kind(text.expr?), ExprKind::Literal(Literal::Text { wide: false, .. })) =>
            {
                receiver
            }
            _ => return None,
        };
        if matches!(self.types.kind(receiver.ty.id), TyKind::Number(_) | TyKind::Braces(_)) {
            return (self.fixed_host_call(name, k, set, args)
                && self.tied_receivers(set, receiver, args.get(1)).is_some())
            .then_some(Problem::Ambiguous { callee: Callee::Library(lib), member: Symbol::NONE });
        }
        let address = match (p.expr_kind(receiver.expr?), self.types.kind(receiver.ty.id)) {
            (ExprKind::Literal(Literal::Null), TyKind::Null)
            | (ExprKind::Literal(Literal::Text { wide: false, .. }), TyKind::Array(..)) => None,
            (ExprKind::Name { .. }, TyKind::Class(Owner::Library(owner), _)) if args.len() == 1 => {
                let Found::Decl(id) = p.found(receiver.expr?, &self.library) else { return None };
                let decl = p.decl(id);
                if decl.kind != DeclKind::Parameter
                    || p.scope_of(decl.scope).owner != self.context.function
                    || !self.library.is_answered(owner, "convert")
                {
                    return None;
                }
                if self.sequence_parameter(receiver).is_none() {
                    if !self.is_value_of_host(receiver.ty) {
                        return None;
                    }
                    let Member::Methods(methods) = self.member(receiver, name, false).yes()? else { return None };
                    let [getter] = methods.list[..] else { return None };
                    let sig = self.types.signature(getter.signature);
                    if !methods.complete || !sig.params.is_empty() || sig.variadic || sig.result != QTy::BOOL {
                        return None;
                    }
                }
                None
            }
            (ExprKind::Unary { op: Op::Amp, .. }, _) => Some(self.addressed_parameter(receiver)?),
            _ => return None,
        };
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

impl Typer {
    pub(super) fn predicate_range(&mut self, callee: ExprId, set: &Overloads, values: &[Value]) -> Option<Problem> {
        let [first, last] = values else { return None };
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        let name = self.library.function_name(k);
        if first.ty != last.ty
            || !matches!(name, "std::any_of" | "std::find_if")
            || !self.context.in_body_prefix
            || self.asked != 0
            || self.instances.querying
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
            || !self.checked_call(callee)
        {
            return None;
        }
        let item = self.element_of(first)?.ty;
        if item.constant || item == QTy::BOOL || self.number_of(item).is_none() && !self.is_of(item, "std::string") {
            return None;
        }
        self.vector_range(first, last)?;
        let symbol = if set.complete {
            let symbol = self.unopposed_statement(callee)?;
            if name != "std::any_of"
                || self.program.tokens.names.text(symbol) != name.strip_prefix("std::")?
                || set.list.len() != 1
            {
                return None;
            }
            symbol
        } else {
            let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
            let [space, part] = self.program.path(path) else { return None };
            let StmtKind::Expr(expr) = self.forwarding_statement(callee, scope)? else { return None };
            if name != "std::find_if"
                || space.name != Symbol::STD
                || set.list.len() != 3
                || self.program.found(callee, &self.library) != Found::Library(lib)
                || !matches!(self.program.expr_kind(expr), ExprKind::Call { callee: f, args } if f == callee && args.len() == 2)
            {
                return None;
            }
            part.name
        };
        let mut ranges = [false; 2];
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            if one.library != Some(lib)
                || one.templates != 2
                || sig.variadic
                || usize::from(sig.required) != sig.params.len()
            {
                return None;
            }
            match sig.params[..] {
                [a, b, p]
                    if !set.complete
                        && a == b
                        && a == sig.result
                        && self.types.kind(a.id) == TyKind::Parameter(0)
                        && self.types.kind(p.id) == TyKind::Parameter(1) => {}
                [a, p] => {
                    let (range, Some(Binding::Lvalue)) = self.types.referred(a) else { return None };
                    if self.types.kind(range.id) != TyKind::Parameter(0)
                        || self.types.kind(p.id) != TyKind::Parameter(1)
                        || set.complete && sig.result != QTy::BOOL
                    {
                        return None;
                    }
                    ranges[usize::from(range.constant)] = true;
                }
                _ => return None,
            }
        }
        let parts = super::Parts { names: [symbol; 2], types: [Some(first.ty), None], ..super::Parts::default() };
        (ranges == [!set.complete, true] && self.range_element(first).is_no())
            .then_some(Problem::Other { kind: &super::UNSATISFIED, parts })
    }
}

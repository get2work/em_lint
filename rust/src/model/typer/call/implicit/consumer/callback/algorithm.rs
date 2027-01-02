use std::rc::Rc;

use super::{
    Binding, Candidate, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Kind, LibraryName, List, Literal, Live,
    Number, Op, Overloads, Parts, Problem, QTy, Start, StmtKind, Symbol, TyKind, TypeNode, TypeNodeId, Typer, Value,
    TUPLE_PROJECTION,
};
use crate::model::problem::Callee;
use crate::model::program::Program;
use crate::model::typer::{Call, Choice, Init, Shape};

static OUTSIDE_COMPARISON: Kind = Kind {
    rule: "undeclared",
    text: "`{name}` is not in scope in this comparator; qualify the enumerator or declare the value",
    live: &[Live::Always],
    silent: None,
};
static ACCUMULATOR: Kind = Kind {
    rule: "convert",
    text: "`std::accumulate` cannot assign the sum of type {type} to its {type2} accumulator",
    live: &[Live::Always],
    silent: None,
};
static TUPLE_ORDER: Kind = Kind {
    rule: "operand",
    text: "`std::sort` cannot use `<` on {type} in this generic comparator; compare the keys instead",
    live: &[Live::Always],
    silent: None,
};
static DECOMPOSE: Kind = Kind {
    rule: "convert",
    text: "the comparator cannot decompose `{name}` as {type}; the tuple members come from different classes",
    live: &[Live::Always],
    silent: None,
};
static UNDEDUCED_INPUT: Kind = Kind {
    rule: "call-type",
    text: "`std::{name2}` cannot deduce the type of `{name}` in this callback; write the parameter type",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    fn algorithm_signature(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        args: &[Value],
        picked: Candidate,
    ) -> Option<&'static str> {
        let lib @ LibraryName::Function(k) = picked.library? else { return None };
        let name = self.library.function_name(k);
        match (name, args.len(), set.complete) {
            ("std::sort" | "std::accumulate", 3, true) => {}
            ("std::find_if", 3, false)
                if set.list.len() == 3 && crate::api::function(name)?.ranges == [(2, Some(3))] => {}
            ("std::transform", 2, false)
                if set.list.len() == 1 && crate::api::function(name)?.ranges == [(2, Some(2))] => {}
            _ => return None,
        }
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [space, part] = p.path(path) else { return None };
        if space.name != Symbol::STD
            || p.found(callee, &self.library) != Found::Library(lib)
            || p.find(&[space.name, part.name], false, scope, u32::MAX, &self.library) != Found::Library(lib)
            || self.context.after_exit
            || self.instances.active_default.is_some()
        {
            return None;
        }
        let mut matching = None;
        for &one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            if one.library != Some(lib)
                || one.decl.is_some()
                || one.on_object
                || one.first != 0
                || sig.variadic
                || usize::from(sig.required) != sig.params.len()
            {
                return None;
            }
            if sig.params.len() == args.len() && matching.replace(one).is_some() {
                return None;
            }
        }
        let one = matching?;
        if name == "std::find_if" {
            let pattern = self.types.signature(one.signature);
            let [it, end, pred] = pattern.params[..] else { return None };
            if it != end
                || it != pattern.result
                || self.types.kind(it.id) != TyKind::Parameter(0)
                || self.types.kind(pred.id) != TyKind::Parameter(1)
            {
                return None;
            }
        }
        if one.templates != 2 || picked.templates != 0 || self.deduce(&one, &[], args).yes()? != picked.signature {
            return None;
        }
        let sig = Rc::clone(self.types.signature(picked.signature));
        for (arg, &param) in args.iter().zip(sig.params.iter()) {
            if !self.argument_sequence(arg, param, Init::Argument).yes()?.is_exact() {
                return None;
            }
        }
        Some(name)
    }

    fn algorithm_vector(&self, vector: Value) -> Option<(DeclId, TypeNodeId, QTy)> {
        let p = &self.program;
        let source = vector.expr?;
        let ExprKind::Name { scope, .. } = p.expr_kind(source) else { return None };
        let Found::Decl(id) = p.found(source, &self.library) else { return None };
        let v = p.decl(id);
        let TypeNode::Named { path, scope: written } = p.node(v.ty?) else { return None };
        let [space, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, written, &self.library) else { return None };
        let TyKind::Class(_, args) = self.types.kind(vector.ty.id) else { return None };
        let [item] = self.types.args(args)[..] else { return None };
        let types = part.args?;
        let node = p.list(types).next()?;
        let TypeNode::Named { path: element, scope: origin } = p.node(node) else { return None };
        if matches!(p.find_path(element, origin, &self.library), Found::Decl(alias) if p.decl(alias).kind == DeclKind::Alias)
        {
            return None;
        }
        (v.kind == DeclKind::Variable
            && v.live == Live::Always
            && v.flags == Flags::default()
            && v.at < self.start(source)
            && (v.scope == scope || v.scope == Program::FILE)
            && p.scope_of(v.scope).named(v.name).eq([id])
            && p.find(&[v.name], false, scope, u32::MAX, &self.library) == Found::Decl(id)
            && self.is_open_name(source)
            && !path.global
            && space.name == Symbol::STD
            && space.args.is_none()
            && types.len() == 1
            && self.library.type_name(k) == "std::vector"
            && self.is_vector(vector.ty)
            && !vector.ty.constant
            && !item.constant
            && !self.is_open(item))
        .then_some((id, node, item))
    }

    fn callback_parameter(&self, param: DeclId) -> Option<TypeNodeId> {
        let p = &self.program;
        let decl = p.decl(param);
        let node = decl.ty?;
        (decl.name != Symbol::NONE
            && decl.init == Start::None
            && !decl.flags.has(Flags::PACK)
            && !p.constrained.contains_key(&node))
        .then_some(node)
    }

    fn const_auto_input(&self, param: DeclId) -> Option<()> {
        let p = &self.program;
        let TypeNode::Reference(inner, Binding::Lvalue) = p.node(self.callback_parameter(param)?) else { return None };
        let TypeNode::Const(leaf) = p.node(inner) else { return None };
        (p.node(leaf) == TypeNode::Auto && !p.constrained.contains_key(&leaf)).then_some(())
    }

    fn callback_use(&self, expr: ExprId, param: DeclId) -> bool {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return false };
        !path.global
            && matches!(p.path(path), [part] if part.args.is_none())
            && p.found(expr, &self.library) == Found::Decl(param)
    }

    pub(in crate::model::typer::call::implicit::consumer) fn algorithm_obligation(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        args: &[Value],
        picked: Candidate,
    ) -> Option<(u32, Problem)> {
        let name = self.algorithm_signature(callee, set, args, picked)?;
        let sig = Rc::clone(self.types.signature(picked.signature));
        let callback = args.last()?;
        let source = callback.expr?;
        let at = self.start(source);
        if name == "std::accumulate" {
            let [first, last, initial] = args else { return None };
            if sig.params[..] != [first.ty, last.ty, sig.result] || sig.result != self.decayed_type(initial.ty) {
                return None;
            }
            return Some((at, self.accumulator_assignment(first, last, initial, sig.result)?));
        }
        let id = self.callback_source(callee, callback)?;
        let p = &self.program;
        let lambda = *p.decl(id);
        if sig.params.last() != Some(&callback.ty) {
            return None;
        }
        if name == "std::transform" {
            let [vector, _] = args else { return None };
            if self.types.referred(sig.params[0]) != (vector.ty.with_const(true), Some(Binding::Lvalue))
                || p.expr_kind(source) != ExprKind::Lambda(id)
                || lambda.params.len() != 1
            {
                return None;
            }
            let param = p.list(lambda.params).next()?;
            let [one] = set.list[..] else { return None };
            return self.transform_input(*vector, param, one, callback.ty);
        }
        let [start, end, _] = args else { return None };
        let result = if name == "std::sort" { QTy::VOID } else { start.ty };
        if start.ty != end.ty
            || sig.params[..2] != [start.ty, end.ty]
            || lambda.live != Live::WhenInstantiated
            || sig.result != result
        {
            return None;
        }
        let vector = self.vector_endpoint(start, Symbol::BEGIN)?;
        let (owner, node, item) = self.algorithm_vector(vector)?;
        if self.vector_range(start, end)? != owner {
            return None;
        }
        let tuple = self.tuple_vector(owner, vector.ty).is_some();
        if tuple && self.name_count(self.tuple_parameter(node)?) != 1 {
            return None;
        }
        let first = p.list(lambda.params).next()?;
        self.const_auto_input(first)?;
        let parts = Parts { names: [p.decl(first).name; 2], types: [Some(item), None], ..Parts::default() };
        if name == "std::find_if" && lambda.params.len() == 1 && tuple {
            let StmtKind::Return(Some(test)) = self.single_statement(lambda.body?)? else { return None };
            let ExprKind::Binary { op: Op::Equal, left, right } = p.expr_kind(test) else { return None };
            self.tuple_get(left, first)?;
            return self.integer_literal(right).then_some((at, Problem::Other { kind: &TUPLE_PROJECTION, parts }));
        }
        if name != "std::sort" || lambda.params.len() != 2 {
            return None;
        }
        let second = p.list(lambda.params).last()?;
        self.const_auto_input(second)?;
        let StmtKind::Block(body) = p.stmt_kind(lambda.body?) else { return None };
        let StmtKind::Return(Some(test)) = p.stmt_kind(p.list(body).last()?) else { return None };
        let ExprKind::Binary { op: Op::Less, left, right } = p.expr_kind(test) else { return None };
        if tuple {
            if self.written_operators(Op::Less) != 0 || self.written_operators(Op::Spaceship) != 0 {
                return None;
            }
            if body.len() == 1 && self.callback_use(left, first) && self.callback_use(right, second) {
                self.tuple_order(item)?;
                return Some((at, Problem::Other { kind: &TUPLE_ORDER, parts }));
            }
            self.compared_bindings(body, [(first, left), (second, right)])?;
            return Some((at, Problem::Other { kind: &DECOMPOSE, parts }));
        }
        if body.len() != 1 {
            return None;
        }
        if p.expr_kind(source) == ExprKind::Lambda(id) && self.callback_use(right, second) {
            return Some((at, self.outside_comparison(item, left)?));
        }
        if !self.is_of(item, "std::string") {
            return None;
        }
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
        if self.library.type_name(k) != "std::string" {
            return None;
        }
        for (expr, param) in [(left, first), (right, second)] {
            let (args, None) = self.standard_operand(expr, "std::size")? else { return None };
            if args.len() != 1 || !self.callback_use(p.list(args).next()?, param) {
                return None;
            }
        }
        let names = [p.decl(first).name, p.tokens.names.find("size")?];
        Some((at, Problem::Other { kind: &UNDEDUCED_INPUT, parts: Parts { names, ..Parts::default() } }))
    }

    fn outside_comparison(&self, item: QTy, expr: ExprId) -> Option<Problem> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        if self.name_count(part.name) != 1
            || !self.is_undeclared(expr)
            || p.found(expr, &self.library) != Found::Nothing
            || !self.checked_call(expr)
        {
            return None;
        }
        self.library.namespace_enumerator(p.tokens.names.text(part.name))?;
        if item != QTy::INT64 {
            self.forwarding_record(item)?;
        }
        let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
        Some(Problem::Other { kind: &OUTSIDE_COMPARISON, parts })
    }

    fn tuple_order(&mut self, item: QTy) -> Option<()> {
        let set = self.operators(Op::Less, item, Some(item));
        let TyKind::Class(tuple, _) = self.types.kind(item.id) else { return None };
        if !set.complete || set.list.is_empty() {
            return None;
        }
        for one in set.list.iter() {
            let LibraryName::Function(k) = one.library? else { return None };
            let sig = self.types.signature(one.signature);
            if self.library.function_name(k) != "std::operator<" || one.on_object || sig.variadic
                || sig.params.len() != 2 || !sig.params.iter().any(|&arg| {
                    matches!(self.types.kind(self.types.referred(arg).0.id), TyKind::Class(owner, _) if owner != tuple)
                })
            {
                return None;
            }
        }
        Some(())
    }

    fn compared_bindings(&self, body: List, comparisons: [(DeclId, ExprId); 2]) -> Option<()> {
        let p = &self.program;
        if body.len() != 3 {
            return None;
        }
        for (stmt, (param, read)) in p.list(body).zip(comparisons) {
            let StmtKind::Bindings { locals, value } = p.stmt_kind(stmt) else { return None };
            let local = p.list(locals).next()?;
            if !self.callback_use(value, param)
                || locals.len() != 2
                || p.node(p.decl(local).ty?) != TypeNode::Auto
                || !p.list(locals).any(|id| self.callback_use(read, id))
            {
                return None;
            }
        }
        Some(())
    }

    fn transform_input(
        &mut self,
        vector: Value,
        param: DeclId,
        one: Candidate,
        callback: QTy,
    ) -> Option<(u32, Problem)> {
        let (owner, node, item) = self.algorithm_vector(vector)?;
        let p = &self.program;
        let ty = self.callback_parameter(param)?;
        if item == QTy::INT32 {
            let integer = |id| {
                matches!(p.node(id), TypeNode::Named { path, .. }
                if !path.global && matches!(p.path(path), [part] if part.name == Symbol::INT32 && part.args.is_none()))
            };
            if !integer(node) || !(p.node(ty) == TypeNode::Auto || integer(ty)) {
                return None;
            }
        } else {
            self.tuple_vector(owner, vector.ty)?;
            let TypeNode::Reference(inner, Binding::Lvalue) = p.node(ty) else { return None };
            let TypeNode::Const(tuple) = p.node(inner) else { return None };
            self.tuple_parameter(tuple)?;
        }
        // The library model erases transform's fixed vector element, not its callback type.
        let concrete = self.types.substitute_signature(one.signature, &[QTy::INT64, callback]);
        let [to, target] = self.types.signature(concrete).params[..] else { return None };
        let (wanted, Some(Binding::Lvalue)) = self.types.referred(to) else { return None };
        let TyKind::Class(_, args) = self.types.kind(wanted.id) else { return None };
        if !wanted.constant
            || !self.is_vector(wanted)
            || self.types.args(args)[..] != [QTy::INT64]
            || target != callback
            || !self.convert(&vector, to, Init::Argument).is_no()
        {
            return None;
        }
        let problem = Problem::Argument {
            callee: Callee::Library(one.library?),
            member: Symbol::NONE,
            index: 0,
            param: Symbol::NONE,
            from: vector.ty,
            to,
        };
        Some((self.start(vector.expr?), problem))
    }

    fn accumulator_assignment(&mut self, first: &Value, last: &Value, initial: &Value, to: QTy) -> Option<Problem> {
        let vector = self.vector_endpoint(first, Symbol::BEGIN)?;
        let (owner, _, item) = self.algorithm_vector(vector)?;
        if self.vector_range(first, last)? != owner
            || first.ty != last.ty
            || !self.is_of(item, "std::string")
            || self.written_operators(Op::Plus) != 0
        {
            return None;
        }
        match self.program.expr_kind(initial.expr?) {
            ExprKind::Literal(Literal::Number(Number::Int32, Some(_))) if to == QTy::INT32 => {}
            ExprKind::Literal(Literal::Text { wide: false, .. }) if matches!(self.types.kind(to.id), TyKind::Pointer(of) if of.constant && self.number_of(of) == Some(Number::Char)) =>
                {}
            _ => return None,
        }
        let adds = self.operators(Op::Plus, to, Some(item));
        if !adds.complete {
            return None;
        }
        let args = [Value::object(to, Shape::Name), Value::object(item, Shape::Pointee)];
        let call = Call { object: None, explicit: &[], args: &args, how: Init::Argument };
        let Choice::One { candidate, result } = self.choose(&adds, call) else { return None };
        let LibraryName::Function(k) = candidate.library? else { return None };
        let [a, b] = self.types.signature(candidate.signature).params[..] else { return None };
        if self.library.function_name(k) != "std::operator+"
            || candidate.templates != 0
            || result != item
            || self.types.referred(b) != (item.with_const(true), Some(Binding::Lvalue))
            || !self.argument_sequence(&args[0], a, Init::Argument).yes()?.is_certain()
            || !self.argument_sequence(&args[1], b, Init::Argument).yes()?.is_exact()
            || !self.convert(&Value::temporary(result, Shape::Computed), to, Init::Assign).is_no()
        {
            return None;
        }
        let parts = Parts { types: [Some(result), Some(to)], ..Parts::default() };
        Some(Problem::Other { kind: &ACCUMULATOR, parts })
    }

    pub(in crate::model::typer::call::implicit::consumer) fn void_format(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        arg: &Value,
    ) -> Option<(u32, Problem)> {
        let p = &self.program;
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        if self.library.function_name(k) != "std::format"
            || self.is_open_name(callee)
            || self.context.after_exit
            || self.instances.active_default.is_some()
            || p.found(callee, &self.library) != Found::Library(lib)
        {
            return None;
        }
        let expr = arg.expr?;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let f = p.decl(id);
        if !args.is_empty()
            || !self.checked_call(callee)
            || !self.is_open_name(callee)
            || f.scope != Program::FILE
            || f.flags != Flags::default()
            || !f.params.is_empty()
            || !p.scope_of(f.scope).named(f.name).eq([id])
            || p.may_find_by_argument(f.name, None)
            || self.library.has_function_somewhere(p.tokens.names.text(f.name))
            || self.types.signature(self.single_function(callee)?).result != QTy::VOID
            || self.selected_function(callee, &[])? != id
        {
            return None;
        }
        for one in set.list.iter() {
            let to = *self.types.signature(one.signature).params.first()?;
            let (text, Some(Binding::Lvalue)) = self.types.referred(to) else { return None };
            if one.library != Some(lib)
                || !text.constant
                || !self.is_of(text, "std::string")
                || !self.convert(arg, to, Init::Argument).is_no()
            {
                return None;
            }
        }
        Some((self.start(expr), Problem::VoidValue))
    }

    pub(super) fn formatted_invocation(&self, f: DeclId, id: DeclId, source: ExprId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let lambda = p.decl(id);
        let param = p.list(lambda.params).next()?;
        self.const_auto_input(param)?;
        let StmtKind::Expr(call) = self.single_statement(lambda.body?)? else { return None };
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        if self.context.after_exit
            || !self.plain_parameters(f, false)
            || p.decl(f).flags != Flags::default()
            || lambda.live != Live::WhenInstantiated
            || lambda.params.len() != 1
            || p.expr_kind(source) != ExprKind::Lambda(id)
            || path.global
            || part.args.is_some()
            || args.len() != 1
            || self.library.function_name(k) != "println"
            || p.reaches(scope, |scope| p.scope_of(scope).named(part.name).next().is_some())
            || p.may_find_by_argument(part.name, None)
        {
            return None;
        }
        let (args, None) = self.standard_operand(p.list(args).next()?, "std::format")? else { return None };
        if args.len() != 2
            || !matches!(p.expr_kind(p.list(args).next()?), ExprKind::Literal(Literal::Text { wide: false, .. }))
            || !self.callback_use(p.list(args).last()?, param)
        {
            return None;
        }
        let parts = Parts { names: [p.decl(param).name, p.tokens.names.find("format")?], ..Parts::default() };
        Some((self.start(source), Problem::Other { kind: &UNDEDUCED_INPUT, parts }))
    }
}

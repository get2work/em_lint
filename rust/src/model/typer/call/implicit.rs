mod components;
mod consumer;
mod producer;

use super::{Call, Init, Member, Place, Several, Shape, Start, Typer, Value};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Kind, Parts, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, StmtKind, TypeNode};
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

static LOOP_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text: "`{name}` deduces {type} for `{name2}`, but the loop binding is {type2}; write out the range type instead of its alias",
    live: &[Live::Always],
    silent: None,
};
static UNDEDUCED: Kind = Kind {
    rule: "call-type",
    text: "`{name}` cannot deduce the type of argument {number} here; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn implicit_argument(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<(u32, Problem)> {
        if set.list.is_empty() && !set.complete && call.object.is_none() && call.explicit.is_empty() {
            if call.args.iter().any(|arg| self.is_open(arg.ty)) {
                return None;
            }
            if let Some(name) = self.plain_pack(callee) {
                let index = call.args.iter().position(|arg| self.missing_input(arg))?;
                let parts = Parts { names: [name; 2], numbers: [index as i64 + 1, 0], ..Parts::default() };
                return Some((self.start(callee), Problem::Other { kind: &UNDEDUCED, parts }));
            }
        }
        let first = set.list.first()?;
        let function = match first.library {
            Some(LibraryName::Function(k)) => Some(self.library.function_name(k)),
            None => None,
            _ => return None,
        };
        if call.object.is_none() && call.explicit.is_empty() && !set.complete {
            if let Some(problem) = self.missing_receiver(callee, set, call.args) {
                return Some((self.start(callee), problem));
            }
        }
        if call.object.is_none() && call.explicit.is_empty() && set.complete {
            if let ([one], [begin, end, input]) = (&set.list[..], call.args) {
                if let Some(name) = self.independent_input(callee, one, begin, end, input) {
                    let parts = Parts { names: [name; 2], numbers: [3, 0], ..Parts::default() };
                    return Some((self.start(callee), Problem::Other { kind: &UNDEDUCED, parts }));
                }
            }
            let refusal = match (function, call.args) {
                (Some("std::max"), [a, b]) if set.list.iter().all(|one| one.library == first.library) => {
                    self.paired_arguments(callee, first, a, b)
                }
                (None, [a, b]) if set.list.len() == 1 && (1..=2).contains(&first.templates) => {
                    self.paired_arguments(callee, first, a, b)
                }
                (None, [arg]) if set.list.len() == 1 && (1..=2).contains(&first.templates) => self
                    .moved_scalar(callee, first, arg)
                    .or_else(|| self.setter_copy(callee, first, arg).map(Callee::Script)),
                _ => None,
            };
            if let Some(target) = refusal {
                let problem =
                    Problem::NoOverload { callee: target, member: Symbol::NONE, given: call.args.len() as u16 };
                return Some((self.start(callee), problem));
            }
            if let [one] = &set.list[..] {
                if let Some(problem) = self.copied_argument(callee, one, call.args) {
                    return Some(problem);
                }
                if let Some(refusal) = self.empty_reference_argument(callee, one, call.args) {
                    return Some(refusal);
                }
                if let Some(name) = self.lost_before_defaults(callee, one, call.args) {
                    let parts = Parts { names: [name; 2], numbers: [1, 0], ..Parts::default() };
                    return Some((self.start(callee), Problem::Other { kind: &UNDEDUCED, parts }));
                }
                if let Some(problem) = self.defaulted_argument(callee, one, call.args) {
                    return Some(problem);
                }
                if let Some((name, index)) = self.missing_source(callee, one, call.args) {
                    let parts = Parts { names: [name; 2], numbers: [index as i64 + 1, 0], ..Parts::default() };
                    return Some((self.start(callee), Problem::Other { kind: &UNDEDUCED, parts }));
                }
            }
        }
        let skip = match function {
            Some("std::format")
                if call.args.len() > 1 && call.args[0].shape == Shape::Literal && !self.is_open(call.args[0].ty) =>
            {
                1
            }
            Some("std::make_pair") if call.args.len() == 2 => 0,
            Some("std::make_tuple") => 0,
            None if set.complete && set.list.len() == 1 && first.templates == 1 && call.args.len() == 1 => 0,
            _ => return None,
        };
        if call.object.is_some()
            || call.args.is_empty()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.class.is_some()
            || self.program.extent != Extent::Whole
        {
            return None;
        }
        let caller = self.program.decl(self.context.function?);
        if caller.kind != DeclKind::Function
            || caller.scope != Program::FILE
            || caller.live != Live::Always
            || caller.body.is_none()
            || !caller.templates.is_empty()
            || caller.flags.has(Flags::SPECIALIZED)
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let part = *self.program.path(path).last()?;
        if part.args.is_some() || path.global {
            return None;
        }
        let file = self.program.scope_of(Program::FILE);
        let main = self.program.tokens.names.find("main")?;
        let entry = self.program.decl(file.named(main).next()?);
        if entry.kind != DeclKind::Function
            || entry.body.is_none()
            || !entry.templates.is_empty()
            || self.program.reaches(scope, |id| {
                let here = self.program.scope_of(id);
                here.unsure
                    || here.kind == ScopeKind::Class
                    || first.library.is_some() && here.named(Symbol::STD).next().is_some()
                    || here.opened.iter().any(|&(space, at)| {
                        if at == ARGUMENT_DEPENDENT {
                            return false;
                        }
                        let opened = self.program.scope_of(space);
                        let Some(owner) = opened.owner else { return true };
                        let name = self.program.decl(owner).name;
                        function != Some("std::format")
                            || opened.unsure
                            || opened.decls().next().is_some()
                            || file.named(name).next().is_some()
                            || !matches!(
                                self.library.find(self.program.tokens.names.text(name)),
                                Some(LibraryName::Namespace(_))
                            )
                    })
            })
        {
            return None;
        }
        if let Some(target) = first.library {
            if !matches!(self.program.path(path), [space, _] if space.name == Symbol::STD)
                || self.program.found(callee, &self.library) != Found::Library(target)
                || !set.list.iter().all(|one| one.library == first.library)
            {
                return None;
            }
        } else {
            let [arg] = call.args else { return None };
            let [pattern] = self.types.signature(first.signature).params[..] else { return None };
            let id = first.decl?;
            if self.program.path(path).len() != 1
                || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            {
                return None;
            }
            let param = self.simple_template(id, part.name, 1, 1)?;
            if let Some(default) = param.ty {
                if self.is_open(arg.ty) {
                    return None;
                }
                let TypeNode::Named { path, .. } = self.program.node(default) else { return None };
                let [part] = self.program.path(path) else { return None };
                if part.args.is_some() || Number::named(self.program.tokens.names.text(part.name)).is_none() {
                    return None;
                }
                return self.fixed_argument(id, pattern, arg);
            }
            let (ty, binding) = self.types.referred(pattern);
            let by_ref = binding == Some(Binding::Lvalue) && ty.constant && arg.shape == Shape::Index;
            if !matches!(self.types.kind(ty.id), TyKind::Parameter(0)) || binding.is_some() && !by_ref {
                return None;
            }
        }
        if let Some(target @ ("std::make_pair" | "std::format")) = function {
            if let Some(issue) = self.component_argument(callee, target, set, call) {
                return Some(self.statement_issue(issue, issue.0));
            }
        }
        if function == Some("std::format")
            && call.args[0].expr.is_some_and(|e| {
                matches!(self.program.expr_kind(e), ExprKind::Literal(Literal::Text { wide: false, .. }))
            })
            && self.formatted_binding(callee, &call.args[skip..]).is_some()
        {
            let parts = Parts { names: [part.name; 2], numbers: [2, 0], ..Parts::default() };
            return Some((part.at, Problem::Other { kind: &UNDEDUCED, parts }));
        }
        let mut lost = None;
        for (index, arg) in call.args.iter().enumerate().skip(skip) {
            if lost.is_some() && !self.is_open(arg.ty) {
                continue;
            }
            let expr = arg.expr?;
            let at = if function != Some("std::make_tuple") && self.lost_member(expr).is_some() {
                part.at
            } else if self.is_open(arg.ty) {
                return None;
            } else if function.is_none()
                && self.checked_call(callee)
                && self.plain_parameters(first.decl?, false)
                && self.lost_source(expr, arg.ty)
            {
                part.at
            } else if self.loses_type(arg) {
                self.start(expr)
            } else if matches!(function, Some("std::make_pair" | "std::make_tuple")) && self.untyped_list(expr)
                || function == Some("std::format") && self.operator_argument(expr, arg.ty)
            {
                part.at
            } else {
                continue;
            };
            lost.get_or_insert((index, at));
        }
        let (index, at) = lost?;
        let parts = Parts { names: [part.name; 2], numbers: [index as i64 + 1, 0], ..Parts::default() };
        Some((at, Problem::Other { kind: &UNDEDUCED, parts }))
    }

    pub(super) fn undeduced_lambda_field(&mut self, callee: ExprId, lambda: DeclId, args: &[Value]) -> Option<Problem> {
        let [arg] = args else { return None };
        let expr = arg.expr?;
        let ExprKind::Conditional { test, yes, no } = self.program.expr_kind(expr) else { return None };
        if !arg.ty.is_unknown()
            || self.instances.querying
            || self.asked != 0
            || self.context.behind_return
            || !self.checked_call(callee)
            || self.local_number(test) != Some(QTy::number(Number::Bool))
            || !self.is_local_name(yes)
            || !self.is_local_name(no)
            || !self.is_local_name(callee)
        {
            return None;
        }
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
        let local = *self.program.decl(id);
        let Start::Value(init) = local.init else { return None };
        let decl = self.program.decl(lambda);
        if self.program.expr_kind(init) != ExprKind::Lambda(lambda)
            || self.program.node(local.ty?) != TypeNode::Auto
            || !decl.inits.is_empty()
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
            || decl.params.len() != 1
        {
            return None;
        }
        let param = self.program.list(decl.params).next()?;
        let parameter = self.program.decl(param);
        let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(parameter.ty?) else { return None };
        let StmtKind::Block(body) = self.program.stmt_kind(decl.body?) else { return None };
        let stmt = self.program.list(body).next().filter(|_| body.len() == 1)?;
        let StmtKind::Return(Some(value)) = self.program.stmt_kind(stmt) else { return None };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(value) else { return None };
        let &[field] = self.program.path(path) else { return None };
        if self.program.node(inner) != TypeNode::Auto
            || self.program.constrained.contains_key(&inner)
            || parameter.flags != Flags::default()
            || parameter.init != Start::None
            || field.args.is_some()
            || self.program.found(base, &self.library) != Found::Decl(param)
        {
            return None;
        }
        let (a, b, parent) = self.sibling_arms(expr)?;
        let owner = self.class_of(parent)?.0;
        for ty in [a, b] {
            let member = self.public_field(&Value::object(ty, Shape::Name), field.name, false)?;
            if ty.constant || self.program.scope_of(member.scope).owner != Some(owner) {
                return None;
            }
        }
        let parts = Parts { names: [local.name; 2], numbers: [1, 0], ..Parts::default() };
        Some(Problem::Other { kind: &UNDEDUCED, parts })
    }

    fn copied_argument(&mut self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<(u32, Problem)> {
        let id = one.decl?;
        let [arg] = args else { return None };
        let [to] = self.types.signature(one.signature).params[..] else { return None };
        let function = *self.program.decl(id);
        let text_ref = matches!(self.types.kind(to.id), TyKind::Reference(of, Binding::Lvalue)
            if of.constant && self.is_of(of, "std::string") && arg.ty == QTy::INT32.with_const(true));
        if !(text_ref || matches!(self.types.kind(to.id), TyKind::Pointer(_) | TyKind::Class(Owner::Library(_), _)))
            || one.templates != 0
            || function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.constraint.is_some()
            || self.context.behind_return
            || self.instances.querying
            || self.single_function(callee) != Some(one.signature)
            || !self.checked_call(callee)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.program.may_find_by_argument(function.name, None)
            || self.has_library_function(function.name)
            || self.is_loosely_typed(arg, false)
        {
            return None;
        }
        if !self.refuses_parameter_copy(to, arg) {
            self.closed_integer_argument(callee, id, arg, to)?;
        }
        let param = self.program.decl(self.program.list(function.params).next()?).name;
        let problem =
            Problem::Argument { callee: Callee::Script(id), member: Symbol::NONE, index: 0, param, from: arg.ty, to };
        Some((self.start(arg.expr?), problem))
    }

    fn empty_reference_argument(&self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<(u32, Problem)> {
        let target = one.library?;
        let sig = self.types.signature(one.signature);
        if one.templates != 0 || sig.variadic || sig.params.len() != args.len() || self.context.behind_return {
            return None;
        }
        for (arg, &to) in args.iter().zip(&sig.params) {
            let (ty, Some(Binding::Lvalue)) = self.types.referred(to) else { continue };
            if ty.constant || !self.is_value_of_host(ty) || self.is_open(ty) {
                continue;
            }
            let expr = arg.expr?;
            let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { continue };
            let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
            let &[part] = self.program.path(path) else { return None };
            if items.is_empty()
                && self.checked_call(callee)
                && self.program.found(callee, &self.library) == Found::Library(target)
                && self.program.scope_of(Program::FILE).named(part.name).next().is_none()
                && !self.program.may_find_by_argument(part.name, None)
            {
                return Some((self.start(expr), Problem::BindTemporary { to }));
            }
        }
        None
    }

    fn lost_before_defaults(&mut self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<Symbol> {
        let [arg] = args else { return None };
        let id = one.decl?;
        let sig = self.types.signature(one.signature);
        if one.templates != 1
            || one.first != 0
            || sig.required != 1
            || sig.params.len() <= 1
            || sig.variadic
            || self.types.kind(sig.params[0].id) != TyKind::Parameter(0)
            || sig.params[1..].iter().any(|&ty| self.is_open(ty))
            || self.number_of(arg.ty).is_none()
            || !self.checked_call(callee)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
        {
            return None;
        }
        let name = self.program.decl(id).name;
        if self.simple_template(id, name, 1, sig.params.len())?.ty.is_some() {
            return None;
        }
        self.overloaded_result(arg.expr?).then_some(name)
    }

    fn defaulted_argument(&mut self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<(u32, Problem)> {
        let id = one.decl.filter(|_| one.templates > 0 && one.first == 0)?;
        let function = *self.program.decl(id);
        let last = self.program.list(function.templates).last()?;
        let default = self.program.decl(last);
        let signature = self.types.signature(one.signature);
        if default.ty.is_none()
            || default.kind != DeclKind::TypeParameter
            || signature.variadic
            || signature.required as usize != args.len()
            || !self.checked_call(callee)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.is_constrained(one)
            || self.has_follower(one)
            || !self.program.list(function.templates).all(|param| {
                let decl = self.program.decl(param);
                decl.kind == DeclKind::TypeParameter && decl.templates.is_empty() && !decl.flags.has(Flags::PACK)
            })
            || args.iter().any(|arg| self.is_open(arg.ty) || self.is_loosely_typed(arg, true))
        {
            return None;
        }
        self.simple_template(id, function.name, one.templates.into(), args.len())?;
        let complete = self.with_type_defaults(one, args)?;
        let params = self.types.signature(complete).params.clone();
        for (index, (&to, arg)) in params.iter().zip(args).enumerate() {
            if self.number_of(to).is_none() {
                continue;
            }
            match self.types.kind(arg.ty.id) {
                TyKind::Class(Owner::Script(class), _) if self.gives_nothing(class) && arg.shape == Shape::Name => {}
                TyKind::Array(..) if arg.shape == Shape::Literal => {}
                _ => continue,
            }
            if self.convert(arg, to, Init::Argument).is_no() {
                let callee = Callee::Script(id);
                let param = self.program.decl(self.program.list(function.params).nth(index)?).name;
                let index = u16::try_from(index).ok()?;
                let problem = Problem::Argument { callee, member: Symbol::NONE, index, param, from: arg.ty, to };
                return Some((self.start(arg.expr?), problem));
            }
        }
        None
    }

    fn plain_pack(&mut self, callee: ExprId) -> Option<Symbol> {
        let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let function = *self.program.decl(id);
        let first = self.program.list(function.templates).next()?;
        let template = *self.program.decl(first);
        if function.templates.len() != 1
            || function.params.len() != 1
            || function.scope != Program::FILE
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.flags.has(Flags::SPECIALIZED)
            || function.constraint.is_some()
            || template.constraint.is_some()
            || !template.flags.has(Flags::PACK)
            || !self.checked_call(callee)
            || template.kind != DeclKind::TypeParameter
            || !template.templates.is_empty()
            || self.returns_several(id)
            || self.program.scope_of(function.scope).named(function.name).count() != 1
            || self.program.may_find_by_argument(function.name, None)
            || self.has_library_function(function.name)
        {
            return None;
        }
        let param = self.program.decl(self.program.list(function.params).next()?);
        let expanded = *self.program.expanded.get(&param.ty?)?;
        let TypeNode::Named { path, scope } = self.program.node(expanded) else { return None };
        (param.flags.has(Flags::PACK) && self.program.find_path(path, scope, &self.library) == Found::Decl(first))
            .then_some(function.name)
    }

    fn missing_input(&mut self, arg: &Value) -> bool {
        self.plain_property(arg).is_some() || arg.expr.is_some_and(|expr| self.delegate_text(expr))
    }

    fn captured_property(&self, callee: ExprId, arg: &Value) -> Option<()> {
        let lambda = self.context.lambda?;
        let closure = self.program.decl(lambda);
        let caller = self.program.decl(self.context.function?);
        let Found::Decl(id) = self.program.found(arg.expr?, &self.library) else { return None };
        let capture = self.program.decl(id);
        let Start::Value(init) = capture.init else { return None };
        let value = self.values[init.0 as usize]?;
        if capture.kind != DeclKind::Variable
            || Some(capture.scope) != closure.inner
            || self.program.node(capture.ty?) != TypeNode::Auto
            || !matches!(self.program.expr_kind(init), ExprKind::Member { arrow: false, .. })
            || self.plain_property(&value).is_none()
            || value.ty.id != arg.ty.id
            || self.number_of(arg.ty).is_none()
            || closure.live != Live::Always
            || !closure.templates.is_empty()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
            || !self.has_main()
            || self.context.class.is_some()
            || self.context.arguments.is_some()
            || self.context.live != Live::Always
            || caller.kind != DeclKind::Function
            || caller.scope != Program::FILE
            || !caller.templates.is_empty()
            || caller.flags.has(Flags::SPECIALIZED)
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        let block = self.program.scope_of(closure.scope);
        (block.kind == ScopeKind::Block && block.decls().any(|id| {
            let local = self.program.decl(id);
            local.kind == DeclKind::Variable
                && matches!(local.init, Start::Value(expr) if self.program.expr_kind(expr) == ExprKind::Lambda(lambda))
        }))
        .then_some(())
    }

    fn single_source(&mut self, callee: ExprId, one: &Candidate, arg: &Value) -> Option<Symbol> {
        let id = one.decl?;
        let captured = self.context.lambda.is_some();
        let sum = match self.program.expr_kind(arg.expr?) {
            ExprKind::Binary { op: Op::Plus, left, right } if !captured => Some((left, right)),
            ExprKind::Name { .. } if captured && one.templates == 1 => None,
            _ => return None,
        };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let [param] = self.types.signature(one.signature).params[..] else { return None };
        if path.global
            || part.args.is_some()
            || self.context.behind_return
            || self.asked != 0
            || self.instances.querying
            || self.types.signature(one.signature).required != 1
            || one.first != 0
            || self.has_follower(one)
            || self.is_constrained(one)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.simple_template(id, part.name, one.templates.into(), 1)?.ty.is_some()
        {
            return None;
        }
        let Some((left, right)) = sum else {
            self.captured_property(callee, arg)?;
            return (self.plain_parameters(id, false)
                && !self.program.reaches(scope, |id| {
                    let here = self.program.scope_of(id);
                    here.unsure || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
                }))
            .then_some(part.name);
        };
        let (pattern, Some(Binding::Lvalue)) = self.types.referred(param) else { return None };
        let (class, slots) = self.class_of(pattern)?;
        let a = self.values[left.0 as usize]?;
        let b = self.values[right.0 as usize]?;
        let (actual, bound) = self.class_of(arg.ty)?;
        if !pattern.constant
            || actual != class
            || slots.len() != usize::from(one.templates)
            || slots.len() != bound.len()
            || self.is_open(arg.ty)
            || a.ty.id != arg.ty.id
            || b.ty.id != arg.ty.id
            || a.shape != Shape::Name
            || b.shape != Shape::Name
            || !self.checked_call(callee)
        {
            return None;
        }
        let function = *self.program.decl(id);
        let mut has_extent = false;
        for (index, template) in self.program.list(function.templates).enumerate() {
            let decl = self.program.decl(template);
            if self.types.kind(slots[index].id) != TyKind::Parameter(index as u16)
                || decl.init != Start::None
                || decl.flags.has(Flags::PACK)
                || !decl.templates.is_empty()
            {
                return None;
            }
            match (decl.kind, self.types.kind(bound[index].id)) {
                (DeclKind::TypeParameter, TyKind::Number(_)) if decl.ty.is_none() => {}
                (DeclKind::ValueParameter, TyKind::Constant(_)) => has_extent = true,
                _ => return None,
            }
        }
        if !has_extent
            || self.program.decl(class).scope != Program::FILE
            || self.program.is_specialised(class)
            || !self.program.bases_of(class).is_empty()
            || !self.has_no_conversions(a.ty)
        {
            return None;
        }
        let operators = self.operators(Op::Plus, a.ty, Some(b.ty));
        let [plus] = operators.list[..] else { return None };
        let operator = self.program.decl(plus.decl?);
        let signature = self.types.signature(plus.signature);
        if !operators.complete
            || plus.on_object
            || operator.body.is_none()
            || plus.templates != one.templates
            || operator.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED).with(Flags::DELETED).with(Flags::FRIEND))
            || self.is_constrained(&plus)
            || signature.required != 2
            || signature.params[..] != [param, param]
            || signature.result != pattern.without_const()
        {
            return None;
        }
        Some(function.name)
    }

    fn missing_source(&mut self, callee: ExprId, one: &Candidate, args: &[Value]) -> Option<(Symbol, usize)> {
        if one.templates == 0 || one.decl.is_none() {
            return None;
        }
        if let [arg] = args {
            return self.single_source(callee, one, arg).map(|name| (name, 0));
        }
        if args.is_empty() || args.iter().any(|arg| self.is_open(arg.ty)) {
            return None;
        }
        let missing: Vec<bool> = args.iter().map(|arg| self.missing_input(arg)).collect();
        if !missing.contains(&true) {
            return None;
        }
        let id = self.checked_template(callee, one, args.len())?;
        let function = self.program.decl(id);
        let params = &self.types.signature(one.signature).params;
        let mut supplied = vec![false; one.templates as usize];
        for (&param, &lost) in params.iter().zip(&missing) {
            let TyKind::Parameter(slot) = self.types.kind(param.id) else { return None };
            *supplied.get_mut(slot as usize)? |= !lost;
        }
        params.iter().enumerate().find_map(|(index, param)| {
            let TyKind::Parameter(slot) = self.types.kind(param.id) else { return None };
            (!supplied[slot as usize]).then_some((function.name, index))
        })
    }

    fn simple_template(&mut self, id: DeclId, name: Symbol, types: usize, count: usize) -> Option<&Decl> {
        let function = self.program.decl(id);
        let parameter = self.program.list(function.templates).next()?;
        let param = self.program.decl(parameter);
        if function.templates.len() != types
            || function.params.len() != count
            || function.scope != Program::FILE
            || function.name != name
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.constraint.is_some()
            || function.flags.has(Flags::VARIADIC)
            || function.flags.has(Flags::SPECIALIZED)
            || self.returns_several(id)
            || self.program.scope_of(Program::FILE).named(name).nth(1).is_some()
            || self.program.may_find_by_argument(name, None)
            || param.kind != DeclKind::TypeParameter
            || param.flags.has(Flags::PACK)
            || param.constraint.is_some()
            || !param.templates.is_empty()
            || param.init != Start::None
            || self.has_library_function(name)
        {
            return None;
        }
        Some(self.program.decl(parameter))
    }

    fn checked_template(&mut self, callee: ExprId, one: &Candidate, count: usize) -> Option<DeclId> {
        let id = one.decl?;
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let sig = self.types.signature(one.signature);
        if one.first != 0
            || sig.variadic
            || sig.params.len() != count
            || sig.required as usize != count
            || !self.checked_call(callee)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.has_follower(one)
            || self.simple_template(id, part.name, one.templates.into(), count)?.ty.is_some()
            || !self.required_types(id)
        {
            return None;
        }
        Some(id)
    }

    fn required_types(&self, id: DeclId) -> bool {
        self.program.list(self.program.decl(id).templates).all(|id| {
            let p = self.program.decl(id);
            p.kind == DeclKind::TypeParameter
                && p.constraint.is_none()
                && p.ty.is_none()
                && p.init == Start::None
                && !p.flags.has(Flags::PACK)
                && p.templates.is_empty()
        })
    }

    fn plain_parameters(&self, id: DeclId, reference: bool) -> bool {
        let function = self.program.decl(id);
        self.program.list(function.params).enumerate().all(|(k, id)| {
            let Some(node) = self.program.decl(id).ty else { return false };
            let node = if reference {
                let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(node) else { return false };
                let TypeNode::Const(ty) = self.program.node(inner) else { return false };
                ty
            } else {
                node
            };
            let TypeNode::Named { path, .. } = self.program.node(node) else { return false };
            let [part] = self.program.path(path) else { return false };
            let index = if function.templates.len() == 1 { 0 } else { k };
            let Some(param) = self.program.list(function.templates).nth(index) else { return false };
            !path.global && part.args.is_none() && self.program.decl(param).name == part.name
        })
    }

    fn move_source(&self, arg: &Value) -> Option<(ExprId, Value)> {
        let ExprKind::Call { callee: inner, args } = self.program.expr_kind(arg.expr?) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(inner) else { return None };
        if args.len() != 1
            || path.global
            || !matches!(self.program.path(path), [space, name] if space.name == Symbol::STD && name.args.is_none())
            || !matches!(self.program.found(inner, &self.library), Found::Library(LibraryName::Function(k)) if self.library.function_name(k) == "std::move")
        {
            return None;
        }
        let object = self.program.list::<ExprId>(args).next()?;
        Some((object, self.values[object.0 as usize]?))
    }

    pub(super) fn moved_reference_argument(&mut self, callee: ExprId, one: &Candidate, arg: &Value) -> Option<Value> {
        let id = one.decl?;
        let (object, value) = self.move_source(arg)?;
        let sig = self.types.signature(one.signature);
        let [param] = sig.params[..] else { return None };
        let (pattern, binding) = self.types.referred(param);
        let function = self.program.decl(id);
        if value.place != Place::Object
            || value.shape != Shape::Name
            || self.is_open(value.ty)
            || sig.variadic
            || function.scope != Program::FILE
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.constraint.is_some()
            || self.returns_several(id)
            || !self.checked_call(callee)
            || self.has_follower(one)
            || self.program.may_find_by_argument(function.name, None)
            || self.has_library_function(function.name)
        {
            return None;
        }
        match binding? {
            Binding::Lvalue
                if pattern.constant && one.templates == 0 && self.local_number(object) == Some(value.ty) =>
            {
                let TyKind::Class(Owner::Script(class), args) = self.types.kind(pattern.id) else { return None };
                if !self.types.args(args).is_empty() || !self.gives_nothing(class) {
                    return None;
                }
                let constructors = self.constructors(pattern);
                if !constructors.complete || !constructors.list.is_empty() {
                    return None;
                }
            }
            _ if pattern.constant => return None,
            Binding::Lvalue if self.local_number(object) == Some(value.ty) => {
                if pattern.id != value.ty.id
                    && !(one.templates == 1 && self.types.kind(pattern.id) == TyKind::Parameter(0))
                {
                    return None;
                }
            }
            Binding::Rvalue if value.ty.constant && pattern.id == value.ty.id && self.is_script_class(pattern) => {
                let Found::Decl(source) = self.program.found(object, &self.library) else { return None };
                if self.program.decl(source).kind != DeclKind::Parameter {
                    return None;
                }
            }
            _ => return None,
        }
        Some(Value { ty: value.ty, place: Place::Moved, shape: Shape::Call, expr: arg.expr })
    }

    fn moved_scalar(&mut self, callee: ExprId, one: &Candidate, arg: &Value) -> Option<Callee> {
        let (object, value) = self.move_source(arg)?;
        if self.local_number(object) != Some(value.ty)
            || value.ty != QTy::number(Number::Int32)
            || value.shape != Shape::Name
        {
            return None;
        }
        let id = self.checked_template(callee, one, 1)?;
        let param = self.types.signature(one.signature).params[0];
        let (pattern, binding) = self.types.referred(param);
        let generic = |ty: QTy, k| self.types.kind(ty.id) == TyKind::Parameter(k);
        let mismatch = match (one.templates, self.types.kind(pattern.id)) {
            (1, TyKind::Pointer(to)) => generic(to, 0) && binding != Some(Binding::Rvalue),
            (1, TyKind::Class(_, args)) if self.is_of(pattern, "std::vector") => {
                (binding.is_none() || binding == Some(Binding::Lvalue) && pattern.constant)
                    && matches!(&self.types.args(args)[..], [t] if generic(*t, 0))
            }
            (2, TyKind::Class(_, args)) if self.is_of(pattern, "std::pair") && binding.is_none() => {
                matches!(&self.types.args(args)[..], [t,u] if generic(*t, 0) && generic(*u, 1))
            }
            _ => false,
        };
        (mismatch && self.deduce(one, &[], &[value]).is_no()).then_some(Callee::Script(id))
    }

    fn paired_arguments(&mut self, callee: ExprId, one: &Candidate, a: &Value, b: &Value) -> Option<Callee> {
        let (left, right) = (a.expr?, b.expr?);
        if one.decl.is_some() && one.templates == 1 {
            if let Some(id) = self.nested_conflict(callee, one, a, b) {
                return Some(Callee::Script(id));
            }
        }
        if one.decl.is_some() && one.templates == 1 && !self.typeless.is_empty() {
            let from_results = |arg: &Value| {
                self.typeless_name(arg, |kind| kind == Several::Other).filter(|&(_, ty)| self.number_of(ty).is_some())
            };
            let conflict = |name, ty, other: &Value| {
                self.library.has_enumerator(self.program.tokens.names.text(name)) && other.ty == ty
                    && other.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Cast { value, .. } if self.integer_literal(value)))
            };
            let lost = match (from_results(a), from_results(b)) {
                (Some(_), Some(_)) => true,
                (Some((name, ty)), _) => conflict(name, ty, b),
                (_, Some((name, ty))) => conflict(name, ty, a),
                _ => false,
            };
            if lost {
                let id = self.checked_template(callee, one, 2)?;
                return self.plain_parameters(id, false).then_some(Callee::Script(id));
            }
        }
        if self.is_open(a.ty)
            || self.is_open(b.ty)
            || one.templates != 2
                && !matches!(
                    self.program.expr_kind(right),
                    ExprKind::Call { .. }
                        | ExprKind::Member { .. }
                        | ExprKind::Unary { .. }
                        | ExprKind::Binary { .. }
                        | ExprKind::Conditional { .. }
                )
        {
            return None;
        }
        let target = if let Some(target) = one.library {
            let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
            if !matches!(self.program.path(path), [space, _] if space.name == Symbol::STD)
                || !self.checked_call(callee)
                || self.program.found(callee, &self.library) != Found::Library(target)
            {
                return None;
            }
            Callee::Library(target)
        } else {
            let id = self.checked_template(callee, one, 2)?;
            let [first, second] = self.types.signature(one.signature).params[..] else { return None };
            let (ty, binding) = self.types.referred(first);
            if !self.plain_parameters(id, binding.is_some()) || self.types.kind(ty.id) != TyKind::Parameter(0) {
                return None;
            }
            if one.templates == 2 {
                return (binding.is_none()
                    && self.types.kind(second.id) == TyKind::Parameter(1)
                    && self.integer_literal(right)
                    && self.delegate_text(left))
                .then_some(Callee::Script(id));
            }
            if first != second {
                return None;
            }
            if binding == Some(Binding::Lvalue) && ty.constant && a.ty == b.ty {
                return (self.lost_operator_member(left) && self.lost_operator_member(right))
                    .then_some(Callee::Script(id));
            }
            if binding.is_some() || ty.constant {
                return None;
            }
            Callee::Script(id)
        };
        if self.is_of(a.ty, "std::string") && a.ty == b.ty {
            let first = self.delegate_result(left)?;
            return (self.delegate_result(right)? == first && first.1 == a.ty).then_some(target);
        }
        self.namesake_conflict(a, b, one.library.is_some()).then_some(target)
    }

    pub(in crate::model) fn check_projection(&mut self, params: &[DeclId], left: ExprId, right: ExprId) {
        let project = |call, param| {
            let ExprKind::Call { callee, args } = self.program.expr_kind(call) else { return None };
            let arg = self.program.list(args).next()?;
            let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
            let [id] = ids[..] else { return None };
            (args.len() == 1
                && self.program.found(arg, &self.library) == Found::Decl(param)
                && self.checked_call(callee))
            .then_some((id, callee))
        };
        let &[x, y] = params else { return };
        let Some((id, callee)) = project(left, x) else { return };
        let Some((other, _)) = project(right, y) else { return };
        let function = *self.program.decl(id);
        let Some(template) = self.program.list(function.templates).next() else { return };
        let Some(TypeNode::Named { path, scope }) = function.ty.map(|node| self.program.node(node)) else { return };
        if id == other
            && function.at < self.start(callee)
            && !function.flags.has(Flags::DELETED.with(Flags::FRIEND))
            && self.program.find_path(path, scope, &self.library) == Found::Decl(template)
            && self.simple_template(id, function.name, 1, 1).is_some_and(|t| t.ty.is_none())
            && self.plain_parameters(id, false)
            && self.program.list(function.params).all(|id| self.program.decl(id).init == Start::None)
        {
            let problem = Problem::NoOverload { callee: Callee::Script(id), member: Symbol::NONE, given: 1 };
            self.report(self.start(callee), problem, &[]);
        }
    }

    fn nested_conflict(&mut self, callee: ExprId, one: &Candidate, a: &Value, b: &Value) -> Option<DeclId> {
        let (index, plain) = match (self.program.expr_kind(a.expr?), self.program.expr_kind(b.expr?)) {
            (ExprKind::Call { args, .. }, ExprKind::Name { .. })
                if args.len() == 1 && b.ty == QTy::number(Number::Int64) =>
            {
                (0, b)
            }
            (ExprKind::Name { .. }, ExprKind::Call { .. }) => (1, a),
            _ => return None,
        };
        let Found::Decl(param) = self.program.found(plain.expr?, &self.library) else { return None };
        let caller = self.program.decl(self.context.function?);
        if self.program.decl(param).kind != DeclKind::Parameter
            || self.program.scope_of(self.program.decl(param).scope).owner != self.context.function
            || self.program.decl(param).at == caller.at
            || !matches!(self.number_of(plain.ty), Some(Number::Int64 | Number::Float64))
        {
            return None;
        }
        let mut values = [*a, *b];
        let ty = self.nested_argument(&values[index])?;
        let id = self.direct_deduction(callee, one, 2)?;
        values[index] = Value::temporary(ty, Shape::Call);
        self.deduce(one, &[], &values).is_no().then_some(id)
    }

    fn setter_copy(&mut self, callee: ExprId, one: &Candidate, arg: &Value) -> Option<DeclId> {
        if one.templates != 1 || self.context.class.is_none() || arg.shape != Shape::Name {
            return None;
        }
        let Found::Decl(local) = self.program.found(arg.expr?, &self.library) else { return None };
        let copy = *self.program.decl(local);
        let Start::Value(init) = copy.init else { return None };
        let Found::Decl(input) = self.program.found(init, &self.library) else { return None };
        let setter = self.program.decl(self.context.function?);
        let source = self.program.decl(input);
        if source.kind != DeclKind::Parameter
            || source.at != setter.at
            || !self.program.list::<DeclId>(setter.params).eq([input])
            || copy.kind != DeclKind::Variable
            || copy.live != Live::Always
            || copy.flags.has(Flags::STATIC)
            || !matches!(self.program.node(copy.ty?), TypeNode::Named { .. })
            || !matches!(self.direct_statement(setter.body?, copy.at), Some(StmtKind::Local(locals)) if self.program.list::<DeclId>(locals).eq([local]))
            || !(self.number_of(arg.ty).is_some() || self.is_of(arg.ty, "std::string"))
            || self.declared(input) != arg.ty
        {
            return None;
        }
        let id = self.direct_deduction(callee, one, 1)?;
        let text = self.program.tokens.names.text(copy.name);
        if !self.library.has_enumerator(text) {
            return Some(id);
        }
        if self.number_of(self.types.signature(one.signature).result).is_none()
            || !self.context.in_body_prefix
            || self.context.after_exit
            || self.has_follower(one)
        {
            return None;
        }
        self.rejected_enumerator(local, arg)?;
        let at = self.start(callee);
        self.statement_sites.insert((at, "call-type"), at);
        Some(id)
    }

    fn rejected_enumerator(&mut self, local: DeclId, arg: &Value) -> Option<()> {
        let p = &self.program;
        let decl = p.decl(local);
        let (space, enumerator) = self.library.namespace_enumerator(p.tokens.names.text(decl.name))?;
        if self.is_named_outside(decl.name)
            || p.tokens.names.find(space).is_some_and(|name| {
                self.is_named_outside(name) || p.reaches(decl.scope, |s| p.scope_of(s).named(name).next().is_some())
            })
            || p.reaches(decl.scope, |s| p.scope_of(s).named(decl.name).any(|other| other != local))
        {
            return None;
        }
        let to = self.library.constant(enumerator, &mut self.types);
        self.convert(arg, to, Init::Argument).is_no().then_some(())
    }

    fn direct_deduction(&mut self, callee: ExprId, one: &Candidate, count: usize) -> Option<DeclId> {
        let caller = self.program.decl(self.context.function?);
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let id = one.decl?;
        let sig = self.types.signature(one.signature);
        let StmtKind::Expr(statement) = self.direct_statement(caller.body?, part.at)? else { return None };
        if !matches!(self.program.expr_kind(statement), ExprKind::Call { callee: target, .. } if target == callee)
            || self.context.live != Live::Always
            || self.context.behind_return
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.instances.querying
            || self.asked != 0
            || self.program.extent != Extent::Whole
            || !self.program.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| self.program.decl(id).body.is_some())
            || !self.program.unread.is_empty()
            || !self.program.stuck.is_empty()
            || caller.kind != DeclKind::Function
            || caller.live != Live::Always
            || !caller.templates.is_empty()
            || caller.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || caller.constraint.is_some()
            || caller.arguments.is_some()
            || self.context.class.is_some_and(|id| {
                let class = self.program.decl(id);
                class.scope != Program::FILE
                    || !class.templates.is_empty()
                    || class.arguments.is_some()
                    || !self.program.bases_of(id).is_empty()
            })
            || path.global
            || part.args.is_some()
            || self.program.reaches(scope, |id| {
                let here = self.program.scope_of(id);
                here.unsure
                    || here.named(Symbol::STD).next().is_some()
                    || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            })
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.program.decl(id).at >= part.at
            || self.program.decl(id).flags.has(Flags::FRIEND.with(Flags::DELETED))
            || one.first != 0
            || sig.required as usize != count
            || sig.params.len() != count
            || sig.variadic
            || !sig.params.iter().all(|ty| self.types.kind(ty.id) == TyKind::Parameter(0))
            || !self.plain_parameters(id, false)
            || self.simple_template(id, part.name, 1, count)?.ty.is_some()
        {
            return None;
        }
        Some(id)
    }

    fn namesake_conflict(&mut self, a: &Value, b: &Value, maximum: bool) -> bool {
        let (Some(left), Some(right)) = (a.expr, b.expr) else { return false };
        let long = QTy::number(Number::Int64);
        let real = QTy::number(Number::Float64);
        if a.ty != long || b.ty == long || maximum && b.ty != real || self.local_number(left) != Some(long) {
            return false;
        }
        let call = match self.program.expr_kind(right) {
            ExprKind::Call { .. } => right,
            _ if maximum || b.ty != real => return false,
            ExprKind::Unary { op: Op::Minus, value, .. } => value,
            ExprKind::Binary { op: Op::Plus, left, right }
                if matches!(self.program.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Float64, _))) =>
            {
                left
            }
            ExprKind::Binary { op: Op::Star, left, right } if self.local_number(right) == Some(long) => left,
            ExprKind::Conditional { yes, no, .. } if self.local_number(no) == Some(real) => yes,
            _ => return false,
        };
        let ExprKind::Call { callee, args } = self.program.expr_kind(call) else { return false };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return false };
        let &[part] = self.program.path(path) else { return false };
        let name = self.program.tokens.names.text(part.name);
        if !matches!(name, "sum" | "second" | "hour")
            || args.len() != 2
            || self.program.scope_of(Program::FILE).named(part.name).nth(1).is_some()
            || self.program.may_find_by_argument(part.name, None)
        {
            return false;
        }
        let Found::Functions(ids) = self.program.found(callee, &self.library) else { return false };
        let &[id] = &ids[..] else { return false };
        let function = self.program.decl(id);
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.body.is_none()
            || function.constraint.is_some()
            || function.flags.has(Flags::SPECIALIZED)
            || self.returns_several(id)
        {
            return false;
        }
        let mut values = self.program.list::<ExprId>(args);
        let (Some(x), Some(y)) = (values.next(), values.next()) else { return false };
        drop(values);
        let Some(actual) = self.values[y.0 as usize] else { return false };
        if self.local_number(x) != Some(long)
            || actual.ty != b.ty
            || self.values[call.0 as usize].is_none_or(|v| v.ty != b.ty)
        {
            return false;
        }
        let plain = function.templates.is_empty();
        let qualified = part.args.is_some() || path.global;
        let direct = call == right && b.ty == real;
        match (name, plain) {
            ("hour" | "second", true) if direct && !maximum && !qualified => {}
            ("second", false)
                if !qualified && matches!(self.program.expr_kind(right), ExprKind::Binary { op: Op::Plus, .. }) => {}
            ("sum", false) if !qualified || direct && !maximum && path.global != part.args.is_some() => {}
            _ => return false,
        }
        if let Some(types) = part.args {
            if types.len() != 2 || !self.program.list(types).zip([Number::Int64, Number::Float64]).all(|(node, expected)| {
                let TypeNode::Named { path, .. } = self.program.node(node) else { return false };
                matches!(self.program.path(path), [ty] if ty.args.is_none() && Number::named(self.program.tokens.names.text(ty.name)) == Some(expected))
            }) { return false; }
        }
        if b.ty == real {
            if self.local_number(y) != Some(real) {
                return false;
            }
        } else if !(self.is_of(b.ty, "std::string") && actual.shape == Shape::Name
            || matches!(
                self.program.expr_kind(y),
                ExprKind::Literal(Literal::Number(Number::Float32 | Number::Bool, _))
            ))
        {
            return false;
        }
        if !plain && (function.templates.len() != 2 || !self.required_types(id) || !self.plain_parameters(id, false)) {
            return false;
        }
        let Some(sig) = self.signature(id).yes() else { return false };
        let sig = self.types.signature(sig);
        let [first, second] = sig.params[..] else { return false };
        sig.required == 2
            && !sig.variadic
            && sig.result == second
            && !first.constant
            && !second.constant
            && if plain {
                first == long && second == real
            } else {
                self.types.kind(first.id) == TyKind::Parameter(0) && self.types.kind(second.id) == TyKind::Parameter(1)
            }
    }

    fn local_number(&self, expr: ExprId) -> Option<QTy> {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        let TypeNode::Named { path, .. } = self.program.node(decl.ty?) else { return None };
        let [part] = self.program.path(path) else { return None };
        let number = Number::named(self.program.tokens.names.text(part.name))?;
        (decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && self.program.scope_of(decl.scope).kind == ScopeKind::Block)
            .then_some(QTy::number(number))
    }

    fn lost_operator_member(&mut self, expr: ExprId) -> bool {
        let field = match self.program.expr_kind(expr) {
            ExprKind::Call { callee, .. } => callee,
            _ => expr,
        };
        let ExprKind::Member { base, .. } = self.program.expr_kind(field) else { return false };
        let receiver = match self.program.expr_kind(base) {
            ExprKind::Member { base, .. } => base,
            _ => base,
        };
        self.overloaded_result(receiver) && self.lost_member(expr).is_some()
    }

    fn fixed_argument(&mut self, id: DeclId, to: QTy, arg: &Value) -> Option<(u32, Problem)> {
        if to.id != QTy::number(Number::Int32).id || self.is_loosely_typed(arg, true) {
            return None;
        }
        match self.types.kind(arg.ty.id) {
            TyKind::Pointer(inner) if matches!(self.types.kind(inner.id), TyKind::Number(_)) => {}
            TyKind::Null | TyKind::Array(..) if arg.shape == Shape::Literal => {}
            TyKind::Class(Owner::Library(k), _)
                if matches!(self.library.type_name(k), "std::vector" | "std::string" | "std::string_view") => {}
            _ => return None,
        }
        let callee = Callee::Script(id);
        let parameter = self.program.list(self.program.decl(id).params).next()?;
        let param = self.program.decl(parameter).name;
        let problem = Problem::Argument { callee, member: Symbol::NONE, index: 0, param, from: arg.ty, to };
        self.convert(arg, to, Init::Argument).is_no().then_some((self.start(arg.expr?), problem))
    }

    fn untyped_list(&self, expr: ExprId) -> bool {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return false };
        items.is_empty()
            || items.len() == 1
                && self.program.list::<ExprId>(items).all(|id| {
                    matches!(self.program.expr_kind(id), ExprKind::Literal(Literal::Number(Number::Int32, _)))
                })
    }

    pub(in crate::model::typer) fn copied_enumerator(&mut self, expr: ExprId) -> Option<QTy> {
        let call = self.auto_source(expr)?;
        let ExprKind::Call { callee, args } = self.program.expr_kind(call) else { return None };
        if args.len() != 1 || self.context.behind_return || self.instances.querying || !self.checked_call(callee) {
            return None;
        }
        let ExprKind::Lambda(id) = self.program.expr_kind(self.auto_source(callee)?) else { return None };
        let lambda = self.program.decl(id);
        if lambda.params.len() != 1
            || !lambda.inits.is_empty()
            || !lambda.templates.is_empty()
            || lambda.constraint.is_some()
            || lambda.ty.is_some_and(|node| self.program.node(node) != TypeNode::Auto)
        {
            return None;
        }
        let param = self.program.list::<DeclId>(lambda.params).next()?;
        let StmtKind::Block(list) = self.program.stmt_kind(lambda.body?) else { return None };
        if list.len() != 1 || self.program.node(self.program.decl(param).ty?) != TypeNode::Auto {
            return None;
        }
        let StmtKind::Return(Some(result)) = self.program.stmt_kind(self.program.list(list).next()?) else {
            return None;
        };
        let arg = self.program.list::<ExprId>(args).next()?;
        let ExprKind::Name { .. } = self.program.expr_kind(arg) else { return None };
        let Found::Decl(item) = self.program.found(arg, &self.library) else { return None };
        if self.program.decl(item).kind != DeclKind::Enumerator
            || !matches!(self.program.expr_kind(result), ExprKind::Name { .. })
            || self.program.found(result, &self.library) != Found::Decl(param)
        {
            return None;
        }
        let ty = self.declared(item);
        matches!(self.types.kind(ty.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(false)).then_some(ty)
    }

    fn auto_source(&self, expr: ExprId) -> Option<ExprId> {
        self.inferred_source(expr, None)
    }

    fn inferred_source(&self, expr: ExprId, binding: Option<Binding>) -> Option<ExprId> {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        let Start::Value(init) = decl.init else { return None };
        let value = self.values[expr.0 as usize]?;
        let node = match (binding, self.program.node(decl.ty?)) {
            (None, node) => node,
            (Some(wanted), TypeNode::Reference(inner, actual)) if wanted == actual => {
                match (actual, self.program.node(inner)) {
                    (Binding::Lvalue, TypeNode::Const(of)) => self.program.node(of),
                    (Binding::Rvalue, node) => node,
                    _ => return None,
                }
            }
            _ => return None,
        };
        (decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && !decl.flags.has(Flags::STATIC)
            && !decl.flags.has(Flags::CONSTEXPR)
            && self.program.scope_of(decl.scope).kind == ScopeKind::Block
            && node == TypeNode::Auto
            && self.values[init.0 as usize]?.ty.id == value.ty.id)
            .then_some(init)
    }

    fn delegate_result(&mut self, expr: ExprId) -> Option<(DeclId, QTy)> {
        self.delegate_call(expr).filter(|&(id, _)| self.program.decl(id).kind == DeclKind::Parameter)
    }

    fn delegate_call(&mut self, expr: ExprId) -> Option<(DeclId, QTy)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
        let TyKind::Delegate(delegate) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        if args.len() != 1 || !self.integer_literal(self.program.list(args).next()?) {
            return None;
        }
        let sig = self.signature(delegate).yes()?;
        let sig = self.types.signature(sig);
        (sig.params[..] == [QTy::number(Number::Int64)]
            && !sig.variadic
            && self.types.referred(sig.result).0.id == self.values[expr.0 as usize]?.ty.id)
            .then_some((id, sig.result))
    }

    fn independent_input(
        &mut self,
        callee: ExprId,
        one: &Candidate,
        begin: &Value,
        end: &Value,
        input: &Value,
    ) -> Option<Symbol> {
        let target = one.library?;
        let sig = self.types.signature(one.signature);
        let [first, last, key] = sig.params[..] else { return None };
        let (ty, Some(Binding::Lvalue)) = self.types.referred(key) else { return None };
        if one.templates != 2
            || sig.variadic
            || sig.required != 3
            || first != last
            || sig.result != first
            || self.types.kind(first.id) != TyKind::Parameter(0)
            || !ty.constant
            || self.types.kind(ty.id) != TyKind::Parameter(1)
            || begin.ty != end.ty
            || self.element_of(begin)?.ty != input.ty
            || !self.is_of(input.ty, "std::string")
            || self.asked != 0
            || self.instances.querying
            || !self.context.in_body_prefix
            || !self.program.stuck.is_empty()
            || !self.checked_call(callee)
            || self.program.found(callee, &self.library) != Found::Library(target)
        {
            return None;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let &[_, part] = self.program.path(path) else { return None };
        self.vector_range(begin, end)?;
        let StmtKind::Local(locals) = self.forwarding_statement(callee, scope)? else { return None };
        let local = self.program.decl(self.program.list(locals).next()?);
        let Start::Value(init) = local.init else { return None };
        (locals.len() == 1
            && local.live == Live::Always
            && local.flags == Flags::default()
            && self.program.node(local.ty?) == TypeNode::Auto
            && matches!(self.program.expr_kind(init), ExprKind::Call { callee: name, .. } if name == callee)
            && self.delegate_text(input.expr?))
        .then_some(part.name)
    }

    fn delegate_text(&mut self, expr: ExprId) -> bool {
        self.delegate_result(expr).is_some_and(|(_, ty)| self.is_of(ty, "std::string"))
    }

    fn lost_source(&mut self, expr: ExprId, ty: QTy) -> bool {
        if self.is_of(ty, "std::string") {
            let (source, other) = match self.program.expr_kind(expr) {
                ExprKind::Binary { op: Op::Plus, left, right } => (right, left),
                ExprKind::Conditional { yes, no, .. } => (yes, no),
                _ => (expr, expr),
            };
            if other != expr
                && self.values[other.0 as usize].is_some_and(|v| v.ty.id == ty.id && v.shape == Shape::Name)
                && self.delegate_text(source)
            {
                return true;
            }
        }
        if let ExprKind::Binary { op: Op::Plus, left, right } = self.program.expr_kind(expr) {
            if self.number_of(ty).is_some()
                && self.values[left.0 as usize].is_some_and(|v| v.shape == Shape::Field && v.ty.id == ty.id)
                && self.property_type(right).is_some_and(|p| p.id == ty.id)
            {
                return true;
            }
        }
        if let Some((id, result)) = self.delegate_call(expr) {
            let decl = self.program.decl(id);
            if decl.kind != DeclKind::Parameter {
                let ExprKind::Call { callee, .. } = self.program.expr_kind(expr) else { return false };
                let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return false };
                return matches!(self.program.path(path), [owner, name] if owner.args.is_none() && name.args.is_none())
                    && self.number_of(result).is_some()
                    && (decl.kind == DeclKind::Variable
                        && self.program.scope_of(decl.scope).kind == ScopeKind::Namespace
                        || decl.kind == DeclKind::Field && decl.flags.has(Flags::STATIC));
            }
            return match self.types.kind(result.id) {
                TyKind::Pointer(to) => {
                    self.is_script_class(to) || to.constant && self.types.kind(to.id) == TyKind::Number(Number::Char)
                }
                TyKind::Reference(to, Binding::Lvalue) => to == QTy::number(Number::Int64),
                TyKind::Enum(Owner::Script(id)) => self.is_scoped(Owner::Script(id)) == Some(true),
                _ => false,
            };
        }
        if let ExprKind::Index { base, args } = self.program.expr_kind(expr) {
            return args.len() == 1
                && self.program.list(args).next().is_some_and(|item| self.integer_literal(item))
                && self.number_of(ty).is_some()
                && (self.delegate_text(base)
                    || self.property_type(base).is_some_and(|p| self.is_of(p, "std::string")));
        }
        if let ExprKind::Call { callee, args } = self.program.expr_kind(expr) {
            let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return false };
            return args.is_empty()
                && self.number_of(ty).is_some()
                && matches!(self.program.path(path), [part] if part.args.is_none() && self.program.tokens.names.text(part.name) == "size")
                && self.auto_source(base).is_some_and(|init| self.delegate_text(init));
        }
        if let Some(source) = self.auto_source(expr) {
            let ExprKind::Member { base, arrow: false, .. } = self.program.expr_kind(source) else { return false };
            return self.number_of(ty).is_some() && self.desktop_position(base) && self.lost_member(source).is_some();
        }
        let reference = self.inferred_source(expr, Some(Binding::Lvalue));
        if let Some(source) = reference.or_else(|| self.inferred_source(expr, Some(Binding::Rvalue))) {
            return ty.id == QTy::number(Number::Int64).id && self.property_type(source).is_some_and(|p| p.id == ty.id)
                || reference.is_some() && self.delegate_text(source);
        }
        false
    }

    fn operator_argument(&mut self, expr: ExprId, ty: QTy) -> bool {
        if self.number_of(ty).is_none() {
            return false;
        }
        let source = match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus, value, .. } => value,
            ExprKind::Conditional { test, yes, no }
                if matches!(
                    self.program.expr_kind(test),
                    ExprKind::Literal(Literal::Number(Number::Bool, Some(Constant::Int(1))))
                ) && matches!(
                    self.program.expr_kind(no),
                    ExprKind::Literal(Literal::Number(Number::Float64, _))
                ) && self.values[yes.0 as usize].is_some_and(|arg| arg.ty.id == QTy::number(Number::Float64).id) =>
            {
                yes
            }
            _ => match self.auto_source(expr).or_else(|| self.inferred_source(expr, Some(Binding::Lvalue))) {
                Some(init) => init,
                None => return false,
            },
        };
        self.values[source.0 as usize].is_some_and(|v| self.number_of(v.ty).is_some()) && self.overloaded_result(source)
    }

    fn overloaded_result(&mut self, expr: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return false };
        matches!(self.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter)
            && self
                .program
                .list::<ExprId>(args)
                .all(|id| self.values[id.0 as usize].is_some_and(|v| !self.is_open(v.ty)))
            && self.doubled_object(expr).is_some()
    }

    pub(super) fn alias_loop_argument(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        selected: Option<DeclId>,
    ) -> Option<Problem> {
        if self.loop_parts.is_empty()
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.asked != 0
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
        {
            return None;
        }
        let arg = match (&set.list[..], call.args) {
            ([one], [arg]) if set.complete && one.templates == 1 => {
                let id = self.checked_template(callee, one, 1)?;
                let f = self.program.decl(id);
                if selected != Some(id)
                    || self.name_count(f.name) != 2
                    || !self.plain_parameters(id, false)
                    || self.types.signature(one.signature).result != QTy::number(Number::Int64)
                    || f.flags.has(Flags::FRIEND.with(Flags::DELETED))
                    || f.at >= self.start(callee)
                {
                    return None;
                }
                arg
            }
            (_, [a, b]) => self.loop_library_argument(callee, set, a, b)?,
            _ => return None,
        };
        let (binding, enumerator) = self.loop_enumerator(callee, arg)?;
        let ty = self.library.constant(enumerator, &mut self.types);
        if !self.convert(arg, ty, Init::Argument).is_no() {
            return None;
        }
        let parts = Parts {
            names: [self.called_part(callee)?.name, binding],
            types: [Some(ty), Some(arg.ty)],
            ..Parts::default()
        };
        Some(Problem::Other { kind: &LOOP_ARGUMENT, parts })
    }

    fn loop_library_argument<'a>(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        a: &'a Value,
        b: &'a Value,
    ) -> Option<&'a Value> {
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        let api = crate::api::function(self.library.function_name(k))?;
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let [space, part] = p.path(path) else { return None };
        if space.name != Symbol::STD
            || !self.checked_call(callee)
            || !api.source.is_enma()
            || p.found(callee, &self.library) != Found::Library(lib)
            || p.may_find_by_argument(part.name, None)
            || set.list != self.library.functions(k, &mut self.types).list
        {
            return None;
        }
        match set.list[..] {
            [one]
                if set.complete
                    && one.templates == 2
                    && api.ranges == [(2, Some(2))]
                    && self.integer_literal(b.expr?) =>
            {
                let sig = self.types.signature(one.signature);
                let [x, y] = sig.params[..] else { return None };
                let TyKind::Class(_, pair) = self.types.kind(sig.result.id) else { return None };
                (sig.required == 2
                    && !sig.variadic
                    && self.types.kind(x.id) == TyKind::Parameter(0)
                    && self.types.kind(y.id) == TyKind::Parameter(1)
                    && self.is_of(sig.result, "std::pair")
                    && self.types.args(pair)[..] == [x, y])
                .then_some(a)
            }
            [short, long]
                if !set.complete
                    && api.ranges == [(1, None)]
                    && short.templates == 0
                    && long.templates == 1
                    && matches!(p.expr_kind(a.expr?), ExprKind::Literal(Literal::Text { wide: false, .. })) =>
            {
                let plain = self.types.signature(short.signature);
                let pack = self.types.signature(long.signature);
                let [text, value] = pack.params[..] else { return None };
                let (input, binding) = self.types.referred(text);
                let (item, reference) = self.types.referred(value);
                (plain.params[..] == [text]
                    && plain.required == 1
                    && !plain.variadic
                    && pack.required == 2
                    && pack.variadic
                    && binding == Some(Binding::Lvalue)
                    && input.constant
                    && self.is_of(input, "std::string")
                    && reference == Some(Binding::Rvalue)
                    && self.types.kind(item.id) == TyKind::Parameter(0)
                    && plain.result == pack.result
                    && self.is_of(pack.result, api.result?)
                    && self.convert(a, text, Init::Argument).yes().is_some())
                .then_some(b)
            }
            _ => None,
        }
    }

    fn loop_enumerator(&self, callee: ExprId, arg: &Value) -> Option<(Symbol, LibraryName)> {
        let p = &self.program;
        let expr = arg.expr?;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let tokens = &p.tokens;
        let index = tokens.at_offset(part.at);
        let before = index.checked_sub(1)?;
        let first = tokens.is(before, Op::OpenParen)
            && before.checked_sub(1)? == tokens.at_offset(self.called_part(callee)?.at);
        if path.global
            || part.args.is_some()
            || !(first || tokens.is(before, Op::Comma))
            || !self.loop_parts.contains(&id)
            || self.is_named_outside(part.name)
            || self.is_open(arg.ty)
            || p.reaches(scope, |s| p.scope_of(s).named(part.name).any(|other| other != id))
        {
            return None;
        }
        let StmtKind::Each { locals, bindings: true, range, body } = self.forwarding_statement(callee, scope)? else {
            return None;
        };
        let StmtKind::Block(list) = p.stmt_kind(body) else { return None };
        let StmtKind::Local(result) = p.stmt_kind(p.list(list).next()?) else { return None };
        let local = p.decl(p.list(result).next()?);
        let Start::Value(init) = local.init else { return None };
        if self.context.prefix_range != Some(range)
            || locals.len() != 2
            || result.len() != 1
            || local.flags.has(Flags::STATIC.with(Flags::EXTERN))
            || !matches!(p.expr_kind(init), ExprKind::Call { callee: target, .. } if target == callee)
            || !self.is_local_name(range)
            || !self.is_open_name(range)
        {
            return None;
        }
        let position = p.list::<DeclId>(locals).position(|item| item == id)?;
        let reference = match p.node(p.decl(id).ty?) {
            TypeNode::Auto => false,
            TypeNode::Reference(inner, Binding::Lvalue) => match p.node(inner) {
                TypeNode::Auto => true,
                TypeNode::Const(node) if p.node(node) == TypeNode::Auto => true,
                _ => return None,
            },
            _ => return None,
        };
        let source = self.written_loop_range(range, position, reference, arg.ty)?;
        if !first && !self.is_vector(self.values[range.0 as usize]?.ty) {
            return None;
        }
        let text = p.tokens.names.text(part.name);
        let (space, enumerator) = self.library.namespace_enumerator(text)?;
        if p.tokens
            .names
            .find(space)
            .is_some_and(|name| p.reaches(scope, |s| p.scope_of(s).named(name).next().is_some()))
            || p.find(&[part.name], false, source.scope, part.at, &self.library) != Found::Nothing
        {
            return None;
        }
        Some((part.name, enumerator))
    }

    fn written_loop_range(&self, range: ExprId, position: usize, reference: bool, ty: QTy) -> Option<&Decl> {
        let p = &self.program;
        let Found::Decl(source) = p.found(range, &self.library) else { return None };
        let object = p.decl(source);
        let TypeNode::Named { path, scope: declaration } = p.node(object.ty?) else { return None };
        let Found::Decl(alias) = p.find_path(path, declaration, &self.library) else { return None };
        let alias = p.decl(alias);
        let TypeNode::Named { path: written, scope: origin } = p.node(alias.ty?) else { return None };
        let Found::Library(LibraryName::Type(owner)) = p.find_path(written, origin, &self.library) else { return None };
        let container = self.values[range.0 as usize]?.ty;
        let TyKind::Class(Owner::Library(class), args) = self.types.kind(container.id) else { return None };
        if class != owner
            || self.is_open(container)
            || container.constant
            || object.init != Start::None
            || object.flags.has(Flags::STATIC.with(Flags::EXTERN))
            || alias.kind != DeclKind::Alias
            || alias.scope != Program::FILE
            || !alias.templates.is_empty()
            || alias.at >= object.at
            || !matches!(p.path(path), [name] if name.args.is_none())
            || path.global
            || !matches!(self.direct_statement(p.decl(self.context.function?).body?, object.at)?, StmtKind::Local(ids) if p.list::<DeclId>(ids).eq([source]))
            || [Symbol::BEGIN, Symbol::END].iter().any(|&name| {
                p.scope_of(Program::FILE).named(name).next().is_some() || p.may_find_by_argument(name, None)
            })
        {
            return None;
        }
        let fields = match self.types.args(args)[..] {
            [_, _] if self.is_of(container, "std::map") && (position == 1 || reference && ty.constant) => args,
            [item]
                if self.is_vector(container)
                    && reference
                    && ty.constant
                    && position == 1
                    && self.is_of(item, "std::pair") =>
            {
                let TyKind::Class(_, fields) = self.types.kind(item.id) else { return None };
                fields
            }
            _ => return None,
        };
        let [key, value] = self.types.args(fields)[..] else { return None };
        (self.is_of(key, "std::string")
            && !key.constant
            && value == QTy::number(Number::Int64)
            && ty.id == [key, value].get(position)?.id)
            .then_some(object)
    }

    fn alias_element(&self, expr: ExprId) -> bool {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        if !self.alias_elements.contains(&id) {
            return false;
        }
        let Some(TypeNode::Reference(mut node, Binding::Lvalue)) =
            self.program.decl(id).ty.map(|ty| self.program.node(ty))
        else {
            return false;
        };
        if let TypeNode::Const(inner) = self.program.node(node) {
            node = inner;
        }
        self.program.node(node) == TypeNode::Auto
    }

    fn formatted_binding(&mut self, callee: ExprId, args: &[Value]) -> Option<()> {
        let p = &self.program;
        let arg = args.first()?;
        let expr = arg.expr?;
        if self.asked != 0 || self.instances.querying || self.instances.element.is_some() || !p.stuck.is_empty() {
            return None;
        }
        let ExprKind::Name { scope, .. } = p.expr_kind(callee) else { return None };
        match p.expr_kind(expr) {
            ExprKind::Member { base, path, arrow: false } if args.len() == 1 && !self.typeless.is_empty() => {
                let [field] = p.path(path) else { return None };
                let object = self.values[base.0 as usize]?;
                let (_, ty) = self.typeless_name(&object, |kind| kind == Several::InNamespace)?;
                let StmtKind::Expr(call) = self.forwarding_statement(callee, scope)? else { return None };
                let Found::Decl(binding) = p.found(base, &self.library) else { return None };
                let body = p.decl(self.context.function?).body?;
                let StmtKind::Bindings { value, .. } = self.direct_statement(body, p.decl(binding).at)? else {
                    return None;
                };
                let ExprKind::Call { callee: source, args } = p.expr_kind(value) else { return None };
                let Found::Functions(ids) = p.found(source, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let function = p.decl(id);
                if !args.is_empty()
                    || !function.params.is_empty()
                    || !function.templates.is_empty()
                    || function.body.is_none()
                    || function.constraint.is_some()
                    || function.flags.has(Flags::SPECIALIZED)
                    || !p.scope_of(function.scope).named(function.name).eq([id])
                    || field.args.is_some()
                    || !self.context.in_body_prefix
                    || self.forwarding_record(ty).is_none()
                    || !matches!(p.expr_kind(call), ExprKind::Call { callee: target, .. } if target == callee)
                {
                    return None;
                }
                let object = Value::object(ty, Shape::Name);
                let field = self.public_field(&object, field.name, false)?;
                let ty = self.resolve(field.ty?);
                self.number_of(ty).map(|_| ())
            }
            ExprKind::Name { .. } if self.is_of(arg.ty, "std::string") && !self.loop_parts.is_empty() => {
                let StmtKind::Each { locals, bindings: true, range, body } =
                    self.forwarding_statement(callee, scope)?
                else {
                    return None;
                };
                if self.context.prefix_range != Some(range) {
                    return None;
                }
                self.map_format_site(callee, p.stmt_kind(body))?;
                let key = p.list(locals).next()?;
                let Found::Decl(id) = p.found(range, &self.library) else { return None };
                let decl = p.decl(id);
                let const_ref = |node| {
                    let TypeNode::Reference(inner, Binding::Lvalue) = p.node(node) else { return None };
                    let TypeNode::Const(ty) = p.node(inner) else { return None };
                    Some(p.node(ty))
                };
                let TypeNode::Named { path, scope } = const_ref(decl.ty?)? else { return None };
                let Found::Decl(alias) = p.find_path(path, scope, &self.library) else { return None };
                let alias = p.decl(alias);
                let map = self.values[range.0 as usize]?.ty;
                let TyKind::Class(_, items) = self.types.kind(map.id) else { return None };
                let bound = |a: &Value| {
                    a.expr.is_some_and(|e| {
                        let Found::Decl(id) = p.found(e, &self.library) else { return false };
                        !self.is_open(a.ty) && p.list::<DeclId>(locals).any(|v| v == id)
                    })
                };
                (locals.len() == 2
                    && self.loop_parts.contains(&key)
                    && p.found(expr, &self.library) == Found::Decl(key)
                    && const_ref(p.decl(key).ty?) == Some(TypeNode::Auto)
                    && decl.kind == DeclKind::Parameter
                    && p.scope_of(decl.scope).owner == self.context.function
                    && alias.kind == DeclKind::Alias
                    && alias.templates.is_empty()
                    && alias.scope == Program::FILE
                    && self.is_of(map, "std::map")
                    && !self.is_open(map)
                    && matches!(self.types.args(items)[..], [k, _] if k.id == arg.ty.id)
                    && args.iter().all(bound))
                .then_some(())
            }
            _ => None,
        }
    }

    fn map_format_site(&self, callee: ExprId, mut stmt: StmtKind) -> Option<()> {
        let p = &self.program;
        if let StmtKind::Block(list) = stmt {
            stmt = p.stmt_kind(p.list(list).next()?);
        }
        if let StmtKind::If { yes, constant: false, .. } = stmt {
            stmt = p.stmt_kind(yes);
        }
        let StmtKind::Expr(outer) = stmt else { return None };
        let call = match p.expr_kind(outer) {
            ExprKind::Assign { op: Op::PlusAssign, value, target }
                if self.is_of(self.values[target.0 as usize]?.ty, "std::string") =>
            {
                value
            }
            ExprKind::Call { callee: sink, args }
                if args.len() == 1
                    && matches!(p.found(sink, &self.library), Found::Library(LibraryName::Function(_))) =>
            {
                p.list(args).next()?
            }
            _ => outer,
        };
        matches!(p.expr_kind(call), ExprKind::Call { callee: target, .. } if target == callee).then_some(())
    }

    fn lost_member(&mut self, expr: ExprId) -> Option<()> {
        let (member, called) = match self.program.expr_kind(expr) {
            ExprKind::Call { callee, args } if args.is_empty() => (callee, true),
            ExprKind::Member { .. } => (expr, false),
            _ => return None,
        };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(member) else { return None };
        let &[part] = self.program.path(path) else { return None };
        if part.args.is_some() {
            return None;
        }
        let object = self.values[base.0 as usize]?;
        let name = part.name;
        let source = self.auto_source(base).unwrap_or(base);
        if !called && self.is_of(object.ty, "vec2") && self.desktop_position(source) {
            return self.number_of(self.values[expr.0 as usize]?.ty).map(|_| ());
        }
        let result = self.typeless_name(&object, |kind| kind == Several::Other);
        let ty = result.map_or(object.ty, |(_, ty)| ty);
        if self.is_open(ty) || result.is_none() && self.is_open(self.values[expr.0 as usize]?.ty) {
            return None;
        }
        let object = Value::object(ty, Shape::Name);
        let field = self.program.tokens.names.text(name);
        if result.is_some() && !called && self.is_of(ty, "vec2") {
            return matches!(field, "x" | "y").then_some(());
        }
        if called && field == "size" && self.is_of(ty, "std::string") {
            if let ExprKind::Member { base: parent, path, arrow: false } = self.program.expr_kind(base) {
                let &[part] = self.program.path(path) else { return None };
                let owner = self.values[parent.0 as usize]?;
                if self.alias_element(parent)
                    && self.is_of(owner.ty, "std::pair")
                    && self.program.tokens.names.text(part.name) == "first"
                    || self.overloaded_result(parent) && self.public_field(&owner, part.name, false).is_some()
                {
                    return Some(());
                }
            }
            return (result.is_some() || self.property_type(source).is_some_and(|prop| prop.id == ty.id)).then_some(());
        }
        let alias = self.alias_element(base);
        if alias && !called && self.is_of(ty, "std::pair") {
            return (field == "second" && self.number_of(self.values[expr.0 as usize]?.ty).is_some()).then_some(());
        }
        let operator = self.overloaded_result(base);
        let property = !called && self.property_type(source).is_some_and(|prop| prop.id == ty.id);
        if result.is_none() && !operator && !property && !alias {
            return None;
        }
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return None };
        if !self.program.bases_of(class).is_empty() || !self.program.decl(class).templates.is_empty() {
            return None;
        }
        let number = match self.member(&object, name, false).yes()? {
            Member::Field { ty, decl: Some(id) } if !called => {
                let field = self.program.decl(id);
                if field.kind != DeclKind::Field || field.access != Access::Public || field.flags.has(Flags::STATIC) {
                    return None;
                }
                if operator && self.is_of(ty, "std::string") {
                    return Some(());
                }
                ty
            }
            Member::Methods(set) if called && set.complete => {
                let [one] = set.list[..] else { return None };
                let method = self.program.decl(one.decl?);
                if method.access != Access::Public
                    || !method.params.is_empty()
                    || method.body.is_none()
                    || !method.templates.is_empty()
                    || !method.flags.has(Flags::CONST)
                    || method.constraint.is_some()
                {
                    return None;
                }
                self.types.signature(one.signature).result
            }
            _ => return None,
        };
        self.number_of(number).map(|_| ())
    }

    fn desktop_position(&self, expr: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return false };
        args.is_empty() && self.is_open_name(callee) && self.library.function_name(k) == "get_mouse_pos_desktop"
    }

    fn address_result(&self, expr: ExprId, ty: QTy) -> Option<()> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let source = match self.program.expr_kind(callee) {
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
                let local = self.program.decl(id);
                let Start::Value(init) = local.init else { return None };
                if local.kind != DeclKind::Variable
                    || local.live != Live::Always
                    || self.program.scope_of(local.scope).kind != ScopeKind::Block
                    || self.program.node(local.ty?) != TypeNode::Auto
                {
                    return None;
                }
                init
            }
            _ => callee,
        };
        let ExprKind::Unary { op: Op::Amp, value, .. } = self.program.expr_kind(source) else { return None };
        let TyKind::Functions(set) = self.types.kind(self.values[source.0 as usize]?.ty.id) else { return None };
        let set = self.types.set(set);
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let sig = self.types.signature(one.signature);
        let function = self.program.decl(id);
        (set.complete
            && self.is_open_name(value)
            && function.kind == DeclKind::Function
            && function.scope == Program::FILE
            && function.templates.is_empty()
            && function.body.is_some()
            && !self.returns_several(id)
            && !sig.variadic
            && sig.result.id == ty.id
            && self.number_of(ty).is_some()
            && sig.params.len() == args.len()
            && !args.is_empty()
            && sig.params.iter().all(|&ty| self.number_of(ty).is_some())
            && self.program.list(args).all(|arg| self.integer_literal(arg)))
        .then_some(())
    }

    fn loses_type(&mut self, arg: &Value) -> bool {
        let Some(mut expr) = arg.expr else { return false };
        if let Some(init) = self.auto_source(expr) {
            if !matches!(self.program.expr_kind(init), ExprKind::Call { .. } | ExprKind::Index { .. }) {
                return false;
            }
            expr = init;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Member { base, path, arrow: false } => {
                let [part] = self.program.path(path) else { return false };
                let Some(object) = self.tuple_object(base) else { return false };
                part.args.is_none()
                    && self.number_of(arg.ty).is_some()
                    && self.public_field(&object, part.name, false).is_some()
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::Member { base, path, arrow } = self.program.expr_kind(callee) else {
                    return self.address_result(expr, arg.ty).is_some();
                };
                let &[part] = self.program.path(path) else { return false };
                let Some(object) = self.values[base.0 as usize] else { return false };
                if part.args.is_some() || self.is_open(object.ty) {
                    return false;
                }
                if !arrow && args.is_empty() && object.shape == Shape::Name {
                    if self.is_of(object.ty, "std::error_code") {
                        return matches!(self.program.tokens.names.text(part.name), "value" | "message");
                    }
                    return Some(expr) == arg.expr
                        && self.tuple_object(base).is_some()
                        && self.is_of(object.ty, "std::string")
                        && self.program.tokens.names.text(part.name) == "size";
                }
                let Some(field) = self.values[callee.0 as usize] else { return false };
                let TyKind::Pointer(to) = self.types.kind(field.ty.id) else { return false };
                let TyKind::Function(sig) = self.types.kind(to.id) else { return false };
                if self.is_open(to)
                    || args.is_empty()
                    || self.number_of(arg.ty).is_none()
                    || self.types.signature(sig).result.id != arg.ty.id
                    || self.types.signature(sig).params.len() != args.len()
                    || self
                        .program
                        .list::<ExprId>(args)
                        .any(|arg| self.values[arg.0 as usize].is_none_or(|v| self.is_open(v.ty)))
                {
                    return false;
                }
                let Some(field) = self.public_field(&object, part.name, arrow) else { return false };
                let Some(TypeNode::Named { path, scope }) = field.ty.map(|ty| self.program.node(ty)) else {
                    return false;
                };
                matches!(self.program.find_path(path, scope, &self.library), Found::Decl(id)
                    if self.program.decl(id).kind == DeclKind::Alias && self.program.decl(id).templates.is_empty())
            }
            ExprKind::Index { base, args } if args.len() == 1 => {
                let ExprKind::Member { base: object, path, arrow: true } = self.program.expr_kind(base) else {
                    return false;
                };
                let Some(array) = self.values[base.0 as usize] else { return false };
                let Some(object) = self.values[object.0 as usize] else { return false };
                let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.ty.id) else { return false };
                let index = self.program.list::<ExprId>(args).next().and_then(|id| self.values[id.0 as usize]);
                let &[part] = self.program.path(path) else { return false };
                part.args.is_none()
                    && index.and_then(|value| self.number_of(value.ty)).is_some_and(|number| !number.is_float())
                    && matches!(self.types.kind(array.ty.id), TyKind::Array(ty, Some(_)) if ty.id == arg.ty.id)
                    && self.number_of(arg.ty).is_some()
                    && !self.is_open(object.ty)
                    && matches!(
                        self.library.type_name(k),
                        "std::optional"
                            | "std::shared_ptr"
                            | "std::unique_ptr"
                            | "std::vector_iterator"
                            | "std::vector_const_iterator"
                    )
                    && self.public_field(&object, part.name, true).is_some()
            }
            ExprKind::Binary { op: Op::Plus, left, right } => {
                self.tuple_object(left).is_some_and(|v| self.number_of(v.ty) == Some(Number::Int64))
                    && self.number_of(arg.ty).is_some()
                    && matches!(self.program.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Int32, _)))
            }
            _ => false,
        }
    }

    fn tuple_object(&self, base: ExprId) -> Option<Value> {
        let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
        let object = self.values[base.0 as usize]?;
        (self.tuple_parts.contains(&id) && !self.is_open(object.ty)).then_some(object)
    }

    fn public_field(&mut self, object: &Value, name: Symbol, arrow: bool) -> Option<Decl> {
        let Member::Field { ty, decl: Some(id) } = self.member(object, name, arrow).yes()? else { return None };
        let field = self.program.decl(id);
        let class = self.program.decl(self.program.scope_of(field.scope).owner?);
        (field.kind == DeclKind::Field
            && field.access == Access::Public
            && !field.flags.has(Flags::STATIC)
            && class.templates.is_empty()
            && !self.is_open(ty))
        .then_some(*field)
    }
}

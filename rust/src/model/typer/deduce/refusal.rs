use super::{
    Answer, Binding, Bound, Candidate, DeclId, ExprId, ExprKind, Flags, Init, Number, QTy, TyKind, TypeNode, Typer,
    Value,
};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Problem};
use crate::model::program::{Access, DeclKind, Extent, Found, Live, Program, ScopeKind};
use crate::model::syntax::{Literal, StmtId, StmtKind};
use crate::model::typer::{Call, Init as Conversion, Rank, Relation};
use crate::model::types::{Overloads, Owner};
use crate::model::words::{Op, Symbol};

impl Typer {
    pub(in crate::model::typer) fn nested_argument(&mut self, arg: &Value) -> Option<QTy> {
        if !self.is_counted(arg) || arg.ty != QTy::number(Number::Float64) {
            return None;
        }
        let ExprKind::Call { callee, args } = self.program.expr_kind(arg.expr?) else { return None };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        if path.global || part.args.is_some() || args.len() > 1 {
            return None;
        }
        let caller = self.program.decl(self.context.function?);
        let (binding, id) = match self.program.found(callee, &self.library) {
            Found::Decl(id) if args.is_empty() && caller.scope == Program::FILE => {
                let var = self.program.decl(id);
                let Init::Value(init) = var.init else { return None };
                let ExprKind::Lambda(lambda) = self.program.expr_kind(init) else { return None };
                if var.kind != DeclKind::Variable
                    || var.live != Live::Always
                    || self.program.node(var.ty?) != TypeNode::Auto
                    || self.program.scope_of(var.scope).kind != ScopeKind::Block
                    || self.has_captures(lambda)
                    || self.types.kind(self.values[callee.0 as usize]?.ty.id) != TyKind::Closure(lambda)
                {
                    return None;
                }
                (id, lambda)
            }
            Found::Functions(ids) => {
                let &[id] = &ids[..] else { return None };
                let function = self.program.decl(id);
                if function.kind != DeclKind::Function
                    || function.scope != caller.scope
                    || !matches!(
                        (self.program.scope_of(function.scope).kind, args.len()),
                        (ScopeKind::Class | ScopeKind::Namespace, 0) | (ScopeKind::File, 1)
                    )
                {
                    return None;
                }
                (id, id)
            }
            _ => return None,
        };
        let scopes = std::iter::successors(Some(scope), |&id| self.program.scope_of(id).parent);
        if self.program.decl(binding).at >= part.at
            || !scopes.flat_map(|id| self.program.scope_of(id).named(part.name)).eq([binding])
        {
            return None;
        }
        let decl = self.program.decl(id);
        if decl.live != Live::Always
            || decl.body.is_none()
            || decl.constraint.is_some()
            || !decl.templates.is_empty()
            || decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED).with(Flags::DELETED))
            || self.returns_several(id)
        {
            return None;
        }
        let closure = decl.kind == DeclKind::Lambda;
        let sig = self.signature(id).yes()?;
        let sig = self.types.signature(sig).clone();
        if sig.required as usize != args.len() || sig.params.len() != args.len() || sig.variadic || sig.result != arg.ty
        {
            return None;
        }
        let name = self.program.tokens.names.text(part.name);
        let associated = self.library.find(&format!("std::{name}"));
        let global = self.library.find(name);
        let library = match (associated, global) {
            (Some(LibraryName::Function(k)), None) | (None, Some(LibraryName::Function(k))) => k,
            _ => return None,
        };
        let set = self.library.functions(library, &mut self.types);
        let [one] = set.list[..] else { return None };
        let other = self.types.signature(one.signature);
        if !set.complete
            || one.templates != 0
            || other.variadic
            || other.required != 1
            || other.result != QTy::number(Number::Int64)
        {
            return None;
        }
        let [wanted] = other.params[..] else { return None };
        let [param] = sig.params[..] else {
            // A namespaced library result can still count for a zero-argument function, unlike a local closure.
            return (closure || global.is_some()).then_some(sig.result);
        };
        let (ty, Some(Binding::Lvalue)) = self.types.referred(param) else { return None };
        let TyKind::Class(_, parts) = self.types.kind(ty.id) else { return None };
        let [element] = self.types.args(parts)[..] else { return None };
        let source = self.program.list::<ExprId>(args).next()?;
        let input = self.values[source.0 as usize]?;
        if !ty.constant
            || !self.is_of(ty, "std::vector")
            || element != QTy::number(Number::Int64)
            || input.ty != ty
            || !matches!(self.program.found(source, &self.library), Found::Decl(id) if self.program.decl(id).kind == DeclKind::Parameter)
            || self.program.may_find_by_argument(part.name, None)
        {
            return None;
        }
        if associated.is_some() {
            return (wanted == param).then_some(other.result);
        }
        self.convert(&input, wanted, Conversion::Argument).is_no().then_some(sig.result)
    }

    pub(in crate::model::typer) fn deduction_failure(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
    ) -> Option<Problem> {
        let [one] = &set.list[..] else { return None };
        let id = one.decl?;
        if !set.complete
            || one.templates != 1
            || one.first != 0
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.class.is_some()
            || self.context.lambda.is_some()
            || !(1..=3).contains(&call.args.len())
            || call.args.iter().any(|arg| self.is_open(arg.ty))
        {
            return None;
        }
        let function = *self.program.decl(id);
        let signature = self.types.signature(one.signature);
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.body.is_none()
            || function.constraint.is_some()
            || function.flags.has(Flags::SPECIALIZED)
            || signature.variadic
            || function.params.len() != call.args.len()
            || signature.required as usize != call.args.len()
            || signature.params.len() != call.args.len()
            || self.returns_several(id)
        {
            return None;
        }
        let parameter = self.program.list(function.templates).next()?;
        let template = self.program.decl(parameter);
        if template.kind != DeclKind::TypeParameter
            || template.ty.is_some()
            || template.init != Init::None
            || template.constraint.is_some()
            || !template.templates.is_empty()
        {
            return None;
        }
        let failed = match (template.flags.has(Flags::PACK), call.args) {
            (true, [arg]) => self.pointer_pack_mismatch(callee, id, parameter, arg.expr?),
            (true, _) => false,
            (false, [arg]) => self.undeduced_parameter(one, parameter, arg),
            (false, args) => self.refused_follower(one, args) || self.refused_member_type(one, parameter, args),
        };
        if !failed {
            return None;
        }
        let caller = self.program.decl(self.context.function?);
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let [part] = self.program.path(path) else { return None };
        let name = function.name;
        if path.global
            || part.args.is_some()
            || name != part.name
            || self.program.tokens.names.find("main")? != caller.name
            || caller.scope != Program::FILE
            || caller.kind != DeclKind::Function
            || caller.body.is_none()
            || !caller.templates.is_empty()
            || caller.live != Live::Always
            || self.has_library_function(name)
            || self.program.scope_of(Program::FILE).named(name).nth(1).is_some()
            || self.program.reaches(scope, |id| {
                let here = self.program.scope_of(id);
                here.unsure
                    || here.kind == ScopeKind::Class
                    || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            })
            || self.program.may_find_by_argument(name, None)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
        {
            return None;
        }
        Some(Problem::NoOverload { callee: Callee::Script(id), member: Symbol::NONE, given: call.args.len() as u16 })
    }

    fn pointer_pack_mismatch(&self, callee: ExprId, id: DeclId, pack: DeclId, arg: ExprId) -> bool {
        let program = &self.program;
        let function = program.decl(id);
        if self.instances.querying
            || self.instances.element.is_some()
            || self.instances.active_default.is_some()
            || self.asked != 0
            || self.context.behind_return
            || !matches!(program.expr_kind(arg), ExprKind::Literal(Literal::Number(..)))
            || !self.checked_call(callee)
            || function.flags.has(Flags::FRIEND.with(Flags::DELETED))
            || function.at >= self.start(callee)
            || !program.scope_of(Program::FILE).named(function.name).eq([id])
        {
            return false;
        }
        let Some(param) = program.list(function.params).next().map(|id| program.decl(id)) else { return false };
        let Some(TypeNode::Pointer(inner)) = param.ty.map(|node| program.node(node)) else { return false };
        let TypeNode::Named { path, scope } = program.node(inner) else { return false };
        if param.flags.has(Flags::PACK)
            || path.global
            || !matches!(program.path(path), [part] if part.args.is_none())
            || program.find_path(path, scope, &self.library) != Found::Decl(pack)
        {
            return false;
        }
        let Some(body) = self.context.function.and_then(|id| program.decl(id).body) else { return false };
        let StmtKind::Block(list) = program.stmt_kind(body) else { return false };
        let statements = &program.lists[list.start as usize..list.end as usize];
        let k = statements.partition_point(|&stmt| program.stmts[stmt as usize].1.start <= self.start(callee));
        let Some(&stmt) = statements[..k].last() else { return false };
        let expr = match program.stmt_kind(StmtId(stmt)) {
            StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => expr,
            _ => return false,
        };
        let ExprKind::Call { callee: target, args } = program.expr_kind(expr) else { return false };
        target == callee && program.list::<ExprId>(args).eq([arg])
    }

    fn undeduced_parameter(&mut self, one: &Candidate, parameter: DeclId, arg: &Value) -> bool {
        let Some(node) = self.written_type(one, 0) else { return false };
        if let TypeNode::Decltype(expr) = self.program.node(node) {
            if !arg.expr.is_some_and(|e| matches!(self.program.expr_kind(e), ExprKind::Literal(Literal::Number(..)))) {
                return false;
            }
            let found = match self.program.expr_kind(expr) {
                ExprKind::Call { callee, args } if args.is_empty() => self.program.found(callee, &self.library),
                ExprKind::Construct { ty, args, braces: false } if args.is_empty() => {
                    let TypeNode::Named { path, scope } = self.program.node(ty) else { return false };
                    self.program.find_path(path, scope, &self.library)
                }
                _ => return false,
            };
            return found == Found::Decl(parameter);
        }
        let pattern = self.types.signature(one.signature).params[0];
        let (of, Some(Binding::Lvalue)) = self.types.referred(pattern) else { return false };
        let Some((class, wanted)) = self.class_of(of) else { return false };
        let Some((derived, own)) = self.class_of(arg.ty) else { return false };
        if of.constant
            || arg.ty.constant
            || self.program.decl(class).scope != Program::FILE
            || self.program.decl(derived).scope != Program::FILE
            || self.program.decl(class).inner.is_none()
            || self.program.decl(class).flags.has(Flags::INCOMPLETE)
            || !matches!(self.program.node(node), TypeNode::Reference(..))
            || !own.is_empty()
            || class == derived
            || self.program.is_specialised(class)
            || !matches!(&wanted[..], [ty] if !ty.constant && self.types.kind(ty.id) == TyKind::Parameter(0))
            || !arg.expr.is_some_and(|expr| self.typed_local(expr))
        {
            return false;
        }
        let Answer::Yes(bases) = self.bases(arg.ty) else { return false };
        let [(base, Access::Public, false)] = bases[..] else { return false };
        let mut bound = Bound::new(one);
        if !matches!(self.unify(of, base, &mut bound), Answer::Yes(())) {
            return false;
        }
        let Some((inner, args)) = bound.types[0].and_then(|ty| self.class_of(ty)) else { return false };
        args.is_empty() && self.definition(inner).is_some_and(|id| Some(id) == self.definition(derived))
    }

    fn typed_local(&self, expr: ExprId) -> bool {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let decl = self.program.decl(id);
        decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && self.program.scope_of(decl.scope).kind == ScopeKind::Block
            && decl.ty.is_some_and(|ty| {
                matches!(self.program.node(ty), TypeNode::Named { .. } | TypeNode::Pointer(_) | TypeNode::Array(..))
            })
    }

    fn follower_class(&self, ty: QTy) -> Option<DeclId> {
        let (id, args) = self.class_of(ty)?;
        let class = self.definition(id)?;
        let decl = self.program.decl(class);
        (args.is_empty()
            && decl.scope == Program::FILE
            && decl.templates.is_empty()
            && !decl.flags.has(Flags::INCOMPLETE)
            && !decl.flags.has(Flags::SPECIALIZED))
        .then_some(class)
    }

    fn refused_member_type(&mut self, one: &Candidate, parameter: DeclId, args: &[Value]) -> bool {
        let [object, value] = args else { return false };
        let Some(node) = self.written_type(one, 1) else { return false };
        let TypeNode::Named { path, scope } = self.program.node(node) else { return false };
        let [owner, member] = self.program.path(path) else { return false };
        let (of, binding) = self.types.referred(self.types.signature(one.signature).params[0]);
        if path.global
            || owner.args.is_some()
            || member.args.is_some()
            || binding != Some(Binding::Lvalue)
            || !of.constant
            || self.types.kind(of.id) != TyKind::Parameter(0)
            || self.program.find(&[owner.name], false, scope, owner.at, &self.library) != Found::Decl(parameter)
            || !object.expr.is_some_and(|e| self.typed_local(e))
            || !self.text_argument(value)
        {
            return false;
        }
        let Some(class) = self.follower_class(object.ty) else { return false };
        let Some(inner) = self.program.decl(class).inner else { return false };
        let names = self.program.scope_of(inner);
        let Some(alias) = names.named(member.name).next() else { return false };
        let decl = self.program.decl(alias);
        if names.unsure
            || names.named(member.name).nth(1).is_some()
            || decl.kind != DeclKind::Alias
            || decl.access != Access::Public
            || !decl.templates.is_empty()
        {
            return false;
        }
        let Some(ty) = decl.ty else { return false };
        let TypeNode::Named { path, .. } = self.program.node(ty) else { return false };
        let [part] = self.program.path(path) else { return false };
        let Some(number) = Number::named(self.program.tokens.names.text(part.name)) else { return false };
        part.args.is_none()
            && number.is_float()
            && self.convert(value, QTy::number(number), Conversion::Argument).is_no()
    }

    fn text_argument(&self, arg: &Value) -> bool {
        arg.expr.is_some_and(|expr| {
            matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
        })
    }

    fn refused_follower(&mut self, one: &Candidate, args: &[Value]) -> bool {
        let signature = self.types.signature(one.signature).clone();
        let params = &signature.params;
        let start = usize::from(params[0] == QTy::number(Number::Bool));
        let Some(id) = one.decl else { return false };
        let Some(leader) = self.program.list::<DeclId>(self.program.decl(id).params).nth(start) else { return false };
        if start + 1 >= args.len() || start == 1 && args[0].ty != params[0] || !self.types.is_generic(params[start]) {
            return false;
        }
        let follows = |k| {
            let Some(node) = self.written_type(one, k) else { return false };
            let node = match self.program.node(node) {
                TypeNode::Reference(inner, Binding::Lvalue) if self.is_of(args[start].ty, "std::string") => {
                    let TypeNode::Const(ty) = self.program.node(inner) else { return false };
                    ty
                }
                _ => node,
            };
            let TypeNode::Decltype(expr) = self.program.node(node) else { return false };
            self.decltype_name(expr) == Some(leader)
        };
        if !(start + 1..args.len()).all(follows)
            || !matches!(self.deduce_from(params[start], &args[start], &mut Bound::new(one)), Answer::Yes(()))
        {
            return false;
        }
        let (pattern, binding) = self.types.referred(params[start]);
        let first = &args[start];
        let second = &args[start + 1];
        let plain = self.types.kind(pattern.id) == TyKind::Parameter(0);
        let local = |arg: &Value| arg.expr.is_some_and(|expr| self.typed_local(expr));
        let address = |arg: &Value| {
            let Some(expr) = arg.expr else { return false };
            matches!(self.program.expr_kind(expr), ExprKind::Unary { op: Op::Amp, value, .. } if self.typed_local(value))
        };
        let string = |arg: &Value| {
            self.is_of(arg.ty, "std::string")
                && (local(arg)
                    || arg.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Construct { .. })))
        };
        let by_value = plain
            && binding.is_none()
            && self.written_type(one, start).is_some_and(|node| {
                let TypeNode::Named { path, .. } = self.program.node(node) else { return false };
                matches!(self.program.path(path), [part] if part.args.is_none() && !path.global)
            })
            && self
                .written_type(one, start + 1)
                .is_some_and(|node| matches!(self.program.node(node), TypeNode::Decltype(_)));
        if by_value
            && first.ty == second.ty
            && start == 0
            && args.len() == 2
            && local(first)
            && self.is_of(first.ty, "vec2")
        {
            let Some(expr) = second.expr else { return false };
            let ExprKind::Construct { args, braces: false, .. } = self.program.expr_kind(expr) else { return false };
            return args.len() == 2
                && self.program.list::<ExprId>(args).all(|item| {
                    matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(Number::Float64, _)))
                });
        }
        if by_value && start == 1 && self.text_argument(first) && args[0].shape == super::Shape::Literal {
            let Some(expr) = second.expr else { return false };
            let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
            let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return false };
            let [part] = self.program.path(path) else { return false };
            return args.is_empty()
                && part.args.is_none()
                && self.program.tokens.names.text(part.name) == "c_str"
                && self.typed_local(base)
                && self.values[base.0 as usize].is_some_and(|v| self.is_of(v.ty, "std::string"))
                && matches!(self.types.kind(second.ty.id), TyKind::Pointer(to) if to.constant && self.types.kind(to.id) == TyKind::Number(Number::Char));
        }
        if plain && string(first) {
            if start == 1 {
                return local(second)
                    && matches!(self.types.kind(second.ty.id), TyKind::Pointer(to)
                    if to.constant && self.types.kind(to.id) == TyKind::Number(Number::Char));
            }
            return args[1..].iter().all(|arg| string(arg) || self.text_argument(arg));
        }
        if args.len() != 2 || binding.is_some() {
            return false;
        }
        match (self.types.kind(first.ty.id), self.types.kind(second.ty.id)) {
            (TyKind::Pointer(to), TyKind::Pointer(from)) if address(second) => {
                if plain && self.follower_class(to).is_some() && self.follower_class(from).is_some() {
                    return if to.constant && to.id == from.id && !from.constant {
                        local(first)
                    } else {
                        address(first)
                            && matches!(
                                self.relation(from, to),
                                Answer::Yes(Relation::Base {
                                    access: Access::Public,
                                    ambiguous: false,
                                    is_virtual: false
                                })
                            )
                    };
                }
                matches!(self.types.kind(pattern.id), TyKind::Pointer(ty) if self.types.kind(ty.id) == TyKind::Parameter(0))
                    && to == from
                    && self.number_of(to).is_some()
                    && address(first)
            }
            (TyKind::Pointer(to), TyKind::Array(from, Some(_))) => {
                plain && to == from && self.number_of(to).is_some() && local(first) && local(second)
            }
            (TyKind::Number(Number::Float64), TyKind::Class(Owner::Script(_), _)) if plain && local(second) => {
                first.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Literal(_)))
                    && self.follower_class(second.ty).is_some()
                    && matches!(self.convert(second, first.ty, Conversion::Argument), Answer::Yes(Rank::User))
            }
            (TyKind::Class(owner, _), _) if first.ty == second.ty && local(first) && local(second) => match owner {
                Owner::Script(_) => plain && self.follower_class(first.ty).is_some(),
                Owner::Library(_) => ["std::vector", "std::optional"]
                    .iter()
                    .any(|ty| self.is_of(pattern, ty) && self.is_of(first.ty, ty)),
            },
            _ => false,
        }
    }
}

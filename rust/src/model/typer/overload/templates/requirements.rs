use super::{
    Access, Binding, Call, Candidate, Choice, Decl, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Init,
    LibraryName, Live, Op, Overloads, Owner, Place, Problem, Program, ScopeKind, Symbol, TyKind, TypeNode, Typer,
};
use crate::model::problem::{Kind, Parts};
use crate::model::syntax::{Constant, Literal, StmtKind, TypeNodeId};
use crate::model::typer::call::{UNCHECKABLE, UNSATISFIED};
use crate::model::typer::{Init::Argument, Shape, Value};
use crate::model::types::{Number, QTy, SignatureId};

static REQUIREMENT_CALL: Kind = Kind {
    rule: "constant",
    text: "cannot evaluate this `requires`: the call to `{name}` has an unchecked requirement",
    live: &[Live::Always],
    silent: None,
};
static CLASS_SIZE: Kind = Kind {
    rule: "declaration",
    text: "`sizeof` cannot form {type}: the class template's constraint is not satisfied",
    live: &[Live::Always],
    silent: None,
};
static PRIMARY_VALUE: Kind = Kind {
    rule: "constant",
    text: "this `static_assert` is false: the constraint excludes the specialization of `{name}`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    fn applied_unary(&mut self, one: &Candidate, arg: &Value) -> Option<(Decl, SignatureId)> {
        let (decl, parameter, _) = self.unary_template(one)?;
        if one.templates != 1
            || one.on_object
            || parameter.constraint.is_some()
            || decl.flags != Flags::default()
            || decl.scope != Program::FILE
            || decl.at >= self.start(arg.expr?)
            || decl.arguments.is_some()
            || self.number_of(self.types.signature(one.signature).result).is_none()
        {
            return None;
        }
        let signature = self.deduce(one, &[], &[*arg]).yes()?;
        let [target] = self.types.signature(signature).params[..] else { return None };
        (self.types.referred(target).0.id == arg.ty.id
            && self.argument_sequence(arg, target, Argument).yes()?.is_exact())
        .then_some((decl, signature))
    }

    pub(in crate::model::typer) fn required_argument(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
    ) -> Option<Problem> {
        let [arg] = call.args else { return None };
        let first = set.list.first()?;
        let decl = *self.program.decl(first.decl?);
        let test = decl.constraint?;
        if !set.complete
            || set.list.len() > super::super::LINEAR
            || !self.context.in_body_prefix
            || !self.program.stuck.is_empty()
            || arg.place != Place::Object
            || arg.ty.constant
            || call.object.is_some()
            || self.instances.element.is_some()
            || !self.direct_template_call(callee, call, &decl, set.list.len())
        {
            return None;
        }
        let body = self.program.decl(self.context.function?).body?;
        let stmt = self.direct_statement(body, self.start(expr))?;
        if !matches!(stmt, StmtKind::Expr(e) | StmtKind::Return(Some(e)) if e == expr) {
            return None;
        }
        let (_, signature) = self.applied_unary(first, arg)?;
        let parts = Parts { names: [decl.name; 2], types: [Some(arg.ty), None], ..Parts::default() };
        if set.list.len() > 1 {
            if !matches!(choice, Choice::Unknown)
                || self.types.signature(signature).params[..] != [arg.ty]
                || !self.unbound_concept_receiver(&decl, test, arg.ty)?
            {
                return None;
            }
            let mut fallback = false;
            for other in &set.list[1..] {
                let (next, other_sig) = self.applied_unary(other, arg)?;
                if next.name != decl.name || other_sig != signature {
                    return None;
                }
                fallback |= !self.is_constrained(other);
            }
            return fallback.then_some(Problem::Other { kind: &UNCHECKABLE, parts });
        }
        let Choice::One { candidate, .. } = choice else { return None };
        let item = self.parameterless_requirement(test)?;
        if candidate.decl != first.decl || candidate.signature != signature || candidate.templates != 0 {
            return None;
        }
        let param = self.program.list(decl.params).next()?;
        let target = self.types.signature(signature).params[0];
        let kind = match self.program.expr_kind(item) {
            ExprKind::Call { callee, args } if args.len() == 1 && target == arg.ty => {
                let value = self.program.list(args).next()?;
                if self.program.found(value, &self.library) != Found::Decl(param)
                    || !self.numeric_requirement(callee, arg.ty)?
                {
                    return None;
                }
                &UNCHECKABLE
            }
            ExprKind::Index { base, args } if args.len() == 1 => {
                let index = self.program.list(args).next()?;
                let TyKind::Class(_, list) = self.types.kind(arg.ty.id) else { return None };
                let [element] = self.types.args(list)[..] else { return None };
                if self.types.referred(target) != (arg.ty.with_const(true), Some(Binding::Lvalue))
                    || self.program.found(base, &self.library) != Found::Decl(param)
                    || !matches!(
                        self.program.expr_kind(index),
                        ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(0))))
                    )
                    || !self.is_of(arg.ty, "std::vector")
                    || self.number_of(element).is_none()
                    || element == QTy::BOOL
                {
                    return None;
                }
                &UNSATISFIED
            }
            _ => return None,
        };
        Some(Problem::Other { kind, parts })
    }

    fn parameterless_requirement(&self, test: ExprId) -> Option<ExprId> {
        let (params, item) = self.program.single_requirement(test)?;
        let tokens = &self.program.tokens;
        let head = tokens.at_offset(self.start(test));
        (params.is_empty() && tokens.name(head) == Some(Symbol::REQUIRES) && tokens.is(head + 1, Op::OpenBrace))
            .then_some(item)
    }

    fn numeric_requirement(&mut self, callee: ExprId, ty: QTy) -> Option<bool> {
        self.number_of(ty)?;
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let [space, part] = self.program.path(path) else { return None };
        if space.name != Symbol::STD || path.global || space.args.is_some() || part.args.is_some() {
            return None;
        }
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return None };
        let set = self.library.functions(k, &mut self.types);
        let mut exact = 0;
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            let [target] = sig.params[..] else { return None };
            if one.templates != 0
                || sig.variadic
                || sig.required != 1
                || self.number_of(target).is_none()
                || sig.result != target
            {
                return None;
            }
            exact += usize::from(ty == target);
        }
        Some(set.complete && exact == 1)
    }

    fn unbound_concept_receiver(&self, decl: &Decl, test: ExprId, ty: QTy) -> Option<bool> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(test) else { return None };
        let [part] = p.path(path) else { return None };
        let node = p.list(part.args.filter(|args| args.len() == 1)?).next()?;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let Found::Decl(id) = p.found(test, &self.library) else { return None };
        let concept = p.decl(id);
        if concept.kind != DeclKind::Concept
            || concept.scope != Program::FILE
            || concept.at >= part.at
            || !p.scope_of(concept.scope).named(part.name).eq([id])
            || concept.templates.len() != 1
            || p.find_path(path, scope, &self.library) != Found::Decl(p.list(decl.templates).next()?)
        {
            return None;
        }
        let (params, item) = p.single_requirement(concept.constraint?)?;
        let param = p.decl(p.list(params).next().filter(|_| params.len() == 1)?);
        let TypeNode::Const(inner) = p.node(param.ty?) else { return None };
        let TypeNode::Named { path, scope } = p.node(inner) else { return None };
        let own = p.list(concept.templates).next()?;
        let ExprKind::Call { callee, args } = p.expr_kind(item) else { return None };
        let ExprKind::Member { base, path: method, arrow: false } = p.expr_kind(callee) else { return None };
        let [name] = p.path(method) else { return None };
        let ExprKind::Name { path: object, scope: around } = p.expr_kind(base) else { return None };
        let [receiver] = p.path(object) else { return None };
        let text = p.tokens.names.text(receiver.name);
        Some(
            args.is_empty()
                && name.args.is_none()
                && !object.global
                && receiver.args.is_none()
                && receiver.name != param.name
                && p.decl(own).kind == DeclKind::TypeParameter
                && p.decl(own).constraint.is_none()
                && p.find_path(path, scope, &self.library) == Found::Decl(own)
                && p.found(base, &self.library) == Found::Nothing
                && !text.starts_with("__")
                && !receiver.name.is_reserved()
                && p.find(&[receiver.name], false, around, u32::MAX, &self.library) == Found::Nothing
                && !crate::api::is_global_name(text)
                && !self.library.is_known_somewhere(text)
                && self.ordinary_method(ty, name.name),
        )
    }

    fn ordinary_method(&self, ty: QTy, name: Symbol) -> bool {
        let TyKind::Class(Owner::Script(id), args) = self.types.kind(ty.id) else { return false };
        let class = self.program.decl(id);
        let Some(inner) = class.inner else { return false };
        let scope = self.program.scope_of(inner);
        let mut methods = scope.named(name);
        let Some(method) = methods.next().map(|id| self.program.decl(id)) else { return false };
        self.types.args(args).is_empty()
            && class.scope == Program::FILE
            && class.templates.is_empty()
            && class.arguments.is_none()
            && !scope.unsure
            && self.gives_nothing(id)
            && methods.next().is_none()
            && method.kind == DeclKind::Function
            && method.access == Access::Public
            && method.params.is_empty()
            && method.body.is_some()
            && method.constraint.is_none()
            && method.templates.is_empty()
            && !method.flags.has(Flags::DELETED)
    }
}

impl Typer {
    pub(in crate::model::typer) fn constraint_query(&mut self, stmt: StmtKind) -> Option<(u32, Problem)> {
        if self.instances.querying
            || self.instances.element.is_some()
            || self.context.behind_return
            || self.context.live != Live::Always
            || self.asked != 0
            || !self.program.stuck.is_empty()
            || self.context.arguments.is_some()
        {
            return None;
        }
        let expr = match stmt {
            StmtKind::Return(Some(expr)) => expr,
            StmtKind::Local(locals) if locals.len() == 1 => {
                let decl = self.program.decl(self.program.list(locals).next()?);
                let Init::Value(value) = decl.init else { return None };
                if decl.kind != DeclKind::Variable || decl.live != Live::Always || decl.flags != Flags::default() {
                    return None;
                }
                value
            }
            StmtKind::Assert(test) => return self.excluded_specialization(test),
            StmtKind::If { first: None, test: Some(test), constant: true, .. } => {
                let item = self.parameterless_requirement(test)?;
                let name = self.queried_template(item)?;
                let parts = Parts { names: [name; 2], ..Parts::default() };
                return Some((self.start(test), Problem::Other { kind: &REQUIREMENT_CALL, parts }));
            }
            _ => return None,
        };
        if self.program.expr_kind(expr) != ExprKind::SizeOf {
            return None;
        }
        let scope = *self.program.homes.get(&expr)?;
        let at = self.start(expr);
        let tokens = &self.program.tokens;
        let head = tokens.at_offset(at);
        let first = head + 2;
        let close = tokens.partner(head + 1)?;
        if tokens.name(head) != Some(Symbol::SIZEOF)
            || !tokens.is(head + 1, Op::OpenParen)
            || tokens.get(close).end != self.program.expr_span(expr).end
            || !self.checked_caller(scope, at)
            || !tokens.name(first).is_some_and(|word| !word.is_reserved())
        {
            return None;
        }
        if close == first + 4
            && tokens.is(first + 1, Op::OpenParen)
            && tokens.is(first + 3, Op::CloseParen)
            && tokens.name(first + 2).is_some_and(|word| !word.is_reserved())
        {
            let name = self.without_instances(|typer| {
                typer.read_more(
                    first,
                    close,
                    scope,
                    |parser| Some(parser.expression()),
                    |typer, item| typer.queried_template(item),
                )
            })??;
            let parts = Parts { names: [name; 2], ..Parts::default() };
            return Some((at, Problem::Other { kind: &UNCHECKABLE, parts }));
        }
        if !(close == first + 4
            || close == first + 6 && tokens.name(first + 2) == Some(Symbol::STD) && tokens.is(first + 3, Op::Scope))
            || !tokens.is(first + 1, Op::Less)
            || !tokens.is(close - 1, Op::Greater)
            || tokens.name(close - 2).is_none()
        {
            return None;
        }
        let ty = self.without_instances(|typer| {
            typer.read_more(
                first,
                close,
                scope,
                |parser| parser.sized_type(),
                |typer, node| typer.refused_class_size(node),
            )
        })??;
        let parts = Parts { types: [Some(ty), None], ..Parts::default() };
        Some((at, Problem::Other { kind: &CLASS_SIZE, parts }))
    }

    fn queried_template(&mut self, item: ExprId) -> Option<Symbol> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(item) else { return None };
        let arg = p.list(args).next().filter(|_| args.len() == 1)?;
        let Found::Decl(local) = p.found(arg, &self.library) else { return None };
        let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let decl = *p.decl(id);
        let requirement = self.parameterless_requirement(decl.constraint?)?;
        let ExprKind::Call { callee: member, args } = p.expr_kind(requirement) else { return None };
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(member) else { return None };
        let &[method] = p.path(path) else { return None };
        if !args.is_empty()
            || method.args.is_some()
            || path.global
            || p.found(base, &self.library) != Found::Decl(p.list(decl.params).next()?)
            || p.decl(local).at >= self.start(callee)
            || p.decl(local).live != Live::Always
            || p.scope_of(p.decl(local).scope).kind != ScopeKind::Block
        {
            return None;
        }
        let ty = self.declared(local);
        let value = Value { expr: Some(arg), ..Value::object(ty, Shape::Name) };
        let call = Call { object: None, explicit: &[], args: &[value], how: Argument };
        if ty.constant || !self.ordinary_method(ty, method.name) || !self.direct_template_call(callee, call, &decl, 1) {
            return None;
        }
        let set = self.candidates(&[id], &[]);
        let [one] = set.list[..] else { return None };
        let (_, sig) = self.applied_unary(&one, &value)?;
        (set.complete && self.types.signature(sig).params[..] == [ty]).then_some(decl.name)
    }

    fn refused_class_size(&mut self, node: TypeNodeId) -> Option<QTy> {
        let TypeNode::Named { path, scope } = self.program.node(node) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let Found::Decl(id) = self.program.find_path(path, scope, &self.library) else { return None };
        let decl = *self.program.decl(id);
        if decl.at >= part.at
            || decl.arguments.is_some()
            || decl.flags.has(Flags::SPECIALIZED)
            || !self.program.scope_of(Program::FILE).named(part.name).eq([id])
            || self.program.is_specialised(id)
        {
            return None;
        }
        let ty = self.resolve(node);
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(ty.id) else { return None };
        let [argument] = self.types.args(args)[..] else { return None };
        (class == id && self.excluded_class(id, argument)?).then_some(ty)
    }

    fn excluded_class(&mut self, id: DeclId, arg: QTy) -> Option<bool> {
        let p = &self.program;
        let class = *p.decl(id);
        if class.kind != DeclKind::Class
            || class.inner.is_none()
            || class.scope != Program::FILE
            || class.constraint.is_some()
            || class.templates.len() != 1
            || self.is_open(arg)
            || arg.constant
        {
            return None;
        }
        match self.types.kind(arg.id) {
            TyKind::Class(Owner::Script(id), list) if self.types.args(list).is_empty() && self.gives_nothing(id) => {}
            _ if self.is_of(arg, "std::string") => {}
            _ => return None,
        }
        let param = p.decl(p.list(class.templates).next()?);
        let test = param.constraint?;
        let Found::Decl(concept) = p.found(test, &self.library) else { return None };
        let concept = p.decl(concept);
        if param.kind != DeclKind::TypeParameter
            || param.flags.has(Flags::PACK)
            || concept.kind != DeclKind::Concept
            || concept.scope != Program::FILE
            || concept.at >= class.at
            || concept.templates.len() != 1
            || p.scope_of(concept.scope).named(concept.name).count() != 1
        {
            return None;
        }
        let own = p.list(concept.templates).next()?;
        let numeric = |expr| {
            let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
            let [space, name] = p.path(path) else { return None };
            let node = p.list(name.args.filter(|args| args.len() == 1)?).next()?;
            let TypeNode::Named { path, scope } = p.node(node) else { return None };
            Some(
                space.name == Symbol::STD
                    && space.args.is_none()
                    && p.find_path(path, scope, &self.library) == Found::Decl(own)
                    && matches!(
                        p.tokens.names.text(name.name),
                        "is_arithmetic_v" | "is_integral_v" | "is_floating_point_v" | "integral" | "floating_point"
                    ),
            )
        };
        let arithmetic = match p.expr_kind(concept.constraint?) {
            ExprKind::Binary { op: Op::Or, left, right } => numeric(left)? && numeric(right)?,
            _ => numeric(concept.constraint?)?,
        };
        let ty = self.types.class(Owner::Script(id), &[arg]).plain();
        Some(arithmetic && self.fulfills(ty, &class) == Some(false))
    }

    fn excluded_specialization(&mut self, test: ExprId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let ExprKind::Binary { op: Op::Equal, left, right } = p.expr_kind(test) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(left) else { return None };
        let &[class, member] = p.path(path) else { return None };
        let literal = |expr| match p.expr_kind(expr) {
            ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) => i32::try_from(n).ok(),
            _ => None,
        };
        let target = literal(right)?;
        let node = p.list(class.args.filter(|args| args.len() == 1)?).next()?;
        let defs: Vec<_> = p.scope_of(Program::FILE).named(class.name).take(3).collect();
        let [primary, special] = defs[..] else { return None };
        let (first, second) = (p.decl(primary), p.decl(special));
        let own = p.list(first.templates).next()?;
        if path.global
            || member.args.is_some()
            || !self.checked_caller(scope, class.at)
            || p.find(&[class.name], false, scope, class.at, &self.library) != Found::Decl(primary)
            || first.kind != DeclKind::Class
            || first.arguments.is_some()
            || first.templates.len() != 1
            || first.constraint.is_some()
            || p.decl(own).kind != DeclKind::TypeParameter
            || p.decl(own).constraint.is_some()
            || !second.flags.has(Flags::SPECIALIZED)
            || second.at <= first.at
            || second.at >= class.at
        {
            return None;
        }
        let own = p.list(second.templates).next()?;
        let identity = p.list(second.arguments.filter(|args| args.len() == 1)?).next()?;
        let TypeNode::Named { path, scope } = p.node(identity) else { return None };
        if p.find_path(path, scope, &self.library) != Found::Decl(own)
            || !matches!(p.node(node), TypeNode::Named { .. })
        {
            return None;
        }
        let inner = p.scope_of(first.inner?);
        let members: Vec<_> = inner.named(member.name).take(2).collect();
        let [id] = members[..] else { return None };
        let field = p.decl(id);
        let Init::Value(init) = field.init else { return None };
        let ty = field.ty?;
        if inner.unsure
            || !matches!(field.kind, DeclKind::Variable | DeclKind::Field)
            || field.access != Access::Public
            || !field.flags.has(Flags::STATIC)
            || !field.flags.has(Flags::CONSTEXPR)
            || literal(init)? == target
        {
            return None;
        }
        let arg = self.resolve(node);
        let parts = Parts { names: [class.name; 2], ..Parts::default() };
        (self.resolve(ty).without_const() == QTy::INT32 && self.excluded_class(special, arg)?)
            .then_some((class.at, Problem::Other { kind: &PRIMARY_VALUE, parts }))
    }
}

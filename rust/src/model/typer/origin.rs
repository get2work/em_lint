use super::{Init, Place, Shape, Typer, Value};
use crate::model::library::LibraryName;
use crate::model::problem::Problem;
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Init as Start, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Literal, StmtKind, TypeNode};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

impl Typer {
    pub(super) fn identity_input(&self, expr: ExprId) -> Option<ExprId> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Lambda(function) = p.expr_kind(callee) else { return None };
        let decl = p.decl(function);
        if !self.plain_operator_body()
            || args.len() != 1
            || decl.params.len() != 1
            || !decl.inits.is_empty()
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
            || p.node(decl.ty?) != TypeNode::Auto
        {
            return None;
        }
        let StmtKind::Block(body) = p.stmt_kind(decl.body?) else { return None };
        let StmtKind::Return(Some(name)) = p.stmt_kind(p.list(body).next()?) else { return None };
        let Found::Decl(param) = p.found(name, &self.library) else { return None };
        if body.len() != 1 || p.list(decl.params).next() != Some(param) {
            return None;
        }
        match p.node(p.decl(param).ty?) {
            TypeNode::Auto => {}
            TypeNode::Reference(inner, Binding::Rvalue) if p.node(inner) == TypeNode::Auto => {}
            _ => return None,
        }
        p.list(args).next()
    }

    fn read_local(&self, expr: ExprId) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let d = p.decl(id);
        let scope = p.scope_of(d.scope);
        (!path.global
            && part.args.is_none()
            && d.at < part.at
            && d.name == part.name
            && d.live == Live::Always
            && !d.flags.has(Flags::STATIC.with(Flags::EXTERN))
            && !scope.unsure
            && scope.named(d.name).eq([id])
            && matches!(
                (d.kind, scope.kind),
                (DeclKind::Variable, ScopeKind::Block) | (DeclKind::Parameter, ScopeKind::Function)
            ))
        .then_some(id)
    }

    fn member_object(&mut self, left: ExprId, right: ExprId) -> Option<QTy> {
        let p = &self.program;
        self.read_local(left)?;
        let (class, args) = self.class_of(self.values[left.0 as usize]?.ty)?;
        let owner = p.decl(class);
        let pointer = p.decl(self.read_local(right)?);
        let Start::Value(init) = pointer.init else { return None };
        let ExprKind::Unary { op: Op::Amp, value, .. } = p.expr_kind(init) else { return None };
        let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
        let [record, member] = p.path(path) else { return None };
        let tokens = &p.tokens;
        let k = tokens.at_offset(pointer.at);
        let scope = p.scope_of(owner.inner?);
        let field = scope.named(member.name).next()?;
        let d = p.decl(field);
        if !args.is_empty()
            || owner.scope != Program::FILE
            || !owner.templates.is_empty()
            || !p.bases_of(class).is_empty()
            || path.global
            || record.name != owner.name
            || record.args.is_some()
            || member.args.is_some()
            || p.node(pointer.ty?) != TypeNode::Opaque
            || tokens.name(k.checked_sub(3)?) != Some(owner.name)
            || !tokens.is(k - 2, Op::Scope)
            || !tokens.is(k - 1, Op::Star)
            || scope.unsure
            || !scope.named(d.name).eq([field])
            || d.kind != DeclKind::Field
            || d.access != Access::Public
            || d.flags != Flags::default()
        {
            return None;
        }
        let ty = self.declared(field);
        (self.types.referred(ty).1.is_none() && !self.is_open(ty)).then_some(ty)
    }

    fn copied_result(&mut self, expr: ExprId) -> Option<QTy> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Lambda(function) = p.expr_kind(callee) else { return None };
        let d = p.decl(function);
        let ty = if args.is_empty() {
            let StmtKind::Block(body) = p.stmt_kind(d.body?) else { return None };
            let StmtKind::Return(Some(name)) = p.stmt_kind(p.list(body).next()?) else { return None };
            let capture = p.list(d.inits).next()?;
            if body.len() != 1
                || !d.params.is_empty()
                || d.inits.len() != 1
                || !d.templates.is_empty()
                || d.live != Live::Always
                || d.constraint.is_some()
                || d.flags.has(Flags::VARIADIC)
                || p.node(d.ty?) != TypeNode::Auto
                || !matches!(p.expr_kind(capture), ExprKind::Capture { by_reference: true, name: None, value: None })
            {
                return None;
            }
            let local = self.read_local(name)?;
            if p.decl(local).at >= d.at || !matches!(p.node(p.decl(local).ty?), TypeNode::Named { .. }) {
                return None;
            }
            let declared = self.declared(local);
            if declared.is_unknown() {
                self.written_instance(local)?
            } else {
                declared
            }
        } else {
            let arg = self.identity_input(expr)?;
            match p.expr_kind(arg) {
                ExprKind::Name { .. } => {
                    self.read_local(arg)?;
                    self.values[arg.0 as usize]?.ty
                }
                ExprKind::Literal(Literal::Number(..)) => self.values[arg.0 as usize]?.ty,
                ExprKind::Binary { op: Op::DotStar, left, right } => self.member_object(left, right)?,
                _ => return None,
            }
        };
        (!self.is_open(ty) && matches!(self.types.kind(ty.id), TyKind::Class(Owner::Script(_), _) | TyKind::Number(_)))
            .then_some(ty.without_const())
    }

    fn written_instance(&mut self, local: DeclId) -> Option<QTy> {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(p.decl(local).ty?) else { return None };
        let [part] = p.path(path) else { return None };
        let args = part.args?;
        let Found::Decl(id) = p.find_path(path, scope, &self.library) else { return None };
        let d = p.decl(id);
        if path.global
            || d.kind != DeclKind::Class
            || d.scope != Program::FILE
            || d.at >= part.at
            || d.inner.is_none()
            || !p.is_specialised(id)
            || d.templates.len() != 1
            || args.len() != 1
            || p.decl(p.list(d.templates).next()?).kind != DeclKind::TypeParameter
        {
            return None;
        }
        let TypeNode::Named { path, .. } = p.node(p.list(args).next()?) else { return None };
        let [item] = p.path(path) else { return None };
        if path.global || item.args.is_some() {
            return None;
        }
        let scalar = QTy::number(Number::named(p.tokens.names.text(item.name))?);
        Some(self.types.class(Owner::Script(id), &[scalar]).plain())
    }

    fn deduced_field(&self, expr: ExprId) -> Option<QTy> {
        let p = &self.program;
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let ExprKind::Construct { ty, args, .. } = p.expr_kind(base) else { return None };
        let id = self.written_record(ty)?;
        let class = p.decl(id);
        let scope = p.scope_of(class.inner?);
        let param = p.list(class.templates).next()?;
        let t = p.decl(param);
        let field = p.decl(scope.decls().next()?);
        let TypeNode::Named { path, scope: at } = p.node(field.ty?) else { return None };
        if part.args.is_some()
            || args.len() != 1
            || class.kind != DeclKind::Class
            || class.scope != Program::FILE
            || class.templates.len() != 1
            || class.arguments.is_some()
            || class.constraint.is_some()
            || class.flags.has(Flags::UNION.with(Flags::INTERFACE))
            || !p.bases_of(id).is_empty()
            || !p.scope_of(Program::FILE).named(class.name).eq([id])
            || p.is_specialised(id)
            || t.kind != DeclKind::TypeParameter
            || t.ty.is_some()
            || t.constraint.is_some()
            || t.flags.has(Flags::PACK)
            || scope.unsure
            || scope.decls().nth(1).is_some()
            || field.kind != DeclKind::Field
            || field.name != part.name
            || field.access != Access::Public
            || field.flags != Flags::default()
            || field.init != Start::None
            || path.global
            || !matches!(p.path(path), [one] if one.name == t.name && one.args.is_none())
            || p.find_path(path, at, &self.library) != Found::Decl(param)
        {
            return None;
        }
        let item = p.list(args).next()?;
        match p.expr_kind(item) {
            ExprKind::Literal(Literal::Number(number, Some(_))) => Some(QTy::number(number)),
            ExprKind::Name { .. } => {
                self.read_local(item)?;
                let ty = self.values[item.0 as usize]?.ty;
                self.number_of(ty).map(QTy::number)
            }
            _ => None,
        }
    }

    fn direct_origin(&self, expr: ExprId) -> Option<StmtKind> {
        if !self.context.in_body_prefix
            || self.context.after_exit
            || !self.plain_operator_body()
            || self.instances.querying
            || self.instances.element.is_some()
            || self.asked != 0
        {
            return None;
        }
        self.direct_statement(self.program.decl(self.context.function?).body?, self.start(expr))
    }

    pub(super) fn temporary_result(&mut self, value: Value) -> Option<Value> {
        if !value.ty.is_unknown() {
            return None;
        }
        let expr = value.expr?;
        let StmtKind::Local(locals) = self.direct_origin(expr)? else { return None };
        let d = self.program.decl(self.program.list(locals).next()?);
        if locals.len() != 1
            || d.kind != DeclKind::Variable
            || d.flags != Flags::default()
            || d.init != Start::Value(expr)
            || d.live != Live::Always
            || self.program.scope_of(d.scope).unsure
        {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Call { .. } => {
                Some(Value { ty: self.copied_result(expr)?, place: Place::Temporary, shape: Shape::Call, ..value })
            }
            ExprKind::Member { .. } => {
                Some(Value { ty: self.deduced_field(expr)?, place: Place::Moved, shape: Shape::Field, ..value })
            }
            _ => None,
        }
    }

    fn copied_map_key(&self, expr: ExprId) -> Option<()> {
        let range = self.context.prefix_range?;
        let p = &self.program;
        let Found::Decl(binding) = p.found(expr, &self.library) else { return None };
        let d = p.decl(binding);
        let f = p.decl(self.context.function?);
        let StmtKind::Each { locals, bindings: true, range: source, body } = self.direct_statement(f.body?, d.at)?
        else {
            return None;
        };
        let StmtKind::Block(stmts) = p.stmt_kind(body) else { return None };
        let StmtKind::Local(copy) = p.stmt_kind(p.list(stmts).next()?) else { return None };
        let target = p.decl(p.list(copy).next()?);
        let map = self.values[range.0 as usize]?.ty;
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(map.id) else { return None };
        let container = p.decl(self.read_local(range)?);
        let TypeNode::Named { path, scope } = p.node(container.ty?) else { return None };
        (self.loop_parts.contains(&binding)
            && d.kind == DeclKind::Binding
            && p.node(d.ty?) == TypeNode::Auto
            && locals.len() == 2
            && p.list(locals).next() == Some(binding)
            && source == range
            && copy.len() == 1
            && target.init == Start::Value(expr)
            && target.flags == Flags::default()
            && !self.context.after_exit
            && self.checked_caller(d.scope, d.at)
            && !self.instances.querying
            && self.asked == 0
            && self.is_of(map, "std::map")
            && p.find_path(path, scope, &self.library) == Found::Library(LibraryName::Type(k))
            && matches!(self.types.args(args)[..], [key, item] if key == QTy::INT32 && self.number_of(item).is_some())
            && [Symbol::BEGIN, Symbol::END].iter().all(|&name| {
                p.scope_of(Program::FILE).named(name).next().is_none() && !p.may_find_by_argument(name, None)
            }))
        .then_some(())
    }

    pub(super) fn refused_origin(&mut self, value: Value, to: QTy, how: Init) -> Option<(Value, Problem)> {
        if how == Init::Copy
            && value.ty == QTy::INT32.with_const(true)
            && self.is_of(to, "std::string")
            && self.context.prefix_range.is_some()
        {
            self.copied_map_key(value.expr?)?;
            return Some((value, Problem::Convert { how, from: value.ty, to }));
        }
        if !value.ty.is_unknown() || self.is_open(to) {
            return None;
        }
        match how {
            Init::Copy => {
                let (target, Some(Binding::Lvalue)) = self.types.referred(to) else { return None };
                if target.constant {
                    return None;
                }
                let source = self.temporary_result(value)?;
                if target != source.ty {
                    let (class, args) = self.class_of(source.ty)?;
                    if self.number_of(target).is_none() || !args.is_empty() || !self.program.bases_of(class).is_empty()
                    {
                        return None;
                    }
                    let conversions = self.conversions(source.ty);
                    let [one] = conversions.list[..] else { return None };
                    let sig = self.types.signature(one.signature);
                    let conversion = self.program.decl(one.decl?);
                    if !conversions.complete
                        || one.explicit
                        || one.templates != 0
                        || sig.constant
                        || sig.result != to
                        || conversion.body.is_none()
                        || conversion.constraint.is_some()
                        || conversion.flags.has(Flags::RVALUE_ONLY.with(Flags::LVALUE_ONLY))
                    {
                        return None;
                    }
                }
                Some((source, Problem::BindTemporary { to }))
            }
            Init::Return => {
                let expr = value.expr?;
                let StmtKind::Return(Some(item)) = self.direct_origin(expr)? else { return None };
                let from = self.deduced_field(expr)?;
                let refused = self.number_of(from) == Some(Number::Char) && self.is_of(to, "std::string")
                    || from == QTy::INT32 && self.is_of(to, "std::vector");
                (item == expr && refused).then_some((
                    Value { ty: from, place: Place::Moved, shape: Shape::Field, ..value },
                    Problem::Convert { how, from, to },
                ))
            }
            _ => None,
        }
    }
}

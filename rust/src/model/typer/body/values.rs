use super::{
    Binding, Constant, Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, How, Init, Kind, Literal, Live,
    Number, Op, Owner, Parts, Place, Problem, Program, QTy, Shape, StmtKind, Symbol, TyKind, TypeNode, TypeNodeId,
    Typer, Value,
};
use crate::base::{HashMap, HashSet};
use crate::model::index::ARGUMENT_DEPENDENT;

static MISSING_PART: Kind = Kind {
    rule: "call-type",
    text: "the result of `std::make_tuple` has {number2} part(s), so there is no `std::get<{number}>`",
    live: &[Live::Always],
    silent: None,
};

static MISSING_DEFAULT_PART: Kind = Kind {
    rule: "call-type",
    text: "the default for `{name}` uses a tuple with {number2} part(s), so there is no `std::get<{number}>`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn missing_tuple_part(&self, expr: ExprId, to: QTy, default: Option<DeclId>) -> Option<Problem> {
        let p = &self.program;
        if to != QTy::INT64
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.instances.querying
            || self.asked != 0
            || p.extent != Extent::Whole
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
        {
            return None;
        }
        let (index, make, items) = self.literal_tuple_index(expr)?;
        let ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(index)))) = p.expr_kind(index) else {
            return None;
        };
        if index < items.len() as i128
            || i32::try_from(index).is_err()
            || !self.has_main()
            || !p.list(items).all(|id| {
                matches!(p.expr_kind(id), ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(_)))))
            })
        {
            return None;
        }
        let ExprKind::Name { path, scope } = p.expr_kind(make) else { return None };
        let [space, part] = p.path(path) else { return None };
        if path.global
            || space.name != Symbol::STD
            || space.args.is_some()
            || part.args.is_some()
            || p.reaches(scope, |id| {
                let here = p.scope_of(id);
                here.unsure
                    || here.named(Symbol::STD).next().is_some()
                    || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            })
        {
            return None;
        }
        let function = p.decl(self.context.function?);
        if !function.templates.is_empty()
            || function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED).with(Flags::VARIADIC).with(Flags::DELETED))
        {
            return None;
        }
        let (kind, name, node) = if let Some(param) = default {
            let d = p.decl(param);
            if !matches!(function.kind, DeclKind::Function | DeclKind::Constructor)
                || d.name == Symbol::NONE
                || d.flags != Flags::default()
                || d.init != Init::Value(expr)
            {
                return None;
            }
            if function.scope != Program::FILE {
                let parent = p.decl(self.context.class?);
                if parent.scope != Program::FILE
                    || parent.inner != Some(function.scope)
                    || !parent.templates.is_empty()
                    || parent.arguments.is_some()
                    || parent.live != Live::Always
                {
                    return None;
                }
            }
            (&MISSING_DEFAULT_PART, d.name, d.ty?)
        } else {
            if !self.context.in_body_prefix || !self.checked_call(make) {
                return None;
            }
            let node = match self.direct_statement(function.body?, self.start(expr))? {
                StmtKind::Return(Some(value)) if expr == value => function.ty?,
                StmtKind::Local(locals) => {
                    let d = self.single_field_local(locals)?;
                    (d.init == Init::Value(expr)).then_some(d.ty?)?
                }
                _ => return None,
            };
            (&MISSING_PART, Symbol::NONE, node)
        };
        let parts = Parts { names: [name; 2], numbers: [index as i64, items.len() as i64], ..Parts::default() };
        self.written_scalar(node, Number::Int64, false).then_some(Problem::Other { kind, parts })
    }

    fn written_scalar(&self, node: TypeNodeId, number: Number, constant: bool) -> bool {
        let p = &self.program;
        let ty = match p.node(node) {
            TypeNode::Const(inner) if constant => p.node(inner),
            ty if !constant => ty,
            _ => return false,
        };
        let TypeNode::Named { path, .. } = ty else { return false };
        let [part] = p.path(path) else { return false };
        !path.global && part.args.is_none() && Number::named(p.tokens.names.text(part.name)) == Some(number)
    }

    fn integer_storage(&self, expr: ExprId) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        (!path.global
            && part.name == decl.name
            && part.args.is_none()
            && decl.at < part.at
            && decl.kind == DeclKind::Variable
            && decl.flags == Flags::default()
            && decl.live == Live::Always
            && p.scope_of(decl.scope).named(decl.name).eq([id])
            && p.tokens.name(p.tokens.at_offset(decl.at)) == Some(decl.name))
        .then_some(id)
    }

    fn local_integer(&self, expr: ExprId) -> Option<&Decl> {
        let decl = self.program.decl(self.integer_storage(expr)?);
        let body = self.program.decl(self.context.function?).body?;
        let StmtKind::Local(locals) = self.direct_statement(body, decl.at)? else { return None };
        (self.name_count(decl.name) == 2 && self.single_field_local(locals)?.at == decl.at).then_some(decl)
    }

    fn returned_storage(&self, getter: &Decl) -> Option<(DeclId, ExprId)> {
        let p = &self.program;
        let StmtKind::Block(body) = p.stmt_kind(getter.body?) else { return None };
        let StmtKind::Return(Some(source)) = p.stmt_kind(p.list(body).next()?) else { return None };
        let id = self.integer_storage(source)?;
        (body.len() == 1 && p.decl(id).scope == Program::FILE && p.decl(id).at < getter.at).then_some((id, source))
    }

    fn unused_accessors(&self, storage: DeclId) -> usize {
        let counts = self.unused_accessors.get_or_init(|| {
            let p = &self.program;
            let mut seen = HashSet::default();
            let mut counts = HashMap::default();
            for f in &p.decls {
                if f.kind != DeclKind::Function
                    || f.scope != Program::FILE
                    || !f.params.is_empty()
                    || !f.templates.is_empty()
                    || f.flags != Flags::default()
                    || f.constraint.is_some()
                    || f.arguments.is_some()
                    || f.name.is_reserved()
                    || matches!(f.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
                    || p.tokens.name(p.tokens.at_offset(f.at)) != Some(f.name)
                    || self.name_count(f.name) != 1
                {
                    continue;
                }
                let Some(TypeNode::Reference(inner, Binding::Lvalue)) = f.ty.map(|ty| p.node(ty)) else { continue };
                if !self.written_scalar(inner, Number::Int32, false) {
                    continue;
                }
                if let Some((id, expr)) = self.returned_storage(f) {
                    if seen.insert(self.start(expr)) {
                        *counts.entry(id).or_default() += 1;
                    }
                }
            }
            counts
        });
        counts.get(&storage).copied().unwrap_or_default()
    }

    fn positive_source(&self, arg: &Value) -> Option<Value> {
        let p = &self.program;
        let expr = arg.expr?;
        let (decl, local) = match p.expr_kind(expr) {
            ExprKind::Unary { op: Op::Star, value, postfix: false } if arg.shape == Shape::Pointee => {
                let ptr = self.local_integer(value)?;
                let TypeNode::Pointer(inner) = p.node(ptr.ty?) else { return None };
                let Init::Value(init) = ptr.init else { return None };
                let ExprKind::Unary { op: Op::Amp, value, postfix: false } = p.expr_kind(init) else { return None };
                let source = self.local_integer(value)?;
                if !self.written_scalar(inner, Number::Int32, true) || source.at >= ptr.at || source.scope != ptr.scope
                {
                    return None;
                }
                (source, true)
            }
            ExprKind::Call { callee, args } if args.is_empty() && arg.shape == Shape::Call => {
                let id = self.plain_result_call(expr)?;
                let getter = p.decl(id);
                let TypeNode::Reference(inner, Binding::Lvalue) = p.node(getter.ty?) else { return None };
                if !self.types.signature(self.single_function(callee)?).params.is_empty()
                    || !getter.params.is_empty()
                    || !self.checked_call(callee)
                    || !self.fixed_default_function(id)
                    || getter.flags != Flags::default()
                    || getter.at >= self.start(callee)
                    || self.name_count(getter.name) != 2
                    || !self.written_scalar(inner, Number::Int32, true)
                {
                    return None;
                }
                let (storage, _) = self.returned_storage(getter)?;
                let source = p.decl(storage);
                let count = self.name_count(source.name);
                if count != 2 && count != 2 + self.unused_accessors(storage) {
                    return None;
                }
                (source, false)
            }
            _ => return None,
        };
        let Init::Value(init) = decl.init else { return None };
        let ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) = p.expr_kind(init) else {
            return None;
        };
        (self.written_scalar(decl.ty?, Number::Int32, local) && n > 0 && i32::try_from(n).is_ok())
            .then_some(Value { expr: Some(init), ..Value::temporary(QTy::INT32, Shape::Literal) })
    }

    fn integer_destination(&self, to: QTy, parameter: &Decl) -> Option<()> {
        let p = &self.program;
        match (p.node(parameter.ty?), self.types.kind(to.id)) {
            (TypeNode::Pointer(inner), TyKind::Pointer(of)) => {
                let fixed = match self.types.kind(of.id) {
                    TyKind::Number(Number::Int32) => self.written_scalar(inner, Number::Int32, of.constant),
                    TyKind::Number(Number::Char) => of.constant && self.written_scalar(inner, Number::Char, true),
                    TyKind::Void => {
                        let TypeNode::Const(node) = p.node(inner) else { return None };
                        let TypeNode::Named { path, .. } = p.node(node) else { return None };
                        of.constant && matches!(p.path(path), [part] if part.name == Symbol::VOID)
                    }
                    TyKind::Class(Owner::Script(id), args) => {
                        let TypeNode::Named { path, .. } = p.node(inner) else { return None };
                        let [part] = p.path(path) else { return None };
                        let class = p.decl(id);
                        !of.constant
                            && part.name == class.name
                            && part.args.is_none()
                            && !path.global
                            && class.scope == Program::FILE
                            && class.at < part.at
                            && class.templates.is_empty()
                            && class.inner.is_some()
                            && p.scope_of(Program::FILE).named(part.name).eq([id])
                            && self.types.args(args).is_empty()
                    }
                    _ => false,
                };
                fixed.then_some(())
            }
            (TypeNode::Named { path, .. }, _) if self.is_of(to, "std::string_view") => {
                let [space, part] = p.path(path) else { return None };
                (space.name == Symbol::STD && p.tokens.names.text(part.name) == "string_view").then_some(())
            }
            (TypeNode::Reference(inner, Binding::Lvalue), TyKind::Reference(of, Binding::Lvalue))
                if of.constant && self.is_of(of, "std::string") =>
            {
                let TypeNode::Const(node) = p.node(inner) else { return None };
                let TypeNode::Named { path, .. } = p.node(node) else { return None };
                matches!(p.path(path), [space, name] if space.name == Symbol::STD && name.name == Symbol::STRING)
                    .then_some(())
            }
            _ => None,
        }
    }

    pub(in crate::model::typer) fn closed_integer_argument(
        &mut self,
        callee: ExprId,
        id: DeclId,
        arg: &Value,
        to: QTy,
    ) -> Option<()> {
        let p = &self.program;
        if arg.ty != QTy::INT32.with_const(true)
            || arg.place != Place::Object
            || !matches!(arg.shape, Shape::Pointee | Shape::Call)
            || !self.context.in_body_prefix
            || self.asked != 0
            || self.instances.element.is_some()
            || !p.stuck.is_empty()
            || !self.fixed_default_function(id)
        {
            return None;
        }
        let f = p.decl(id);
        let caller = p.decl(self.context.function?);
        let param = p.decl(p.list(f.params).next()?);
        if f.at >= self.start(callee)
            || f.params.len() != 1
            || f.flags != Flags::default()
            || param.init != Init::None
            || param.flags != Flags::default()
            || caller.constraint.is_some()
        {
            return None;
        }
        self.integer_destination(to, param)?;
        let call = match self.direct_statement(caller.body?, self.start(callee))? {
            StmtKind::Return(Some(expr)) | StmtKind::Expr(expr) => expr,
            StmtKind::Local(locals) => {
                let Init::Value(expr) = self.single_field_local(locals)?.init else { return None };
                expr
            }
            _ => return None,
        };
        let ExprKind::Call { callee: called, args } = p.expr_kind(call) else { return None };
        if callee != called || args.len() != 1 || p.list::<ExprId>(args).next() != arg.expr {
            return None;
        }
        let literal = self.positive_source(arg)?;
        self.argument_sequence(&literal, to, How::Argument).is_no().then_some(())
    }
}

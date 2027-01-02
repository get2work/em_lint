use super::{
    Call, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Kind, LibraryName, Literal, Live, Number, Op, Overloads,
    Parts, Place, Problem, QTy, Several, Shape, Start, StmtKind, Symbol, TyKind, TypeNode, Typer, Value,
};
use crate::model::syntax::List;

static TUPLE_BINDING: Kind = Kind {
    rule: "call-type",
    text: "`std::format` cannot deduce the type of `{name}` from this tuple binding; use square brackets for the tuple",
    live: &[Live::Always],
    silent: None,
};

static RESULT_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text: "`{name2}` cannot take this argument from a multiple-result binding of `{name}`; copy the value to a typed variable first",
    live: &[Live::Always],
    silent: None,
};

struct Component {
    binding: DeclId,
    source: ExprId,
    ty: QTy,
    first: u32,
    tuple: bool,
}

impl Typer {
    fn binding_source(&self, name: ExprId) -> Option<(DeclId, List, ExprId)> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(name) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(binding) = p.found(name, &self.library) else { return None };
        let decl = p.decl(binding);
        if path.global
            || part.args.is_some()
            || decl.kind != DeclKind::Binding
            || decl.live != Live::Always
            || decl.at >= part.at
            || decl.flags != Flags::default()
            || p.node(decl.ty?) != TypeNode::Auto
            || !p.scope_of(decl.scope).named(decl.name).eq([binding])
            || self.is_named_outside(decl.name)
        {
            return None;
        }
        let body = p.decl(self.context.function?).body?;
        let StmtKind::Bindings { locals, value: source } = self.direct_statement(body, decl.at)? else { return None };
        Some((binding, locals, source))
    }

    fn result_component(&self, name: ExprId) -> Option<Component> {
        let p = &self.program;
        let (binding, locals, source) = self.binding_source(name)?;
        let first = p.decl(p.list(locals).next()?).at;
        let open = p.tokens.at_offset(first).checked_sub(1)?;
        if !p.tokens.is(open, Op::OpenParen) || !p.tokens.is(p.tokens.partner(open)? + 1, Op::Assign) {
            return None;
        }
        let ExprKind::Call { callee, args } = p.expr_kind(source) else { return None };
        let (tuple, ty) = if let Some(&(Several::Other | Several::InNamespace, ty)) = self.typeless.get(&binding) {
            let TyKind::Functions(set) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
            let visible = self.types.set(set);
            let [only] = visible.list[..] else { return None };
            let id = only.decl?;
            let d = p.decl(id);
            if !visible.complete
                || !args.is_empty()
                || !d.params.is_empty()
                || d.body.is_none()
                || d.at >= first
                || !d.templates.is_empty()
                || d.constraint.is_some()
                || d.arguments.is_some()
                || d.live != Live::Always
                || d.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::VARIADIC))
                || !p.scope_of(d.scope).named(d.name).eq([id])
                || p.results.get(&d.ty?)?.len() != locals.len()
                || self.is_open(ty)
            {
                return None;
            }
            (false, ty)
        } else {
            let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
            let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
            if self.library.function_name(k) != "std::make_tuple"
                || !self.checked_call(callee)
                || p.path(path).len() != 2
                || args.len() != locals.len()
                || !p.list(args).all(|item| matches!(p.expr_kind(item), ExprKind::Literal(Literal::Number(_, Some(_)))))
            {
                return None;
            }
            let index = p.list::<DeclId>(locals).position(|one| one == binding)?;
            let ExprKind::Literal(Literal::Number(number, _)) = p.expr_kind(p.list(args).nth(index)?) else {
                return None;
            };
            (true, QTy::number(number))
        };
        Some(Component { binding, source, ty, first, tuple })
    }

    fn conditional_component(&self, expr: ExprId) -> Option<Symbol> {
        let p = &self.program;
        let ExprKind::Conditional { test, yes, no } = p.expr_kind(expr) else { return None };
        let ExprKind::Binary { op: Op::Greater | Op::Less | Op::GreaterEqual | Op::LessEqual, left, right } =
            p.expr_kind(test)
        else {
            return None;
        };
        let a = self.result_component(yes)?;
        let b = self.result_component(no)?;
        if a.tuple
            || b.tuple
            || a.binding == b.binding
            || a.source != b.source
            || a.ty != b.ty
            || self.number_of(a.ty) != Some(Number::Float64)
            || !matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Float64, Some(_))))
            || p.found(left, &self.library) != Found::Decl(a.binding)
        {
            return None;
        }
        Some(p.decl(a.binding).name)
    }

    pub(super) fn component_argument(
        &mut self,
        callee: ExprId,
        function: &str,
        set: &Overloads,
        call: Call,
    ) -> Option<(u32, Problem)> {
        if self.asked != 0
            || self.instances.element.is_some()
            || self.instances.querying
            || !self.context.in_body_prefix
            || self.context.after_exit
            || !call.explicit.is_empty()
            || !call.args.iter().any(|arg| arg.ty.is_unknown())
        {
            return None;
        }
        let p = &self.program;
        let ExprKind::Name { scope, .. } = p.expr_kind(callee) else { return None };
        let part = self.called_part(callee)?;
        let direct = |expr| matches!(p.expr_kind(expr), ExprKind::Call { callee: target, .. } if target == callee);
        let stmt = self.forwarding_statement(callee, scope)?;
        let (at, name, kind) = match (function, call.args, stmt) {
            ("std::make_pair", [arg, other], StmtKind::Local(locals))
                if set.complete && set.list.len() == 1 && locals.len() == 1 =>
            {
                let local = p.decl(p.list(locals).next()?);
                let Start::Value(init) = local.init else { return None };
                if !direct(init)
                    || p.node(local.ty?) != TypeNode::Auto
                    || !self.integer_literal(other.expr?)
                    || arg.place != Place::Object
                {
                    return None;
                }
                let component = self.result_component(arg.expr?)?;
                let name = p.decl(component.binding).name;
                if component.tuple || !(component.ty == QTy::INT64 || self.is_of(component.ty, "std::string")) {
                    return None;
                }
                self.rejected_enumerator(component.binding, &Value::object(component.ty, Shape::Name))?;
                (self.start(arg.expr?), name, &RESULT_ARGUMENT)
            }
            ("std::format", [fmt, args @ ..], StmtKind::Expr(root)) if !args.is_empty() => {
                if !matches!(p.expr_kind(fmt.expr?), ExprKind::Literal(Literal::Text { wide: false, .. })) {
                    return None;
                }
                if !direct(root) {
                    let ExprKind::Call { callee: outer, args: inner } = p.expr_kind(root) else { return None };
                    if inner.len() != 1
                        || !direct(p.list(inner).next()?)
                        || !matches!(p.found(outer, &self.library), Found::Library(LibraryName::Function(_)))
                    {
                        return None;
                    }
                }
                let expr = args[0].expr?;
                if let Some(name) = self.conditional_component(expr).filter(|_| args.len() == 1) {
                    (self.start(expr), name, &RESULT_ARGUMENT)
                } else {
                    let first = self.result_component(expr)?;
                    if !first.tuple
                        || !args.iter().skip(1).all(|arg| {
                            arg.expr
                                .and_then(|e| self.binding_source(e))
                                .is_some_and(|(_, _, source)| source == first.source)
                        })
                    {
                        return None;
                    }
                    (first.first, p.decl(first.binding).name, &TUPLE_BINDING)
                }
            }
            _ => return None,
        };
        let parts = Parts { names: [name, part.name], ..Parts::default() };
        Some((at, Problem::Other { kind, parts }))
    }
}

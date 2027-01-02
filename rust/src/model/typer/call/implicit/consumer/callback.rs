mod algorithm;

use super::{
    Binding, Candidate, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Kind, LibraryName, Live, Op, Overloads,
    Parts, Problem, QTy, Start, StmtKind, Symbol, TyKind, TypeNode, Typer, Value,
};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::syntax::{Constant, List, Literal, StmtId, TypeNodeId};
use crate::model::types::Number;

static TUPLE_INPUT: Kind = Kind {
    rule: "convert",
    text: "the template calls this lambda with a tuple, but `{name}` loses its tuple arguments; use a type alias",
    live: &[Live::Always],
    silent: None,
};
static TUPLE_PROJECTION: Kind = Kind {
    rule: "call-type",
    text: "`std::get` cannot resolve `{name}` in this callback; give the parameter a named tuple type",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    fn single_statement(&self, id: StmtId) -> Option<StmtKind> {
        let p = &self.program;
        let StmtKind::Block(body) = p.stmt_kind(id) else { return None };
        (body.len() == 1).then_some(p.stmt_kind(p.list(body).next()?))
    }

    fn tuple_vector(&self, id: DeclId, ty: QTy) -> Option<()> {
        let p = &self.program;
        let v = p.decl(id);
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
        let [element] = self.types.args(args)[..] else { return None };
        let TyKind::Class(_, slots) = self.types.kind(element.id) else { return None };
        let TypeNode::Named { path, .. } = p.node(v.ty?) else { return None };
        let [space, vector] = p.path(path) else { return None };
        let items = vector.args?;
        let tuple = p.list(items).next()?;
        (v.kind == DeclKind::Variable
            && v.live == Live::Always
            && v.flags == Flags::default()
            && self.is_vector(ty)
            && self.is_of(element, "std::tuple")
            && self.types.args(slots)[..] == [QTy::INT32, QTy::INT32]
            && space.name == Symbol::STD
            && items.len() == 1
            && self.tuple_parameter(tuple).is_some())
        .then_some(())
    }

    fn tuple_parameter(&self, node: TypeNodeId) -> Option<Symbol> {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let [space, tuple] = p.path(path) else { return None };
        let args = tuple.args?;
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
        (!path.global
            && space.name == Symbol::STD
            && space.args.is_none()
            && self.library.type_name(k) == "std::tuple"
            && args.len() == 2
            && p.list(args).all(|ty| {
                let TypeNode::Named { path, .. } = p.node(ty) else { return false };
                matches!(p.path(path), [part] if part.name == Symbol::INT32 && part.args.is_none())
            }))
        .then_some(tuple.name)
    }

    fn standard_operand(&self, expr: ExprId, target: &str) -> Option<(List, Option<List>)> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [space, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        (!path.global
            && space.name == Symbol::STD
            && space.args.is_none()
            && self.library.function_name(k) == target
            && !p.reaches(scope, |id| {
                let here = p.scope_of(id);
                here.unsure
                    || here.named(Symbol::STD).next().is_some()
                    || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            }))
        .then_some((args, part.args))
    }

    fn tuple_get(&self, expr: ExprId, param: DeclId) -> Option<()> {
        let (args, Some(types)) = self.standard_operand(expr, "std::get")? else { return None };
        let p = &self.program;
        let TypeNode::Value(index) = p.node(p.list(types).next()?) else { return None };
        (types.len() == 1
            && args.len() == 1
            && matches!(p.expr_kind(index), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(0 | 1)))))
            && p.found(p.list(args).next()?, &self.library) == Found::Decl(param))
        .then_some(())
    }

    fn invoked_argument(&self, f: DeclId, args: &[Value]) -> Option<ExprId> {
        let p = &self.program;
        let function = p.decl(f);
        let callback = p.list::<DeclId>(function.params).last()?;
        let stmt = self.single_statement(function.body?)?;
        let (call, element) = match (args, stmt) {
            ([_], StmtKind::Expr(call)) => (call, None),
            ([vector, _], StmtKind::Each { range, bindings: false, locals, body }) if locals.len() == 1 => {
                let Found::Decl(id) = p.found(vector.expr?, &self.library) else { return None };
                self.tuple_vector(id, vector.ty)?;
                let source = p.list(function.params).next()?;
                let local = p.list(locals).next()?;
                let TypeNode::Reference(ty, Binding::Lvalue) = p.node(p.decl(local).ty?) else { return None };
                if p.found(range, &self.library) != Found::Decl(source) || p.node(ty) != TypeNode::Auto {
                    return None;
                }
                let StmtKind::Expr(call) = p.stmt_kind(body) else { return None };
                (call, Some(local))
            }
            _ => return None,
        };
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        if !self.is_open_name(callee) || args.len() != 1 || p.found(callee, &self.library) != Found::Decl(callback) {
            return None;
        }
        let arg = p.list(args).next()?;
        if let Some(local) = element {
            if p.found(arg, &self.library) != Found::Decl(local) {
                return None;
            }
        }
        Some(arg)
    }

    fn callback_source(&self, callee: ExprId, callback: &Value) -> Option<DeclId> {
        let TyKind::Closure(id) = self.types.kind(callback.ty.id) else { return None };
        let source = callback.expr?;
        let p = &self.program;
        let ExprKind::Name { scope, .. } = p.expr_kind(callee) else { return None };
        let lambda = p.decl(id);
        if lambda.scope != scope
            || !lambda.templates.is_empty()
            || !lambda.inits.is_empty()
            || lambda.constraint.is_some()
            || lambda.flags.has(Flags::VARIADIC)
            || p.node(lambda.ty?) != TypeNode::Auto
            || p.scope_of(lambda.inner?).unsure
            || p.expr_kind(self.consumed_expression(source)?) != ExprKind::Lambda(id)
        {
            return None;
        }
        Some(id)
    }

    pub(super) fn tuple_callback(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        args: &[Value],
        picked: Candidate,
        selected: Option<DeclId>,
    ) -> Option<(u32, Problem)> {
        let callback = args.last()?;
        let id = self.callback_source(callee, callback)?;
        let source = callback.expr?;
        let p = &self.program;
        let lambda = *p.decl(id);
        let sig = self.types.signature(picked.signature);
        if picked.templates != 0
            || picked.on_object
            || sig.variadic
            || sig.result.is_unknown()
            || sig.required as usize != args.len()
            || sig.params.len() != args.len()
            || sig.params.last() != Some(&callback.ty)
        {
            return None;
        }
        let direct = p.expr_kind(source) == ExprKind::Lambda(id);
        let arity = if let Some(lib @ LibraryName::Function(k)) = picked.library {
            let [first, last, _] = args else { return None };
            if first.ty != last.ty
                || p.found(callee, &self.library) != Found::Library(lib)
                || !set.list.iter().all(|c| c.library == Some(lib))
                || !sig.params.iter().copied().eq(args.iter().map(|v| v.ty))
            {
                return None;
            }
            let owner = self.vector_range(first, last)?;
            self.tuple_vector(owner, self.vector_endpoint(first, Symbol::BEGIN)?.ty)?;
            match self.library.function_name(k) {
                "std::sort" => 2,
                "std::count_if" => 1,
                _ => return None,
            }
        } else {
            let [one] = set.list[..] else { return None };
            let f = selected?;
            if !direct
                || picked.decl != Some(f)
                || sig.result != QTy::VOID
                || args.len() != usize::from(one.templates)
                || !(1..=2).contains(&args.len())
                || self.checked_template(callee, &one, args.len())? != f
            {
                return None;
            }
            let bound = self.deduced_arguments(&one, &[], args).yes()?;
            if bound.iter().copied().ne(args.iter().map(|arg| arg.ty)) {
                return None;
            }
            let instance = self.types.arguments(&bound);
            if !self.callback_demanded(f, instance) {
                return None;
            }
            let arg = self.invoked_argument(f, args)?;
            if args.len() == 1 {
                if matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(Number::Int32, Some(_)))) {
                    let issue = self.formatted_invocation(f, id, source)?;
                    return Some(self.statement_issue(issue, self.start(callee)));
                }
                let (items, None) = self.standard_operand(arg, "std::make_tuple")? else { return None };
                if items.len() != 2
                    || !self.program.list(items).all(|e| {
                        matches!(self.program.expr_kind(e), ExprKind::Literal(Literal::Number(Number::Int32, Some(_))))
                    })
                {
                    return None;
                }
            }
            1
        };
        let p = &self.program;
        if lambda.params.len() != arity {
            return None;
        }
        let first = p.list(lambda.params).next()?;
        let parameter = p.decl(first);
        let parts = Parts { names: [parameter.name; 2], ..Parts::default() };
        let mut kind = &TUPLE_PROJECTION;
        for id in p.list(lambda.params) {
            let param = p.decl(id);
            let node = param.ty?;
            if param.flags.has(Flags::PACK) || param.init != Start::None || param.name == Symbol::NONE {
                return None;
            }
            let ty = match p.node(node) {
                TypeNode::Reference(inner, Binding::Lvalue) => {
                    let TypeNode::Const(ty) = p.node(inner) else { return None };
                    ty
                }
                _ if selected.is_some() && args.len() == 1 => node,
                _ => return None,
            };
            if p.node(ty) == TypeNode::Auto && !p.constrained.contains_key(&ty) && node != ty {
                continue;
            }
            let tuple = self.tuple_parameter(ty)?;
            if selected.is_none() || self.name_count(tuple) != args.len() {
                return None;
            }
            kind = &TUPLE_INPUT;
        }
        if *kind == TUPLE_PROJECTION {
            if lambda.live != Live::WhenInstantiated {
                return None;
            }
            let StmtKind::Return(Some(value)) = self.single_statement(lambda.body?)? else { return None };
            match (arity, p.expr_kind(value)) {
                (2, ExprKind::Binary { op: Op::Less, left, right }) => {
                    self.tuple_get(left, first)?;
                    self.tuple_get(right, p.list(lambda.params).last()?)?;
                }
                (1, ExprKind::Binary { op: Op::Equal, left, right }) if self.integer_literal(right) => {
                    self.tuple_get(left, first)?;
                }
                (1, _) if selected.is_some() => self.tuple_get(value, first)?,
                _ => return None,
            }
        }
        Some((self.start(source), Problem::Other { kind, parts }))
    }
}

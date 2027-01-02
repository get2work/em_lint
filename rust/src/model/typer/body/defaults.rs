use super::{
    Binding, Call, Callee, Choice, Constant, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, How, Init, Kind,
    LibraryName, Literal, Live, Number, Op, Owner, Parts, Problem, Program, QTy, Report, ScopeKind, StmtKind, Symbol,
    TyKind, TypeNode, Typer, Value,
};
use crate::base::{LocalCheck, Obligation};
use crate::model::typer::bases::Lookup;
use crate::model::typer::call::UNKNOWN_FUNCTION;

static MISSING_VALUE: Kind = Kind {
    rule: "undeclared",
    text: "`{name}` is not declared in this default argument",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn local_reference_default(&self, param: DeclId, expr: ExprId, to: QTy, report: &mut Report) {
        let p = &self.program;
        let (of, Some(Binding::Lvalue)) = self.types.referred(to) else { return };
        if report.problem != (Problem::BindTemporary { to })
            || report.in_instance
            || report.at != self.start(expr)
            || of.constant
            || self.number_of(of).is_none()
            || !self.default_integer(expr)
            || p.extent != Extent::Whole
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
        {
            return;
        }
        let Some(id) = self.context.function else { return };
        let method = p.decl(id);
        let Some(class) = self.context.class else { return };
        let local = p.decl(class);
        let block = p.scope_of(local.scope);
        let Some(outer) = block.parent.map(|s| p.scope_of(s)) else { return };
        let Some(function) = outer.owner.map(|id| p.decl(id)) else { return };
        let open = p.tokens.at_offset(local.at) + 1;
        if method.kind == DeclKind::Function
            && method.body.is_some()
            && method.templates.is_empty()
            && method.live == Live::Always
            && method.constraint.is_none()
            && method.inner == Some(p.decl(param).scope)
            && local.inner == Some(method.scope)
            && p.scope_of(method.scope).named(method.name).eq([id])
            && local.templates.is_empty()
            && local.live == Live::Always
            && local.arguments.is_none()
            && p.tokens.is(open, Op::OpenBrace)
            && block.kind == ScopeKind::Block
            && outer.kind == ScopeKind::Function
            && function.scope == Program::FILE
            && function.kind == DeclKind::Function
            && function.templates.is_empty()
            && function.arguments.is_none()
            && function.live == Live::Always
            && self.clear_lookup(method.scope)
        {
            report.local = Some(LocalCheck::Syntax {
                part: Obligation::DefaultReference,
                owner: p.tokens.get(open).at,
                target: method.at,
                at: report.at,
            });
        }
    }

    fn default_integer(&self, expr: ExprId) -> bool {
        let p = &self.program;
        let span = p.expr_span(expr);
        matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
            && p.tokens
                .source
                .get(span.start as usize..span.end as usize)
                .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    }

    fn default_function(&self, callee: ExprId) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        self.single_function(callee)?;
        let TyKind::Functions(set) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let id = self.types.set(set).list.first()?.decl?;
        let decl = p.decl(id);
        (!path.global
            && part.args.is_none()
            && part.name == decl.name
            && decl.at < part.at
            && self.clear_lookup(scope)
            && self.fixed_default_function(id)
            && p.tokens.name(p.tokens.at_offset(decl.at)) == Some(part.name)
            && p.found(callee, &self.library) == Found::Functions(vec![id]))
        .then_some(id)
    }

    pub(super) fn check_omission(&mut self, stmt: StmtKind) {
        let (StmtKind::Expr(call) | StmtKind::Return(Some(call))) = stmt else { return };
        let ExprKind::Call { callee, args } = self.program.expr_kind(call) else { return };
        if self.context.behind_return
            || self.context.after_exit
            || self.asked != 0
            || self.instances.querying
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
        {
            return;
        }
        let Some(sig) = self.single_function(callee) else { return };
        let signature = self.types.signature(sig);
        if signature.params.len() != args.len() + 1
            || usize::from(signature.required) > args.len()
            || signature.params.iter().any(|&to| self.number_of(to).is_none())
            || !self.checked_call(callee)
        {
            return;
        }
        let Some(id) = self.default_function(callee) else { return };
        let function = *self.program.decl(id);
        if function.params.len() != signature.params.len() {
            return;
        }
        let Some(param) = self.program.list(function.params).nth(args.len()) else { return };
        let Init::Value(value) = self.program.decl(param).init else { return };
        let mut supplied = Vec::new();
        for (arg, &to) in self.program.list::<ExprId>(args).zip(&signature.params[..]) {
            let Some(from) = self.values[arg.0 as usize] else { return };
            if !self.default_integer(arg) || from.ty != to {
                return;
            }
            supplied.push(from);
        }
        let previous = self.unsatisfied;
        let problem =
            if self.selected_function(callee, &supplied) == Some(id) { self.omitted_problem(value) } else { None };
        self.unsatisfied = previous;
        let Some((at, problem, operands)) = problem else { return };
        let target = self.start(callee);
        let before = self.reports.len();
        if self.report(at, problem, &operands) {
            self.reports[before].local =
                Some(LocalCheck::Syntax { part: Obligation::DefaultUse, owner: function.at, target, at });
        }
    }

    fn default_number(&self, expr: ExprId) -> Option<Value> {
        let p = &self.program;
        let value = self.values[expr.0 as usize]?;
        self.number_of(value.ty)?;
        if self.default_integer(expr) {
            return Some(value);
        }
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        (!path.global
            && part.args.is_none()
            && self.clear_lookup(scope)
            && decl.scope == Program::FILE
            && decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && decl.at < part.at
            && p.scope_of(Program::FILE).named(part.name).eq([id])
            && decl.flags == Flags::default())
        .then_some(value)
    }

    fn missing_default_name(&self, expr: ExprId, called: bool) -> Option<Problem> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let name = part.name;
        let text = p.tokens.names.text(name);
        let kind = if called {
            let args = part.args?;
            let TypeNode::Value(n) = p.node(p.list(args).next()?) else { return None };
            if args.len() != 1 || !self.default_integer(n) {
                return None;
            }
            &UNKNOWN_FUNCTION
        } else if part.args.is_none() {
            &MISSING_VALUE
        } else {
            return None;
        };
        if path.global
            || !self.clear_lookup(scope)
            || !text.starts_with(|c: char| c.is_ascii_lowercase())
            || p.found(expr, &self.library) != Found::Nothing
            || p.find(&[name], false, scope, u32::MAX, &self.library) != Found::Nothing
            || !self.absent_identifier(name)
        {
            return None;
        }
        Some(Problem::Other { kind, parts: Parts { names: [name, Symbol::NONE], ..Parts::default() } })
    }

    #[cfg(all(feature = "names", feature = "decl"))]
    fn omitted_limit(&mut self, callee: ExprId) -> Option<(u32, Problem, Vec<Value>)> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let &[root, owner, item] = p.path(path) else { return None };
        let params = owner.args.filter(|params| params.len() == 1)?;
        let TypeNode::Named { path: arg, .. } = p.node(p.list(params).next()?) else { return None };
        let [part] = p.path(arg) else { return None };
        Number::named(p.tokens.names.text(part.name))?;
        let Found::Library(LibraryName::Type(k)) =
            p.find(&[root.name, owner.name], false, scope, owner.at, &self.library)
        else {
            return None;
        };
        if path.global
            || root.name != Symbol::STD
            || root.args.is_some()
            || item.args.is_some()
            || arg.global
            || part.args.is_some()
            || !part.name.is_reserved()
            || !self.clear_lookup(scope)
            || self.decls_named(Symbol::STD).next().is_some()
            || self.library.type_name(k) != "std::numeric_limits"
            || p.find(&[root.name], false, scope, root.at, &self.library)
                != self.library.find("std").map(Found::Library)?
        {
            return None;
        }
        let (at, problem) = self.limit_problem(path, true)?;
        Some((at, problem, vec![]))
    }

    fn omitted_receiver(&self, member: ExprId) -> Option<(u32, Problem, Vec<Value>)> {
        let p = &self.program;
        let ExprKind::Member { base, arrow: false, .. } = p.expr_kind(member) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(base) else { return None };
        let &[part] = p.path(path) else { return None };
        let text = p.tokens.names.text(part.name);
        if path.global
            || part.args.is_some()
            || part.name.is_reserved()
            || !crate::api::is_key_name(text)
            || crate::api::is_global_name(text)
            || !matches!(self.library.find(&format!("vk::{text}")), Some(LibraryName::Enumerator(..)))
            || self.decls_named(part.name).next().is_none()
            || self.is_named_outside(part.name)
            || !self.clear_lookup(scope)
            || p.found(base, &self.library) != Found::Nothing
            || p.find(&[part.name], false, scope, u32::MAX, &self.library) != Found::Nothing
        {
            return None;
        }
        let parts = Parts { names: [part.name; 2], ..Parts::default() };
        Some((part.at, Problem::Other { kind: &MISSING_VALUE, parts }, vec![]))
    }

    fn omitted_problem(&mut self, value: ExprId) -> Option<(u32, Problem, Vec<Value>)> {
        let p = &self.program;
        let text = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }));
        let read = match p.expr_kind(value) {
            ExprKind::Binary { op: Op::Comma, left, right } if self.default_integer(right) => left,
            ExprKind::Binary { op: Op::Star, left, right } if self.default_number(left).is_some() => right,
            ExprKind::Binary { op: Op::Equal, left, right } if text(right) => {
                let number = self.default_number(left)?;
                let pointer = self.values[right.0 as usize]?;
                if number.shape != super::Shape::Name || !self.operator(Op::Equal, &number, Some(&pointer)).is_no() {
                    return None;
                }
                let problem = Problem::Comparison { pointer: pointer.ty, number: number.ty };
                return Some((self.start(left), problem, vec![pointer, number]));
            }
            ExprKind::Conditional { test, yes, no }
                if matches!(p.expr_kind(test), ExprKind::Literal(Literal::Number(Number::Bool, Some(_)))) =>
            {
                if self.default_integer(yes) {
                    return Some((self.start(no), self.missing_default_name(no, false)?, vec![]));
                }
                let ExprKind::Call { callee, args } = p.expr_kind(yes) else { return None };
                let id = self.default_function(callee)?;
                let a = self.values[yes.0 as usize]?;
                let b = self.default_number(no)?;
                if !args.is_empty() || !p.decl(id).params.is_empty() || a.ty != QTy::VOID || !self.default_integer(no) {
                    return None;
                }
                return Some((self.start(yes), Problem::Arms { yes: a.ty, no: b.ty }, vec![a, b]));
            }
            _ => value,
        };
        if let ExprKind::Unary { op: Op::Star, value: operand, postfix: false } = p.expr_kind(read) {
            let number = self.default_number(operand)?;
            return self.operator(Op::Star, &number, None).is_no().then_some((
                self.start(read),
                Problem::Dereference { ty: number.ty },
                vec![number],
            ));
        }
        let ExprKind::Call { callee, args } = p.expr_kind(read) else { return None };
        if self.name_count(Symbol::IMPORT) == 0 {
            #[cfg(all(feature = "names", feature = "decl"))]
            if args.is_empty() && read == value {
                return self.omitted_limit(callee);
            }
            if read != value {
                if let Some(missing) = self.omitted_receiver(callee) {
                    return Some(missing);
                }
                if let Found::Library(LibraryName::Function(_)) = p.found(callee, &self.library) {
                    if let Some(missing) = p.list(args).find_map(|arg| self.omitted_receiver(arg)) {
                        return Some(missing);
                    }
                }
            }
        }
        let arg = p.list(args).next().filter(|_| args.len() == 1)?;
        if read != value && self.default_integer(arg) {
            return Some((self.start(callee), self.missing_default_name(callee, true)?, vec![]));
        }
        let id = self.default_function(callee)?;
        let signature = self.types.signature(self.single_function(callee)?);
        let [to] = signature.params[..] else { return None };
        self.number_of(to)?;
        if text(arg) {
            let from = self.values[arg.0 as usize]?;
            let called = self.values[callee.0 as usize]?;
            let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
            let set = self.types.set(set).clone();
            let call = Call { object: None, explicit: &[], args: &[from], how: How::Argument };
            let choice = self.rank_call(&set, call, None).0;
            let Choice::Argument { candidate, index: 0, .. } = choice else { return None };
            if candidate.decl != Some(id) {
                return None;
            }
            let problem = self.choice_problem(&choice, Callee::Script(id), Symbol::NONE, call)?;
            return Some((self.start(arg), problem, vec![from, called]));
        }
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(arg) else { return None };
        let &[part] = p.path(path) else { return None };
        let ExprKind::Construct { ty, args, braces: false } = p.expr_kind(base) else { return None };
        let TypeNode::Named { path: class, scope } = p.node(ty) else { return None };
        let object = self.values[base.0 as usize]?;
        let TyKind::Class(Owner::Script(owner), _) = self.types.kind(object.ty.id) else { return None };
        let decl = p.decl(owner);
        if !args.is_empty()
            || part.args.is_some()
            || part.name.is_reserved()
            || class.global
            || !matches!(p.path(class), [part] if part.args.is_none() && part.name == decl.name)
            || !self.clear_lookup(scope)
            || !self.clear_lookup(decl.inner?)
            || decl.scope != Program::FILE
            || decl.at >= self.start(base)
            || !decl.templates.is_empty()
            || decl.arguments.is_some()
            || !p.bases_of(owner).is_empty()
            || !p.scope_of(Program::FILE).named(decl.name).eq([owner])
            || p.find_path(class, scope, &self.library) != Found::Decl(owner)
            || !matches!(self.lookup(object.ty, part.name), Lookup::Nothing)
        {
            return None;
        }
        Some((part.at, Problem::NoMember { base: object.ty, name: part.name, call: false }, vec![object]))
    }
}

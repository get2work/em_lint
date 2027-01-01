use super::{
    Callee, Candidate, Constant, Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Init, Kind,
    LibraryName, Literal, Live, Number, Op, Owner, Part, Parts, Problem, Program, ScopeKind, StmtKind, Symbol,
    TokenKind, TyKind, TypeNode, Typer, NO_OPERAND_TYPE,
};
use crate::base::LocalCheck;
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::syntax::{CastKind, TypeNodeId};
use crate::model::typer::call::UNKNOWN_FUNCTION;
use crate::model::types::QTy;

static NOEXCEPT_CONSTANT: Kind = Kind {
    rule: "constant",
    text: "`noexcept` needs a constant, but `{name}` is no `constexpr` function",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    fn query_method(&self, method: DeclId) -> Option<DeclId> {
        let p = &self.program;
        let decl = p.decl(method);
        let scope = p.scope_of(decl.scope);
        let id = scope.owner.filter(|_| scope.kind == ScopeKind::Class)?;
        let class = p.decl(id);
        (!scope.unsure
            && scope.opened.is_empty()
            && scope.named(decl.name).eq([method])
            && class.kind == DeclKind::Class
            && class.scope == Program::FILE
            && class.live == Live::Always
            && class.inner == Some(decl.scope)
            && class.templates.is_empty()
            && class.arguments.is_none()
            && class.constraint.is_none()
            && p.bases_of(id).is_empty()
            && p.scope_of(Program::FILE).named(class.name).eq([id]))
        .then_some(id)
    }

    fn query_local(&self, function: DeclId, expr: ExprId, operand: ExprId) -> bool {
        let p = &self.program;
        let caller = p.decl(function);
        let at = self.start(expr);
        if p.extent != Extent::Whole
            || !p.unread.is_empty()
            || !p.stuck.is_empty()
            || caller.live != Live::Always
            || !ordinary(caller)
            || caller.scope != Program::FILE && self.query_method(function).is_none()
            || !p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| ordinary(p.decl(id)))
        {
            return false;
        }
        let Some(StmtKind::Local(list)) = caller.body.and_then(|body| self.direct_statement(body, at)) else {
            return false;
        };
        let Some(id) = p.list(list).next() else { return false };
        let local = p.decl(id);
        let tokens = &p.tokens;
        let k = tokens.at_offset(at);
        list.len() == 1
            && local.kind == DeclKind::Variable
            && local.live == Live::Always
            && !self.inactive_locals.contains(&id)
            && !local.flags.has(Flags::STATIC.with(Flags::EXTERN))
            && local.init == Init::Value(expr)
            && tokens.name(k) == Some(Symbol::NOEXCEPT)
            && tokens.is(k + 1, Op::OpenParen)
            && tokens.get(k + 2).at == self.start(operand)
            && tokens.partner(k + 1).is_some_and(|end| {
                tokens.get(end).end == p.expr_span(expr).end && tokens.get(end - 1).end == p.expr_span(operand).end
            })
    }

    fn mark_formed_query(&mut self, function: DeclId, demand: u32, before: usize) {
        let report = &mut self.reports[before];
        report.local = Some(LocalCheck::Formation { demand, at: report.at });
        if self.program.decl(function).scope != Program::FILE {
            self.instances.query_methods.insert(demand, function);
        }
    }

    pub(in crate::model) fn confirm_query_methods(&mut self) {
        if self.instances.query_methods.is_empty() {
            return;
        }
        for report in &mut self.reports {
            let Some(LocalCheck::Formation { demand, .. }) = report.local else { continue };
            if self.instances.query_methods.get(&demand).is_some_and(|id| !self.instances.selected_methods.contains(id))
            {
                report.local = None;
            }
        }
    }

    fn closed_query_scope(&self, scope: super::ScopeId) -> bool {
        !self.program.reaches(scope, |s| {
            let scope = self.program.scope_of(s);
            scope.unsure
                || scope.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
                || scope.named(Symbol::STD).next().is_some()
        })
    }

    pub(in crate::model::typer) fn check_noexcept_call(&mut self, expr: ExprId, operand: ExprId, before: usize) {
        let Some(function) = self.context.function else { return };
        if self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || !self.context.in_body_prefix
            || self.context.behind_return
            || self.instances.querying
            || self.asked != 0
            || !self.query_local(function, expr, operand)
        {
            return;
        }
        let call = match self.program.expr_kind(operand) {
            ExprKind::Binary { op: Op::Plus, left, right }
                if matches!(self.program.expr_kind(left), ExprKind::Literal(Literal::Number(..))) =>
            {
                right
            }
            ExprKind::Cast { kind: CastKind::Static, value, ty } if self.numeric_cast_target(ty) => value,
            _ => operand,
        };
        let ExprKind::Call { callee, args } = self.program.expr_kind(call) else { return };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let Some(&part) = self.program.path(path).last() else { return };
        let name = part.name;
        if path.global
            || part.args.is_some()
            || self.start(call) != self.start(callee)
            || self.program.may_find_by_argument(name, None)
            || !self.closed_query_scope(scope)
        {
            return;
        }
        let demand = self.start(expr);
        let literals = self.program.list(args).all(|e| matches!(self.program.expr_kind(e), ExprKind::Literal(_)));
        if !literals && matches!(self.program.expr_kind(operand), ExprKind::Cast { .. }) {
            return;
        }
        let found = self.program.found(callee, &self.library);
        let checked = match (&found, self.program.path(path)) {
            (Found::Library(LibraryName::Function(k)), parts) if literals && self.checked_call(callee) => {
                if self.program.scope_of(Program::FILE).named(name).next().is_some() {
                    return;
                }
                match (self.library.function_name(*k), parts) {
                    ("std::max" | "std::min", [_, _]) => {
                        let Some((at, problem)) = self.query_deduction(call, Symbol::NOEXCEPT) else { return };
                        if self.reports.len() == before {
                            self.report(at, problem, &[]);
                        }
                        matches!(&self.reports[before..], [r] if r.at == at && r.problem == problem)
                    }
                    ("print" | "println" | "float_to_str", [_]) | ("std::swap", [_, _]) => {
                        let set = self.library.functions(*k, &mut self.types);
                        let fixed = set.complete
                            && !set.list.is_empty()
                            && set.list.iter().all(|one| {
                                let signature = self.types.signature(one.signature);
                                !signature.variadic
                                    && signature.params.len() == signature.required as usize
                                    && signature.params.len() != args.len()
                            });
                        fixed
                            && matches!(&self.reports[before..], [r] if r.at == part.at && matches!(r.problem,
                            Problem::Count { callee: Callee::Library(LibraryName::Function(id)), given, .. }
                            if id == *k && usize::from(given) == args.len()))
                    }
                    _ => false,
                }
            }
            (Found::Functions(ids), [_]) if ids.len() == 1 => {
                let id = ids[0];
                let &[report] = &self.reports[before..] else { return };
                if !self.query_function(id, part) {
                    return;
                }
                match report.problem {
                    Problem::Count { callee: Callee::Script(only), .. } => {
                        only == id && literals && report.at == part.at
                    }
                    Problem::Argument { callee: Callee::Script(only), index, from, to, .. }
                        if only == id && self.number_of(to).is_some() =>
                    {
                        let Some(arg) = self.program.list(args).nth(index as usize) else { return };
                        report.at == self.start(arg) && self.query_class_input(arg, from)
                    }
                    _ => false,
                }
            }
            (Found::Nothing, [_]) if literals && matches!(self.program.expr_kind(operand), ExprKind::Cast { .. }) => {
                self.missing_query_name(callee).is_some()
                    && matches!(&self.reports[before..], [r] if r.at == part.at
                    && matches!(r.problem, Problem::Other { kind, .. } if *kind == UNKNOWN_FUNCTION))
            }
            _ => false,
        };
        if checked {
            self.mark_formed_query(function, demand, before);
        }
    }

    fn numeric_cast_target(&self, ty: TypeNodeId) -> bool {
        let TypeNode::Named { path, .. } = self.program.node(ty) else { return false };
        matches!(self.program.path(path), [part] if part.args.is_none()
            && Number::named(self.program.tokens.names.text(part.name)).is_some())
    }

    fn query_function(&self, id: DeclId, part: Part) -> bool {
        let decl = self.program.decl(id);
        ordinary(decl)
            && decl.name == part.name
            && decl.scope == Program::FILE
            && decl.at < part.at
            && self.program.scope_of(Program::FILE).named(part.name).eq([id])
            && !self.library.has_function(self.program.tokens.names.text(part.name))
            && !self.program.may_find_by_argument(part.name, None)
    }

    fn query_class_input(&mut self, expr: ExprId, ty: QTy) -> bool {
        let TyKind::Class(Owner::Script(id), _) = self.types.kind(ty.id) else { return false };
        let p = &self.program;
        let decl = p.decl(id);
        if decl.scope != Program::FILE
            || decl.inner.is_none()
            || !decl.templates.is_empty()
            || decl.arguments.is_some()
            || !p.bases_of(id).is_empty()
            || decl.at >= self.start(expr)
        {
            return false;
        }
        let known = match p.expr_kind(expr) {
            ExprKind::Name { .. } => self.query_object(expr).is_some_and(|value| value.ty == ty),
            ExprKind::Call { callee, args } => {
                p.found(callee, &self.library) == Found::Decl(id)
                    && p.list(args).all(|e| matches!(p.expr_kind(e), ExprKind::Literal(Literal::Number(..))))
            }
            ExprKind::Construct { ty, braces: false, .. } => matches!(p.node(ty), TypeNode::Named { path, scope }
                if p.find_path(path, scope, &self.library) == Found::Decl(id)),
            _ => false,
        };
        known && self.has_no_conversions(ty)
    }
}

fn ordinary(decl: &Decl) -> bool {
    decl.kind == DeclKind::Function
        && decl.body.is_some()
        && decl.templates.is_empty()
        && decl.arguments.is_none()
        && decl.constraint.is_none()
        && !decl.flags.has(Flags::VARIADIC.with(Flags::FRIEND).with(Flags::SPECIALIZED))
}

impl Typer {
    pub(in crate::model) fn mark_query_template(&mut self, owner: Option<DeclId>, query: ExprId, before: usize) {
        let Some(owner) = owner else { return };
        let p = &self.program;
        let [report] = &self.reports[before..] else { return };
        let ExprKind::Binary { left, right, .. } = p.expr_kind(query) else { return };
        if report.local.is_some()
            || report.in_instance
            || p.expr_kind(right) != ExprKind::Literal(Literal::Number(Number::Bool, None))
            || !self.query_local(owner, query, left)
            || crate::base::in_span(self.after_exits(), report.at as usize)
        {
            return;
        }
        let ExprKind::Call { callee, args } = p.expr_kind(left) else { return };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return };
        let [part] = p.path(path) else { return };
        let Some(written) = part.args.filter(|list| list.len() == 1) else { return };
        let Some(TypeNode::Value(value)) = p.list(written).next().map(|ty| p.node(ty)) else { return };
        let Found::Functions(ids) = p.found(callee, &self.library) else { return };
        let [id] = ids[..] else { return };
        let decl = p.decl(id);
        let Some(param) = p.list(decl.templates).next().map(|id| p.decl(id)) else { return };
        let literal = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))));
        if !path.global
            && decl.scope == Program::FILE
            && decl.at < part.at
            && decl.body.is_some()
            && decl.templates.len() == 1
            && decl.params.len() == args.len()
            && decl.constraint.is_none()
            && !decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED).with(Flags::VARIADIC))
            && param.kind == DeclKind::ValueParameter
            && !param.flags.has(Flags::PACK)
            && literal(value)
            && self.start(value) == report.at
            && p.list(args).all(literal)
            && p.scope_of(Program::FILE).named(part.name).eq([id])
            && !p.may_find_by_argument(part.name, None)
            && !self.library.has_function(p.tokens.names.text(part.name))
            && self.closed_query_scope(scope)
        {
            self.mark_formed_query(owner, self.start(query), before);
        }
    }

    pub(in crate::model::typer) fn selected_query(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        id: DeclId,
        one: &Candidate,
    ) {
        let p = &self.program;
        let decl = *p.decl(id);
        let tokens = &p.tokens;
        let name = tokens.at_offset(decl.at);
        let spec = name + 3;
        let default = decl.params.len() == 1;
        let specification =
            decl.params.is_empty() && tokens.is(name + 1, Op::OpenParen) && tokens.name(spec) == Some(Symbol::NOEXCEPT);
        if !default && !specification && (!one.on_object || !decl.params.is_empty()) {
            return;
        }
        if !ordinary(&decl)
            || decl.live != Live::Always
            || decl.at >= self.start(callee)
            || one.templates != 0
            || self.instances.querying
            || self.instances.element.is_some()
            || self.context.behind_return
            || self.asked != 0
            || !self.context.in_body_prefix
            || !p.stuck.is_empty()
            || self.returns_several(id)
            || !self
                .context
                .function
                .and_then(|id| p.decl(id).body)
                .is_some_and(|body| self.direct_statement(body, self.start(callee)) == Some(StmtKind::Expr(expr)))
        {
            return;
        }
        match p.expr_kind(callee) {
            ExprKind::Name { path, .. } if self.checked_call(callee) => {
                let &[part] = p.path(path) else { return };
                if !self.query_function(id, part) {
                    return;
                }
            }
            ExprKind::Member { base, path, arrow: false } if !default && one.on_object && self.checked_call(base) => {
                let Some(owner) = self.query_method(id) else { return };
                if !matches!(p.path(path), [part] if part.args.is_none() && part.name == decl.name)
                    || !matches!(self.values[base.0 as usize].map(|v| self.types.kind(v.ty.id)),
                        Some(TyKind::Class(Owner::Script(actual), _)) if actual == owner)
                {
                    return;
                }
                self.instances.selected_methods.insert(id);
                if !specification {
                    return;
                }
            }
            _ => return,
        }
        if default {
            let signature = self.types.signature(one.signature);
            let [to] = signature.params[..] else { return };
            if signature.required != 0 || self.number_of(to).is_none() {
                return;
            }
            let Some(param) = p.list(decl.params).next() else { return };
            let Init::Value(value) = p.decl(param).init else { return };
            let ExprKind::Conditional { test, yes, no } = p.expr_kind(value) else { return };
            let ExprKind::Binary { op: Op::Comma, left, right } = p.expr_kind(test) else { return };
            if ![yes, no].into_iter().all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
                || p.expr_kind(right) != ExprKind::Literal(Literal::Number(Number::Bool, None))
                || tokens.name(tokens.at_offset(self.start(test))) != Some(Symbol::NOEXCEPT)
            {
                return;
            }
            let Some(part) = self.absent_query_call(left, false) else { return };
            let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
            let before = self.reports.len();
            if self.report(part.at, Problem::Other { kind: &UNKNOWN_FUNCTION, parts }, &[]) {
                let demand = self.start(callee);
                self.reports[before].local = Some(LocalCheck::Formation { demand, at: part.at });
            }
            return;
        }
        let problem = match self.instances.specifications.get(&id) {
            Some(&known) => known,
            None => {
                let problem = self.query_specification(&decl, spec);
                self.instances.specifications.insert(id, problem);
                problem
            }
        };
        if let Some(problem) = problem {
            self.report(decl.at, problem, &[]);
        }
    }

    fn query_specification(&mut self, decl: &Decl, spec: u32) -> Option<Problem> {
        let p = &self.program;
        let tokens = &p.tokens;
        if !tokens.is(spec + 1, Op::OpenParen) {
            return None;
        }
        let end = tokens.partner(spec + 1)?;
        let start = spec + 2;
        if end <= start
            || end - start > 16
            || !tokens.is(end + 1, Op::OpenBrace)
            || decl.tokens.is_none_or(|(first, last)| first != end + 2 || tokens.partner(end + 1) != Some(last))
            || !(start..end).all(|k| match tokens.get(k).kind {
                TokenKind::Name(word) => !word.is_reserved() || matches!(word, Symbol::NEW | Symbol::SIZEOF),
                TokenKind::Number | TokenKind::Op(Op::OpenParen | Op::CloseParen | Op::Equal | Op::Scope) => true,
                _ => false,
            })
        {
            return None;
        }
        let mark = p.stuck.len();
        let problem = self.read_more(
            start,
            end,
            decl.scope,
            |parser| Some(parser.expression()),
            |typer, expr| typer.specification_problem(expr),
        );
        self.program.stuck.truncate(mark);
        problem.flatten()
    }

    fn absent_query_input(&self, part: Part) -> bool {
        let name = self.program.tokens.names.text(part.name);
        part.args.is_none()
            && !part.name.is_reserved()
            && !name.starts_with('_')
            && !self.library.is_known_somewhere(name)
            && !self.is_unlisted_call(part.name)
            && !crate::api::is_global_name(name)
            && !crate::api::is_host_enumerator(name)
            && !crate::api::is_key_name(name)
            && Number::named(name).is_none()
            && !self.program.may_find_by_argument(part.name, None)
            && self.decls_named(part.name).next().is_none()
    }

    fn absent_query_call(&self, expr: ExprId, qualified: bool) -> Option<Part> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        if path.global
            || !p.list(args).all(|a| matches!(p.expr_kind(a), ExprKind::Literal(Literal::Number(..))))
            || !self.closed_query_scope(scope)
            || p.found(callee, &self.library) != Found::Nothing
        {
            return None;
        }
        let part = match p.path(path) {
            [part] => part,
            [name, part]
                if qualified
                    && name.args.is_none()
                    && matches!(
                        p.find(&[name.name], false, scope, name.at, &self.library), Found::Decl(id) if p.decl(id).kind == DeclKind::Namespace
                    ) =>
            {
                part
            }
            _ => return None,
        };
        self.absent_query_input(*part).then_some(*part)
    }

    fn specification_problem(&mut self, expr: ExprId) -> Option<Problem> {
        if !self.program.stuck.is_empty() {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
                let &[part] = self.program.path(path) else { return None };
                let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let decl = self.program.decl(id);
                if path.global
                    || part.args.is_some()
                    || !self.query_function(id, part)
                    || decl.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL))
                    || decl.params.len() != 1
                    || self.has_auto(decl.ty?)
                {
                    return None;
                }
                let arg = self.program.list(args).next()?;
                match self.program.expr_kind(arg) {
                    ExprKind::Call { .. } => {
                        self.absent_query_call(arg, true)?;
                    }
                    ExprKind::New { ty, .. } => {
                        self.absent_argument(ty)?;
                    }
                    _ => return None,
                }
                let signature = self.signature(id).yes()?;
                let signature = self.types.signature(signature);
                self.number_of(signature.result)?;
                self.number_of(*signature.params.first()?)?;
                let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
                Some(Problem::Other { kind: &NOEXCEPT_CONSTANT, parts })
            }
            ExprKind::Binary { op: Op::Equal, left, right }
                if self.program.expr_kind(left) == ExprKind::SizeOf
                    && matches!(self.program.expr_kind(right), ExprKind::Literal(Literal::Number(..))) =>
            {
                let p = &self.program;
                let tokens = &p.tokens;
                let k = tokens.at_offset(self.start(left));
                if tokens.name(k) != Some(Symbol::SIZEOF) || tokens.partner(k + 1) != Some(k + 3) {
                    return None;
                }
                let name = tokens.name(k + 2)?;
                let part = Part { name, at: tokens.get(k + 2).at, args: None };
                if !self.absent_query_input(part) {
                    return None;
                }
                let parts = Parts { names: [Symbol::SIZEOF, name], ..Parts::default() };
                Some(Problem::Other { kind: &NO_OPERAND_TYPE, parts })
            }
            _ => None,
        }
    }
}

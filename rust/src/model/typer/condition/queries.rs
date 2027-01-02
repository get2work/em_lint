use super::{
    Call, Callee, Candidate, Choice, Constant, Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Init,
    Kind, LibraryName, Literal, Live, Number, Op, Owner, Part, Parts, Problem, Program, ScopeKind, StmtKind, Symbol,
    TokenKind, TyKind, TypeNode, Typer, NO_OPERAND_TYPE,
};
use crate::base::LocalCheck;
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::syntax::{CastKind, TypeNodeId};
use crate::model::typer::call::UNKNOWN_FUNCTION;
use crate::model::typer::Init as Conversion;
use crate::model::types::{Overloads, QTy};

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

    fn query_initializer(&self, function: DeclId, expr: ExprId) -> bool {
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
        list.len() == 1
            && local.kind == DeclKind::Variable
            && local.live == Live::Always
            && !self.inactive_locals.contains(&id)
            && !local.flags.has(Flags::STATIC.with(Flags::EXTERN))
            && local.init == Init::Value(expr)
    }

    fn query_local(&self, function: DeclId, expr: ExprId, operand: ExprId) -> bool {
        let p = &self.program;
        let tokens = &p.tokens;
        let k = tokens.at_offset(self.start(expr));
        self.query_initializer(function, expr)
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
        if !self.context.after_exit && self.program.decl(function).scope == Program::FILE {
            let formed = match self.program.expr_kind(call) {
                ExprKind::Construct { braces: false, .. }
                    if !matches!(self.program.expr_kind(operand), ExprKind::Cast { .. }) =>
                {
                    self.query_owner(call, before)
                }
                ExprKind::Call { args, .. } if call == operand && args.len() == 1 => self.nested_query(call, before),
                _ => None,
            };
            if formed.is_some() {
                let demand = self.start(expr);
                self.mark_formed_query(function, demand, before);
                self.mark_statement(before, demand);
                return;
            }
        }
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

    pub(super) fn refused_size_operand(&mut self, expr: ExprId, first: u32) -> Option<Symbol> {
        let p = &self.program;
        let operand = self.size_operand(expr, first)?;
        if !self.context.in_body_prefix
            || self.context.after_exit
            || self.instances.querying
            || self.asked != 0
            || !self.query_initializer(self.context.function?, expr)
        {
            return None;
        }
        let (head, args) = match p.expr_kind(operand) {
            ExprKind::Call { callee, args } if self.checked_call(callee) => (callee, args),
            ExprKind::Name { path, scope } => {
                let [owner, member] = p.path(path) else { return None };
                let Found::Decl(id) = p.find(&[owner.name], false, scope, owner.at, &self.library) else { return None };
                let decl = p.decl(id);
                return (!path.global
                    && owner.args.is_none()
                    && p.found(operand, &self.library) == Found::Nothing
                    && decl.kind == DeclKind::Enum
                    && decl.flags.has(Flags::SCOPED)
                    && decl.scope == Program::FILE
                    && decl.at < owner.at
                    && p.scope_of(Program::FILE).named(owner.name).eq([id])
                    && !p.scope_of(decl.inner?).unsure
                    && self.absent_query_input(*member))
                .then_some(member.name);
            }
            _ => return None,
        };
        let ExprKind::Name { path, .. } = p.expr_kind(head) else { return None };
        let part = *p.path(path).last()?;
        if self.start(head) != self.start(operand) || p.may_find_by_argument(part.name, None) {
            return None;
        }
        match p.found(head, &self.library) {
            Found::Library(LibraryName::Function(k))
                if args.is_empty()
                    && p.path(path).len() == 2
                    && self.library.function_name(k) == "std::to_string"
                    && p.scope_of(Program::FILE).named(part.name).next().is_none() =>
            {
                let set = self.library.functions(k, &mut self.types);
                (set.complete
                    && !set.list.is_empty()
                    && set.list.iter().all(|one| {
                        let sig = self.types.signature(one.signature);
                        one.templates == 0 && !sig.variadic && sig.required == 1 && sig.params.len() == 1
                    }))
                .then_some(Symbol::NONE)
            }
            Found::Functions(ids) if args.len() == 1 && p.path(path).len() == 1 && ids.len() > 1 => {
                let arg = p.list(args).next()?;
                self.size_text_call(&ids, part, arg)
            }
            _ => None,
        }
    }

    fn size_text_call(&mut self, ids: &[DeclId], part: Part, arg: ExprId) -> Option<Symbol> {
        let p = &self.program;
        let ExprKind::Literal(literal @ Literal::Text { wide: false, .. }) = p.expr_kind(arg) else { return None };
        if ids.len() > super::super::overload::LINEAR
            || self.library.has_function(p.tokens.names.text(part.name))
            || p.scope_of(Program::FILE).named(part.name).count() != ids.len()
        {
            return None;
        }
        for &id in ids {
            let decl = p.decl(id);
            let input = p.decl(p.list(decl.params).next()?).ty?;
            if !ordinary(decl)
                || decl.scope != Program::FILE
                || decl.name != part.name
                || decl.at >= part.at
                || decl.params.len() != 1
                || !self.numeric_cast_target(decl.ty?)
                || self.returns_several(id)
            {
                return None;
            }
            if self.numeric_cast_target(input) {
                continue;
            }
            let TypeNode::Named { path, scope } = p.node(input) else { return None };
            let [name] = p.path(path) else { return None };
            let Found::Decl(class) = p.find_path(path, scope, &self.library) else { return None };
            let owner = p.decl(class);
            let inner = p.scope_of(owner.inner?);
            if path.global
                || name.args.is_some()
                || owner.kind != DeclKind::Class
                || owner.live != Live::Always
                || owner.scope != Program::FILE
                || owner.at >= name.at
                || !p.scope_of(Program::FILE).named(name.name).eq([class])
                || !owner.templates.is_empty()
                || owner.arguments.is_some()
                || owner.constraint.is_some()
                || !p.bases_of(class).is_empty()
                || inner.unsure
                || inner.named(Symbol::CONSTRUCTOR).next().is_some()
            {
                return None;
            }
        }
        let set = self.functions(ids);
        if !set.complete || set.list.len() != ids.len() {
            return None;
        }
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            let [ty] = sig.params[..] else { return None };
            if sig.required != 1 || sig.variadic || self.is_open(ty) || self.number_of(sig.result).is_none() {
                return None;
            }
            match self.types.kind(ty.id) {
                TyKind::Number(n) if n != Number::Bool => {}
                TyKind::Class(Owner::Script(_), _) => {
                    let ctors = self.constructors(ty);
                    if !ctors.complete || !ctors.list.is_empty() {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        let value = self.literal_value(literal);
        let call = Call { args: &[value], explicit: &[], object: None, how: Conversion::Argument };
        matches!(self.query_rank(&set, call).0, Choice::Nothing).then_some(Symbol::NONE)
    }

    fn query_rank(&mut self, set: &Overloads, call: Call) -> (Choice, Option<DeclId>) {
        let previous = self.unsatisfied;
        let result = self.without_instances(|typer| typer.rank_call(set, call, None));
        self.unsatisfied = previous;
        result
    }

    fn query_owner(&mut self, expr: ExprId, before: usize) -> Option<()> {
        let p = &self.program;
        let [report] = &self.reports[before..] else { return None };
        let Problem::NoOverload { callee: Callee::Type(to), given: 1, .. } = report.problem else { return None };
        let ExprKind::Construct { ty, args, braces: false } = p.expr_kind(expr) else { return None };
        let TypeNode::Named { path, scope } = p.node(ty) else { return None };
        let [space, name] = p.path(path) else { return None };
        let TyKind::Class(Owner::Library(k), types) = self.types.kind(to.id) else { return None };
        let element = *self.types.args(types).first()?;
        let written = name.args.filter(|args| args.len() == 1)?;
        let arg = p.list::<ExprId>(args).next()?;
        let value = self.values[arg.0 as usize]?;
        if report.at != self.start(expr)
            || report.at != space.at
            || path.global
            || space.name != Symbol::STD
            || space.args.is_some()
            || args.len() != 1
            || !self.closed_query_scope(scope)
            || p.find_path(path, scope, &self.library) != Found::Library(LibraryName::Type(k))
            || self.library.type_name(k) != "std::unique_ptr"
            || !self.numeric_cast_target(p.list(written).next()?)
            || self.number_of(element).is_none()
            || self.is_open(to)
            || !matches!(p.expr_kind(arg), ExprKind::Name { .. })
            || !self.query_class_input(arg, value.ty)
        {
            return None;
        }
        let set = self.constructors(to);
        if !set.complete || set.list.is_empty() {
            return None;
        }
        let inputs = [value];
        let call = Call::constructor(&inputs, Conversion::Direct);
        matches!(self.query_rank(&set, call).0, Choice::Nothing).then_some(())
    }

    fn query_head(&self, callee: ExprId) -> Option<(Part, DeclId, Candidate)> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let TyKind::Functions(key) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let set = self.types.set(key);
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let decl = p.decl(id);
        (set.complete
            && !one.on_object
            && !path.global
            && self.closed_query_scope(scope)
            && self.query_declaration(id, part)
            && matches!(p.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            && decl.kind == DeclKind::Function
            && decl.arguments.is_none()
            && decl.constraint.is_none()
            && decl.params.len() == 1
            && !decl.flags.has(Flags::SPECIALIZED.with(Flags::VARIADIC).with(Flags::FRIEND))
            && !self.returns_several(id)
            && !self.has_auto(decl.ty?))
        .then_some((part, id, one))
    }

    fn numeric_query(&self, one: Candidate) -> Option<(QTy, QTy)> {
        let sig = self.types.signature(one.signature);
        let [param] = sig.params[..] else { return None };
        self.number_of(param)?;
        self.number_of(sig.result)?;
        (one.templates == 0 && !sig.variadic && sig.required == 1).then_some((param, sig.result))
    }

    fn nested_query(&mut self, call: ExprId, before: usize) -> Option<()> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        let inner = p.list(args).next()?;
        let ExprKind::Call { callee: head, args: inputs } = p.expr_kind(inner) else { return None };
        let (part, outer, target) = self.query_head(callee)?;
        let (param, result) = self.numeric_query(target)?;
        if part.args.is_some()
            || self.start(call) != part.at
            || !ordinary(p.decl(outer))
            || self.values[call.0 as usize]?.ty != result
            || self.start(inner) != self.start(head)
        {
            return None;
        }
        if let Found::Library(LibraryName::Function(k)) = p.found(head, &self.library) {
            let ExprKind::Name { path, .. } = p.expr_kind(head) else { return None };
            let name = p.path(path).last()?.name;
            if !matches!(self.library.function_name(k), "std::min" | "std::max")
                || p.scope_of(Program::FILE).named(name).next().is_some()
                || p.may_find_by_argument(name, None)
            {
                return None;
            }
            let (at, problem) = self.query_deduction(inner, Symbol::NOEXCEPT)?;
            return matches!(&self.reports[before..], [r] if r.at == at && r.problem == problem).then_some(());
        }
        let (part, id, one) = self.query_head(head)?;
        let decl = p.decl(id);
        let arg = p.list::<ExprId>(inputs).next()?;
        let ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))) = p.expr_kind(arg) else { return None };
        if inputs.len() != 1 || self.start(head) != part.at {
            return None;
        }
        if let Some(written) = part.args {
            let [report] = &self.reports[before..] else { return None };
            if decl.body.is_none()
                || decl.templates.is_empty()
                || decl.templates.len() >= written.len()
                || decl.templates.len() != one.templates as usize
                || report.at != part.at
                || !matches!(report.problem, Problem::NoOverload { callee: Callee::Script(only), given: 1, .. } if only == id)
                || !p
                    .list(decl.templates)
                    .all(|id| p.decl(id).kind == DeclKind::TypeParameter && !p.decl(id).flags.has(Flags::PACK))
                || !p.list(written).all(|ty| self.numeric_cast_target(ty))
            {
                return None;
            }
            return self.is_head_certain(id).then_some(());
        }
        let (input, output) = self.numeric_query(one)?;
        let value = self.values[arg.0 as usize]?;
        if !decl.flags.has(Flags::DELETED)
            || !decl.templates.is_empty()
            || decl.live != Live::Always
            || value.ty != input
            || output != param
            || self.reports.len() != before
        {
            return None;
        }
        let set = self.functions(&[id]);
        let call = Call { args: &[value], explicit: &[], object: None, how: Conversion::Argument };
        if !set.complete || self.query_rank(&set, call).1 != Some(id) {
            return None;
        }
        self.refuse_deleted_call(part.at, part.name);
        (self.reports.len() == before + 1).then_some(())
    }

    fn numeric_cast_target(&self, ty: TypeNodeId) -> bool {
        let TypeNode::Named { path, .. } = self.program.node(ty) else { return false };
        matches!(self.program.path(path), [part] if part.args.is_none()
            && Number::named(self.program.tokens.names.text(part.name)).is_some())
    }

    fn query_function(&self, id: DeclId, part: Part) -> bool {
        ordinary(self.program.decl(id)) && self.query_declaration(id, part)
    }

    fn query_declaration(&self, id: DeclId, part: Part) -> bool {
        let decl = self.program.decl(id);
        decl.name == part.name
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
        part.args.is_none() && self.absent_identifier(part.name)
    }

    pub(in crate::model) fn absent_identifier(&self, symbol: Symbol) -> bool {
        let name = self.program.tokens.names.text(symbol);
        !symbol.is_reserved()
            && !name.starts_with('_')
            && !self.library.is_known_somewhere(name)
            && !self.is_unlisted_call(symbol)
            && !crate::api::is_global_name(name)
            && !crate::api::is_host_enumerator(name)
            && !crate::api::is_key_name(name)
            && Number::named(name).is_none()
            && !self.program.may_find_by_argument(symbol, None)
            && self.decls_named(symbol).next().is_none()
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

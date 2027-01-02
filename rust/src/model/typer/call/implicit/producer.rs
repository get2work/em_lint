use super::super::CONST_FORMAT_INPUT;
use super::{
    Binding, Call, Candidate, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Kind, LibraryName, Literal, Live,
    Number, Overloads, Parts, Place, Problem, Program, QTy, ScopeKind, Shape, StmtKind, Symbol, TyKind, TypeNode,
    Typer, Value, ARGUMENT_DEPENDENT, UNDEDUCED,
};
use crate::model::typer::producer::Source;

static FORMAT_PACK: Kind = Kind {
    rule: "call-type",
    text: "`vformat` cannot take this result of `make_format_args`; qualify both calls with `std::`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(in crate::model::typer::call) fn missing_call_source(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        selected: Option<DeclId>,
    ) -> Option<Problem> {
        if call.object.is_some() || !call.explicit.is_empty() {
            return None;
        }
        let first = set.list.first()?;
        if let Some(lib @ LibraryName::Function(k)) = first.library {
            let [fmt, input, ..] = call.args else { return None };
            let name = self.library.function_name(k);
            if !matches!(name, "std::format" | "std::vformat")
                || name == "std::format" && (!input.ty.constant || input.place != Place::Object)
                || fmt.shape != Shape::Literal
                || !self.plain_operator_body()
                || !matches!(self.program.expr_kind(fmt.expr?), ExprKind::Literal(Literal::Text { wide: false, .. }))
                || !set.list.iter().all(|one| one.library == Some(lib))
                || self.program.found(callee, &self.library) != Found::Library(lib)
            {
                return None;
            }
            let stmt = self.deduction_site(expr)?;
            if name == "std::vformat" && call.args.len() == 2 {
                self.imported_pack(expr, callee, input, stmt)?;
                return Some(Problem::Other { kind: &FORMAT_PACK, parts: Parts::default() });
            }
            if name != "std::format" || !self.checked_call(callee) || self.is_open(input.ty) {
                return None;
            }
            let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
            if !matches!(self.program.path(path), [space, _] if space.name == Symbol::STD) {
                return None;
            }
            let site = match input.shape {
                Shape::Name => self.constant_part(input, stmt)?,
                Shape::Call if self.context.in_body_prefix => {
                    self.constant_call(input)?;
                    stmt
                }
                _ => return None,
            };
            let outer = self.statement_value(site)?;
            if outer != expr {
                let ExprKind::Call { callee: sink, args } = self.program.expr_kind(outer) else { return None };
                if !self.program.list::<ExprId>(args).eq([expr])
                    || !matches!(
                        self.program.found(sink, &self.library),
                        Found::Library(LibraryName::Function(_)) | Found::Functions(_)
                    )
                {
                    return None;
                }
            }
            let parts = Parts { types: [Some(input.ty), None], ..Parts::default() };
            return Some(Problem::Other { kind: &CONST_FORMAT_INPUT, parts });
        }
        if !set.complete || set.list.len() != 1 || !matches!(first.templates, 1 | 2) {
            return None;
        }
        let [arg, ..] = call.args else { return None };
        if !matches!((first.templates, arg.shape), (1, Shape::Call) | (2, Shape::Computed)) {
            return None;
        }
        let site = self.deduction_site(expr)?;
        let id = first.decl?;
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        if path.global
            || part.args.is_some()
            || first.first != 0
            || self.is_constrained(first)
            || self.has_follower(first)
            || self.program.decl(id).flags != Flags::default()
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.simple_template(id, part.name, first.templates.into(), call.args.len())?.ty.is_some()
        {
            return None;
        }
        match (first.templates, call.args) {
            (1, [a, b]) if selected == Some(id) => self.late_range_inputs(expr, site, first, a, b)?,
            (2, [value, rest @ ..]) if self.statement_value(site) == Some(expr) => {
                let (ty, source) = self.computed_class(value)?;
                let decl = self.program.decl(id);
                let index = self.program.decl(self.program.list(decl.templates).nth(1)?);
                let sig = self.types.signature(first.signature);
                let (pattern, binding) = self.types.referred(*sig.params.first()?);
                let (record, args) = self.class_of(pattern)?;
                if self.class_of(ty)?.0 != record
                    || binding != Some(Binding::Lvalue)
                    || !pattern.constant
                    || index.kind != DeclKind::ValueParameter
                    || index.flags != Flags::default()
                    || index.init != super::Start::None
                    || sig.result != pattern.without_const()
                    || !matches!(args.split_first(), Some((kind, sizes)) if self.types.kind(kind.id) == TyKind::Parameter(0)
                        && !sizes.is_empty() && sizes.iter().all(|n| self.types.kind(n.id) == TyKind::Parameter(1)))
                {
                    return None;
                }
                match (source, rest) {
                    (Source::Friend, []) if self.context.in_body_prefix && self.checked_call(callee) => {}
                    (Source::Member, [other])
                        if selected == Some(id)
                            && self.context.function == Some(id)
                            && self.instances.class_inputs.contains(&(id, self.context.arguments?))
                            && matches!(site, StmtKind::Return(_))
                            && self.number_of(other.ty).is_some()
                            && sig.params.get(1) == Some(&other.ty) => {}
                    _ => return None,
                }
            }
            _ => return None,
        }
        let parts = Parts { names: [part.name; 2], numbers: [1, 0], ..Parts::default() };
        Some(Problem::Other { kind: &UNDEDUCED, parts })
    }

    fn late_range_inputs(&self, expr: ExprId, site: StmtKind, target: &Candidate, a: &Value, b: &Value) -> Option<()> {
        let StmtKind::Each { locals, bindings: false, range, body } = site else { return None };
        let p = &self.program;
        let item = p.list::<DeclId>(locals).next()?;
        let TypeNode::Reference(node, Binding::Lvalue) = p.node(p.decl(item).ty?) else { return None };
        let Found::Decl(id) = p.found(range, &self.library) else { return None };
        let field = p.decl(id);
        let class = self.context.class?;
        let method = p.decl(self.context.function?);
        let sig = self.types.signature(target.signature);
        let [one, two] = sig.params[..] else { return None };
        let (of, binding) = self.types.referred(one);
        let TyKind::Array(element, Some(_)) = self.types.kind(self.values[range.0 as usize]?.ty.id) else {
            return None;
        };
        if one != two
            || binding != Some(Binding::Lvalue)
            || !of.constant
            || self.types.kind(of.id) != TyKind::Parameter(0)
            || self.context.arguments.is_some()
            || self.context.prefix_range != Some(range)
            || !p.bases_of(class).is_empty()
            || !p.decl(class).templates.is_empty()
            || p.decl(class).scope != Program::FILE
            || method.scope != p.decl(class).inner?
            || !method.templates.is_empty()
            || !p.list::<DeclId>(locals).eq([item])
            || p.node(node) != TypeNode::Auto
            || !self.is_open_name(range)
            || field.kind != DeclKind::Field
            || field.scope != method.scope
            || field.at <= self.start(expr)
            || field.flags != Flags::default()
            || !p.scope_of(field.scope).named(field.name).eq([id])
            || !self.is_of(element, "std::deque")
            || self.is_open(element)
            || !matches!(self.direct_statement(body, self.start(expr)), Some(StmtKind::Expr(e)) if e == expr)
        {
            return None;
        }
        for arg in [a, b] {
            let ExprKind::Call { callee, args } = p.expr_kind(arg.expr?) else { return None };
            let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
            let [part] = p.path(path) else { return None };
            let object = self.objects.get(&callee)?;
            if arg.ty != QTy::number(Number::Int64)
                || arg.shape != Shape::Call
                || !args.is_empty()
                || object.ty != element
                || object.expr != Some(base)
                || p.found(base, &self.library) != Found::Decl(item)
                || part.args.is_some()
                || p.tokens.names.text(part.name) != "size"
            {
                return None;
            }
        }
        Some(())
    }

    fn constant_part(&self, input: &Value, stmt: StmtKind) -> Option<StmtKind> {
        let TyKind::Pointer(to) = self.types.kind(input.ty.id) else { return None };
        let StmtKind::Each { range, bindings: true, locals, body } = stmt else { return None };
        let p = &self.program;
        let Found::Decl(binding) = p.found(input.expr?, &self.library) else { return None };
        let decl = p.decl(binding);
        let TypeNode::Reference(base, Binding::Lvalue) = p.node(decl.ty?) else { return None };
        let TypeNode::Const(inner) = p.node(base) else { return None };
        let Found::Decl(local) = p.found(range, &self.library) else { return None };
        let source = p.decl(local);
        let TyKind::Array(element, Some(_)) = self.types.kind(self.values[range.0 as usize]?.ty.id) else {
            return None;
        };
        let (record, args) = self.class_of(element)?;
        let position = p.list::<DeclId>(locals).position(|id| id == binding)?;
        let fields = self.own_fields(record);
        let field = p.decl(*fields.get(position)?);
        if !to.constant
            || self.number_of(to) != Some(Number::Char)
            || [Symbol::BEGIN, Symbol::END].iter().any(|&name| {
                p.scope_of(Program::FILE).named(name).next().is_some() || p.may_find_by_argument(name, None)
            })
            || fields.len() != locals.len()
            || field.flags != Flags::default()
            || !matches!(p.node(field.ty?), TypeNode::Pointer(_))
            || !element.constant
            || !args.is_empty()
            || p.decl(record).scope != source.scope
            || source.kind != DeclKind::Variable
            || p.scope_of(source.scope).kind != ScopeKind::Block
            || source.flags != Flags::default()
            || p.node(inner) != TypeNode::Auto
            || decl.kind != DeclKind::Binding
            || !self.loop_parts.contains(&binding)
            || !self.is_open_name(range)
            || !self.is_open_name(input.expr?)
        {
            return None;
        }
        self.direct_statement(body, self.start(input.expr?))
    }

    fn constant_call(&mut self, value: &Value) -> Option<()> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(value.expr?) else { return None };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let [space, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        if path.global || space.name != Symbol::STD || part.args?.len() != 1 {
            return None;
        }
        let first = p.list::<ExprId>(args).next()?;
        match self.library.function_name(k) {
            "std::max"
                if args.len() == 2
                    && self.integer_literal(p.list(args).nth(1)?)
                    && self.number_of(value.ty) == Some(Number::Int64) =>
            {
                (self.property_type(first)? == value.ty.without_const()).then_some(())
            }
            "std::any_cast" if args.len() == 1 && self.is_of(value.ty, "std::string") => {
                let TypeNode::Reference(inner, Binding::Lvalue) = p.node(p.list(part.args?).next()?) else {
                    return None;
                };
                let arg = self.values[first.0 as usize]?;
                (matches!(p.node(inner), TypeNode::Const(_))
                    && arg.place == Place::Object
                    && arg.shape == Shape::Index
                    && self.is_of(arg.ty, "std::any"))
                .then_some(())
            }
            _ => None,
        }
    }

    fn imported_pack(&self, expr: ExprId, callee: ExprId, pack: &Value, stmt: StmtKind) -> Option<()> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [outer] = p.path(path) else { return None };
        let ExprKind::Call { callee: inner, args } = p.expr_kind(pack.expr?) else { return None };
        let ExprKind::Name { path: origin, scope: from } = p.expr_kind(inner) else { return None };
        let [part] = p.path(origin) else { return None };
        if !self.context.in_body_prefix
            || self.statement_value(stmt)? != expr
            || scope != from
            || path.global
            || origin.global
            || outer.args.is_some()
            || part.args.is_some()
            || !self.is_format_pack(part.name)
            || p.found(inner, &self.library) != Found::Nothing
            || !pack.ty.is_unknown()
            || args.is_empty()
            || p.may_find_by_argument(outer.name, None)
            || p.may_find_by_argument(part.name, None)
        {
            return None;
        }
        let mut at = Some(scope);
        let mut imported = false;
        while let Some(id) = at {
            let s = p.scope_of(id);
            if s.unsure || [outer.name, part.name, Symbol::STD].iter().any(|&name| s.named(name).next().is_some()) {
                return None;
            }
            for &(opened, offset) in &s.opened {
                if offset == ARGUMENT_DEPENDENT {
                    continue;
                }
                let space = p.scope_of(opened);
                if p.decl(space.owner?).name != Symbol::STD || space.unsure || space.decls().next().is_some() {
                    return None;
                }
                imported |= offset < outer.at;
            }
            at = s.parent;
        }
        for id in p.list::<ExprId>(args) {
            let arg = self.values[id.0 as usize]?;
            let Found::Decl(local) = p.found(id, &self.library) else { return None };
            let decl = p.decl(local);
            if arg.ty != QTy::INT32
                || arg.place != Place::Object
                || arg.shape != Shape::Name
                || decl.scope != scope
                || decl.kind != DeclKind::Variable
                || decl.at >= outer.at
            {
                return None;
            }
        }
        imported.then_some(())
    }
}

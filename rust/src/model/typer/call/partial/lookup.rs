use super::super::{
    Binding, Call, Callee, Choice, DeclKind, ExprId, ExprKind, Flags, Found, Init, LibraryName, List, Literal, Live,
    Number, Op, Overloads, Owner, Problem, Program, QTy, ScopeId, ScopeKind, StmtKind, Symbol, TyKind, Typer, Value,
    LINEAR,
};

impl Typer {
    fn lookup_statement(&self, callee: ExprId, besides: Option<ScopeId>) -> Option<(Symbol, List)> {
        let (name, StmtKind::Expr(expr)) = self.site_beside(callee, besides)? else { return None };
        let ExprKind::Call { callee: target, args } = self.program.expr_kind(expr) else { return None };
        (callee == target && self.name_count(Symbol::IMPORT) == 0).then_some((name, args))
    }

    fn named_input(&mut self, arg: &Value) -> Option<()> {
        let expr = arg.expr?;
        if !self.is_open_name(expr) || self.is_open(arg.ty) {
            return None;
        }
        let p = &self.program;
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        let stored = match decl.kind {
            DeclKind::Variable => self.is_local_name(expr) || decl.scope == Program::FILE,
            DeclKind::Parameter => p.scope_of(decl.scope).owner == self.context.function,
            _ => false,
        };
        if !stored
            || decl.at >= self.start(expr)
            || decl.live != Live::Always
            || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
            || self.has_auto(decl.ty?)
        {
            return None;
        }
        let ty = self.declared(id);
        (self.types.referred(ty).0 == arg.ty).then_some(())
    }

    fn record_suppliers(&mut self, callee: ExprId, record: QTy) -> Option<(Symbol, Overloads)> {
        let (class, args) = self.class_of(record)?;
        let p = &self.program;
        let decl = p.decl(class);
        let scope = decl.scope;
        let ns = p.scope_of(scope);
        let owner = ns.owner?;
        if !args.is_empty()
            || !decl.templates.is_empty()
            || decl.arguments.is_some()
            || decl.live != Live::Always
            || decl.flags.has(Flags::INCOMPLETE.with(Flags::FRIEND))
            || p.scope_of(decl.inner?).unsure
            || ns.kind != ScopeKind::Namespace
            || ns.parent != Some(Program::FILE)
            || p.is_merged(scope)
            || ns.unsure
            || ns.merges
            || !ns.opened.is_empty()
            || !ns.named(decl.name).eq([class])
            || !p.scope_of(Program::FILE).named(p.decl(owner).name).eq([owner])
        {
            return None;
        }
        let (name, _) = self.lookup_statement(callee, Some(scope))?;
        let ids: Vec<_> = ns.named(name).take(LINEAR + 1).collect();
        if ids.is_empty()
            || ids.len() > LINEAR
            || p.scope_of(decl.inner?).named(name).next().is_some()
            || ids.iter().any(|&id| {
                let f = p.decl(id);
                f.kind != DeclKind::Function
                    || f.scope != scope
                    || f.at >= self.start(callee)
                    || f.live != Live::Always
                    || f.body.is_none()
                    || !f.templates.is_empty()
                    || f.arguments.is_some()
                    || f.flags != Flags::default()
                    || self.returns_several(id)
            })
            || !self.has_no_bases_or_conversions(record)
        {
            return None;
        }
        let set = self.candidates(&ids, &[]);
        if !set.complete
            || set.list.iter().any(|one| {
                let sig = self.types.signature(one.signature);
                one.templates != 0
                    || one.on_object
                    || self.is_constrained(one)
                    || sig.variadic
                    || sig.params.iter().any(|&ty| self.is_open(ty))
            })
        {
            return None;
        }
        Some((name, set))
    }

    pub(in crate::model::typer::call) fn wrapped_argument(&mut self, callee: ExprId, call: Call) -> Option<Problem> {
        let [arg] = call.args else { return None };
        let TyKind::Class(Owner::Library(k), items) = self.types.kind(arg.ty.id) else { return None };
        let [item] = self.types.args(items)[..] else { return None };
        if !matches!(self.library.type_name(k), "std::vector" | "std::optional")
            || !self.library.is_answered(k, "convert")
            || !self.is_script_class(item)
        {
            return None;
        }
        self.named_input(arg)?;
        let (name, set) = self.record_suppliers(callee, item)?;
        if self.has_library_function(name) || self.library.find(self.program.tokens.names.text(name)).is_some() {
            return None;
        }
        let constructors = self.constructors(item);
        if !constructors.complete || !constructors.list.is_empty() {
            return None;
        }
        for one in set.list.iter() {
            let sig = self.types.signature(one.signature);
            if sig.required > 1 {
                continue;
            }
            let param = self.types.referred(*sig.params.first()?).0;
            if param.id != item.id && !matches!(self.types.kind(param.id), TyKind::Pointer(of) if of.id == item.id) {
                return None;
            }
        }
        let choice = self.choose(&set, call);
        if !matches!(choice, Choice::Nothing | Choice::Argument { .. }) {
            return None;
        }
        let (named, member) = self.callee_of(&set, name);
        self.choice_problem(&choice, named, member, call)
    }

    fn beside_handles(&mut self, callee: ExprId, k: u16, set: &Overloads, call: Call) -> Option<Problem> {
        let api = crate::api::function(self.library.function_name(k))?;
        if !api.source.is_perception() || api.ranges != [(2, Some(2))] {
            return None;
        }
        let first = call.args.first()?;
        let record = match self.types.kind(first.ty.id) {
            TyKind::Pointer(to) => to,
            _ => first.ty,
        };
        self.named_input(first)?;
        let (name, script) = self.record_suppliers(callee, record)?;
        let [one] = script.list[..] else { return None };
        let host = self.library.functions(k, &mut self.types);
        let sig = self.types.signature(one.signature);
        let [receiver, value] = sig.params[..] else { return None };
        if self.program.tokens.names.text(name) != api.name
            || host.list.is_empty()
            || set.list.strip_prefix(&host.list[..]) != Some(&script.list[..])
            || self.library_beside_arguments(name, call.args).is_some()
            || self.types.referred(receiver) != (record, Some(Binding::Lvalue))
            || self.number_of(value).is_none()
            || call.args.iter().skip(1).any(|arg| {
                !matches!(
                    arg.expr.map(|id| self.program.expr_kind(id)),
                    Some(ExprKind::Literal(Literal::Number(..) | Literal::Text { wide: false, .. }))
                )
            })
        {
            return None;
        }
        for pair in host.list.chunks(2) {
            let [a, b] = pair else { return None };
            let left = self.types.signature(a.signature);
            let right = self.types.signature(b.signature);
            let ([handle, x], [other, y]) = (&left.params[..], &right.params[..]) else { return None };
            let handle = *handle;
            self.text_alternatives(*x, *y)?;
            if handle != *other || !self.host_handle(handle) {
                return None;
            }
            for candidate in pair {
                let sig = self.types.signature(candidate.signature);
                if candidate.templates != 0
                    || candidate.on_object
                    || sig.variadic
                    || sig.required != 2
                    || sig.result != QTy::VOID
                    || call.args.len() == 2 && self.rejected_input(candidate, call)? != (0, handle)
                {
                    return None;
                }
            }
        }
        let choice = self.choose(&script, call);
        if !matches!(choice, Choice::Count { .. } | Choice::Argument { .. }) {
            return None;
        }
        self.choice_problem(&choice, Callee::Script(one.decl?), Symbol::NONE, call)
    }

    pub(in crate::model::typer::call) fn partial_argument(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        call: Call,
    ) -> Option<Problem> {
        let lib @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        let mixed = set.list.last()?.decl.is_some();
        if !mixed && !self.library.is_strict(k, "class", true)
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.program.found(callee, &self.library) != Found::Library(lib)
        {
            return None;
        }
        if mixed {
            return self.beside_handles(callee, k, set, call);
        }
        let ([one], [arg]) = (&set.list[..], call.args) else { return None };
        let api = crate::api::function(self.library.function_name(k))?;
        let (name, _) = self.lookup_statement(callee, None)?;
        let sig = self.types.signature(one.signature);
        if !api.source.is_enma()
            || api.ranges != [(1, Some(1))]
            || self.program.tokens.names.text(name) != api.name
            || sig.params[..] != [QTy::number(Number::Int64)]
            || sig.result != QTy::VOID
            || !self.fixed_host_call(name, k, set, call.args)
            || !self.is_answered(arg, "convert")
        {
            return None;
        }
        match self.program.expr_kind(arg.expr?) {
            ExprKind::Construct { args, .. } if args.is_empty() && self.is_value_of_host(arg.ty) => {}
            ExprKind::Name { .. } if self.is_value_of_host(arg.ty) || self.is_of(arg.ty, "std::string") => {
                self.named_input(arg)?;
            }
            _ => return None,
        }
        let (index, to) = self.rejected_input(one, call)?;
        let callee = Callee::Library(lib);
        Some(Problem::Argument { callee, member: Symbol::NONE, index, param: Symbol::NONE, from: arg.ty, to })
    }
}

impl Typer {
    fn format_input(&mut self, args: List, set: &Overloads, values: &[Value], choice: &Choice) -> Option<()> {
        let [short, many] = set.list[..] else { return None };
        let first = values.first()?;
        let [to] = self.types.signature(short.signature).params[..] else { return None };
        let (text, Some(Binding::Lvalue)) = self.types.referred(to) else { return None };
        if !text.constant || !self.is_of(text, "std::string") || self.program.tokens.names.find("formatter").is_some() {
            return None;
        }
        let address = match choice {
            Choice::One { candidate, .. } if candidate.library == short.library && first.ty.id == text.id => {
                self.named_input(first)?;
                for value in &values[1..] {
                    if self.is_of(value.ty, "std::string") {
                        self.named_input(value)?;
                    } else if !matches!(
                        self.program.expr_kind(value.expr?),
                        ExprKind::Literal(Literal::Number(..) | Literal::Text { wide: false, .. })
                    ) {
                        return None;
                    }
                }
                None
            }
            Choice::Unknown if values.len() == 1 && self.addressed_parameter(first)?.id == text.id => {
                if !self.argument_sequence(first, to, Init::Argument).is_no() {
                    return None;
                }
                Some(first.ty)
            }
            Choice::Unknown if self.formatted(set, values)?.id == text.id => {
                let [literal, value] = values else { return None };
                if value.ty.id != text.id
                    || !matches!(
                        self.program.expr_kind(literal.expr?),
                        ExprKind::Literal(Literal::Text { wide: false, .. })
                    )
                {
                    return None;
                }
                self.named_input(value)?;
                let sig = self.deduce(&many, &[], values).yes()?;
                let [fmt, arg] = self.types.signature(sig).params[..] else { return None };
                if fmt != to
                    || !self.argument_sequence(literal, fmt, Init::Argument).yes()?.is_certain()
                    || !self.argument_sequence(value, arg, Init::Argument).yes()?.is_exact()
                {
                    return None;
                }
                None
            }
            _ => return None,
        };
        self.associated_format(short.library?, args, address);
        Some(())
    }

    pub(in crate::model::typer::call) fn associated_input(
        &mut self,
        callee: ExprId,
        k: u16,
        set: &Overloads,
        values: &[Value],
        choice: &Choice,
    ) -> Option<()> {
        let full = self.library.function_name(k);
        let lib = LibraryName::Function(k);
        if !matches!(full, "std::format" | "std::begin" | "std::end" | "std::size" | "std::next" | "std::prev")
            || set.complete
            || values.is_empty()
            || values.iter().any(|v| self.is_open(v.ty))
        {
            return None;
        }
        let (name, args) = self.lookup_statement(callee, None)?;
        if self.program.tokens.names.text(name) != full.strip_prefix("std::")? || args.len() != values.len() {
            return None;
        }
        let first = &values[0];
        let problem = match full {
            "std::format" => return self.format_input(args, set, values, choice),
            "std::begin" | "std::end" | "std::size" => {
                let [one] = set.list[..] else { return None };
                let sig = self.types.signature(one.signature);
                let [param] = sig.params[..] else { return None };
                let (of, binding) = self.types.referred(param);
                if values.len() != 1
                    || one.templates != 1
                    || sig.variadic
                    || sig.required != 1
                    || binding != Some(Binding::Lvalue)
                    || self.types.kind(of.id) != TyKind::Parameter(0)
                    || crate::api::function(full)?.ranges != [(1, Some(1))]
                {
                    return None;
                }
                let to = self.addressed_parameter(first)?;
                let ExprKind::Unary { value, .. } = self.program.expr_kind(first.expr?) else { return None };
                self.sequence_parameter(&self.values[value.0 as usize]?)?;
                if !self.is_owned_sequence(to) || !self.range_element(first).is_no() {
                    return None;
                }
                Problem::NoOverload { callee: Callee::Library(lib), member: Symbol::NONE, given: 1 }
            }
            "std::next" | "std::prev" => {
                let Choice::One { candidate, result } = choice else { return None };
                let sig = self.types.signature(candidate.signature);
                if candidate.library != Some(lib)
                    || values.len() != 1
                    || sig.params[..] != [first.ty]
                    || *result != first.ty
                    || !self.is_vector(first.ty)
                    || first.ty.constant
                    || crate::api::function(full)?.ranges != [(1, Some(2))]
                {
                    return None;
                }
                self.sequence_parameter(first)?;
                let op = if full == "std::next" { Op::Increment } else { Op::Decrement };
                if self.written_operators(op) != 0 || !self.operator(op, first, None).is_no() {
                    return None;
                }
                Problem::Operand { op, left: first.ty, right: None }
            }
            _ => return None,
        };
        self.report(self.start(callee), problem, values);
        Some(())
    }
}

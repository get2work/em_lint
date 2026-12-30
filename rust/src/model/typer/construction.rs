use super::{Call, Choice, Init, Place, Shape, Typer, Value};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Problem};
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Init as Written, Live, Program};
use crate::model::syntax::{ExprId, ExprKind, Literal, TypeNode};
use crate::model::types::{Binding, QTy, TyKind};
use crate::model::words::Symbol;

impl Typer {
    fn concrete_record(&self, ty: QTy) -> Option<DeclId> {
        let (id, args) = self.class_of(ty)?;
        let p = &self.program;
        let decl = p.decl(id);
        (!ty.constant
            && args.is_empty()
            && decl.scope == Program::FILE
            && decl.kind == DeclKind::Class
            && decl.live == Live::Always
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && !decl.flags.has(Flags::INCOMPLETE.with(Flags::UNION).with(Flags::INTERFACE))
            && !p.scope_of(decl.inner?).unsure
            && p.scope_of(Program::FILE).named(decl.name).eq([id]))
        .then_some(id)
    }

    fn owned_temporary(&self, value: &Value) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(value.expr?) else { return None };
        let ExprKind::Name { scope, path } = p.expr_kind(callee) else { return None };
        let [std, function] = p.path(path) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        let owner = match self.library.function_name(k) {
            "std::make_unique" => "std::unique_ptr",
            "std::make_shared" => "std::shared_ptr",
            _ => return None,
        };
        if !args.is_empty()
            || value.place != Place::Temporary
            || !self.is_of(value.ty, owner)
            || path.global
            || std.name != Symbol::STD
            || std.args.is_some()
            || !self.checked_caller(scope, self.start(callee))
        {
            return None;
        }
        let id = self.concrete_record(self.owned_class(value.ty)?)?;
        let node = p.list(function.args.filter(|args| args.len() == 1)?).next()?;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let [part] = p.path(path) else { return None };
        (part.name == p.decl(id).name
            && part.args.is_none()
            && p.find_path(path, scope, &self.library) == Found::Decl(id))
        .then_some(id)
    }

    // A normal conversion anywhere in the program can supply the instance needed by a later phase.
    fn missing_owner_instance(&mut self, args: &[Value], params: impl Iterator<Item = QTy>) -> Option<()> {
        let mut producers = HashMap::default();
        let mut previous = None;
        for (arg, param) in args.iter().zip(params) {
            if arg.ty == param && arg.shape == Shape::Literal && self.number_of(param).is_some() {
                continue;
            }
            if matches!(self.program.expr_kind(arg.expr?), ExprKind::Literal(Literal::Null))
                && self.owned_class(param).is_some()
                && self.constructors(param).complete
                && self.argument_sequence(arg, param, Init::Argument).yes()?.is_certain()
            {
                continue;
            }
            let source = self.owned_temporary(arg)?;
            let (param, binding) = self.types.referred(param);
            if binding.is_some() && !(binding == Some(Binding::Lvalue) && param.constant) {
                return None;
            }
            let target = param.without_const();
            if arg.ty == target {
                continue;
            }
            let base = self.owned_class(target)?;
            let parent = self.concrete_record(base)?;
            let of = self.owned_class(arg.ty)?;
            let decl = self.program.decl(source);
            let name = decl.name;
            let at = self.start(arg.expr?);
            if previous.is_some_and(|last| last >= at)
                || decl.at >= at
                || self.program.scope_of(decl.inner?).decls().next().is_some()
                || !self.program.bases_of(parent).is_empty()
                || !matches!((self.types.kind(target.id), self.types.kind(arg.ty.id)), (TyKind::Class(a, _), TyKind::Class(b, _)) if a == b)
                || self.bases(of).yes()?[..] != [(base, Access::Public, false)]
                || !self.converts_by_template(arg, target)
            {
                return None;
            }
            previous = Some(at);
            *producers.entry(name).or_insert(0usize) += 1;
        }
        if producers.is_empty() {
            return None;
        }
        let uses = self.name_counts.get_or_init(|| {
            let mut counts = HashMap::default();
            let tokens = &self.program.tokens;
            for name in (0..tokens.len()).filter_map(|k| tokens.name(k)) {
                *counts.entry(name).or_default() += 1;
            }
            counts
        });
        producers.into_iter().all(|(name, count)| uses.get(&name) == Some(&(count + 1))).then_some(())
    }

    pub(super) fn late_constructor(&mut self, made: QTy, args: &[Value]) -> Option<Problem> {
        if !args.iter().any(|v| self.owned_class(v.ty).is_some()) {
            return None;
        }
        let id = self.concrete_record(made)?;
        if !self.program.bases_of(id).is_empty() {
            return None;
        }
        let set = self.constructors(made);
        if !set.complete {
            return None;
        }
        let mut selected = None;
        for candidate in set.list.iter() {
            let sig = self.types.signature(candidate.signature);
            if candidate.templates != 0
                || sig.variadic
                || self.is_constrained(candidate)
                || sig.params.len() != usize::from(sig.required)
            {
                return None;
            }
            if sig.params.len() != args.len() {
                continue;
            }
            let decl = self.program.decl(candidate.decl?);
            if decl.kind != DeclKind::Constructor
                || decl.access != Access::Public
                || decl.body.is_none()
                || decl.flags.has(Flags::DELETED)
                || selected.replace(candidate).is_some()
            {
                return None;
            }
        }
        let candidate = selected?;
        let sig = self.types.signature(candidate.signature).clone();
        self.missing_owner_instance(args, sig.params.iter().copied())?;
        let (_, chosen) = self.rank_call(&set, Call::constructor(args, Init::Direct), None);
        (chosen == candidate.decl).then_some(Problem::NoOverload {
            callee: Callee::Type(made),
            member: Symbol::NONE,
            given: args.len() as u16,
        })
    }

    pub(super) fn late_initializer(&mut self, to: QTy, init: Written, at: u32) -> Option<(u32, Problem)> {
        if to.constant || self.is_open(to) {
            return None;
        }
        let (at, items) = match init {
            Written::Paren(args) if self.is_of(to, "std::pair") => (at, args),
            Written::Value(expr) | Written::Braces(expr) => match self.program.expr_kind(expr) {
                ExprKind::New { args: Some(items), braces: false, size: None, .. }
                    if self.values[expr.0 as usize]?.ty == to =>
                {
                    (self.start(expr), items)
                }
                ExprKind::Braces { items, designated: false }
                    if !matches!(self.types.kind(to.id), TyKind::Pointer(_)) =>
                {
                    (self.start(expr), items)
                }
                _ => return None,
            },
            _ => return None,
        };
        let supplied = |id: ExprId| {
            self.values[id.0 as usize].is_some_and(|v| v.shape == Shape::Call && self.owned_class(v.ty).is_some())
        };
        if !self.program.list(items).any(supplied) {
            return None;
        }
        let args: Vec<Value> =
            self.program.list::<ExprId>(items).map(|id| self.values[id.0 as usize]).collect::<Option<_>>()?;
        if let TyKind::Pointer(made) = self.types.kind(to.id) {
            return Some((at, self.late_constructor(made, &args)?));
        }
        let TyKind::Class(_, parts) = self.types.kind(to.id) else { return None };
        let parts = self.types.args(parts).clone();
        let set = self.constructors(to);
        if !set.complete {
            return None;
        }
        match parts.as_ref() {
            &[element]
                if self.is_of(to, "std::vector")
                    && self.owned_class(element).is_some()
                    && self.list_element(to) == Some((element, false)) =>
            {
                if !args.iter().all(|value| value.shape == Shape::Call) {
                    return None;
                }
                self.missing_owner_instance(&args, std::iter::repeat(element))?;
            }
            [_, _]
                if self.is_of(to, "std::pair") && args.len() == parts.len() && !matches!(init, Written::Braces(_)) =>
            {
                let how = if matches!(init, Written::Paren(_)) { Init::Direct } else { Init::Braces };
                let Choice::One { candidate, .. } = self.choose(&set, Call::constructor(&args, how)) else {
                    return None;
                };
                let sig = self.types.signature(candidate.signature);
                if candidate.templates != 0
                    || sig.variadic
                    || sig.params.len() != parts.len()
                    || !sig.params.iter().zip(parts.iter()).all(|(&param, &part)| {
                        self.types.referred(param) == (part.with_const(true), Some(Binding::Lvalue))
                    })
                {
                    return None;
                }
                self.missing_owner_instance(&args, parts.iter().copied())?;
            }
            _ => return None,
        }
        Some((at, Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: args.len() as u16 }))
    }
}

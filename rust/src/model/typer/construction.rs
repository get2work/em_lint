mod aggregate;
mod demand;
mod lists;
mod suppliers;
mod supply;

pub(super) use supply::Supply;

use super::{Call, Choice, Init, Place, Shape, Typer, Value};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Problem};
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init as Written, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, Overloads, QTy, TyKind};
use crate::model::words::{Op, Symbol};

#[derive(Default)]
pub(super) struct OtherOwners {
    count: usize,
    direct: Vec<(TypeNodeId, Number)>,
    forwarded: Vec<DeclId>,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Uses {
    count: usize,
    last: [u32; 2],
}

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
        let ExprKind::Call { callee, .. } = self.program.expr_kind(value.expr?) else { return None };
        let ExprKind::Name { scope, .. } = self.program.expr_kind(callee) else { return None };
        self.checked_caller(scope, self.start(callee)).then_some(())?;
        self.factory_owner(value)
    }

    fn factory_owner(&self, value: &Value) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(value.expr?) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        let owner = match self.library.function_name(k) {
            "std::make_unique" => "std::unique_ptr",
            "std::make_shared" => "std::shared_ptr",
            _ => return None,
        };
        if !args.is_empty() || value.place != Place::Temporary || !self.is_of(value.ty, owner) {
            return None;
        }
        let id = self.concrete_record(self.owned_class(value.ty)?)?;
        (self.factory_type(callee)?.0 == id).then_some(id)
    }

    fn standalone_owner_source(&self, source: DeclId) -> Option<()> {
        let p = &self.program;
        let [base] = p.bases_of(source) else { return None };
        let TypeNode::Named { path, .. } = p.node(base.ty) else { return None };
        let last = p.path(path).last()?;
        let open = p.tokens.at_offset(last.at) + 1;
        if last.args.is_some() || !p.tokens.is(open, Op::OpenBrace) {
            return None;
        }
        p.tokens.is(p.tokens.partner(open)? + 1, Op::Semicolon).then_some(())
    }

    // A normal conversion anywhere in the program can supply the instance needed by a later phase.
    pub(super) fn missing_owner_instance(
        &mut self,
        args: &[Value],
        params: impl Iterator<Item = QTy>,
        other_uses: bool,
    ) -> Option<()> {
        let source =
            if other_uses && self.context.class.is_some() { Self::member_owner_source } else { Self::owner_source };
        self.owner_conversions(args, params, other_uses, source)
    }

    fn owner_conversions(
        &mut self,
        args: &[Value],
        params: impl Iterator<Item = QTy>,
        other_uses: bool,
        producer: fn(&Self, &Value) -> Option<DeclId>,
    ) -> Option<()> {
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
            let source = producer(self, arg)?;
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
            let at = self.start(self.conversion_input(arg, target)?);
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
            self.standalone_owner_source(source)?;
            previous = Some(at);
            producers.entry((source, parent)).or_insert((0usize, arg.ty, target)).0 += 1;
        }
        if producers.is_empty() {
            return None;
        }
        producers
            .into_iter()
            .all(|((source, parent), (count, from, to))| {
                let name = self.program.decl(source).name;
                let uses = self.name_count(name);
                uses == count + 1
                    || uses == count + 1 + self.isolated_count(name)
                    || other_uses && self.other_owner_uses((source, parent), from, to, uses, count + 1)
            })
            .then_some(())
    }

    pub(in crate::model) fn name_count(&self, name: Symbol) -> usize {
        self.name_uses(name).count
    }

    fn name_uses(&self, name: Symbol) -> Uses {
        let uses = self.name_counts.get_or_init(|| {
            let mut counts = HashMap::default();
            let tokens = &self.program.tokens;
            for k in 0..tokens.len() {
                if let Some(name) = tokens.name(k) {
                    let entry = counts.entry(name).or_insert_with(Uses::default);
                    entry.count += 1;
                    entry.last = [entry.last[1], tokens.get(k).at];
                }
            }
            counts
        });
        uses.get(&name).copied().unwrap_or_default()
    }

    fn constructor_root(&mut self, made: QTy, allow_base_constructors: bool) -> Option<QTy> {
        match self.bases(made).yes()?[..] {
            [(base, Access::Public, false)] if self.is_script_class(base) => {
                self.concrete_record(base)?;
                let constructors = self.constructors(base);
                (constructors.complete && (allow_base_constructors || constructors.list.is_empty())).then_some(base)
            }
            _ => Some(made),
        }
    }

    fn named_text(&self, expr: ExprId) -> Option<()> {
        let p = &self.program;
        let ExprKind::Name { scope, path } = p.expr_kind(expr) else { return None };
        let Found::Decl(id) = p.found(expr, &self.library) else { return None };
        let decl = p.decl(id);
        let Written::Value(init) = decl.init else { return None };
        let TypeNode::Array(_, None) = p.node(decl.ty?) else { return None };
        (matches!(p.path(path), [part] if part.name == decl.name && part.args.is_none())
            && decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && (decl.scope == scope || decl.scope == Program::FILE)
            && decl.at < self.start(expr)
            && !self.inactive_locals.contains(&id)
            && matches!(p.expr_kind(init), ExprKind::Literal(Literal::Text { wide: false, .. })))
        .then_some(())
    }

    fn library_text_constructor(&mut self, made: QTy, args: &[Value]) -> Option<()> {
        let set = self.constructors(made);
        if !set.complete {
            return None;
        }
        let Choice::One { candidate, .. } = self.choose(&set, Call::constructor(args, Init::Direct)) else {
            return None;
        };
        let sig = self.types.signature(candidate.signature).clone();
        if candidate.templates != 0 || sig.variadic || sig.params.len() != args.len() {
            return None;
        }
        let mut text = false;
        for (arg, &param) in args.iter().zip(&sig.params) {
            if arg.shape != Shape::Literal || !self.argument_sequence(arg, param, Init::Argument).yes()?.is_certain() {
                return None;
            }
            let (to, binding) = self.types.referred(param);
            if arg.ty == QTy::INT32 && matches!(to.without_const(), QTy::INT32 | QTy::INT64) {
                continue;
            }
            let TyKind::Array(of, Some(_)) = self.types.kind(arg.ty.id) else { return None };
            if text
                || of != QTy::number(Number::Char).with_const(true)
                || !(self.types.kind(to.id) == TyKind::Pointer(of)
                    || to.constant && binding == Some(Binding::Lvalue) && self.is_of(to, "std::string"))
            {
                return None;
            }
            text = true;
        }
        text.then_some(())
    }

    fn numeric_record(&self, made: QTy) -> Option<DeclId> {
        let (id, args) = self.class_of(made)?;
        let p = &self.program;
        let decl = p.decl(id);
        let param = p.decl(p.list(decl.templates).next()?);
        (decl.kind == DeclKind::Class
            && decl.scope == Program::FILE
            && decl.templates.len() == 1
            && decl.arguments.is_none()
            && decl.constraint.is_none()
            && param.kind == DeclKind::TypeParameter
            && param.constraint.is_none()
            && !param.flags.has(Flags::PACK)
            && matches!(args[..], [ty] if self.number_of(ty).is_some())
            && !decl.flags.has(Flags::INCOMPLETE.with(Flags::UNION).with(Flags::INTERFACE).with(Flags::SPECIALIZED))
            && p.bases_of(id).is_empty()
            && !p.scope_of(decl.inner?).unsure
            && p.scope_of(Program::FILE).named(decl.name).eq([id]))
        .then_some(id)
    }

    fn takes_text_pointer(&mut self, ty: QTy, letter: QTy) -> Option<()> {
        let class = self.concrete_record(ty)?;
        if !self.program.bases_of(class).is_empty() {
            return None;
        }
        let set = self.constructors(ty);
        let one = self.fixed_constructor(&set, 1)?;
        let [param] = self.types.signature(one.signature).params[..] else { return None };
        (set.list.len() == 1 && !one.explicit && self.types.kind(param.id) == TyKind::Pointer(letter)).then_some(())
    }

    pub(super) fn shared_text_constructor(&mut self, name: Symbol, made: QTy, args: &[Value]) -> Option<bool> {
        if self.instances.querying || self.asked != 0 || self.program.tokens.names.find("__sp_cb_obj").is_some() {
            return None;
        }
        let alone = self.name_count(name) == 1 && self.program.stuck.is_empty();
        if made.constant && (!alone || !self.is_script_class(made)) {
            return None;
        }
        let made = made.without_const();
        if alone && (self.is_of(made, "std::string") || self.is_of(made, "std::pair")) {
            return self.library_text_constructor(made, args).map(|()| false);
        }
        let class = match self.concrete_record(made) {
            Some(class) => class,
            None if alone && args.len() == 1 => self.numeric_record(made)?,
            _ => return None,
        };
        let root = self.constructor_root(made, alone)?;
        match self.bases(root).yes()?[..] {
            [] => {}
            [(base, Access::Public, false)] if self.is_of(base, "std::enable_shared_from_this") => {
                let TyKind::Class(_, parts) = self.types.kind(base.id) else { return None };
                if self.types.args(parts)[..] != [root] {
                    return None;
                }
            }
            _ => return None,
        }
        let mut set = self.constructors(made);
        let mut owner = class;
        if alone && args.len() == 1 && self.text_input(&args[0], made).and_then(|id| self.shared_local(id)).is_some() {
            if !set.complete && set.list.is_empty() && root != made && self.constructor_base(made)?.0 == root {
                owner = self.concrete_record(root)?;
                set = self.constructors(root);
                self.fixed_constructor(&set, 1)?;
                if set.list.len() != 1 {
                    return None;
                }
            } else if root == made && matches!(set.list[..], [one] if one.templates != 0) {
                return self.shared_reference_head(class, &set).map(|()| true);
            }
        }
        if alone && set.complete && set.list.is_empty() && self.program.bases_of(class).is_empty() {
            let [arg] = args else { return None };
            let [field] = self.aggregate(made).yes()?[..] else { return None };
            let p = &self.program;
            let scope = p.scope_of(p.decl(self.concrete_record(made)?).inner?);
            let one = p.decl(scope.decls().next()?);
            if scope.decls().nth(1).is_some()
                || one.kind != DeclKind::Field
                || one.init != Written::None
                || field.constant
                || !self.is_of(field, "std::string")
                || arg.shape != Shape::Literal
                || !matches!(self.program.expr_kind(arg.expr?), ExprKind::Literal(Literal::Text { wide: false, .. }))
            {
                return None;
            }
            return self.argument_sequence(arg, field, Init::Argument).yes()?.is_certain().then_some(false);
        }
        let (Choice::One { candidate, .. }, Some(id)) =
            self.rank_call(&set, Call::constructor(args, Init::Direct), None)
        else {
            return None;
        };
        let decl = self.program.decl(id);
        if !set.complete
            || decl.kind != DeclKind::Constructor
            || decl.access != Access::Public
            || decl.body.is_none()
            || decl.flags.has(Flags::DELETED)
            || self.program.decl(owner).inner != Some(decl.scope)
            || set.list.iter().any(|one| {
                one.templates != 0 || self.is_constrained(one) || self.types.signature(one.signature).variadic
            })
        {
            return None;
        }
        let sig = self.types.signature(candidate.signature).clone();
        if !alone && (set.list.len() != 1 || sig.params.len() != usize::from(sig.required)) {
            return None;
        }
        let mut text = None;
        for (arg, &param) in args.iter().zip(&sig.params) {
            if !self.argument_sequence(arg, param, Init::Argument).yes()?.is_certain() {
                return None;
            }
            if arg.shape == Shape::Literal && arg.ty == QTy::INT32 && matches!(param, QTy::INT32 | QTy::INT64) {
                continue;
            }
            let wide = match self.program.expr_kind(arg.expr?) {
                ExprKind::Literal(Literal::Text { wide, .. }) if arg.shape == Shape::Literal => wide,
                ExprKind::Name { .. } if alone && args.len() == 1 && arg.shape == Shape::Name => {
                    self.named_text(arg.expr?)?;
                    false
                }
                _ => return None,
            };
            let TyKind::Array(letter, Some(_)) = self.types.kind(arg.ty.id) else { return None };
            let (to, binding) = self.types.referred(param);
            if text.is_some() || arg.place != Place::Object || !letter.constant {
                return None;
            }
            let target = match binding {
                Some(Binding::Lvalue) if to.constant => {
                    self.is_of(to, if wide { "std::wstring" } else { "std::string" })
                        || alone
                            && args.len() == 1
                            && !wide
                            && self.takes_text_pointer(to.without_const(), letter).is_some()
                }
                Some(Binding::Rvalue) if args.len() == 1 && !wide && !to.constant => self.is_of(to, "std::string"),
                None if !wide => {
                    args.len() == 1 && to == QTy::BOOL
                        || self.is_of(to, "std::string")
                        || self.is_of(to, "std::string_view")
                        || self.types.kind(to.id) == TyKind::Pointer(letter)
                }
                _ => false,
            };
            if !target || self.number_of(letter) != Some(if wide { Number::Wchar } else { Number::Char }) {
                return None;
            }
            text = arg.expr;
        }
        let local = self.first_shared_text(name, class, text?, &sig.params)?;
        Some(local || owner != class)
    }

    pub(super) fn late_constructor(&mut self, made: QTy, args: &[Value]) -> Option<Problem> {
        if !args.iter().any(|v| self.owned_class(v.ty).is_some()) {
            return None;
        }
        let class = self.concrete_record(made)?;
        let root = self.constructor_root(made, false)?;
        if !self.bases(root).yes()?.is_empty() {
            return None;
        }
        let set = self.constructors(made);
        let candidate = self.fixed_constructor(&set, args.len())?;
        if root != made && self.program.decl(class).inner != Some(self.program.decl(candidate.decl?).scope) {
            return None;
        }
        let sig = self.types.signature(candidate.signature).clone();
        self.missing_owner_instance(args, sig.params.iter().copied(), false)?;
        let (_, chosen) = self.rank_call(&set, Call::constructor(args, Init::Direct), None);
        (chosen == candidate.decl).then_some(Problem::NoOverload {
            callee: Callee::Type(made),
            member: Symbol::NONE,
            given: args.len() as u16,
        })
    }

    fn fixed_constructor(&self, set: &Overloads, arity: usize) -> Option<Candidate> {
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
            if sig.params.len() != arity {
                continue;
            }
            let decl = self.program.decl(candidate.decl?);
            if decl.kind != DeclKind::Constructor
                || decl.access != Access::Public
                || decl.body.is_none()
                || decl.flags.has(Flags::DELETED)
                || selected.replace(*candidate).is_some()
            {
                return None;
            }
        }
        selected
    }

    fn written_container(&self, node: TypeNodeId, container: &str) -> Option<List> {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let [std, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
        if path.global || std.name != Symbol::STD || std.args.is_some() || self.library.type_name(k) != container {
            return None;
        }
        part.args
    }

    pub(super) fn written_record(&self, node: TypeNodeId) -> Option<DeclId> {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(id) = p.find_path(path, scope, &self.library) else { return None };
        let decl = p.decl(id);
        (!path.global && part.args.is_none() && part.name == decl.name && decl.at < part.at).then_some(id)
    }

    fn record_alternative(&mut self, ty: QTy) -> Option<(DeclId, Number)> {
        let id = self.concrete_record(ty)?;
        let [field] = self.aggregate(ty).yes()?[..] else { return None };
        if !self.has_no_bases_or_conversions(ty) || field.constant {
            return None;
        }
        let p = &self.program;
        let mut members = p.scope_of(p.decl(id).inner?).decls();
        let one = p.decl(members.next()?);
        if members.next().is_some() || one.kind != DeclKind::Field || one.init != Written::None {
            return None;
        }
        Some((id, self.number_of(field)?))
    }

    fn alternative_value(&self, expr: ExprId) -> Option<(DeclId, Number)> {
        let p = &self.program;
        let ExprKind::Construct { ty, args, braces: true } = p.expr_kind(expr) else { return None };
        let arg = p.list(args).next()?;
        let ExprKind::Literal(Literal::Number(number, Some(_))) = p.expr_kind(arg) else { return None };
        (args.len() == 1).then_some((self.written_record(ty)?, number))
    }

    fn single_variant_alias(&self, decl: &Decl) -> Option<List> {
        if decl.kind != DeclKind::Alias {
            return None;
        }
        let tokens = &self.program.tokens;
        let k = tokens.at_offset(decl.at);
        if k == 0 || tokens.name(k) != Some(decl.name) {
            return None;
        }
        let using = tokens.name(k - 1) == Some(Symbol::USING) && tokens.is(k + 1, Op::Assign);
        let typedef = tokens.is(k - 1, Op::Greater) && tokens.is(k + 1, Op::Semicolon);
        if !using && !typedef {
            return None;
        }
        self.written_container(decl.ty?, "std::variant")
    }

    // A conversion anywhere, including through a deduced type, can supply the missing specialization.
    fn isolated_variant(
        &self,
        alias: Option<DeclId>,
        supplied: Option<(DeclId, Number)>,
        unused: Option<(DeclId, Number)>,
    ) -> bool {
        let p = &self.program;
        let Some(name) = p.tokens.names.find("variant") else { return false };
        let count = self.name_count(name);
        let Some(id) = alias else {
            return count == 1
                || count == 2
                    && p.decls
                        .iter()
                        .any(|decl| self.single_variant_alias(decl).is_some() && self.name_count(decl.name) == 1);
        };
        if count != 1 {
            return false;
        }
        let uses = self.name_count(p.decl(id).name);
        if let Some(other) = supplied {
            return uses == 3 && Some(other) == unused;
        }
        uses == 2
            || uses == 3 && self.separate_emplacements(id)
            || uses == 3
                && p.stmts.iter().any(|&(stmt, _)| {
                    let StmtKind::Local(locals) = stmt else { return false };
                    let Some(one) = p.list(locals).next() else { return false };
                    let decl = p.decl(one);
                    let Written::Value(expr) = decl.init else { return false };
                    locals.len() == 1
                        && decl.kind == DeclKind::Variable
                        && p.scope_of(decl.scope).kind == ScopeKind::Block
                        && self.name_count(decl.name) == 1
                        && decl.ty.and_then(|ty| self.written_record(ty)) == Some(id)
                        && self.alternative_value(expr).is_some_and(|other| Some(other) == unused)
                })
    }

    fn variant_arguments(&self, item: TypeNodeId) -> Option<(Option<DeclId>, List)> {
        let p = &self.program;
        let alias = self.written_record(item);
        let variant = if let Some(id) = alias {
            let decl = p.decl(id);
            if decl.scope != Program::FILE
                || !decl.templates.is_empty()
                || !p.scope_of(Program::FILE).named(decl.name).eq([id])
            {
                return None;
            }
            self.single_variant_alias(decl)?
        } else {
            self.written_container(item, "std::variant")?
        };
        (variant.len() == 2).then_some((alias, variant))
    }

    fn vector_of(&self, ty: QTy, name: &str) -> bool {
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return false };
        self.is_of(ty, "std::vector") && matches!(self.types.args(args)[..], [item] if self.is_of(item, name))
    }

    pub(super) fn variant_vector(&self, ty: QTy) -> bool {
        self.vector_of(ty, "std::variant")
    }

    pub(super) fn listed_variant(&mut self, to: QTy, local: &Decl) -> Option<(u32, Problem)> {
        self.variant_sequence(to, local, local.init).or_else(|| self.alternative_supply(to, local))
    }

    fn isolated_variant_field(&self, field: &Decl) -> Option<()> {
        let p = &self.program;
        let class = self.context.class?;
        let owner = p.decl(class);
        let ctor = p.decl(self.context.function?);
        let tokens = &p.tokens;
        let open = tokens.at_offset(owner.at) + 1;
        let end = tokens.partner(open)? + 1;
        let k = tokens.at_offset(field.at);
        if !tokens.is(open, Op::OpenBrace)
            || !tokens.is(end, Op::Semicolon)
            || !tokens.is(k.checked_sub(1)?, Op::Greater)
            || !tokens.is(k + 1, Op::Semicolon)
            || owner.inner != Some(field.scope)
            || p.scope_of(field.scope).decls().take(3).count() != 2
            || ctor.kind != DeclKind::Constructor
            || !ctor.params.is_empty()
            || ctor.inits.len() != 1
            || !matches!(p.stmt_kind(ctor.body?), StmtKind::Block(list) if list.is_empty())
        {
            return None;
        }
        // An object can supply the conversion by decomposition without naming the field.
        let uses = self.name_uses(owner.name);
        match uses.count {
            2 => Some(()),
            3 => {
                let at = tokens.at_offset(uses.last[1]);
                let object = self.decls_named(tokens.name(at + 1)?).next()?;
                (at > end
                    && tokens.is(at + 2, Op::Semicolon)
                    && tokens.get(at + 1).at == object.at
                    && object.kind == DeclKind::Variable
                    && p.scope_of(object.scope).kind == ScopeKind::Block
                    && object.init == Written::None
                    && self.name_count(object.name) == 1
                    && self.written_record(object.ty?) == Some(class))
                .then_some(())
            }
            _ => None,
        }
    }

    pub(super) fn variant_sequence(&mut self, to: QTy, local: &Decl, init: Written) -> Option<(u32, Problem)> {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return None };
        let [element] = self.types.args(args)[..] else { return None };
        if !self.is_of(element, "std::variant")
            || element.constant
            || self.is_open(to)
            || !self.program.stuck.is_empty()
            || to.constant
        {
            return None;
        }
        let p = &self.program;
        let uses = match local.kind {
            DeclKind::Variable if local.init == init => 1,
            DeclKind::Variable if local.init == Written::None => 2,
            DeclKind::Field if local.init == Written::None => {
                self.isolated_variant_field(local)?;
                2
            }
            DeclKind::Function
                if !matches!(local.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
                    && !local.name.is_reserved()
                    && local.flags == Flags::default()
                    && local.params.is_empty()
                    && local.constraint.is_none()
                    && p.tokens.name(p.tokens.at_offset(local.at)) == Some(local.name) =>
            {
                1
            }
            DeclKind::Parameter if local.name != Symbol::NONE => 1,
            _ => return None,
        };
        if self.name_count(local.name) != uses {
            return None;
        }
        let (ty, items, at) = match init {
            Written::Paren(items) if self.is_of(to, "std::vector") => (local.ty?, items, local.at),
            Written::Value(expr) | Written::Braces(expr) => match p.expr_kind(expr) {
                ExprKind::Braces { items, designated: false } => (local.ty?, items, self.start(expr)),
                ExprKind::MemberInit { args, braces: true, path }
                    if local.kind == DeclKind::Field
                        && matches!(p.path(path), [part] if part.name == local.name && part.args.is_none()) =>
                {
                    (local.ty?, args, self.start(expr))
                }
                ExprKind::Construct { ty, args, braces: true } if p.node(local.ty?) == TypeNode::Auto => {
                    (ty, args, self.start(expr))
                }
                _ => return None,
            },
            _ => return None,
        };
        if !(1..=2).contains(&items.len()) {
            return None;
        }
        let scope = if matches!(local.kind, DeclKind::Parameter | DeclKind::Function) {
            let ExprKind::Construct { ty, .. } = p.expr_kind(p.list(items).next()?) else { return None };
            let TypeNode::Named { scope, .. } = p.node(ty) else { return None };
            scope
        } else {
            local.scope
        };
        if !(self.checked_caller(scope, at) || self.variant_vector(to) && self.construction_member(scope).is_some()) {
            return None;
        }
        let ty = match p.node(ty) {
            TypeNode::Reference(inner, Binding::Lvalue) if local.kind == DeclKind::Parameter => {
                let TypeNode::Const(of) = p.node(inner) else { return None };
                of
            }
            TypeNode::Const(inner) => inner,
            _ => ty,
        };
        let kind = ["std::vector", "std::list", "std::deque"].into_iter().find(|name| self.is_of(to, name))?;
        let written = self.written_container(ty, kind)?;
        let item = p.list(written).next()?;
        if self.variant_vector(to)
            && written.len() == 1
            && init == local.init
            && local.kind == DeclKind::Variable
            && matches!(init, Written::Value(expr) if matches!(p.expr_kind(expr), ExprKind::Braces { .. }))
            && !self.context.after_exit
            && self.in_plain_function()
            && matches!(p.expr_kind(p.list(items).next()?), ExprKind::Braces { .. })
        {
            let issue = self.nested_alternatives(to, element, item, local, items)?;
            return Some(self.statement_issue(issue, local.at));
        }
        let args: Vec<Value> = p.list::<ExprId>(items).map(|id| self.values[id.0 as usize]).collect::<Option<_>>()?;
        let set = self.constructors(to);
        if written.len() != 1 || !set.complete {
            return None;
        }
        if matches!(init, Written::Paren(_)) {
            let [count, value] = args.as_slice() else { return None };
            if count.shape != Shape::Literal || count.ty != QTy::INT32 || value.ty == element {
                return None;
            }
            self.missing_alternative(element, item, local, &args[1..])?;
            let Choice::One { candidate, .. } = self.choose(&set, Call::constructor(&args, Init::Direct)) else {
                return None;
            };
            let sig = self.types.signature(candidate.signature);
            let [size, fill] = sig.params[..] else { return None };
            if candidate.templates != 0
                || sig.variadic
                || size != QTy::INT64
                || self.types.referred(fill) != (element.with_const(true), Some(Binding::Lvalue))
            {
                return None;
            }
        } else {
            if args[0].ty == element || self.list_element(to) != Some((element, false)) {
                return None;
            }
            if self.is_of(to, "std::vector") && init == local.init && args[0].ty == QTy::INT32 {
                self.literal_alternatives(item, element, &args)?;
            } else {
                self.alternative_entries(to, element, item, local, &args, &set)?;
            }
        }
        Some((at, Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: args.len() as u16 }))
    }

    fn nested_alternatives(
        &mut self,
        to: QTy,
        element: QTy,
        item: TypeNodeId,
        local: &Decl,
        items: List,
    ) -> Option<(u32, Problem)> {
        if !self.constructors(to).complete || items.len() != 2 || self.list_element(to) != Some((element, false)) {
            return None;
        }
        let p = &self.program;
        let at = self.start(p.list(items).next()?);
        let mut args = Vec::new();
        for entry in p.list(items) {
            let ExprKind::Braces { items, designated: false } = p.expr_kind(entry) else { return None };
            let arg: ExprId = p.list(items).next()?;
            let value = self.values[arg.0 as usize]?;
            if items.len() != 1 || value.place != Place::Temporary || value.ty == element || value.expr != Some(arg) {
                return None;
            }
            args.push(value);
        }
        if args[0].ty == args[1].ty || !args.iter().all(|arg| self.needs_specialization(element, arg)) {
            return None;
        }
        self.missing_alternative(element, item, local, &args)?;
        Some((at, Problem::NoOverload { callee: Callee::Type(element), member: Symbol::NONE, given: 1 }))
    }

    fn alternative_entries(
        &mut self,
        to: QTy,
        element: QTy,
        item: TypeNodeId,
        local: &Decl,
        args: &[Value],
        set: &Overloads,
    ) -> Option<()> {
        self.missing_alternative(element, item, local, args)?;
        match self.choose(set, Call::constructor(args, Init::Braces)) {
            Choice::Nothing => {}
            Choice::One { candidate, .. }
                if self.variant_vector(to)
                    && matches!(args[..], [a, b] if a.ty == b.ty)
                    && self.types.signature(candidate.signature).params[..] == [args[0].ty; 2]
                    && self.record_alternative(args[0].ty).is_some() => {}
            _ => return None,
        }
        Some(())
    }

    fn missing_alternative(&mut self, element: QTy, item: TypeNodeId, local: &Decl, args: &[Value]) -> Option<()> {
        let (alias, variant) = self.variant_arguments(item)?;
        let TyKind::Class(_, parts) = self.types.kind(element.id) else { return None };
        let [left, right] = self.types.args(parts)[..] else { return None };
        if left == right {
            return None;
        }
        let records = [self.record_alternative(left)?, self.record_alternative(right)?];
        let p = &self.program;
        for (node, (id, _)) in p.list(variant).zip(records) {
            if self.written_record(node)? != id {
                return None;
            }
        }
        let mut unused = records.map(Some);
        let mut supplied = None;
        for value in args {
            let expr = value.expr?;
            if value.ty == element {
                let ExprKind::Construct { ty, args, braces: false } = p.expr_kind(expr) else { return None };
                if args.len() != 1 || self.written_record(ty)? != alias? {
                    return None;
                }
                supplied = Some(self.alternative_value(p.list(args).next()?)?);
                continue;
            }
            let k = [left, right].iter().position(|&ty| ty == value.ty)?;
            match (value.shape, value.place) {
                (Shape::Computed, Place::Temporary) if self.alternative_value(expr)? == records[k] => {}
                (Shape::Name, Place::Object) => {
                    let Found::Decl(var) = p.found(expr, &self.library) else { return None };
                    let decl = p.decl(var);
                    if decl.scope != local.scope
                        || decl.kind != DeclKind::Variable
                        || decl.init != Written::None
                        || decl.flags.has(Flags::EXTERN.with(Flags::STATIC))
                        || decl.at >= local.at
                    {
                        return None;
                    }
                    if self.written_record(decl.ty?)? != records[k].0 {
                        return None;
                    }
                }
                _ => return None,
            }
            unused[k] = None;
        }
        self.isolated_variant(alias, supplied, unused[0].or(unused[1])).then_some(())
    }

    fn pair_parameters(&mut self, set: &Overloads, parts: &[QTy], args: &[Value], how: Init) -> Option<()> {
        let Choice::One { candidate, .. } = self.choose(set, Call::constructor(args, how)) else { return None };
        let sig = self.types.signature(candidate.signature);
        (candidate.templates == 0
            && !sig.variadic
            && sig.params.len() == parts.len()
            && sig
                .params
                .iter()
                .zip(parts)
                .all(|(&param, &part)| self.types.referred(param) == (part.with_const(true), Some(Binding::Lvalue))))
        .then_some(())
    }

    pub(super) fn paired_initializer(&mut self, to: QTy, local: &Decl) -> Option<(u32, Problem)> {
        let direct = self.is_of(to, "std::pair");
        if !(direct || self.is_of(to, "std::map") || self.is_of(to, "std::vector")) || to.constant || self.is_open(to) {
            return None;
        }
        let (at, items, how) = match local.init {
            Written::Paren(args) if direct => (local.at, args, Init::Direct),
            Written::Value(expr) => {
                let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return None };
                (self.start(expr), items, Init::Braces)
            }
            _ => return None,
        };
        if !(1..=2).contains(&items.len()) {
            return None;
        }
        let node = local.ty?;
        let (pair, written) = if direct {
            (to, self.written_container(node, "std::pair")?)
        } else {
            let first = self.program.list(items).next()?;
            if !matches!(self.program.expr_kind(first), ExprKind::Braces { .. }) {
                return None;
            }
            let (pair, false) = self.list_element(to)? else { return None };
            if !self.is_of(pair, "std::pair") || !self.constructors(to).complete {
                return None;
            }
            let written = if self.is_of(to, "std::map") {
                self.written_container(node, "std::map")?
            } else {
                let args = self.written_container(node, "std::vector")?;
                self.written_container(self.program.list(args).next()?, "std::pair")?
            };
            (pair, written)
        };
        let mut rows = Vec::new();
        if direct {
            rows.push((at, items));
        } else {
            for expr in self.program.list(items) {
                let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return None };
                rows.push((self.start(expr), items));
            }
        }
        self.pair_rows(pair, written, local, how, &rows)
    }

    fn pair_rows(
        &mut self,
        pair: QTy,
        written: List,
        local: &Decl,
        how: Init,
        rows: &[(u32, List)],
    ) -> Option<(u32, Problem)> {
        let direct = self.written_container(local.ty?, "std::pair").is_some();
        let argument = local.init == Written::None;
        let TyKind::Class(_, parts) = self.types.kind(pair.id) else { return None };
        let [key, value] = self.types.args(parts)[..] else { return None };
        let variant = self.is_of(value, "std::variant");
        let boxed = self.is_of(value, "std::any") || self.is_of(value, "std::optional");
        let text = !direct && self.is_of(key, "std::string") && (variant || boxed);
        if written.len() != 2
            || value.constant
            || self.number_of(key).is_none() && !text
            || !(variant || boxed || !direct && self.is_of(value, "std::shared_ptr"))
            || !self.program.stuck.is_empty()
            || !self.checked_caller(local.scope, local.at)
            || self.name_count(local.name) != if argument { 2 } else { 1 }
        {
            return None;
        }
        let set = self.constructors(pair);
        if !set.complete {
            return None;
        }
        let mut values = Vec::new();
        for &(_, args) in rows {
            if args.len() != 2 {
                return None;
            }
            let first = self.values[self.program.list::<ExprId>(args).next()?.0 as usize]?;
            let second = self.values[self.program.list::<ExprId>(args).nth(1)?.0 as usize]?;
            if text {
                self.text_key(&first, key)?;
            } else if first.ty != key.without_const() || key.constant && !argument {
                return None;
            }
            if first.shape != Shape::Literal || second.ty == value {
                return None;
            }
            self.pair_parameters(&set, &[key, value], &[first, second], how)?;
            values.push(second);
        }
        let item = self.program.list(written).nth(1)?;
        if boxed && how == Init::Braces {
            self.boxed_literals(item, value, &values)?;
        } else if variant && text {
            self.literal_alternatives(item, value, &values)?;
        } else if variant && !text {
            self.missing_alternative(value, item, local, &values)?;
        } else {
            if values.iter().any(|arg| !self.is_of(arg.ty, "std::shared_ptr")) {
                return None;
            }
            self.missing_owner_instance(&values, std::iter::repeat(value), false)?;
        }
        Some((rows.first()?.0, Problem::NoOverload { callee: Callee::Type(pair), member: Symbol::NONE, given: 2 }))
    }

    pub(super) fn construction_member(&self, scope: ScopeId) -> Option<DeclId> {
        let p = &self.program;
        let class = self.context.class?;
        let id = self.context.function?;
        let f = p.decl(id);
        if p.extent != Extent::Whole
            || !p.unread.is_empty()
            || self.instances.querying
            || self.asked != 0
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.behind_return
            || f.live != Live::Always
            || f.body.is_none()
            || !self.bodies.contains_key(&id)
            || !matches!(f.kind, DeclKind::Function | DeclKind::Constructor)
            || !f.templates.is_empty()
            || f.flags != Flags::default()
            || f.constraint.is_some()
            || f.arguments.is_some()
            || self.concrete_record(self.context.this?)? != class
            || p.decl(class).inner != Some(f.scope)
            || !p.bases_of(class).is_empty()
            || p.decl(class).constraint.is_some()
            || !p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| {
                let entry = p.decl(id);
                entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
            })
            || p.reaches(scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            })
        {
            return None;
        }
        Some(id)
    }

    fn member_owner_source(&self, arg: &Value) -> Option<DeclId> {
        let p = &self.program;
        let ExprKind::Call { callee, .. } = p.expr_kind(arg.expr?) else { return None };
        let ExprKind::Name { scope, .. } = p.expr_kind(callee) else { return None };
        self.construction_member(scope)?;
        if arg.place != Place::Temporary || !self.is_of(arg.ty, "std::shared_ptr") {
            return None;
        }
        let source = self.concrete_record(self.owned_class(arg.ty)?)?;
        (self.fresh_shared(arg.expr?)? == source).then_some(source)
    }

    pub(super) fn shared_vector(&self, ty: QTy) -> bool {
        self.vector_of(ty, "std::shared_ptr")
    }

    pub(super) fn late_initializer(&mut self, to: QTy, init: Written, at: u32) -> Option<(u32, Problem)> {
        if to.constant || self.is_open(to) {
            return None;
        }
        let (at, items) = match init {
            Written::Paren(args) if args.len() == 1 && self.is_of(to, "std::unique_ptr") => {
                let expr: ExprId = self.program.list(args).next()?;
                let ExprKind::New { .. } = self.program.expr_kind(expr) else { return None };
                let pointer = self.values[expr.0 as usize]?;
                let TyKind::Pointer(made) = self.types.kind(pointer.ty.id) else { return None };
                let set = self.constructors(to);
                if self.owned_class(to)? != made
                    || !set.complete
                    || !matches!(self.choose(&set, Call::constructor(&[pointer], Init::Direct)), Choice::One { .. })
                {
                    return None;
                }
                return self.late_initializer(pointer.ty, Written::Value(expr), at);
            }
            Written::Paren(args) if self.is_of(to, "std::pair") => (at, args),
            Written::Value(expr) | Written::Braces(expr) => match self.program.expr_kind(expr) {
                ExprKind::New { args: Some(items), braces: false, size: None, .. }
                    if self.values[expr.0 as usize]?.ty == to =>
                {
                    (self.start(expr), items)
                }
                ExprKind::MemberInit { args, braces: true, path }
                    if self.shared_vector(to) && matches!(self.program.path(path), [part] if part.args.is_none()) =>
                {
                    (at, args)
                }
                ExprKind::Construct { args, braces: true, .. }
                    if self.shared_vector(to)
                        && self.program.stuck.is_empty()
                        && self.values[expr.0 as usize]?.ty == to =>
                {
                    (self.start(expr), args)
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
            self.values[id.0 as usize]
                .is_some_and(|v| matches!(v.shape, Shape::Call | Shape::Name) && self.owned_class(v.ty).is_some())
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
                if (self.is_of(to, "std::vector")
                    || self.is_of(element, "std::shared_ptr")
                        && (self.is_of(to, "std::list") || self.is_of(to, "std::deque")))
                    && self.owned_class(element).is_some()
                    && self.list_element(to) == Some((element, false)) =>
            {
                if !args.iter().all(|value| matches!(value.shape, Shape::Call | Shape::Name)) {
                    return None;
                }
                let shared = self.shared_vector(to) && self.program.stuck.is_empty();
                self.missing_owner_instance(&args, std::iter::repeat(element), shared)?;
            }
            [_, _]
                if self.is_of(to, "std::pair") && args.len() == parts.len() && !matches!(init, Written::Braces(_)) =>
            {
                let how = if matches!(init, Written::Paren(_)) { Init::Direct } else { Init::Braces };
                self.pair_parameters(&set, &parts, &args, how)?;
                self.missing_owner_instance(&args, parts.iter().copied(), false)?;
            }
            _ => return None,
        }
        Some((at, Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: args.len() as u16 }))
    }
}

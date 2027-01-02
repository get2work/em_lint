use super::{
    Access, Binding, Call, Callee, Choice, Decl, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Init, LibraryName,
    List, Literal, Live, Number, Op, Overloads, Place, Problem, Program, QTy, ScopeKind, Shape, StmtKind, Symbol,
    TyKind, TypeNode, TypeNodeId, Typer, Value, Written,
};
use crate::base::{HashMap, HashSet};

#[derive(Default)]
pub(in crate::model::typer) struct Supply {
    pub(super) shared: HashMap<DeclId, Shared>,
    pub(super) factories: HashSet<u32>,
    pub(super) text_boxes: HashSet<TypeNodeId>,
    names: HashMap<Symbol, Vec<ExprId>>,
    parent: HashMap<ExprId, ExprId>,
    ranges: HashMap<ExprId, DeclId>,
    folds_only: bool,
    readers: HashMap<DeclId, Vec<Reader>>,
}

#[derive(Default)]
pub(super) struct Shared {
    pub first: Option<ExprId>,
    pub ordinary: bool,
    pub paired: bool,
    pub unknown: bool,
}

#[derive(Clone, Copy)]
struct Reader {
    function: DeclId,
    param: DeclId,
    vector: bool,
}

impl Typer {
    pub(in crate::model::typer) fn supply_visit(&self) -> bool {
        self.in_plain_function()
            && self.context.function.is_some_and(|id| {
                let f = self.program.decl(id);
                f.flags == Flags::default() && f.constraint.is_none() && f.arguments.is_none()
            })
            && self.context.in_body_prefix
            && !self.context.after_exit
            && !self.context.behind_return
            && !self.instances.querying
            && self.instances.active_default.is_none()
            && self.instances.element.is_none()
            && self.asked == 0
            && self.program.stuck.is_empty()
    }

    pub(super) fn shared_local(&self, arg: ExprId) -> Option<ExprId> {
        if !self.supply_visit() {
            return None;
        }
        let p = &self.program;
        let body = p.decl(self.context.function?).body?;
        let StmtKind::Local(locals) = self.direct_statement(body, self.start(arg))? else { return None };
        let local = p.decl(p.list(locals).next()?);
        let Written::Value(expr) = local.init else { return None };
        let ExprKind::Call { args, .. } = p.expr_kind(expr) else { return None };
        (locals.len() == 1 && p.list::<ExprId>(args).any(|id| id == arg)).then_some(expr)
    }

    pub(super) fn conversion_input(&self, value: &Value, to: QTy) -> Option<ExprId> {
        let expr = value.expr?;
        (self.values[expr.0 as usize] == Some(*value) && !self.is_open(value.ty) && !self.is_open(to) && value.ty != to)
            .then_some(expr)
    }

    pub(super) fn text_input(&self, value: &Value, to: QTy) -> Option<ExprId> {
        let expr = self.conversion_input(value, to)?;
        let TyKind::Array(letter, Some(_)) = self.types.kind(value.ty.id) else { return None };
        (value.shape == Shape::Literal
            && value.place == Place::Object
            && letter == QTy::number(Number::Char).with_const(true)
            && matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. })))
        .then_some(expr)
    }

    fn isolated_text_box(&self, locals: List) -> Option<TypeNodeId> {
        let p = &self.program;
        let id = p.list(locals).next()?;
        let decl = p.decl(id);
        let Written::Value(init) = decl.init else { return None };
        if locals.len() != 1
            || decl.kind != DeclKind::Variable
            || decl.live != Live::Always
            || decl.flags != Flags::default()
            || p.scope_of(decl.scope).kind != ScopeKind::Block
            || !p.scope_of(decl.scope).named(decl.name).eq([id])
            || self.name_count(decl.name) != 1
        {
            return None;
        }
        let node = match p.expr_kind(init) {
            ExprKind::Literal(Literal::Text { wide: false, .. }) => decl.ty?,
            ExprKind::Braces { items, designated: false } => {
                let mut args = p.list(items);
                let node = if let Some(parts) = self.written_container(decl.ty?, "std::vector") {
                    if parts.len() != 1 || items.is_empty() {
                        return None;
                    }
                    p.list(parts).next()?
                } else {
                    let parts = self.written_container(decl.ty?, "std::pair")?;
                    if parts.len() != 2
                        || items.len() != 2
                        || !matches!(p.expr_kind(args.next()?), ExprKind::Literal(Literal::Number(..)))
                    {
                        return None;
                    }
                    p.list(parts).nth(1)?
                };
                if !args.all(|id| matches!(p.expr_kind(id), ExprKind::Literal(Literal::Text { wide: false, .. }))) {
                    return None;
                }
                node
            }
            _ => return None,
        };
        let parts = self.written_container(node, "std::optional")?;
        (parts.len() == 1 && self.written_library_type(p.list(parts).next()?, "std::string")).then_some(node)
    }

    fn variant_reader(&self, function: DeclId) -> Option<(DeclId, Reader)> {
        let p = &self.program;
        let f = p.decl(function);
        if f.kind != DeclKind::Function
            || f.scope != Program::FILE
            || f.body.is_none()
            || f.flags != Flags::default()
            || f.constraint.is_some()
            || !f.templates.is_empty()
            || f.arguments.is_some()
        {
            return None;
        }
        let param = p.list(f.params).next()?;
        let decl = p.decl(param);
        let TypeNode::Reference(inner, Binding::Lvalue) = p.node(decl.ty?) else { return None };
        let TypeNode::Const(ty) = p.node(inner) else { return None };
        let (item, vector) = match self.written_container(ty, "std::vector") {
            Some(parts) if parts.len() == 1 => (p.list(parts).next()?, true),
            _ => (ty, false),
        };
        let alias = self.written_record(item)?;
        (decl.kind == DeclKind::Parameter && decl.init == Written::None && p.decl(alias).kind == DeclKind::Alias)
            .then_some((alias, Reader { function, param, vector }))
    }

    pub(in crate::model::typer) fn unread_folds(&self) -> bool {
        self.shared_sources().folds_only
    }

    pub(super) fn shared_sources(&self) -> &Supply {
        self.shared_sources.get_or_init(|| {
            let p = &self.program;
            let folds_only = p.unread.iter().all(|&(start, end)| {
                start + 1 == end
                    && p.tokens.is(start, Op::Ellipsis)
                    && p.tokens.is(start.saturating_sub(1), Op::Comma)
                    && p.tokens.is(end, Op::CloseParen)
            });
            let mut index = Supply { folds_only, ..Supply::default() };
            let factory = p.tokens.names.find("make_shared");
            let variants = p.tokens.names.find("variant").is_some();
            let boxes = p.tokens.names.find("optional").is_some();
            for (i, &(kind, _)) in p.exprs.iter().enumerate() {
                let expr = ExprId(i as u32);
                match kind {
                    ExprKind::Name { path, .. } if variants => {
                        if let [part] = p.path(path) {
                            index.names.entry(part.name).or_default().push(expr);
                        }
                    }
                    ExprKind::Call { callee, args } => {
                        if variants {
                            index.parent.insert(callee, expr);
                            if let Some(first) = p.list(args).next() {
                                index.parent.insert(first, expr);
                            }
                        }
                        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { continue };
                        let [_, part] = p.path(path) else { continue };
                        if Some(part.name) != factory {
                            continue;
                        }
                        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { continue };
                        let Some((class, _)) = self.factory_type(callee) else { continue };
                        let owner = p.decl(class);
                        if self.library.function_name(k) != "std::make_shared"
                            || owner.kind != DeclKind::Class
                            || owner.scope != Program::FILE
                            || !owner.templates.is_empty()
                            || !p.scope_of(Program::FILE).named(owner.name).eq([class])
                        {
                            continue;
                        }
                        let shared = index.shared.entry(class).or_default();
                        if !index.factories.insert(part.at) || self.shared_slots(args, shared).is_none() {
                            shared.unknown = true;
                        }
                    }
                    ExprKind::Member { base, arrow: false, .. }
                    | ExprKind::Index { base, .. }
                    | ExprKind::Unary { op: Op::Amp, value: base, .. }
                    | ExprKind::Assign { op: Op::Assign, target: base, .. }
                        if variants =>
                    {
                        index.parent.insert(base, expr);
                    }
                    _ => {}
                }
            }
            for &(stmt, _) in &p.stmts {
                match stmt {
                    StmtKind::Local(locals) if boxes => index.text_boxes.extend(self.isolated_text_box(locals)),
                    StmtKind::Each { range, bindings: false, locals, .. } if locals.len() == 1 => {
                        if let Some(id) = p.list(locals).next() {
                            index.ranges.insert(range, id);
                        }
                    }
                    _ => {}
                }
            }
            if variants {
                for k in 0..p.decls.len() {
                    if let Some((alias, reader)) = self.variant_reader(DeclId(k as u32)) {
                        index.readers.entry(alias).or_default().push(reader);
                    }
                }
            }
            index
        })
    }

    pub(super) fn shared_reference_head(&mut self, class: DeclId, set: &Overloads) -> Option<()> {
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        if !set.complete
            || one.templates != 1
            || one.first != 0
            || self.is_constrained(&one)
            || !self.is_head_certain(id)
        {
            return None;
        }
        let p = &self.program;
        let decl = p.decl(id);
        let template = p.decl(p.list(decl.templates).next()?);
        let sig = self.types.signature(one.signature);
        let [param] = sig.params[..] else { return None };
        let (ty, binding) = self.types.referred(param);
        (p.decl(class).inner == Some(decl.scope)
            && p.bases_of(class).is_empty()
            && decl.kind == DeclKind::Constructor
            && decl.access == Access::Public
            && decl.flags == Flags::default()
            && decl.body.is_some()
            && !decl.inits.is_empty()
            && template.kind == DeclKind::TypeParameter
            && !template.flags.has(Flags::PACK)
            && sig.required == 1
            && !sig.variadic
            && self.types.kind(ty.id) == TyKind::Parameter(0)
            && matches!((binding, ty.constant), (Some(Binding::Lvalue), true) | (Some(Binding::Rvalue), false)))
        .then_some(())
    }

    fn written_source(&self, expr: ExprId, alternatives: &[QTy]) -> Option<QTy> {
        let p = &self.program;
        let arg = match p.expr_kind(expr) {
            ExprKind::Construct { ty, args, braces: true } => {
                if !p.list(args).all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..)))) {
                    return None;
                }
                let id = self.written_record(ty)?;
                alternatives.iter().find(|&&alt| self.concrete_record(alt) == Some(id)).copied()?
            }
            ExprKind::Construct { ty, args, braces: false }
                if args.len() == 1
                    && self.written_library_type(ty, "std::string")
                    && matches!(
                        p.expr_kind(p.list(args).next()?),
                        ExprKind::Literal(Literal::Text { wide: false, .. })
                    ) =>
            {
                alternatives.iter().find(|&&alt| self.is_of(alt, "std::string")).copied()?
            }
            ExprKind::Literal(Literal::Number(n, Some(_))) => QTy::number(n),
            _ => return None,
        };
        alternatives.contains(&arg).then_some(arg)
    }

    fn variant_uses(
        &self,
        local: DeclId,
        alias: DeclId,
        alternatives: &[QTy],
        missing: &mut HashSet<QTy>,
    ) -> Option<()> {
        let p = &self.program;
        let index = self.shared_sources();
        let mut objects = vec![(local, true)];
        let reader = match index.readers.get(&alias).map(Vec::as_slice) {
            None => None,
            Some(&[reader]) => {
                let f = p.decl(reader.function);
                if f.name.is_reserved()
                    || matches!(f.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
                    || !p.scope_of(Program::FILE).named(f.name).eq([reader.function])
                    || p.may_find_by_argument(f.name, None)
                {
                    return None;
                }
                objects.push((reader.param, reader.vector));
                Some(reader)
            }
            _ => return None,
        };
        if self.name_count(p.decl(alias).name) != 2 + usize::from(reader.is_some()) {
            return None;
        }
        let mut calls = HashSet::default();
        let mut uses = HashMap::default();
        let mut ranged = false;
        while let Some((id, vector)) = objects.pop() {
            let decl = p.decl(id);
            let count = uses.entry(decl.name).or_insert(0usize);
            *count += 1;
            for &expr in index.names.get(&decl.name).into_iter().flatten() {
                if p.found(expr, &self.library) != Found::Decl(id) {
                    continue;
                }
                *count += 1;
                if let Some(&part) = index.ranges.get(&expr) {
                    let TypeNode::Reference(inner, Binding::Lvalue) = p.node(p.decl(part).ty?) else { return None };
                    let TypeNode::Const(inner) = p.node(inner) else { return None };
                    if ranged || id != local || p.node(inner) != TypeNode::Auto {
                        return None;
                    }
                    ranged = true;
                    objects.push((part, false));
                    continue;
                }
                let mut parent = *index.parent.get(&expr)?;
                let indexed = vector
                    && matches!(p.expr_kind(parent), ExprKind::Index { base, args } if base == expr && args.len() == 1);
                let item = if indexed || matches!(p.expr_kind(parent), ExprKind::Unary { op: Op::Amp, .. }) {
                    let item = parent;
                    parent = *index.parent.get(&item)?;
                    item
                } else {
                    expr
                };
                match p.expr_kind(parent) {
                    ExprKind::Call { callee, args } if p.list::<ExprId>(args).next()? == item => {
                        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
                        let sequence = vector && !indexed;
                        match p.path(path) {
                            [part] if part.args.is_none() && reader?.vector == sequence => {
                                let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
                                if ids[..] != [reader?.function] || !calls.insert(part.at) {
                                    return None;
                                }
                            }
                            [std, part]
                                if std.name == Symbol::STD
                                    && !sequence
                                    && args.len() == 1
                                    && part.args?.len() == 1
                                    && std.args.is_none()
                                    && matches!(
                                        p.tokens.names.text(part.name),
                                        "get" | "get_if" | "holds_alternative"
                                    )
                                    && p.scope_of(Program::FILE).named(Symbol::STD).next().is_none() => {}
                            _ => return None,
                        }
                    }
                    ExprKind::Member { path, .. } => {
                        let [part] = p.path(path) else { return None };
                        let ExprKind::Call { callee, args } = p.expr_kind(*index.parent.get(&parent)?) else {
                            return None;
                        };
                        if callee != parent || part.args.is_some() {
                            return None;
                        }
                        match p.tokens.names.text(part.name) {
                            "index" if !vector && args.is_empty() => {}
                            "push_back" if id == local && !indexed && args.len() == 1 => {
                                missing.remove(&self.written_source(p.list(args).next()?, alternatives)?);
                            }
                            _ => return None,
                        }
                    }
                    ExprKind::Assign { value, .. } if id == local && indexed => {
                        missing.remove(&self.written_source(value, alternatives)?);
                    }
                    _ => return None,
                }
            }
        }
        if let Some(reader) = reader {
            if calls.len() + 1 != self.name_count(p.decl(reader.function).name) {
                return None;
            }
        }
        uses.into_iter().all(|(name, count)| self.name_count(name) == count).then_some(())
    }

    pub(super) fn alternative_supply(&mut self, to: QTy, local: &Decl) -> Option<(u32, Problem)> {
        if !self.variant_vector(to)
            || !self.supply_visit()
            || local.flags != Flags::default()
            || !self.checked_caller(local.scope, local.at)
            || self.is_open(to)
        {
            return None;
        }
        let Written::Value(expr) = local.init else { return None };
        let p = &self.program;
        let ExprKind::Braces { items, designated: false } = p.expr_kind(expr) else { return None };
        let written = self.written_container(local.ty?, "std::vector")?;
        let alias = self.written_record(p.list(written).next()?)?;
        let decl = p.decl(alias);
        let variant = self.single_variant_alias(decl)?;
        let id = p.scope_of(local.scope).named(local.name).next()?;
        if items.len() < 2
            || written.len() != 1
            || p.decl(id).at != local.at
            || decl.scope != Program::FILE
            || !decl.templates.is_empty()
            || !p.scope_of(Program::FILE).named(decl.name).eq([alias])
            || !matches!(self.name_count(decl.name), 2 | 3)
            || self.name_count(p.tokens.names.find("variant")?) != 1
            || !self.constructors(to).complete
        {
            return None;
        }
        let (element, false) = self.list_element(to)? else { return None };
        let TyKind::Class(_, parts) = self.types.kind(element.id) else { return None };
        let alternatives = self.types.args(parts).clone();
        let numeric = matches!(alternatives[..], [QTy::INT32, n, s] if self.number_of(n) == Some(Number::Float64) && self.is_of(s, "std::string"));
        if variant.len() != alternatives.len() || alternatives.iter().any(|t| t.constant) || element.constant {
            return None;
        }
        if !numeric {
            let [left, right] = alternatives[..] else { return None };
            if left == right {
                return None;
            }
            for (i, &alt) in alternatives.iter().enumerate() {
                let class = self.concrete_record(alt)?;
                let p = &self.program;
                if self.written_record(p.list(variant).nth(i)?)? != class
                    || !p.scope_of(p.decl(class).inner?).decls().all(|field| {
                        let d = p.decl(field);
                        d.kind == DeclKind::Field && d.init == Written::None && d.flags == Flags::default()
                    })
                    || !self.has_no_bases_or_conversions(alt)
                {
                    return None;
                }
                let fields = self.aggregate(alt).yes()?;
                if fields.is_empty() || !fields.iter().all(|&t| !t.constant && self.number_of(t).is_some()) {
                    return None;
                }
            }
        }
        let mut needed = HashSet::default();
        let values: Vec<_> =
            self.program.list::<ExprId>(items).map(|id| self.values[id.0 as usize]).collect::<Option<_>>()?;
        for value in &values {
            let arg = self.conversion_input(value, element)?;
            if value.place != Place::Temporary
                || self.written_source(arg, &alternatives)? != value.ty
                || !self.needs_specialization(element, value)
            {
                return None;
            }
            needed.insert(value.ty);
        }
        if numeric && values.first()?.ty != QTy::INT32 {
            return None;
        }
        let set = self.constructors(to);
        if !matches!(
            self.choose(&set, Call::constructor(&values, Init::Braces)),
            Choice::Nothing | Choice::Count { .. }
        ) {
            return None;
        }
        self.variant_uses(id, alias, &alternatives, &mut needed)?;
        (!needed.is_empty()).then_some((
            self.start(expr),
            Problem::NoOverload {
                callee: Callee::Type(to),
                member: Symbol::NONE,
                given: u16::try_from(items.len()).ok()?,
            },
        ))
    }

    pub(in crate::model::typer) fn unsupplied_slot(&mut self, arg: &Value, to: QTy, node: TypeNodeId) -> Option<()> {
        if !self.supply_visit() || to.constant {
            return None;
        }
        let expr = self.conversion_input(arg, to)?;
        if self.is_of(to, "std::optional") {
            return self.boxed_literals(node, to, &[*arg]);
        }
        let written = self.written_container(node, "std::variant")?;
        let TyKind::Class(_, parts) = self.types.kind(to.id) else { return None };
        let [left, right] = self.types.args(parts)[..] else { return None };
        (left == QTy::INT32
            && arg.ty == left
            && !right.constant
            && self.is_of(right, "std::string")
            && self.is_of(to, "std::variant")
            && written.len() == 2
            && self.written_library_type(self.program.list(written).nth(1)?, "std::string")
            && self.name_count(self.program.tokens.names.find("variant")?) == 1
            && matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(Number::Int32, Some(_))))
            && self.needs_specialization(to, arg))
        .then_some(())
    }

    pub(in crate::model::typer) fn isolated_record(&self, class: DeclId, uses: usize) -> bool {
        let p = &self.program;
        let decl = p.decl(class);
        let open = p.tokens.at_offset(decl.at) + 1;
        self.name_count(decl.name) == uses
            && p.tokens.is(open, Op::OpenBrace)
            && p.tokens.partner(open).is_some_and(|end| p.tokens.is(end + 1, Op::Semicolon))
    }

    pub(in crate::model::typer) fn factory_slot(&mut self, made: QTy, callee: ExprId, arg: &Value) -> Option<Problem> {
        let class = self.concrete_record(made)?;
        if self.factory_type(callee)?.0 != class
            || !self.program.bases_of(class).is_empty()
            || !self.isolated_record(class, 3)
        {
            return None;
        }
        let set = self.constructors(made);
        let ctor = self.fixed_constructor(&set, 1)?;
        let decl = self.program.decl(ctor.decl?);
        let param = self.program.decl(self.program.list(decl.params).next()?);
        let [to] = self.types.signature(ctor.signature).params[..] else { return None };
        if set.list.len() != 1 || self.name_count(param.name) != 1 || !self.is_of(to, "std::variant") {
            return None;
        }
        self.unsupplied_slot(arg, to, param.ty?)?;
        Some(Problem::NoOverload { callee: Callee::Type(made), member: Symbol::NONE, given: 1 })
    }

    pub(in crate::model::typer) fn conversion_issue(&mut self, issue: (u32, Problem), site: u32) -> (u32, Problem) {
        self.conversion_sites.insert(issue.0);
        self.statement_issue(issue, site)
    }
}

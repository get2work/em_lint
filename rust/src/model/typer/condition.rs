use super::constant::{is_true, Typed};
use super::{Context, Place, Shape, Typer, Use, Value};
use crate::model::library::LibraryName;
use crate::model::parse::Parser;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{
    Constant, ExprId, ExprKind, List, Literal, Part, Path, StmtId, StmtKind, TypeNode, TypeNodeId,
};
use crate::model::tokens::TokenKind;
use crate::model::types::{ArgsId, Binding, Candidate, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const DEPTH: u32 = 24;
/// Concepts that use each other can multiply the work.
const STEPS: u32 = 200_000;

fn of_bool(value: bool) -> Typed {
    (Constant::Int(value.into()), Number::Bool)
}

fn both(left: Option<bool>, right: impl FnOnce() -> Option<bool>) -> Option<bool> {
    match left {
        Some(false) => Some(false),
        Some(true) => right(),
        None => right().filter(|&right| !right),
    }
}

struct Mark {
    exprs: usize,
    types: usize,
    parts: usize,
    lists: usize,
    unread: usize,
}

const LIBRARY_SIZES: &[(&str, u64, u64)] = &[
    ("color", 4, 1),
    ("std::map", 24, 8),
    ("std::shared_ptr", 16, 8),
    ("std::string", 24, 8),
    ("std::string_view", 16, 8),
    ("std::unique_ptr", 16, 8),
    ("std::unordered_map", 40, 8),
    ("std::vector", 24, 8),
    ("std::weak_ptr", 16, 8),
    ("vec2", 16, 8),
    ("vec3", 24, 8),
    ("vec4", 32, 8),
];

impl Typer {
    pub(super) fn known_condition(&mut self, expr: ExprId) -> Option<Typed> {
        if self.asked >= DEPTH || self.condition_steps >= STEPS {
            return None;
        }
        self.asked += 1;
        self.condition_steps += 1;
        let result = match self.program.expr_kind(expr) {
            ExprKind::Name { path, scope } => self.named_condition(path, scope, None),
            ExprKind::SizeOf => self.written_size_of(expr),
            ExprKind::Requires { items, .. } => self.requirements(expr, items).map(of_bool),
            _ => None,
        };
        self.asked -= 1;
        result
    }

    pub(super) fn holds(&mut self, expr: ExprId) -> Option<bool> {
        match self.program.expr_kind(expr) {
            ExprKind::Binary { op: Op::And, left, right } => {
                let left = self.holds(left);
                both(left, || self.holds(right))
            }
            ExprKind::Binary { op: Op::Or, left, right } => match self.holds(left) {
                Some(true) => Some(true),
                Some(false) => self.holds(right),
                None => self.holds(right).filter(|&right| right),
            },
            ExprKind::Unary { op: Op::Not, value, postfix: false } => self.holds(value).map(|value| !value),
            _ => self.constant(expr).map(is_true),
        }
    }

    pub(super) fn satisfied(&mut self, one: &Candidate, args: ArgsId) -> Option<bool> {
        let Some(id) = one.decl else { return Some(true) };
        let decl = *self.program.decl(id);
        let class = self.program.scope_of(decl.scope).owner;
        let context = Context { live: Live::Always, class, arguments: Some(args), ..Context::default() };
        self.within(context, |typer| typer.satisfied_here(&decl))
    }

    pub fn fulfills(&mut self, class: QTy, decl: &Decl) -> Option<bool> {
        let TyKind::Class(_, args) = self.types.kind(class.id) else { return None };
        let context = Context { live: Live::Always, arguments: Some(args), ..Context::default() };
        self.within(context, |typer| typer.satisfied_here(decl))
    }

    pub(super) fn satisfied_here(&mut self, decl: &Decl) -> Option<bool> {
        let mut result = Some(true);
        for param in self.program.list::<DeclId>(decl.templates).collect::<Vec<_>>() {
            let own = *self.program.decl(param);
            if let Some(constraint) = own.constraint {
                let ExprKind::Name { path, scope } = self.program.expr_kind(constraint) else { return None };
                let given = self.template_parameter_type(param, scope);
                let given = self.for_instance(given);
                let holds = if own.flags.has(Flags::PACK) || self.is_open(given) {
                    None
                } else {
                    self.named_condition(path, scope, Some(given)).map(|(value, _)| is_true(value))
                };
                result = both(result, || holds);
            }
        }
        if let Some(constraint) = decl.constraint {
            let holds = self.holds(constraint);
            result = both(result, || holds);
        }
        let templates: Vec<DeclId> = self.program.list(decl.templates).collect();
        let nodes = templates.into_iter().map(|id| *self.program.decl(id)).chain([*decl]).collect::<Vec<_>>();
        for test in nodes.iter().filter_map(|one| self.enabling_condition(one)).collect::<Vec<_>>() {
            let holds = self.holds_node(test);
            result = both(result, || holds);
        }
        result
    }

    pub(super) fn first_enabling(&self, decl: &Decl) -> Option<usize> {
        self.program
            .list::<DeclId>(decl.templates)
            .position(|id| self.enabling_condition(self.program.decl(id)).is_some())
    }

    fn enabling_condition(&self, decl: &Decl) -> Option<TypeNodeId> {
        let may_hold = matches!(decl.kind, DeclKind::Function | DeclKind::TypeParameter | DeclKind::ValueParameter);
        let TypeNode::Named { path, .. } = self.program.node(decl.ty.filter(|_| may_hold)?) else { return None };
        let text = |part: &Part| self.program.tokens.names.text(part.name);
        let (space, name, wanted) = match self.program.path(path) {
            &[space, name] => (space, name, "enable_if_t"),
            [space, name, ty] if text(ty) == "type" => (*space, *name, "enable_if"),
            _ => return None,
        };
        let is_condition = space.name == Symbol::STD && text(&name) == wanted;
        self.program.list(name.args.filter(|_| is_condition)?).next()
    }

    fn holds_node(&mut self, node: TypeNodeId) -> Option<bool> {
        match self.program.node(node) {
            TypeNode::Value(test) => self.holds(test),
            TypeNode::Named { path, scope } => self.named_condition(path, scope, None).map(|(value, _)| is_true(value)),
            _ => None,
        }
    }

    pub(super) fn refused_auto(&mut self, lambda: DeclId, args: &[Value]) -> Option<QTy> {
        let decl = *self.program.decl(lambda);
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        if params.len() != args.len() || !decl.templates.is_empty() {
            return None;
        }
        params.into_iter().zip(args).find_map(|(param, arg)| {
            let (path, scope) = self.auto_constraint(param)?;
            let node = self.program.decl(param).ty?;
            let ty = self.auto_behind(node, arg);
            (self.auto_holds(path, scope, ty) == Some(false)).then_some(ty)
        })
    }

    pub(super) fn pack_refuses(&mut self, decl: &Decl, args: &[Value]) -> Option<Option<QTy>> {
        let templates: Vec<DeclId> = self.program.list(decl.templates).collect();
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let is_pack = |id: DeclId| self.program.decl(id).flags.has(Flags::PACK);
        let (&[.., pack], Some((&last, fixed))) = (&templates[..], params.split_last()) else { return None };
        if templates.iter().filter(|&&id| is_pack(id)).count() != 1
            || !is_pack(pack)
            || !is_pack(last)
            || fixed.iter().any(|&param| is_pack(param))
        {
            return None;
        }
        let node = *self.program.expanded.get(&self.program.decl(last).ty?)?;
        let head = self.program.decl(pack).constraint;
        for arg in args.get(fixed.len()..)? {
            let ty = self.pack_element(node, arg);
            if self.is_open(ty) {
                return None;
            }
            if let Some(head) = head {
                let ExprKind::Name { path, scope } = self.program.expr_kind(head) else { return None };
                if self.auto_holds(path, scope, ty) == Some(false) {
                    return Some(Some(ty));
                }
            }
            let around = self.pack_type.replace(ty);
            let holds = decl.constraint.map_or(Some(true), |test| self.fold_holds(test));
            self.pack_type = around;
            if holds == Some(false) {
                return Some(Some(ty));
            }
        }
        None
    }

    pub(super) fn refused_pack(&mut self, callee: ExprId, args: &[Value]) -> Option<QTy> {
        if !self.has_constraints() {
            return None;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
        let &[id] = &list[..] else { return None };
        let decl = *self.program.decl(id);
        let is_only = self.program.scope_of(decl.scope).named(decl.name).count() == 1;
        let explicit = matches!(self.program.expr_kind(callee), ExprKind::Name { path, .. }
            if self.program.path(path).last().is_some_and(|part| part.args.is_some()));
        let is_elsewhere = |arg: &Value| self.space_of(arg.ty).is_some_and(|space| space != decl.scope);
        if !is_only || explicit || args.iter().any(is_elsewhere) {
            return None;
        }
        self.pack_refuses(&decl, args)?
    }

    /// `template<std::integral... T> int64 total(T... all)`: here the concept is read as the type of values.
    pub(super) fn takes_values(&mut self, callee: ExprId) -> bool {
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        let [id] = list[..] else { return false };
        let decl = *self.program.decl(id);
        let (Some(pack), Some(last)) =
            (self.program.list::<DeclId>(decl.templates).last(), self.program.list::<DeclId>(decl.params).last())
        else {
            return false;
        };
        let pack = *self.program.decl(pack);
        let is_std = |node| {
            matches!(self.program.node(node), TypeNode::Named { path, .. }
                if matches!(self.program.path(path), [space, name] if space.name == Symbol::STD
                    && crate::model::parse::CONCEPTS.contains(&self.program.tokens.names.text(name.name))))
        };
        let is_element = |node: &TypeNodeId| {
            matches!(self.program.node(*node), TypeNode::Named { path, .. }
                if matches!(self.program.path(path), [name] if name.name == pack.name))
        };
        decl.templates.len() == 1
            && pack.kind == DeclKind::ValueParameter
            && pack.flags.has(Flags::PACK)
            && pack.ty.is_some_and(is_std)
            && self.program.decl(last).ty.and_then(|node| self.program.expanded.get(&node)).is_some_and(is_element)
    }

    fn pack_element(&mut self, node: TypeNodeId, arg: &Value) -> QTy {
        let is_const = |of| matches!(self.program.node(of), TypeNode::Const(_));
        let is_array = matches!(self.types.kind(arg.ty.id), TyKind::Array(..));
        match self.program.node(node) {
            TypeNode::Named { .. } => self.decayed_type(arg.ty).without_const(),
            TypeNode::Reference(of, Binding::Lvalue) if is_const(of) && !is_array => arg.ty.without_const(),
            _ => QTy::UNKNOWN,
        }
    }

    fn fold_holds(&mut self, test: ExprId) -> Option<bool> {
        let tokens = &self.program.tokens;
        let open = tokens.at_offset(self.program.expr_span(test).start);
        let close = tokens.partner(open).filter(|_| tokens.is(open, Op::OpenParen))?;
        if close < open + 4 || !tokens.is(close - 1, Op::Ellipsis) || !tokens.is(close - 2, Op::And) {
            return None;
        }
        let scope = *self.program.homes.get(&test)?;
        self.read_more(open + 1, close - 2, scope, |parser| Some(parser.expression()), |typer, one| typer.holds(one))?
    }

    fn has_constraints(&self) -> bool {
        *self.has_constraints.get_or_init(|| {
            let is_bound =
                |decl: &Decl| decl.constraint.is_some() && !matches!(decl.kind, DeclKind::Assert | DeclKind::Concept);
            !self.program.constrained.is_empty()
                || ["enable_if_t", "enable_if"].iter().any(|name| self.program.tokens.names.find(name).is_some())
                || self.program.decls.iter().any(is_bound)
        })
    }

    pub(super) fn is_constrained(&self, one: &Candidate) -> bool {
        self.has_constraints()
            && one.decl.is_some_and(|decl| {
                let decl = self.program.decl(decl);
                let is_bound = |param: DeclId| self.program.decl(param).constraint.is_some();
                decl.constraint.is_some()
                    || self.enabling_condition(decl).is_some()
                    || self.first_enabling(decl).is_some()
                    || self.program.list(decl.templates).any(is_bound)
                    || self.program.list::<DeclId>(decl.params).any(|param| self.auto_constraint(param).is_some())
            })
    }

    pub(super) fn auto_constraint(&self, param: DeclId) -> Option<(Path, ScopeId)> {
        let mut node = self.program.decl(param).ty?;
        loop {
            node = match self.program.node(node) {
                TypeNode::Auto => return self.program.constrained.get(&node).copied(),
                TypeNode::Const(of) | TypeNode::Pointer(of) | TypeNode::Reference(of, _) => of,
                _ => return None,
            };
        }
    }

    pub(super) fn auto_holds(&mut self, path: Path, scope: ScopeId, ty: QTy) -> Option<bool> {
        if self.is_open(ty) {
            return None;
        }
        let context = Context { live: Live::Always, ..Context::default() };
        self.within(context, |typer| typer.named_condition(path, scope, Some(ty))).map(|(value, _)| is_true(value))
    }

    pub(super) fn auto_behind(&mut self, node: TypeNodeId, arg: &Value) -> QTy {
        match self.program.node(node) {
            TypeNode::Auto | TypeNode::Const(_) => self.decayed_type(arg.ty).without_const(),
            TypeNode::Reference(of, _) => match self.program.node(of) {
                TypeNode::Const(_) => arg.ty.without_const(),
                TypeNode::Auto if self.number_of(arg.ty).is_none() => QTy::UNKNOWN,
                _ => QTy::UNKNOWN,
            },
            _ => QTy::UNKNOWN,
        }
    }

    fn named_condition(&mut self, path: Path, scope: ScopeId, first: Option<QTy>) -> Option<Typed> {
        let parts = self.program.path(path).to_vec();
        let last = *parts.last()?;
        if let Some(written) = parts.len().checked_sub(2).and_then(|k| parts[k].args) {
            let of = Path { end: path.end - 1, ..path };
            if let Found::Decl(class) = self.program.find_path(of, scope, &self.library) {
                let is_template = |decl: &Decl| decl.kind == DeclKind::Class && !decl.templates.is_empty();
                let is_asked = first.is_none() && last.args.is_none() && is_template(self.program.decl(class));
                return if is_asked { self.static_member(class, written, last.name) } else { None };
            }
        }
        match self.program.find_path(path, scope, &self.library) {
            Found::Decl(id) => {
                let decl = *self.program.decl(id);
                match decl.kind {
                    DeclKind::Concept => {
                        let args = self.condition_arguments(first, last.args)?;
                        self.concept(&decl, &args).map(of_bool)
                    }
                    DeclKind::Variable if first.is_none() && !decl.templates.is_empty() => {
                        self.variable_template(id, last.args?)
                    }
                    _ => None,
                }
            }
            found @ (Found::Library(_) | Found::Nothing | Found::Unknown) => {
                let (space, name, is_member) = match parts[..] {
                    [space, name] => (space, name, false),
                    [space, name, value] if self.program.tokens.names.text(value.name) == "value" => {
                        (space, name, true)
                    }
                    _ => return None,
                };
                if space.name != Symbol::STD || space.args.is_some() || is_member && first.is_some() {
                    return None;
                }
                let text = self.program.tokens.names.text(name.name).to_string();
                let text = match (text.strip_suffix("_v"), is_member) {
                    (Some(short), false) => short,
                    (None, true) => &text,
                    (None, false) if !text.starts_with("is_") => &text,
                    _ => return None,
                };
                if let Some(args) = self.condition_arguments(first, name.args) {
                    return self.standard(text, &args).map(of_bool);
                }
                if text == "is_same" && !is_member && first.is_none() && matches!(found, Found::Library(_)) {
                    return self.asserted_local_type(space.at, scope, name.args?).map(of_bool);
                }
                None
            }
            _ => None,
        }
    }

    fn condition_arguments(&mut self, first: Option<QTy>, written: Option<List>) -> Option<Vec<QTy>> {
        let nodes: Vec<TypeNodeId> = written.map_or_else(Vec::new, |list| self.program.list(list).collect());
        let mut args: Vec<QTy> = first.into_iter().collect();
        for node in nodes {
            let ty = self.condition_argument(node);
            if self.is_open(ty) {
                return None;
            }
            args.push(ty);
        }
        Some(args)
    }

    fn condition_argument(&mut self, node: TypeNodeId) -> QTy {
        let ty = self.resolve(node);
        match self.program.node(node) {
            TypeNode::Decltype(expr) if self.is_open(ty) => self.type_of_expression(expr),
            TypeNode::Decltype(expr) if self.has_mixed_arms(expr) => QTy::UNKNOWN,
            _ => ty,
        }
    }

    /// `auto z = test ? 1 : a;`: `z` is `int64` like `a`, but `decltype(z)` is `int32`.
    fn has_mixed_arms(&mut self, name: ExprId) -> bool {
        let Found::Decl(id) = self.program.found(name, &self.library) else { return false };
        let Init::Value(value) = self.program.decl(id).init else { return false };
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(value) else { return false };
        self.silent_value(yes).ty != self.silent_value(no).ty
    }

    fn asserted_local_type(&mut self, at: u32, scope: ScopeId, args: List) -> Option<bool> {
        let tokens = &self.program.tokens;
        let start = tokens.at_offset(at);
        if args.len() != 2 || start < 2 || tokens.name(start - 2) != Some(Symbol::STATIC_ASSERT) {
            return None;
        }
        let (left, right) = {
            let mut nodes = self.program.list::<TypeNodeId>(args);
            (nodes.next()?, nodes.next()?)
        };
        let TypeNode::Decltype(expr) = self.program.node(left) else { return None };
        let decl = *self.program.decl(self.decltype_name(expr)?);
        let node = decl.ty?;
        if decl.kind != DeclKind::Variable
            || decl.scope != scope
            || self.program.scope_of(scope).kind != ScopeKind::Block
            || decl.live != Live::Always
            || self.context.arguments.is_some()
            || decl.flags != Flags::default()
            || self.program.constrained.contains_key(&node)
        {
            return None;
        }
        let Init::Value(value) = decl.init else { return None };
        if !matches!(self.program.node(right), TypeNode::Named { .. } | TypeNode::Pointer(_)) {
            return None;
        }
        let wanted = self.resolve(right);
        if self.program.node(node) != TypeNode::Auto {
            if self.program.extent != Extent::Whole
                || !matches!(self.program.node(node), TypeNode::Named { .. })
                || !matches!(self.program.expr_kind(value), ExprKind::Conditional { .. })
            {
                return None;
            }
            let written = self.resolve(node);
            if !matches!(self.types.kind(written.id), TyKind::Number(_)) {
                return None;
            }
            return self.is_same_type(written, wanted);
        }
        match self.program.expr_kind(value) {
            ExprKind::Conditional { yes, no, .. } => {
                let ty = self.conditional_decltype(yes, no, scope)?;
                self.is_same_type(ty, wanted)
            }
            ExprKind::Call { callee, args } if wanted == QTy::number(Number::Float32) => {
                self.math_is_float32(callee, args, scope)
            }
            _ => None,
        }
    }

    fn local_operand(&mut self, expr: ExprId, scope: ScopeId) -> Option<QTy> {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        if decl.scope != scope || decl.kind != DeclKind::Variable || decl.flags.has(Flags::CONSTEXPR) {
            return None;
        }
        let node = self.program.node(decl.ty?);
        if !matches!(node, TypeNode::Named { .. } | TypeNode::Pointer(_) | TypeNode::Const(_)) {
            return None;
        }
        let value = self.silent_value(expr);
        (value.place == Place::Object).then_some(value.ty)
    }

    fn conditional_decltype(&mut self, yes: ExprId, no: ExprId, scope: ScopeId) -> Option<QTy> {
        use Number::*;
        let integer = |typer: &Typer, id| {
            matches!(typer.program.expr_kind(id), ExprKind::Literal(Literal::Number(Int32, Some(_))))
        };
        if self.program.extent == Extent::Whole {
            if let Some(first) = self.local_operand(yes, scope) {
                let TyKind::Number(first) = self.types.kind(first.id) else { return None };
                let second = if integer(self, no) {
                    Int32
                } else {
                    let other = self.local_operand(no, scope)?;
                    let TyKind::Number(second) = self.types.kind(other.id) else { return None };
                    second
                };
                let known = matches!(
                    (first, second),
                    (Int8 | Int64 | Uint32 | Uint64 | Float32 | Float64, Int32) | (Int32, Int64 | Float64)
                );
                return known.then(|| QTy::number(super::convert::common_number(first, second)));
            }
            if integer(self, yes)
                && matches!(self.program.expr_kind(no), ExprKind::Literal(Literal::Number(Float64, Some(_))))
            {
                return Some(QTy::number(Float64));
            }
        }
        let other = self.local_operand(no, scope)?;
        let kind = self.program.expr_kind(yes);
        let ExprKind::Literal(Literal::Number(first, Some(value))) = kind else {
            if self.number_of(other) != Some(Int64) {
                return None;
            }
            let simple = match kind {
                ExprKind::Binary { op: Op::Plus, left, right } => integer(self, left) && integer(self, right),
                ExprKind::Construct { args, braces: false, .. } => {
                    args.len() == 1 && integer(self, self.program.list(args).next()?)
                }
                _ => false,
            };
            return (simple && self.typed_constant(yes)?.1 == Int32).then_some(QTy::number(Int32));
        };
        let known = match self.types.kind(other.id) {
            TyKind::Number(number) => matches!(
                (first, number),
                (Int32, Int64 | Uint32 | Uint64 | Float32 | Float64) | (Bool | Uint32, Int64) | (Float64, Int32)
            ),
            TyKind::Pointer(to) => {
                first == Int32 && value == Constant::Int(0) && matches!(self.number_of(to), Some(Int32 | Int64))
            }
            _ => false,
        };
        known.then_some(QTy::number(first))
    }

    fn math_is_float32(&mut self, callee: ExprId, args: List, scope: ScopeId) -> Option<bool> {
        use Number::*;
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let [space, name] = self.program.path(path) else { return None };
        if space.name != Symbol::STD || space.args.is_some() || name.args.is_some() || args.len() != 2 {
            return None;
        }
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return None };
        let (left, right) = {
            let mut items = self.program.list::<ExprId>(args);
            (items.next()?, items.next()?)
        };
        let function = self.library.function_name(k);
        let left = self.local_operand(left, scope)?;
        let right = match self.program.expr_kind(right) {
            ExprKind::Literal(Literal::Number(Float32, Some(_))) if function == "pow" => QTy::number(Float32),
            _ => self.local_operand(right, scope)?,
        };
        let excluded = matches!(
            (function, self.number_of(left)?, self.number_of(right)?),
            ("pow" | "fmod" | "fmin", Float32, Int32 | Int64 | Uint32 | Uint64)
                | ("pow" | "fmod" | "fmin", Int32 | Int64 | Uint32 | Uint64, Float32)
                | ("pow", Char | Int8 | Uint8, Float32)
                | ("pow", Float32, Char | Uint8)
                | ("fmin", Float32, Int8 | Uint8)
                | ("fmin", Int8, Float32)
        );
        excluded.then_some(false)
    }

    fn type_of_expression(&mut self, expr: ExprId) -> QTy {
        if let ExprKind::Name { scope, path } = self.program.expr_kind(expr) {
            let tokens = &self.program.tokens;
            let at = tokens.at_offset(self.start(expr));
            let grouped = at >= 3
                && tokens.name(at - 3) == Some(Symbol::DECLTYPE)
                && tokens.is(at - 2, Op::OpenParen)
                && tokens.is(at - 1, Op::OpenParen)
                && tokens.partner(at - 1) == Some(at + 1)
                && tokens.partner(at - 2) == Some(at + 2);
            if grouped && self.program.extent == Extent::Whole && !path.global && self.context.arguments.is_none() {
                if let Some(ty) = self.local_operand(expr, scope).filter(|&ty| self.number_of(ty).is_some()) {
                    return self.types.reference(ty, Binding::Lvalue);
                }
            }
            return QTy::UNKNOWN;
        }
        if matches!(self.program.expr_kind(expr), ExprKind::Member { .. }) {
            return QTy::UNKNOWN;
        }
        let value = self.silent_value(expr);
        if self.is_open(value.ty) || value.shape == Shape::Literal && self.number_of(value.ty).is_none() {
            return QTy::UNKNOWN;
        }
        match value.place {
            Place::Temporary if self.number_of(value.ty).is_some() => value.ty.without_const(),
            Place::Temporary => value.ty,
            Place::Object => self.types.reference(value.ty, Binding::Lvalue),
            Place::Moved => self.types.reference(value.ty, Binding::Rvalue),
        }
    }

    pub(super) fn silent_value(&mut self, expr: ExprId) -> Value {
        let count = self.reports.len();
        let value = self.without_instances(|typer| typer.value(expr, Use::default()));
        self.reports.truncate(count);
        value
    }

    fn concept(&mut self, decl: &Decl, args: &[QTy]) -> Option<bool> {
        let test = decl.constraint?;
        let params: Vec<DeclId> = self.program.list(decl.templates).collect();
        let is_plain = |&id: &DeclId| {
            let param = self.program.decl(id);
            !param.flags.has(Flags::PACK) && param.templates.is_empty() && param.constraint.is_none()
        };
        if params.len() != args.len() || !params.iter().all(is_plain) {
            return None;
        }
        let arguments = Some(self.types.arguments(args));
        self.within(Context { live: Live::Always, arguments, ..Context::default() }, |typer| typer.holds(test))
    }

    fn variable_template(&mut self, id: DeclId, written: List) -> Option<Typed> {
        let named = *self.program.decl(id);
        let same: Vec<DeclId> = self.program.scope_of(named.scope).named(named.name).collect();
        let mut plain = same.iter().filter(|&&id| self.program.decl(id).arguments.is_none());
        let (Some(&first), None) = (plain.next(), plain.next()) else { return None };
        let args = self.condition_arguments(None, Some(written))?;
        if args.len() != self.program.decl(first).templates.len() {
            return None;
        }
        let mut chosen = first;
        for id in same.into_iter().filter(|&id| id != first) {
            let special = *self.program.decl(id);
            if !special.templates.is_empty() {
                return None;
            }
            let own = self.condition_arguments(None, special.arguments)?;
            if own.len() != args.len() {
                return None;
            }
            let mut is_same = true;
            for (&one, &other) in own.iter().zip(&args) {
                is_same &= self.is_same_type(one, other)?;
            }
            if is_same {
                chosen = id;
            }
        }
        let decl = *self.program.decl(chosen);
        let Init::Value(init) = decl.init else { return None };
        if !decl.flags.has(Flags::CONSTEXPR) || decl.constraint.is_some() {
            return None;
        }
        let node = decl.ty?;
        let arguments = Some(self.types.arguments(&args));
        self.within(Context { live: Live::Always, arguments, ..Context::default() }, |typer| {
            let (value, number) = typer.typed_constant(init)?;
            if typer.has_auto(node) {
                return Some((value, number));
            }
            let ty = typer.resolve(node);
            let number = typer.number_of(ty)?;
            Some((super::constant::fit(value, number)?, number))
        })
    }

    fn static_member(&mut self, class: DeclId, written: List, name: Symbol) -> Option<Typed> {
        let given = self.condition_arguments(None, Some(written))?;
        if given.len() != self.program.decl(class).templates.len() {
            return None;
        }
        let ty = if self.program.is_specialised(class) {
            self.specialised_class(class, &given, 0)
        } else {
            self.types.class(Owner::Script(class), &given).plain()
        };
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(ty.id) else { return None };
        let class = self.definition(class)?;
        let inner = self.program.scope_of(self.program.decl(class).inner?);
        let own: Vec<DeclId> = inner.named(name).take(2).collect();
        if own.is_empty() && !inner.unsure && self.program.tokens.names.text(name) == "value" {
            return self.truth_of_base(class).map(of_bool);
        }
        let (&[id], false) = (&own[..], inner.unsure) else { return None };
        let decl = *self.program.decl(id);
        let (Init::Value(init) | Init::Braces(init)) = decl.init else { return None };
        let is_kept = matches!(decl.kind, DeclKind::Variable | DeclKind::Field) && decl.flags.has(Flags::CONSTEXPR);
        if !is_kept || matches!(self.program.expr_kind(init), ExprKind::Braces { .. }) {
            return None;
        }
        let context = Context { live: Live::Always, class: Some(class), arguments: Some(args), ..Context::default() };
        self.within(context, |typer| {
            let (value, own) = typer.typed_constant(init)?;
            let node = decl.ty?;
            let number = if typer.has_auto(node) {
                own
            } else {
                let ty = typer.resolve(node);
                typer.number_of(ty)?
            };
            Some((super::constant::fit(value, number)?, number))
        })
    }

    fn truth_of_base(&self, class: DeclId) -> Option<bool> {
        let [base] = self.program.bases_of(class) else { return None };
        let TypeNode::Named { path, .. } = self.program.node(base.ty) else { return None };
        let [space, name] = self.program.path(path) else { return None };
        match self.program.tokens.names.text(name.name) {
            _ if space.name != Symbol::STD => None,
            "true_type" => Some(true),
            "false_type" => Some(false),
            _ => None,
        }
    }

    fn standard(&mut self, name: &str, args: &[QTy]) -> Option<bool> {
        match (name, args) {
            ("is_same" | "same_as", &[a, b]) => self.is_same_type(a, b),
            ("is_convertible", &[from, to]) => self.converts(from, to).or_else(|| self.value_conversion(from, to)),
            ("convertible_to", &[from, to]) => self.converts(from, to),
            (_, &[ty]) => self.trait_of(name, ty),
            _ => None,
        }
    }

    fn is_same_type(&self, a: QTy, b: QTy) -> Option<bool> {
        if a == b {
            return (!matches!(self.types.kind(a.id), TyKind::Function(_))).then_some(true);
        }
        (!self.is_vague(a, 0) && !self.is_vague(b, 0)).then_some(false)
    }

    /// Two ids can stand for one type here.
    fn is_vague(&self, ty: QTy, depth: u32) -> bool {
        depth > DEPTH
            || match self.types.kind(ty.id) {
                TyKind::Number(_) | TyKind::Enum(_) | TyKind::Void | TyKind::Null | TyKind::Constant(_) => false,
                TyKind::Pointer(of) | TyKind::Reference(of, _) => self.is_vague(of, depth + 1),
                TyKind::Array(of, count) => count.is_none() || self.is_vague(of, depth + 1),
                TyKind::Class(_, args) => self.types.args(args).iter().any(|&arg| self.is_vague(arg, depth + 1)),
                TyKind::Delegate(_) | TyKind::Closure(_) => false,
                _ => true,
            }
    }

    fn converts(&mut self, from: QTy, to: QTy) -> Option<bool> {
        let is_text = |ty: QTy| self.is_of(ty, "std::string");
        let kinds = (self.types.kind(from.id), self.types.kind(to.id));
        Some(match kinds {
            (TyKind::Number(_), TyKind::Number(_)) => true,
            (TyKind::Enum(owner), TyKind::Number(_)) => !self.is_scoped(owner)?,
            (TyKind::Pointer(_), TyKind::Number(to)) => to == Number::Bool,
            (TyKind::Class(..), TyKind::Number(to)) if is_text(from) && to != Number::Bool => false,
            (TyKind::Class(Owner::Script(class), _), TyKind::Number(_)) if self.gives_nothing(class) => false,
            (TyKind::Class(Owner::Script(class), _), TyKind::Class(..)) if is_text(to) && self.gives_nothing(class) => {
                false
            }
            (TyKind::Number(_), TyKind::Enum(_)) => false,
            (TyKind::Number(_), TyKind::Class(..)) if is_text(to) => false,
            (TyKind::Class(..), TyKind::Class(..)) if is_text(from) && is_text(to) => true,
            (TyKind::Pointer(of), TyKind::Class(..)) if is_text(to) && of.id == QTy::number(Number::Char).id => true,
            _ => return None,
        })
    }

    fn value_conversion(&self, from: QTy, to: QTy) -> Option<bool> {
        if self.program.extent != Extent::Whole || from.constant || to.constant {
            return None;
        }
        let record = |id| {
            let decl = self.program.decl(id);
            let field = |id| self.program.decl(id).kind == DeclKind::Field;
            decl.scope == Program::FILE
                && decl.templates.is_empty()
                && decl.arguments.is_none()
                && !decl.flags.has(Flags::UNION)
                && self.gives_nothing(id)
                && decl.inner.is_some_and(|scope| self.program.scope_of(scope).decls().all(field))
        };
        Some(match (self.types.kind(from.id), self.types.kind(to.id)) {
            (TyKind::Null, TyKind::Pointer(_)) => true,
            (TyKind::Null, TyKind::Number(number)) if number != Number::Bool => false,
            (TyKind::Class(Owner::Script(a), _), TyKind::Class(Owner::Script(b), _))
                if a != b && record(a) && record(b) && self.program.decl(a).name != self.program.decl(b).name =>
            {
                false
            }
            (TyKind::Number(_), TyKind::Class(Owner::Script(id), _)) if record(id) => false,
            (TyKind::Class(Owner::Library(k), _), TyKind::Number(number)) => match self.library.type_name(k) {
                "std::string" | "std::string_view" => false,
                "std::vector" | "std::optional" if number != Number::Bool => false,
                _ => return None,
            },
            (TyKind::Number(_), TyKind::Class(Owner::Library(k), args)) => match self.library.type_name(k) {
                "std::vector" => false,
                "std::optional" if self.types.args(args).as_ref() == [from] => true,
                _ => return None,
            },
            (TyKind::Pointer(of), _)
                if self.is_of(to, "std::string_view") && of.constant && of.id == QTy::number(Number::Char).id =>
            {
                true
            }
            _ if self.is_of(from, "std::wstring") && self.is_of(to, "std::string") => false,
            _ => return None,
        })
    }

    pub(super) fn gives_nothing(&self, class: DeclId) -> bool {
        let Some(id) = self.definition(class) else { return false };
        let is_odd = |id: DeclId| matches!(self.program.decl(id).kind, DeclKind::Conversion | DeclKind::Unsure);
        let inner = self.program.decl(id).inner.map(|inner| self.program.scope_of(inner));
        inner.is_some_and(|inner| !inner.unsure && !inner.decls().any(is_odd)) && self.program.bases_of(id).is_empty()
    }

    fn trait_of(&mut self, name: &str, ty: QTy) -> Option<bool> {
        let kind = self.types.kind(ty.id);
        let number = match kind {
            TyKind::Number(number) => Some(number),
            TyKind::Unknown | TyKind::Functions(_) | TyKind::Braces(_) | TyKind::Constant(_) => return None,
            TyKind::Parameter(_) | TyKind::Function(_) => return None,
            _ => None,
        };
        let is_float = number.is_some_and(Number::is_float);
        let is_signed = number.is_some_and(|number| number.is_signed() || number == Number::Char);
        Some(match name {
            "is_integral" | "integral" => number.is_some() && !is_float,
            "signed_integral" => is_signed && !is_float,
            "unsigned_integral" => number.is_some() && !is_signed,
            "is_floating_point" | "floating_point" => is_float,
            "is_arithmetic" => number.is_some(),
            "is_signed" => is_signed,
            "is_unsigned" => number.is_some() && !is_signed,
            "is_pointer" => matches!(kind, TyKind::Pointer(_)),
            "is_null_pointer" => kind == TyKind::Null,
            "is_enum" => matches!(kind, TyKind::Enum(_)),
            "is_void" => kind == TyKind::Void,
            "is_reference" => matches!(kind, TyKind::Reference(..)),
            "is_lvalue_reference" => matches!(kind, TyKind::Reference(_, Binding::Lvalue)),
            "is_rvalue_reference" => matches!(kind, TyKind::Reference(_, Binding::Rvalue)),
            "is_array" => matches!(kind, TyKind::Array(..)),
            "is_const" => ty.constant,
            "is_class" | "is_union" => {
                let is_union = match kind {
                    TyKind::Class(Owner::Script(id), _) => self.program.decl(id).flags.has(Flags::UNION),
                    TyKind::Closure(_) => return None,
                    _ => false,
                };
                matches!(kind, TyKind::Class(..)) && is_union == (name == "is_union")
            }
            _ => return None,
        })
    }

    pub(super) fn check_pack(&mut self, function: DeclId, given: usize) {
        let decl = *self.program.decl(function);
        let is_pack = |id: DeclId| self.program.decl(id).flags.has(Flags::PACK);
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let templates: Vec<DeclId> = self.program.list(decl.templates).collect();
        let fixed = params.len().saturating_sub(1);
        let packs = |list: &[DeclId]| list.iter().filter(|&&id| is_pack(id)).count();
        let is_plain = packs(&params) == 1 && packs(&templates) == 1 && is_pack(params[fixed]) && given >= fixed;
        let (Some(&pack), Some(body), true) = (templates.last(), decl.body, is_plain) else { return };
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return };
        let pack = Some((self.program.decl(pack).name, (given - fixed) as u32));
        for stmt in self.program.list::<StmtId>(list).collect::<Vec<_>>() {
            let StmtKind::Assert(test) = self.program.stmt_kind(stmt) else { continue };
            let around = std::mem::replace(&mut self.pack, pack);
            let context = Context { live: Live::Always, ..Context::default() };
            let is_false = self.within(context, |typer| typer.holds(test)) == Some(false);
            self.pack = around;
            let at = self.start(test);
            if is_false && !self.reports.iter().any(|report| report.at == at) {
                self.refuse_assert(at);
            }
        }
    }

    fn requirements(&mut self, expr: ExprId, items: List) -> Option<bool> {
        let scope = *self.program.homes.get(&expr)?;
        let span = self.program.expr_span(expr);
        let tokens = &self.program.tokens;
        let (first, end) = (tokens.at_offset(span.start), tokens.at_offset(span.end));
        let open = (first..end).find(|&k| tokens.is(k, Op::OpenBrace))?;
        let close = tokens.partner(open)?;
        let starts = |k: u32| k == open + 1 || tokens.is(k - 1, Op::Semicolon);
        let mut heads = Vec::new();
        let mut k = open + 1;
        while k < close {
            if starts(k) {
                heads.push(k);
            }
            k = tokens.partner(k).filter(|&partner| partner > k).unwrap_or(k) + 1;
        }
        let mut items = self.program.list::<ExprId>(items).collect::<Vec<_>>().into_iter();
        let around = self.instances.range;
        let is_inside = around.0 <= span.start && span.end <= around.1;
        let range =
            std::mem::replace(&mut self.instances.range, if is_inside { around } else { (span.start, span.end) });
        let parts = self.parts_within((span.start, span.end));
        self.forget(&parts);
        let mut result = Some(true);
        for head in heads {
            let holds = self.requirement(head, close, scope, &mut items);
            result = both(result, || holds);
            if result == Some(false) {
                break;
            }
        }
        self.forget(&parts);
        self.instances.range = range;
        result
    }

    fn requirement(
        &mut self,
        head: u32,
        close: u32,
        scope: ScopeId,
        items: &mut impl Iterator<Item = ExprId>,
    ) -> Option<bool> {
        let tokens = &self.program.tokens;
        let mut end = head;
        while end < close && !tokens.is(end, Op::Semicolon) {
            end = tokens.partner(end).filter(|&partner| partner > end).unwrap_or(end) + 1;
        }
        match tokens.get(head).kind {
            TokenKind::Name(Symbol::TYPENAME) => self.names_a_type_here(head + 1, end, scope),
            TokenKind::Name(Symbol::REQUIRES) if !tokens.is(head + 1, Op::OpenBrace) => {
                let nested = items.next()?;
                if tokens.is(head + 1, Op::OpenParen) && matches!(self.program.expr_kind(nested), ExprKind::Opaque) {
                    return None;
                }
                self.holds(nested)
            }
            TokenKind::Op(Op::OpenBrace) => {
                let behind = tokens.partner(head)? + 1;
                let value = items.next()?;
                let is_valid = self.is_valid(value);
                if behind == end || is_valid != Some(true) {
                    return is_valid;
                }
                if !self.program.tokens.is(behind, Op::Arrow) || !self.has_proven_type(value) {
                    return None;
                }
                let made = self.silent_value(value);
                let ty = match made.place {
                    Place::Object => self.types.reference(made.ty, Binding::Lvalue),
                    Place::Moved => self.types.reference(made.ty, Binding::Rvalue),
                    Place::Temporary => made.ty,
                };
                self.read_more(
                    behind + 1,
                    end,
                    scope,
                    |parser| parser.condition(),
                    |typer, wanted| {
                        let ExprKind::Name { path, scope } = typer.program.expr_kind(wanted) else { return None };
                        typer.named_condition(path, scope, Some(ty)).map(|(value, _)| is_true(value))
                    },
                )?
            }
            _ => {
                let value = items.next()?;
                self.is_valid(value)
            }
        }
    }

    fn names_a_type_here(&mut self, from: u32, end: u32, scope: ScopeId) -> Option<bool> {
        let tokens = &self.program.tokens;
        let (Some(first), Some(name)) = (tokens.name(from), tokens.name(from + 2)) else { return None };
        if end != from + 3 || !tokens.is(from + 1, Op::Scope) {
            return None;
        }
        let at = tokens.get(from).at;
        let Found::Decl(id) = self.program.find(&[first], false, scope, at, &self.library) else { return None };
        if self.program.decl(id).kind != DeclKind::TypeParameter {
            return None;
        }
        let ty = self.template_parameter_type(id, scope);
        let ty = self.for_instance(ty);
        match self.types.kind(ty.id) {
            TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Void => Some(false),
            TyKind::Class(Owner::Script(class), _) => {
                let class = *self.program.decl(self.definition(class)?);
                let inner = self.program.scope_of(class.inner?);
                let own: Vec<&Decl> = inner.named(name).map(|id| self.program.decl(id)).collect();
                match own[..] {
                    [] if inner.unsure || class.bases.0 != class.bases.1 => None,
                    [] => Some(false),
                    [one] if one.is_type() && one.access == crate::model::program::Access::Public => Some(true),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn written_size_of(&mut self, expr: ExprId) -> Option<Typed> {
        let scope = *self.program.homes.get(&expr)?;
        let tokens = &self.program.tokens;
        let first = tokens.at_offset(self.program.expr_span(expr).start);
        if let (true, Some((name, count))) = (tokens.is(first + 1, Op::Ellipsis), self.pack) {
            let is_own = tokens.name(first + 3) == Some(name) && tokens.is(first + 4, Op::CloseParen);
            return is_own.then_some((Constant::Int(count.into()), Number::Uint64));
        }
        if tokens.name(first) != Some(Symbol::SIZEOF) || !tokens.is(first + 1, Op::OpenParen) {
            return None;
        }
        let close = tokens.partner(first + 1)?;
        let is_simple = |k: u32| {
            let token = tokens.get(k);
            tokens.name(k).is_some_and(|name| !matches!(name, Symbol::DECLTYPE | Symbol::SIZEOF | Symbol::STRUCT))
                || token.kind == TokenKind::Number
                || [Op::Scope, Op::Less, Op::Greater, Op::Comma, Op::Star, Op::OpenBracket, Op::CloseBracket, Op::Dot]
                    .iter()
                    .any(|&op| tokens.is(k, op))
        };
        if !(first + 2..close).all(is_simple) {
            return None;
        }
        let ty =
            self.read_more(first + 2, close, scope, |parser| parser.sized_type(), |typer, node| typer.resolve(node));
        let ty = match ty {
            Some(ty) => ty,
            None => self.read_more(
                first + 2,
                close,
                scope,
                |parser| Some(parser.expression()),
                |typer, value| match typer.program.expr_kind(value) {
                    ExprKind::Name { .. } | ExprKind::Index { .. } | ExprKind::Unary { .. } => {
                        typer.silent_value(value).ty
                    }
                    _ => QTy::UNKNOWN,
                },
            )?,
        };
        let (ty, _) = self.types.referred(ty);
        let (size, _) = self.layout(ty, 0)?;
        Some((Constant::Int(size.into()), Number::Uint64))
    }

    fn read_more<T, R>(
        &mut self,
        from: u32,
        end: u32,
        scope: ScopeId,
        read: impl FnOnce(&mut Parser) -> Option<T>,
        ask: impl FnOnce(&mut Typer, T) -> R,
    ) -> Option<R> {
        let (decls, scopes, stmts) = (self.program.decls.len(), self.program.scopes.len(), self.program.stmts.len());
        let mark = Mark {
            exprs: self.program.exprs.len(),
            types: self.program.type_nodes.len(),
            parts: self.program.parts.len(),
            lists: self.program.lists.len(),
            unread: self.program.unread.len(),
        };
        let mut parser = Parser::new(&mut self.program, &self.library, (from, end), scope);
        let found = read(&mut parser);
        let is_whole = parser.at == end;
        let is_new =
            self.program.decls.len() > decls || self.program.scopes.len() > scopes || self.program.stmts.len() > stmts;
        self.values.resize(self.program.exprs.len(), None);
        self.declared.resize(self.program.decls.len(), super::Known::Not);
        self.signatures.resize(self.program.decls.len(), super::Known::Not);
        let result = found.filter(|_| is_whole && !is_new).map(|found| ask(self, found));
        if !is_new {
            self.objects.retain(|expr, _| (expr.0 as usize) < mark.exprs);
            self.program.exprs.truncate(mark.exprs);
            self.program.type_nodes.truncate(mark.types);
            self.program.parts.truncate(mark.parts);
            self.program.lists.truncate(mark.lists);
            self.program.unread.truncate(mark.unread);
            self.values.truncate(mark.exprs);
        }
        result
    }

    pub(super) fn layout(&mut self, ty: QTy, depth: u32) -> Option<(u64, u64)> {
        if depth > DEPTH {
            return None;
        }
        match self.types.kind(ty.id) {
            TyKind::Number(number) => {
                let size = u64::from(number.bits().max(8) / 8);
                Some((size, size))
            }
            TyKind::Pointer(_) => Some((8, 8)),
            TyKind::Enum(Owner::Script(id)) => match self.program.decl(id).ty {
                Some(base) => {
                    let base = self.resolve(base);
                    self.number_of(base)?;
                    self.layout(base, depth + 1)
                }
                None => Some((4, 4)),
            },
            TyKind::Array(of, count) => {
                let (size, alignment) = self.layout(of, depth + 1)?;
                Some((size.checked_mul(count?)?, alignment))
            }
            TyKind::Class(Owner::Script(class), _) => self.class_layout(ty, class, depth),
            TyKind::Class(Owner::Library(k), args) => {
                let args = self.types.args(args).to_vec();
                match (self.library.type_name(k), &args[..]) {
                    ("std::array", &[of, count]) => {
                        let (size, alignment) = self.layout(of, depth + 1)?;
                        let TyKind::Constant(count) = self.types.kind(count.id) else { return None };
                        let count = u64::try_from(count).ok().filter(|&count| count > 0)?;
                        Some((size.checked_mul(count)?, alignment))
                    }
                    ("std::pair" | "std::tuple", &[first, second]) => {
                        let (size, one) = self.layout(first, depth + 1)?;
                        let (own, other) = self.layout(second, depth + 1)?;
                        let end = size.next_multiple_of(other).checked_add(own)?;
                        Some((end.next_multiple_of(one.max(other)), one.max(other)))
                    }
                    (name, _) => LIBRARY_SIZES.iter().find(|one| one.0 == name).map(|one| (one.1, one.2)),
                }
            }
            _ => None,
        }
    }

    fn class_layout(&mut self, ty: QTy, class: DeclId, depth: u32) -> Option<(u64, u64)> {
        let text = self.class_text(class);
        let (start, tokens) = (self.head_with_body(class), &self.program.tokens);
        let open = (start..tokens.len()).find(|&k| tokens.is(k, Op::OpenBrace))?;
        let body = tokens.get(open).at as usize..tokens.get(tokens.partner(open)?).at as usize;
        let body = tokens.source.get(body)?;
        if body.contains("[[") || body.contains("alignas") || tokens.source.contains("pragma pack") {
            return None;
        }
        let before = start.checked_sub(1)?;
        let between = tokens.source.get(tokens.get(before).end as usize..tokens.get(start).at as usize)?;
        let is_packed = between.trim() == "[[packed]]";
        if tokens.is(before, Op::CloseParen) || text.has_attribute && !is_packed {
            return None;
        }
        let decl = *self.program.decl(class);
        let scope = self.program.scope_of(decl.inner?);
        let is_odd = |id: DeclId| {
            let decl = self.program.decl(id);
            decl.flags.has(Flags::VIRTUAL)
                || decl.flags.has(Flags::BIT_FIELD)
                || matches!(decl.kind, DeclKind::Unsure | DeclKind::Using | DeclKind::Property)
        };
        if scope.unsure || scope.decls().any(is_odd) || self.program.bases_of(class).iter().any(|base| base.is_virtual)
        {
            return None;
        }
        let bases = if self.program.bases_of(class).is_empty() { Vec::new() } else { self.bases(ty).yes()? };
        if is_packed && !bases.is_empty() {
            return None;
        }
        let (mut size, mut alignment) = (0u64, 1u64);
        for (base, ..) in bases {
            let (own, needed) = self.layout(base, depth + 1)?;
            if self.fields(base)?.is_empty() {
                let TyKind::Class(Owner::Script(id), _) = self.types.kind(base.id) else { return None };
                if !self.program.bases_of(id).is_empty() {
                    return None;
                }
                continue;
            }
            size = size.next_multiple_of(needed).checked_add(own)?;
            alignment = alignment.max(needed);
        }
        for (_, field) in self.fields(ty)? {
            if matches!(self.types.kind(field.id), TyKind::Reference(..)) {
                return None;
            }
            let (own, needed) = self.layout(field, depth + 1)?;
            let needed = if is_packed { 1 } else { needed };
            size = size.next_multiple_of(needed).checked_add(own)?;
            alignment = alignment.max(needed);
        }
        Some((size.next_multiple_of(alignment).max(1), alignment))
    }
}

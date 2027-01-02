mod queries;

use super::constant::{is_true, Typed};
use super::{Call, Choice, Context, Place, Shape, Typer, Use, Value};
use crate::model::library::LibraryName;
use crate::model::parse::Parser;
use crate::model::problem::{Callee, Kind, Parts, Problem};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{
    Constant, ExprId, ExprKind, List, Literal, Part, Path, StmtId, StmtKind, TypeNode, TypeNodeId,
};
use crate::model::tokens::TokenKind;
use crate::model::types::{ArgsId, Binding, Candidate, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub(in crate::model) static NO_OPERAND_TYPE: Kind = Kind {
    rule: "constant",
    text: "`{name}` cannot determine the type of this operand",
    live: &[Live::Always],
    silent: None,
};

static UNKNOWN_QUERY_TYPE: Kind =
    Kind { rule: "undeclared", text: "unknown type `{name}`", live: &[Live::Always], silent: None };

static POINTER_TO_REFERENCE: Kind = Kind {
    rule: "declaration",
    text: "`decltype` names a reference here, so a pointer to it cannot be declared",
    live: &[Live::Always],
    silent: None,
};
static UNBOUND_REFERENCE: Kind = Kind {
    rule: "declaration",
    text: "`decltype` names a reference here, so `{name}` needs an initializer",
    live: &[Live::Always],
    silent: None,
};

static UNSIZED_ARRAY: Kind =
    Kind { rule: "stmt", text: "`sizeof` needs a number of elements in {type}", live: &[Live::Always], silent: None };

static ZERO_EXTENT: Kind = Kind {
    rule: "stmt",
    text: "`sizeof` needs a positive number of elements in {type}",
    live: &[Live::Always],
    silent: None,
};
static EMPTY_SIZE: Kind =
    Kind { rule: "stmt", text: "`sizeof` needs a type or a value", live: &[Live::Always], silent: None };
static METHOD_SIZE: Kind =
    Kind { rule: "stmt", text: "`{name}` is a function and has no size", live: &[Live::Always], silent: None };

static SIZE_BEFORE_DEFINITION: Kind =
    Kind { rule: "order", text: "`sizeof` needs the definition of {type} here", live: &[Live::Always], silent: None };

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

impl Program {
    pub(in crate::model) fn single_requirement(&self, test: ExprId) -> Option<(List, ExprId)> {
        let ExprKind::Requires { params, items } = self.expr_kind(test) else { return None };
        let item = self.list(items).next().filter(|_| items.len() == 1)?;
        let span = self.expr_span(item);
        let tokens = &self.tokens;
        let first = tokens.at_offset(span.start);
        let end = tokens.at_offset(span.end);
        let close = tokens.at_offset(self.expr_span(test).end).checked_sub(1)?;
        (tokens.is(end, Op::Semicolon)
            && end + 1 == close
            && tokens.is(close, Op::CloseBrace)
            && tokens.partner(close)? + 1 == first)
            .then_some((params, item))
    }
}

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

    pub(super) fn refused_lambda_condition(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        lambda: DeclId,
        args: &[Value],
    ) -> Option<QTy> {
        let decl = *self.program.decl(lambda);
        let test = decl.constraint?;
        let [arg] = args else { return None };
        if !decl.templates.is_empty()
            || decl.params.len() != 1
            || decl.flags.has(Flags::VARIADIC)
            || !decl.inits.is_empty()
            || self.asked != 0
            || self.context.behind_return
            || !self.checked_call(callee)
        {
            return None;
        }
        let body = self.program.decl(self.context.function?).body?;
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return None };
        let statements = &self.program.lists[list.start as usize..list.end as usize];
        let start = |&stmt: &u32| self.program.stmts[stmt as usize].1.start;
        let k = statements.binary_search_by_key(&self.start(expr), start).ok()?;
        if self.program.stmt_kind(StmtId(statements[k])) != StmtKind::Expr(expr) {
            return None;
        }
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
        let local = self.program.decl(id);
        let Init::Value(init) = local.init else { return None };
        let block = self.program.scope_of(local.scope);
        if local.kind != DeclKind::Variable
            || block.kind != ScopeKind::Block
            || !block.named(local.name).eq([id])
            || self.program.node(local.ty?) != TypeNode::Auto
            || self.program.expr_kind(init) != ExprKind::Lambda(lambda)
            || local.at >= self.start(callee)
        {
            return None;
        }
        let param = self.program.list(decl.params).next()?;
        let parameter = self.program.decl(param);
        let node = parameter.ty?;
        if self.program.node(node) != TypeNode::Auto
            || parameter.flags != Flags::default()
            || parameter.init != Init::None
            || self.program.constrained.contains_key(&node)
            || self.program.scope_of(parameter.scope).unsure
        {
            return None;
        }
        match self.program.expr_kind(arg.expr?) {
            ExprKind::Literal(Literal::Number(..)) => {}
            ExprKind::Construct { args, braces: false, .. } if args.is_empty() => {}
            _ => return None,
        }
        let ty = self.deduce_auto(node, arg);
        if self.is_open(ty) || self.number_of(ty).is_none() && !self.is_of(ty, "std::string") {
            return None;
        }
        let concept = self.parameter_concept(test, param)?;
        (self.concept(&concept, &[ty]) == Some(false)).then_some(ty)
    }

    fn parameter_concept(&self, test: ExprId, param: DeclId) -> Option<Decl> {
        let ExprKind::Name { path, .. } = self.program.expr_kind(test) else { return None };
        let [part] = self.program.path(path) else { return None };
        let written = part.args.filter(|args| args.len() == 1)?;
        let TypeNode::Decltype(operand) = self.program.node(self.program.list(written).next()?) else { return None };
        let Found::Decl(id) = self.program.found(test, &self.library) else { return None };
        let concept = *self.program.decl(id);
        if self.decltype_name(operand)? != param
            || concept.kind != DeclKind::Concept
            || concept.scope != Program::FILE
            || concept.at >= part.at
            || !self.program.scope_of(concept.scope).named(part.name).eq([id])
            || concept.templates.len() != 1
        {
            return None;
        }
        let own = self.program.list(concept.templates).next()?;
        let check = concept.constraint?;
        if self.program.decl(own).kind != DeclKind::TypeParameter {
            return None;
        }
        let unary = |expr| {
            let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return false };
            let [space, name] = self.program.path(path) else { return false };
            let Some(args) = name.args.filter(|args| args.len() == 1) else { return false };
            let Some(node) = self.program.list(args).next() else { return false };
            let TypeNode::Named { path, scope } = self.program.node(node) else { return false };
            space.name == Symbol::STD
                && space.args.is_none()
                && matches!(self.program.found(expr, &self.library), Found::Library(LibraryName::Constant(_)))
                && matches!(self.program.path(path), [part] if part.args.is_none())
                && self.program.find_path(path, scope, &self.library) == Found::Decl(own)
        };
        let closed = match self.program.expr_kind(check) {
            ExprKind::Binary { op: Op::Or, left, right } => unary(left) && unary(right),
            _ => unary(check),
        };
        closed.then_some(concept)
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
        if let Some(ty) = self.pack_refuses(&decl, args) {
            return ty;
        }
        self.refused_disjunction(callee, &decl, args)
    }

    fn refused_disjunction(&mut self, callee: ExprId, decl: &Decl, args: &[Value]) -> Option<QTy> {
        let test = decl.constraint?;
        if decl.templates.len() != 1 || decl.params.len() != 1 || decl.scope != Program::FILE || decl.body.is_none() {
            return None;
        }
        let program = &self.program;
        let pack = program.decl(program.list(decl.templates).next()?);
        let param = program.decl(program.list(decl.params).next()?);
        let node = *program.expanded.get(&param.ty?)?;
        let TypeNode::Reference(of, Binding::Lvalue) = program.node(node) else { return None };
        let TypeNode::Const(inner) = program.node(of) else { return None };
        let TypeNode::Named { path, .. } = program.node(inner) else { return None };
        if pack.kind != DeclKind::TypeParameter
            || pack.constraint.is_some()
            || !pack.flags.has(Flags::PACK)
            || !param.flags.has(Flags::PACK)
            || !matches!(program.path(path), [p] if p.name == pack.name && p.args.is_none())
            || self.asked != 0
            || self.instances.querying
            || self.context.behind_return
            || !self.checked_call(callee)
            || program.may_find_by_argument(decl.name, None)
        {
            return None;
        }
        let tokens = &program.tokens;
        let span = program.expr_span(test);
        let start = tokens.at_offset(span.start);
        if !tokens.is(start, Op::OpenParen)
            || tokens.partner(start)? != start + 7
            || tokens.get(start + 6).end != span.end
            || !tokens.is(start + 2, Op::Less)
            || tokens.name(start + 3) != Some(pack.name)
            || !tokens.is(start + 4, Op::Greater)
            || !tokens.is(start + 5, Op::Or)
            || !tokens.is(start + 6, Op::Ellipsis)
        {
            return None;
        }
        let name = tokens.name(start + 1)?;
        let scope = *program.homes.get(&test)?;
        let Found::Decl(id) = program.find(&[name], false, scope, span.start, &self.library) else { return None };
        let concept = *program.decl(id);
        let ExprKind::Name { path, .. } = program.expr_kind(concept.constraint?) else { return None };
        if concept.kind != DeclKind::Concept
            || concept.scope != Program::FILE
            || concept.at >= span.start
            || program.scope_of(concept.scope).named(name).count() != 1
            || !matches!(program.path(path), [space, test] if space.name == Symbol::STD && test.args.is_some_and(|a| a.len() == 1))
            || self.has_library_function(decl.name)
        {
            return None;
        }
        let mut refused = None;
        for arg in args {
            if arg.place != Place::Object || !matches!(self.program.expr_kind(arg.expr?), ExprKind::Name { .. }) {
                return None;
            }
            let ty = self.pack_element(node, arg);
            if self.is_open(ty) || self.concept(&concept, &[ty]) != Some(false) {
                return None;
            }
            refused = Some(ty);
        }
        refused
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

    pub(in crate::model) fn formed_size(&mut self, expr: ExprId, demand: u32) {
        if self.program.expr_kind(expr) != ExprKind::SizeOf || self.condition_steps >= STEPS {
            return;
        }
        let Some(&scope) = self.program.homes.get(&expr) else { return };
        let tokens = &self.program.tokens;
        let at = self.start(expr);
        let first = tokens.at_offset(at);
        let start = first + 2;
        let end = start + 3;
        if tokens.name(first) != Some(Symbol::SIZEOF)
            || !tokens.is(first + 1, Op::OpenParen)
            || tokens.partner(first + 1) != Some(end)
            || tokens.get(end).end != self.program.expr_span(expr).end
            || !tokens.is(start + 1, Op::OpenBracket)
            || !tokens.is(start + 2, Op::CloseBracket)
        {
            return;
        }
        let Some(name) = tokens.name(start) else { return };
        let Some(number) = Number::named(tokens.names.text(name)) else { return };
        let Some(ty) =
            self.read_more(start, end, scope, |parser| parser.sized_type(), |typer, node| typer.resolve(node))
        else {
            return;
        };
        if self.types.kind(ty.id) != TyKind::Array(QTy::number(number), None) {
            return;
        }
        let parts = Parts { types: [Some(ty), None], ..Parts::default() };
        let before = self.reports.len();
        if self.report(at, Problem::Other { kind: &UNSIZED_ARRAY, parts }, &[]) {
            self.reports[before].local = Some(crate::base::LocalCheck::Formation { demand, at });
        }
    }

    pub(super) fn check_formed_local(&mut self, decl: &Decl, node: TypeNodeId) {
        if decl.live != Live::Always || decl.flags.has(Flags::EXTERN) || self.context.behind_return {
            return;
        }
        if decl.kind == DeclKind::Field {
            let (Some(class), Init::Value(expr)) = (self.context.class, decl.init) else { return };
            let owner = self.program.decl(class);
            if self.context.this.is_some()
                && owner.scope == Program::FILE
                && owner.templates.is_empty()
                && owner.arguments.is_none()
                && self.program.expr_kind(expr) == ExprKind::SizeOf
            {
                self.formed_operand(expr, true);
            }
            return;
        }
        if decl.kind != DeclKind::Variable || self.program.scope_of(decl.scope).kind != ScopeKind::Block {
            return;
        }
        if let TypeNode::Array(_, Some(size)) = self.program.node(node) {
            self.check_size_argument(size);
            return;
        }
        let Init::Value(expr) = decl.init else { return };
        match self.program.expr_kind(expr) {
            ExprKind::SizeOf | ExprKind::Opaque | ExprKind::Binary { op: Op::Comma, .. }
                if self.checked_caller(decl.scope, decl.at) =>
            {
                self.formed_operand(expr, false)
            }
            _ => {}
        }
    }

    pub(super) fn check_size_argument(&mut self, expr: ExprId) {
        if self.program.expr_kind(expr) == ExprKind::SizeOf
            && self.program.homes.get(&expr).is_some_and(|&scope| self.checked_caller(scope, self.start(expr)))
        {
            self.formed_operand(expr, true);
        }
    }

    fn formed_operand(&mut self, expr: ExprId, argument_only: bool) {
        if self.program.extent != Extent::Whole
            || self.context.live != Live::Always
            || self.context.behind_return
            || self.instances.querying
            || !self.program.unread.is_empty()
            || self.condition_steps >= STEPS
        {
            return;
        }
        let tokens = &self.program.tokens;
        let at = self.start(expr);
        let head = tokens.at_offset(at);
        let Some(word @ (Symbol::SIZEOF | Symbol::TYPEID | Symbol::NOEXCEPT)) = tokens.name(head) else { return };
        if argument_only && word != Symbol::SIZEOF {
            return;
        }
        let end = self.program.expr_span(expr).end;
        let mut explicit = false;
        let missing = if !tokens.is(head + 1, Op::OpenParen) {
            if word != Symbol::SIZEOF || argument_only {
                return;
            }
            let Some(operand) = self.size_operand(expr, head + 1) else { return };
            self.formation_type(operand, word, false)
        } else {
            let Some(close) = tokens.partner(head + 1).filter(|&k| tokens.get(k).end == end) else { return };
            let start = head + 2;
            if word == Symbol::NOEXCEPT {
                let ExprKind::Binary { op: Op::Comma, left, .. } = self.program.expr_kind(expr) else { return };
                if self.start(left) != tokens.get(start).at
                    || self.program.expr_span(left).end != tokens.get(close - 1).end
                {
                    return;
                }
                self.formation_type(left, word, true)
            } else {
                let Some(&scope) = self.program.homes.get(&expr) else { return };
                let allocation = tokens.is(start + 1, Op::OpenParen) && tokens.name(start + 2) == Some(Symbol::NEW);
                let sum = !argument_only && tokens.is(start + 1, Op::Plus);
                let cast = sum && tokens.name(start + 2) == Some(Symbol::STATIC_CAST);
                explicit = sum
                    && !cast
                    && self.context.in_body_prefix
                    && !self.context.after_exit
                    && tokens.name(start + 2).is_some()
                    && tokens.is(start + 3, Op::Less)
                    && tokens.is(start + 5, Op::Greater)
                    && tokens.is(start + 6, Op::OpenParen);
                if !(allocation || cast || explicit)
                    || close - start > 9
                    || !(start..close).all(|k| match tokens.get(k).kind {
                        TokenKind::Name(name) => !name.is_reserved() || k == start + 2,
                        TokenKind::Number
                        | TokenKind::Op(Op::OpenParen | Op::CloseParen | Op::Plus | Op::Less | Op::Greater) => true,
                        _ => false,
                    })
                {
                    return;
                }
                let stops = self.program.stuck.len();
                let part = self.without_instances(|typer| {
                    typer.read_more(
                        start,
                        close,
                        scope,
                        |parser| Some(parser.expression()),
                        |typer, operand| typer.formation_type(operand, word, true),
                    )
                });
                self.program.stuck.truncate(stops);
                part.flatten()
            }
        };
        if let Some(part) = missing {
            let before = self.reports.len();
            self.report_formation(at, part);
            if explicit {
                self.mark_statement(before, at);
            }
        }
    }

    fn formation_type(&mut self, expr: ExprId, word: Symbol, nested: bool) -> Option<Part> {
        if !self.program.stuck.is_empty() {
            return None;
        }
        let (operand, cast) = match self.program.expr_kind(expr) {
            ExprKind::Call { callee, args } if args.len() == 1 => {
                let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
                let [part] = self.program.path(path) else { return None };
                let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let decl = self.program.decl(id);
                if path.global
                    || part.args.is_some()
                    || decl.scope != Program::FILE
                    || decl.at >= part.at
                    || decl.body.is_none()
                    || !decl.templates.is_empty()
                    || decl.params.len() != 1
                    || decl.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
                    || decl.constraint.is_some()
                {
                    return None;
                }
                (self.program.list(args).next()?, false)
            }
            ExprKind::Binary { op: Op::Plus, left, right }
                if nested
                    && word != Symbol::NOEXCEPT
                    && matches!(self.program.expr_kind(left), ExprKind::Literal(Literal::Number(..))) =>
            {
                (right, true)
            }
            ExprKind::New { .. } if !nested => (expr, false),
            ExprKind::Cast { .. } if word == Symbol::DECLTYPE => (expr, true),
            _ => return None,
        };
        let (ty, offset) = match (cast, self.program.expr_kind(operand)) {
            (true, ExprKind::Call { callee, args }) if matches!(word, Symbol::SIZEOF | Symbol::TYPEID) => {
                return self.explicit_query_type(callee, args);
            }
            (false, ExprKind::New { ty, args: Some(init), braces: false, size: None }) if init.is_empty() => (ty, 1),
            (true, ExprKind::Cast { kind: super::CastKind::Static, ty, value })
                if matches!(self.program.expr_kind(value), ExprKind::Literal(Literal::Number(..))) =>
            {
                (ty, 2)
            }
            _ => return None,
        };
        let TypeNode::Named { scope, .. } = self.program.node(ty) else { return None };
        let part = self.absent_argument(ty)?;
        let tokens = &self.program.tokens;
        let index = tokens.at_offset(self.start(operand)) + offset;
        (tokens.get(index).at == part.at
            && tokens.name(index) == Some(part.name)
            && !self.program.reaches(scope, |s| self.program.scope_of(s).unsure))
        .then_some(part)
    }

    fn explicit_query_type(&mut self, callee: ExprId, args: List) -> Option<Part> {
        let p = &self.program;
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let &[part] = p.path(path) else { return None };
        let param = p.list(part.args.filter(|list| list.len() == 1)?).next()?;
        let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let d = p.decl(id);
        if path.global
            || d.kind != DeclKind::Function
            || d.scope != Program::FILE
            || d.flags != Flags::default()
            || d.at >= part.at
            || d.body.is_none()
            || d.params.len() != 1
            || args.len() != 1
            || d.arguments.is_some()
            || p.decl(crate::model::rules::template_parameter(p, d)?).kind != DeclKind::TypeParameter
            || !matches!(p.expr_kind(p.list(args).next()?), ExprKind::Literal(Literal::Number(_, Some(_))))
            || !p.scope_of(d.scope).named(d.name).eq([id])
            || !self.clear_lookup(scope)
            || p.may_find_by_argument(d.name, None)
            || self.has_library_function(part.name)
            || !self.is_head_certain(id)
        {
            return None;
        }
        let name = self.absent_argument(param)?;
        let signature = self.signature(id).yes()?;
        let signature = self.types.signature(signature);
        (self.program.tokens.names.text(name.name).starts_with(|ch: char| ch.is_ascii_lowercase())
            && !self.is_unlisted_call(name.name)
            && !self.program.may_find_by_argument(name.name, None)
            && matches!(self.types.kind(signature.result.id), TyKind::Parameter(0))
            && signature.params[..] == [signature.result])
        .then_some(name)
    }

    fn report_formation(&mut self, at: u32, part: Part) {
        let parts = Parts { names: [part.name, Symbol::NONE], ..Parts::default() };
        let problem = Problem::Other { kind: &UNKNOWN_QUERY_TYPE, parts };
        if self.report(at, problem, &[]) {
            self.defer_field_operand(at, problem);
        }
    }

    pub(super) fn check_query(&mut self, expr: ExprId) {
        let Some(&scope) = self.program.homes.get(&expr) else { return };
        let Some(function) = self.context.function else { return };
        let decl = self.program.decl(function);
        if self.program.extent != Extent::Whole
            || self.context.live != Live::Always
            || self.context.lambda.is_some()
            || decl.kind != DeclKind::Function
            || self.context.behind_return
        {
            return;
        }
        let tokens = &self.program.tokens;
        let at = self.start(expr);
        let first = tokens.at_offset(at);
        let Some(word @ (Symbol::SIZEOF | Symbol::TYPEID)) = tokens.name(first) else { return };
        if word == Symbol::SIZEOF && !tokens.is(first + 1, Op::OpenParen) {
            if self.checked_caller(scope, at) {
                if let Some(name) = self.untyped_size(expr, first + 1) {
                    self.report_query(at, word, name);
                } else if let Some(name) = self.refused_size_operand(expr, first + 1) {
                    let before = self.reports.len();
                    self.report_query(at, word, name);
                    self.mark_statement(before, at);
                }
            }
            return;
        }
        let Some(close) = tokens.partner(first + 1).filter(|_| tokens.is(first + 1, Op::OpenParen)) else { return };
        let start = first + 2;
        if tokens.get(close).end != self.program.expr_span(expr).end || self.condition_steps >= STEPS {
            return;
        }
        let requested = word == Symbol::SIZEOF
            && !self.instances.querying
            && self.instances.active_default.is_none()
            && self.context.arguments.is_some_and(|args| self.instances.direct.contains(&(function, args)));
        if requested
            && decl.scope == Program::FILE
            && first > 0
            && tokens.name(first - 1) == Some(Symbol::RETURN)
            && start + 2 < close
            && tokens.name(start + 2) == Some(Symbol::NEW)
        {
            self.formed_operand(expr, true);
            return;
        }
        if requested && close == start {
            self.report(at, Problem::Other { kind: &EMPTY_SIZE, parts: Parts::default() }, &[]);
            return;
        }
        if requested
            && close == start + 3
            && tokens.name(start).is_some()
            && tokens.is(start + 1, Op::OpenBracket)
            && tokens.is(start + 2, Op::CloseBracket)
        {
            let Some(ty) =
                self.read_more(start, close, scope, |parser| parser.sized_type(), |typer, node| typer.resolve(node))
            else {
                return;
            };
            if matches!(self.types.kind(ty.id), TyKind::Array(_, None)) && !self.is_open(ty) {
                let parts = Parts { types: [Some(ty), None], ..Parts::default() };
                self.report(at, Problem::Other { kind: &UNSIZED_ARRAY, parts }, &[]);
            }
            return;
        }
        if word == Symbol::SIZEOF
            && close == start + 4
            && tokens.is(start + 1, Op::OpenBracket)
            && tokens.get(start + 2).kind == TokenKind::Number
            && tokens.is(start + 3, Op::CloseBracket)
            && self.checked_caller(scope, at)
        {
            let Some(number) = tokens.name(start).and_then(|name| Number::named(tokens.names.text(name))) else {
                return;
            };
            let Some(ty) =
                self.read_more(start, close, scope, |parser| parser.sized_type(), |typer, node| typer.resolve(node))
            else {
                return;
            };
            if self.types.kind(ty.id) == TyKind::Array(QTy::number(number), Some(0)) {
                let parts = Parts { types: [Some(ty), None], ..Parts::default() };
                self.report(at, Problem::Other { kind: &ZERO_EXTENT, parts }, &[]);
            }
            return;
        }
        if word == Symbol::SIZEOF
            && close == start + 1
            && self.context.arguments.is_none()
            && decl.templates.is_empty()
            && tokens.is(tokens.at_offset(decl.at) + 1, Op::OpenParen)
            && self.context.class.is_some_and(|id| {
                let class = self.program.decl(id);
                class.scope == Program::FILE
                    && class.inner == Some(decl.scope)
                    && class.templates.is_empty()
                    && class.arguments.is_none()
                    && self.program.bases_of(id).is_empty()
            })
            && decl.body.is_some_and(|body| self.program.stmts[body.0 as usize].1.start < at)
        {
            let Some(name) = tokens.name(start) else { return };
            let Found::Functions(ids) = self.program.find(&[name], false, scope, at, &self.library) else { return };
            let [id] = ids[..] else { return };
            let sibling = self.program.decl(id);
            if sibling.scope == decl.scope
                && sibling.kind == DeclKind::Function
                && sibling.body.is_some()
                && sibling.at < at
                && sibling.templates.is_empty()
                && sibling.arguments.is_none()
                && tokens.is(tokens.at_offset(sibling.at) + 1, Op::OpenParen)
                && self.program.scope_of(decl.scope).kind == ScopeKind::Class
                && self.program.scope_of(decl.scope).named(name).eq([id])
                && !self.program.reaches(scope, |id| self.program.scope_of(id).unsure)
            {
                let parts = Parts { names: [name, Symbol::NONE], ..Parts::default() };
                self.report(tokens.get(start).at, Problem::Other { kind: &METHOD_SIZE, parts }, &[]);
            }
            return;
        }
        let plain = decl.scope == Program::FILE && decl.templates.is_empty() && self.context.arguments.is_none();
        let method = self
            .program
            .scope_of(decl.scope)
            .owner
            .filter(|_| self.program.scope_of(decl.scope).kind == ScopeKind::Class);
        let method = method.is_some_and(|id| {
            let class = self.program.decl(id);
            class.templates.is_empty()
                && class.arguments.is_none()
                && !decl.flags.has(Flags::FRIEND)
                && !decl.templates.is_empty()
                && self.context.arguments.is_some()
        });
        if word == Symbol::SIZEOF
            && (plain || method)
            && (close == start + 1 || close == start + 2 && tokens.is(start + 1, Op::Amp))
        {
            let Some(name) = tokens.name(start) else { return };
            let Found::Decl(id) = self.program.find(&[name], false, scope, at, &self.library) else { return };
            let own = self.program.decl(id);
            let forward = plain
                && own.kind == DeclKind::Class
                && own.scope == Program::FILE
                && own.at < at
                && !own.flags.has(Flags::FRIEND)
                && tokens.is(tokens.at_offset(own.at) + 1, Op::Semicolon);
            let dependent = method && matches!(own.kind, DeclKind::TypeParameter | DeclKind::Alias);
            if !forward && !dependent {
                return;
            }
            let Some(ty) =
                self.read_more(start, close, scope, |parser| parser.sized_type(), |typer, node| typer.resolve(node))
            else {
                return;
            };
            let ty = self.types.referred(ty).0.without_const();
            if self.is_defined_behind(ty, at) {
                let parts = Parts { types: [Some(ty), None], ..Parts::default() };
                self.report(at, Problem::Other { kind: &SIZE_BEFORE_DEFINITION, parts }, &[]);
            }
            return;
        }
        if !plain || close <= start {
            return;
        }
        let simple = (start..close).all(|k| match tokens.get(k).kind {
            TokenKind::Name(name) => !name.is_reserved(),
            TokenKind::Number | TokenKind::Op(Op::OpenParen | Op::CloseParen | Op::Dot | Op::Plus | Op::Comma) => true,
            _ => false,
        });
        if !simple {
            let cast = tokens.name(start) == Some(Symbol::STATIC_CAST)
                && tokens.is(start + 1, Op::Less)
                && tokens.is(start + 3, Op::Greater)
                && tokens.is(start + 4, Op::OpenParen);
            let library = tokens.name(start) == Some(Symbol::STD) && tokens.is(start + 1, Op::Scope);
            let braces = tokens.name(start).is_some() && tokens.is(start + 1, Op::OpenBrace);
            if !(cast || library || braces)
                || !self.checked_caller(scope, at)
                || !(start..close).all(|k| {
                    matches!(
                        tokens.get(k).kind,
                        TokenKind::Name(_)
                            | TokenKind::Number
                            | TokenKind::Text
                            | TokenKind::Op(
                                Op::OpenParen
                                    | Op::CloseParen
                                    | Op::OpenBrace
                                    | Op::CloseBrace
                                    | Op::Scope
                                    | Op::Comma
                                    | Op::Less
                                    | Op::Greater
                            )
                    )
                })
            {
                return;
            }
        }
        let check_pair = !simple
            && word == Symbol::SIZEOF
            && !self.instances.querying
            && self.asked == 0
            && self.program.stuck.is_empty()
            && decl.body.is_some_and(|body| {
                let Some(StmtKind::Local(locals)) = self.direct_statement(body, at) else { return false };
                locals.len() == 1 && self.program.list(locals).any(|id| self.program.decl(id).init == Init::Value(expr))
            });
        let count = self.reports.len();
        let wrong = self.without_instances(|typer| {
            typer.read_more(
                start,
                close,
                scope,
                |parser| Some(parser.expression()),
                |typer, value| {
                    let names = typer.query_inputs(value, word, simple);
                    let conflict = if check_pair { typer.query_deduction(value, word) } else { None };
                    (names, conflict)
                },
            )
        });
        self.reports.truncate(count);
        if let Some((mut names, conflict)) = wrong {
            if let Some((site, problem)) = conflict {
                self.report(site, problem, &[]);
            }
            names.sort_unstable();
            names.dedup();
            for name in names {
                self.report_query(at, word, name);
            }
        }
    }

    fn query_deduction(&mut self, expr: ExprId, word: Symbol) -> Option<(u32, Problem)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let &[space, name] = self.program.path(path) else { return None };
        if space.name != Symbol::STD || args.len() != 2 || !self.checked_call(callee) {
            return None;
        }
        let Found::Library(target @ LibraryName::Function(k)) = self.program.found(callee, &self.library) else {
            return None;
        };
        let pair = {
            let mut items = self.program.list(args);
            [items.next()?, items.next()?].map(|expr| self.program.expr_kind(expr))
        };
        let [ExprKind::Literal(a), ExprKind::Literal(b)] = pair else { return None };
        let float = |arg| matches!(arg, Literal::Number(n, Some(_)) if n.is_float());
        if word == Symbol::NOEXCEPT {
            let integer = |arg| matches!(arg, Literal::Number(Number::Int32 | Number::Int64, Some(Constant::Int(_))));
            let other = |arg| float(arg) || matches!(arg, Literal::Text { wide: false, .. });
            if !(integer(a) && other(b) || integer(b) && other(a)) {
                return None;
            }
        } else if !float(a) || !float(b) {
            return None;
        }
        let values = [self.literal_value(a), self.literal_value(b)];
        let set = self.library.functions(k, &mut self.types);
        if !set.complete || values[0].ty == values[1].ty {
            return None;
        }
        let mut binary = set.list.iter().filter(|one| {
            let sig = self.types.signature(one.signature);
            sig.required <= 2 && (sig.variadic || sig.params.len() >= 2)
        });
        let one = binary.next()?;
        if binary.next().is_some() || one.templates != 1 {
            return None;
        }
        let sig = self.types.signature(one.signature);
        let (ty, Some(Binding::Lvalue)) = self.types.referred(sig.result) else { return None };
        if sig.variadic
            || sig.required != 2
            || sig.params[..] != [sig.result, sig.result]
            || !ty.constant
            || self.types.kind(ty.id) != TyKind::Parameter(0)
        {
            return None;
        }
        let at = name.at;
        let problem = Problem::NoOverload { callee: Callee::Library(target), member: Symbol::NONE, given: 2 };
        self.deduce(one, &[], &values).is_no().then_some((at, problem))
    }

    fn report_query(&mut self, at: u32, word: Symbol, missing: Symbol) {
        let parts = Parts { names: [word, missing], ..Parts::default() };
        self.report(at, Problem::Other { kind: &NO_OPERAND_TYPE, parts }, &[]);
    }

    pub(super) fn check_local_query(&mut self, decl: &Decl, node: TypeNodeId) {
        let (inner, pointer) = match self.program.node(node) {
            TypeNode::Pointer(to) => (to, true),
            _ => (node, false),
        };
        let TypeNode::Decltype(expr) = self.program.node(inner) else { return };
        if decl.kind != DeclKind::Variable || decl.flags.has(Flags::EXTERN) || self.context.behind_return {
            return;
        }
        let span = self.program.expr_span(expr);
        let tokens = &self.program.tokens;
        let Some(head) = tokens.at_offset(span.start).checked_sub(2) else { return };
        if tokens.name(head) != Some(Symbol::DECLTYPE)
            || tokens.partner(head + 1).is_none_or(|close| tokens.get(close - 1).end != span.end)
        {
            return;
        }
        let at = tokens.get(head).at;
        if self.program.scope_of(decl.scope).kind == ScopeKind::Block && !self.instances.querying {
            if let Some(part) = self.formation_type(expr, Symbol::DECLTYPE, false) {
                self.report_formation(at, part);
                return;
            }
        }
        let kind = match self.program.expr_kind(expr) {
            ExprKind::Construct { braces: true, .. } | ExprKind::Call { .. } | ExprKind::Member { .. } => {
                let simple = !matches!(self.program.expr_kind(expr), ExprKind::Construct { .. });
                let count = self.reports.len();
                let names = self.without_instances(|typer| typer.query_inputs(expr, Symbol::DECLTYPE, simple));
                self.reports.truncate(count);
                for name in names {
                    self.report_query(at, Symbol::DECLTYPE, name);
                }
                return;
            }
            ExprKind::Index { base, .. } | ExprKind::Unary { op: Op::Star, value: base, .. } => {
                let Some(object) = self.query_object(base) else { return };
                let builtin =
                    matches!(self.types.kind(object.ty.id), TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Number(_));
                if !builtin
                    && !(matches!(self.types.kind(object.ty.id), TyKind::Class(Owner::Library(_), _))
                        && (self.silent_value(expr).place == Place::Object
                            || !pointer && decl.init == Init::None && self.common_index_reference(object.ty, expr)))
                {
                    return;
                }
                if pointer {
                    &POINTER_TO_REFERENCE
                } else if decl.init == Init::None {
                    &UNBOUND_REFERENCE
                } else {
                    return;
                }
            }
            _ => return,
        };
        let parts = Parts { names: [decl.name, Symbol::NONE], ..Parts::default() };
        self.report(at, Problem::Other { kind, parts }, &[]);
    }

    fn common_index_reference(&mut self, owner: QTy, expr: ExprId) -> bool {
        let ExprKind::Index { args, .. } = self.program.expr_kind(expr) else { return false };
        if owner.constant || args.len() != 1 {
            return false;
        }
        let key = self.program.lists[args.start as usize] as usize;
        if self.values[key].is_none_or(|value| self.is_open(value.ty)) {
            return false;
        }
        let set = self.operators(Op::Index, owner, None);
        self.only_result(&set).is_some_and(|ty| self.types.referred(ty).1 == Some(Binding::Lvalue))
    }

    fn query_object(&mut self, expr: ExprId) -> Option<Value> {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        if !matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter)
            || decl.at >= self.start(expr)
            || self.has_auto(decl.ty?)
        {
            return None;
        }
        let ty = self.declared(id);
        let ty = self.types.referred(ty).0;
        (!self.is_open(ty)).then_some(Value::object(ty, Shape::Name))
    }

    fn size_operand(&self, expr: ExprId, first: u32) -> Option<ExprId> {
        let operand = ExprId(expr.0.checked_sub(1)?);
        let span = self.program.expr_span(operand);
        (span.start == self.program.tokens.get(first).at && span.end == self.program.expr_span(expr).end)
            .then_some(operand)
    }

    fn untyped_size(&self, expr: ExprId, first: u32) -> Option<Symbol> {
        let operand = self.size_operand(expr, first)?;
        match self.program.expr_kind(operand) {
            ExprKind::Unary { op: Op::Minus | Op::Star, value, postfix: false } => {
                let ExprKind::Call { callee, args } = self.program.expr_kind(value) else { return None };
                self.missing_query_name(callee).filter(|_| {
                    self.program
                        .list(args)
                        .all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
                })
            }
            ExprKind::Call { callee, args } if args.len() == 1 && self.checked_call(callee) => {
                let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
                let [id] = ids[..] else { return None };
                let decl = self.program.decl(id);
                if decl.scope != Program::FILE
                    || decl.body.is_none()
                    || !decl.templates.is_empty()
                    || decl.params.len() != 1
                    || decl.flags.has(Flags::VARIADIC)
                {
                    return None;
                }
                let arg = self.program.list(args).next()?;
                let root = match self.program.expr_kind(arg) {
                    ExprKind::Member { base, arrow: false, .. } | ExprKind::Index { base, .. } => base,
                    _ => arg,
                };
                self.missing_query_name(root)
            }
            _ => None,
        }
    }

    fn query_inputs(&mut self, expr: ExprId, word: Symbol, simple: bool) -> Vec<Symbol> {
        if simple {
            let mut names = Vec::new();
            if word == Symbol::SIZEOF {
                self.missing_size_arguments(expr, &mut names);
            }
            names.extend(self.untyped_operand(expr, word));
            return names;
        }
        let missing = |args| self.program.list(args).filter_map(|arg| self.missing_query_name(arg)).collect();
        let ty = match self.program.expr_kind(expr) {
            ExprKind::Cast { kind: super::CastKind::Static, ty, .. } => ty,
            ExprKind::Construct { ty, args, braces: true } if args.is_empty() => ty,
            ExprKind::Construct { args, braces: true, .. } if word == Symbol::SIZEOF => return missing(args),
            ExprKind::Call { callee, args }
                if word == Symbol::SIZEOF
                    && matches!(
                        self.program.found(callee, &self.library),
                        Found::Library(LibraryName::Function(_))
                    ) =>
            {
                return missing(args)
            }
            _ => return Vec::new(),
        };
        let TypeNode::Named { path, scope } = self.program.node(ty) else { return Vec::new() };
        let [part] = self.program.path(path) else { return Vec::new() };
        let text = self.program.tokens.names.text(part.name);
        if !path.global
            && part.args.is_none()
            && !part.name.is_reserved()
            && !text.starts_with("__")
            && Number::named(text).is_none()
            && self.program.find_path(path, scope, &self.library) == Found::Nothing
            && !self.library.is_known_somewhere(text)
            && !self.program.decls.iter().any(|decl| decl.name == part.name || decl.kind == DeclKind::Import)
        {
            vec![part.name]
        } else {
            Vec::new()
        }
    }

    fn query_sum(&mut self, right: ExprId) -> bool {
        let ExprKind::Binary { op: Op::Plus, left, right } = self.program.expr_kind(right) else { return false };
        let (Some(a), Some(b)) = (self.query_object(left), self.query_object(right)) else { return false };
        a.ty == b.ty
            && matches!(self.types.kind(a.ty.id), TyKind::Class(Owner::Script(_), _))
            && self.operator(Op::Plus, &a, Some(&b)).is_no()
    }

    fn query_call_result(&mut self, base: ExprId) -> Option<Value> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(base) else { return None };
        let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let decl = self.program.decl(id);
        if !self.checked_call(callee)
            || decl.scope != Program::FILE
            || !decl.templates.is_empty()
            || decl.body.is_none()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
            || decl.params.len() != args.len()
            || self.has_auto(decl.ty?)
            || !self
                .program
                .list(args)
                .all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
        {
            return None;
        }
        let signature = self.signature(id).yes()?;
        let signature = self.types.signature(signature);
        let result = signature.result;
        if !self.program.list(args).zip(signature.params.iter()).all(|(arg, param)| {
            matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(number, _)) if param.without_const() == QTy::number(number))
        }) { return None; }
        matches!(self.types.kind(result.id), TyKind::Number(_)).then_some(Value::temporary(result, Shape::Call))
    }

    fn untyped_operand(&mut self, expr: ExprId, word: Symbol) -> Option<Symbol> {
        match self.program.expr_kind(expr) {
            ExprKind::Binary { op: Op::Comma, right, .. } if word == Symbol::SIZEOF => {
                return self.missing_query_name(right)
            }
            ExprKind::Binary { op: Op::Plus, left, right }
                if matches!(self.program.expr_kind(left), ExprKind::Literal(Literal::Number(..)))
                    && self.query_sum(right) =>
            {
                return Some(Symbol::NONE)
            }
            _ => {}
        }
        let mut root = expr;
        while let ExprKind::Binary { op: Op::Plus, left, right } = self.program.expr_kind(root) {
            if word == Symbol::SIZEOF {
                if let Some(a) = self.query_object(left) {
                    if matches!(self.types.kind(a.ty.id), TyKind::Class(Owner::Script(_), _)) {
                        let b = match self.program.expr_kind(right) {
                            ExprKind::Literal(Literal::Number(..)) => Some(self.silent_value(right)),
                            _ => self.query_object(right),
                        };
                        return self.operator(Op::Plus, &a, Some(&b?)).is_no().then_some(Symbol::NONE);
                    }
                }
            }
            root = left;
        }
        if word == Symbol::SIZEOF && root != expr {
            if let Some(name) = self.missing_query_name(root) {
                return Some(name);
            }
        }
        let member = match self.program.expr_kind(root) {
            ExprKind::Call { callee, args } => {
                if root == expr {
                    if let Some(name) = self.unmatched_query_call(callee, args) {
                        return Some(name);
                    }
                }
                if self.checked_call(callee) && self.program.found(callee, &self.library) == Found::Nothing {
                    let (at, name) = self.missing_type_input(root)?;
                    return (at == self.start(callee) && self.missing_without_adl(callee, args)).then_some(name);
                }
                callee
            }
            _ => root,
        };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(member) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let object = match self.program.expr_kind(base) {
            ExprKind::Call { .. } if word == Symbol::DECLTYPE => self.query_call_result(base),
            _ => self.query_object(base),
        }?;
        let own = matches!(self.types.kind(object.ty.id), TyKind::Class(Owner::Script(_), _) | TyKind::Number(_));
        (own && !self.library.has_function(self.program.tokens.names.text(part.name))
            && self.member(&object, part.name, false).is_no())
        .then_some(Symbol::NONE)
    }

    fn missing_size_arguments(&self, expr: ExprId, names: &mut Vec<Symbol>) {
        let mut pending = vec![expr];
        while let Some(one) = pending.pop() {
            match self.program.expr_kind(one) {
                ExprKind::Binary { op: Op::Plus, left, right } => pending.extend([left, right]),
                ExprKind::Call { args, .. } | ExprKind::Construct { args, .. } => {
                    for arg in self.program.list(args) {
                        names.extend(self.missing_query_name(arg));
                        pending.push(arg);
                    }
                }
                _ => {}
            }
        }
    }

    fn missing_query_name(&self, expr: ExprId) -> Option<Symbol> {
        let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return None };
        let [part] = self.program.path(path) else { return None };
        (part.name != Symbol::NULL
            && self.program.found(expr, &self.library) == Found::Nothing
            && self.checked_call(expr)
            && self.is_undeclared(expr)
            && !self.library.is_known_somewhere(self.program.tokens.names.text(part.name))
            && !self.program.decls.iter().any(|decl| decl.name == part.name))
        .then_some(part.name)
    }

    fn unmatched_query_call(&mut self, callee: ExprId, args: List) -> Option<Symbol> {
        let Found::Functions(ids) = self.program.found(callee, &self.library) else { return None };
        if let [id] = ids[..] {
            let decl = *self.program.decl(id);
            if decl.scope != Program::FILE
                || decl.templates.len() != 1
                || decl.params.len() != 1
                || decl.constraint.is_some()
                || decl.body.is_none()
                || args.len() != 1
                || !self.checked_call(callee)
                || !self.is_head_certain(id)
                || self.program.scope_of(decl.scope).named(decl.name).count() != 1
            {
                return None;
            }
            let name = self.missing_query_name(self.program.list(args).next()?)?;
            let signature = self.signature(id).yes()?;
            let signature = self.types.signature(signature);
            return (matches!(self.types.kind(signature.result.id), TyKind::Parameter(0))
                && signature.params.first() == Some(&signature.result))
            .then_some(name);
        }
        if ids.len() < 2
            || args.is_empty()
            || !ids.iter().all(|&id| {
                let decl = self.program.decl(id);
                decl.scope == Program::FILE
                    && decl.templates.is_empty()
                    && decl.params.len() == args.len()
                    && decl.constraint.is_none()
                    && decl.body.is_some()
                    && !decl.flags.has(Flags::VARIADIC)
            })
        {
            return None;
        }
        let called = self.silent_value(callee);
        let set = self.callable(&called).yes().filter(|set| set.complete && set.list.len() == ids.len())?;
        let args: Vec<ExprId> = self.program.list(args).collect();
        let args = args.into_iter().map(|arg| self.query_object(arg)).collect::<Option<Vec<_>>>()?;
        if args
            .iter()
            .any(|arg| !matches!(self.types.kind(arg.ty.id), TyKind::Class(Owner::Library(_), _) | TyKind::Number(_)))
        {
            return None;
        }
        let call = Call { object: None, explicit: &[], args: &args, how: super::Init::Argument };
        matches!(self.choose(&set, call), Choice::Nothing).then_some(Symbol::NONE)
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

    pub(super) fn read_more<T, R>(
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

#[cfg(test)]
mod tests {
    use crate::model::typer::call::tests::messages_of_instances as messages;

    #[test]
    fn sizeof_requires_a_bound_in_a_selected_body() {
        let head = "template<class T> int64 width(T value) { return sizeof(T[]); }";
        let check = |use_it: &str| messages(&format!("{head} int64 main() {{ {use_it} return 0; }}"));
        assert!(check("if constexpr (false) { width(7); }").is_empty());
        assert!(check("int64 n = sizeof(width(7));").is_empty());
        assert_eq!(check("width(7);"), ["`sizeof` needs a number of elements in `int32[]`"]);
    }

    #[test]
    fn decltype_uses_the_common_index_result_without_reading_the_index() {
        let check = |decl: &str| {
            messages(&format!(
                "std::map<int32, int64> table; void f(int64& n) {{ decltype(table[\"x\"]) {decl}; }} int64 main() {{ return 0; }}"
            ))
        };
        assert!(check("value = n").is_empty());
        assert_eq!(check("value"), ["`decltype` names a reference here, so `value` needs an initializer"]);
    }

    #[test]
    fn sizeof_leaves_instantiation_to_evaluated_uses() {
        for (decl, local, expr) in [
            (
                "template<class T> struct W { T v; W operator+(const W& other) const { T s; s.missing = 1; return *this; } };",
                "W<S> w;",
                "w + w",
            ),
            ("template<class T> int32 operator+(T a, T b) { return a.missing; }", "S s;", "s + s"),
            ("template<class T> int32 read(T a) { return a.missing; }", "S s;", "read(s)"),
        ] {
            let check = |body: &str| {
                messages(&format!("struct S {{ int32 n; }}; {decl} void f() {{ {local} {body} }} int64 main() {{ return 0; }}"))
            };
            let query = format!("int64 bytes = sizeof({expr});");
            let use_it = format!("auto result = {expr};");
            assert!(check(&query).is_empty(), "{expr}");
            for body in [format!("{use_it} {query}"), format!("{query} {use_it}")] {
                assert_eq!(check(&body), ["no field `missing` on type `S`"], "{body}");
            }
        }
    }
}

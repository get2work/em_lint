mod demand;
mod implicit;

use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::Arc;

use super::bases::{Lookup, Origin};
use super::{Answer, Call, Context, Known, Shape, Typer, Use, Value};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::problem::{AccessUse, Kind, Parts as Named, Problem, Report};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Span, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::tokens::Tokens;
use crate::model::types::{ArgsId, Binding, Candidate, Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

static SIZED_LATER: Kind = Kind {
    rule: "order",
    text: "`sizeof({name})` needs the size of {type}, which is defined below this class; define it above",
    live: &[Live::Always],
    silent: None,
};

const MOST: usize = 5000;

#[derive(Default)]
pub(super) struct Instances {
    pub(super) demanded: HashSet<u32>,
    pub(super) omitted: HashMap<u32, Vec<u32>>,
    known: HashSet<(DeclId, ArgsId)>,
    pub(super) direct: HashSet<(DeclId, ArgsId)>,
    pub(super) binding_calls: HashSet<(DeclId, ArgsId)>,
    pub(super) class_inputs: HashSet<(DeclId, ArgsId)>,
    pub(super) definition_calls: HashMap<DeclId, HashSet<ArgsId>>,
    lookups: HashMap<StmtId, Report>,
    operators: HashSet<(OperatorKey, Option<QTy>)>,
    pub(super) empty_test: Option<ExprId>,
    scalar_calls: HashMap<ExprId, (DeclId, ExprId, Number)>,
    pub(super) query_methods: HashMap<u32, DeclId>,
    pub(super) selected_methods: HashSet<DeclId>,
    #[cfg(feature = "cli")]
    pub(super) full_methods: HashMap<DeclId, u32>,
    pub(super) specifications: HashMap<DeclId, Option<Problem>>,
    pub(super) value_calls: HashSet<(DeclId, ArgsId)>,
    pub(super) owner_calls: HashMap<(DeclId, ArgsId), ExprId>,
    pub(super) text_sites: HashMap<(ExprId, Option<ArgsId>), (Symbol, QTy)>,
    waiting: Vec<(DeclId, ArgsId)>,
    known_defaults: HashMap<(DeclId, ArgsId), Option<DefaultDemand>>,
    waiting_defaults: Vec<(DeclId, DeclId, ArgsId)>,
    other_calls: HashMap<(u32, u32), Arc<[u32]>>,
    statements: OnceCell<HashSet<ExprId>>,
    pub(super) active_default: Option<(DeclId, Span)>,
    parts: HashMap<DeclId, Rc<Parts>>,
    special: Option<HashSet<Symbol>>,
    certain: HashMap<DeclId, bool>,
    condition_names: OnceCell<ConditionNames>,
    places: Parts,
    pub(super) range: (u32, u32),
    pub(super) element: Option<(DeclId, QTy)>,
    expanded: usize,
    pub(super) querying: bool,
}

type OperatorKey = (ScopeId, Symbol, u32);

fn operator_key(decl: &Decl) -> OperatorKey {
    let qualifiers = Flags::CONST.with(Flags::LVALUE_ONLY).with(Flags::RVALUE_ONLY);
    (decl.scope, decl.name, decl.flags.0 & qualifiers.0)
}

struct DefaultDemand {
    wanted: QTy,
    call: u32,
    others: Vec<u32>,
}

#[derive(Default)]
struct ConditionNames {
    concepts: HashSet<Symbol>,
    alias_templates: HashSet<Symbol>,
}

#[derive(Default)]
pub(super) struct Parts {
    exprs: Vec<ExprId>,
    decls: Vec<DeclId>,
}

fn opens_list(tokens: &Tokens, from: u32, to: u32) -> bool {
    (from..to).any(|k| tokens.is(k, Op::Less))
}

impl Typer {
    /// The compiler reads the body of a template once more for every call, with the types of that call.
    /// `template<> int32 Box<int32>::size() { ... }` replaces the body, and the class does not list it.
    fn has_special_body(&mut self, method: DeclId, object: Option<&Value>) -> bool {
        let decl = self.program.decl(method);
        let name = decl.name;
        if matches!(decl.kind, DeclKind::Conversion | DeclKind::Operator(Op::Arrow)) {
            let overrides = &self.instances.operators;
            let receiver = object.map(|value| value.ty.without_const());
            let key = operator_key(decl);
            return overrides.contains(&(key, receiver)) || overrides.contains(&(key, None));
        }
        if self.instances.special.is_none() {
            self.instances.special = Some(self.special_methods());
        }
        self.instances.special.as_ref().is_some_and(|names| names.contains(&name))
    }

    pub(super) fn operator_overrides(&mut self) {
        if self.program.operator_owners.is_empty() {
            return;
        }
        let before = self.reports.len();
        self.without_instances(|typer| {
            for k in 0..typer.program.operator_owners.len() {
                let (method, node) = typer.program.operator_owners[k];
                let ty = typer.resolve(node);
                let owner = (!typer.is_open(ty)).then(|| ty.without_const());
                typer.instances.operators.insert((operator_key(typer.program.decl(method)), owner));
            }
        });
        self.reports.truncate(before);
    }

    fn special_methods(&self) -> HashSet<Symbol> {
        let tokens = &self.program.tokens;
        let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::OpenParen].iter().any(|&op| tokens.is(k, op));
        let mut found = HashSet::default();
        for first in (0..tokens.len()).filter(|&k| tokens.name(k) == Some(Symbol::TEMPLATE)) {
            if tokens.is(first + 1, Op::Less) && tokens.is(first + 2, Op::Greater) {
                let Some(end) = (first + 3..tokens.len()).find(|&k| ends(k)) else { break };
                let operator = |k| tokens.name(k) == Some(Symbol::OPERATOR);
                if tokens.is(end - 2, Op::Scope) && !(first + 3..end).any(operator) {
                    found.extend(tokens.name(end - 1));
                }
            }
        }
        found
    }

    pub(super) fn without_instances<T>(&mut self, read: impl FnOnce(&mut Typer) -> T) -> T {
        let bodies = self.instances.waiting.len();
        // A cached operator choice skips the instance request on the next use.
        let choices = std::mem::take(&mut self.library.operators_chosen);
        let querying = std::mem::replace(&mut self.instances.querying, true);
        let result = read(self);
        self.instances.querying = querying;
        self.library.operators_chosen = choices;
        for one in self.instances.waiting.split_off(bodies) {
            self.instances.known.remove(&one);
        }
        result
    }

    pub(super) fn need_instance(&mut self, set: &Overloads, candidate: &Candidate, call: Call) {
        self.request_instance(set, candidate, call, None);
    }

    pub(super) fn request_instance(
        &mut self,
        set: &Overloads,
        candidate: &Candidate,
        call: Call,
        site: Option<(ExprId, Option<DeclId>)>,
    ) {
        let in_field = self.context.class.is_some() && self.context.function.is_none() && self.context.lambda.is_none();
        let Some(id) = candidate.decl.filter(|_| self.context.live == Live::Always && !in_field) else { return };
        let Some(&one) = set.list.iter().find(|one| one.decl == Some(id)) else { return };
        if self.instances.element.is_some() && (!set.complete || set.list.len() != 1) {
            return;
        }
        if set.list.len() > 1 && self.is_open(self.types.signature(candidate.signature).result) {
            return;
        }
        let in_class = self.program.scope_of(self.program.decl(id).scope).kind == ScopeKind::Class;
        if in_class && self.has_special_body(id, call.object) {
            return;
        }
        let decl = *self.program.decl(id);
        if in_class {
            self.sizes_explicit(&decl, call.explicit);
        }
        let scope = self.program.scope_of(decl.scope);
        let scope_kind = scope.kind;
        let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class);
        let generic = class.filter(|&class| !self.program.decl(class).templates.is_empty());
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let auto = |typer: &Typer, param: DeclId| typer.program.decl(param).ty.filter(|&node| typer.has_auto(node));
        let short = decl.templates.is_empty() && params.iter().any(|&param| auto(self, param).is_some());
        if decl.body.is_none() || decl.templates.is_empty() && generic.is_none() && !short {
            return;
        }
        if short && (generic.is_some() || params.len() != call.args.len()) {
            return;
        }
        if self.types.signature(candidate.signature).params.len() != call.args.len() && decl.kind == DeclKind::Lambda {
            return;
        }
        let special = |id: &DeclId| self.program.decl(*id).flags.has(Flags::SPECIALIZED);
        if class.is_some_and(|class| special(&class)) || self.instances.known.len() >= MOST {
            return;
        }
        let others: Vec<DeclId> = scope.named(decl.name).filter(special).collect();
        let is_open = self.types.signature(candidate.signature).params.iter().any(|&param| self.is_open(param));
        for other in others {
            let Answer::Yes(own) = self.signature(other) else { return };
            if is_open || self.types.signature(own).params == self.types.signature(candidate.signature).params {
                return;
            }
        }
        let mut args: Vec<QTy> = Vec::new();
        if let Some(class) = generic {
            let Some(object) = call.object else { return };
            match self.types.kind(object.ty.id) {
                TyKind::Class(Owner::Script(owner), list) if owner == class => {
                    args.extend(self.types.args(list).iter())
                }
                _ => return,
            }
        }
        if short {
            for (&param, arg) in params.iter().zip(call.args) {
                let ty = match auto(self, param) {
                    Some(node) => self.deduce_auto(node, arg),
                    None => self.declared(param),
                };
                args.push(ty);
            }
        } else if !decl.templates.is_empty() {
            let mut values = call.args.to_vec();
            for value in &mut values {
                let TyKind::Functions(own) = self.types.kind(value.ty.id) else { continue };
                if let [Candidate { signature, templates: 0, on_object: false, .. }] = self.types.set(own).list[..] {
                    let function = self.types.id(TyKind::Function(signature)).plain();
                    value.ty = self.types.pointer(function);
                }
            }
            let Answer::Yes(own) = self.deduced_arguments(&one, call.explicit, &values) else { return };
            args.extend(&own[usize::from(one.first)..]);
        }
        if args.iter().any(|&arg| self.is_open(arg)) {
            return;
        }
        // The only candidate: if its head does not fit, the call itself is an error.
        let is_only =
            set.complete && set.list.len() == 1 && self.program.scope_of(decl.scope).named(decl.name).count() == 1;
        if !is_only && !self.is_head_certain(id) {
            return;
        }
        let args = self.types.arguments(&args);
        if self.instances.known.insert((id, args)) {
            self.instances.waiting.push((id, args));
        }
        if let Some((expr, selected)) = site.filter(|_| is_only && !self.instances.querying) {
            if selected == Some(id) || selected.is_none() && self.selected_owner_pointer(set, call, args, id) {
                self.owner_call(expr, id, args, candidate, call);
                if selected == Some(id)
                    && decl.scope == crate::model::program::Program::FILE
                    && call.explicit.is_empty()
                    && call.args.first().is_some_and(|a| a.shape == Shape::Name && self.is_script_class(a.ty))
                    && self.types.args(args).iter().any(|v| matches!(self.types.kind(v.id), TyKind::Constant(_)))
                    && self.context.in_body_prefix
                    && self.plain_operator_body()
                    && self.deduction_site(expr).and_then(|stmt| self.statement_value(stmt)) == Some(expr)
                    && matches!(self.program.expr_kind(expr), ExprKind::Call { callee, .. } if self.checked_call(callee))
                {
                    self.instances.class_inputs.insert((id, args));
                }
            }
        }
        if self.instances.querying
            || decl.templates.is_empty()
            || !matches!(scope_kind, ScopeKind::File | ScopeKind::Namespace)
        {
            return;
        }
        if is_only
            && decl.scope == crate::model::program::Program::FILE
            && !self.context.behind_return
            && !self.context.after_exit
            && self.instances.active_default.is_none()
            && self.instances.element.is_none()
            && call.object.is_none()
            && site.is_some_and(|(expr, selected)| {
                let ExprKind::Call { callee, .. } = self.program.expr_kind(expr) else { return false };
                self.checked_call(callee) || selected == Some(id) && self.explicit_definition_call(callee, id, call)
            })
        {
            self.instances.definition_calls.entry(id).or_default().insert(args);
            if let Some((expr, Some(selected))) = site {
                if selected == id && self.context.in_body_prefix && self.asked == 0 && call.explicit.is_empty() {
                    self.record_scalar_call(expr, id, args, call.args);
                }
            }
        }
        let site = site.filter(|_| is_only && call.args.len() < params.len() && call.object.is_none());
        let call_site = site.and_then(|(expr, _)| self.default_call(id, expr));
        for (index, &param) in params.iter().enumerate().skip(call.args.len()) {
            if !matches!(self.program.decl(param).init, Init::Value(_)) {
                continue;
            }
            let instances = &mut self.instances;
            let demand = instances.known_defaults.entry((param, args)).or_insert_with(|| {
                instances.waiting_defaults.push((id, param, args));
                None
            });
            let Some(call) = call_site else { continue };
            let Some(&wanted) = self.types.signature(one.signature).params.get(index) else { continue };
            if !matches!(self.types.kind(wanted.id), TyKind::Number(_)) {
                continue;
            }
            match demand {
                Some(previous) if previous.wanted == wanted => previous.others.push(call),
                Some(_) => {}
                None => *demand = Some(DefaultDemand { wanted, call, others: Vec::new() }),
            }
        }
    }

    pub(in crate::model) fn defer_lookup(&mut self, stmt: StmtId, at: u32, kind: &'static Kind, parts: Named) {
        let problem = Problem::Other { kind, parts };
        let report = Report { at, live: Live::Always, in_instance: false, local: Some(LocalCheck::Lookup), problem };
        self.instances.lookups.insert(stmt, report);
    }

    pub(super) fn instance_statement(&mut self, stmt: StmtId, function: DeclId, args: ArgsId) -> bool {
        if self.context.after_exit {
            return !matches!(
                self.program.decl(function).kind,
                DeclKind::Conversion | DeclKind::Operator(Op::Arrow | Op::Equal)
            );
        }
        if !self.instances.lookups.is_empty()
            && self.instances.definition_calls.get(&function).is_some_and(|calls| calls.contains(&args))
        {
            if let Some(report) = self.instances.lookups.remove(&stmt) {
                self.reports.push(report);
            }
        }
        true
    }

    fn record_scalar_call(&mut self, expr: ExprId, id: DeclId, args: ArgsId, values: &[Value]) {
        let ([ty], [arg]) = (&self.types.args(args)[..], values) else { return };
        let Some(number) = self.number_of(*ty) else { return };
        let d = self.program.decl(id);
        if *ty != arg.ty || ty.constant || arg.shape != Shape::Literal || d.params.len() != 1 {
            return;
        }
        let Some(StmtKind::Block(body)) = d.body.map(|stmt| self.program.stmt_kind(stmt)) else { return };
        let Some(first) = self.program.list(body).next() else { return };
        let StmtKind::Return(Some(call)) = self.program.stmt_kind(first) else { return };
        let ExprKind::Call { callee, .. } = self.program.expr_kind(call) else { return };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return };
        if self.program.path(path).len() == 2 && !self.has_library_function(d.name) && self.is_head_certain(id) {
            self.instances.scalar_calls.insert(expr, (id, callee, number));
        }
    }

    pub(in crate::model) fn scalar_call(&self, expr: ExprId) -> Option<(DeclId, ExprId, Number)> {
        self.instances.scalar_calls.get(&expr).copied()
    }

    fn explicit_definition_call(&mut self, callee: ExprId, id: DeclId, call: Call) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return false };
        let &[part] = self.program.path(path) else { return false };
        let decl = *self.program.decl(id);
        !path.global
            && part.name == decl.name
            && part.at > decl.at
            && self.asked == 0
            && call.explicit.len() == decl.templates.len()
            && call.explicit.iter().all(|&ty| self.number_of(ty).is_some())
            && call.args.len() == decl.params.len()
            && call
                .args
                .iter()
                .all(|arg| matches!(arg.shape, Shape::Literal | Shape::Name) && self.number_of(arg.ty).is_some())
            && self.checked_caller(scope, part.at)
            && self.program.stuck.is_empty()
            && !self.program.may_find_by_argument(part.name, None)
            && !self.has_library_function(part.name)
            && self.is_head_certain(id)
    }

    fn default_call(&mut self, function: DeclId, expr: ExprId) -> Option<u32> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let decl = self.program.decl(function);
        if !self.in_plain_function()
            || self.context.behind_return
            || self.program.extent != Extent::Whole
            || !self.has_main()
            || !self.program.stuck.is_empty()
            || !self.program.unread.is_empty()
            || decl.kind != DeclKind::Function
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
            || decl.flags.has(Flags::FRIEND)
            || self.returns_several(function)
            || self.program.list::<DeclId>(decl.params).any(|id| self.program.decl(id).flags.has(Flags::PACK))
            || self.program.path(path).last()?.name != decl.name
            || !self.is_head_certain(function)
        {
            return None;
        }
        self.is_expression_statement(expr).then(|| self.start(callee))
    }

    pub(super) fn is_expression_statement(&self, expr: ExprId) -> bool {
        let statements = self.instances.statements.get_or_init(|| {
            self.program
                .stmts
                .iter()
                .filter_map(|&(kind, _)| match kind {
                    StmtKind::Expr(id) => Some(id),
                    _ => None,
                })
                .collect()
        });
        statements.contains(&expr)
    }

    pub(super) fn need_open_instance(&mut self, callee: ExprId, call: Call) {
        let given = call.args.len();
        if let ExprKind::Member { path, .. } = self.program.expr_kind(callee) {
            let [part] = self.program.path(path) else { return };
            let Some(object) = call.object else { return };
            if call.explicit.is_empty() || self.context.live != Live::Always || self.instances.querying {
                return;
            }
            let Lookup::Found(found) = self.lookup(object.ty, part.name) else { return };
            let Origin::Script(decls) = &found.origin else { return };
            let &[id] = decls.as_slice() else { return };
            let method = *self.program.decl(id);
            let packed = |id| self.program.decl(id).flags.has(Flags::PACK);
            let fixed = self.program.list(method.params).position(packed);
            let prefix = self.program.list(method.templates).position(packed);
            if method.kind == DeclKind::Function
                && method.constraint.is_none()
                && fixed.is_some_and(|n| n <= given && n + 1 == method.params.len())
                && prefix.is_some_and(|n| call.explicit.len() <= n)
                && self.is_head_certain(id)
                && !self.has_special_body(id, call.object)
            {
                self.sizes_explicit(&method, call.explicit);
            }
            return;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return };
        let &[id] = &list[..] else { return };
        let decl = *self.program.decl(id);
        let is_pack = |id: DeclId| self.program.decl(id).flags.has(Flags::PACK);
        let fixed = self.program.list(decl.params).filter(|&param| !is_pack(param)).count();
        let file = matches!(self.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        let asked = file && decl.body.is_some() && decl.constraint.is_none() && given >= fixed;
        let packed = self.program.list(decl.templates).any(is_pack);
        if !asked || !packed || self.context.live != Live::Always || self.instances.known.len() >= MOST {
            return;
        }
        self.check_pack(id, given);
        let only = self.program.scope_of(decl.scope).named(decl.name).count() == 1;
        let bound = if only && self.is_head_certain(id) && self.certain_pack_call(callee, id, call) {
            let context = Context { arguments: None, ..self.context };
            self.within(context, |typer| typer.bind_pack(id, call))
        } else {
            None
        };
        let types = bound.unwrap_or_else(|| {
            (0..decl.templates.len()).map(|k| self.types.id(TyKind::Parameter(k as u16)).plain()).collect()
        });
        let args = self.types.arguments(&types);
        if self.instances.known.insert((id, args)) {
            self.instances.waiting.push((id, args));
        }
    }

    pub(super) fn active_pack(&self) -> Option<(DeclId, DeclId, usize)> {
        let args = self.types.args(self.context.arguments?);
        let function = self.program.decl(self.context.function?);
        let pack = self.program.list::<DeclId>(function.templates).last()?;
        let param = self.program.list::<DeclId>(function.params).last()?;
        let packed = self.program.decl(pack).flags.has(Flags::PACK) && self.program.decl(param).flags.has(Flags::PACK);
        (packed && !args.iter().any(|&ty| self.is_open(ty))).then_some((pack, param, function.templates.len() - 1))
    }

    pub(super) fn expanded_arguments(&mut self, values: &[Value], usage: Use) -> Option<Vec<Value>> {
        if self.instances.element.is_some() || self.context.live != Live::Always {
            return None;
        }
        let (pack, param, fixed) = self.active_pack()?;
        let args = Rc::clone(self.types.args(self.context.arguments?));
        let elements = args.get(fixed..)?;
        let node = *self.program.expanded.get(&self.program.decl(param).ty?)?;
        let mut result = Vec::new();
        for &value in values {
            let ExprKind::Expand(inner) = self.program.expr_kind(value.expr?) else {
                result.push(value);
                continue;
            };
            let span = self.program.expr_span(inner);
            let parts = self.parts_within((span.start, span.end));
            let nested = |&id: &ExprId| matches!(self.program.expr_kind(id), ExprKind::Expand(other) if other != inner);
            if !parts.decls.is_empty()
                || parts.exprs.iter().any(nested)
                || !parts.exprs.iter().any(|&id| self.program.found(id, &self.library) == Found::Decl(param))
            {
                return None;
            }
            self.instances.expanded = self.instances.expanded.saturating_add(elements.len());
            if self.instances.expanded > MOST {
                return None;
            }
            let previous = self.declared[param.0 as usize];
            self.forget(&parts);
            for &ty in elements {
                self.instances.element = Some((pack, ty));
                let declared = self.resolve(node);
                self.set_declared(param, declared);
                let one = self.value(inner, usage);
                self.declared[param.0 as usize] = previous;
                self.instances.element = None;
                self.forget(&parts);
                result.push(one);
            }
        }
        Some(result)
    }

    /// The compiler reads the destructor and every virtual method for each object of a class template.
    pub(super) fn need_methods(&mut self, object: QTy) {
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(object.id) else { return };
        let decl = self.program.decl(class);
        let own =
            self.context.live == Live::Always && !decl.templates.is_empty() && !decl.flags.has(Flags::SPECIALIZED);
        let Some(scope) = decl.inner.filter(|_| own && !self.is_open(object)) else { return };
        if self.instances.known.len() >= MOST {
            return;
        }
        for id in self.program.scope_of(scope).decls() {
            let decl = self.program.decl(id);
            let read =
                decl.kind == DeclKind::Destructor || decl.kind == DeclKind::Function && decl.flags.has(Flags::VIRTUAL);
            if read && decl.body.is_some() && decl.templates.is_empty() && self.instances.known.insert((id, args)) {
                self.instances.waiting.push((id, args));
            }
        }
    }

    pub fn instantiated(&self) -> Vec<DeclId> {
        let mut all: Vec<DeclId> = self.instances.known.iter().map(|&(id, _)| id).collect();
        all.sort_unstable();
        all.dedup();
        all
    }

    pub(crate) fn other_default_calls(&self) -> HashMap<(u32, u32), Arc<[u32]>> {
        self.instances.other_calls.clone()
    }

    pub fn walk_instances(&mut self) {
        let mut seen = HashSet::default();
        let mut indexed = 0;
        loop {
            self.walk_waiting();
            if self.instances.waiting_defaults.is_empty() {
                break;
            }
            seen.extend(self.reports[indexed..].iter().map(|report| report.at));
            while let Some((function, param, args)) = self.instances.waiting_defaults.pop() {
                self.walk_default(function, param, args, &mut seen);
            }
            indexed = self.reports.len();
        }
    }

    fn walk_default(&mut self, function: DeclId, param: DeclId, args: ArgsId, seen: &mut HashSet<u32>) {
        let demand = self.instances.known_defaults.get_mut(&(param, args)).and_then(Option::take);
        let decl = *self.program.decl(function);
        let Some(body) = decl.body else { return };
        let (start, end) = (self.program.decl(param).at, self.program.stmts[body.0 as usize].1.start);
        let parts = self.parts_of(function, (decl.at, self.program.stmts[body.0 as usize].1.end));
        self.forget(&parts);
        let init = self.program.decl(param).init;
        let Init::Value(value) = init else { return };
        let span = self.program.expr_span(value);
        let wanted = demand.as_ref().map(|demand| demand.wanted);
        let owner = wanted.map(|_| function);
        let context =
            Context { live: Live::Always, function: owner, arguments: Some(args), ..self.context_of(function) };
        let count = self.reports.len();
        self.instances.active_default = owner.map(|id| (id, span));
        self.within(context, |typer| {
            typer.value(value, Use { wanted, ..Use::default() });
            typer.check_default_reference(param, init);
        });
        self.instances.active_default = None;
        self.forget(&parts);
        let calls = demand.map(|demand| (demand.call, Arc::<[u32]>::from(demand.others)));
        for mut report in self.reports.split_off(count) {
            if !(start..end).contains(&report.at) {
                continue;
            }
            let first = seen.insert(report.at);
            if let Some((call, ref others)) = calls {
                let read = match report.problem {
                    Problem::Private { class, access: AccessUse::Read, .. } => {
                        matches!(self.program.expr_kind(value), ExprKind::Member { path, .. }
                            if self.program.path(path).last().is_some_and(|part| part.at == report.at))
                            && !self.has_friends(class)
                    }
                    Problem::Other { .. } | Problem::Private { .. } => false,
                    _ => true,
                };
                if read && report.in_instance && (span.start..span.end).contains(&report.at) {
                    report.local = Some(LocalCheck::DefaultArgument { call, at: report.at });
                    if !others.is_empty() {
                        self.instances.other_calls.insert((call, report.at), Arc::clone(others));
                    }
                }
            }
            if first || matches!(report.local, Some(LocalCheck::DefaultArgument { .. })) {
                self.reports.push(report);
            }
        }
    }

    fn check_default_reference(&mut self, param: DeclId, init: Init) {
        let Init::Value(value) = init else { return };
        let to = self.declared(param);
        let written = matches!(self.types.referred(to), (of, Some(Binding::Lvalue)) if !of.constant);
        if written && matches!(self.program.expr_kind(value), ExprKind::Literal(_)) {
            self.report(self.start(value), Problem::BindTemporary { to }, &[]);
        }
    }

    fn walk_waiting(&mut self) {
        while let Some((function, args)) = self.instances.waiting.pop() {
            let decl = *self.program.decl(function);
            let Some(body) = decl.body else { continue };
            let span = self.program.stmts[body.0 as usize].1;
            let parts = self.parts_of(function, (decl.at, span.end));
            self.forget(&parts);
            let around = self.context_of(function);
            let list = Rc::clone(self.types.args(args));
            let this = around.this.map(|this| self.types.substitute(this, &list));
            let context =
                Context { live: Live::Always, function: Some(function), this, arguments: Some(args), ..around };
            let context = if decl.kind == DeclKind::Lambda {
                Context { function: None, lambda: Some(function), ..context }
            } else {
                context
            };
            let params: Vec<DeclId> = self.program.list(decl.params).collect();
            if decl.templates.is_empty()
                && params.iter().any(|&param| self.program.decl(param).ty.is_some_and(|node| self.has_auto(node)))
            {
                for (&param, &ty) in params.iter().zip(list.iter()) {
                    self.set_declared(param, ty);
                }
            }
            let count = self.reports.len();
            let returned = std::mem::take(&mut self.returned);
            self.instances.range = (decl.at, span.end);
            self.within(context, |typer| {
                typer.statement(body);
                if decl.scope == crate::model::program::Program::FILE && !decl.templates.is_empty() {
                    typer.instance_enums(&parts.decls, decl.inner);
                }
            });
            self.instances.range = (0, 0);
            self.returned = returned;
            self.forget(&parts);
            for report in self.reports.split_off(count) {
                let inside = report.at >= span.start && report.at < span.end;
                if inside && !self.reports.iter().any(|old| old.at == report.at) {
                    self.reports.push(report);
                }
            }
        }
    }

    pub(super) fn size_value(&mut self, expr: ExprId) -> Value {
        if let Some((name, ty)) = self.sized_later(expr) {
            let parts = Named { names: [name, Symbol::NONE], types: [Some(ty), None], ..Named::default() };
            self.report(self.start(expr), Problem::Other { kind: &SIZED_LATER, parts }, &[]);
        } else {
            self.check_query(expr);
        }
        Value::temporary(QTy::number(Number::Uint64), Shape::Computed)
    }

    fn sizes_explicit(&mut self, method: &Decl, explicit: &[QTy]) {
        let Some(body) = method.body else { return };
        let Some(class) = self.program.scope_of(method.scope).owner.map(|class| self.program.decl(class)) else {
            return;
        };
        let is_plain = class.templates.is_empty() && class.arguments.is_none() && !method.flags.has(Flags::FRIEND);
        let span = self.program.stmts[body.0 as usize].1;
        let params: Vec<Symbol> =
            self.program.list::<DeclId>(method.templates).map(|param| self.program.decl(param).name).collect();
        for (&name, &ty) in params.iter().zip(explicit).filter(|_| is_plain) {
            if !self.is_defined_behind(ty, method.at) {
                continue;
            }
            let tokens = &self.program.tokens;
            let (first, last) = (tokens.at_offset(span.start), tokens.at_offset(span.end));
            let sized = (first..last).find(|&k| {
                tokens.name(k) == Some(Symbol::SIZEOF)
                    && tokens.is(k + 1, Op::OpenParen)
                    && tokens.name(k + 2) == Some(name)
                    && tokens.is(k + 3, Op::CloseParen)
            });
            let is_chosen = (first..last).any(|k| tokens.name(k) == Some(Symbol::CONSTEXPR));
            let Some(at) = sized.filter(|_| !is_chosen).map(|k| tokens.get(k).at) else { continue };
            if !self.reports.iter().any(|report| report.at == at) {
                let parts = Named { names: [name, Symbol::NONE], types: [Some(ty), None], ..Named::default() };
                self.report(at, Problem::Other { kind: &SIZED_LATER, parts }, &[]);
            }
        }
    }

    pub fn held_later(&mut self, object: DeclId, inside: Option<ScopeId>) -> Option<QTy> {
        let (mut ty, at) = (self.declared(object), self.program.decl(object).at);
        while let TyKind::Array(of, _) = self.types.kind(ty.id) {
            ty = of;
        }
        let TyKind::Class(owner, args) = self.types.kind(ty.id) else { return None };
        if let Owner::Library(k) = owner {
            ty = *self.types.args(args).first().filter(|_| self.library.type_name(k) == "std::optional")?;
        }
        let TyKind::Class(Owner::Script(held), _) = self.types.kind(ty.id) else { return None };
        let class = self.program.decl(held);
        let is_never = self.is_only_declared(held);
        let is_inside = match inside {
            Some(inside) => class.scope == inside,
            None => self.program.scope_of(class.scope).kind == ScopeKind::Class,
        };
        (!is_inside && (is_never || self.is_defined_behind(ty, at))).then(|| ty.without_const())
    }

    pub fn is_only_declared(&self, class: DeclId) -> bool {
        let decl = self.program.decl(class);
        self.program.extent == Extent::Whole
            && self.program.unread.is_empty()
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && self.definition(class).is_none()
    }

    pub fn is_defined_behind(&self, ty: QTy, at: u32) -> bool {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return false };
        let Some(class) = self.definition(class) else { return false };
        let head = self.program.tokens.get(self.head_with_body(class)).at;
        let class = self.program.decl(class);
        class.templates.is_empty() && class.arguments.is_none() && head > at
    }

    /// Only a method template of a plain class reads the size where it stands; a function template waits for the call.
    fn sized_later(&self, expr: ExprId) -> Option<(Symbol, QTy)> {
        let (function, args) = (self.context.function?, self.context.arguments?);
        let tokens = &self.program.tokens;
        let at = tokens.at_offset(self.start(expr));
        let name = tokens.name(at + 2)?;
        let is_written = tokens.name(at) == Some(Symbol::SIZEOF) && tokens.is(at + 1, Op::OpenParen);
        let decl = self.program.decl(function);
        let around = self.program.scope_of(decl.scope);
        let owner = around.owner.filter(|_| around.kind == ScopeKind::Class).map(|class| self.program.decl(class))?;
        let is_method = matches!(decl.kind, DeclKind::Function | DeclKind::Constructor | DeclKind::Operator(_));
        if !is_written
            || !tokens.is(at + 3, Op::CloseParen)
            || !is_method
            || decl.flags.has(Flags::FRIEND)
            || !owner.templates.is_empty()
        {
            return None;
        }
        let mut templates = self.program.list::<DeclId>(decl.templates);
        let place = templates.position(|param| self.program.decl(param).name == name)?;
        let list = self.types.args(args);
        let ty = *list.get((list.len() + place).checked_sub(decl.templates.len())?)?;
        self.is_defined_behind(ty, decl.at).then_some((name, ty))
    }

    /// A template can be left out of the choice if its head cannot be formed for a type. Its body is then never read.
    pub(super) fn is_head_certain(&mut self, id: DeclId) -> bool {
        if let Some(&known) = self.instances.certain.get(&id) {
            return known;
        }
        let is_certain = !self.has_condition(id);
        self.instances.certain.insert(id, is_certain);
        is_certain
    }

    fn has_condition(&self, id: DeclId) -> bool {
        let tokens = &self.program.tokens;
        let decl = self.program.decl(id);
        let at = tokens.at_offset(decl.at);
        let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| tokens.is(k, op));
        let first = (0..at).rev().find(|&k| ends(k)).map_or(0, |k| k + 1);
        let last = (at..tokens.len()).find(|&k| ends(k)).unwrap_or(at);
        let own: Vec<Symbol> =
            self.program.list::<DeclId>(decl.templates).map(|param| self.program.decl(param).name).collect();
        let is_bound = |param: DeclId| {
            let param = self.program.decl(param);
            let is_typed = param.kind == DeclKind::ValueParameter && param.ty.is_some_and(|ty| self.is_of_std(ty));
            param.constraint.is_some() || is_typed
        };
        if self.program.list(decl.templates).any(is_bound) {
            return true;
        }
        let known = self.instances.condition_names.get_or_init(|| self.condition_names());
        let is_condition = |k: u32| {
            let Some(name) = tokens.name(k) else {
                return tokens.is(k, Op::Assign) && k < at && opens_list(tokens, k, at);
            };
            if name == Symbol::AUTO && k > first {
                let is_plain = |name: Symbol| matches!(name, Symbol::CONST | Symbol::STATIC | Symbol::INLINE);
                return tokens.is(k - 1, Op::Greater) && k > at
                    || tokens.name(k - 1).is_some_and(|name| !is_plain(name));
            }
            if matches!(name, Symbol::DECLTYPE | Symbol::REQUIRES | Symbol::SIZEOF)
                || own.contains(&name) && tokens.is(k + 1, Op::Scope)
            {
                return true;
            }
            if known.concepts.contains(&name) {
                return true;
            }
            let text = tokens.names.text(name);
            let is_trait = text.starts_with("enable_if") || text.ends_with("_v") || text.ends_with("_t");
            tokens.is(k + 1, Op::Less) && (is_trait || known.alias_templates.contains(&name))
        };
        (first..last).any(is_condition)
    }

    fn is_of_std(&self, ty: TypeNodeId) -> bool {
        matches!(self.program.node(ty), TypeNode::Named { path, .. }
            if self.program.path(path).first().is_some_and(|part| part.name == Symbol::STD))
    }

    fn condition_names(&self) -> ConditionNames {
        let mut names = ConditionNames::default();
        for decl in &self.program.decls {
            match decl.kind {
                DeclKind::Concept => names.concepts.insert(decl.name),
                DeclKind::Alias | DeclKind::Variable
                    if !decl.templates.is_empty() || decl.live == Live::WhenInstantiated =>
                {
                    names.alias_templates.insert(decl.name)
                }
                _ => false,
            };
        }
        names
    }

    fn parts_of(&mut self, function: DeclId, range: (u32, u32)) -> Rc<Parts> {
        if let Some(known) = self.instances.parts.get(&function) {
            return Rc::clone(known);
        }
        let mut parts = self.parts_within(range);
        parts.decls.retain(|&id| id != function);
        let parts = Rc::new(parts);
        self.instances.parts.insert(function, Rc::clone(&parts));
        parts
    }

    pub(super) fn parts_within(&mut self, range: (u32, u32)) -> Parts {
        if self.instances.places.exprs.is_empty() {
            let mut all = Parts {
                exprs: (0..self.program.exprs.len() as u32).map(ExprId).collect(),
                decls: (0..self.program.decls.len() as u32).map(DeclId).collect(),
            };
            all.exprs.sort_by_key(|&id| self.start(id));
            all.decls.sort_by_key(|&id| self.program.decl(id).at);
            self.instances.places = all;
        }
        let all = &self.instances.places;
        let from = all.exprs.partition_point(|&id| self.start(id) < range.0);
        let to = all.exprs.partition_point(|&id| self.start(id) < range.1);
        let exprs = all.exprs[from..to].to_vec();
        let from = all.decls.partition_point(|&id| self.program.decl(id).at < range.0);
        let to = all.decls.partition_point(|&id| self.program.decl(id).at < range.1);
        Parts { exprs, decls: all.decls[from..to].to_vec() }
    }

    pub(super) fn forget(&mut self, parts: &Parts) {
        for expr in &parts.exprs {
            self.values[expr.0 as usize] = None;
            self.objects.remove(expr);
            self.noreturn_calls.remove(expr);
        }
        for decl in &parts.decls {
            self.declared[decl.0 as usize] = Known::Not;
            self.signatures[decl.0 as usize] = Known::Not;
            self.bodies.remove(decl);
        }
    }

    pub(super) fn is_in_instance(&self, decl: DeclId) -> bool {
        let at = self.program.decl(decl).at;
        at >= self.instances.range.0 && at < self.instances.range.1
    }
}

#[cfg(test)]
mod tests {
    use crate::model::typer::call::tests::messages_of_instances as messages;

    const HEAD: &str = "struct W { int64 ok; }; struct M { void put(uint64 a, uint32 v) { } };";

    fn check(rest: &str, wanted: &[&str]) {
        assert_eq!(messages(&format!("{HEAD} {rest}")), wanted, "{rest}");
    }

    #[test]
    fn bodies_with_the_types_of_the_call() {
        let around = |body: &str| {
            format!("template<typename T> bool g(T& m, W& w, uint64 a) {{ {body} return true; }} void q() {{ M m; W w; g(m, w, 5); }}")
        };
        check(&around("m.put(a, 1);"), &[]);
        check(&around("m.put(a, 1, 1);"), &["call to `M::put` passes 3 argument(s), but it takes 2"]);
        check(&around("m.put(a, w);"), &["argument 2 (`v`) of `M::put` is `W`, but `uint32` is wanted"]);
        check(&around("if (w) { }"), &["`W` cannot be a condition"]);
        check(&around("m.put(a[0], 1);"), &["`uint64` has no `[]`"]);
    }

    #[test]
    fn lambdas_with_auto() {
        check("void q() { auto g = [](auto a) { return a.ok; }; g(W{1}); }", &[]);
        check("void q() { auto g = [](auto a) { return a.none; }; }", &[]);
        check("void q() { auto g = [](auto a) { return a.none; }; g(W{1}); }", &["no field `none` on type `W`"]);
        check(
            "void q() { int64 n = 1; auto g = [n](auto a) { return a.ok + n; }; g(W{1}); g(M()); }",
            &["no field `ok` on type `M`"],
        );
    }

    #[test]
    fn overloads_constraints_and_members_of_templates() {
        let wrong = "no method `none` on type `W`";
        for refused in [
            "template<typename T> void g(T x) { x.none(); } void g(int64 x) { } void q(W w) { g(w); }",
            "template<typename T> requires (sizeof(T) == 8) void g(T x) { x.none(); } void q(W w) { g(w); }",
            "template<typename T> void g(T x) { x.none(); } template<> void g<int64>(int64 x) { } void q(W w) { g(w); }",
            "template<typename T> struct S { S(T x) { x.none(); } }; void q(W w) { S<W> s(w); }",
            "struct S { template<typename T> S(T x) { x.none(); } }; void q(W w) { S s(w); }",
            "template<typename T> struct S { T x; ~S() { x.none(); } }; void q() { S<W> s; }",
            "template<typename T> struct S { virtual void m(T x) { x.none(); } }; void q() { S<W> s; }",
            "template<typename T> void g(T x) { auto l = [&]() { x.none(); }; } void q(W w) { g(w); }",
            "template<typename T> struct S { static void m(T x) { x.none(); } }; void q(W w) { S<W>::m(w); }",
            "template<typename T> struct S { void operator+(T x) { x.none(); } }; void q(W w) { S<W> s; s + w; }",
            "template<typename T> void operator+(T x, int32 y) { x.none(); } void q(W w) { w + 1; }",
            "template<typename T> struct S { T x; operator int32() { x.none(); return 1; } }; void q() { S<W> s; int32 k = s; }",
            "template<typename T> void g(T x) { x.none(); } void q() { auto p = &g<W>; }",
            "template<typename... T> void g(W x, T... y) { x.none(); } void q(W w) { g(w, 1, 2); }",
        ] {
            check(refused, &[wrong]);
        }
        for accepted in [
            "template<typename T> void g(T x) { x.none(); } void g(W x) { } void q(W w) { g(w); }",
            "template<typename T> void g(T x) { x.none(); } template<> void g<W>(W x) { } void q(W w) { g(w); }",
            "template<typename T> struct S { S() { } S(T x) { x.none(); } void m(T x) { x.none(); } }; void q() { S<W> s; }",
            "W w; template<typename T> int32 g(T x) { x.none(); return 1; } struct S { int32 k = g(w); };",
            "struct K { using type = int64; int64 v; }; template<typename T> typename T::type u(T v) { return v.v; } \
             int64 u(int64 v) { return v; } void q(K k) { u(k); u(2); }",
        ] {
            check(accepted, &[]);
        }
    }

    #[test]
    fn fixed_calls_in_a_pack_instance() {
        let head = "template<class T> void inspect(T x) { x.missing; } void inspect(int32 x, int32 y) { }
            template<class T> struct Box {
                T value;
                void read() { value.missing; } void read(int32 n) { }
                Box operator+(const Box& b) const { T x; x.missing; return *this; }
                Box operator+(int32 n) const { return *this; }
            };";
        for body in ["W x; inspect(x);", "Box<W> b; b.read();", "Box<W> b; auto sum = b + b;"] {
            check(
                &format!("{head} template<class... A> void relay(A... a) {{ {body} }} int64 main() {{ relay(1); return 0; }}"),
                &["no field `missing` on type `W`"],
            );
        }
    }

    #[test]
    fn fixed_operator_after_an_expansion() {
        check(
            "template<class T> struct Box {
                Box operator+(const Box& b) const { T x; x.missing; return *this; }
                Box operator+(int32 n) const { return *this; }
             };
             void accept(int32 n) { }
             template<class... A> void relay(A... a) {
                 Box<W> b;
                 accept(((b + b), a)...);
                 auto sum = b + b;
             }
             int64 main() { relay(1); return 0; }",
            &["no field `missing` on type `W`"],
        );
    }

    #[test]
    fn overloads_with_an_expanded_argument() {
        check(
            "template<class T> void inspect(T x) { x.missing; } void inspect(int32 x) { }
             template<class... A> void relay(A... a) { inspect(a...); }
             int64 main() { relay(1); return 0; }",
            &[],
        );
        check(
            "template<class T> struct Box { void read() { T x; x.missing; } void read(int32 n) { } };
             template<class... A> void relay(A... a) { Box<W> b; b.read(a...); }
             int64 main() { relay(1); return 0; }",
            &[],
        );
        check(
            "template<class T> void inspect(T x) { x.missing; } void inspect(W x) { }
             template<class... A> void relay(A... a) { W x; inspect(x, a...); }
             int64 main() { relay(); return 0; }",
            &[],
        );
    }

    #[test]
    fn results_with_the_types_of_the_call() {
        check(
            "template<typename T> T g(T a) { return \"a\"; } void q() { throw g<int64>(1); }",
            &["returns a string literal, but the result is `int64`"],
        );
        check("template<typename T> T g(T a) { return a; } void q(W w) { g(1); g(w); g<std::string>(\"a\"); }", &[]);
        check("template<typename T> T g(T a) { return \"a\"; } void q() { g(std::string(\"b\")); }", &[]);
        check("template<typename T> std::vector<T> g(T a) { return {a, a}; } void q(W w) { g(1); g(w); }", &[]);
    }

    #[test]
    fn only_called_templates_have_types() {
        check(
            "template<typename T> void g(T m) { if constexpr (sizeof(T) == 1) { m.none(); } } void q() { g(W{1}); }",
            &[],
        );
        check("template<typename T> void g(T m) { m.none(); }", &[]);
        check(
            "template<typename T> void g(T m) { m.none(); } void q() { g(W{1}); }",
            &["no method `none` on type `W`"],
        );
        check("template<typename T> void g(T m) { m.ok; } void q() { g(W{1}); g(W{2}); }", &[]);
        check(
            "template<typename T> struct B { T v; void m() { v.none(); } void n() { v.none(); } }; void q() { B<W> b; b.m(); }",
            &["no method `none` on type `W`"],
        );
        check(
            "template<typename T> struct A { T v; }; template<typename T> struct B : A<T> { }; \
             template<typename U, typename T> void g(U a, B<T> b) { b.v = 1; } void q() { B<int64> b; g(W{1}, b); }",
            &[],
        );
        check(
            "void none() { } void one(int64 a) { } template<typename F> void g(F f) { f(1); } void q() { g(none); g(one); g(&one); }",
            &["call to `f` passes 1 argument(s), but it takes 0"],
        );
        check("template<typename T> int64 h(T a) { return a; } template<typename T> void g(T m) { h(m.ok); } void q() { g(W{1}); }", &[]);
    }
}

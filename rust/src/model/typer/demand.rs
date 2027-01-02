mod nested;

use super::{Known, Several, Typer};
use crate::base::{in_span, HashMap};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Number, Owner, TyKind};
use crate::model::words::{Op, Symbol};
pub(super) use nested::{nested_defaults, selected_method};

#[derive(Clone, Copy)]
pub(crate) enum Trigger {
    Immediate,
    Object { object: u32 },
    Instantiation { at: u32 },
    Called { at: u32 },
    Field { object: u32, specialized: bool },
    Accessor { setter: bool },
}

pub(crate) enum Operation {
    ArrayBound,
    Capture,
    NestedReturn { block: u32 },
    Closure,
    Assertion,
    Choice,
    TextReturn,
    LocalAddress,
    Move,
    Method { name: String, declaration: u32 },
    List,
    Function,
    BoundList,
    BoundCall,
    Qualified,
    Member,
    DeferredCall,
    DeferredReturn,
    Continue,
    Duplicate,
    EnumCase,
    TypeArguments,
}

pub(crate) struct Site {
    pub body: u32,
    pub trigger: Trigger,
    pub operation: Operation,
}

fn ordinary(d: &Decl) -> bool {
    d.live == Live::Always && d.templates.is_empty() && d.arguments.is_none() && d.constraint.is_none()
}

fn numeric(p: &Program, node: TypeNodeId) -> Option<Number> {
    let TypeNode::Named { path, .. } = p.node(node) else { return None };
    let [part] = p.path(path) else { return None };
    if path.global || part.args.is_some() {
        return None;
    }
    Number::named(p.tokens.names.text(part.name))
}

fn integer(p: &Program, expr: ExprId) -> Option<i128> {
    let ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n)))) = p.expr_kind(expr) else { return None };
    Some(n)
}

fn local(p: &Program, id: DeclId) -> Option<&Decl> {
    let d = p.decl(id);
    let scope = p.scope_of(d.scope);
    (d.kind == DeclKind::Variable
        && ordinary(d)
        && d.flags == Flags::default()
        && scope.kind == ScopeKind::Block
        && !scope.unsure
        && scope.opened.is_empty()
        && scope.named(d.name).eq([id]))
    .then_some(d)
}

fn default_locals(typer: &Typer, mut visit: impl FnMut(DeclId)) {
    let p = &typer.program;
    for &id in typer.bodies.keys() {
        let function = p.decl(id);
        if function.kind != DeclKind::Function || function.scope != Program::FILE || !ordinary(function) {
            continue;
        }
        let Some(body) = function.body else { continue };
        let StmtKind::Block(list) = p.stmt_kind(body) else { continue };
        for stmt in p.list(list) {
            let vars = match p.stmt_kind(stmt) {
                StmtKind::Local(vars) => vars,
                StmtKind::Expr(expr) if typer.noreturn_calls.contains(&expr) => break,
                StmtKind::Expr(_) | StmtKind::Bindings { .. } => continue,
                StmtKind::Quiet => {
                    let k = p.tokens.at_offset(p.stmts[stmt.0 as usize].1.start);
                    if matches!(p.tokens.name(k), Some(Symbol::STRUCT | Symbol::CLASS)) {
                        continue;
                    }
                    break;
                }
                _ => break,
            };
            for var in p.list(vars) {
                let Some(d) = local(p, var) else { continue };
                if !typer.inactive_locals.contains(&var)
                    && d.ty.is_some_and(|t| matches!(p.node(t), TypeNode::Named { .. }))
                    && typer.uses_default_fields(d)
                {
                    visit(var);
                }
            }
        }
    }
}

fn objects(typer: &Typer) -> HashMap<DeclId, u32> {
    let p = &typer.program;
    let mut reached = HashMap::default();
    default_locals(typer, |var| {
        let Known::Yes(ty) = typer.declared[var.0 as usize] else { return };
        let TyKind::Class(Owner::Script(owner), _) = typer.types.kind(ty.id) else { return };
        let class = p.decl(owner);
        let Some(inner) = class.inner else { return };
        let d = p.decl(var);
        let first = p.scope_of(inner).local_object;
        let plain = class.scope == Program::FILE && ordinary(class) && !class.flags.has(Flags::SPECIALIZED);
        if d.at > class.at
            && !typer.is_open(ty)
            && (plain || first.is_some_and(|at| at == d.at || class.flags.has(Flags::SPECIALIZED)))
        {
            let at = reached.entry(owner).or_insert(d.at);
            *at = (*at).min(d.at);
        }
    });
    reached
}

fn default_owner(typer: &Typer, id: DeclId) -> Option<DeclId> {
    let p = &typer.program;
    let field = p.decl(id);
    let scope = p.scope_of(field.scope);
    let owner = scope.owner?;
    let class = p.decl(owner);
    if class.live != Live::Always
        || class.kind != DeclKind::Class
        || class.inner != Some(field.scope)
        || class.constraint.is_some()
        || !class.templates.is_empty()
        || class.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::INCOMPLETE).with(Flags::ANONYMOUS))
        || !p.bases_of(owner).is_empty()
        || scope.unsure
        || !scope.opened.is_empty()
        || scope.named(Symbol::CONSTRUCTOR).next().is_some()
        || field.flags != Flags::default()
        || !ordinary(field)
        || !scope.named(field.name).eq([id])
    {
        return None;
    }
    Some(owner)
}

fn field(typer: &Typer, id: DeclId, lambda: DeclId, reached: &HashMap<DeclId, u32>) -> Option<Trigger> {
    let owner = default_owner(typer, id)?;
    let p = &typer.program;
    let field = p.decl(id);
    let class = p.decl(owner);
    let specialized = class.flags.has(Flags::SPECIALIZED);
    let closure = p.decl(lambda);
    let Init::Value(expr) = field.init else { return None };
    let ExprKind::Call { args, .. } = p.expr_kind(expr) else { return None };
    if field.scope != closure.scope
        || !ordinary(closure)
        || numeric(p, field.ty?)? != numeric(p, closure.ty?)?
        || !p.list(args).all(|arg| integer(p, arg).is_some())
        || !p.list(closure.params).all(|id| p.decl(id).ty.and_then(|t| numeric(p, t)).is_some())
    {
        return None;
    }
    if !specialized
        && class.scope == Program::FILE
        && class.arguments.is_none()
        && p.scope_of(Program::FILE).named(class.name).eq([owner])
    {
        return if args.is_empty() {
            Some(Trigger::Immediate)
        } else {
            Some(Trigger::Object { object: *reached.get(&owner)? })
        };
    }
    let object = *reached.get(&owner)?;
    let closed = if specialized {
        class.scope == Program::FILE && class.arguments.is_some()
    } else {
        class.arguments.is_none() && p.scope_of(class.scope).kind == ScopeKind::Block && args.is_empty()
    };
    closed.then_some(Trigger::Field { object, specialized })
}

fn function(typer: &Typer, name: ExprId) -> Option<DeclId> {
    let p = &typer.program;
    let ExprKind::Name { path, .. } = p.expr_kind(name) else { return None };
    let [part] = p.path(path) else { return None };
    let Found::Functions(ids) = p.found(name, &typer.library) else { return None };
    let [id] = ids[..] else { return None };
    let f = p.decl(id);
    (!path.global
        && part.args.is_none()
        && ordinary(f)
        && f.kind == DeclKind::Function
        && f.scope == Program::FILE
        && f.at < part.at
        && f.flags == Flags::default()
        && p.scope_of(f.scope).named(f.name).eq([id])
        && !p.may_find_by_argument(f.name, None)
        && !typer.library.has_function_somewhere(p.tokens.names.text(f.name))
        && typer.single_function(name).is_some())
    .then_some(id)
}

fn mismatched(typer: &Typer, delegate: DeclId, items: List) -> Option<bool> {
    let p = &typer.program;
    let target = p.decl(delegate);
    let Known::Yes(signature) = typer.signatures[delegate.0 as usize] else { return None };
    let want = typer.types.signature(signature);
    let [param] = want.params[..] else { return None };
    if !ordinary(target)
        || target.kind != DeclKind::Delegate
        || target.scope != Program::FILE
        || !p.scope_of(target.scope).named(target.name).eq([delegate])
        || !typer.fixed_signature(signature)
        || want.required != 1
        || typer.number_of(want.result).is_none()
        || typer.number_of(param).is_none()
    {
        return None;
    }
    let mut bad = false;
    for expr in p.list(items) {
        if let ExprKind::Call { callee, .. } = p.expr_kind(expr) {
            function(typer, callee)?;
            if typer.types.kind(typer.values[expr.0 as usize]?.ty.id) != TyKind::Delegate(delegate) {
                return None;
            }
            continue;
        }
        let source = p.decl(function(typer, expr)?);
        let have = typer.types.signature(typer.single_function(expr)?);
        if have == want {
            continue;
        }
        let [arg] = have.params[..] else { return None };
        let (item, binding) = typer.types.referred(arg);
        if source.at < target.at
            || have.required != 1
            || have.result != want.result
            || binding != Some(Binding::Lvalue)
            || !item.constant
            || item.without_const() != param
        {
            return None;
        }
        bad = true;
    }
    Some(bad)
}

fn argument(typer: &Typer, callee: ExprId, arg: ExprId, report: Problem) -> Option<Operation> {
    let Problem::Argument { callee: Callee::Script(id), index: 0, from, to, .. } = report else { return None };
    if function(typer, callee)? != id || typer.program.decl(id).params.len() != 1 || typer.is_open(to) {
        return None;
    }
    let p = &typer.program;
    if let TyKind::Functions(_) = typer.types.kind(from.id) {
        function(typer, arg)?;
        return typer.number_of(to)?.is_float().then_some(Operation::Function);
    }
    let ExprKind::Braces { items, designated: false } = p.expr_kind(arg) else { return None };
    let (vector, binding) = typer.types.referred(to);
    if typer.types.kind(from.id) != TyKind::Braces(arg)
        || binding != Some(Binding::Lvalue)
        || !vector.constant
        || !typer.is_of(vector, "std::vector")
    {
        return None;
    }
    let TyKind::Class(_, types) = typer.types.kind(vector.id) else { return None };
    let [element] = typer.types.args(types)[..] else { return None };
    let bad = match typer.types.kind(element.id) {
        TyKind::Delegate(delegate) => mismatched(typer, delegate, items)?,
        _ => {
            typer.is_of(element, "std::string")
                && items.len() == 2
                && p.list(items).all(|e| integer(p, e).is_some_and(|n| n > 0))
        }
    };
    bad.then_some(Operation::List)
}

fn method(typer: &Typer, base: ExprId, name: Symbol, at: u32, args: List) -> Option<Operation> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(base) else { return None };
    let Found::Decl(id) = p.found(base, &typer.library) else { return None };
    let object = local(p, id)?;
    if object.scope != scope || object.at >= at || object.init != Init::None || path.global || p.path(path).len() != 1 {
        return None;
    }
    let TypeNode::Named { path, scope } = p.node(object.ty?) else { return None };
    let [part] = p.path(path) else { return None };
    if part.args.is_some() || path.global {
        return None;
    }
    let owner = match p.find_path(path, scope, &typer.library) {
        Found::Decl(class) => class,
        Found::Library(t @ LibraryName::Type(_))
            if typer.library.is_complete(t) && typer.is_value_of_host(typer.values[base.0 as usize]?.ty) =>
        {
            return (args.len() == 1 && p.list(args).all(|e| p.found(e, &typer.library) == Found::Decl(id)))
                .then_some(Operation::Member);
        }
        _ => return None,
    };
    let class = p.decl(owner);
    let inner = p.scope_of(class.inner?);
    let mut candidates = inner.named(name);
    let member = p.decl(candidates.next()?);
    if !args.is_empty()
        || candidates.next().is_some()
        || inner.unsure
        || !inner.opened.is_empty()
        || class.kind != DeclKind::Class
        || class.scope != Program::FILE
        || !ordinary(class)
        || class.flags != Flags::default()
        || !p.bases_of(owner).is_empty()
        || !p.scope_of(class.scope).named(class.name).eq([owner])
        || class.name != part.name
        || member.kind != DeclKind::Function
        || !ordinary(member)
        || member.access != Access::Public
        || member.body.is_some()
        || member.at >= object.at
        || member.flags != Flags::FORWARD
        || !member.params.is_empty()
        || member.scope != class.inner?
    {
        return None;
    }
    numeric(p, member.ty?)?;
    Some(Operation::Method {
        name: format!("{}::{}", p.tokens.names.text(class.name), p.tokens.names.text(member.name)),
        declaration: member.at,
    })
}

fn excess(typer: &Typer, node: TypeNodeId) -> Option<u32> {
    let p = &typer.program;
    let TypeNode::Named { path, scope } = p.node(node) else { return None };
    let [part] = p.path(path) else { return None };
    let args = part.args?;
    let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
    let class = p.decl(id);
    let open = p.tokens.at_offset(part.at) + 1;
    (!path.global
        && p.tokens.is(open, Op::Less)
        && class.kind == DeclKind::Class
        && class.scope == Program::FILE
        && class.at < part.at
        && class.arguments.is_none()
        && class.constraint.is_none()
        && p.scope_of(class.scope).named(part.name).eq([id])
        && !class.templates.is_empty()
        && args.len() > class.templates.len()
        && p.list(args).all(|n| numeric(p, n).is_some())
        && p.list(class.templates)
            .all(|id| p.decl(id).kind == DeclKind::TypeParameter && !p.decl(id).flags.has(Flags::PACK)))
    .then_some(p.tokens.get(open).at)
}

fn bound(typer: &Typer, expr: ExprId, list: bool) -> Option<u32> {
    let p = &typer.program;
    let Found::Decl(id) = p.found(expr, &typer.library) else { return None };
    let d = p.decl(id);
    let &(kind, ty) = typer.typeless.get(&id)?;
    if d.kind != DeclKind::Binding
        || p.node(d.ty?) != TypeNode::Auto
        || d.at >= typer.start(expr)
        || !p.scope_of(d.scope).named(d.name).eq([id])
        || typer.is_open(ty)
    {
        return None;
    }
    match (list, kind, typer.types.kind(ty.id)) {
        (true, Several::InNamespace, TyKind::Class(Owner::Script(_), _))
        | (false, Several::Other, TyKind::Number(_)) => Some(typer.start(expr)),
        _ => None,
    }
}

fn deferred(typer: &Typer, block: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    let StmtKind::Block(list) = p.stmt_kind(block) else { return None };
    let stmt: StmtId = p.list(list).next()?;
    let at = p.stmts[stmt.0 as usize].1.start;
    let call = match p.stmt_kind(stmt) {
        StmtKind::Return(_) => return Some((at, Operation::DeferredReturn)),
        StmtKind::Expr(expr) => expr,
        _ => return None,
    };
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
    let [part] = p.path(path) else { return None };
    let arg = p.list(args).next()?;
    let TyKind::Functions(set) = typer.types.kind(typer.values[callee.0 as usize]?.ty.id) else { return None };
    let set = typer.types.set(set);
    (!path.global
        && part.args.is_none()
        && args.len() == 1
        && matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Text { wide: false, .. }))
        && !p.may_find_by_argument(part.name, None)
        && set.complete
        && set.list.len() >= 2
        && set.list.iter().all(|one| {
            let Some(id) = one.decl else { return false };
            let f = p.decl(id);
            let sig = typer.types.signature(one.signature);
            ordinary(f)
                && f.scope == Program::FILE
                && f.at < at
                && f.body.is_some()
                && f.flags == Flags::default()
                && sig.required == 1
                && matches!(&*sig.params, [t] if typer.number_of(*t).is_some_and(|n| n != Number::Bool))
        }))
    .then_some((at, Operation::DeferredCall))
}

fn switch(typer: &Typer, test: ExprId, body: StmtId) -> Option<(u32, Operation)> {
    let p = &typer.program;
    let StmtKind::Block(list) = p.stmt_kind(body) else { return None };
    let mut stmts = p.list(list);
    let StmtKind::Case(Some(first)) = p.stmt_kind(stmts.next()?) else { return None };
    let n = integer(p, first)?;
    let Found::Decl(id) = p.found(test, &typer.library) else { return None };
    let var = local(p, id)?;
    let Init::Value(value) = var.init else { return None };
    match typer.types.kind(typer.values[test.0 as usize]?.ty.id) {
        TyKind::Enum(Owner::Script(e)) if p.decl(e).flags.has(Flags::SCOPED) && p.decl(e).scope == Program::FILE => {
            Some((typer.start(first), Operation::EnumCase))
        }
        TyKind::Number(number) if !number.is_float() && integer(p, value).is_some() => {
            let StmtKind::Block(inner) = p.stmt_kind(stmts.next()?) else { return None };
            let nested = p.list(inner).next()?;
            let StmtKind::Case(Some(other)) = p.stmt_kind(nested) else { return None };
            (integer(p, other)? == n).then_some((p.stmts[nested.0 as usize].1.start, Operation::Duplicate))
        }
        _ => None,
    }
}

fn moved_local(typer: &Typer, id: DeclId, value: ExprId) -> bool {
    let p = &typer.program;
    let Some(expr) = typer.moved(value) else { return false };
    let Found::Decl(source) = p.found(expr, &typer.library) else { return false };
    let Some(from) = local(p, source) else { return false };
    let to = p.decl(id);
    let (Known::Yes(a), Known::Yes(b)) = (typer.declared[source.0 as usize], typer.declared[id.0 as usize]) else {
        return false;
    };
    let TyKind::Class(Owner::Script(owner), _) = typer.types.kind(a.id) else { return false };
    let class = p.decl(owner);
    let direct = |d: &Decl| {
        let Some(TypeNode::Named { path, .. }) = d.ty.map(|ty| p.node(ty)) else { return false };
        !path.global && matches!(p.path(path), [one] if one.name == class.name && one.args.is_none())
    };
    from.scope == to.scope
        && from.at < to.at
        && from.init == Init::None
        && a == b
        && !typer.is_open(a)
        && class.scope == Program::FILE
        && ordinary(class)
        && class.flags == Flags::default()
        && p.bases_of(owner).is_empty()
        && direct(from)
        && direct(to)
}

fn operation(typer: &Typer, stmt: StmtId, reports: &HashMap<u32, Problem>) -> Option<(u32, Operation)> {
    let p = &typer.program;
    let expr = match p.stmt_kind(stmt) {
        StmtKind::Quiet => {
            let at = p.stmts[stmt.0 as usize].1.start;
            let k = p.tokens.at_offset(at);
            return (p.tokens.name(k) == Some(Symbol::CONTINUE) && p.tokens.is(k + 1, Op::Semicolon))
                .then_some((at, Operation::Continue));
        }
        StmtKind::Switch { first: None, test: Some(test), body } => return switch(typer, test, body),
        StmtKind::Defer(inner) => return deferred(typer, inner),
        StmtKind::Local(vars) if vars.len() == 1 => {
            let id = p.list(vars).next()?;
            let var = local(p, id)?;
            match var.init {
                Init::Value(value) if moved_local(typer, id, value) => {
                    return Some((typer.start(value), Operation::Move))
                }
                Init::None => {
                    let TypeNode::Array(element, Some(size)) = p.node(var.ty?) else {
                        return Some((excess(typer, var.ty?)?, Operation::TypeArguments));
                    };
                    numeric(p, element)?;
                    return matches!(
                        p.expr_kind(size),
                        ExprKind::Literal(Literal::Number(_, Some(Constant::Float(_))))
                    )
                    .then_some((typer.start(size), Operation::ArrayBound));
                }
                Init::Value(value) | Init::Braces(value) => value,
                _ => return None,
            }
        }
        StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => expr,
        _ => return None,
    };
    if let ExprKind::Braces { items, designated: false } = p.expr_kind(expr) {
        let first = p.list(items).next()?;
        return Some((bound(typer, first, true)?, Operation::BoundList));
    }
    let (callee, args) = match p.expr_kind(expr) {
        ExprKind::Call { callee, args } => (callee, args),
        ExprKind::Name { .. } => (expr, List::default()),
        _ => return None,
    };
    if let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) {
        let [part] = p.path(path) else { return None };
        if part.args.is_some() {
            return None;
        }
        return Some((part.at, method(typer, base, part.name, part.at, args)?));
    }
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    if let [owner, part] = p.path(path) {
        if path.global || owner.args.is_some() || part.args.is_some() {
            return None;
        }
        match p.found(callee, &typer.library) {
            Found::Nothing
                if args.is_empty()
                    && matches!(p.stmt_kind(stmt), StmtKind::Return(_))
                    && p.scope_of(Program::FILE).named(owner.name).next().is_none() =>
            {
                match p.find(&[owner.name], false, scope, owner.at, &typer.library) {
                    Found::Nothing => {}
                    Found::Library(space @ LibraryName::Namespace(_)) if typer.library.is_complete(space) => {}
                    _ => return None,
                }
                return Some((part.at, Operation::Qualified));
            }
            Found::Library(LibraryName::Function(k))
                if args.len() == 2 && matches!(typer.library.function_name(k), "std::max" | "std::min") =>
            {
                let mut values = p.list(args);
                let first = bound(typer, values.next()?, false)?;
                bound(typer, values.next()?, false)?;
                return Some((first, Operation::BoundCall));
            }
            _ => return None,
        }
    }
    let arg = p.list(args).next().filter(|_| args.len() == 1)?;
    let at = typer.start(arg);
    Some((at, argument(typer, callee, arg, *reports.get(&at)?)?))
}

pub(crate) fn read(typer: &Typer, fields: &[(DeclId, DeclId)]) -> HashMap<u32, Site> {
    let p = &typer.program;
    let mut sites = HashMap::default();
    if p.extent != Extent::Whole
        || !p.unread.is_empty()
        || !p.stuck.is_empty()
        || p.scope_of(Program::FILE).unsure
        || p.scope_of(Program::FILE).opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
        || !p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
    {
        return sites;
    }
    nested::instantiations(typer, &mut sites);
    if fields.is_empty() && typer.property_uses.is_empty() && typer.instances.full_methods.is_empty() {
        return sites;
    }
    let reached = if fields.is_empty() { HashMap::default() } else { objects(typer) };
    let selected = typer.direct_property_uses();
    let mut triggers = HashMap::default();
    for &(id, lambda) in fields {
        if let Some(trigger) = field(typer, id, lambda, &reached) {
            triggers.insert(lambda, trigger);
        }
    }
    if triggers.is_empty() && selected.is_empty() && typer.instances.full_methods.is_empty() {
        return sites;
    }
    let reports: HashMap<_, _> = typer
        .reports
        .iter()
        .filter(|r| r.live == Live::Always && !r.in_instance && matches!(r.problem, Problem::Argument { .. }))
        .map(|r| (r.at, r.problem))
        .collect();
    for &id in typer.bodies.keys() {
        let f = p.decl(id);
        let Some(block) = f.body else { continue };
        let StmtKind::Block(list) = p.stmt_kind(block) else { continue };
        let (body, trigger) = if let Some(&trigger) = triggers.get(&id) {
            (p.stmts[block.0 as usize].1.start, trigger)
        } else if let Some(&at) = typer.instances.full_methods.get(&id) {
            let Some(open) = f.tokens.and_then(|(_, end)| p.tokens.partner(end)) else { continue };
            (p.tokens.get(open).at, Trigger::Called { at })
        } else if !selected.is_empty()
            && ordinary(f)
            && p.scope_of(f.scope).owner.is_some_and(|id| p.decl(id).scope == Program::FILE)
            && typer.selected_accessor(id, &selected)
        {
            let setter = p.tokens.names.text(f.name) == "set";
            (p.tokens.get(p.tokens.at_offset(f.at) + 1).at, Trigger::Accessor { setter })
        } else {
            continue;
        };
        for stmt in p.list(list) {
            let checked = match trigger {
                Trigger::Called { .. } => nested::method_operation(typer, f, stmt),
                Trigger::Object { .. } => nested::plain(typer, stmt),
                _ => operation(typer, stmt, &reports).or_else(|| match trigger {
                    Trigger::Field { .. } => nested::operation(typer, stmt),
                    Trigger::Immediate => nested::plain(typer, stmt),
                    _ => None,
                }),
            };
            if let Some((at, operation)) = checked {
                if in_span(typer.after_exits(), at as usize) {
                    break;
                }
                let trigger = if matches!(operation, Operation::Move | Operation::Capture) {
                    let Trigger::Field { specialized: true, .. } = trigger else { continue };
                    let Some(owner) = p.scope_of(f.scope).owner else { continue };
                    let Some(&object) = typer.formed_objects.get(&owner) else { continue };
                    Trigger::Field { object, specialized: true }
                } else {
                    trigger
                };
                sites.insert(at, Site { body, trigger, operation });
            }
            if !matches!(p.stmt_kind(stmt), StmtKind::Local(_) | StmtKind::Bindings { .. } | StmtKind::Expr(_)) {
                break;
            }
        }
    }
    sites
}

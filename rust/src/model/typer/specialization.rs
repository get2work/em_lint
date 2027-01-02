use super::{whole_range, Call, Choice, Init, Shape, Typer, Value};
use crate::base::{in_span, HashMap, HashSet};
use crate::flow::Body;
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init as Initializer, Live, Program, ScopeKind,
};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, Part, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub(crate) struct Demand {
    pub caller: usize,
    pub statement: usize,
    pub site: usize,
    pub suffix: String,
}

pub(crate) struct Obligation {
    pub body: Body,
    pub bare: Option<usize>,
    pub demands: Vec<Demand>,
}

fn parameter(p: &Program, id: DeclId) -> Option<DeclId> {
    let template = p.decl(id);
    let param = p.list(template.templates).next()?;
    let d = p.decl(param);
    (template.templates.len() == 1
        && template.live == Live::WhenInstantiated
        && template.constraint.is_none()
        && d.kind == DeclKind::TypeParameter
        && d.constraint.is_none()
        && d.ty.is_none()
        && d.flags == Flags::default()
        && d.templates.is_empty()
        && p.scope_of(d.scope).owner == Some(id))
    .then_some(param)
}

fn empty_header(p: &Program, id: DeclId) -> bool {
    let d = p.decl(id);
    let Some(header) = d.inner.and_then(|inner| p.scope_of(inner).parent) else { return false };
    let header = p.scope_of(header);
    d.scope == Program::FILE
        && d.live == Live::Always
        && d.templates.is_empty()
        && d.constraint.is_none()
        && header.kind == ScopeKind::Function
        && header.owner == Some(id)
        && header.parent == Some(Program::FILE)
        && !header.unsure
        && header.decls().next().is_none()
}

fn single(p: &Program, args: List) -> Option<TypeNodeId> {
    p.list(args).next().filter(|_| args.len() == 1)
}

fn closed_argument(typer: &mut Typer, node: TypeNodeId) -> Option<QTy> {
    let TypeNode::Named { path, .. } = typer.program.node(node) else { return None };
    if path.global || !matches!(typer.program.path(path), [part] if part.args.is_none()) {
        return None;
    }
    let ty = typer.resolve(node);
    matches!(typer.types.kind(ty.id), TyKind::Number(_)).then_some(ty)
}

fn free(typer: &mut Typer, id: DeclId, arguments: Option<List>) -> Option<String> {
    let p = &typer.program;
    let d = *p.decl(id);
    let mut decls = p.scope_of(Program::FILE).named(d.name);
    let primary = decls.next()?;
    if d.kind != DeclKind::Function
        || !empty_header(p, id)
        || !decls.eq([id])
        || primary == id
        || !typer.bodies.contains_key(&id)
    {
        return None;
    }
    parameter(p, primary)?;
    let template = *p.decl(primary);
    if template.kind != DeclKind::Function
        || template.flags != Flags::default()
        || template.arguments.is_some()
        || template.body.is_none()
        || template.params.len() != d.params.len()
        || template.at >= d.at
        || d.flags != if arguments.is_some() { Flags::SPECIALIZED } else { Flags::default() }
        || d.arguments.is_some()
        || p.tokens.names.text(d.name) == "main"
        || p.find(&[d.name], false, d.scope, d.at, &typer.library) != Found::Functions(vec![primary])
        || p.list::<DeclId>(template.params).chain(p.list(d.params)).any(|id| {
            let param = p.decl(id);
            param.flags != Flags::default() || param.tokens.is_some() || param.init != Initializer::None
        })
        || !typer.is_head_certain(primary)
        || !typer.is_head_certain(id)
    {
        return None;
    }
    let explicit = match arguments {
        Some(list) if !list.is_empty() => Some(closed_argument(typer, single(&typer.program, list)?)?),
        _ => None,
    };
    let signature = typer.signature(id).yes()?;
    if !typer.fixed_signature(signature) {
        return None;
    }
    let params = &typer.types.signature(signature).params;
    let values: Vec<_> = params.iter().map(|&ty| Value::temporary(ty, Shape::Name)).collect();
    let candidates = typer.candidates(&[primary], &[]);
    let [one] = candidates.list[..] else { return None };
    let args = typer.deduced_arguments(&one, explicit.as_slice(), &values).yes()?;
    let [arg] = args[..] else { return None };
    if !matches!(typer.types.kind(arg.id), TyKind::Number(_))
        || typer.types.substitute_signature(one.signature, &args) != signature
    {
        return None;
    }
    Some(format!("{}<{}>", typer.program.tokens.names.text(d.name), typer.spell(arg)))
}

struct Partial {
    primary: DeclId,
    class: DeclId,
    full: HashSet<QTy>,
    specialized_methods: HashSet<(Symbol, Option<QTy>)>,
}

fn pointer_partial(typer: &mut Typer, name: Symbol) -> Option<Partial> {
    let p = &typer.program;
    let mut decls = p.scope_of(Program::FILE).named(name);
    let primary = decls.next()?;
    parameter(p, primary)?;
    let first = p.decl(primary);
    if first.kind != DeclKind::Class || first.arguments.is_some() || first.flags != Flags::default() {
        return None;
    }
    let mut partial = None;
    let mut others = Vec::new();
    for id in decls {
        let d = p.decl(id);
        if d.kind != DeclKind::Class || d.flags != Flags::SPECIALIZED || d.at <= first.at || d.constraint.is_some() {
            return None;
        }
        let arg = single(p, d.arguments?)?;
        if empty_header(p, id) {
            others.push(arg);
            continue;
        }
        let param = parameter(p, id)?;
        let TypeNode::Pointer(node) = p.node(arg) else { return None };
        let TypeNode::Named { path, scope } = p.node(node) else { return None };
        let inner = p.scope_of(d.inner?);
        if partial.is_some()
            || inner.unsure
            || !inner.opened.is_empty()
            || !p.bases_of(id).is_empty()
            || path.global
            || !matches!(p.path(path), [part] if part.args.is_none())
            || p.find_path(path, scope, &typer.library) != Found::Decl(param)
        {
            return None;
        }
        partial = Some(id);
    }
    let class = partial?;
    let mut full = HashSet::default();
    for arg in others {
        let ty = typer.resolve(arg);
        if typer.is_open(ty) || !full.insert(ty) {
            return None;
        }
    }
    Some(Partial { primary, class, full, specialized_methods: HashSet::default() })
}

fn alias_arguments(typer: &Typer, d: &Decl, owner: DeclId) -> Option<List> {
    let p = &typer.program;
    let name = p.tokens.at_offset(d.at).checked_sub(2)?;
    if !p.tokens.is(name + 1, Op::Scope) || name > 0 && p.tokens.is(name - 1, Op::Scope) {
        return None;
    }
    let mut aliases = p.scope_of(Program::FILE).named(p.tokens.name(name)?);
    let alias = p.decl(aliases.next()?);
    if aliases.next().is_some() || alias.kind != DeclKind::Alias || !alias.templates.is_empty() || alias.at >= d.at {
        return None;
    }
    let TypeNode::Named { path, scope } = p.node(alias.ty?) else { return None };
    let [part] = p.path(path) else { return None };
    (p.find_path(path, scope, &typer.library) == Found::Decl(owner)).then_some(part.args?)
}

fn pointer_partials(typer: &mut Typer) -> HashMap<Symbol, Partial> {
    let p = &typer.program;
    let partials: HashSet<_> = p
        .scope_of(Program::FILE)
        .decls()
        .map(|id| p.decl(id))
        .filter(|d| d.kind == DeclKind::Class && d.arguments.is_some() && !d.templates.is_empty())
        .map(|d| d.name)
        .collect();
    let mut classes: HashMap<_, _> =
        partials.into_iter().filter_map(|name| Some((name, pointer_partial(typer, name)?))).collect();
    if classes.is_empty() {
        return classes;
    }
    for i in 0..typer.program.decls.len() {
        let p = &typer.program;
        let d = p.decls[i];
        if d.kind != DeclKind::Function || d.scope == Program::FILE || !d.templates.is_empty() {
            continue;
        }
        let Some(owner) = p.scope_of(d.scope).owner else { continue };
        let Some(partial) = classes.get_mut(&p.decl(owner).name) else { continue };
        if owner != partial.primary && owner != partial.class {
            continue;
        }
        let arguments = if d.arguments.is_none() && !d.flags.has(Flags::SPECIALIZED) {
            let Some(header) = d.inner.and_then(|inner| p.scope_of(inner).parent) else { continue };
            if p.scope_of(header).owner != Some(DeclId(i as u32)) {
                continue;
            }
            alias_arguments(typer, &d, owner)
        } else {
            d.arguments
        };
        let receiver = arguments.and_then(|args| single(p, args)).and_then(|node| {
            let ty = typer.resolve(node);
            (!typer.is_open(ty)).then_some(ty)
        });
        partial.specialized_methods.insert((d.name, receiver));
    }
    classes
}

fn receiver(typer: &Typer, callee: ExprId) -> Option<(Part, Part, DeclId, bool)> {
    let p = &typer.program;
    let (owner, method, scope, instance) = match p.expr_kind(callee) {
        ExprKind::Name { path, scope } if !path.global => {
            let [owner, method] = p.path(path) else { return None };
            (*owner, *method, scope, false)
        }
        ExprKind::Member { base, path, arrow: false } if !path.global => {
            let [method] = p.path(path) else { return None };
            let ExprKind::Name { path, scope } = p.expr_kind(base) else { return None };
            let Found::Decl(id) = p.found(base, &typer.library) else { return None };
            let d = p.decl(id);
            let here = p.scope_of(scope);
            if path.global
                || !matches!(p.path(path), [part] if part.args.is_none())
                || d.scope != scope
                || d.kind != DeclKind::Variable
                || d.live != Live::Always
                || d.flags != Flags::default()
                || d.init != Initializer::None
                || d.at >= method.at
                || typer.inactive_locals.contains(&id)
                || !here.named(d.name).eq([id])
            {
                return None;
            }
            let TypeNode::Named { path, scope } = p.node(d.ty?) else { return None };
            let [owner] = p.path(path) else { return None };
            if path.global || scope != d.scope {
                return None;
            }
            (*owner, *method, scope, true)
        }
        _ => return None,
    };
    let block = p.scope_of(scope);
    if block.kind != ScopeKind::Block || block.unsure || !block.opened.is_empty() || method.args.is_some() {
        return None;
    }
    let Found::Decl(primary) = p.find(&[owner.name], false, scope, owner.at, &typer.library) else { return None };
    Some((owner, method, primary, instance))
}

fn selected(typer: &mut Typer, classes: &HashMap<Symbol, Partial>, expr: ExprId) -> Option<(DeclId, QTy, usize, QTy)> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
    if !args.is_empty() {
        return None;
    }
    let (owner, method, primary, instance) = receiver(typer, callee)?;
    let partial = classes.get(&owner.name)?;
    if partial.primary != primary || partial.specialized_methods.contains(&(method.name, None)) {
        return None;
    }
    let TypeNode::Pointer(node) = p.node(single(p, owner.args?)?) else { return None };
    let class = p.decl(partial.class);
    let scope = p.scope_of(class.inner?);
    let id = {
        let mut members = scope.named(method.name);
        let (Some(id), None) = (members.next(), members.next()) else { return None };
        id
    };
    let d = p.decl(id);
    if d.kind != DeclKind::Function
        || d.scope != class.inner?
        || p.scope_of(d.inner?).parent != Some(d.scope)
        || d.access != Access::Public
        || d.live != Live::WhenInstantiated
        || d.body.is_none()
        || d.at >= owner.at
        || d.arguments.is_some()
        || !d.templates.is_empty()
        || d.constraint.is_some()
        || !d.params.is_empty()
        || d.flags != if instance { Flags::default() } else { Flags::STATIC }
    {
        return None;
    }
    let arg = closed_argument(typer, node)?;
    let pointer = typer.types.pointer(arg);
    if partial.full.contains(&pointer)
        || partial.specialized_methods.contains(&(method.name, Some(pointer)))
        || !typer.is_head_certain(id)
    {
        return None;
    }
    let set = typer.candidates(&[id], &[arg]);
    let ty = typer.types.class(Owner::Script(partial.class), &[arg]).plain();
    let object = instance.then(|| Value::object(ty, Shape::Name));
    let call = Call { object: object.as_ref(), explicit: &[], args: &[], how: Init::Argument };
    let previous = typer.unsatisfied;
    let (choice, chosen) = typer.rank_call(&set, call, None);
    typer.unsatisfied = previous;
    let Choice::One { result, .. } = choice else { return None };
    (chosen == Some(id)).then_some((id, arg, method.at as usize, result))
}

pub(in crate::model) fn selected_methods(typer: &mut Typer, calls: Vec<ExprId>) -> impl Iterator<Item = DeclId> + '_ {
    let classes = pointer_partials(typer);
    calls.into_iter().filter_map(move |expr| Some(selected(typer, &classes, expr)?.0))
}

fn direct_calls(typer: &Typer, id: DeclId, calls: &mut Vec<(ExprId, u32, u32)>) -> Option<()> {
    let p = &typer.program;
    let d = p.decl(id);
    if d.kind != DeclKind::Function
        || d.scope != Program::FILE
        || d.live != Live::Always
        || d.flags != Flags::default()
        || !d.templates.is_empty()
        || d.arguments.is_some()
        || d.constraint.is_some()
        || p.scope_of(d.inner?).parent != Some(d.scope)
        || !typer.bodies.contains_key(&id)
    {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(d.body?) else { return None };
    let start = p.tokens.get(p.tokens.partner(d.tokens?.1)?).at;
    for stmt in p.list::<StmtId>(list) {
        let (kind, span) = p.stmts[stmt.0 as usize];
        let expr = match kind {
            StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => expr,
            StmtKind::Local(vars) => {
                let Some(id) = p.list(vars).next().filter(|_| vars.len() == 1) else { continue };
                let local = p.decl(id);
                if local.kind != DeclKind::Variable
                    || local.live != Live::Always
                    || local.flags != Flags::default()
                    || typer.inactive_locals.contains(&id)
                {
                    continue;
                }
                let Initializer::Value(value) = local.init else { continue };
                value
            }
            _ => break,
        };
        if let ExprKind::Call { callee, args } = p.expr_kind(expr) {
            if args.is_empty() {
                calls.push((expr, start, span.start));
            } else if args.len() == 1 {
                let arg = p.list(args).next()?;
                if matches!(p.expr_kind(arg), ExprKind::Call { args, .. } if args.is_empty())
                    && matches!(p.found(callee, &typer.library), Found::Library(LibraryName::Function(_)))
                {
                    calls.push((arg, start, span.start));
                }
            }
        }
        if matches!(kind, StmtKind::Return(_)) {
            break;
        }
    }
    Some(())
}

pub(super) fn conditional_return(typer: &Typer, d: &Decl, expr: ExprId, yes: StmtId) -> bool {
    let p = &typer.program;
    let branch = match p.stmt_kind(yes) {
        StmtKind::Block(list) if list.len() == 1 => p.stmt_kind(StmtId(p.lists[list.start as usize])),
        kind => kind,
    };
    if !matches!(branch, StmtKind::Return(Some(_)) | StmtKind::Throw(_)) {
        return false;
    }
    let param = |operand: ExprId| {
        let Found::Decl(id) = p.found(operand, &typer.library) else { return None };
        p.list::<DeclId>(d.params).any(|param| param == id).then_some(())?;
        typer.number_of(typer.values[operand.0 as usize]?.ty)
    };
    match p.expr_kind(expr) {
        ExprKind::Name { .. } => param(expr).is_some(),
        ExprKind::Binary {
            op: Op::Greater | Op::Less | Op::Equal | Op::NotEqual | Op::LessEqual | Op::GreaterEqual,
            left,
            right,
        } => matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n))))
            if param(left).and_then(whole_range).is_some_and(|(min, max)| min < n && n < max)),
        _ => false,
    }
}

fn obligation(typer: &mut Typer, id: DeclId, name: String) -> Option<Obligation> {
    let d = *typer.program.decl(id);
    if typer.returns_several(id) || typer.has_auto(d.ty?) {
        return None;
    }
    let result = typer.declared(id);
    if typer.is_open(result) || !matches!(typer.types.kind(result.id), TyKind::Number(_) | TyKind::Pointer(_)) {
        return None;
    }
    let p = &typer.program;
    let (first, close) = d.tokens?;
    let open = p.tokens.partner(close)?;
    let head = p.tokens.at_offset(d.at);
    if first != open + 1
        || !p.tokens.is(open, Op::OpenBrace)
        || head >= open
        || p.tokens.name(head) != Some(d.name)
        || p.tokens.get(head).at != d.at
    {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(d.body?) else { return None };
    let mut bare = None;
    for (index, stmt) in p.list::<StmtId>(list).enumerate() {
        let (kind, span) = p.stmts[stmt.0 as usize];
        match kind {
            StmtKind::Return(None) => {
                let k = p.tokens.at_offset(span.start);
                if p.tokens.name(k) != Some(Symbol::RETURN) || !p.tokens.is(k + 1, Op::Semicolon) {
                    return None;
                }
                bare = Some(span.start as usize);
                break;
            }
            StmtKind::Expr(expr) if matches!(p.expr_kind(expr), ExprKind::Literal(_) | ExprKind::Name { .. }) => {}
            StmtKind::Quiet if p.tokens.is(p.tokens.at_offset(span.start), Op::Semicolon) => {}
            StmtKind::If { first: None, test: Some(test), constant: false, no: None, yes }
                if index + 1 == list.len() && conditional_return(typer, &d, test, yes) => {}
            _ => return None,
        }
    }
    let body = Body {
        head: d.at as usize,
        start: p.tokens.get(open).at as usize,
        end: p.tokens.get(close).at as usize,
        ret: typer.spell(result),
        name,
    };
    Some(Obligation { body, bare, demands: Vec::new() })
}

pub(crate) fn returns(typer: &mut Typer) -> Vec<Obligation> {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole
        || file.unsure
        || !typer.has_main()
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || file.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
    {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (id, args) in p.free_specializations.clone() {
        if let Some(name) = free(typer, id, args) {
            out.extend(obligation(typer, id, name));
        }
    }
    let classes = pointer_partials(typer);
    if classes.is_empty() {
        return out;
    }
    let mut calls = Vec::new();
    for id in typer.program.scope_of(Program::FILE).decls() {
        direct_calls(typer, id, &mut calls);
    }
    let mut seen = HashMap::default();
    for (expr, start, statement) in calls {
        if in_span(typer.after_exits(), typer.start(expr) as usize) {
            continue;
        }
        let Some((id, arg, site, result)) = selected(typer, &classes, expr) else { continue };
        if typer.is_open(result) || result != typer.declared(id) {
            continue;
        }
        let Some(index) = *seen.entry(id).or_insert_with(|| {
            let p = &typer.program;
            let owner = p.scope_of(p.decl(id).scope).owner?;
            let name = p.full_name(owner);
            out.push(obligation(typer, id, name)?);
            Some(out.len() - 1)
        }) else {
            continue;
        };
        let p = &typer.program;
        let suffix = format!("<{}*>::{}", typer.spell(arg), p.tokens.names.text(p.decl(id).name));
        out[index].demands.push(Demand { caller: start as usize, statement: statement as usize, site, suffix });
    }
    out
}

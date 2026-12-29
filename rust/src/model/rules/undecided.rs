use super::{kinds, named};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::{Init::Argument, Rank, Typer};
use crate::model::types::{Binding, Number, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    BAD_CONCEPT "constant", "cannot evaluate concept `{name}`: the requirement on `{name2}` cannot be checked";
    BAD_REQUIREMENT "constant", "cannot evaluate this `requires`: the requirement on `{name}` cannot be checked";
    CALL_REQUIRED "call-type", "`{name}` cannot be called: the compiler cannot decide the requirement `{name2}(...)` for a lambda";
    UNDECIDED "call-type", "`{name}` cannot be called: the compiler does not check `{name2}.` in a `requires` without parameters; write `requires(T {name2}) { ... }`";
}

/// `template<typename T> int64 f(T a) requires requires { a.size(); }` compiles until it is called.
pub(super) fn call(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return };
    let Some((&id, rest)) = list.split_first() else { return };
    let decl = *typer.program.decl(id);
    let Some(test) = decl.constraint.or_else(|| {
        if typer.program.extent != Extent::Whole || decl.templates.len() != 1 {
            return None;
        }
        let param = typer.program.list(decl.templates).next()?;
        typer.program.decl(param).constraint
    }) else {
        return;
    };
    let around = typer.program.scope_of(decl.scope);
    let complete =
        around.named(decl.name).count() == list.len() && !typer.program.may_find_by_argument(part.name, None);
    let is_free = decl.kind == DeclKind::Function && matches!(around.kind, ScopeKind::File | ScopeKind::Namespace);
    let is_pack = |param: DeclId| typer.program.decl(param).flags.has(Flags::PACK);
    let is_plain = decl.params.len() == args.len() && !typer.program.list(decl.params).any(is_pack);
    if !complete || !is_plain || !is_free {
        return;
    }
    let overloaded = !rest.is_empty();
    if !overloaded && part.args.is_none() {
        if let Some(name) = requires_lambda_call(typer, &decl, test, args) {
            let mut parts = named(part.name);
            parts.names[1] = name;
            return typer.refuse(part.at, &CALL_REQUIRED, parts);
        }
    }
    let Some(param) = required_member(typer, id, overloaded) else { return };
    if overloaded {
        let mut scopes = std::iter::successors(Some(scope), |&id| typer.program.scope_of(id).parent);
        if path.global
            || part.args.is_some()
            || typer.program.extent != Extent::Whole
            || !typer.program.unread.is_empty()
            || scopes.any(|id| {
                let here = typer.program.scope_of(id);
                here.unsure || !here.opened.is_empty() || here.kind == ScopeKind::Class
            })
            || typer.library.has_function_somewhere(typer.program.tokens.names.text(part.name))
        {
            return;
        }
        let Some(arg) = typer.program.list(args).next() else { return };
        if rest.iter().any(|&id| required_member(typer, id, true).is_none()) {
            let [other] = rest else { return };
            if !mixed_pair(typer, id, *other, callee, arg) {
                return;
            }
        } else {
            let ty = typer.quiet(arg).ty;
            if typer.is_open(ty) {
                return;
            }
        }
    }
    let mut parts = named(part.name);
    parts.names[1] = param.name;
    typer.refuse(part.at, &UNDECIDED, parts);
}

fn returned_in_main(program: &Program, callee: ExprId) -> bool {
    let mut entries = program.scope_of(Program::FILE).named(Symbol::MAIN);
    let Some(id) = entries.next() else { return false };
    let entry = program.decl(id);
    if entries.next().is_some()
        || entry.kind != DeclKind::Function
        || entry.live != Live::Always
        || !entry.templates.is_empty()
    {
        return false;
    }
    let Some(StmtKind::Block(body)) = entry.body.map(|id| program.stmt_kind(id)) else { return false };
    let Some(last) = program.list(body).nth(body.len().saturating_sub(1)) else { return false };
    let StmtKind::Return(Some(expr)) = program.stmt_kind(last) else { return false };
    matches!(program.expr_kind(expr), ExprKind::Call { callee: name, .. } if name == callee)
}

fn mixed_pair(typer: &mut Typer, id: DeclId, other: DeclId, callee: ExprId, arg: ExprId) -> bool {
    let program = &typer.program;
    let first = *program.decl(id);
    let second = *program.decl(other);
    if second.kind != DeclKind::Function
        || second.scope != Program::FILE
        || second.constraint.is_some()
        || second.params.len() != 1
        || second.body.is_none()
        || first.flags != Flags::default()
        || second.flags != Flags::default()
        || first.at >= second.at
        || second.at >= typer.start(callee)
        || typer.returns_several(other)
        || !returned_in_main(program, callee)
        || !typer.is_whole()
    {
        return false;
    }
    let Some(ExprKind::Requires { items, .. }) = first.constraint.map(|test| program.expr_kind(test)) else {
        return false;
    };
    let Some(item) = program.list(items).next() else { return false };
    let ExprKind::Call { callee: member, args } = program.expr_kind(item) else { return false };
    let ExprKind::Member { path, .. } = program.expr_kind(member) else { return false };
    if !args.is_empty() || !matches!(program.path(path), [part] if part.args.is_none()) {
        return false;
    }
    let ExprKind::Name { scope, .. } = program.expr_kind(arg) else { return false };
    let Found::Decl(local) = program.found(arg, &typer.library) else { return false };
    let local = program.decl(local);
    if local.kind != DeclKind::Variable
        || local.scope != scope
        || !matches!(local.ty.map(|ty| program.node(ty)), Some(TypeNode::Named { .. }))
    {
        return false;
    }
    let Some(param) = program.list(second.params).next() else { return false };
    let param = *program.decl(param);
    if !matches!(param.ty.map(|ty| program.node(ty)), Some(TypeNode::Named { .. })) {
        return false;
    }
    let set = typer.candidates(&[id, other], &[]);
    let [constrained, alternative] = set.list[..] else { return false };
    let value = typer.quiet(arg);
    if typer.is_open(value.ty) {
        return false;
    }
    let mut rank = |one| {
        let sig = typer.deduce(&one, &[], &[value]).yes()?;
        let sig = typer.types.signature(sig);
        let [to] = sig.params[..] else { return None };
        if sig.required != 1 || sig.variadic || !matches!(typer.types.kind(sig.result.id), TyKind::Number(_)) {
            return None;
        }
        Some((typer.convert(&value, to, Argument).yes()?, to))
    };
    let Some((Rank::Exact, _)) = rank(constrained) else { return false };
    match rank(alternative) {
        Some((Rank::Exact, _)) => {
            plain_parameter(typer, &second, &param)
                && typer.plain_class(value.ty).is_some_and(|class| typer.is_plain_class(class))
        }
        Some((Rank::Standard, to)) if alternative.templates == 0 => {
            typer.types.kind(value.ty.id) == TyKind::Number(Number::Int64)
                && typer.types.kind(to.id) == TyKind::Number(Number::Float64)
        }
        _ => false,
    }
}

fn required_member(typer: &mut Typer, id: DeclId, overloaded: bool) -> Option<Decl> {
    let decl = *typer.program.decl(id);
    let ExprKind::Requires { params, items } = typer.program.expr_kind(decl.constraint?) else { return None };
    if !params.is_empty() {
        return None;
    }
    if !overloaded {
        let items: Vec<ExprId> = typer.program.list(items).collect();
        return items.into_iter().find_map(|item| {
            let item = match typer.program.expr_kind(item) {
                ExprKind::Binary { op: Op::Plus, left, right }
                    if typer.program.extent == Extent::Whole
                        && matches!(typer.program.expr_kind(right), ExprKind::Literal(Literal::Number(..))) =>
                {
                    left
                }
                _ => item,
            };
            member_of_parameter(typer, &decl, item)
        });
    }
    if decl.scope != Program::FILE
        || decl.kind != DeclKind::Function
        || decl.body.is_none()
        || decl.flags.has(Flags::SPECIALIZED.with(Flags::VARIADIC))
        || typer.returns_several(id)
        || decl.params.len() != 1
        || items.len() != 1
    {
        return None;
    }
    let item = typer.program.list(items).next()?;
    let param = member_of_parameter(typer, &decl, item)?;
    plain_parameter(typer, &decl, &param).then_some(param)
}

fn plain_parameter(typer: &Typer, decl: &Decl, param: &Decl) -> bool {
    let Some(own) = type_parameter(typer, decl) else { return false };
    let Some(id) = typer.program.list(decl.templates).next() else { return false };
    let template = typer.program.decl(id);
    !param.flags.has(Flags::PACK)
        && param.init == Init::None
        && param.ty.is_some_and(|ty| is_named(typer, ty, own))
        && template.constraint.is_none()
        && template.ty.is_none()
        && template.init == Init::None
}

fn type_parameter(typer: &Typer, decl: &Decl) -> Option<Symbol> {
    let id = typer.program.list::<DeclId>(decl.templates).next().filter(|_| decl.templates.len() == 1)?;
    let param = typer.program.decl(id);
    (param.kind == DeclKind::TypeParameter && !param.flags.has(Flags::PACK)).then_some(param.name)
}

fn is_named(typer: &Typer, node: TypeNodeId, name: Symbol) -> bool {
    matches!(typer.program.node(node), TypeNode::Named { path, .. }
        if !path.global && matches!(typer.program.path(path), [part] if part.name == name && part.args.is_none()))
}

fn requires_lambda_call(typer: &mut Typer, decl: &Decl, test: ExprId, args: List) -> Option<Symbol> {
    let program = &typer.program;
    let own = type_parameter(typer, decl)?;
    let test = match program.expr_kind(test) {
        ExprKind::Binary { op: Op::And, left, right }
            if program.extent == Extent::Whole
                && matches!(
                    program.expr_kind(right),
                    ExprKind::Literal(Literal::Number(Number::Bool, Some(Constant::Int(1))))
                ) =>
        {
            left
        }
        _ => test,
    };
    let (test, ty) = if let ExprKind::Name { path, .. } = program.expr_kind(test) {
        let &[part] = program.path(path) else { return None };
        if let Some(written) = part.args {
            if written.len() != 1 || !is_named(typer, program.list(written).next()?, own) {
                return None;
            }
        } else if decl.constraint.is_some() {
            return None;
        }
        let Found::Decl(id) = program.found(test, &typer.library) else { return None };
        let concept = program.decl(id);
        if concept.kind != DeclKind::Concept {
            return None;
        }
        (concept.constraint?, type_parameter(typer, concept)?)
    } else {
        (test, own)
    };
    let ExprKind::Requires { params, items } = program.expr_kind(test) else { return None };
    if params.len() != 1 || items.len() != 1 {
        return None;
    }
    let param = program.list::<DeclId>(params).next()?;
    let item = program.list::<ExprId>(items).next()?;
    let ExprKind::Call { callee, args: given } = program.expr_kind(item) else { return None };
    let literal = |arg| matches!(program.expr_kind(arg), ExprKind::Literal(Literal::Number(..)));
    if !program.list(given).all(literal) {
        return None;
    }
    let Found::Decl(id) = program.found(callee, &typer.library) else { return None };
    let called = program.decl(param);
    if id != param || !is_named(typer, called.ty?, ty) {
        return None;
    }
    let matches_type = |node| match program.node(node) {
        TypeNode::Reference(to, Binding::Lvalue) if program.extent == Extent::Whole => {
            matches!(program.node(to), TypeNode::Const(inner) if is_named(typer, inner, own))
        }
        _ => is_named(typer, node, own),
    };
    let index = program.list::<DeclId>(decl.params).position(|id| program.decl(id).ty.is_some_and(matches_type))?;
    let arg = program.list::<ExprId>(args).nth(index)?;
    let name = called.name;
    let value = typer.quiet(arg);
    matches!(typer.types.kind(value.ty.id), TyKind::Closure(_)).then_some(name)
}

fn member_of_parameter(typer: &mut Typer, function: &Decl, item: ExprId) -> Option<Decl> {
    let member = match typer.program.expr_kind(item) {
        ExprKind::Call { callee, .. } => callee,
        _ => item,
    };
    let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(member) else { return None };
    let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return None };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return None };
    let is_own = typer.program.list::<DeclId>(function.params).any(|param| param == id);
    let ty = typer.declared(id);
    (is_own && typer.is_open(ty)).then(|| *typer.program.decl(id))
}

pub(super) fn initialized(typer: &mut Typer, within: Option<DeclId>, local: &Decl, value: ExprId) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(value) else { return };
    let &[part] = typer.program.path(path) else { return };
    let Some(args) = part.args.filter(|args| args.len() == 1) else { return };
    let Some(caller) = within.map(|id| typer.program.decl(id)) else { return };
    if caller.kind != DeclKind::Function
        || caller.scope != Program::FILE
        || caller.live != Live::Always
        || !caller.templates.is_empty()
        || local.live != Live::Always
        || typer.program.extent != Extent::Whole
    {
        return;
    }
    let Found::Decl(id) = typer.program.found(value, &typer.library) else { return };
    let concept = *typer.program.decl(id);
    if concept.kind != DeclKind::Concept
        || concept.scope != Program::FILE
        || concept.at >= part.at
        || typer.program.scope_of(Program::FILE).named(part.name).count() != 1
        || type_parameter(typer, &concept).is_none()
        || !typer.is_whole()
    {
        return;
    }
    let Some(template) = typer.program.list(concept.templates).next() else { return };
    let Some(test) = concept.constraint else { return };
    let Some(node) = typer.program.list(args).next() else { return };
    let Some(written) = local.ty else { return };
    if typer.program.decl(template).constraint.is_some()
        || !matches!(typer.program.node(node), TypeNode::Named { .. })
        || !matches!(typer.program.node(written), TypeNode::Named { .. })
        || typer.resolve(written) != QTy::BOOL
    {
        return;
    }
    let argument = typer.resolve(node);
    if !matches!(typer.types.kind(argument.id), TyKind::Number(_)) {
        return;
    }
    if let Some(name) = unchecked(typer, test) {
        let mut parts = named(part.name);
        parts.names[1] = name;
        typer.refuse(part.at, &BAD_CONCEPT, parts);
    }
}

pub(super) fn returned(typer: &mut Typer, within: DeclId, value: ExprId) {
    if !matches!(typer.program.expr_kind(value), ExprKind::Requires { .. }) {
        return;
    }
    let caller = typer.program.decl(within);
    if caller.kind == DeclKind::Function
        && caller.scope == Program::FILE
        && caller.live == Live::WhenInstantiated
        && caller.constraint.is_none()
        && typer.program.scope_of(caller.scope).named(caller.name).count() == 1
        && typer.program.extent == Extent::Whole
        && typer.is_whole()
    {
        if let Some(name) = unchecked(typer, value) {
            typer.refuse_name(typer.start(value), &BAD_REQUIREMENT, name);
        }
    }
}

fn file_object(typer: &mut Typer, params: List, base: ExprId) -> Option<(Symbol, QTy)> {
    let program = &typer.program;
    let ExprKind::Name { path, .. } = program.expr_kind(base) else { return None };
    let [part] = program.path(path) else { return None };
    let Found::Decl(id) = program.found(base, &typer.library) else { return None };
    let decl = program.decl(id);
    if part.args.is_some()
        || program.list::<DeclId>(params).any(|param| param == id)
        || decl.kind != DeclKind::Variable
        || decl.scope != Program::FILE
        || decl.at >= typer.start(base)
        || !decl.templates.is_empty()
        || !matches!(program.node(decl.ty?), TypeNode::Named { .. })
        || program.scope_of(decl.scope).named(decl.name).count() != 1
    {
        return None;
    }
    Some((decl.name, typer.declared(id)))
}

fn unchecked(typer: &mut Typer, test: ExprId) -> Option<Symbol> {
    let program = &typer.program;
    let (params, item) = match program.expr_kind(test) {
        ExprKind::Name { .. } => (List::default(), test),
        _ => program.single_requirement(test)?,
    };
    let text = |expr| matches!(program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }));
    let (member, called) = match program.expr_kind(item) {
        ExprKind::Index { base, args } if args.len() == 1 => {
            program.list(args).next().filter(|&arg| text(arg))?;
            let (name, ty) = file_object(typer, params, base)?;
            let TyKind::Class(_, args) = typer.types.kind(ty.id) else { return None };
            let [key, _] = &typer.types.args(args)[..] else { return None };
            return (typer.is_of(ty, "std::map")
                && matches!(typer.types.kind(key.id), TyKind::Number(n) if !n.is_float() && n != Number::Bool))
            .then_some(name);
        }
        ExprKind::Conditional { test, yes, no } if text(no) => {
            let ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) = program.expr_kind(yes)
            else {
                return None;
            };
            let (name, ty) = file_object(typer, params, test)?;
            return (ty == QTy::BOOL && n != 0).then_some(name);
        }
        ExprKind::Name { path, scope } => {
            let &[part] = program.path(path) else { return None };
            let name = part.name;
            let text = program.tokens.names.text(name);
            return (part.args.is_none()
                && !name.is_reserved()
                && !text.starts_with("__")
                && program.stuck.is_empty()
                && program.unread.is_empty()
                && program.found(item, &typer.library) == Found::Nothing
                && program.find(&[name], path.global, scope, u32::MAX, &typer.library) == Found::Nothing
                && !typer.is_named_outside(name)
                && !crate::api::is_global_name(text)
                && !typer.library.is_known_somewhere(text))
            .then_some(name);
        }
        ExprKind::Call { callee, args } if args.is_empty() => (callee, true),
        _ => (item, false),
    };
    let ExprKind::Member { base, path, arrow } = program.expr_kind(member) else { return None };
    let &[part] = program.path(path) else { return None };
    if part.args.is_some() || path.global {
        return None;
    }
    let id = match program.expr_kind(base) {
        ExprKind::Name { .. } => {
            let (_, ty) = file_object(typer, params, base)?;
            if matches!(typer.types.kind(ty.id), TyKind::Number(_)) && !arrow {
                return Some(part.name);
            }
            typer.plain_class(ty)?
        }
        ExprKind::Construct { ty, args, braces: false } if args.is_empty() && called => {
            let TypeNode::Named { path, scope } = program.node(ty) else { return None };
            let Found::Decl(id) = program.find_path(path, scope, &typer.library) else { return None };
            id
        }
        ExprKind::Call { callee, args } if args.is_empty() && called => {
            let Found::Decl(id) = program.found(callee, &typer.library) else { return None };
            id
        }
        _ => return None,
    };
    let class = typer.program.decl(id);
    if !typer.is_plain_class(id)
        || class.scope != Program::FILE
        || class.at >= typer.start(base)
        || !typer.program.bases_of(id).is_empty()
        || typer.program.scope_of(class.scope).named(class.name).count() != 1
        || typer.has_friends(id)
    {
        return None;
    }
    let body = typer.class_body(id)?;
    let tokens = &typer.program.tokens;
    if arrow {
        return (!(body.0..body.1).any(|k| tokens.name(k) == Some(Symbol::OPERATOR))).then_some(part.name);
    }
    match typer.members_named(id, part.name)[..] {
        [] if !(body.0..body.1).any(|k| tokens.name(k) == Some(part.name)) => Some(part.name),
        [field] if !called => {
            let decl = typer.program.decl(field);
            (decl.kind == DeclKind::Field && decl.access == Access::Private).then_some(part.name)
        }
        _ => None,
    }
}

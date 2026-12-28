use super::{kinds, named};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::TyKind;
use crate::model::words::Symbol;

kinds! {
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
    let Some(test) = decl.constraint else { return };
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
            || rest.iter().any(|&id| required_member(typer, id, true).is_none())
            || typer.library.has_function_somewhere(typer.program.tokens.names.text(part.name))
        {
            return;
        }
        let Some(arg) = typer.program.list(args).next() else { return };
        let ty = typer.quiet(arg).ty;
        if typer.is_open(ty) {
            return;
        }
    }
    let mut parts = named(part.name);
    parts.names[1] = param.name;
    typer.refuse(part.at, &UNDECIDED, parts);
}

fn required_member(typer: &mut Typer, id: DeclId, overloaded: bool) -> Option<Decl> {
    let decl = *typer.program.decl(id);
    let ExprKind::Requires { params, items } = typer.program.expr_kind(decl.constraint?) else { return None };
    if !params.is_empty() {
        return None;
    }
    if !overloaded {
        let items: Vec<ExprId> = typer.program.list(items).collect();
        return items.into_iter().find_map(|item| member_of_parameter(typer, &decl, item));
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
    let own = type_parameter(typer, &decl)?;
    let item = typer.program.list(items).next()?;
    let param = member_of_parameter(typer, &decl, item)?;
    let plain = !param.flags.has(Flags::PACK) && param.init == Init::None && is_named(typer, param.ty?, own);
    let template = typer.program.decl(typer.program.list(decl.templates).next()?);
    (plain && template.constraint.is_none() && template.ty.is_none() && template.init == Init::None).then_some(param)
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
    let (test, ty) = if let ExprKind::Name { path, .. } = program.expr_kind(test) {
        let &[part] = program.path(path) else { return None };
        let written = part.args?;
        if written.len() != 1 || !is_named(typer, program.list(written).next()?, own) {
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
    let index = program
        .list::<DeclId>(decl.params)
        .position(|id| program.decl(id).ty.is_some_and(|node| is_named(typer, node, own)))?;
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

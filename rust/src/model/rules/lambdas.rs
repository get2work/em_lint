use super::{kinds, lifetime, DECLARATION};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Part, Span, TypeNode, TypeNodeId};
use crate::model::typer::{Place, Typer};
use crate::model::types::{Binding, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    TWICE "scope", "`{name}` is captured twice";
    OWN_NAME DECLARATION, "this crashes the compiler: `{name}` is used inside its own `auto` initializer; use a named function";
    REPEATS "scope", "`{name}` is already captured by the `=` before it";
    REPEATS_REFERENCE "scope", "`{name}` is already captured by the `&` before it";
    ALL_LATER "scope", "`=` or `&` for all names must be the first capture";
    STATIC_CAPTURED "scope", "`{name}` is static and needs no capture; the compiler refuses it here";
    NO_OBJECT "scope", "`{name}` cannot be captured here: the function around has no object";
    PARAMETER "scope", "`{name}` is captured, so no parameter can have this name";
    LOST "scope", "`{name}` is not found: a lambda with an `auto` parameter loses what it captures in a template method of another class; write the type of the parameter";
    WRITTEN_TUPLE "convert", "a lambda handed to a template cannot have a `std::tuple<...>` written in its head; name the type with `using` first";
    TYPELESS "call-type", "`std::{name2}` finds no type for the `auto` parameter `{name}` of a lambda handed to `std::sort`; write its type";
    VALUE_BY_REFERENCE "scope", "`{name}` cannot be a reference to a value; capture it by copy";
}

/// Seen twice: the compiler crashes on `auto f = [&](int64 n) { return n > 0 ? f(n - 1) : 0; };`.
pub(super) fn own_name(typer: &mut Typer, variable: DeclId) {
    let decl = *typer.program.decl(variable);
    let Init::Value(value) = decl.init else { return };
    let ExprKind::Lambda(id) = typer.program.expr_kind(value) else { return };
    let lambda = *typer.program.decl(id);
    let captures: Vec<ExprId> = typer.program.list(lambda.inits).collect();
    let all = matches!(captures[..], [one] if typer.program.expr_kind(one)
        == ExprKind::Capture { name: None, by_reference: true, value: None });
    let deduced = lambda.ty.is_none_or(|ty| typer.program.node(ty) == TypeNode::Auto);
    let Some(body) = lambda.body.filter(|_| all && deduced && lambda.templates.is_empty()) else { return };
    let mut returns = Vec::new();
    lifetime::collect(typer, body, &mut returns);
    let calls = typer.calls.get_or_init(|| {
        let mut calls: HashMap<Symbol, Vec<ExprId>> = HashMap::default();
        for (k, &(kind, _)) in typer.program.exprs.iter().enumerate() {
            let ExprKind::Call { callee, .. } = kind else { continue };
            let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { continue };
            if let &[part] = typer.program.path(path) {
                calls.entry(part.name).or_default().push(ExprId(k as u32));
            }
        }
        calls
    });
    for call in calls.get(&decl.name).cloned().unwrap_or_default() {
        let (ExprKind::Call { callee, .. }, span) = typer.program.exprs[call.0 as usize] else { continue };
        let returned = returns.iter().any(|&value| {
            let around = typer.program.expr_span(value);
            around.start <= span.start && span.end <= around.end
        });
        let ExprKind::Name { scope, .. } = typer.program.expr_kind(callee) else { continue };
        let own = returned && typer.program.found(callee, &typer.library) == Found::Decl(variable);
        if own && functions_between(typer, scope, decl.scope) == 1 {
            typer.refuse_name(typer.start(callee), &OWN_NAME, decl.name);
            return;
        }
    }
}

pub(super) fn handed_over(typer: &mut Typer, callee: ExprId, args: List) {
    let (ExprKind::Member { path, .. } | ExprKind::Name { path, .. }) = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let is_generic = |&(_, id): &(usize, DeclId)| {
        let lambda = typer.program.decl(id);
        let mut params = typer.program.list::<DeclId>(lambda.params).map(|id| typer.program.decl(id).ty);
        lambda.templates.is_empty() && params.any(|ty| ty.is_some_and(|ty| is_auto(typer, ty)))
    };
    let lambdas = args.iter().enumerate().filter_map(|(k, &arg)| match typer.program.expr_kind(arg) {
        ExprKind::Lambda(id) => Some((k, id)),
        _ => None,
    });
    let lambdas: Vec<(usize, DeclId)> = lambdas.filter(is_generic).collect();
    if lambdas.is_empty() || part.args.is_some() {
        return;
    }
    let Some((class, method)) = called_method(typer, callee, part.name) else { return };
    for (k, id) in lambdas {
        let lambda = *typer.program.decl(id);
        let is_own = scopes_around(typer, lambda.scope).any(|scope| typer.program.scope_of(scope).owner == Some(class));
        if is_own || !calls_its_parameter(typer, method, k) {
            continue;
        }
        if let Some(name) = lost_name(typer, &lambda) {
            return typer.refuse_name(typer.start(args[k]), &LOST, name);
        }
    }
}

/// `std::sort` reads the body of a generic lambda before it knows the types of the parameters.
pub(super) fn handed_to_template(typer: &mut Typer, callee: ExprId, args: List) {
    let Some(last) = typer.program.list::<ExprId>(args).last() else { return };
    let ExprKind::Lambda(id) = typer.program.expr_kind(last) else { return };
    let (ExprKind::Name { path, .. } | ExprKind::Member { path, .. }) = typer.program.expr_kind(callee) else { return };
    let Some(&part) = typer.program.path(path).last() else { return };
    if part.args.is_some() {
        return;
    }
    let called = typer.program.found(callee, &typer.library);
    let of_library = matches!(called, Found::Library(_));
    let sorts = match called {
        Found::Library(LibraryName::Function(k)) => match typer.library.function_name(k) {
            "std::sort" => true,
            "std::find_if" | "std::count_if" | "std::filter" | "std::any_of" => false,
            _ => return,
        },
        _ => {
            let method = match called {
                Found::Functions(list) if list.len() == 1 => list[0],
                _ => {
                    let Some(method) = typer.local_template_method(callee) else { return };
                    method
                }
            };
            let function = typer.program.decl(method);
            let is_only = |&param: &DeclId| {
                let param = typer.program.decl(param);
                param.kind == DeclKind::TypeParameter && !param.flags.has(Flags::PACK)
            };
            let given = args.len() == 1 && function.params.len() == 1 && function.templates.len() == 1;
            let own = typer.program.list::<DeclId>(function.templates).next().filter(is_only);
            let param = typer.program.list::<DeclId>(function.params).next().and_then(|id| typer.program.decl(id).ty);
            let taken = param.zip(own).filter(|_| given);
            if !taken.is_some_and(|(ty, own)| is_named(typer, ty, typer.program.decl(own).name)) {
                return;
            }
            false
        }
    };
    let lambda = *typer.program.decl(id);
    let types: Vec<Option<TypeNodeId>> =
        typer.program.list::<DeclId>(lambda.params).map(|param| typer.program.decl(param).ty).collect();
    let is_tuple = |ty: &Option<TypeNodeId>| ty.is_some_and(|ty| is_written_tuple(typer, ty));
    let result = !of_library && is_tuple(&lambda.ty) && types.iter().all(|ty| ty.is_some_and(|ty| !is_auto(typer, ty)));
    let parameters =
        !types.is_empty() && types.iter().all(is_tuple) && (of_library || has_shown_result(typer, &lambda));
    if lambda.templates.is_empty() && (result || parameters) {
        return typer.refuse(typer.start(last), &WRITTEN_TUPLE, Parts::default());
    }
    let is_generic = types.len() == 2 && types.iter().all(|ty| ty.is_some_and(|ty| is_auto(typer, ty)));
    if sorts && is_generic && lambda.templates.is_empty() {
        if let Some((at, name, called)) = typeless_call(typer, id, &lambda) {
            let parts = Parts { names: [name, called], ..Parts::default() };
            typer.refuse(at, &TYPELESS, parts);
        }
    }
}

/// A template of the script takes such a lambda as long as nothing shows the type of its result.
fn has_shown_result(typer: &Typer, lambda: &Decl) -> bool {
    let mut returns = Vec::new();
    if lambda.ty.is_some_and(|ty| !is_auto(typer, ty)) {
        return true;
    }
    let Some(body) = lambda.body else { return false };
    let whole = lifetime::collect(typer, body, &mut returns);
    if !whole || returns.len() != 1 {
        return !returns.is_empty()
            && returns.iter().all(|&value| matches!(typer.program.expr_kind(value), ExprKind::Literal(_)));
    }
    let value = returns[0];
    match typer.program.expr_kind(value) {
        ExprKind::Literal(_) => true,
        ExprKind::Name { path, .. } => {
            let &[part] = typer.program.path(path) else { return false };
            let Found::Decl(id) = typer.program.found(value, &typer.library) else { return false };
            let captured = typer.program.list(lambda.inits).any(|capture| {
                matches!(typer.program.expr_kind(capture), ExprKind::Capture { name: Some(name), value: None, .. } if name == part.name)
            });
            !path.global && (captured || typer.program.list::<DeclId>(lambda.params).any(|param| param == id))
        }
        ExprKind::Construct { ty, .. } => {
            let TypeNode::Named { path, scope } = typer.program.node(ty) else { return false };
            matches!(typer.program.find_path(path, scope, &typer.library), Found::Library(LibraryName::Type(_)))
        }
        _ => false,
    }
}

fn is_named(typer: &Typer, ty: TypeNodeId, name: Symbol) -> bool {
    let ty = match typer.program.node(ty) {
        TypeNode::Reference(inner, Binding::Rvalue) => inner,
        TypeNode::Reference(inner, _) => {
            let TypeNode::Const(inner) = typer.program.node(inner) else { return false };
            inner
        }
        _ => ty,
    };
    matches!(typer.program.node(ty), TypeNode::Named { path, .. }
        if matches!(typer.program.path(path), [part] if part.name == name && part.args.is_none()))
}

fn is_written_tuple(typer: &Typer, ty: TypeNodeId) -> bool {
    match typer.program.node(ty) {
        TypeNode::Const(inner) | TypeNode::Reference(inner, _) => is_written_tuple(typer, inner),
        TypeNode::Named { path, .. } => {
            let [space, part] = typer.program.path(path) else { return false };
            space.name == Symbol::STD
                && part.args.is_some_and(|args| !args.is_empty())
                && typer.program.tokens.names.text(part.name) == "tuple"
        }
        _ => false,
    }
}

const NEED_ALL: &[&str] = &["max", "min"];
const NEED_ANY: &[&str] = &["get", "make_pair", "tie", "move", "swap", "format"];

fn typeless_call(typer: &Typer, id: DeclId, lambda: &Decl) -> Option<(u32, Symbol, Symbol)> {
    let body = typer.program.stmts[lambda.body?.0 as usize].1;
    let params: Vec<DeclId> = typer.program.list(lambda.params).collect();
    let mut exprs: Vec<ExprId> = typer.expr_ids_within(body).collect();
    exprs.sort_unstable_by_key(|id| id.0);
    exprs.into_iter().find_map(|call| {
        let ExprKind::Call { callee, args } = typer.program.expr_kind(call) else { return None };
        let ExprKind::Name { path, scope } = typer.program.expr_kind(callee) else { return None };
        let &[space, part] = typer.program.path(path) else { return None };
        if space.name != Symbol::STD || space.args.is_some() {
            return None;
        }
        let inner =
            scopes_around(typer, scope).find(|&scope| typer.program.scope_of(scope).kind == ScopeKind::Function);
        if inner.and_then(|scope| typer.program.scope_of(scope).owner) != Some(id) {
            return None;
        }
        let name = typer.program.tokens.names.text(part.name);
        let explicit = part.args.is_some();
        let args: Vec<ExprId> = typer.program.list(args).collect();
        let lost: Vec<Option<Symbol>> = args.iter().map(|&arg| lost_part(typer, arg, &params)).collect();
        let is_lost = if NEED_ALL.contains(&name) {
            !explicit && lost.len() == 2 && lost.iter().all(Option::is_some)
        } else {
            NEED_ANY.contains(&name) && explicit == (name == "get")
        };
        let found = lost.into_iter().flatten().next().filter(|_| is_lost)?;
        Some((typer.start(call), found, part.name))
    })
}

fn lost_part(typer: &Typer, arg: ExprId, params: &[DeclId]) -> Option<Symbol> {
    match typer.program.expr_kind(arg) {
        ExprKind::Name { .. } => match typer.program.found(arg, &typer.library) {
            Found::Decl(id) if params.contains(&id) => Some(typer.program.decl(id).name),
            _ => None,
        },
        ExprKind::Member { base, arrow: false, .. } => {
            let ExprKind::Name { .. } = typer.program.expr_kind(base) else { return None };
            lost_part(typer, base, params)
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            let ExprKind::Member { .. } = typer.program.expr_kind(callee) else { return None };
            lost_part(typer, callee, params)
        }
        _ => None,
    }
}

fn called_method(typer: &mut Typer, callee: ExprId, name: Symbol) -> Option<(DeclId, DeclId)> {
    let ExprKind::Member { base, arrow, .. } = typer.program.expr_kind(callee) else {
        let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return None };
        let [method] = list[..] else { return None };
        let class = typer.program.scope_of(typer.program.decl(method).scope).owner?;
        return typer.is_plain_class(class).then_some((class, method));
    };
    let object = typer.quiet(base).ty;
    let mut object = typer.types.referred(object).0;
    if arrow {
        let TyKind::Pointer(to) = typer.types.kind(object.id) else { return None };
        object = to;
    }
    let class = typer.plain_class(object).filter(|&class| typer.is_plain_class(class))?;
    let found = |class: DeclId| match typer.members_named(class, name)[..] {
        [method] => Some((class, method)),
        _ => None,
    };
    if !typer.members_named(class, name).is_empty() {
        return found(class);
    }
    let [base] = typer.program.bases_of(class) else { return None };
    let TypeNode::Named { path, scope } = typer.program.node(base.ty) else { return None };
    match typer.program.find_path(path, scope, &typer.library) {
        Found::Decl(base) if typer.is_plain_class(base) => found(base),
        _ => None,
    }
}

fn is_auto(typer: &Typer, ty: TypeNodeId) -> bool {
    match typer.program.node(ty) {
        TypeNode::Auto => true,
        TypeNode::Const(inner) | TypeNode::Reference(inner, _) => is_auto(typer, inner),
        _ => false,
    }
}

fn scopes_around(typer: &Typer, scope: ScopeId) -> impl Iterator<Item = ScopeId> + '_ {
    std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent)
}

fn calls_its_parameter(typer: &Typer, method: DeclId, k: usize) -> bool {
    let method = typer.program.decl(method);
    let Some(body) = method.body.filter(|_| method.kind == DeclKind::Function) else { return false };
    let Some(param) = typer.program.list::<DeclId>(method.params).nth(k) else { return false };
    let mut ty = typer.program.decl(param).ty;
    while let Some(TypeNode::Const(inner) | TypeNode::Reference(inner, _)) = ty.map(|ty| typer.program.node(ty)) {
        ty = Some(inner);
    }
    let Some(TypeNode::Named { path, .. }) = ty.map(|ty| typer.program.node(ty)) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    let mut own = typer.program.list::<DeclId>(method.templates).map(|id| typer.program.decl(id));
    let is_deduced = own.any(|own| own.kind == DeclKind::TypeParameter && own.name == part.name);
    let body = typer.program.stmts[body.0 as usize].1;
    is_deduced
        && typer.exprs_within(body).any(|(kind, _)| match kind {
            ExprKind::Call { callee, .. } => {
                matches!(typer.program.expr_kind(callee), ExprKind::Name { .. })
                    && typer.program.found(callee, &typer.library) == Found::Decl(param)
            }
            _ => false,
        })
}

/// Seen for names the lambda itself uses, not one inside of it, and for fields that are numbers.
fn lost_name(typer: &mut Typer, lambda: &Decl) -> Option<Symbol> {
    let body = typer.program.stmts[lambda.body?.0 as usize].1;
    let mut all = false;
    let mut named = Vec::new();
    for capture in typer.program.list::<ExprId>(lambda.inits) {
        match typer.program.expr_kind(capture) {
            ExprKind::Capture { name: None, value: None, .. } => all = true,
            ExprKind::Capture { name: Some(name), value: None, .. } => named.push(name),
            _ => return None,
        }
    }
    let used = |(kind, _): (ExprKind, Span)| match kind {
        ExprKind::Name { path, scope } => {
            let &[part] = typer.program.path(path) else { return None };
            let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) else { return None };
            Some((id, part, scope))
        }
        _ => None,
    };
    let used: Vec<(DeclId, Part, ScopeId)> = typer.exprs_within(body).filter_map(used).collect();
    for (id, part, scope) in used {
        let decl = *typer.program.decl(id);
        let is_captured = match decl.kind {
            DeclKind::Variable | DeclKind::Parameter => all || named.contains(&decl.name),
            DeclKind::Field => all || named.contains(&Symbol::THIS),
            _ => false,
        };
        let is_direct = functions_between(typer, scope, decl.scope) == if decl.kind == DeclKind::Field { 2 } else { 1 };
        let is_field = decl.kind == DeclKind::Field;
        let is_own = lambda.at <= decl.at && decl.at < body.end;
        let ty = typer.declared(id);
        let is_asked = !is_field || matches!(typer.types.kind(ty.id), TyKind::Number(_));
        let is_kept = is_field && decl.flags.has(Flags::STATIC)
            || matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        if !is_own
            && is_captured
            && is_direct
            && is_asked
            && !is_kept
            && !lifetime::is_unevaluated(typer, body.start, part.at)
        {
            return Some(decl.name);
        }
    }
    None
}

fn has_no_object(typer: &Typer, from: ScopeId) -> bool {
    let mut next = Some(from);
    while let Some(scope) = next {
        let here = typer.program.scope_of(scope);
        next = here.parent;
        let owner = here.owner.map(|id| typer.program.decl(id));
        match (here.kind, owner) {
            (ScopeKind::Class, _) => return false,
            (ScopeKind::Function, Some(function)) if function.kind == DeclKind::Lambda => {}
            (ScopeKind::Function, Some(function)) => {
                let free =
                    matches!(typer.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace);
                let is_plain = function.kind == DeclKind::Function && !typer.is_qualified(function);
                return is_plain && (free || function.flags.has(Flags::STATIC));
            }
            _ => {}
        }
    }
    false
}

fn functions_between(typer: &Typer, from: ScopeId, to: ScopeId) -> usize {
    let mut count = 0;
    let mut next = Some(from);
    while let Some(scope) = next.filter(|&scope| scope != to) {
        let here = typer.program.scope_of(scope);
        count += usize::from(here.kind == ScopeKind::Function);
        next = here.parent;
    }
    count
}

pub(super) fn check(typer: &mut Typer) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.kind != DeclKind::Lambda || decl.live != Live::Always {
            continue;
        }
        let captures: Vec<ExprId> = typer.program.list(decl.inits).collect();
        let mut own: Vec<Symbol> = Vec::new();
        let mut all_by_copy = None;
        for (k, &capture) in captures.iter().enumerate() {
            let ExprKind::Capture { name, by_reference, value } = typer.program.expr_kind(capture) else { break };
            let at = typer.start(capture);
            let Some(name) = name else {
                if k > 0 {
                    typer.refuse_name(at, &ALL_LATER, Symbol::NONE);
                    break;
                }
                all_by_copy = Some(!by_reference);
                continue;
            };
            if name == Symbol::THIS {
                if value.is_none() && has_no_object(typer, decl.scope) {
                    typer.refuse_name(at, &NO_OBJECT, name);
                    break;
                }
                continue;
            }
            if own.contains(&name) && value.is_none() {
                typer.refuse_name(at, &TWICE, name);
                break;
            }
            if all_by_copy == Some(!by_reference) && value.is_none() {
                typer.refuse_name(at, if by_reference { &REPEATS_REFERENCE } else { &REPEATS }, name);
                break;
            }
            if value.is_none() {
                if let Found::Decl(id) = typer.program.find(&[name], false, decl.scope, at, &typer.library) {
                    let captured = typer.program.decl(id);
                    let kind = typer.program.scope_of(captured.scope).kind;
                    let of_block = kind == ScopeKind::Block && captured.flags.has(Flags::STATIC);
                    let global = by_reference && kind == ScopeKind::File && captured.kind == DeclKind::Variable;
                    if of_block || global {
                        typer.refuse_name(at, &STATIC_CAPTURED, name);
                        break;
                    }
                }
            }
            let literal = value.is_some_and(|value| match typer.program.expr_kind(value) {
                ExprKind::Literal(_) | ExprKind::Construct { .. } => true,
                ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash, .. } => {
                    let ty = typer.quiet(value).ty;
                    matches!(typer.types.kind(ty.id), TyKind::Number(_))
                }
                ExprKind::Unary { postfix: true, value, .. } => {
                    let ty = typer.quiet(value).ty;
                    matches!(typer.types.kind(ty.id), TyKind::Number(_))
                }
                ExprKind::Binary { op: Op::Comma, left, right } => {
                    let left = typer.quiet(left);
                    let right = typer.quiet(right);
                    right.place == Place::Temporary
                        && matches!(typer.types.kind(left.ty.id), TyKind::Number(_))
                        && matches!(typer.types.kind(right.ty.id), TyKind::Number(_))
                }
                ExprKind::Call { .. } => {
                    let value = typer.quiet(value);
                    value.place == Place::Temporary && matches!(typer.types.kind(value.ty.id), TyKind::Number(_))
                }
                _ => false,
            });
            if by_reference && literal && !typer.reported_in(at, typer.program.expr_span(capture).end) {
                typer.refuse_name(at, &VALUE_BY_REFERENCE, name);
                break;
            }
            if value.is_none() {
                own.push(name);
            }
        }
        for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
            let param = typer.program.decl(param);
            if own.contains(&param.name) {
                typer.refuse_name(param.at, &PARAMETER, param.name);
                break;
            }
        }
    }
}

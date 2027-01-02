use super::{kinds, lifetime, DECLARATION};
use crate::base::{HashMap, HashSet};
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{
    Constant, ExprId, ExprKind, List, Literal, Part, Span, StmtId, StmtKind, TypeNode, TypeNodeId,
};
use crate::model::typer::{Place, Typer};
use crate::model::types::{ArgsId, Binding, Number, TyKind};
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
    let calls = named_calls(typer);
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

fn named_calls(typer: &Typer) -> &HashMap<Symbol, Vec<ExprId>> {
    typer.calls.get_or_init(|| {
        let mut calls: HashMap<Symbol, Vec<ExprId>> = HashMap::default();
        for (k, &(kind, _)) in typer.program.exprs.iter().enumerate() {
            let ExprKind::Call { callee, .. } = kind else { continue };
            let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { continue };
            if let &[part] = typer.program.path(path) {
                calls.entry(part.name).or_default().push(ExprId(k as u32));
            }
        }
        calls
    })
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

impl Typer {
    fn algorithm_body(&self, id: DeclId, name: &str) -> Option<(List, Vec<DeclId>, ExprId)> {
        let p = &self.program;
        let lambda = p.decl(id);
        let arity = if name == "std::count_if" { 1 } else { 2 };
        if lambda.live != Live::WhenInstantiated
            || !lambda.templates.is_empty()
            || !lambda.inits.is_empty()
            || lambda.constraint.is_some()
            || lambda.flags.has(Flags::VARIADIC)
            || p.node(lambda.ty?) != TypeNode::Auto
            || !p.tokens.is(p.tokens.at_offset(lambda.at), Op::OpenBracket)
            || lambda.params.len() != arity
            || p.scope_of(lambda.inner?).unsure
        {
            return None;
        }
        let StmtKind::Block(body) = p.stmt_kind(lambda.body?) else { return None };
        let params: Vec<DeclId> = p.list(lambda.params).collect();
        for &param in &params {
            let decl = p.decl(param);
            if decl.flags.has(Flags::PACK) || decl.init != Init::None || decl.name == Symbol::NONE {
                return None;
            }
            match p.node(decl.ty?) {
                TypeNode::Auto => {}
                TypeNode::Reference(inner, Binding::Lvalue) if name == "std::sort" && body.len() == 1 => {
                    let TypeNode::Const(ty) = p.node(inner) else { return None };
                    if p.node(ty) != TypeNode::Auto {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        if !(1..=3).contains(&body.len()) {
            return None;
        }
        let StmtKind::Return(Some(result)) = p.stmt_kind(p.list(body).last()?) else { return None };
        Some((body, params, result))
    }

    pub(in crate::model) fn algorithm_operand(&mut self, id: DeclId, name: &str) -> Option<ExprId> {
        let (body, params, result) = self.algorithm_body(id, name)?;
        let p = &self.program;
        let parameter = |expr| matches!(p.found(expr, &self.library), Found::Decl(id) if params.contains(&id));
        let value = match (name, body.len(), p.expr_kind(result)) {
            ("std::sort", 1, ExprKind::Binary { op: Op::Less, left, right }) if parameter(right) => left,
            ("std::count_if", 1, ExprKind::Binary { op: Op::Equal, left, right }) if parameter(left) => right,
            ("std::accumulate", 1, ExprKind::Name { .. }) => result,
            ("std::sort", 1, ExprKind::Binary { op: Op::Less, left, right }) => {
                self.check_projection(&params, left, right);
                return None;
            }
            ("std::sort", 1..=3, ExprKind::Binary { op: Op::Equal, left, right }) => {
                let names = self.copied_max(body, &params, left, right)?;
                self.refuse(self.start(left), &TYPELESS, Parts { names, ..Parts::default() });
                return None;
            }
            _ => return None,
        };
        let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
        let [part] = p.path(path) else { return None };
        (!path.global
            && part.args.is_none()
            && part.name != Symbol::NULL
            && p.found(value, &self.library) == Found::Nothing
            && self.decls_named(part.name).next().is_none()
            && !self.library.is_known_somewhere(p.tokens.names.text(part.name)))
        .then_some(value)
    }

    fn isolated_comparison(&self, id: DeclId, arg: ExprId) -> Option<()> {
        let p = &self.program;
        let Found::Decl(var) = p.found(arg, &self.library) else { return None };
        let decl = p.decl(var);
        let Init::Value(init) = decl.init else { return None };
        if !refers_to(self, arg, var)
            || decl.kind != DeclKind::Variable
            || decl.scope != p.decl(id).scope
            || decl.flags != Flags::default()
            || decl.live != Live::Always
            || p.node(decl.ty?) != TypeNode::Auto
            || p.expr_kind(init) != ExprKind::Lambda(id)
        {
            return None;
        }
        match self.name_count(decl.name) {
            2 => Some(()),
            3 => {
                let [call] = named_calls(self).get(&decl.name)?[..] else { return None };
                let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
                (refers_to(self, callee, var)
                    && args.len() == 2
                    && p.list(args)
                        .all(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(Number::Float64, _)))))
                .then_some(())
            }
            _ => None,
        }
    }

    pub(in crate::model) fn sorted_input(&mut self, id: DeclId, arg: ExprId, integer: bool) -> Option<u32> {
        let p = &self.program;
        let (body, params, result) = self.algorithm_body(id, "std::sort")?;
        let inline = p.expr_kind(arg) == ExprKind::Lambda(id);
        for &param in &params {
            let mut node = p.decl(param).ty?;
            if let TypeNode::Reference(inner, Binding::Lvalue) = p.node(node) {
                let TypeNode::Const(ty) = p.node(inner) else { return None };
                node = ty;
                if integer {
                    return None;
                }
            } else if !integer && body.len() == 1 {
                return None;
            }
            if p.constrained.contains_key(&node) {
                return None;
            }
        }
        let parameter = |e| {
            let Found::Decl(id) = p.found(e, &self.library) else { return None };
            (params.contains(&id) && refers_to(self, e, id)).then_some(id)
        };
        let standard = |e, target: &str| {
            let ExprKind::Call { callee, args } = p.expr_kind(e) else { return None };
            let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
            let [space, part] = p.path(path) else { return None };
            let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
            (!path.global
                && space.name == Symbol::STD
                && space.args.is_none()
                && part.args.is_none()
                && !scopes_around(self, scope).any(|scope| p.scope_of(scope).named(Symbol::STD).next().is_some())
                && self.library.function_name(k) == target)
                .then_some((part.name, args))
        };
        let (site, source, called) = match (inline, integer, body.len(), p.expr_kind(result)) {
            (_, true, 1, ExprKind::Binary { op: Op::Equal, left, right }) => {
                let (name, args) = standard(left, "std::max")?;
                if args.len() != 2 {
                    return None;
                }
                let mut inputs = p.list(args);
                let a = inputs.next()?;
                let b = inputs.next()?;
                let source = if inline {
                    let projected = |e| {
                        let (_, args) = standard(e, "abs")?;
                        if args.len() != 1 {
                            return None;
                        }
                        parameter(p.list(args).next()?)
                    };
                    if !matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Int32, _))) {
                        return None;
                    }
                    projected(b)?;
                    projected(a)?
                } else {
                    self.isolated_comparison(id, arg)?;
                    parameter(right)?;
                    parameter(b)?;
                    parameter(a)?
                };
                (if inline { left } else { arg }, source, name)
            }
            (true, false, 1, ExprKind::Binary { op: Op::Equal, left, right }) => {
                let (name, args) = standard(left, "std::find")?;
                let endpoint = |e, expected| {
                    let ExprKind::Call { callee, args } = p.expr_kind(e) else { return None };
                    let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
                    let [part] = p.path(path) else { return None };
                    (part.name == expected && part.args.is_none() && args.is_empty()).then_some(parameter(base)?)
                };
                let mut inputs = p.list(args);
                let source = endpoint(inputs.next()?, Symbol::BEGIN)?;
                if args.len() != 3
                    || endpoint(inputs.next()?, Symbol::END)? != source
                    || endpoint(right, Symbol::END)? != source
                    || !matches!(p.expr_kind(inputs.next()?), ExprKind::Literal(Literal::Number(Number::Char, _)))
                {
                    return None;
                }
                (left, source, name)
            }
            (true, false, 3, ExprKind::Binary { op: Op::Less, left, right }) => {
                let mut statements = p.list(body);
                let mut local = || {
                    let StmtKind::Local(locals) = p.stmt_kind(statements.next()?) else { return None };
                    auto_copy(self, locals)
                };
                let (copy, original) = local()?;
                let (moved, call) = local()?;
                let (name, args) = standard(call, "std::move")?;
                if args.len() != 1 || !refers_to(self, p.list(args).next()?, copy) || !refers_to(self, left, moved) {
                    return None;
                }
                parameter(right)?;
                (call, parameter(original)?, name)
            }
            _ => return None,
        };
        let parts = Parts { names: [p.decl(source).name, called], ..Parts::default() };
        let at = self.start(site);
        self.refuse(at, &TYPELESS, parts);
        Some(at)
    }

    fn copied_max(&mut self, body: List, params: &[DeclId], left: ExprId, right: ExprId) -> Option<[Symbol; 2]> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(left) else { return None };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
        let &[space, part] = p.path(path) else { return None };
        let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
        if path.global
            || space.name != Symbol::STD
            || space.args.is_some()
            || part.args.is_some()
            || args.len() != 2
            || self.library.function_name(k) != "std::max"
            || !self.library.functions(k, &mut self.types).complete
        {
            return None;
        }
        if body.len() == 1 {
            let sum = |arg| {
                let ExprKind::Binary { op: Op::Plus, left, right } = p.expr_kind(arg) else { return None };
                if !matches!(p.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Int32, _))) {
                    return None;
                }
                let Found::Decl(id) = p.found(left, &self.library) else { return None };
                params.contains(&id).then_some(p.decl(id).name)
            };
            let mut inputs = p.list(args);
            let first = sum(inputs.next()?)?;
            sum(inputs.next()?)?;
            let Found::Decl(id) = p.found(right, &self.library) else { return None };
            return params.contains(&id).then_some([first, part.name]);
        }
        let mut copies = Vec::new();
        for stmt in p.list(body).take(body.len() - 1) {
            let StmtKind::Local(locals) = p.stmt_kind(stmt) else { return None };
            let local = p.list(locals).next()?;
            let decl = p.decl(local);
            let Init::Value(source) = decl.init else { return None };
            if locals.len() != 1
                || decl.kind != DeclKind::Variable
                || decl.flags.has(Flags::STATIC)
                || p.node(decl.ty?) != TypeNode::Auto
                || !matches!(p.expr_kind(source), ExprKind::Name { .. })
            {
                return None;
            }
            copies.push((local, lost_part(self, source, params)?));
        }
        let origin = |arg| {
            let Found::Decl(id) = p.found(arg, &self.library) else { return None };
            copies.iter().find(|&&(local, _)| local == id).map(|&(_, name)| name)
        };
        let mut inputs = p.list(args);
        let first = origin(inputs.next()?)?;
        origin(inputs.next()?)?;
        origin(right)?;
        Some([first, part.name])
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

pub(super) fn transfers(typer: &mut Typer) {
    if typer.program.extent != Extent::Whole
        || !typer.program.stuck.is_empty()
        || !typer.program.unread.is_empty()
        || !typer.program.decls.iter().any(|decl| decl.kind == DeclKind::Lambda && decl.live == Live::WhenInstantiated)
        || !typer.is_whole()
        || !typer.program.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| typer.program.decl(id).body.is_some())
    {
        return;
    }
    for id in typer.all_decls() {
        let caller = typer.program.decl(id);
        if caller.kind != DeclKind::Function
            || caller.scope != Program::FILE
            || caller.live != Live::Always
            || !caller.templates.is_empty()
            || caller.arguments.is_some()
            || typer.is_qualified(caller)
            || !typer.bodies.contains_key(&id)
        {
            continue;
        }
        let Some(body) = caller.body else { continue };
        let StmtKind::Block(list) = typer.program.stmt_kind(body) else { continue };
        let mut previous = None;
        for k in list.start..list.end {
            match typer.program.stmt_kind(StmtId(typer.program.lists[k as usize])) {
                StmtKind::Local(locals) => previous = Some(locals),
                StmtKind::Expr(call) => {
                    if let Some((at, name)) = transferred_name(typer, call, previous.filter(|_| k + 1 == list.end)) {
                        typer.refuse_name(at, &LOST, name);
                    }
                    break;
                }
                _ => break,
            }
        }
    }
}

fn auto_copy(typer: &Typer, locals: List) -> Option<(DeclId, ExprId)> {
    let id = typer.program.list(locals).next()?;
    let local = typer.program.decl(id);
    let Init::Value(value) = local.init else { return None };
    (locals.len() == 1
        && local.kind == DeclKind::Variable
        && typer.program.node(local.ty?) == TypeNode::Auto
        && !local.flags.has(Flags::STATIC)
        && !typer.inactive_locals.contains(&id))
    .then_some((id, value))
}

fn refers_to(typer: &Typer, expr: ExprId, id: DeclId) -> bool {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return false };
    !path.global
        && matches!(typer.program.path(path), [part] if part.args.is_none())
        && typer.program.found(expr, &typer.library) == Found::Decl(id)
}

fn transferred_name(typer: &mut Typer, expr: ExprId, previous: Option<List>) -> Option<(u32, Symbol)> {
    let (method, closure, bound) = typer.callback_instance(expr)?;
    let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) else { return None };
    let arg = typer.program.list(args).next()?;
    let stored = typer.program.expr_kind(arg) != ExprKind::Lambda(closure);
    if stored {
        let (local, value) = auto_copy(typer, previous?)?;
        if !refers_to(typer, arg, local) || typer.program.expr_kind(value) != ExprKind::Lambda(closure) {
            return None;
        }
    }
    let function = typer.program.decl(method);
    let class = typer.program.scope_of(function.scope).owner?;
    let owner = typer.program.decl(class);
    let lambda = *typer.program.decl(closure);
    let block = typer.program.scope_of(lambda.scope);
    if !typer.is_plain_class(class)
        || owner.scope != Program::FILE
        || function.access != Access::Public
        || !typer.program.bases_of(class).is_empty()
        || block.kind != ScopeKind::Block
        || block.unsure
        || !block.opened.is_empty()
        || scopes_around(typer, lambda.scope).any(|scope| typer.program.scope_of(scope).owner == Some(class))
    {
        return None;
    }
    let qualified = match typer.program.expr_kind(callee) {
        ExprKind::Name { path, .. } => {
            let [first, last] = typer.program.path(path) else { return None };
            if stored
                || first.name != owner.name
                || first.args.is_some()
                || last.args.is_some()
                || !function.flags.has(Flags::STATIC)
            {
                return None;
            }
            true
        }
        ExprKind::Member { arrow: false, .. } if typer.local_template_method(callee) == Some(method) => false,
        _ => return None,
    };
    let name = captured_update(typer, &lambda)?;
    let number = callback_input(typer, method, bound, stored || qualified)?;
    typer.invoked_with_number(closure, number).then_some((typer.start(arg), name))
}

fn captured_update(typer: &mut Typer, lambda: &Decl) -> Option<Symbol> {
    let param = typer.program.list::<DeclId>(lambda.params).next()?;
    let input = typer.program.decl(param);
    let capture = typer.program.list(lambda.inits).next()?;
    let ExprKind::Capture { name: None, by_reference: true, value: None } = typer.program.expr_kind(capture) else {
        return None;
    };
    if lambda.live != Live::WhenInstantiated
        || lambda.inits.len() != 1
        || !lambda.templates.is_empty()
        || lambda.params.len() != 1
        || lambda.constraint.is_some()
        || lambda.flags.has(Flags::VARIADIC)
        || typer.program.node(lambda.ty?) != TypeNode::Auto
        || typer.program.node(input.ty?) != TypeNode::Auto
        || input.init != Init::None
        || input.flags.has(Flags::PACK)
    {
        return None;
    }
    let StmtKind::Block(body) = typer.program.stmt_kind(lambda.body?) else { return None };
    let stmt = typer.program.list(body).next()?;
    let StmtKind::Expr(update) = typer.program.stmt_kind(stmt) else { return None };
    let ExprKind::Assign { op: Op::PlusAssign, target, value } = typer.program.expr_kind(update) else { return None };
    let Found::Decl(local) = typer.program.found(target, &typer.library) else { return None };
    let decl = typer.program.decl(local);
    if body.len() != 1
        || !refers_to(typer, value, param)
        || !refers_to(typer, target, local)
        || decl.kind != DeclKind::Variable
        || decl.scope != lambda.scope
        || decl.live != Live::Always
        || decl.flags.has(Flags::STATIC)
        || typer.inactive_locals.contains(&local)
    {
        return None;
    }
    let ty = typer.declared(local);
    if ty.constant || !matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
        return None;
    }
    lost_name(typer, lambda)
}

fn callback_input(typer: &mut Typer, method: DeclId, bound: ArgsId, direct: bool) -> Option<Number> {
    let (param, body) = callback_body(typer, method)?;
    let first = typer.program.stmt_kind(typer.program.list(body).next()?);
    let (call, invoked) = match first {
        StmtKind::Local(locals) if body.len() == 2 && !direct => {
            let (copy, source) = auto_copy(typer, locals)?;
            let StmtKind::Expr(call) = typer.program.stmt_kind(typer.program.list(body).nth(1)?) else { return None };
            if !refers_to(typer, source, param) {
                return None;
            }
            (call, copy)
        }
        StmtKind::Expr(call) if body.len() == 1 && direct => (call, param),
        StmtKind::Expr(call) if body.len() == 1 => forwarded_call(typer, method, param, bound, call)?,
        _ => return None,
    };
    let ExprKind::Call { callee, args } = typer.program.expr_kind(call) else { return None };
    let input = typer.program.list(args).next()?;
    let ExprKind::Literal(Literal::Number(number, Some(Constant::Int(_)))) = typer.program.expr_kind(input) else {
        return None;
    };
    (args.len() == 1 && refers_to(typer, callee, invoked)).then_some(number)
}

fn callback_body(typer: &Typer, method: DeclId) -> Option<(DeclId, List)> {
    let decl = typer.program.decl(method);
    let template = typer.program.list::<DeclId>(decl.templates).next()?;
    let own = typer.program.decl(template);
    let id = typer.program.list(decl.params).next()?;
    let param = typer.program.decl(id);
    let TypeNode::Named { path, .. } = typer.program.node(param.ty?) else { return None };
    let StmtKind::Block(body) = typer.program.stmt_kind(decl.body?) else { return None };
    (decl.kind == DeclKind::Function
        && decl.live == Live::WhenInstantiated
        && decl.templates.len() == 1
        && decl.params.len() == 1
        && decl.constraint.is_none()
        && !decl.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
        && typer.program.scope_of(decl.scope).named(decl.name).eq([method])
        && own.kind == DeclKind::TypeParameter
        && own.init == Init::None
        && !own.flags.has(Flags::PACK)
        && param.init == Init::None
        && !param.flags.has(Flags::PACK)
        && !path.global
        && matches!(typer.program.path(path), [part] if part.name == own.name && part.args.is_none()))
    .then_some((id, body))
}

fn forwarded_call(
    typer: &mut Typer,
    method: DeclId,
    param: DeclId,
    bound: ArgsId,
    call: ExprId,
) -> Option<(ExprId, DeclId)> {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(call) else { return None };
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return None };
    let [part] = typer.program.path(path) else { return None };
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return None };
    let [helper] = list[..] else { return None };
    if args.len() != 1
        || !refers_to(typer, typer.program.list(args).next()?, param)
        || part.args.is_some()
        || path.global
        || helper == method
        || typer.program.decl(helper).scope != typer.program.decl(method).scope
        || !typer.callback_demanded(helper, bound)
    {
        return None;
    }
    let (id, body) = callback_body(typer, helper)?;
    let StmtKind::Expr(expr) = typer.program.stmt_kind(typer.program.list(body).next()?) else { return None };
    (body.len() == 1).then_some((expr, id))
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

fn mark_capture(typer: &mut Typer, lambda: &Decl, before: usize, at: u32, name: Symbol, global: bool) {
    let Some(owner) = typer.field_closure(lambda.scope) else { return };
    let Found::Decl(id) = typer.program.find(&[name], false, lambda.scope, lambda.at, &typer.library) else { return };
    let source = typer.program.decl(id);
    if source.kind == DeclKind::Variable
        && source.scope == if global { Program::FILE } else { lambda.scope }
        && source.live == Live::Always
        && source.at < lambda.at
        && lambda.templates.is_empty()
        && !lambda.flags.has(Flags::VARIADIC)
        && lambda.constraint.is_none()
    {
        typer.mark_body(before, Some(owner), at);
    }
}

fn capture_sites(typer: &Typer) -> HashSet<DeclId> {
    let p = &typer.program;
    let mut sites = HashSet::default();
    if p.extent != Extent::Whole || !p.stuck.is_empty() || !p.unread.is_empty() || !typer.is_whole() {
        return sites;
    }
    let file = p.scope_of(Program::FILE);
    for id in file.decls() {
        let function = p.decl(id);
        if function.kind == DeclKind::Variable && function.live == Live::Always {
            let Init::Value(expr) = function.init else { continue };
            let ExprKind::Lambda(lambda) = p.expr_kind(expr) else { continue };
            if function.ty.is_some_and(|node| p.node(node) == TypeNode::Auto)
                && function.flags == Flags::default()
                && !typer.is_qualified(function)
                && function.templates.is_empty()
                && p.decl(lambda).scope == Program::FILE
                && p.decl(lambda).live == Live::Always
            {
                sites.insert(lambda);
            }
            continue;
        }
        if function.kind != DeclKind::Function
            || function.live != Live::WhenInstantiated
            || function.templates.is_empty()
            || function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::VARIADIC))
            || !typer.checks_definition(id)
            || !file.named(function.name).eq([id])
            || p.list(function.templates).any(|param| {
                let param = p.decl(param);
                param.kind != DeclKind::TypeParameter || param.flags.has(Flags::PACK) || param.constraint.is_some()
            })
        {
            continue;
        }
        let Some(StmtKind::Block(body)) = function.body.map(|body| p.stmt_kind(body)) else { continue };
        for stmt in p.list(body) {
            let StmtKind::Local(locals) = p.stmt_kind(stmt) else { break };
            let Some(local) = p.list(locals).next().filter(|_| locals.len() == 1) else { break };
            let decl = p.decl(local);
            let Init::Value(value) = decl.init else { continue };
            let ExprKind::Lambda(lambda) = p.expr_kind(value) else { continue };
            let closure = p.decl(lambda);
            if decl.kind == DeclKind::Variable
                && decl.flags == Flags::default()
                && decl.ty.is_some_and(|node| p.node(node) == TypeNode::Auto)
                && decl.scope == closure.scope
                && closure.templates.is_empty()
                && closure.constraint.is_none()
                && !closure.flags.has(Flags::VARIADIC)
                && typer.clear_lookup(decl.scope)
                && p.list(closure.params).all(|param| {
                    let param = p.decl(param);
                    param.init == Init::None && param.ty.is_some_and(|ty| super::method::number(p, ty).is_some())
                })
                && p.list(closure.inits).all(|capture| match p.expr_kind(capture) {
                    ExprKind::Capture { name: None, value: None, .. } => true,
                    ExprKind::Capture { name: Some(name), value: None, .. } => {
                        let Found::Decl(id) = p.find(&[name], false, decl.scope, decl.at, &typer.library) else {
                            return false;
                        };
                        let source = p.decl(id);
                        source.kind == DeclKind::Variable
                            && (source.scope == decl.scope || source.scope == Program::FILE)
                            && source.at < decl.at
                            && source.ty.is_some_and(|ty| super::method::number(p, ty).is_some())
                    }
                    ExprKind::Capture { value: Some(expr), .. } => {
                        matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(..)))
                    }
                    _ => false,
                })
            {
                sites.insert(lambda);
            }
        }
    }
    sites
}

pub(super) fn check(typer: &mut Typer) {
    let mut sites = None;
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.kind != DeclKind::Lambda
            || decl.inits.is_empty()
            || decl.live != Live::Always
                && (decl.live != Live::WhenInstantiated
                    || !sites.get_or_insert_with(|| capture_sites(typer)).contains(&id))
        {
            continue;
        }
        let first = typer.reports.len();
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
                let global = decl.scope == Program::FILE
                    && sites.get_or_insert_with(|| capture_sites(typer)).contains(&id)
                    && typer.program.tokens.name(typer.token_of(&decl) + 1) == Some(Symbol::THIS);
                if value.is_none() && (global || has_no_object(typer, decl.scope)) {
                    typer.refuse_name(at, &NO_OBJECT, name);
                    break;
                }
                continue;
            }
            if own.contains(&name) && value.is_none() {
                let before = typer.reports.len();
                typer.refuse_name(at, &TWICE, name);
                mark_capture(typer, &decl, before, at, name, false);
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
                    let global = kind == ScopeKind::File
                        && captured.kind == DeclKind::Variable
                        && (by_reference
                            || captured.at < at
                                && captured.live == Live::Always
                                && typer.program.extent == Extent::Whole
                                && functions_between(typer, decl.scope, captured.scope) == 1
                                && typer.decls_named(name).take(2).count() == 1
                                && captured.ty.is_some_and(|node| {
                                    let TypeNode::Named { path, .. } = typer.program.node(node) else { return false };
                                    let &[part] = typer.program.path(path) else { return false };
                                    let text = typer.program.tokens.names.text(part.name);
                                    crate::model::types::Number::named(text).is_some()
                                }));
                    if of_block || global {
                        let before = typer.reports.len();
                        typer.refuse_name(at, &STATIC_CAPTURED, name);
                        if global {
                            mark_capture(typer, &decl, before, at, name, true);
                        }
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
                ExprKind::Conditional { .. } if by_reference => super::operators::key_alternatives(typer, value),
                ExprKind::Unary { op: Op::Minus, value: operand, postfix: false } if by_reference => {
                    let result = typer.quiet(value);
                    let input = typer.quiet(operand);
                    typer.program.extent == Extent::Whole
                        && typer.program.unread.is_empty()
                        && result.place == Place::Temporary
                        && matches!(typer.types.kind(input.ty.id), TyKind::Number(_))
                        && matches!(typer.types.kind(result.ty.id), TyKind::Number(_))
                        && matches!(typer.program.found(operand, &typer.library), Found::Decl(id)
                            if typer.program.decl(id).kind == DeclKind::Variable
                            && typer.program.decl(id).scope == Program::FILE
                            && typer.program.decl(id).at < at)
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
                let before = typer.reports.len();
                typer.refuse_name(at, &VALUE_BY_REFERENCE, name);
                if value.is_some_and(|expr| {
                    matches!(
                        typer.program.expr_kind(expr),
                        ExprKind::Conditional { .. } | ExprKind::Unary { op: Op::Minus, postfix: false, .. }
                    )
                }) {
                    typer.mark_statement(before, decl.at);
                }
                break;
            }
            if value.is_none() {
                own.push(name);
            }
        }
        for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
            let param = typer.program.decl(param);
            if own.contains(&param.name) {
                let (at, name) = (param.at, param.name);
                let before = typer.reports.len();
                typer.refuse_name(at, &PARAMETER, name);
                mark_capture(typer, &decl, before, at, name, false);
                break;
            }
        }
        if sites.as_ref().is_some_and(|sites| sites.contains(&id)) {
            typer.mark_statement(first, decl.at);
        }
    }
}

use super::{classes, method, numeric, Decl, DeclId, DeclKind, ExprId, ExprKind, Flags, Found, Init, Kind, Live};
use super::{Problem, Program, ScopeKind, StmtKind, Symbol, TypeNode, Typer};
use crate::model::library::LibraryName;
use crate::model::rules::copies;
use crate::model::syntax::{Constant, List, Literal};
use crate::model::typer::COMPARISON;

pub(super) enum Expected {
    Kind(&'static Kind),
    Arms,
    LambdaReturn,
}

impl Expected {
    pub(super) fn matches(&self, problem: Problem) -> bool {
        match (self, problem) {
            (Self::Kind(expected), Problem::Other { kind, .. }) => *expected == kind,
            (Self::Arms, Problem::Arms { .. }) => true,
            _ => false,
        }
    }
}

fn unary_parameter(p: &Program, function: &Decl) -> Option<Symbol> {
    if function.live != Live::Always
        || function.params.len() != 1
        || !function.templates.is_empty()
        || function.arguments.is_some()
        || function.constraint.is_some()
        || function.flags.has(Flags::VARIADIC)
        || function.body.is_none()
    {
        return None;
    }
    let param = p.decl(p.list(function.params).next()?);
    if param.flags.has(Flags::PACK) || param.init != Init::None {
        return None;
    }
    let at = method::number(p, param.ty?)?;
    p.tokens.name(p.tokens.at_offset(at))
}

fn function_parameter(typer: &Typer, value: ExprId) -> Option<Symbol> {
    let p = &typer.program;
    let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
    let [part] = p.path(path) else { return None };
    let Found::Functions(set) = p.found(value, &typer.library) else { return None };
    let [id] = set[..] else { return None };
    let f = p.decl(id);
    if part.args.is_some()
        || f.kind != DeclKind::Function
        || f.scope != Program::FILE
        || f.at >= part.at
        || !p.scope_of(f.scope).named(f.name).eq([id])
        || typer.library.has_function_somewhere(p.tokens.names.text(f.name))
    {
        return None;
    }
    method::number(p, f.ty?)?;
    unary_parameter(p, f)
}

fn choice(typer: &Typer, test: ExprId, yes: ExprId, no: ExprId) -> Option<(u32, Expected)> {
    let p = &typer.program;
    let Found::Decl(id) = p.found(test, &typer.library) else { return None };
    let flag = p.decl(id);
    if flag.kind != DeclKind::Variable
        || flag.scope != Program::FILE
        || flag.at >= typer.start(test)
        || !p.scope_of(flag.scope).named(flag.name).eq([id])
        || p.tokens.name(p.tokens.at_offset(method::number(p, flag.ty?)?)) != Some(Symbol::BOOL)
    {
        return None;
    }
    let different = match (p.expr_kind(yes), p.expr_kind(no)) {
        (ExprKind::Lambda(a), ExprKind::Lambda(b)) if !typer.has_captures(a) && !typer.has_captures(b) => {
            unary_parameter(p, p.decl(a))? != unary_parameter(p, p.decl(b))?
        }
        (ExprKind::Lambda(id), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n))))) if n > 0 => {
            let lambda = p.decl(id);
            typer.has_captures(id)
                && lambda.live == Live::Always
                && lambda.params.is_empty()
                && lambda.templates.is_empty()
                && lambda.constraint.is_none()
        }
        (ExprKind::Name { .. }, ExprKind::Name { .. }) => {
            function_parameter(typer, yes)? != function_parameter(typer, no)?
        }
        _ => false,
    };
    different.then_some((typer.start(yes), Expected::Arms))
}

fn local(p: &Program, id: DeclId) -> Option<&Decl> {
    let decl = p.decl(id);
    let scope = p.scope_of(decl.scope);
    (decl.kind == DeclKind::Variable
        && decl.live == Live::Always
        && !decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
        && scope.kind == ScopeKind::Block
        && !scope.unsure
        && scope.opened.is_empty()
        && scope.named(decl.name).eq([id]))
    .then_some(decl)
}

fn vector(typer: &Typer, base: ExprId) -> Option<DeclId> {
    let p = &typer.program;
    let ExprKind::Name { scope, .. } = p.expr_kind(base) else { return None };
    let Found::Decl(id) = p.found(base, &typer.library) else { return None };
    let decl = local(p, id)?;
    let TypeNode::Named { path, .. } = p.node(decl.ty?) else { return None };
    let [space, name] = p.path(path) else { return None };
    let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else { return None };
    (scope == decl.scope
        && decl.at < typer.start(base)
        && decl.init == Init::None
        && space.name == Symbol::STD
        && name.args?.len() == 1
        && typer.library.type_name(k) == "std::vector")
        .then_some(id)
}

fn vector_call(typer: &Typer, call: ExprId) -> Option<(DeclId, &str, List)> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
    let [part] = p.path(path) else { return None };
    part.args.is_none().then_some((vector(typer, base)?, p.tokens.names.text(part.name), args))
}

fn call(typer: &Typer, expr: ExprId, setter: bool) -> Option<(u32, Expected)> {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
    if let Some((_, name, _)) = vector_call(typer, expr) {
        let resize = setter && name == "resize" && args.len() == 1 && p.list(args).all(|arg| {
            matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n)))) if n > 0)
        });
        return (resize || name == "emplace_back" && args.is_empty())
            .then_some((typer.start(callee), Expected::Kind(&copies::FIXED)));
    }
    if args.len() != 3 {
        return None;
    }
    let Found::Library(LibraryName::Function(k)) = p.found(callee, &typer.library) else { return None };
    if typer.library.function_name(k) != "std::sort" {
        return None;
    }
    let mut values = p.list(args);
    let (first, "begin", start) = vector_call(typer, values.next()?)? else { return None };
    let (last, "end", stop) = vector_call(typer, values.next()?)? else { return None };
    let value = values.next()?;
    let ExprKind::Lambda(id) = p.expr_kind(value) else { return None };
    unary_parameter(p, p.decl(id))?;
    (first == last && start.is_empty() && stop.is_empty() && !typer.has_captures(id))
        .then_some((typer.start(value), Expected::Kind(&COMPARISON)))
}

pub(super) fn operation(typer: &Typer, stmt: StmtKind, setter: bool) -> Option<(u32, Expected)> {
    let p = &typer.program;
    let vars = match stmt {
        StmtKind::Expr(expr) => return call(typer, expr, setter),
        StmtKind::Local(vars) if vars.len() == 1 => vars,
        _ => return None,
    };
    let decl = local(p, p.list(vars).next()?)?;
    match (p.node(decl.ty?), decl.init) {
        (TypeNode::Auto, Init::Value(value)) => match p.expr_kind(value) {
            ExprKind::Conditional { test, yes, no } => choice(typer, test, yes, no),
            ExprKind::Lambda(id) if !setter && !typer.has_captures(id) => {
                let lambda = p.decl(id);
                unary_parameter(p, lambda)?;
                method::number(p, lambda.ty?)?;
                Some((typer.start(value), Expected::LambdaReturn))
            }
            _ => None,
        },
        (TypeNode::Const(_), Init::None) if setter => Some((decl.at, Expected::Kind(&classes::CONST_EMPTY))),
        (TypeNode::Pointer(_), Init::Value(value)) if setter => {
            let ExprKind::New { size: None, args: Some(args), braces: false, .. } = p.expr_kind(value) else {
                return None;
            };
            args.is_empty().then_some((typer.start(value), Expected::Kind(&classes::NO_DEFAULT_NEW)))
        }
        (TypeNode::Named { .. }, Init::Braces(value)) if !setter => {
            let ExprKind::Braces { items, designated: false } = p.expr_kind(value) else { return None };
            let first = p.list(items).next()?;
            numeric(p, first).then_some((typer.start(first), Expected::Kind(&classes::EMPTY_BASE)))
        }
        _ => None,
    }
}

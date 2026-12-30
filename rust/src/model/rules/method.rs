use super::{classes, code, constants, copies, format, jumps, lambdas, templates};
use super::{Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Init, Kind, Live, Problem, Program};
use super::{ScopeKind, Symbol, TypeNode, Typer};
use crate::base::{HashMap, LocalCheck};
use crate::model::syntax::{Literal, StmtId, StmtKind, TypeNodeId};
use crate::model::types::Number;
use crate::model::words::Op;

type Site = (u32, fn(&Kind) -> bool);

pub(super) fn check(typer: &mut Typer, known: usize) {
    let p = &typer.program;
    if typer.reports.len() <= known
        || p.extent != Extent::Whole
        || !p.unread.is_empty()
        || !p.stuck.is_empty()
        || p.scope_of(Program::FILE).unsure
    {
        return;
    }
    let mut sites = HashMap::default();
    for class in &p.decls {
        if class.kind != DeclKind::Class || !class.flags.has(Flags::SPECIALIZED) || !forward(typer, class) {
            continue;
        }
        let Some(inner) = class.inner else { continue };
        let scope = p.scope_of(inner);
        if scope.unsure || !scope.opened.is_empty() {
            continue;
        }
        for id in scope.decls() {
            let method = p.decl(id);
            if method.kind != DeclKind::Function
                || method.live != Live::Always
                || method.scope != inner
                || method.flags != Flags::default()
                || !method.params.is_empty()
                || !method.templates.is_empty()
                || method.arguments.is_some()
                || method.constraint.is_some()
                || !typer.bodies.contains_key(&id)
                || !scope.named(method.name).eq([id])
            {
                continue;
            }
            let Some(body) = method.body else { continue };
            let StmtKind::Block(list) = p.stmt_kind(body) else { continue };
            let Some(open) = method.tokens.and_then(|(_, end)| p.tokens.partner(end)) else { continue };
            let name = p.tokens.at_offset(method.at);
            if name == 0 || p.tokens.name(name - 1) != Some(Symbol::VOID) || !p.tokens.is(open, Op::OpenBrace) {
                continue;
            }
            let start = p.tokens.get(open).at;
            for stmt in p.list::<StmtId>(list) {
                let kind = p.stmt_kind(stmt);
                let at = p.stmts[stmt.0 as usize].1.start;
                if let Some((at, matches)) = operation(typer, kind, at) {
                    sites.insert(at, (start, matches));
                }
                if matches!(kind, StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque | StmtKind::Quiet) {
                    break;
                }
            }
        }
    }
    if sites.is_empty() {
        return;
    }
    for report in &mut typer.reports[known..] {
        let Some(&(body, matches)) = sites.get(&report.at) else { continue };
        let Problem::Other { kind, .. } = report.problem else { continue };
        if report.live == Live::Always && !report.in_instance && report.local.is_none() && matches(kind) {
            report.local = Some(LocalCheck::ForwardMethod { body, at: report.at });
        }
    }
}

fn forward(typer: &Typer, class: &Decl) -> bool {
    let p = &typer.program;
    if class.scope != Program::FILE
        || class.live != Live::Always
        || !class.templates.is_empty()
        || class.constraint.is_some()
        || class.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::INCOMPLETE))
        || class.bases.0 != class.bases.1
    {
        return false;
    }
    let mut named = typer.decls_named(class.name);
    let (Some(primary), Some(full), None) = (named.next(), named.next(), named.next()) else { return false };
    let Some(args) = class.arguments.filter(|args| args.len() == 1) else { return false };
    let Some(param) = p.list::<DeclId>(primary.templates).next() else { return false };
    let param = p.decl(param);
    let arg = TypeNodeId(p.lists[args.start as usize]);
    primary.scope == Program::FILE
        && primary.kind == DeclKind::Class
        && primary.at < class.at
        && full.at == class.at
        && primary.inner.is_none()
        && primary.flags.has(Flags::INCOMPLETE)
        && !primary.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
        && primary.constraint.is_none()
        && primary.templates.len() == 1
        && param.kind == DeclKind::TypeParameter
        && !param.flags.has(Flags::PACK)
        && param.constraint.is_none()
        && number(p, arg).is_some()
}

pub(super) fn number(p: &Program, node: TypeNodeId) -> Option<u32> {
    let TypeNode::Named { path, .. } = p.node(node) else { return None };
    let [part] = p.path(path) else { return None };
    (!path.global && part.args.is_none() && Number::named(p.tokens.names.text(part.name)).is_some()).then_some(part.at)
}

pub(super) fn direct_call(typer: &Typer, value: ExprId) -> bool {
    let p = &typer.program;
    let ExprKind::Call { callee, args } = p.expr_kind(value) else { return false };
    if !args.is_empty() || !matches!(p.expr_kind(callee), ExprKind::Name { .. }) {
        return false;
    }
    let Found::Functions(ids) = p.found(callee, &typer.library) else { return false };
    let [id] = ids[..] else { return false };
    let decl = p.decl(id);
    decl.scope == Program::FILE
        && decl.kind == DeclKind::Function
        && decl.at < typer.start(value)
        && decl.params.is_empty()
        && decl.templates.is_empty()
        && decl.constraint.is_none()
        && !decl.flags.has(Flags::VARIADIC.with(Flags::SPECIALIZED))
        && (decl.body.is_some() || decl.flags.has(Flags::DELETED))
}

pub(super) fn operation(typer: &Typer, kind: StmtKind, at: u32) -> Option<Site> {
    let p = &typer.program;
    match kind {
        StmtKind::Expr(call) if direct_call(typer, call) => Some((typer.start(call), |k| k == &code::DELETED_CALLED)),
        StmtKind::Throw(Some(call)) if direct_call(typer, call) => Some((at, |k| k == &code::THROW_VOID)),
        StmtKind::If { constant: true, first: None, test: Some(call), .. } if direct_call(typer, call) => {
            Some((typer.start(call), |k| k == &constants::IF_FUNCTION))
        }
        StmtKind::Case(Some(_)) => Some((at, |k| k == &code::CASE_ALONE)),
        StmtKind::Try { handlers, .. } if handlers.len() > 1 => {
            let first = p.list::<StmtId>(handlers).next()?;
            let catch = p.tokens.at_offset(p.stmts[first.0 as usize].1.start).checked_sub(1)?;
            (p.tokens.name(catch) == Some(Symbol::CATCH))
                .then_some((p.tokens.get(catch).at, |k| k == &jumps::CATCH_ALL_FIRST))
        }
        StmtKind::Local(list) if list.len() == 1 => local(typer, p.decl(p.list(list).next()?)),
        _ => None,
    }
}

pub(super) fn argument(typer: &Typer, ty: TypeNode) -> Option<Site> {
    let p = &typer.program;
    let TypeNode::Named { path, scope } = ty else { return None };
    let [part] = p.path(path) else { return None };
    let args = part.args.filter(|args| args.len() == 1)?;
    let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
    let class = p.decl(id);
    let param = p.decl(p.list(class.templates).next()?);
    if class.kind != DeclKind::Class
        || class.scope != Program::FILE
        || class.templates.len() != 1
        || class.constraint.is_some()
        || p.is_specialised(id)
        || param.kind != DeclKind::ValueParameter
        || param.flags.has(Flags::PACK)
        || param.constraint.is_some()
        || number(p, param.ty?).is_none()
    {
        return None;
    }
    let node = p.list(args).next()?;
    let TypeNode::Value(arg) = p.node(node) else {
        return Some((number(p, node)?, |k| k == &templates::TYPE_FOR_VALUE));
    };
    match p.expr_kind(arg) {
        ExprKind::Literal(Literal::Number(..)) => {
            Some((typer.start(arg), |k| k == &templates::VALUE_WHOLE || k == &templates::VALUE_RANGE))
        }
        _ if direct_call(typer, arg) => Some((typer.start(arg), |k| k == &constants::TEMPLATE_FUNCTION)),
        _ => None,
    }
}

fn local(typer: &Typer, decl: &Decl) -> Option<Site> {
    let p = &typer.program;
    let scope = p.scope_of(decl.scope);
    if decl.kind != DeclKind::Variable
        || decl.live != Live::Always
        || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
        || scope.kind != ScopeKind::Block
        || scope.unsure
    {
        return None;
    }
    let ty = p.node(decl.ty?);
    let Init::Value(value) = decl.init else {
        if decl.init != Init::None {
            return None;
        }
        if let Some(site) = argument(typer, ty) {
            return Some(site);
        }
        return Some((decl.at, |k| {
            [&classes::ABSTRACT, &classes::NO_DEFAULT, &classes::CONST_EMPTY, &constants::VECTOR].contains(&k)
        }));
    };
    match p.expr_kind(value) {
        ExprKind::New { args: Some(args), braces: false, size: None, .. } if args.is_empty() => {
            if matches!(ty, TypeNode::Pointer(_)) {
                Some((typer.start(value), |k| k == &classes::NO_DEFAULT_NEW))
            } else {
                Some((decl.at, |k| k == &copies::OWNER_FROM_NEW))
            }
        }
        ExprKind::Call { callee, args } => {
            let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
            if p.path(path).len() != 2 || !matches!(p.found(callee, &typer.library), Found::Library(_)) {
                return None;
            }
            let at = format::checked_input(typer, args)?;
            Some((at, |k| [&format::TOO_FEW, &format::BAD_SPEC, &format::MALFORMED, &format::CHOICE].contains(&k)))
        }
        ExprKind::Lambda(id) => {
            let lambda = p.decl(id);
            let capture = p.list(lambda.inits).next()?;
            let ExprKind::Capture { by_reference: true, value: None, name: Some(_) } = p.expr_kind(capture) else {
                return None;
            };
            (lambda.params.is_empty() && lambda.inits.len() == 1)
                .then_some((typer.start(capture), |k| k == &lambdas::STATIC_CAPTURED))
        }
        _ => None,
    }
}

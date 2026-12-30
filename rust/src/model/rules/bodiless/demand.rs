use super::{Bodies, ADDRESS, DESTRUCTOR, VIRTUAL};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprKind, StmtKind, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::TyKind;
use crate::model::words::{Op, Symbol};

fn ordinary(function: &Decl) -> bool {
    function.kind == DeclKind::Function
        && function.live == Live::Always
        && function.templates.is_empty()
        && function.arguments.is_none()
        && function.constraint.is_none()
        && !function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
}

fn inside_free(program: &Program, scope: ScopeId) -> bool {
    let block = program.scope_of(scope);
    let Some(parent) = block.parent.map(|id| program.scope_of(id)) else { return false };
    let Some(owner) = parent.owner.map(|id| program.decl(id)) else { return false };
    block.kind == ScopeKind::Block
        && !block.unsure
        && parent.kind == ScopeKind::Function
        && !parent.unsure
        && owner.scope == Program::FILE
        && ordinary(owner)
}

fn body_start(typer: &Typer, id: DeclId, stored: &HashSet<DeclId>) -> Option<u32> {
    let program = &typer.program;
    let function = program.decl(id);
    let tokens = &program.tokens;
    if function.kind == DeclKind::Lambda {
        if !stored.contains(&id)
            || function.live != Live::WhenInstantiated
            || !function.templates.is_empty()
            || !function.inits.is_empty()
            || function.constraint.is_some()
            || !inside_free(program, function.scope)
        {
            return None;
        }
        return Some(program.stmts[function.body?.0 as usize].1.start);
    }
    if !ordinary(function) {
        return None;
    }
    let open = tokens.partner(function.tokens?.1)?;
    if function.scope != Program::FILE {
        let scope = program.scope_of(function.scope);
        let class = scope.owner?;
        let owner = program.decl(class);
        if scope.kind != ScopeKind::Class
            || !typer.is_plain_class(class)
            || !program.bases_of(class).is_empty()
            || function.access != Access::Public
        {
            return None;
        }
        if owner.scope == Program::FILE {
            if tokens.names.text(function.name) != "get" || typer.token_of(function) + 1 != open {
                return None;
            }
        } else if !inside_free(program, owner.scope) {
            return None;
        }
    }
    tokens.is(open, Op::OpenBrace).then_some(tokens.get(open).at)
}

fn address(typer: &mut Typer, bodies: &Bodies, local: &Decl, at: u32, name: Symbol) -> Option<()> {
    let Init::Value(value) = local.init else { return None };
    let (expr, explicit) = match typer.program.expr_kind(value) {
        ExprKind::Unary { op: Op::Amp, value, postfix: false } => (value, true),
        ExprKind::Name { .. } => (value, false),
        _ => return None,
    };
    let ExprKind::Name { path, scope } = typer.program.expr_kind(expr) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    if part.at != at || part.name != name || part.args.is_some() || scope != local.scope || path.global {
        return None;
    }
    let id = match typer.program.found(expr, &typer.library) {
        Found::Functions(list) if list.len() == 1 => list[0],
        Found::Decl(id) => id,
        _ => return None,
    };
    let target = typer.program.decl(id);
    if !bodies.open.contains(&id)
        || target.scope != Program::FILE
        || !ordinary(target)
        || target.at >= local.at
        || typer.returns_several(id)
        || !typer.program.scope_of(Program::FILE).named(name).eq([id])
    {
        return None;
    }
    let signature = typer.signature(id).yes()?;
    if !typer.fixed_signature(signature) {
        return None;
    }
    if explicit {
        return matches!(typer.program.node(local.ty?), TypeNode::Auto).then_some(());
    }
    let ty = typer.resolve(local.ty?);
    let TyKind::Pointer(to) = typer.types.kind(ty.id) else { return None };
    (typer.types.kind(to.id) == TyKind::Function(signature)).then_some(())
}

fn object(typer: &mut Typer, bodies: &Bodies, local: &Decl, kind: &Kind, parts: Parts) -> Option<()> {
    let ty = parts.types[0]?;
    let class = typer.plain_class(ty)?;
    let owner = typer.program.decl(class);
    let TypeNode::Named { path, scope } = typer.program.node(local.ty?) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    if part.name != owner.name
        || part.args.is_some()
        || path.global
        || typer.program.find_path(path, scope, &typer.library) != Found::Decl(class)
        || owner.scope != Program::FILE
        || owner.at >= local.at
        || !typer.is_plain_class(class)
        || owner.flags.has(Flags::UNION.with(Flags::INTERFACE))
        || !typer.program.bases_of(class).is_empty()
        || !typer.program.scope_of(Program::FILE).named(owner.name).eq([class])
    {
        return None;
    }
    let name = if kind == &DESTRUCTOR { Symbol::DESTRUCTOR } else { parts.names[0] };
    let [id] = typer.members_named(class, name)[..] else { return None };
    let member = typer.program.decl(id);
    if !bodies.open.contains(&id) || member.scope != owner.inner? || member.access != Access::Public {
        return None;
    }
    if kind == &DESTRUCTOR {
        return (member.kind == DeclKind::Destructor && member.params.is_empty()).then_some(());
    }
    if kind != &VIRTUAL || !ordinary(member) || !member.flags.has(Flags::VIRTUAL) || typer.returns_several(id) {
        return None;
    }
    let signature = typer.signature(id).yes()?;
    typer.fixed_signature(signature).then_some(())
}

pub(super) fn mark(typer: &mut Typer, bodies: &Bodies, before: usize) {
    if !typer.program.stuck.is_empty() {
        return;
    }
    let mut reports = HashMap::default();
    for (i, report) in typer.reports.iter().enumerate().skip(before) {
        let Problem::Other { kind, parts } = report.problem else { continue };
        if kind == &ADDRESS || kind == &DESTRUCTOR || kind == &VIRTUAL {
            reports.insert(report.at, (i, kind, parts));
        }
    }
    if reports.is_empty() {
        return;
    }
    let program = &typer.program;
    let mut stored = HashSet::default();
    let mut sites = Vec::new();
    for id in typer.all_decls() {
        let function = program.decl(id);
        let Some(body) = function.body else { continue };
        let StmtKind::Block(list) = program.stmt_kind(body) else { continue };
        let free = function.scope == Program::FILE && ordinary(function);
        let mut returned = false;
        for stmt in program.list(list) {
            let kind = program.stmt_kind(stmt);
            let after = returned;
            returned = matches!(kind, StmtKind::Return(None));
            let StmtKind::Local(locals) = kind else { continue };
            let Some(local_id) = program.list(locals).next().filter(|_| locals.len() == 1) else { continue };
            let local = program.decl(local_id);
            if local.kind != DeclKind::Variable
                || local.flags != Flags::default()
                || program.scope_of(local.scope).unsure
            {
                continue;
            }
            let at = match local.init {
                Init::None => local.at,
                Init::Value(value) => match program.expr_kind(value) {
                    ExprKind::Lambda(lambda) if free => {
                        if local.ty.is_some_and(|ty| matches!(program.node(ty), TypeNode::Auto)) {
                            stored.insert(lambda);
                        }
                        continue;
                    }
                    ExprKind::Unary { op: Op::Amp, value, .. } => typer.start(value),
                    ExprKind::Name { .. } => typer.start(value),
                    _ => continue,
                },
                _ => continue,
            };
            if (!free || after) && reports.contains_key(&at) {
                sites.push((id, local_id, at));
            }
        }
    }
    for (id, local_id, at) in sites {
        let local = *typer.program.decl(local_id);
        let Some(body) = body_start(typer, id, &stored) else { continue };
        let (i, kind, parts) = reports[&at];
        let function = typer.program.decl(id);
        if kind == &VIRTUAL && function.scope != Program::FILE && function.kind != DeclKind::Lambda {
            continue;
        }
        let exact = if kind == &ADDRESS {
            address(typer, bodies, &local, at, parts.names[0])
        } else if local.init == Init::None && local.at == at {
            object(typer, bodies, &local, kind, parts)
        } else {
            None
        };
        if exact.is_some() {
            typer.reports[i].local = Some(LocalCheck::LinkDemand { body, at });
        }
    }
}

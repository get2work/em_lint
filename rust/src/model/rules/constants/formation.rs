use super::{SIZE_RANGE, SIZE_WHOLE};
use crate::base::{HashSet, LocalCheck};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, StmtKind, TypeNode};
use crate::model::typer::{whole_range, Typer};
use crate::model::types::{Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub(super) fn available(typer: &Typer) -> bool {
    typer.program.extent == Extent::Whole
        && typer.program.stuck.is_empty()
        && typer.program.unread.is_empty()
        && typer.is_whole()
        && typer.program.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| {
            let entry = typer.program.decl(id);
            entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
        })
}

pub(super) fn visited_function(typer: &Typer, scope: ScopeId) -> bool {
    let scope = typer.program.scope_of(scope);
    let Some(owner) = scope.owner.filter(|_| scope.kind == ScopeKind::Function && !scope.unsure) else { return false };
    let caller = typer.program.decl(owner);
    caller.scope == Program::FILE
        && caller.kind == DeclKind::Function
        && caller.live == Live::Always
        && caller.arguments.is_none()
        && caller.templates.is_empty()
        && !caller.flags.has(Flags::SPECIALIZED)
        && typer.bodies.contains_key(&owner)
}

fn direct_local(typer: &Typer, id: DeclId) -> bool {
    let block = typer.program.scope_of(typer.program.decl(id).scope);
    block.kind == ScopeKind::Block
        && !block.unsure
        && block.opened.is_empty()
        && block.parent.is_some_and(|parent| visited_function(typer, parent))
        && !typer.inactive_locals.contains(&id)
}

pub(super) fn check(typer: &mut Typer) {
    let mut formed = HashSet::default();
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if !matches!(decl.kind, DeclKind::Variable | DeclKind::Class) || decl.live != Live::Always {
            continue;
        }
        if !direct_local(typer, id) {
            continue;
        }
        if decl.kind == DeclKind::Class && typer.is_plain_class(id) {
            fields(typer, id, None, decl.at);
        } else if let Init::Value(expr) = decl.init {
            if let ExprKind::Lambda(lambda) = typer.program.expr_kind(expr) {
                stored(typer, lambda, decl.at);
            }
        } else if decl.init == Init::None && !decl.flags.has(Flags::EXTERN) {
            let Some(TypeNode::Named { path, .. }) = decl.ty.map(|node| typer.program.node(node)) else { continue };
            let [part] = typer.program.path(path) else { continue };
            let Some(written) = part.args else { continue };
            let ty = typer.declared(id);
            let TyKind::Class(Owner::Script(class), args) = typer.types.kind(ty.id) else { continue };
            let primary = typer.program.decl(class);
            if primary.at < decl.at
                && primary.scope == Program::FILE
                && primary.arguments.is_none()
                && primary.templates.len() == written.len()
                && primary.templates.len() == typer.types.args(args).len()
                && !typer.program.is_specialised(class)
                && !typer.is_open(ty)
                && formed.insert(ty)
            {
                fields(typer, class, Some(ty), decl.at);
            }
        }
    }
}

pub(super) fn enumerator(typer: &Typer, decl: &Decl, value: ExprId) -> Option<LocalCheck> {
    let program = &typer.program;
    let scope = program.scope_of(decl.scope);
    let parent = scope.parent?;
    let owner = program.scope_of(parent);
    let class = owner.owner?;
    let local = program.decl(class);
    if scope.kind != ScopeKind::Enum
        || scope.unsure
        || owner.kind != ScopeKind::Class
        || !typer.is_plain_class(class)
        || !direct_local(typer, class)
        || local.flags.has(Flags::UNION.with(Flags::SPECIALIZED))
        || !program.bases_of(class).is_empty()
        || !program.scope_of(local.scope).named(local.name).eq([class])
    {
        return None;
    }
    let at = typer.start(value);
    let known = match program.expr_kind(value) {
        ExprKind::Binary { .. } => super::literal_calculation(program, value),
        ExprKind::Name { .. } => {
            let Found::Decl(id) = program.found(value, &typer.library) else { return None };
            let source = program.decl(id);
            source.scope == Program::FILE
                && source.kind == DeclKind::Variable
                && source.at < local.at
                && source.live == Live::Always
                && source.templates.is_empty()
                && source.arguments.is_none()
                && !source.flags.has(Flags::SPECIALIZED)
                && program.scope_of(Program::FILE).named(source.name).eq([id])
        }
        ExprKind::Call { callee, args } if args.is_empty() => super::ordinary_call(typer, callee, parent),
        _ => false,
    };
    known.then_some(LocalCheck::Formation { demand: local.at, at })
}

fn fields(typer: &mut Typer, class: DeclId, instance: Option<QTy>, demand: u32) {
    let decl = *typer.program.decl(class);
    let Some(inner) = decl.inner else { return };
    let members = typer.members_of(class);
    if decl.flags.has(Flags::UNION.with(Flags::SPECIALIZED).with(Flags::INCOMPLETE))
        || decl.constraint.is_some()
        || !typer.program.bases_of(class).is_empty()
        || typer.program.scope_of(inner).unsure
        || !typer.program.scope_of(decl.scope).named(decl.name).eq([class])
        || members.iter().any(|&id| typer.program.decl(id).kind == DeclKind::Constructor)
    {
        return;
    }
    for id in members {
        let field = *typer.program.decl(id);
        if field.kind != DeclKind::Field || field.flags.has(Flags::STATIC) || field.live == Live::Discarded {
            continue;
        }
        if let Init::Value(value) = field.init {
            typer.formed_size(value, demand);
        }
        let Some(TypeNode::Array(_, Some(size))) = field.ty.map(|node| typer.program.node(node)) else { continue };
        match (instance, typer.program.expr_kind(size)) {
            (Some(ty), ExprKind::Name { .. }) => {
                if let Some(n) = bound(typer, &decl, ty, size) {
                    report(typer, size, demand, &SIZE_RANGE, Parts { numbers: [n, 0], ..Parts::default() });
                }
            }
            (None, ExprKind::Literal(Literal::Number(_, Some(Constant::Float(_))))) => {
                report(typer, size, demand, &SIZE_WHOLE, Parts::default());
            }
            _ => {}
        }
    }
}

fn bound(typer: &mut Typer, class: &Decl, ty: QTy, expr: ExprId) -> Option<i64> {
    let Found::Decl(param) = typer.program.found(expr, &typer.library) else { return None };
    let decl = *typer.program.decl(param);
    if decl.kind != DeclKind::ValueParameter || !typer.program.list(class.templates).any(|id: DeclId| id == param) {
        return None;
    }
    let target = typer.resolve(decl.ty?);
    let TyKind::Number(number) = typer.types.kind(target.id) else { return None };
    let Constant::Int(n) = typer.constant_for(ty, expr)? else { return None };
    let (low, _) = whole_range(number)?;
    (low..=0).contains(&n).then_some(n as i64)
}

pub(super) fn index_address(typer: &mut Typer, owner: DeclId, test: ExprId) -> Option<u32> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(test) else { return None };
    let [space, name] = p.path(path) else { return None };
    let args = name.args.filter(|list| list.len() == 2)?;
    let (left, right) = {
        let mut nodes = p.list(args);
        (nodes.next()?, nodes.next()?)
    };
    let TypeNode::Decltype(expr) = p.node(left) else { return None };
    let TypeNode::Pointer(expected) = p.node(right) else { return None };
    let ExprKind::Unary { op: Op::Amp, value, postfix: false } = p.expr_kind(expr) else { return None };
    let ExprKind::Index { base, args } = p.expr_kind(value) else { return None };
    let index = p.list(args).next()?;
    let ExprKind::Literal(Literal::Number(n, Some(Constant::Int(_)))) = p.expr_kind(index) else { return None };
    let ExprKind::Name { path: local, scope: here } = p.expr_kind(base) else { return None };
    let Found::Decl(id) = p.found(base, &typer.library) else { return None };
    let decl = p.decl(id);
    let tokens = &p.tokens;
    let keyword = tokens.at_offset(name.at) + 2;
    let close = tokens.partner(keyword + 1)?;
    if path.global
        || space.name != Symbol::STD
        || space.args.is_some()
        || !matches!(p.found(test, &typer.library), Found::Library(trait_name @ LibraryName::Constant(_))
            if Some(trait_name) == typer.library.find("std::is_same_v"))
        || typer.direct_statement(p.decl(owner).body?, space.at)? != StmtKind::Assert(test)
        || tokens.name(keyword) != Some(Symbol::DECLTYPE)
        || tokens.get(keyword + 2).at != typer.start(expr)
        || !tokens.is(keyword + 1, Op::OpenParen)
        || tokens.get(close.checked_sub(1)?).end != p.expr_span(expr).end
        || !tokens.is(close + 1, Op::Comma)
        || args.len() != 1
        || n == Number::Bool
        || n.is_float()
        || local.global
        || !matches!(p.path(local), [part] if part.args.is_none())
        || here != scope
        || decl.scope != scope
        || decl.at >= space.at
        || decl.kind != DeclKind::Variable
        || decl.flags != Flags::default()
        || decl.live != Live::Always
        || !p.scope_of(scope).named(decl.name).eq([id])
        || !direct_local(typer, id)
        || p.scope_of(p.scope_of(scope).parent?).owner != Some(owner)
        || std::iter::successors(Some(scope), |&id| p.scope_of(id).parent)
            .any(|id| p.scope_of(id).named(Symbol::STD).next().is_some() || !p.scope_of(id).opened.is_empty())
        || !available(typer)
    {
        return None;
    }
    let at = tokens.get(keyword).at;
    let written = p.node(decl.ty?);
    let ty = typer.declared(id);
    let element = match (written, typer.types.kind(ty.id)) {
        (TypeNode::Pointer(_), TyKind::Pointer(of)) => of,
        (TypeNode::Named { .. }, TyKind::Class(Owner::Library(_), list)) if typer.is_of(ty, "std::vector") => {
            let [of] = typer.types.args(list)[..] else { return None };
            of
        }
        _ => return None,
    };
    if element.constant || typer.is_open(element) || typer.resolve(expected) != element {
        return None;
    }
    match typer.types.kind(element.id) {
        TyKind::Number(n) if n != Number::Bool => Some(at),
        TyKind::Class(Owner::Script(class), _)
            if typer.is_plain_class(class)
                && typer.program.decl(class).scope == Program::FILE
                && !typer.program.decl(class).flags.has(Flags::UNION.with(Flags::INTERFACE))
                && typer.program.bases_of(class).is_empty() =>
        {
            let members = typer.program.scope_of(typer.program.decl(class).inner?);
            if !members.decls().all(|id| typer.program.decl(id).kind == DeclKind::Field) {
                return None;
            }
            let address = typer.operators(Op::Amp, element, None);
            (address.complete && address.list.is_empty()).then_some(at)
        }
        _ => None,
    }
}

pub(super) fn assertion(typer: &mut Typer, id: DeclId, test: ExprId) -> Option<u32> {
    let lambda = typer.program.decl(id);
    if lambda.kind != DeclKind::Lambda || !lambda.inits.is_empty() || !lambda.params.is_empty() {
        return None;
    }
    typer.visited_body(id, typer.start(test))?;
    let demand = typer.program.scope_of(lambda.scope).local_object?;
    let ExprKind::Binary { op: Op::Equal, left, right } = typer.program.expr_kind(test) else { return None };
    let Found::Decl(read) = typer.program.found(left, &typer.library) else { return None };
    let local = typer.program.decl(read);
    let scope = typer.program.scope_of(local.scope);
    if local.kind != DeclKind::Variable
        || local.init != Init::None
        || local.live != Live::Always
        || local.at >= typer.start(test)
        || scope.kind != ScopeKind::Block
        || typer.program.scope_of(scope.parent?).owner != Some(id)
        || !matches!(typer.program.expr_kind(right), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
    {
        return None;
    }
    let ty = typer.declared(read);
    (!ty.constant && matches!(typer.types.kind(ty.id), TyKind::Number(n) if !n.is_float())).then_some(demand)
}

fn stored(typer: &mut Typer, lambda: DeclId, demand: u32) {
    let decl = *typer.program.decl(lambda);
    if !decl.inits.is_empty()
        || !decl.templates.is_empty()
        || decl.constraint.is_some()
        || decl.live != Live::WhenInstantiated
    {
        return;
    }
    let Some(StmtKind::Block(list)) = decl.body.map(|body| typer.program.stmt_kind(body)) else { return };
    if list.len() == 1 {
        let Some(stmt) = typer.program.list(list).next() else { return };
        if let StmtKind::Return(Some(value)) = typer.program.stmt_kind(stmt) {
            typer.formed_size(value, demand);
        }
    }
}

fn report(typer: &mut Typer, expr: ExprId, demand: u32, kind: &'static Kind, parts: Parts) {
    let at = typer.start(expr);
    let before = typer.reports.len();
    typer.refuse(at, kind, parts);
    if let Some([report]) = typer.reports.get_mut(before..) {
        report.local = Some(LocalCheck::Formation { demand, at });
    }
}

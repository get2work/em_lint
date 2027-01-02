use super::{
    kinds, number, parameter, parameter_argument, Decl, DeclId, DeclKind, ExprKind, Flags, Found, HashMap, Init, Kind,
    LibraryName, Literal, Live, LocalCheck, Part, Program, StmtKind, Symbol, TypeNode, TypeNodeId, Typer,
};
use crate::model::rules::DECLARATION;
use crate::model::syntax::CastKind;

kinds! {
    UNEXPANDED DECLARATION, "the parameter pack `{name}` needs `...` in this parameter type";
    LATE_CONCEPT "order", "the concept `{name}` must be defined above this template";
    MISSING_STANDARD "undeclared", "unknown type `std::{name}`";
}

type Refusal = (Part, &'static Kind, Option<u32>);

fn later(typer: &Typer, part: Part, id: DeclId, kind: DeclKind) -> bool {
    let p = &typer.program;
    let decl = p.decl(id);
    decl.kind == kind
        && decl.name == part.name
        && decl.scope == Program::FILE
        && decl.at > part.at
        && decl.live == Live::WhenInstantiated
        && decl.flags == Flags::default()
        && !p.completed.contains_key(&id)
        && p.scope_of(Program::FILE).named(part.name).eq([id])
        && !typer.library.is_known_somewhere(p.tokens.names.text(part.name))
}

fn constraint(typer: &Typer, decl: &Decl, param: DeclId) -> Option<Refusal> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(decl.constraint?) else { return None };
    let &[part] = p.path(path) else { return None };
    if path.global || scope != p.decl(param).scope || !parameter_argument(typer, part.args, param) {
        return None;
    }
    let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
    later(typer, part, id, DeclKind::Concept).then_some((part, &LATE_CONCEPT, Some(p.decl(id).at)))
}

fn unexpanded(typer: &Typer, id: DeclId) -> Option<Refusal> {
    let p = &typer.program;
    let decl = p.decl(id);
    if decl.templates.len() != 1 || decl.params.len() != 1 || decl.live != Live::WhenInstantiated {
        return None;
    }
    let pack = p.list::<DeclId>(decl.templates).next()?;
    let d = p.decl(pack);
    if d.flags != Flags::PACK
        || d.kind != DeclKind::TypeParameter
        || d.ty.is_some()
        || !d.templates.is_empty()
        || d.constraint.is_some()
    {
        return None;
    }
    let param = p.decl(p.list(decl.params).next()?);
    if param.flags != Flags::default() || param.init != Init::None || param.scope != decl.inner? {
        return None;
    }
    let node = param.ty?;
    let TypeNode::Named { path, scope } = p.node(node) else { return None };
    let &[part] = p.path(path) else { return None };
    (!path.global
        && part.name == d.name
        && part.args.is_none()
        && !p.expanded.contains_key(&node)
        && scope == param.scope
        && p.find_path(path, scope, &typer.library) == Found::Decl(pack)
        && number(p, decl.ty?).is_some()
        && p.scope_of(Program::FILE).named(decl.name).eq([id])
        && !p.may_find_by_argument(decl.name, None)
        && !typer.library.has_function_somewhere(p.tokens.names.text(decl.name)))
    .then_some((part, &UNEXPANDED, Some(d.at)))
}

pub(super) fn called_pack(
    typer: &Typer,
    packs: &mut HashMap<Symbol, (DeclId, Refusal)>,
    stmt: StmtKind,
) -> Option<(u32, Refusal)> {
    let p = &typer.program;
    let expr = match stmt {
        StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => expr,
        _ => return None,
    };
    let call = match p.expr_kind(expr) {
        ExprKind::Cast { kind: CastKind::Plain | CastKind::Static, ty, value } if number(p, ty).is_some() => value,
        _ => expr,
    };
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let [part] = p.path(path) else { return None };
    let &(id, issue) = packs.get(&part.name)?;
    let decl = p.decl(id);
    if path.global
        || part.args.is_some()
        || args.len() != 1
        || !typer.clear_lookup(scope)
        || p.stmts[decl.body?.0 as usize].1.end >= part.at
        || !matches!(p.expr_kind(p.list(args).next()?), ExprKind::Literal(Literal::Number(_, Some(_))))
        || !matches!(p.found(callee, &typer.library), Found::Functions(ids) if ids == [id])
    {
        return None;
    }
    packs.remove(&part.name);
    Some((decl.at, issue))
}

pub(super) fn report(typer: &mut Typer, target: u32, (part, kind, related): Refusal) {
    let before = typer.reports.len();
    typer.refuse_name(part.at, kind, part.name);
    typer.mark_statement(before, target);
    if let (Some(owner), Some(report)) = (related, typer.reports.get_mut(before)) {
        report.local =
            Some(LocalCheck::Syntax { part: crate::base::Obligation::TemplateHead, owner, target, at: part.at });
    }
}

fn reference(typer: &Typer, decl: &Decl, node: TypeNodeId) -> Option<Refusal> {
    let p = &typer.program;
    let TypeNode::Named { path, scope } = p.node(node) else { return None };
    if path.global || !typer.clear_lookup(scope) {
        return None;
    }
    let param = parameter(p, decl).filter(|&id| p.decl(id).kind == DeclKind::TypeParameter);
    let (part, standard) = match p.path(path) {
        &[root, item] if root.name == Symbol::STD && root.args.is_none() => {
            if p.scope_of(Program::FILE).named(root.name).next().is_some()
                || !matches!(
                    p.find(&[root.name], false, scope, root.at, &typer.library),
                    Found::Library(LibraryName::Namespace(_))
                )
            {
                return None;
            }
            (item, true)
        }
        &[root, member] if member.args.is_none() && parameter_argument(typer, root.args, param?) => {
            let Found::Decl(id) = p.find(&[root.name], false, scope, root.at, &typer.library) else { return None };
            return (later(typer, root, id, DeclKind::Class) && parameter(p, p.decl(id)).is_some()).then_some((
                root,
                &super::super::early::USED_EARLY,
                Some(p.decl(id).at),
            ));
        }
        &[part] if decl.kind == DeclKind::Alias && p.find_path(path, scope, &typer.library) == Found::Nothing => {
            (part, false)
        }
        _ => return None,
    };
    let text = p.tokens.names.text(part.name);
    if !text.starts_with(|ch: char| ch.is_ascii_lowercase())
        || !crate::names::absent_from_std(text)
        || !typer.absent_identifier(part.name)
    {
        return None;
    }
    if !decl.templates.is_empty() {
        if !parameter_argument(typer, part.args, param?) {
            return None;
        }
    } else if !standard || part.args.is_some() {
        return None;
    }
    Some((part, if standard { &MISSING_STANDARD } else { &super::super::templates::UNKNOWN_FIELD }, None))
}

pub(super) fn check(typer: &Typer, id: DeclId) -> Option<Refusal> {
    let p = &typer.program;
    let d = p.decl(id);
    if d.templates.is_empty() && d.arguments.is_none() || d.live == Live::Discarded || typer.is_qualified(d) {
        return None;
    }
    match d.kind {
        DeclKind::Class if d.flags == Flags::SPECIALIZED && d.constraint.is_none() && d.inner.is_some() => {
            let primary = p.scope_of(Program::FILE).named(d.name).next()?;
            let template = p.decl(primary);
            let args = d.arguments?;
            if template.at >= d.at
                || template.kind != DeclKind::Class
                || template.templates.len() != args.len()
                || template.arguments.is_some()
                || template.constraint.is_some()
                || !p.list::<DeclId>(template.templates).all(|id| p.decl(id).kind == DeclKind::TypeParameter)
            {
                return None;
            }
            p.list(args).find_map(|node| reference(typer, d, node))
        }
        DeclKind::Alias if !d.templates.is_empty() && d.constraint.is_none() => reference(typer, d, d.ty?),
        DeclKind::Function | DeclKind::Concept
            if d.flags == Flags::default() && !d.templates.is_empty() && d.arguments.is_none() =>
        {
            if d.constraint.is_some() && d.templates.len() == 1 {
                let param = p.list(d.templates).next()?;
                if p.decl(param).kind == DeclKind::TypeParameter && p.decl(param).flags == Flags::default() {
                    return constraint(typer, d, param);
                }
            }
            if d.kind == DeclKind::Function && d.constraint.is_none() && d.body.is_some() {
                return unexpanded(typer, id);
            }
            None
        }
        _ => None,
    }
}

use super::super::{kinds, CLASS, DECLARATION};
use super::missing_outer_type;
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprKind, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Binding, Number, Owner, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    MISSING_ELEMENT "undeclared", "cannot form {type}: unknown type `{name}` in a vector field";
    HELD_DELEGATE DECLARATION, "cannot form {type}: `{name}` stores the nested delegate `{name2}` in a container; declare the delegate outside the class";
    SPECIAL_AUTO CLASS, "cannot form this specialization of `{name}`: field `{name2}` cannot use `auto`";
}

fn single_parameter(p: &Program, class: &Decl) -> Option<DeclId> {
    let id = p.list(class.templates).next()?;
    let param = p.decl(id);
    (class.templates.len() == 1
        && param.kind == DeclKind::TypeParameter
        && param.templates.is_empty()
        && param.constraint.is_none()
        && param.ty.is_none()
        && !param.flags.has(Flags::PACK))
    .then_some(id)
}

fn held_element(
    typer: &mut Typer,
    field: &Decl,
    node: TypeNodeId,
    param: DeclId,
) -> Option<(&'static Kind, [Symbol; 2])> {
    let p = &typer.program;
    let TypeNode::Named { path, scope } = p.node(node) else { return None };
    let [root, holder] = p.path(path) else { return None };
    if root.name != Symbol::STD || root.args.is_some() || scope != field.scope || field.init != Init::None {
        return None;
    }
    let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else { return None };
    let args = holder.args?;
    match (typer.library.type_name(k), args.len()) {
        ("std::vector", 1) => {}
        ("std::map", 2) => {
            let TypeNode::Named { path, .. } = p.node(p.list(args).next()?) else { return None };
            let [key] = p.path(path) else { return None };
            Number::named(p.tokens.names.text(key.name))?;
        }
        _ => return None,
    }
    let element = p.list(args).last()?;
    let TypeNode::Named { path, scope } = p.node(element) else { return None };
    let [item] = p.path(path) else { return None };
    let id = match p.find_path(path, scope, &typer.library) {
        Found::Decl(id) => id,
        Found::Nothing if args.len() == 1 => {
            let missing = typer.absent_argument(element)?;
            return Some((&MISSING_ELEMENT, [missing.name, Symbol::NONE]));
        }
        _ => return None,
    };
    let delegate = p.decl(id);
    let depends = |id| {
        let Some(node) = p.decl(id).ty else { return false };
        let ty = match p.node(node) {
            TypeNode::Reference(inner, Binding::Lvalue) => {
                let TypeNode::Const(to) = p.node(inner) else { return false };
                to
            }
            _ => node,
        };
        matches!(p.node(ty), TypeNode::Named { path, scope } if p.find_path(path, scope, &typer.library) == Found::Decl(param))
    };
    (!path.global
        && item.args.is_none()
        && delegate.kind == DeclKind::Delegate
        && delegate.scope == field.scope
        && delegate.at < item.at
        && delegate.templates.is_empty()
        && p.list(delegate.params).any(depends)
        && p.scope_of(field.scope).named(item.name).eq([id])
        && missing_outer_type(typer, item.name)
        && !typer.is_named_outside(item.name))
    .then_some((&HELD_DELEGATE, [field.name, item.name]))
}

fn auto_member(typer: &Typer, class: &Decl, field: &Decl, node: TypeNodeId) -> bool {
    let p = &typer.program;
    let Init::Value(value) = field.init else { return false };
    let head = typer.head_of(field);
    if p.tokens.name(head) != Some(Symbol::AUTO) || !p.tokens.is(typer.token_of(field) + 1, Op::Assign) {
        return false;
    }
    match p.node(node) {
        TypeNode::Pointer(to) if p.node(to) == TypeNode::Auto => {
            typer.token_of(field) == head + 2
                && matches!(p.expr_kind(value), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(1..)))))
        }
        TypeNode::Auto if typer.token_of(field) == head + 1 => match p.expr_kind(value) {
            ExprKind::Lambda(_) => !class.templates.is_empty(),
            ExprKind::Call { .. } | ExprKind::Unary { op: Op::Minus, .. } => true,
            _ => false,
        },
        _ => false,
    }
}

fn selected(typer: &mut Typer, id: DeclId, primary: DeclId, class: DeclId, arg: TypeNodeId) -> bool {
    let p = &typer.program;
    let owner = p.decl(class);
    if primary != class && !owner.templates.is_empty() {
        let Some(param) = single_parameter(p, owner) else { return false };
        let Some(pattern) = owner.arguments.filter(|args| args.len() == 1) else { return false };
        let Some(TypeNode::Pointer(to)) = p.list(pattern).next().map(|ty| p.node(ty)) else { return false };
        let TypeNode::Named { path, scope } = p.node(to) else { return false };
        let TypeNode::Pointer(inner) = p.node(arg) else { return false };
        return !path.global
            && matches!(p.path(path), [name] if name.args.is_none())
            && p.find_path(path, scope, &typer.library) == Found::Decl(param)
            && matches!(p.node(inner), TypeNode::Named { path, .. } if matches!(p.path(path), [one]
                if one.args.is_none() && Number::named(p.tokens.names.text(one.name)).is_some()));
    }
    let TypeNode::Named { path, scope } = p.node(arg) else { return false };
    let known = match p.path(path) {
        [one] => one.args.is_none() && Number::named(p.tokens.names.text(one.name)).is_some(),
        [root, item] if root.name == Symbol::STD && root.args.is_none() && item.args.is_none() => {
            matches!(p.find_path(path, scope, &typer.library), Found::Library(LibraryName::Type(k))
                if typer.library.type_name(k) == "std::string")
        }
        _ => false,
    };
    let ty = typer.declared(id);
    known
        && !typer.is_open(ty)
        && matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Script(chosen), _) if chosen == class)
}

fn candidate(typer: &mut Typer, field: &Decl) -> Option<(DeclId, DeclId, &'static Kind, [Symbol; 2])> {
    let p = &typer.program;
    let scope = p.scope_of(field.scope);
    let class = scope.owner?;
    let owner = p.decl(class);
    if owner.scope != Program::FILE
        || owner.inner != Some(field.scope)
        || owner.constraint.is_some()
        || scope.kind != ScopeKind::Class
        || scope.unsure
        || !scope.opened.is_empty()
        || !p.bases_of(class).is_empty()
        || owner.flags.has(Flags::INCOMPLETE.with(Flags::UNION).with(Flags::INTERFACE).with(Flags::ANONYMOUS))
        || field.flags != Flags::default()
        || !field.templates.is_empty()
    {
        return None;
    }
    let node = field.ty?;
    let mut same = p.scope_of(Program::FILE).named(owner.name);
    let primary = same.next()?;
    let template = p.decl(primary);
    if template.kind != DeclKind::Class || template.constraint.is_some() || template.arguments.is_some() {
        return None;
    }
    let param = single_parameter(p, template)?;
    if class == primary {
        if !same.eq([]) {
            return None;
        }
        let (kind, names) = held_element(typer, field, node, param)?;
        return Some((primary, class, kind, names));
    }
    (same.eq([class])
        && owner.flags.has(Flags::SPECIALIZED)
        && owner.arguments.is_some_and(|args| args.len() == 1)
        && auto_member(typer, owner, field, node)
        && scope.named(Symbol::CONSTRUCTOR).next().is_none())
    .then_some((primary, class, &SPECIAL_AUTO, [owner.name, field.name]))
}

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || !file.opened.is_empty()
        || !typer.is_whole()
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
    {
        return;
    }
    let mut fields = HashMap::default();
    for id in typer.all_decls() {
        let field = *typer.program.decl(id);
        if field.kind != DeclKind::Field || field.live == Live::Discarded {
            continue;
        }
        if let Some((primary, class, kind, names)) = candidate(typer, &field) {
            fields.entry(primary).or_insert((class, kind, names));
        }
    }
    if fields.is_empty() {
        return;
    }
    let p = &typer.program;
    let mut sites = Vec::new();
    for caller in p.scope_of(Program::FILE).decls() {
        let f = p.decl(caller);
        if f.kind != DeclKind::Function
            || f.live != Live::Always
            || !f.templates.is_empty()
            || f.flags.has(Flags::SPECIALIZED)
            || !typer.bodies.contains_key(&caller)
        {
            continue;
        }
        let Some(StmtKind::Block(body)) = f.body.map(|id| p.stmt_kind(id)) else { continue };
        for stmt in p.list(body) {
            let StmtKind::Local(locals) = p.stmt_kind(stmt) else { break };
            let Some(id) = p.list(locals).next().filter(|_| locals.len() == 1) else { continue };
            let local = p.decl(id);
            let Some(TypeNode::Named { path, scope }) = local.ty.map(|ty| p.node(ty)) else { continue };
            let &[name] = p.path(path) else { continue };
            let Some(args) = name.args.filter(|args| args.len() == 1) else { continue };
            let Some(arg) = p.list(args).next() else { continue };
            if local.kind != DeclKind::Variable
                || local.flags != Flags::default()
                || local.live != Live::Always
                || typer.inactive_locals.contains(&id)
                || path.global
                || local.scope != scope
                || std::iter::successors(Some(scope), |&id| p.scope_of(id).parent)
                    .any(|id| p.scope_of(id).unsure || !p.scope_of(id).opened.is_empty())
            {
                continue;
            }
            let Found::Decl(primary) = p.find_path(path, scope, &typer.library) else { continue };
            let Some(&(class, kind, _)) = fields.get(&primary) else { continue };
            let direct = kind != &SPECIAL_AUTO
                && matches!(local.init, Init::Paren(items) if items.len() == 1
                && p.list(items).any(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))));
            if (direct || local.init == Init::None) && p.decl(class).at < name.at {
                sites.push((id, name.at, primary, arg));
            }
        }
    }
    for (id, at, primary, arg) in sites {
        let Some(&(class, kind, names)) = fields.get(&primary) else { continue };
        if selected(typer, id, primary, class, arg) {
            let ty = (kind != &SPECIAL_AUTO).then(|| typer.declared(id));
            typer.refuse(at, kind, Parts { names, types: [ty, None], ..Parts::default() });
            fields.remove(&primary);
        }
    }
}

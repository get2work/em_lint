#[cfg(all(feature = "names", feature = "decl"))]
mod head;

use super::{attributes, classes, kinds, named, typed, CLASS};
use crate::base::{in_span, HashMap, HashSet, LocalCheck};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{
    Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind, Stuck,
};
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, Part, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Number, Owner, QTy};
use crate::model::words::{Op, Symbol};

kinds! {
    NO_SIZE CLASS, "`sizeof` needs a definition of {type} at this point";
    LATE_SPECIALIZATION CLASS, "the specialization of {type} must be declared before this use";
    MISSING_PARAMETER "undeclared", "unknown parameter type `{name}`; this looks like a field initializer in parentheses";
    MISSING_STATIC "undeclared", "{type} declares no member `{name}`";
    DEFERRED_SIZE CLASS, "`sizeof({name})` needs the definition of {type} above this template";
}

enum Completion {
    Defined(DeclId),
    Incomplete,
    LateSpecialization,
}

struct Family {
    primary: DeclId,
    parameter: DeclId,
    full: HashMap<Number, DeclId>,
    pointer: Option<DeclId>,
}

pub(in crate::model) fn parameter(p: &Program, class: &Decl) -> Option<DeclId> {
    let id = p.list(class.templates).next()?;
    let param = p.decl(id);
    if class.templates.len() != 1
        || class.constraint.is_some()
        || param.constraint.is_some()
        || !param.templates.is_empty()
        || param.flags.has(Flags::PACK)
        || param.init != Init::None
    {
        return None;
    }
    match param.kind {
        DeclKind::TypeParameter if param.ty.is_none() => Some(id),
        DeclKind::ValueParameter if number(p, param.ty?).is_some() => Some(id),
        _ => None,
    }
}

fn number(p: &Program, node: TypeNodeId) -> Option<Number> {
    let TypeNode::Named { path, .. } = p.node(node) else { return None };
    let [part] = p.path(path) else { return None };
    if path.global || part.args.is_some() {
        return None;
    }
    scalar(p, part.name)
}

pub(super) fn scalar(p: &Program, name: Symbol) -> Option<Number> {
    let text = p.tokens.names.text(name);
    Number::named(text).filter(|n| n.text() == text && p.scope_of(Program::FILE).named(name).next().is_none())
}

fn record(p: &Program, id: DeclId) -> bool {
    let d = p.decl(id);
    d.kind == DeclKind::Class
        && d.scope == Program::FILE
        && d.constraint.is_none()
        && !d.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::ANONYMOUS).with(Flags::FRIEND))
        && d.live != Live::Discarded
        && p.bases_of(id).is_empty()
        && d.inner.is_none_or(|i| !p.scope_of(i).unsure && p.scope_of(i).opened.is_empty())
}

impl Family {
    fn read(typer: &Typer, primary: DeclId) -> Option<Self> {
        let p = &typer.program;
        let d = p.decl(primary);
        if d.arguments.is_some() || !record(p, primary) || p.completed.contains_key(&primary) {
            return None;
        }
        let param = parameter(p, d)?;
        let mut family = Family { primary, parameter: param, full: HashMap::default(), pointer: None };
        let mut siblings = p.scope_of(Program::FILE).named(d.name);
        if siblings.next()? != primary {
            return None;
        }
        for id in siblings {
            let spec = p.decl(id);
            if !record(p, id)
                || spec.inner.is_none()
                || !spec.flags.has(Flags::SPECIALIZED)
                || spec.at <= d.at
                || p.decl(param).kind != DeclKind::TypeParameter
            {
                return None;
            }
            let list = spec.arguments.filter(|args| args.len() == 1)?;
            let arg = p.list(list).next()?;
            if spec.templates.is_empty() {
                if family.full.insert(number(p, arg)?, id).is_some() {
                    return None;
                }
                continue;
            }
            let param = parameter(p, spec)?;
            if p.decl(param).kind != DeclKind::TypeParameter {
                return None;
            }
            let nested = match p.node(arg) {
                TypeNode::Pointer(inner) if family.pointer.replace(id).is_none() => inner,
                TypeNode::Named { path, scope } => {
                    let [root, container] = p.path(path) else { return None };
                    let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else {
                        return None;
                    };
                    if root.name != Symbol::STD || root.args.is_some() || typer.library.type_name(k) != "std::vector" {
                        return None;
                    }
                    p.list(container.args.filter(|args| args.len() == 1)?).next()?
                }
                _ => return None,
            };
            let TypeNode::Named { path, scope } = p.node(nested) else { return None };
            if path.global
                || !matches!(p.path(path), [one] if one.args.is_none())
                || p.find_path(path, scope, &typer.library) != Found::Decl(param)
            {
                return None;
            }
        }
        Some(family)
    }

    fn select(&self, typer: &Typer, scope: ScopeId, at: u32, arg: Number) -> Option<Completion> {
        let p = &typer.program;
        let primary = p.decl(self.primary);
        if primary.at >= at
            || p.decl(self.parameter).kind != DeclKind::TypeParameter
            || p.find(&[primary.name], false, scope, at, &typer.library) != Found::Decl(self.primary)
        {
            return None;
        }
        let selected = self.full.get(&arg).copied().unwrap_or(self.primary);
        match completed(p, selected) {
            Some(start) if start < at => Some(Completion::Defined(selected)),
            Some(start) if start > at && selected != self.primary && primary.inner.is_none() => {
                Some(Completion::LateSpecialization)
            }
            None if selected == self.primary => Some(Completion::Incomplete),
            _ => None,
        }
    }
}

fn completed(p: &Program, id: DeclId) -> Option<u32> {
    let decl = p.decl(id);
    decl.inner?;
    Some(p.completed.get(&id).copied().unwrap_or(decl.at))
}

fn member(typer: &mut Typer, owner: DeclId, at: u32, kind: &'static Kind, parts: Parts) {
    let before = typer.reports.len();
    typer.refuse(at, kind, parts);
    if let Some(report) = typer.reports.get_mut(before) {
        report.local = Some(LocalCheck::TemplateField { class: typer.program.decl(owner).at, at });
    }
}

fn declaration(typer: &mut Typer, owner: DeclId, field: &Decl) {
    let p = &typer.program;
    let class = p.decl(owner);
    let k = typer.token_of(field);
    let t = &p.tokens;
    if k == 0
        || t.name(k) != Some(field.name)
        || !field.templates.is_empty()
        || field.arguments.is_some()
        || field.constraint.is_some()
        || field.flags.has(Flags::STATIC.with(Flags::BIT_FIELD))
    {
        return;
    }
    if class.arguments.is_none() {
        return;
    }
    if !class.templates.is_empty() && field.kind == DeclKind::Field && field.flags.has(Flags::CONSTEXPR) {
        return member(typer, owner, field.at, &classes::CONSTEXPR_FIELD, named(field.name));
    }
    if !(t.is(k + 1, Op::OpenParen)
        && t.is(k + 3, Op::CloseParen)
        && (t.is(k + 4, Op::Semicolon) || t.is(k + 4, Op::OpenBrace)))
        || !matches!(field.kind, DeclKind::Function | DeclKind::Field)
        || t.name(k - 1).is_none() && !t.is(k - 1, Op::Greater)
    {
        return;
    }
    if field.kind == DeclKind::Field && t.is(k + 4, Op::Semicolon) {
        let Init::Paren(args) = field.init else { return };
        let literal = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(_))));
        if args.len() == 1 && p.list(args).all(literal) {
            member(typer, owner, field.at, &classes::PAREN_VALUE, named(field.name));
        }
    } else if field.kind == DeclKind::Function && !class.templates.is_empty() && field.params.len() == 1 {
        let Some(id) = p.list(field.params).next() else { return };
        let param = p.decl(id);
        let Some(TypeNode::Named { path, scope }) = param.ty.map(|ty| p.node(ty)) else { return };
        let [part] = p.path(path) else { return };
        if param.name == Symbol::NONE
            && part.args.is_none()
            && t.get(k + 2).at == part.at
            && field.body.is_some()
            && t.is(k + 4, Op::OpenBrace)
            && t.name(k + 5) == Some(Symbol::RETURN)
            && t.name(k + 6) == Some(part.name)
            && Number::named(typer.text_of(k - 1)).is_some()
            && p.find_path(path, scope, &typer.library) == Found::Nothing
            && missing_type(typer, field, *part)
        {
            member(typer, owner, field.at, &MISSING_PARAMETER, named(part.name));
        }
    }
}

fn missing_type(typer: &Typer, field: &Decl, part: Part) -> bool {
    let p = &typer.program;
    let text = p.tokens.names.text(part.name);
    !part.name.is_reserved()
        && !text.starts_with("__")
        && Number::named(text).is_none()
        && typer.library.find(text).is_none()
        && typer.decls_named(part.name).all(|d| d.kind == DeclKind::Unsure && d.at == part.at && d.scope == field.scope)
        && p.find(&[part.name], false, Program::FILE, field.at, &typer.library) == Found::Nothing
}

fn missing_parameter(typer: &mut Typer) -> Option<()> {
    let p = &typer.program;
    let [(pos, Stuck::Outside)] = p.stuck[..] else { return None };
    if p.extent != Extent::Whole
        || !p.unread.is_empty()
        || !typer.is_whole()
        || !p
            .scope_of(Program::FILE)
            .named(Symbol::MAIN)
            .any(|id| p.decl(id).kind == DeclKind::Function && p.decl(id).body.is_some())
    {
        return None;
    }
    let t = &p.tokens;
    for field in p.decls.iter().filter(|d| d.kind == DeclKind::Unsure) {
        let k = typer.token_of(field);
        let scope = p.scope_of(field.scope);
        if k < 2
            || !(k - 1..=k + 4).contains(&pos)
            || !t.is(k - 2, Op::OpenBrace)
            || scope.kind != ScopeKind::Class
            || !t.is(k + 1, Op::OpenParen)
            || !t.is(k + 3, Op::CloseParen)
            || !(t.is(k + 4, Op::Semicolon) || t.is(k + 4, Op::OpenBrace))
            || !(t.name(k - 1) == Some(Symbol::VOID) || Number::named(typer.text_of(k - 1)).is_some())
        {
            continue;
        }
        let owner = scope.owner?;
        let class = p.decl(owner);
        let primary = p.scope_of(Program::FILE).named(class.name).next()?;
        let family = Family::read(typer, primary)?;
        if (owner != primary && family.pointer != Some(owner))
            || class.inner != Some(field.scope)
            || class.templates.is_empty()
        {
            return None;
        }
        let missing = t.name(k + 2)?;
        if missing_type(typer, field, Part { name: missing, at: t.get(k + 2).at, args: None }) {
            member(typer, owner, field.at, &MISSING_PARAMETER, named(missing));
        }
        break;
    }
    Some(())
}

fn by_value(
    typer: &mut Typer,
    families: &HashMap<Symbol, Family>,
    id: DeclId,
    owner: Option<DeclId>,
) -> Option<DeclId> {
    let p = &typer.program;
    let d = *p.decl(id);
    if d.flags != Flags::default()
        || d.init != Init::None
        || !d.templates.is_empty()
        || d.live == Live::Discarded
        || !matches!(d.kind, DeclKind::Variable | DeclKind::Field)
        || !p.scope_of(d.scope).named(d.name).eq([id])
    {
        return None;
    }
    let TypeNode::Named { path, scope } = p.node(d.ty?) else { return None };
    let &[part] = p.path(path) else { return None };
    if path.global || scope != d.scope || part.at >= d.at || d.kind == DeclKind::Variable && owner.is_some() {
        return None;
    }
    let Some(args) = part.args else {
        let owner = owner?;
        if p.decl(owner).templates.is_empty() || p.decl(owner).arguments.is_some() {
            return None;
        }
        let Found::Decl(class) = p.find_path(path, scope, &typer.library) else { return None };
        let held = p.decl(class);
        if record(p, class)
            && held.templates.is_empty()
            && held.arguments.is_none()
            && held.at < part.at
            && held.name == part.name
            && p.scope_of(Program::FILE).named(held.name).eq([class])
            && p.tokens.is(typer.token_of(held) + 1, Op::Semicolon)
            && completed(p, class).is_none_or(|at| at > d.at)
        {
            let ty = typer.type_of_class(class);
            member(typer, owner, d.at, &classes::HELD_LATER, typed(ty, d.name));
        }
        return None;
    };
    if args.len() != 1 || owner.is_some_and(|class| !typer.is_plain_class(class)) {
        return None;
    }
    let family = families.get(&part.name)?;
    let arg = p.list(args).next()?;
    if p.decl(family.parameter).kind == DeclKind::ValueParameter {
        let TypeNode::Value(expr) = p.node(arg) else { return None };
        return (owner.is_none()
            && completed(p, family.primary)? < part.at
            && matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(0..)))))
            && p.find_path(path, scope, &typer.library) == Found::Decl(family.primary))
        .then_some(family.primary);
    }
    let n = number(p, arg)?;
    let kind = match family.select(typer, scope, part.at, n)? {
        Completion::Defined(selected) => return owner.is_none().then_some(selected),
        Completion::LateSpecialization => &LATE_SPECIALIZATION,
        Completion::Incomplete => &classes::HELD_LATER,
    };
    let ty = typer.types.class(Owner::Script(family.primary), &[QTy::number(n)]).plain();
    use_site(typer, d.at, kind, typed(ty, d.name));
    None
}

fn query(typer: &Typer, expr: ExprId) -> Option<(ScopeId, u32, u32)> {
    let p = &typer.program;
    if p.expr_kind(expr) != ExprKind::SizeOf {
        return None;
    }
    let scope = *p.homes.get(&expr)?;
    let t = &p.tokens;
    let start = t.at_offset(typer.start(expr));
    let end = t.partner(start + 1)?;
    (t.name(start) == Some(Symbol::SIZEOF) && t.is(start + 1, Op::OpenParen) && t.get(end).end == p.expr_span(expr).end)
        .then_some((scope, start + 2, end))
}

fn immediate_size(p: &Program, f: &Decl) -> Option<ExprId> {
    if f.params.len() == 1 {
        let param = p.decl(p.list(f.params).next()?);
        let Init::Value(value) = param.init else { return None };
        number(p, param.ty?)?;
        return Some(value);
    }
    if !f.params.is_empty() {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(f.body?) else { return None };
    let mut stmts = p.list(list);
    let local = |stmt| {
        let StmtKind::Local(locals) = p.stmt_kind(stmt) else { return None };
        let id = p.list(locals).next()?;
        let d = p.decl(id);
        let Init::Value(expr) = d.init else { return None };
        (locals.len() == 1
            && d.kind == DeclKind::Variable
            && d.flags == Flags::default()
            && !p.scope_of(d.scope).unsure)
            .then_some((id, expr))
    };
    let (id, expr) = local(stmts.next()?)?;
    let ExprKind::Lambda(lambda) = p.expr_kind(expr) else { return None };
    let closure = p.decl(lambda);
    let (_, call) = local(stmts.next()?)?;
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    let [one] = p.path(path) else { return None };
    let StmtKind::Block(body) = p.stmt_kind(closure.body?) else { return None };
    let StmtKind::Return(value) = p.stmt_kind(p.list(body).next()?) else { return None };
    if path.global
        || one.args.is_some()
        || one.name != p.decl(id).name
        || p.decl(id).scope != scope
        || !p.scope_of(scope).named(one.name).eq([id])
        || !args.is_empty()
        || body.len() != 1
        || !closure.inits.is_empty()
        || !closure.params.is_empty()
        || !closure.templates.is_empty()
        || closure.constraint.is_some()
    {
        return None;
    }
    value
}

fn deferred(typer: &mut Typer, expr: ExprId, callee: ExprId, part: Part) -> Option<()> {
    let p = &typer.program;
    let Found::Functions(list) = p.found(callee, &typer.library) else { return None };
    let [target] = list[..] else { return None };
    let f = p.decl(target);
    if f.kind != DeclKind::Function
        || f.scope != Program::FILE
        || f.at >= part.at
        || f.body.is_none()
        || f.arguments.is_some()
        || f.flags != Flags::default()
        || !p.scope_of(Program::FILE).named(part.name).eq([target])
        || p.may_find_by_argument(part.name, None)
        || p.stmts[f.body?.0 as usize].1.end >= part.at
        || !matches!(p.expr_kind(expr), ExprKind::Call { args, .. } if args.is_empty())
    {
        return None;
    }
    let param = parameter(p, f)?;
    if p.decl(param).kind != DeclKind::TypeParameter {
        return None;
    }
    let node = p.list(part.args.filter(|a| a.len() == 1)?).next()?;
    let TypeNode::Named { path, scope } = p.node(node) else { return None };
    let [name] = p.path(path) else { return None };
    let Found::Decl(class) = p.find_path(path, scope, &typer.library) else { return None };
    if path.global
        || name.args.is_some()
        || name.name != p.decl(class).name
        || !typer.is_plain_class(class)
        || !record(p, class)
        || !p.scope_of(Program::FILE).named(name.name).eq([class])
    {
        return None;
    }
    let size = immediate_size(p, f)?;
    let (home, start, end) = query(typer, size)?;
    let token = p.tokens.get(start);
    let completion = completed(p, class)?;
    let name = p.decl(param).name;
    if start + 1 != end
        || p.tokens.name(start) != Some(name)
        || completion <= token.at
        || completion >= part.at
        || p.find(&[name], false, home, token.at, &typer.library) != Found::Decl(param)
    {
        return None;
    }
    let ty = typer.type_of_class(class);
    let args = typer.types.arguments(&[ty]);
    if typer.selected_size_call(target, callee, args) {
        use_site(typer, part.at, &DEFERRED_SIZE, typed(ty, name));
    }
    Some(())
}

pub(super) fn use_site(typer: &mut Typer, at: u32, kind: &'static Kind, parts: Parts) {
    let before = typer.reports.len();
    typer.refuse(at, kind, parts);
    if let Some(report) = typer.reports.get_mut(before) {
        report.local = Some(LocalCheck::ClassUse);
    }
}

fn parameter_argument(typer: &Typer, args: Option<crate::model::syntax::List>, param: DeclId) -> bool {
    let p = &typer.program;
    let Some(args) = args.filter(|a| a.len() == 1) else { return false };
    let Some(TypeNode::Named { path, scope }) = p.list(args).next().map(|id| p.node(id)) else { return false };
    !path.global
        && matches!(p.path(path), [one] if one.args.is_none())
        && p.find_path(path, scope, &typer.library) == Found::Decl(param)
}

enum Use {
    Size,
    Direct(Part),
    Indirect(Part),
}

fn returned_call(typer: &Typer, expr: ExprId, name: Part) -> Option<(ExprId, DeclId, Number)> {
    let (id, callee, n) = typer.scalar_call(expr)?;
    let p = &typer.program;
    let f = p.decl(id);
    let param = parameter(p, f)?;
    if f.kind != DeclKind::Function
        || f.scope != Program::FILE
        || f.flags != Flags::default()
        || f.name != name.name
        || f.arguments.is_some()
        || f.params.len() != 1
        || p.decl(param).kind != DeclKind::TypeParameter
        || p.may_find_by_argument(f.name, None)
        || p.stmts[f.body?.0 as usize].1.end >= name.at
    {
        return None;
    }
    Some((callee, param, n))
}

fn qualified_call(typer: &Typer, expr: ExprId, callee: ExprId, free: bool) -> Option<(ScopeId, Part, Number, Use)> {
    let p = &typer.program;
    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
    if path.global {
        return None;
    }
    let (scope, class, member, instance, direct) = match p.path(path) {
        &[one] if free && one.args.is_none() => {
            let (inner, param, n) = returned_call(typer, expr, one)?;
            let ExprKind::Name { path, scope } = p.expr_kind(inner) else { return None };
            let &[class, member] = p.path(path) else { return None };
            if path.global || !typer.clear_lookup(scope) {
                return None;
            }
            (scope, class, member, Some((param, n)), false)
        }
        &[alias, member] if free && alias.args.is_none() => {
            let Found::Decl(id) = p.find(&[alias.name], false, scope, alias.at, &typer.library) else { return None };
            let d = p.decl(id);
            if d.kind != DeclKind::Alias
                || d.scope != Program::FILE
                || d.at >= alias.at
                || !d.templates.is_empty()
                || !p.scope_of(d.scope).named(alias.name).eq([id])
            {
                return None;
            }
            let TypeNode::Named { path, scope } = p.node(d.ty?) else { return None };
            let &[class] = p.path(path) else { return None };
            if path.global || scope != d.scope {
                return None;
            }
            (scope, class, member, None, false)
        }
        &[class, member] => (scope, class, member, None, true),
        _ => return None,
    };
    if member.args.is_some() || member.at <= class.at {
        return None;
    }
    let n = if let Some((param, n)) = instance {
        parameter_argument(typer, class.args, param).then_some(n)?
    } else {
        number(p, p.list(class.args.filter(|list| list.len() == 1)?).next()?)?
    };
    Some((scope, class, n, if direct { Use::Direct(member) } else { Use::Indirect(member) }))
}

fn operation(
    typer: &mut Typer,
    families: &HashMap<Symbol, Family>,
    expr: ExprId,
    statement: bool,
    free: bool,
) -> Option<()> {
    let p = &typer.program;
    let (scope, name, at, n, usage) = match p.expr_kind(expr) {
        ExprKind::SizeOf if free => {
            let (scope, k, end) = query(typer, expr)?;
            let t = &p.tokens;
            if k + 4 != end || !t.is(k + 1, Op::Less) || !t.is(k + 3, Op::Greater) {
                return None;
            }
            (scope, t.name(k)?, t.get(k).at, scalar(p, t.name(k + 2)?)?, Use::Size)
        }
        ExprKind::Call { callee, args } => {
            if statement && free && args.is_empty() {
                let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
                if let &[one] = p.path(path) {
                    if !path.global && one.args.is_some() {
                        return deferred(typer, expr, callee, one);
                    }
                }
            }
            if families.is_empty() {
                return None;
            }
            let (scope, class, n, usage) = qualified_call(typer, expr, callee, free)?;
            (scope, class.name, class.at, n, usage)
        }
        _ => return None,
    };
    let family = families.get(&name)?;
    let (site, kind, item) = match (family.select(typer, scope, at, n)?, usage) {
        (Completion::Incomplete, Use::Size) => (typer.start(expr), &NO_SIZE, name),
        (Completion::LateSpecialization, Use::Size | Use::Direct(_)) => (typer.start(expr), &LATE_SPECIALIZATION, name),
        (selected, usage) if free && !family.full.is_empty() && p.decl(family.primary).inner.is_none() => {
            let member = match (selected, usage) {
                (Completion::Incomplete, Use::Indirect(member)) => member,
                (Completion::Defined(id), Use::Direct(member) | Use::Indirect(member))
                    if p.scope_of(p.decl(id).inner?).named(member.name).next().is_none() =>
                {
                    member
                }
                _ => return None,
            };
            if member.name.is_reserved() || member.name == name || p.may_find_by_argument(member.name, None) {
                return None;
            }
            (member.at, &MISSING_STATIC, member.name)
        }
        _ => return None,
    };
    let ty = typer.types.class(Owner::Script(family.primary), &[QTy::number(n)]).plain();
    let before = typer.reports.len();
    use_site(typer, site, kind, typed(ty, item));
    if kind == &MISSING_STATIC {
        typer.mark_statement(before, site);
    }
    Some(())
}

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if !file.opened.is_empty() || !file.decls().any(|id| !p.decl(id).templates.is_empty()) {
        return;
    }
    if !classes::checks_formed_fields(typer) {
        missing_parameter(typer);
        return;
    }
    let mut families = HashMap::default();
    let mut owners = HashSet::default();
    let mut functions = false;
    #[cfg(all(feature = "names", feature = "decl"))]
    let (mut heads, mut packs) = (Vec::new(), HashMap::default());
    for id in file.decls() {
        let d = p.decl(id);
        #[cfg(all(feature = "names", feature = "decl"))]
        if let Some(issue @ (_, kind, _)) = head::check(typer, id) {
            if kind == &head::UNEXPANDED {
                packs.insert(d.name, (id, issue));
            } else {
                heads.push((d.at, issue));
            }
        }
        if d.templates.is_empty() {
            continue;
        }
        functions |= d.kind == DeclKind::Function;
        if d.kind != DeclKind::Class {
            continue;
        }
        if let Some(family) = Family::read(typer, id) {
            owners.insert(id);
            owners.extend(family.full.values().copied());
            owners.extend(family.pointer);
            families.insert(d.name, family);
        }
    }
    #[cfg(all(feature = "names", feature = "decl"))]
    for (target, issue) in heads {
        head::report(typer, target, issue);
    }
    if families.is_empty() && !functions {
        return;
    }
    for id in typer.all_decls() {
        let p = &typer.program;
        let d = *p.decl(id);
        let home = p.scope_of(d.scope);
        if home.unsure || !home.opened.is_empty() || d.live == Live::Discarded {
            continue;
        }
        let free = d.scope == Program::FILE;
        if !free {
            let Some(owner) = home.owner.filter(|_| home.kind == ScopeKind::Class) else { continue };
            if owners.contains(&owner) {
                if p.decl(owner).inner != Some(d.scope) {
                    continue;
                }
                declaration(typer, owner, &d);
                by_value(typer, &families, id, Some(owner));
                continue;
            }
            if !typer.is_plain_class(owner) || !record(p, owner) {
                continue;
            }
            if d.kind == DeclKind::Field {
                by_value(typer, &families, id, Some(owner));
                continue;
            }
        }
        if d.kind != DeclKind::Function
            || d.live != Live::Always
            || !d.templates.is_empty()
            || d.arguments.is_some()
            || d.constraint.is_some()
            || d.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || !typer.bodies.contains_key(&id)
        {
            continue;
        }
        let Some(StmtKind::Block(body)) = d.body.map(|b| p.stmt_kind(b)) else { continue };
        for index in body.start..body.end {
            let p = &typer.program;
            let stmt = p.lists[index as usize];
            let (kind, span) = p.stmts[stmt as usize];
            if in_span(typer.after_exits(), span.start as usize) {
                break;
            }
            #[cfg(all(feature = "names", feature = "decl"))]
            if free && !packs.is_empty() && d.flags == Flags::default() {
                if let Some((target, issue)) = head::called_pack(typer, &mut packs, kind) {
                    head::report(typer, target, issue);
                }
            }
            match kind {
                StmtKind::Local(locals) if locals.len() == 1 => {
                    let p = &typer.program;
                    let Some(var) = p.list(locals).next() else { break };
                    let local = p.decl(var);
                    let block = p.scope_of(local.scope);
                    if local.live != Live::Always
                        || local.kind != DeclKind::Variable
                        || typer.inactive_locals.contains(&var)
                        || block.kind != ScopeKind::Block
                        || block.unsure
                        || !block.opened.is_empty()
                    {
                        continue;
                    }
                    if let Init::Value(value) = local.init {
                        operation(typer, &families, value, false, free);
                    } else if free {
                        let at = local.at;
                        let Some(class) = by_value(typer, &families, var, None) else { continue };
                        if let std::collections::hash_map::Entry::Vacant(site) = typer.formed_objects.entry(class) {
                            site.insert(at);
                            if typer.program.decl(class).arguments.is_none() {
                                attributes::formed_layout(typer, class, var);
                            }
                        }
                    }
                }
                StmtKind::Expr(expr) => {
                    operation(typer, &families, expr, true, free);
                }
                StmtKind::Return(Some(expr)) => {
                    operation(typer, &families, expr, false, free);
                    break;
                }
                _ => break,
            }
        }
    }
}

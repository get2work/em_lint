mod storage;

use super::{attributes, classes, declarations, formation, kinds, operators, DECLARATION};
use crate::base::{HashMap, HashSet, LocalCheck, Obligation};
use crate::model::problem::{Kind, Parts, Problem, Report};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprKind, StmtId, StmtKind, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::Number;
use crate::model::words::{Op, Symbol};

kinds! {
    GUIDE DECLARATION, "a deduction guide for `{name2}` must be named `{name2}`, not `{name}`";
    CAPTURE "scope", "`{name}` is not captured by this lambda; it is a local of the enclosing function";
}

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    if p.extent != Extent::Whole
        || !p.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
        || !typer.is_whole()
    {
        return;
    }
    let clean = p.stuck.is_empty() && p.unread.is_empty();
    let mut sites = HashMap::default();
    let mut has_attributes = false;
    for (index, report) in typer.reports.iter().enumerate() {
        if let Some((name, kind)) = candidate(typer, report) {
            if clean
                || p.unread.is_empty()
                    && p.stuck.len() == 1
                    && (kind == &classes::PLAIN_INITS || kind == &declarations::NAMESPACE_LOCAL)
            {
                has_attributes |= kind == &attributes::LAYOUT
                    || kind == &attributes::UNKNOWN
                    || kind == &attributes::FUNCTION_NO_OPERAND;
                sites.insert(name, (index, kind));
            }
        }
    }
    if clean {
        storage::check(typer);
    }
    let used = if has_attributes { partial_uses(typer) } else { HashSet::default() };
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.kind == DeclKind::Class && decl.scope == Program::FILE && !decl.templates.is_empty() {
            if let Some((at, parts)) = guide(typer, &decl) {
                emit(typer, Obligation::Guide, decl.at, at, at, &GUIDE, parts);
            }
        }
        if clean
            && decl.kind == DeclKind::Function
            && decl.params.len() == 1
            && typer.program.tokens.names.text(decl.name) == "set"
        {
            if let Some((owner, target, at, name)) = setter_capture(typer, &decl) {
                emit(typer, Obligation::SetterCapture, owner, target, at, &CAPTURE, super::named(name));
            }
        }
        if let Some(&(index, kind)) = sites.get(&decl.at) {
            let report = typer.reports[index];
            if let Some((part, owner)) = declaration(typer, &decl, report.at, kind, &used) {
                typer.reports[index].local = Some(LocalCheck::Syntax { part, owner, target: decl.at, at: report.at });
            }
        }
    }
}

fn emit(typer: &mut Typer, part: Obligation, owner: u32, target: u32, at: u32, kind: &'static Kind, parts: Parts) {
    let before = typer.reports.len();
    typer.refuse(at, kind, parts);
    if let Some([report]) = typer.reports.get_mut(before..) {
        report.local = Some(LocalCheck::Syntax { part, owner, target, at });
    }
}

fn candidate(typer: &Typer, report: &Report) -> Option<(u32, &'static Kind)> {
    let Problem::Other { kind, parts } = report.problem else { return None };
    if report.local.is_some() || report.in_instance || report.live != Live::Always {
        return None;
    }
    let tokens = &typer.program.tokens;
    let at = report.at;
    let target = if [
        &operators::PARAMETERS,
        &operators::DEFAULT,
        &operators::STATIC_MEMBER,
        &classes::MUTABLE_FIELD,
        &classes::CONSTRUCTOR_RESULT,
        &classes::PLAIN_INITS,
        &declarations::PARAMETER_REUSED,
        &declarations::NAMESPACE_LOCAL,
    ]
    .contains(&kind)
    {
        at
    } else if [
        &declarations::WORD_TWICE,
        &declarations::CONSTEXPR_AND_CONSTEVAL,
        &declarations::CONSTINIT_AND_CONSTEXPR,
    ]
    .contains(&kind)
    {
        tokens.get(tokens.at_offset(at) + 2).at
    } else if [&attributes::UNKNOWN, &attributes::LAYOUT, &attributes::FUNCTION_NO_OPERAND, &attributes::NO_OPERAND]
        .contains(&kind)
    {
        let head = tokens.at_offset(at);
        let before = tokens.get(head.checked_sub(1)?).end as usize;
        let gap = tokens.source.get(before..tokens.get(head).at as usize)?.trim();
        let inside = gap.strip_prefix("[[")?.strip_suffix("]]")?;
        let name = tokens.names.text(parts.names[0]);
        let value = inside.strip_prefix(name)?.trim();
        let operand = value.strip_prefix('(').and_then(|s| s.strip_suffix(')'));
        if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || if kind == &attributes::UNKNOWN || kind == &attributes::LAYOUT {
                !value.is_empty()
            } else {
                !operand.is_some_and(|s| super::decimal(s.trim()).is_some())
            }
        {
            return None;
        }
        tokens.get(head + 1).at
    } else if kind == &classes::OUTSIDE_WORD && parts.names == [Symbol::CONSTRUCTOR, Symbol::EXPLICIT] {
        let k = tokens.at_offset(at);
        if tokens.name(k) == Some(Symbol::EXPLICIT) {
            tokens.get(k + 3).at
        } else {
            at
        }
    } else {
        return None;
    };
    Some((target, kind))
}

fn declaration(typer: &Typer, decl: &Decl, at: u32, kind: &Kind, used: &HashSet<DeclId>) -> Option<(Obligation, u32)> {
    let p = &typer.program;
    let tokens = &p.tokens;
    let scope = p.scope_of(decl.scope);
    if scope.unsure
        || decl.name == Symbol::NONE
        || decl.flags.has(Flags::FRIEND.with(Flags::VARIADIC))
        || !decl.templates.is_empty()
        || decl.arguments.is_some()
        || decl.constraint.is_some()
    {
        return None;
    }
    let name = typer.token_of(decl);
    let head = typer.head_of(decl);
    let site = tokens.at_offset(at);
    let specs =
        [&declarations::WORD_TWICE, &declarations::CONSTEXPR_AND_CONSTEVAL, &declarations::CONSTINIT_AND_CONSTEXPR]
            .contains(&kind)
            && site == head + 1
            && name == site + 2
            && Number::named(typer.text_of(name - 1)).is_some();
    if scope.kind == ScopeKind::Class {
        let class = scope.owner?;
        let owner = p.decl(class);
        let (open, close) = typer.class_body(class)?;
        let body = tokens.get(open).at;
        if kind == &classes::OUTSIDE_WORD {
            return (decl.kind == DeclKind::Constructor
                && typer.is_plain_class(class)
                && owner.scope == Program::FILE
                && decl.body.is_some()
                && close < head
                && tokens.name(head) == Some(Symbol::EXPLICIT)
                && name == head + 3
                && tokens.name(head + 1) == Some(owner.name)
                && tokens.is(head + 2, Op::Scope)
                && tokens.name(name) == Some(owner.name)
                && tokens.is(name + 1, Op::OpenParen))
            .then_some((Obligation::QualifiedConstructor, body));
        }
        if !(open < name && name < close) || typer.is_qualified(decl) {
            return None;
        }
        if kind == &attributes::FUNCTION_NO_OPERAND {
            return (decl.kind == DeclKind::Function
                && decl.body.is_some()
                && owner.scope == Program::FILE
                && !owner.templates.is_empty()
                && (owner.arguments.is_none() || used.contains(&class))
                && site == head
                && name == head + 1)
                .then_some((Obligation::MethodAttribute, body));
        }
        if !typer.is_plain_class(class) || p.scope_of(owner.scope).kind != ScopeKind::Block {
            return None;
        }
        let member = match decl.kind {
            DeclKind::Operator(op) => {
                tokens.name(name) == Some(Symbol::OPERATOR)
                    && tokens.is(name + 1, op)
                    && tokens.is(name + 2, Op::OpenParen)
                    && (kind == &operators::PARAMETERS
                        || kind == &operators::DEFAULT
                        || kind == &operators::STATIC_MEMBER && op == Op::Assign)
            }
            DeclKind::Function => {
                kind == &classes::CONSTRUCTOR_RESULT && decl.name == owner.name
                    || kind == &classes::PLAIN_INITS
                        && typer.tail_of(decl).is_some_and(|(_, colon)| {
                            tokens.is(colon, Op::Colon)
                                && tokens.is(colon + 2, Op::OpenParen)
                                && tokens.partner(colon + 2).is_some_and(|end| tokens.is(end + 1, Op::OpenBrace))
                                && p.stuck.iter().all(|&(at, _)| at == colon)
                        })
                    || specs
            }
            DeclKind::Field => kind == &classes::MUTABLE_FIELD,
            _ => false,
        };
        return member.then_some((Obligation::Member, body));
    }
    if scope.kind != ScopeKind::Block || tokens.name(name) != Some(decl.name) {
        return None;
    }
    let mut scope = scope;
    while scope.kind == ScopeKind::Block && !scope.unsure {
        scope = p.scope_of(scope.parent?);
    }
    let id = scope.owner?;
    let function = p.decl(id);
    if scope.kind != ScopeKind::Function || scope.unsure || function.constraint.is_some() {
        return None;
    }
    let open = match function.kind {
        DeclKind::Function => tokens.partner(function.tokens?.1)?,
        DeclKind::Lambda => tokens.at_offset(p.stmts[function.body?.0 as usize].1.start),
        _ => return None,
    };
    if !tokens.is(open, Op::OpenBrace) || open >= site || tokens.partner(open)? <= name {
        return None;
    }
    let part = match decl.kind {
        DeclKind::Variable if specs => Obligation::Specifiers,
        DeclKind::Variable if kind == &declarations::PARAMETER_REUSED => {
            let mut params = p.list::<DeclId>(function.templates);
            if !params.any(|id| p.decl(id).name == decl.name && p.decl(id).at < decl.at) {
                return None;
            }
            Obligation::ParameterName
        }
        DeclKind::Variable
            if (kind == &attributes::UNKNOWN || kind == &attributes::LAYOUT)
                && site == head
                && name == head + 1
                && Number::named(typer.text_of(head)).is_some() =>
        {
            if kind == &attributes::LAYOUT {
                return used.contains(&id).then_some((Obligation::LayoutAttribute, tokens.get(open).at));
            }
            let home = p.scope_of(function.scope);
            if function.kind == DeclKind::Lambda && home.kind == ScopeKind::Class {
                let close = tokens.partner(open)?;
                if !function.inits.is_empty()
                    || !function.params.is_empty()
                    || !tokens.is(close + 1, Op::OpenParen)
                    || !tokens.is(close + 2, Op::CloseParen)
                    || !tokens.is(close + 3, Op::Semicolon)
                    || !used.contains(&home.owner?) && tokens.name(head.checked_sub(2)?) != Some(Symbol::DEFER)
                {
                    return None;
                }
            }
            Obligation::StatementAttribute
        }
        DeclKind::Class
            if kind == &attributes::NO_OPERAND
                && decl.flags.has(Flags::UNION)
                && tokens.name(site) == Some(Symbol::UNION) =>
        {
            Obligation::UnionAttribute
        }
        DeclKind::Namespace
            if kind == &declarations::NAMESPACE_LOCAL
                && tokens.is(name + 1, Op::OpenBrace)
                && tokens.name(head) == Some(Symbol::NAMESPACE)
                && name == head + 1
                && p.stuck
                    .iter()
                    .all(|&(at, _)| name + 1 < at && tokens.partner(name + 1).is_some_and(|end| at < end)) =>
        {
            Obligation::Namespace
        }
        _ => return None,
    };
    Some((part, tokens.get(open).at))
}

fn guide(typer: &Typer, class: &Decl) -> Option<(u32, Parts)> {
    let p = &typer.program;
    let tokens = &p.tokens;
    let file = p.scope_of(Program::FILE);
    let name = typer.token_of(class);
    if class.templates.len() != 1
        || class.arguments.is_some()
        || class.constraint.is_some()
        || class.flags.has(Flags::INCOMPLETE.with(Flags::SPECIALIZED))
        || !file.opened.is_empty()
        || !tokens.is(name + 1, Op::OpenBrace)
        || p.scope_of(class.inner?).unsure
        || p.decl(p.list(class.templates).next()?).kind != DeclKind::TypeParameter
    {
        return None;
    }
    let end = tokens.partner(name + 1)?;
    if !tokens.is(end + 1, Op::Semicolon) || tokens.name(end + 2) != Some(Symbol::TEMPLATE) {
        return None;
    }
    let k = end + 7;
    let parameter = tokens.name(k - 2)?;
    let written = tokens.name(k)?;
    let at = tokens.get(k).at;
    if parameter.is_reserved()
        || written.is_reserved()
        || written == class.name
        || written == parameter
        || class.name == parameter
        || !tokens.is(k - 4, Op::Less)
        || !matches!(tokens.name(k - 3), Some(Symbol::TYPENAME | Symbol::CLASS))
        || !tokens.is(k - 1, Op::Greater)
        || !tokens.is(k + 1, Op::OpenParen)
        || tokens.name(k + 2) != Some(parameter)
        || !tokens.is(k + 3, Op::CloseParen)
        || !tokens.is(k + 4, Op::Arrow)
        || tokens.name(k + 5) != Some(class.name)
        || !tokens.is(k + 6, Op::Less)
        || tokens.name(k + 7) != Some(parameter)
        || !tokens.is(k + 8, Op::Greater)
        || !tokens.is(k + 9, Op::Semicolon)
        || typer.library.find(tokens.names.text(written)).is_some()
        || file.named(written).any(|id| p.decl(id).kind != DeclKind::Unsure || p.decl(id).at != at)
        || file.named(class.name).any(|id| p.decl(id).at != class.at && p.decl(id).at != tokens.get(k + 5).at)
    {
        return None;
    }
    Some((at, Parts { names: [written, class.name], ..Parts::default() }))
}

fn setter_capture(typer: &Typer, setter: &Decl) -> Option<(u32, u32, u32, Symbol)> {
    let p = &typer.program;
    let tokens = &p.tokens;
    let param = p.list(setter.params).next()?;
    let argument = p.decl(param);
    if argument.at != setter.at
        || setter.live != Live::Always
        || argument.kind != DeclKind::Parameter
        || Some(argument.scope) != setter.inner
    {
        return None;
    }
    let scope = p.scope_of(setter.scope);
    let class = scope.owner?;
    let word = typer.token_of(setter);
    let property = word.checked_sub(2)?;
    let mut fields = scope.named(tokens.name(property)?);
    let field = p.decl(fields.next()?);
    if !typer.is_plain_class(class)
        || p.decl(class).scope != Program::FILE
        || fields.next().is_some()
        || field.kind != DeclKind::Property
        || field.at != tokens.get(property).at
        || !field.flags.has(Flags::NO_GETTER)
        || !tokens.is(property + 1, Op::OpenBrace)
        || !tokens.is(word + 1, Op::OpenBrace)
        || tokens.partner(word + 1)? + 1 != tokens.partner(property + 1)?
    {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(setter.body?) else { return None };
    let mut statements = p.list(list).map(|stmt| p.stmt_kind(stmt));
    let StmtKind::Local(locals) = statements.next()? else { return None };
    let declared = p.list(locals).next()?;
    let local = p.decl(declared);
    let Init::Value(value) = local.init else { return None };
    let ExprKind::Lambda(id) = p.expr_kind(value) else { return None };
    let lambda = p.decl(id);
    let start = typer.token_of(lambda);
    if locals.len() != 1
        || p.node(local.ty?) != TypeNode::Auto
        || local.name == argument.name
        || !lambda.inits.is_empty()
        || !lambda.params.is_empty()
        || !lambda.templates.is_empty()
        || !tokens.is(start, Op::OpenBracket)
        || !tokens.is(start + 1, Op::CloseBracket)
        || !tokens.is(start + 2, Op::OpenParen)
        || !tokens.is(start + 3, Op::CloseParen)
        || !tokens.is(start + 4, Op::OpenBrace)
        || tokens.name(start + 5) != Some(Symbol::RETURN)
        || !tokens.is(start + 7, Op::Semicolon)
        || tokens.partner(start + 4)? != start + 8
    {
        return None;
    }
    let StmtKind::Expr(assignment) = statements.next()? else { return None };
    let ExprKind::Assign { op: Op::Assign, value: call, .. } = p.expr_kind(assignment) else { return None };
    let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
    if !args.is_empty() || p.found(callee, &typer.library) != Found::Decl(declared) {
        return None;
    }
    let StmtKind::Block(body) = p.stmt_kind(lambda.body?) else { return None };
    let StmtKind::Return(Some(read)) = p.stmt_kind(p.list::<StmtId>(body).next()?) else { return None };
    let at = tokens.get(start + 6).at;
    (tokens.name(start + 6) == Some(argument.name)
        && typer.start(read) == at
        && p.found(read, &typer.library) == Found::Decl(param))
    .then_some((tokens.get(word + 1).at, lambda.at, at, argument.name))
}

fn partial_uses(typer: &mut Typer) -> HashSet<DeclId> {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let mut used = HashSet::default();
    if !file.opened.is_empty() {
        return used;
    }
    let mut calls = Vec::new();
    for caller in file.decls() {
        let function = p.decl(caller);
        if function.kind != DeclKind::Function
            || function.live != Live::Always
            || !function.templates.is_empty()
            || function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::SPECIALIZED)
            || !typer.bodies.contains_key(&caller)
        {
            continue;
        }
        let Some(StmtKind::Block(list)) = function.body.map(|body| p.stmt_kind(body)) else { continue };
        let mut statements = p.list(list).map(|id| p.stmt_kind(id));
        let Some(StmtKind::Local(locals)) = statements.next() else { continue };
        let Some(object) = p.list(locals).next().filter(|_| locals.len() == 1) else { continue };
        let Some(id) = pointer_partial(typer, object) else { continue };
        used.insert(id);
        let Some(StmtKind::Expr(expr)) = statements.next() else { continue };
        let ExprKind::Call { callee, .. } = p.expr_kind(expr) else { continue };
        let ExprKind::Member { base, arrow: false, .. } = p.expr_kind(callee) else { continue };
        if p.found(base, &typer.library) == Found::Decl(object) {
            calls.push(expr);
        }
    }
    if !calls.is_empty() {
        used.extend(crate::model::typer::specialization::selected_methods(typer, calls));
    }
    used
}

fn pointer_partial(typer: &Typer, object: DeclId) -> Option<DeclId> {
    let p = &typer.program;
    let local = p.decl(object);
    let TypeNode::Named { path, scope } = p.node(local.ty?) else { return None };
    let [name] = p.path(path) else { return None };
    let args = name.args.filter(|args| args.len() == 1)?;
    let TypeNode::Pointer(inner) = p.node(p.list(args).next()?) else { return None };
    let TypeNode::Named { path: number, .. } = p.node(inner) else { return None };
    let [one] = p.path(number) else { return None };
    Number::named(p.tokens.names.text(one.name))?;
    let mut classes = p.scope_of(Program::FILE).named(name.name);
    let primary = classes.next()?;
    let class = classes.next()?;
    let owner = p.decl(class);
    let list = owner.arguments.filter(|list| list.len() == 1)?;
    let TypeNode::Pointer(to) = p.node(p.list(list).next()?) else { return None };
    let TypeNode::Named { path: arg, scope: home } = p.node(to) else { return None };
    let first = formation::parameter(p, p.decl(primary))?;
    let param = formation::parameter(p, owner)?;
    (local.kind == DeclKind::Variable
        && local.live == Live::Always
        && local.init == Init::None
        && !number.global
        && one.args.is_none()
        && !arg.global
        && matches!(p.path(arg), [part] if part.args.is_none())
        && !p.scope_of(scope).unsure
        && !p.scope_of(owner.inner?).unsure
        && p.decl(primary).at < owner.at
        && local.scope == scope
        && local.flags == Flags::default()
        && !path.global
        && !typer.inactive_locals.contains(&object)
        && classes.next().is_none()
        && p.decl(primary).kind == DeclKind::Class
        && p.decl(primary).arguments.is_none()
        && p.decl(first).kind == DeclKind::TypeParameter
        && owner.at < name.at
        && owner.kind == DeclKind::Class
        && owner.flags.has(Flags::SPECIALIZED)
        && p.decl(param).kind == DeclKind::TypeParameter
        && p.bases_of(class).is_empty()
        && p.find_path(path, scope, &typer.library) == Found::Decl(primary)
        && p.find_path(arg, home, &typer.library) == Found::Decl(param))
    .then_some(class)
}

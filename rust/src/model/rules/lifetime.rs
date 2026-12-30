use super::{forwarded, kinds, named, operators, typed};
use crate::base::{in_span, merge_spans, span_index, HashSet, SpanIndex};
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    LOCAL_REFERENCE "return", "`{name}` ends with this function, so no reference to it can be returned";
    LOCAL_ADDRESS "return", "`{name}` ends with this function, so its address cannot be returned";
    KEY_REFERENCE "return", "the compiler takes `{name}` here for a constant of the host; write `this->{name}`";
    STATIC_REFERENCE "return", "the compiler takes `{name}` here for a constant of the host, not the static field";
    CONSTANT_REFERENCE "return", "the compiler takes `{name}` here for a constant of the host, not a reference to the field";
    CAPTURED "return", "this lambda keeps a reference to `{name}`, which ends with this function";
    BARE "return", "non-void function `{name}` must return a value";
    DIFFERENT "return", "this returns {type}, but an earlier `return` gives {type2}";
}

pub(super) fn function(typer: &mut Typer, id: DeclId, body: StmtId) {
    let decl = *typer.program.decl(id);
    let is_function = matches!(decl.kind, DeclKind::Function | DeclKind::Lambda);
    let Some(result) = decl.ty.map(|ty| typer.program.node(ty)) else { return };
    let kind = if matches!(result, TypeNode::Auto) {
        None
    } else {
        let ty = typer.declared(id);
        (!typer.types.is_open(ty)).then_some(typer.types.kind(ty.id))
    };
    if result == TypeNode::Auto || decl.flags.has(Flags::FRIEND) && matches!(kind, Some(TyKind::Number(_))) {
        bare_return(typer, &decl, body, result == TypeNode::Auto);
    }
    let of_auto =
        matches!(result, TypeNode::Reference(to, Binding::Lvalue) if typer.program.node(to) == TypeNode::Auto);
    let (by_reference, target) = match kind {
        Some(TyKind::Reference(_, Binding::Lvalue)) => (true, None),
        None if of_auto => (true, None),
        Some(TyKind::Reference(_, Binding::Rvalue)) if is_function => return moved_local(typer, body),
        Some(TyKind::Pointer(to)) if is_function => (false, Some(to).filter(|&to| is_object(typer, to))),
        _ => (false, None),
    };
    if !by_reference && target.is_none() && !matches!(result, TypeNode::Auto) {
        return;
    }
    // In `decltype(m)` the compiler takes `m` for the constant as well.
    let end = typer.program.stmts[body.0 as usize].1.end;
    let is_called_here = typer.program.tokens.is(typer.program.tokens.at_offset(end), Op::OpenParen);
    let written = decl.kind != DeclKind::Lambda || matches!(result, TypeNode::Reference(..)) && !is_called_here;
    let mut returns = Vec::new();
    let whole = collect(typer, body, &mut returns);
    if matches!(result, TypeNode::Auto) {
        for &value in returns.iter().filter(|_| is_function) {
            closure(typer, id, value);
        }
        if whole {
            let before = typer.reports.len();
            different(typer, &returns);
            if let [_, second] = returns[..] {
                let p = &typer.program;
                let numbers =
                    returns.iter().all(|&v| matches!(p.expr_kind(v), ExprKind::Literal(Literal::Number(_, Some(_)))));
                if decl.kind == DeclKind::Function
                    && numbers
                    && matches!(p.stmt_kind(body), StmtKind::Block(list) if list.len() == 2
                        && p.list(list).all(|s| matches!(p.stmt_kind(s), StmtKind::Return(Some(_)))))
                {
                    typer.mark_body(before, Some(id), typer.start(second));
                }
            }
        }
        return;
    }
    if let (Some(to), &[value]) = (target, returns.as_slice()) {
        if let Some(name) = pointer_origin(typer, &decl, body, value, to) {
            typer.refuse(typer.start(value), &LOCAL_ADDRESS, named(name));
            return;
        }
    }
    for value in returns {
        if let Some(TyKind::Reference(to, Binding::Lvalue)) = kind {
            if let Some(name) = constant_field(typer, &decl, value, to) {
                typer.refuse(typer.start(value), &CONSTANT_REFERENCE, self::named(name));
                continue;
            }
        }
        let named = match typer.program.expr_kind(value) {
            ExprKind::Name { .. } if by_reference => value,
            ExprKind::Unary { op: Op::Amp, value, .. } if !by_reference => value,
            ExprKind::Conditional { yes, no, .. } if !by_reference && is_function => {
                addresses(typer, value, [yes, no], target);
                continue;
            }
            ExprKind::Conditional { .. } if by_reference && decl.kind == DeclKind::Operator(Op::Index) => {
                let every = operators::is_key_in_every_arm(typer, value);
                if let Some(name) = operators::key_choice(typer, value).filter(|_| every) {
                    typer.refuse(typer.start(value), &KEY_REFERENCE, self::named(name));
                }
                continue;
            }
            _ if by_reference && is_function => {
                let span = typer.program.expr_span(value);
                let key = operators::key_choice(typer, value).or_else(|| {
                    let TyKind::Reference(to, Binding::Lvalue) = kind? else { return None };
                    optional_key(typer, value, to)
                });
                if let Some(name) = key {
                    typer.refuse(span.start, &KEY_REFERENCE, self::named(name));
                    continue;
                }
                if let Some(name) = part_of_local(typer, value).filter(|_| !typer.reported_in(span.start, span.end)) {
                    typer.refuse(span.start, &LOCAL_REFERENCE, self::named(name));
                }
                continue;
            }
            _ => continue,
        };
        let writable_number = matches!(kind, Some(TyKind::Reference(to, Binding::Lvalue))
            if !to.constant && matches!(typer.types.kind(to.id), TyKind::Number(_)));
        let key = if writable_number && decl.kind == DeclKind::Function {
            operators::key_choice(typer, named)
        } else {
            operators::is_key_field(typer, named)
        };
        if let Some(name) = key.filter(|_| by_reference && written) {
            let kind = if operators::is_static_field(typer, named) { &STATIC_REFERENCE } else { &KEY_REFERENCE };
            typer.refuse(typer.start(value), kind, self::named(name));
            continue;
        }
        if decl.kind == DeclKind::Lambda && is_reference(typer, named) {
            continue;
        }
        if !is_function {
            let free = decl.templates.is_empty() && typer.program.scope_of(decl.scope).kind == ScopeKind::File;
            if writable_number && free && matches!(decl.kind, DeclKind::Operator(_)) {
                let Some((parameter, ty)) = local(typer, named) else { continue };
                let Some(class) = typer.plain_class(ty) else { continue };
                if parameter.kind != DeclKind::Parameter || !typer.program.bases_of(class).is_empty() {
                    continue;
                }
                let span = typer.program.expr_span(value);
                let conversions = typer.conversions(ty);
                if typer.is_plain_class(class)
                    && conversions.complete
                    && conversions.list.is_empty()
                    && !typer.reported_in(span.start, span.end)
                {
                    typer.refuse(span.start, &LOCAL_REFERENCE, self::named(parameter.name));
                }
            }
            continue;
        }
        if !by_reference && matches!(typer.program.expr_kind(named), ExprKind::Member { .. }) {
            let (span, ty) = (typer.program.expr_span(value), typer.quiet(named).ty);
            let kept = target.is_some_and(|target| target.id == ty.id)
                && !has_own_address(typer, ty)
                && !typer.reported_in(span.start, span.end);
            if let Some(name) = part_of_local(typer, named).filter(|_| kept) {
                typer.refuse(span.start, &LOCAL_ADDRESS, self::named(name));
            }
            continue;
        }
        if by_reference {
            if let Some(name) = referred_local(typer, named) {
                let span = typer.program.expr_span(value);
                if !typer.reported_in(span.start, span.end) {
                    typer.refuse(span.start, &LOCAL_REFERENCE, self::named(name));
                }
                continue;
            }
        }
        let Some((local, ty)) = local(typer, named) else { continue };
        let span = typer.program.expr_span(value);
        if typer.reported_in(span.start, span.end) {
            continue;
        }
        if !by_reference && has_own_address(typer, ty) {
            if local.kind != DeclKind::Variable
                || !target.is_some_and(|to| to.id == ty.id && self_address(typer, ty) == Some(to))
            {
                continue;
            }
        }
        if by_reference {
            let is_map = matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
                if typer.library.type_name(k) == "std::map");
            if is_map || has_proven_type(typer, ty) {
                typer.refuse(span.start, &LOCAL_REFERENCE, self::named(local.name));
            }
        } else if target.is_some_and(|target| ty.id == target.id || derives(typer, ty, target, &mut HashSet::default()))
        {
            typer.refuse(span.start, &LOCAL_ADDRESS, self::named(local.name));
        }
    }
}

fn constant_field(typer: &mut Typer, method: &Decl, value: ExprId, to: QTy) -> Option<Symbol> {
    let index = method.kind == DeclKind::Operator(Op::Index);
    let TyKind::Number(number) = typer.types.kind(to.id) else { return None };
    if index {
        if number.is_float() || matches!(number, Number::Bool | Number::Char | Number::Wchar) {
            return None;
        }
    } else if method.kind != DeclKind::Function {
        return None;
    }
    let owner = typer.program.scope_of(method.scope).owner?;
    if !typer.is_plain_class(owner) {
        return None;
    }
    let field = |typer: &mut Typer, expr| {
        let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return None };
        let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
        let decl = *typer.program.decl(id);
        if path.end != path.start + 1 || decl.kind != DeclKind::Field || decl.scope != method.scope {
            return None;
        }
        let bit = decl.flags.has(Flags::BIT_FIELD);
        let ty = if bit { typer.resolve(decl.ty?) } else { typer.declared(id) };
        let stored = decl.flags.has(Flags::STATIC) && decl.flags.has(Flags::CONSTEXPR);
        let fits = if index { !decl.flags.has(Flags::STATIC) && !bit } else { bit || stored && to.constant };
        (ty.id == to.id && fits).then_some(decl.name)
    };
    match typer.program.expr_kind(value) {
        ExprKind::Conditional { yes, no, .. } => {
            let names = [field(typer, yes)?, field(typer, no)?];
            let keys = names.map(|name| operators::is_key(typer, name));
            match (index, keys) {
                (true, [true, false]) | (false, [true, true]) => Some(names[0]),
                (true, [false, true]) => Some(names[1]),
                _ => None,
            }
        }
        _ if !index => field(typer, value).filter(|&name| operators::is_key(typer, name)),
        _ => None,
    }
}

fn pointer_origin(typer: &mut Typer, function: &Decl, body: StmtId, value: ExprId, to: QTy) -> Option<Symbol> {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(value) else { return None };
    if function.kind != DeclKind::Function
        || function.live != Live::Always
        || !function.templates.is_empty()
        || function.flags.has(Flags::CONSTEXPR)
        || function.flags.has(Flags::CONSTEVAL)
        || !matches!(typer.program.scope_of(function.scope).kind, ScopeKind::File | ScopeKind::Namespace)
        || typer.program.extent != Extent::Whole
        || !typer.program.stuck.is_empty()
        || typer.program.scope_of(scope).unsure
    {
        return None;
    }
    let class = typer.plain_class(to)?;
    if !typer.is_plain_class(class) || typer.program.decl(class).flags.has(Flags::UNION) {
        return None;
    }
    let automatic = |typer: &mut Typer, expr| {
        let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return None };
        let &[part] = typer.program.path(path) else { return None };
        let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
        let (decl, ty) = local_object(typer, id)?;
        let plain = !path.global && part.args.is_none() && decl.scope == scope && decl.live == Live::Always;
        (plain && decl.kind == DeclKind::Variable).then_some((id, decl, ty))
    };
    let (pointer, binding, ty) = automatic(typer, value)?;
    let TyKind::Pointer(pointed) = typer.types.kind(ty.id) else { return None };
    let Init::Value(init) = binding.init else { return None };
    let ExprKind::Unary { op: Op::Amp, value: source, .. } = typer.program.expr_kind(init) else { return None };
    let (_, object, origin) = automatic(typer, source)?;
    if pointed != to || origin != to || object.at >= binding.at {
        return None;
    }
    if typer.reported_in(object.at, typer.program.expr_span(value).end) {
        return None;
    }
    let address = typer.operators(Op::Amp, origin, None);
    if !address.complete || !address.list.is_empty() {
        return None;
    }
    let StmtKind::Block(stmts) = typer.program.stmt_kind(body) else { return None };
    let mut bound = false;
    for stmt in typer.program.list::<StmtId>(stmts) {
        match typer.program.stmt_kind(stmt) {
            StmtKind::Local(locals) if !bound => {
                bound = typer.program.list::<DeclId>(locals).last() == Some(pointer);
            }
            StmtKind::Return(Some(expr)) if bound && expr == value => return Some(object.name),
            _ => return None,
        }
    }
    None
}

fn addresses(typer: &mut Typer, value: ExprId, arms: [ExprId; 2], target: Option<QTy>) {
    let mut first = None;
    for arm in arms {
        let ExprKind::Unary { op: Op::Amp, value, .. } = typer.program.expr_kind(arm) else { return };
        let ExprKind::Name { .. } = typer.program.expr_kind(value) else { return };
        let of_target = target.is_some_and(|to| typer.quiet(value).ty.id == to.id && !has_own_address(typer, to));
        if !of_target {
            return;
        }
        first = first.or_else(|| local(typer, value).map(|(local, _)| local.name));
    }
    let span = typer.program.expr_span(value);
    if let Some(name) = first.filter(|_| !typer.reported_in(span.start, span.end)) {
        typer.refuse(span.start, &LOCAL_ADDRESS, named(name));
    }
}

fn optional_key(typer: &mut Typer, expr: ExprId, to: QTy) -> Option<Symbol> {
    let source = match typer.program.expr_kind(expr) {
        ExprKind::Unary { op: Op::Star, value, .. } => value,
        ExprKind::Call { callee, args } if args.is_empty() => {
            let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(callee) else { return None };
            if typer.quiet(expr).ty != to {
                return None;
            }
            base
        }
        _ => return None,
    };
    let method = forwarded::own_method(typer, source, true)?;
    if to.constant || method.flags.has(Flags::CONST) || typer.plain_class(to).is_none() {
        return None;
    }
    let ty = typer.quiet(source).ty;
    let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) else { return None };
    if typer.library.type_name(k) != "std::optional" || typer.types.args(args).first() != Some(&to) {
        return None;
    }
    operators::is_key_field(typer, source)
}

fn moved_local(typer: &mut Typer, body: StmtId) {
    let mut returns = Vec::new();
    collect(typer, body, &mut returns);
    for value in returns {
        let Some(source) = typer.moved(value) else { continue };
        let Some((local, ty)) = local(typer, source) else { continue };
        let span = typer.program.expr_span(value);
        if matches!(typer.types.kind(ty.id), TyKind::Number(_)) && !typer.reported_in(span.start, span.end) {
            typer.refuse(span.start, &LOCAL_REFERENCE, named(local.name));
        }
    }
}

fn is_reference(typer: &mut Typer, name: ExprId) -> bool {
    let ExprKind::Name { .. } = typer.program.expr_kind(name) else { return false };
    let Found::Decl(id) = typer.program.found(name, &typer.library) else { return false };
    let ty = typer.declared(id);
    matches!(typer.types.kind(ty.id), TyKind::Reference(..))
}

/// `T& y = x;` with a local `x`: a reference never names anything else later.
fn referred_local(typer: &mut Typer, expr: ExprId) -> Option<Symbol> {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let Init::Value(value) = decl.init else { return None };
    let same = !typer.crosses(scope, decl.scope, |kind| kind == ScopeKind::Function);
    let ty = typer.declared(id);
    let is_local = decl.kind == DeclKind::Variable && typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    if !is_local || !same || !matches!(typer.types.kind(ty.id), TyKind::Reference(_, Binding::Lvalue)) {
        return None;
    }
    if let ExprKind::Member { base, .. } = typer.program.expr_kind(value) {
        local(typer, base)?;
        return part_of_local(typer, value);
    }
    let (local, of) = local(typer, value)?;
    has_proven_type(typer, of).then_some(local.name)
}

/// References to local pointers and enums are accepted.
fn has_proven_type(typer: &Typer, ty: QTy) -> bool {
    matches!(typer.types.kind(ty.id), TyKind::Number(_)) || is_object(typer, ty)
}

/// Addresses of numbers may be returned; those of objects may not.
fn is_object(typer: &Typer, ty: QTy) -> bool {
    typer.plain_class(ty).is_some() || typer.is_owned_sequence(ty)
}

pub(super) fn has_own_address(typer: &mut Typer, ty: QTy) -> bool {
    !typer.operators(Op::Amp, ty, None).list.is_empty()
}

fn self_address(typer: &mut Typer, ty: QTy) -> Option<QTy> {
    let class = typer.plain_class(ty)?;
    let set = typer.operators(Op::Amp, ty, None);
    let [candidate] = set.list.as_ref() else { return None };
    let method = *typer.program.decl(candidate.decl?);
    if !set.complete
        || !candidate.on_object
        || !typer.is_plain_class(class)
        || typer.program.decl(class).inner != Some(method.scope)
        || !method.params.is_empty()
        || !method.templates.is_empty()
        || method.constraint.is_some()
        || method.live != Live::Always
    {
        return None;
    }
    let result = typer.resolve(method.ty?);
    let StmtKind::Block(list) = typer.program.stmt_kind(method.body?) else { return None };
    let stmt = typer.program.list(list).next().filter(|_| list.len() == 1)?;
    let StmtKind::Return(Some(value)) = typer.program.stmt_kind(stmt) else { return None };
    let TyKind::Pointer(to) = typer.types.kind(result.id) else { return None };
    (typer.program.expr_kind(value) == ExprKind::This).then_some(to)
}

fn derives(typer: &mut Typer, from: QTy, to: QTy, met: &mut HashSet<DeclId>) -> bool {
    let Some(class) = typer.plain_class(from).filter(|&class| met.insert(class)) else { return false };
    typer.plain_bases(class).unwrap_or_default().into_iter().any(|base| {
        let base = typer.type_of_class(base);
        base.id == to.id || derives(typer, base, to, met)
    })
}

fn part_of_local(typer: &mut Typer, value: ExprId) -> Option<Symbol> {
    match typer.program.expr_kind(value) {
        ExprKind::Member { base, path, arrow: false } if path.end == path.start + 1 => {
            let (name, ty) = match local(typer, base) {
                Some((local, ty)) => (local.name, ty),
                None if matches!(typer.program.expr_kind(base), ExprKind::Member { .. }) => {
                    (part_of_local(typer, base)?, typer.quiet(base).ty)
                }
                None => return None,
            };
            let class = typer.plain_class(ty)?;
            let &[field] = &typer.members_named(class, typer.program.path(path)[0].name)[..] else { return None };
            let field_decl = *typer.program.decl(field);
            let of = typer.declared(field);
            let kept = field_decl.kind == DeclKind::Field
                && !field_decl.flags.has(Flags::STATIC)
                && !typer.is_open(of)
                && has_proven_type(typer, of);
            kept.then_some(name)
        }
        ExprKind::Unary { op: Op::Star, value, .. } => {
            let ExprKind::Unary { op: Op::Amp, value, .. } = typer.program.expr_kind(value) else { return None };
            let (local, ty) = local(typer, value)?;
            matches!(typer.types.kind(ty.id), TyKind::Number(_)).then_some(local.name)
        }
        ExprKind::Assign { op: Op::Assign, target, .. } => {
            let (local, ty) = local(typer, target)?;
            typer.plain_class(ty).is_some().then_some(local.name)
        }
        ExprKind::Index { base, .. } => {
            if let ExprKind::Index { base: outer, .. } = typer.program.expr_kind(base) {
                let (local, _) = local(typer, outer)?;
                let ty = typer.quiet(base).ty;
                let TyKind::Array(element, Some(_)) = typer.types.kind(ty.id) else { return None };
                let kept =
                    local.kind == DeclKind::Variable && matches!(typer.types.kind(element.id), TyKind::Number(_));
                return kept.then_some(local.name);
            }
            let (local, ty) = local(typer, base)?;
            if let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) {
                let element = typer.types.args(args).first().copied()?;
                let of_numbers = typer.library.type_name(k) == "std::vector"
                    && matches!(typer.types.kind(element.id), TyKind::Number(number) if number != Number::Bool);
                return (of_numbers && local.kind == DeclKind::Variable).then_some(local.name);
            }
            let TyKind::Array(element, Some(_)) = typer.types.kind(ty.id) else { return None };
            (local.kind == DeclKind::Variable && has_proven_type(typer, element)).then_some(local.name)
        }
        ExprKind::Conditional { yes, no, .. } => {
            let is_name = |expr| matches!(typer.program.expr_kind(expr), ExprKind::Name { .. });
            if !is_name(yes) || !is_name(no) {
                return None;
            }
            let (of_yes, of_no) = (typer.quiet(yes).ty, typer.quiet(no).ty);
            let (local, _) = local(typer, yes).or_else(|| local(typer, no))?;
            (of_yes == of_no && has_proven_type(typer, of_yes)).then_some(local.name)
        }
        _ => None,
    }
}

fn closure(typer: &mut Typer, function: DeclId, returned: ExprId) {
    let mut value = returned;
    if let Some((Decl { init: Init::Value(written), .. }, _)) = local(typer, value) {
        value = written;
    }
    let ExprKind::Lambda(lambda) = typer.program.expr_kind(value) else { return };
    let decl = *typer.program.decl(lambda);
    for capture in typer.program.list::<ExprId>(decl.inits).collect::<Vec<_>>() {
        if let ExprKind::Capture { name: None, by_reference: true, value: None } = typer.program.expr_kind(capture) {
            if let Some(name) = used_local(typer, value) {
                typer.refuse(typer.start(capture), &CAPTURED, named(name));
                return;
            }
        }
        let ExprKind::Capture { name: Some(name), by_reference: true, value: None } = typer.program.expr_kind(capture)
        else {
            continue;
        };
        let at = typer.start(capture);
        let Found::Decl(id) = typer.program.find(&[name], false, decl.scope, at, &typer.library) else { continue };
        let from = typer.program.decl(id).scope;
        let of_outer_function = typer.crosses(decl.scope, from, |kind| kind == ScopeKind::Function);
        if !of_outer_function && local_object(typer, id).is_some() {
            let local = *typer.program.decl(id);
            if value == returned && typer.program.decl(function).kind == DeclKind::Function && local.scope == decl.scope
            {
                typer.refuse_local(&local, at, &CAPTURED, named(name));
            } else {
                typer.refuse(at, &CAPTURED, named(name));
            }
            return;
        }
    }
}

fn used_local(typer: &mut Typer, lambda: ExprId) -> Option<Symbol> {
    let ExprKind::Lambda(id) = typer.program.expr_kind(lambda) else { return None };
    let (span, around) = (typer.program.expr_span(lambda), typer.program.decl(id).scope);
    let is_name = |id: &ExprId| matches!(typer.program.expr_kind(*id), ExprKind::Name { .. });
    let mut names: Vec<ExprId> = typer.expr_ids_within(span).filter(is_name).collect();
    names.sort_unstable();
    let (mut values, mut copied) = (Vec::new(), Vec::new());
    for capture in typer.program.list::<ExprId>(typer.program.decl(id).inits) {
        match typer.program.expr_kind(capture) {
            ExprKind::Capture { value: Some(value), .. } => values.push(value),
            ExprKind::Capture { name: Some(name), by_reference: false, .. } => copied.push(name),
            _ => {}
        }
    }
    let values: Vec<_> = values.into_iter().map(|value| typer.program.expr_span(value)).collect();
    names.into_iter().find_map(|name| {
        let at = typer.start(name);
        let is_constant = in_span(typer.constant_places.get_or_init(|| constant_places(typer)), at as usize);
        if is_constant || values.iter().any(|value| (value.start..value.end).contains(&at)) {
            return None;
        }
        let Found::Decl(id) = typer.program.found(name, &typer.library) else { return None };
        let (local, _) = local_object(typer, id).filter(|(local, _)| local.at < span.start)?;
        if copied.contains(&local.name) || is_unevaluated(typer, span.start, at) {
            return None;
        }
        let of_outer_function = typer.crosses(around, local.scope, |kind| kind == ScopeKind::Function);
        (!of_outer_function).then_some(local.name)
    })
}

/// `int32 a[k];` with a constant `k` needs no capture.
fn constant_places(typer: &Typer) -> SpanIndex {
    let sizes = typer.program.type_nodes.iter().filter_map(|node| match *node {
        TypeNode::Array(_, size) => size,
        TypeNode::Value(value) => Some(value),
        _ => None,
    });
    let labels = typer.program.stmts.iter().filter_map(|&(stmt, _)| match stmt {
        StmtKind::Case(value) => value,
        StmtKind::Assert(test) | StmtKind::If { test: Some(test), constant: true, .. } => Some(test),
        _ => None,
    });
    let spans = sizes.chain(labels).map(|value| typer.program.expr_span(value));
    span_index(merge_spans(spans.map(|span| (span.start as usize, span.end as usize))))
}

pub(super) fn is_unevaluated(typer: &Typer, start: u32, at: u32) -> bool {
    const WORDS: [Symbol; 5] = [Symbol::DECLTYPE, Symbol::SIZEOF, Symbol::ALIGNOF, Symbol::NOEXCEPT, Symbol::TYPEID];
    let tokens = &typer.program.tokens;
    let (first, last) = (tokens.at_offset(start), tokens.at_offset(at));
    let is_word = |k: u32| tokens.name(k).is_some_and(|word| WORDS.contains(&word));
    (first + 1..=last).any(|k| {
        let around = k == last || tokens.is(k, Op::OpenParen) && tokens.partner(k).is_some_and(|end| end > last);
        around && is_word(k - 1)
    })
}

fn local(typer: &mut Typer, expr: ExprId) -> Option<(Decl, QTy)> {
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    if typer.crosses(scope, typer.program.decl(id).scope, |kind| kind == ScopeKind::Function) {
        return None;
    }
    local_object(typer, id)
}

fn local_object(typer: &mut Typer, id: DeclId) -> Option<(Decl, QTy)> {
    let decl = *typer.program.decl(id);
    let is_local = match decl.kind {
        DeclKind::Variable => typer.program.scope_of(decl.scope).kind == ScopeKind::Block,
        DeclKind::Parameter => true,
        _ => false,
    };
    let head = typer.head_of(&decl);
    let tokens = &typer.program.tokens;
    let caught = (head..typer.token_of(&decl)).any(|k| tokens.name(k) == Some(Symbol::CATCH));
    let lives_on = caught || typer.is_thread_local(&decl);
    if lives_on || !is_local || decl.flags.has(Flags::STATIC) || decl.flags.has(Flags::EXTERN) {
        return None;
    }
    let ty = typer.declared(id);
    let plain = !typer.is_open(ty) && !matches!(typer.types.kind(ty.id), TyKind::Reference(..));
    plain.then_some((decl, ty))
}

fn bare_return(typer: &mut Typer, decl: &Decl, body: StmtId, deduced: bool) {
    let p = &typer.program;
    if decl.kind != DeclKind::Function
        || decl.live != Live::Always
        || !decl.templates.is_empty()
        || p.extent != Extent::Whole
    {
        return;
    }
    let StmtKind::Block(list) = p.stmt_kind(body) else { return };
    let Some(first) = p.list(list).next() else { return };
    if !matches!(p.stmt_kind(first), StmtKind::Return(None)) {
        return;
    }
    if !deduced && list.len() == 1 {
        typer.refuse_name(p.stmts[first.0 as usize].1.start, &BARE, decl.name);
    } else if deduced && list.len() == 2 {
        let Some(StmtKind::Return(Some(value))) = p.list(list).nth(1).map(|s| p.stmt_kind(s)) else { return };
        if matches!(p.expr_kind(value), ExprKind::Literal(Literal::Number(_, Some(_)))) {
            let ty = typer.quiet(value).ty;
            if matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
                let parts = Parts { types: [Some(ty), Some(QTy::VOID)], ..Parts::default() };
                typer.refuse(typer.start(value), &DIFFERENT, parts);
            }
        }
    }
}

fn different(typer: &mut Typer, returns: &[ExprId]) {
    let mut first: Option<QTy> = None;
    for &value in returns {
        let ty = typer.quiet(value).ty.without_const();
        let is_text = |ty: QTy| ty.id == QTy::number(Number::Char).id;
        let ty = match typer.types.kind(ty.id) {
            TyKind::Array(element, _) if is_text(element) => typer.types.pointer(element),
            TyKind::Number(_) => ty,
            TyKind::Pointer(to) => {
                let known = matches!(typer.types.kind(to.id), TyKind::Number(_)) || typer.plain_class(to).is_some();
                if !known || to.constant && first.is_none() || is_text(to) {
                    return;
                }
                ty
            }
            TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == "std::string" => ty,
            _ if typer.plain_class(ty).is_some() => ty,
            _ => return,
        };
        if typer.is_open(ty) {
            return;
        }
        let Some(first) = first else {
            first = Some(ty);
            continue;
        };
        if first.id != ty.id {
            let span = typer.program.expr_span(value);
            if !typer.reported_in(span.start, span.end) {
                let parts = Parts { types: [Some(ty), Some(first)], ..typed(ty, Symbol::NONE) };
                typer.refuse(span.start, &DIFFERENT, parts);
            }
            return;
        }
    }
}

/// False when some `return` may be missing or dead.
pub(super) fn collect(typer: &Typer, stmt: StmtId, out: &mut Vec<ExprId>) -> bool {
    let list = |list: List, out: &mut Vec<ExprId>| {
        let mut whole = true;
        for inner in typer.program.list::<StmtId>(list) {
            whole &= collect(typer, inner, out);
        }
        whole
    };
    match typer.program.stmt_kind(stmt) {
        StmtKind::Return(Some(value)) => out.push(value),
        StmtKind::Return(None) | StmtKind::Opaque => return false,
        StmtKind::Block(inner) => return list(inner, out),
        StmtKind::If { yes, no, constant, .. } => {
            let whole = collect(typer, yes, out);
            return no.is_none_or(|no| collect(typer, no, out)) && whole && !constant;
        }
        StmtKind::While { body, .. }
        | StmtKind::Do { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Each { body, .. }
        | StmtKind::Switch { body, .. } => return collect(typer, body, out),
        StmtKind::Try { body, handlers } => {
            let whole = collect(typer, body, out);
            return list(handlers, out) && whole;
        }
        _ => {}
    }
    true
}

use super::{kinds, lifetime, named, typed, DECLARATION};
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNode};
use crate::model::typer::{Place, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    PARAMETERS DECLARATION, "`{name}` cannot have {number} parameters here";
    ONLY_MEMBER DECLARATION, "`{name}` must be a member function";
    ONLY_NUMBERS DECLARATION, "`{name}` needs a parameter of a class or enum type";
    STATIC_MEMBER DECLARATION, "`{name}` cannot be a static member";
    DEFAULT DECLARATION, "a parameter of `{name}` cannot have a default value";
    POSTFIX DECLARATION, "the parameter that marks a postfix `{name}` must be an `int32`, not {type}";
    EQUAL_RESULT DECLARATION, "a defaulted `{name}` must return `bool`, not {type}";
    ADDRESS "operand", "this is no object with an address";
    KEY_ADDRESS "operand", "the compiler takes `{name}` here for a constant of the host; write `this->{name}`";
    KEY_BOUND "convert", "the compiler takes `{name}` here for a constant of the host; write `this->{name}`";
    STATIC_BOUND "convert", "the compiler takes `{name}` here for a constant of the host, not the static field";
    BIT_ADDRESS "operand", "`{name}` is a bit-field and has no address of its own; copy it to a variable first";
    ENUMERATOR_ADDRESS "operand", "`{name}` is an enumerator and has no address";
    DEFAULTED DECLARATION, "a defaulted `{name}` must be `const` and take a constant reference to {type}";
}

pub(super) fn check(typer: &mut Typer) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let DeclKind::Operator(op) = decl.kind else { continue };
        let scope = typer.program.scope_of(decl.scope);
        let member = scope.kind == ScopeKind::Class;
        let mark = member && decl.flags.has(Flags::FRIEND);
        let unknown = !member && typer.is_qualified(&decl) || decl.flags.has(Flags::VARIADIC);
        if decl.live != Live::Always || mark || unknown {
            continue;
        }
        if !decl.flags.has(Flags::STATIC) {
            operator(typer, id, &decl, op, member);
        } else if member {
            typer.refuse_name(decl.at, &STATIC_MEMBER, decl.name);
        }
    }
}

fn operator(typer: &mut Typer, id: DeclId, decl: &Decl, op: Op, member: bool) {
    let params: Vec<DeclId> = typer.program.list(decl.params).collect();
    if params.iter().any(|&param| typer.program.decl(param).flags.has(Flags::PACK)) {
        return;
    }
    let only_member = matches!(op, Op::Call | Op::Index | Op::Assign | Op::Arrow);
    if only_member && !member {
        typer.refuse_name(decl.at, &ONLY_MEMBER, decl.name);
        return;
    }
    const COMPARISONS: [Op; 7] =
        [Op::Spaceship, Op::Less, Op::Greater, Op::LessEqual, Op::GreaterEqual, Op::Equal, Op::NotEqual];
    if member && COMPARISONS.contains(&op) && decl.flags.has(Flags::DEFAULTED) && params.len() == 1 {
        let refused = defaulted(typer, decl, params[0]);
        if refused || matches!(op, Op::Spaceship | Op::Less) {
            return;
        }
    }
    let (least, most) = match op {
        Op::Plus | Op::Minus => (1, 2),
        Op::Increment | Op::Decrement => (1, 2),
        Op::Not => (1, 1),
        Op::Slash | Op::Percent | Op::ShiftLeft | Op::ShiftRight => (2, 2),
        Op::Equal | Op::NotEqual | Op::Less | Op::Greater | Op::LessEqual | Op::GreaterEqual => (2, 2),
        Op::Star => (1, 2),
        Op::And | Op::Or => (2, 2),
        Op::PlusAssign | Op::MinusAssign | Op::StarAssign | Op::SlashAssign | Op::PercentAssign => (2, 2),
        _ => return,
    };
    let count = params.len() + usize::from(member);
    if count < least || count > most {
        let parts = Parts { numbers: [params.len() as i64, 0], ..named(decl.name) };
        typer.refuse(decl.at, &PARAMETERS, parts);
        return;
    }
    if params.iter().any(|&param| typer.program.decl(param).init != Init::None) {
        typer.refuse_name(decl.at, &DEFAULT, decl.name);
        return;
    }
    let types: Vec<QTy> = params.iter().map(|&param| typer.declared(param)).collect();
    let is_number = |typer: &Typer, ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Number(_));
    let is_plain = |ty: QTy| match typer.types.kind(ty.id) {
        TyKind::Pointer(to) => is_number(typer, to) || typer.plain_class(to).is_some(),
        _ => is_number(typer, ty),
    };
    let counted = types.len() == 2 || types.len() == 1 && matches!(op, Op::Plus | Op::Minus);
    if !member && counted && types.iter().all(|&ty| is_plain(ty)) {
        typer.refuse_name(decl.at, &ONLY_NUMBERS, decl.name);
        return;
    }
    if matches!(op, Op::Increment | Op::Decrement) && count == 2 {
        let mark = types[types.len() - 1];
        if is_number(typer, mark) && mark.id != QTy::INT32.id {
            typer.refuse(decl.at, &POSTFIX, typed(mark, decl.name));
        }
    }
    if op == Op::Equal && decl.flags.has(Flags::DEFAULTED) {
        let result = typer.declared(id);
        if is_number(typer, result) && result.id != QTy::number(Number::Bool).id {
            typer.refuse_member(decl, decl.at, &EQUAL_RESULT, typed(result, decl.name));
        }
    }
}

fn defaulted(typer: &mut Typer, decl: &Decl, param: DeclId) -> bool {
    let class = typer.program.scope_of(decl.scope).owner;
    let taken = typer.declared(param);
    let (of, binding) = typer.types.referred(taken);
    let own = matches!(typer.types.kind(of.id), TyKind::Class(Owner::Script(own), _) if Some(own) == class);
    let fits = decl.flags.has(Flags::CONST) && binding == Some(Binding::Lvalue) && of.constant;
    let refused = own && !fits;
    if refused {
        typer.refuse_member(decl, decl.at, &DEFAULTED, typed(of.without_const(), decl.name));
    }
    refused
}

/// Where a method needs the field itself and not its value, the compiler takes its name for a key of the host.
pub(super) fn is_key_field(typer: &mut Typer, expr: ExprId) -> Option<Symbol> {
    key_field(typer, expr, false)
}

fn key_field(typer: &mut Typer, expr: ExprId, of_class: bool) -> Option<Symbol> {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let is_static = decl.flags.has(Flags::STATIC);
    let kept = !is_static || of_class && !decl.flags.has(Flags::CONSTEXPR);
    let field = decl.kind == DeclKind::Field && kept && path.end == path.start + 1;
    if !field || !is_key(typer, decl.name) {
        return None;
    }
    let ty = typer.declared(id);
    (!typer.types.is_open(ty) && !matches!(typer.types.kind(ty.id), TyKind::Array(..))).then_some(decl.name)
}

/// One such field, static or not, makes a value of the whole `a ? x : y`.
pub(super) fn key_choice(typer: &mut Typer, expr: ExprId) -> Option<Symbol> {
    let ExprKind::Conditional { yes, no, .. } = typer.program.expr_kind(expr) else {
        return key_field(typer, expr, true);
    };
    key_choice(typer, yes).or_else(|| key_choice(typer, no))
}

pub(super) fn key_alternatives(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Conditional { yes, no, .. } = typer.program.expr_kind(expr) else { return false };
    let Some(method) = super::forwarded::own_method(typer, yes, true) else { return false };
    if typer.program.extent != crate::model::program::Extent::Whole
        || !typer.program.unread.is_empty()
        || !method.templates.is_empty()
        || method.constraint.is_some()
        || method.arguments.is_some()
        || !super::forwarded::own_method(typer, no, true).is_some_and(|other| other.at == method.at)
        || !is_key_in_every_arm(typer, expr)
    {
        return false;
    }
    let first = typer.quiet(yes);
    first.ty == typer.quiet(no).ty && matches!(typer.types.kind(first.ty.id), TyKind::Number(_))
}

pub(super) fn is_key_in_every_arm(typer: &mut Typer, expr: ExprId) -> bool {
    match typer.program.expr_kind(expr) {
        ExprKind::Conditional { yes, no, .. } => is_key_in_every_arm(typer, yes) && is_key_in_every_arm(typer, no),
        _ => key_field(typer, expr, true).is_some(),
    }
}

const HOST_ENUMS: &[&str] = &[
    "keybind_mode",
    "std::errc",
    "thread_priority",
    "toast_kind",
    "uc_hook",
    "uc_prot",
    "uc_reg",
    "ui_align",
    "ui_anchor",
    "ui_callback",
    "ui_color",
    "ui_edge",
    "ui_hook",
    "ui_layout",
    "vk::codes",
    "widget_attr",
    "zydis_branch_type",
    "zydis_branch_width",
    "zydis_machine_mode",
];

pub(super) fn is_key(typer: &Typer, name: Symbol) -> bool {
    let text = typer.program.tokens.names.text(name);
    HOST_ENUMS.iter().any(|of| typer.library.find(&format!("{of}::{text}")).is_some()) && !typer.is_named_outside(name)
}

pub(super) fn key_bound(typer: &mut Typer, value: ExprId) {
    let span = typer.program.expr_span(value);
    if let Some(name) = is_key_field(typer, value).filter(|_| !typer.reported_in(span.start, span.end)) {
        typer.refuse_name(span.start, &KEY_BOUND, name);
    }
}

pub(super) fn locked(typer: &mut Typer, of: QTy, method: Option<&str>, args: List) {
    let locks = match typer.types.kind(typer.types.referred(of).0.id) {
        TyKind::Class(Owner::Library(k), _) => match typer.library.type_name(k) {
            "lock_guard" => method.is_none(),
            "cond_var" => method == Some("wait"),
            _ => false,
        },
        _ => false,
    };
    let Some(first) = typer.program.list::<ExprId>(args).next().filter(|_| locks) else { return };
    key_bound(typer, first);
}

/// `w.text = s;` calls an operator, which the compiler accepts; `w.number = 1;` it does not.
pub(super) fn key_written(typer: &mut Typer, target: ExprId) {
    let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(target) else { return };
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return };
    let (ty, of) = (typer.quiet(target).ty, typer.declared(id));
    let is_number = matches!(typer.types.kind(ty.id), TyKind::Number(_));
    if is_number && !matches!(typer.types.kind(of.id), TyKind::Reference(..)) {
        key_bound(typer, base);
    }
}

fn is_scoped_enumerator(typer: &Typer, decl: &Decl) -> bool {
    let owner = typer.program.scope_of(decl.scope).owner;
    owner.is_some_and(|owner| typer.program.decl(owner).flags.has(Flags::SCOPED))
}

pub(super) fn bound(typer: &mut Typer, value: ExprId, to: QTy) {
    let TyKind::Reference(target, Binding::Lvalue) = typer.types.kind(to.id) else { return };
    if target.constant {
        return;
    }
    writable_argument(typer, value);
}

pub(super) fn writable_argument(typer: &mut Typer, value: ExprId) {
    let span = typer.program.expr_span(value);
    if let Some(name) = key_choice(typer, value).filter(|_| !typer.reported_in(span.start, span.end)) {
        let kind = if is_static_field(typer, value) { &STATIC_BOUND } else { &KEY_BOUND };
        typer.refuse_name(span.start, kind, name);
    }
}

pub(super) fn is_static_field(typer: &Typer, value: ExprId) -> bool {
    matches!(typer.program.found(value, &typer.library), Found::Decl(id) if typer.program.decl(id).flags.has(Flags::STATIC))
}

pub(super) fn initialized(typer: &mut Typer, init: Init, to: QTy) {
    if let Init::Value(value) = init {
        if let Some(name) = bit_field(typer, value).filter(|_| is_changeable(typer, to)) {
            return typer.refuse_name(typer.start(value), &BIT_ADDRESS, name);
        }
    }
    let list = match init {
        Init::Value(value) => return bound(typer, value, to),
        Init::Paren(list) => list,
        Init::Braces(value) => match typer.program.expr_kind(value) {
            ExprKind::Braces { items, designated: false } => items,
            _ => return,
        },
        Init::None => return,
    };
    let Some(value) = typer.program.list::<ExprId>(list).next().filter(|_| list.len() == 1) else { return };
    if let ExprKind::Conditional { .. } = typer.program.expr_kind(value) {
        bound(typer, value, to);
    }
}

pub(super) fn auto_reference(typer: &mut Typer, decl: &Decl) {
    let Init::Value(value) = decl.init else { return };
    let Some(TypeNode::Reference(inner, Binding::Lvalue)) = decl.ty.map(|node| typer.program.node(node)) else {
        return;
    };
    let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(value) else { return };
    if decl.live != Live::Always || typer.program.node(inner) != TypeNode::Auto {
        return;
    }
    let object = typer.quiet(base);
    if object.place == Place::Object && !object.ty.constant && typer.plain_class(object.ty).is_some() {
        if let Some(name) = bit_field(typer, value) {
            typer.refuse_name(typer.start(value), &BIT_ADDRESS, name);
        }
    }
}

fn bit_field(typer: &mut Typer, expr: ExprId) -> Option<Symbol> {
    let ExprKind::Member { base, path, .. } = typer.program.expr_kind(expr) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let ty = typer.quiet(base).ty;
    let class = match typer.types.kind(ty.id) {
        TyKind::Pointer(to) => typer.plain_class(to),
        _ => typer.plain_class(ty),
    }?;
    let is_field = |id: DeclId| typer.program.decl(id).flags.has(Flags::BIT_FIELD);
    let scope = typer.program.decl(class).inner?;
    typer.program.scope_of(scope).named(part.name).any(is_field).then_some(part.name)
}

fn appended_bit(typer: &mut Typer, callee: ExprId, arg: ExprId, name: Symbol) -> bool {
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) else { return false };
    let &[part] = typer.program.path(path) else { return false };
    if part.args.is_some() || typer.program.tokens.names.text(part.name) != "push_back" {
        return false;
    }
    let vector = typer.quiet(base).ty;
    let TyKind::Class(_, args) = typer.types.kind(vector.id) else { return false };
    let [item] = typer.types.args(args)[..] else { return false };
    if !typer.is_of(vector, "std::vector") || vector.constant || !matches!(typer.types.kind(item.id), TyKind::Number(_))
    {
        return false;
    }
    let ExprKind::Member { base, arrow: false, .. } = typer.program.expr_kind(arg) else { return false };
    let object = typer.quiet(base);
    let Some(class) = typer.plain_class(object.ty) else { return false };
    let [field] = typer.members_named(class, name)[..] else { return false };
    let Some(node) = typer.program.decl(field).ty else { return false };
    object.place == Place::Object && !object.ty.constant && typer.resolve(node) == item
}

pub(super) fn bit_argument(typer: &mut Typer, callee: ExprId, k: usize, arg: ExprId) -> bool {
    let Some(name) = bit_field(typer, arg) else { return false };
    let is_bound = match typer.program.found(callee, &typer.library) {
        Found::Library(LibraryName::Function(k)) => {
            matches!(typer.library.function_name(k), "std::format" | "std::swap")
        }
        Found::Functions(list) if list.len() == 1 && !typer.returns_several(list[0]) => {
            let params = typer.program.decl(list[0]).params;
            let param = typer.program.list::<DeclId>(params).nth(k);
            param.is_some_and(|param| {
                let ty = typer.declared(param);
                is_changeable(typer, ty)
            })
        }
        _ => k == 0 && appended_bit(typer, callee, arg, name),
    };
    let span = typer.program.expr_span(arg);
    let is_new = is_bound && !typer.reported_in(span.start, span.end);
    if is_new {
        typer.refuse_name(span.start, &BIT_ADDRESS, name);
    }
    is_new
}

fn is_changeable(typer: &Typer, ty: QTy) -> bool {
    matches!(typer.types.referred(ty), (of, Some(Binding::Lvalue)) if !of.constant)
}

pub(super) fn address(typer: &mut Typer, expr: ExprId, operand: ExprId) {
    let span = typer.program.expr_span(expr);
    if let Some(name) = bit_field(typer, operand).filter(|_| !typer.reported_in(span.start, span.end)) {
        return typer.refuse_name(span.start, &BIT_ADDRESS, name);
    }
    let none = match typer.program.expr_kind(operand) {
        ExprKind::Name { scope, .. } => {
            if let Found::Decl(id) = typer.program.found(operand, &typer.library) {
                let decl = *typer.program.decl(id);
                if typer.reported_in(span.start, span.end) {
                    return;
                }
                if is_key_field(typer, operand).is_some() {
                    typer.refuse_name(span.start, &KEY_ADDRESS, decl.name);
                } else if decl.kind == DeclKind::Enumerator && is_scoped_enumerator(typer, &decl) {
                    let before = typer.reports.len();
                    typer.refuse_name(span.start, &ENUMERATOR_ADDRESS, decl.name);
                    let lambda = typer.field_closure(scope);
                    if let Some(local) = lambda.and_then(|id| typer.field_variable(id, span.start)) {
                        if local.init == Init::Value(expr)
                            && local.ty.is_some_and(|ty| typer.program.node(ty) == TypeNode::Auto)
                        {
                            typer.mark_body(before, lambda, span.start);
                        }
                    }
                }
            }
            return;
        }
        ExprKind::Unary { op: Op::Amp, value, .. } => {
            let ExprKind::Name { path, .. } = typer.program.expr_kind(value) else { return };
            let Found::Decl(id) = typer.program.found(value, &typer.library) else { return };
            let decl = *typer.program.decl(id);
            if typer.program.path(path).len() != 2 || decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
                return;
            }
            let ty = typer.declared(id);
            typer.program.scope_of(decl.scope).owner.is_some_and(|owner| typer.is_plain_class(owner))
                && matches!(typer.types.kind(ty.id), TyKind::Number(_))
        }
        ExprKind::Call { .. } => {
            let value = typer.quiet(operand);
            let object =
                matches!(typer.types.kind(value.ty.id), TyKind::Number(_)) || typer.plain_class(value.ty).is_some();
            value.place == Place::Temporary && object && !lifetime::has_own_address(typer, value.ty)
        }
        ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash, .. } => {
            let ty = typer.quiet(operand).ty;
            matches!(typer.types.kind(ty.id), TyKind::Number(_))
        }
        _ => false,
    };
    if none && !typer.reported_in(span.start, span.end) {
        typer.refuse_name(span.start, &ADDRESS, Symbol::NONE);
    }
}

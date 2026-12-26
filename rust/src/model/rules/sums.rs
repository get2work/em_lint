use crate::model::problem::Problem;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Place, Typer, Value};
use crate::model::types::{Owner, TyKind};
use crate::model::words::{Op, Symbol};

const CONTAINERS: &[&str] =
    &["std::map", "std::optional", "std::pair", "std::set", "std::shared_ptr", "std::unique_ptr", "std::vector"];
const OTHERS: &[&str] = &["std::string", "std::string_view", "color", "json_value", "vec2", "vec3"];

pub(super) fn check(typer: &mut Typer) {
    if typer.program.extent != Extent::Whole || !typer.is_whole() {
        return;
    }
    for id in typer.all_decls() {
        let decl = typer.program.decl(id);
        let Some(body) = decl.body else { continue };
        if decl.kind != DeclKind::Function
            || decl.scope != Program::FILE
            || decl.live != Live::Always
            || !decl.templates.is_empty()
            || decl.arguments.is_some()
            || decl.flags.has(Flags::CONSTEXPR)
            || decl.flags.has(Flags::CONSTEVAL)
            || typer.is_qualified(decl)
        {
            continue;
        }
        let StmtKind::Block(list) = typer.program.stmt_kind(body) else { continue };
        for k in list.start..list.end {
            let stmt = StmtId(typer.program.lists[k as usize]);
            let kind = typer.program.stmt_kind(stmt);
            if matches!(kind, StmtKind::Return(_) | StmtKind::Throw(_)) {
                break;
            }
            if let Some((op, left, right)) = sum(&typer.program, kind) {
                check_sum(typer, op, left, right);
            }
        }
    }
}

fn sum(program: &Program, stmt: StmtKind) -> Option<(Op, ExprId, ExprId)> {
    match stmt {
        StmtKind::Local(locals) if locals.len() == 1 => {
            let local = program.decl(program.list::<DeclId>(locals).next()?);
            let Init::Value(expr) = local.init else { return None };
            let ExprKind::Binary { op: Op::Plus, left, right } = program.expr_kind(expr) else { return None };
            (program.node(local.ty?) == TypeNode::Auto).then_some((Op::Plus, left, right))
        }
        StmtKind::Expr(expr) => match program.expr_kind(expr) {
            ExprKind::Assign { op: Op::PlusAssign, target, value } => Some((Op::PlusAssign, target, value)),
            _ => None,
        },
        _ => None,
    }
}

fn object(typer: &mut Typer, expr: ExprId) -> Option<(Value, u16)> {
    let ExprKind::Name { .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = typer.program.decl(id);
    let node = match typer.program.node(decl.ty?) {
        TypeNode::Reference(to, _) => typer.program.node(to),
        other => other,
    };
    if !matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter)
        || !matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function)
        || !matches!(node, TypeNode::Named { .. })
    {
        return None;
    }
    let value = typer.quiet(expr);
    let TyKind::Class(Owner::Library(k), _) = typer.types.kind(value.ty.id) else { return None };
    let known = value.place == Place::Object && !value.ty.constant && !typer.is_open(value.ty);
    known.then_some((value, k))
}

fn check_sum(typer: &mut Typer, op: Op, left: ExprId, right: ExprId) {
    let Some((a, x)) = object(typer, left) else { return };
    let Some((b, y)) = object(typer, right) else { return };
    let (first, second) = (typer.library.type_name(x), typer.library.type_name(y));
    let refused = |a, b| CONTAINERS.contains(&a) && (CONTAINERS.contains(&b) || OTHERS.contains(&b));
    if x == y || !(refused(first, second) || refused(second, first)) {
        return;
    }
    let free =
        |decl: &Decl| decl.flags.has(Flags::FRIEND) || typer.program.scope_of(decl.scope).kind != ScopeKind::Class;
    let covered = typer.library.refuses(x, &format!("{}:{second}", op.text()));
    if covered || typer.decls_named(Symbol::operator(op)).any(free) {
        return;
    }
    let problem = Problem::Operand { op, left: a.ty, right: Some(b.ty) };
    typer.report(typer.start(left), problem, &[a, b]);
}

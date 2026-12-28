use crate::model::problem::Problem;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, StmtId, StmtKind, TypeNode};
use crate::model::typer::{Answer, Place, Typer, Value};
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
            if let Some((op, left, right)) = sum(&typer.program, kind) {
                check_sum(typer, op, left, right);
            }
            if matches!(kind, StmtKind::Return(_) | StmtKind::Throw(_)) {
                break;
            }
        }
    }
}

fn sum(program: &Program, stmt: StmtKind) -> Option<(Op, ExprId, ExprId)> {
    match stmt {
        StmtKind::Local(locals) if locals.len() == 1 => {
            let local = program.decl(program.list::<DeclId>(locals).next()?);
            let Init::Value(expr) = local.init else { return None };
            let ExprKind::Binary { op, left, right } = program.expr_kind(expr) else { return None };
            let ty = program.node(local.ty?);
            let boolean = matches!(ty, TypeNode::Named { path, .. } if matches!(program.path(path), [part] if part.name == Symbol::BOOL));
            match op {
                Op::Plus if ty == TypeNode::Auto => Some((op, left, right)),
                Op::Equal if ty == TypeNode::Auto || boolean => Some((op, left, right)),
                _ => None,
            }
        }
        StmtKind::Return(Some(expr)) => match program.expr_kind(expr) {
            ExprKind::Binary { op: Op::Equal, left, right } => Some((Op::Equal, left, right)),
            _ => None,
        },
        StmtKind::Expr(expr) => match program.expr_kind(expr) {
            ExprKind::Assign { op: Op::PlusAssign, target, value } => Some((Op::PlusAssign, target, value)),
            _ => None,
        },
        _ => None,
    }
}

fn object(typer: &mut Typer, expr: ExprId) -> Option<(Value, Option<u16>)> {
    let ExprKind::Name { .. } = typer.program.expr_kind(expr) else { return None };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return None };
    let decl = typer.program.decl(id);
    let node = match typer.program.node(decl.ty?) {
        TypeNode::Reference(to, _) => typer.program.node(to),
        other => other,
    };
    let node = match node {
        TypeNode::Const(inner) => typer.program.node(inner),
        other => other,
    };
    if !matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter)
        || !matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::Function)
        || !matches!(node, TypeNode::Named { .. } | TypeNode::Pointer(_))
    {
        return None;
    }
    let value = typer.quiet(expr);
    let k = match typer.types.kind(value.ty.id) {
        TyKind::Class(Owner::Library(k), _) => Some(k),
        TyKind::Class(Owner::Script(_), _) if typer.plain_class(value.ty).is_some() => None,
        TyKind::Pointer(to) if matches!(typer.types.kind(to.id), TyKind::Class(Owner::Script(_), _)) => None,
        _ => return None,
    };
    let known = value.place == Place::Object && !typer.is_open(value.ty);
    known.then_some((value, k))
}

fn refused_pair(op: Op, first: &str, second: &str) -> bool {
    let container = |a, b| CONTAINERS.contains(&a) && (CONTAINERS.contains(&b) || OTHERS.contains(&b));
    if first == second {
        return false;
    }
    if op == Op::Equal {
        let view_or_point = matches!(second, "std::string_view" | "vec2" | "vec3");
        let sequence = view_or_point || matches!(second, "std::string" | "std::vector");
        let owned = sequence || matches!(second, "std::shared_ptr" | "std::unique_ptr");
        return match first {
            "std::vector" => sequence,
            "std::shared_ptr" => sequence || second == "std::unique_ptr",
            "std::unique_ptr" => view_or_point || second == "std::vector",
            "std::set" => owned,
            "std::pair" => owned || second == "std::set",
            "std::map" => owned || matches!(second, "std::set" | "std::pair"),
            "color" | "json_value" => {
                owned || matches!(second, "std::set" | "std::pair" | "std::map" | "json_value" | "color")
            }
            "std::string" => matches!(second, "std::vector" | "std::unique_ptr" | "vec2" | "vec3"),
            "vec2" | "vec3" => second == "std::string_view",
            _ => false,
        };
    }
    if container(first, second) || container(second, first) {
        return true;
    }
    match (first, second) {
        ("color" | "json_value", _) => OTHERS.contains(&second),
        (_, "color" | "json_value") => OTHERS.contains(&first),
        ("std::string_view", "vec2" | "vec3") | ("vec2" | "vec3", "std::string_view") => true,
        ("std::string_view", "std::string") | ("vec2" | "vec3", "std::string" | "vec2" | "vec3") => {
            op == Op::PlusAssign
        }
        _ => false,
    }
}

fn check_sum(typer: &mut Typer, op: Op, left: ExprId, right: ExprId) {
    let Some((a, x)) = object(typer, left) else { return };
    let Some((b, y)) = object(typer, right) else { return };
    if op != Op::Equal && (a.ty.constant || b.ty.constant) {
        return;
    }
    match (x, y) {
        (Some(x), Some(y)) => {
            let (first, second) = (typer.library.type_name(x), typer.library.type_name(y));
            if !refused_pair(op, first, second) || typer.library.refuses(x, &format!("{}:{second}", op.text())) {
                return;
            }
        }
        (None, Some(k)) if matches!(typer.types.kind(a.ty.id), TyKind::Class(..)) => {
            let name = typer.library.type_name(k);
            if !matches!((op, name), (Op::Plus, "std::set" | "std::map") | (Op::Equal, "std::set"))
                || !typer.program.unread.is_empty()
                || a.ty.constant
                || b.ty.constant
            {
                return;
            }
            let conversions = typer.conversions(a.ty);
            let constructors = typer.constructors(a.ty);
            if !conversions.complete
                || !conversions.list.is_empty()
                || !constructors.complete
                || !constructors.list.is_empty()
                || !matches!(typer.bases(a.ty), Answer::Yes(bases) if bases.is_empty())
                || typer.decls_named(Symbol::operator(op)).next().is_some()
                || op == Op::Equal && typer.decls_named(Symbol::operator(Op::Spaceship)).next().is_some()
            {
                return;
            }
        }
        (Some(_), None) if matches!(typer.types.kind(b.ty.id), TyKind::Class(..)) => return,
        (Some(k), None) | (None, Some(k)) => {
            let name = typer.library.type_name(k);
            let refused = match op {
                Op::Equal if x.is_some() => matches!(name, "std::map" | "color" | "json_value"),
                Op::Equal => matches!(
                    name,
                    "std::string"
                        | "std::vector"
                        | "std::set"
                        | "std::pair"
                        | "std::shared_ptr"
                        | "std::unique_ptr"
                        | "vec2"
                        | "vec3"
                        | "std::string_view"
                ),
                Op::PlusAssign if x.is_none() => false,
                _ => {
                    CONTAINERS.contains(&name)
                        || matches!(name, "std::string" | "std::string_view" | "color" | "json_value")
                }
            };
            if !refused {
                return;
            }
        }
        _ => return,
    }
    let free =
        |decl: &Decl| decl.flags.has(Flags::FRIEND) || typer.program.scope_of(decl.scope).kind != ScopeKind::Class;
    if typer.decls_named(Symbol::operator(op)).any(free)
        || op == Op::Equal && typer.decls_named(Symbol::operator(Op::Spaceship)).any(free)
    {
        return;
    }
    let problem = Problem::Operand { op, left: a.ty, right: Some(b.ty) };
    typer.report(typer.start(left), problem, &[a, b]);
}

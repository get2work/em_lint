use super::problem::{AccessUse, Problem};
use super::program::{self, Found, Live};
use super::syntax::{ExprKind, TypeNode};
use super::typer::{Shape, Typer, Value};
use super::types::{Owner, QTy, TyKind};

/// `operands` by position: `Comparison` = pointer, number; `Argument` = argument, called value; else the base first.
pub fn silent(typer: &Typer, problem: &Problem, operands: &[Value]) -> bool {
    match typer.context.live {
        live if matches!(problem, Problem::Other { kind, .. } if kind.live.contains(&live)) => {}
        Live::Always if !matches!(problem, Problem::Other { .. }) => {}
        Live::Discarded if matches!(problem, Problem::NoMember { .. }) => {}
        Live::Discarded if matches!(problem, Problem::NotAClass { .. }) && has_written_type(typer, operands) => {}
        _ => return true,
    }
    if compared_types(problem).into_iter().flatten().any(|ty| typer.is_open(ty)) {
        return true;
    }
    let shape = |k: usize| operands.get(k).map_or(Shape::Computed, |value| value.shape);
    let kind = |ty: QTy| typer.types.kind(ty.id);
    let is_number = |ty: QTy| matches!(kind(ty), TyKind::Number(_));
    let is_address = |ty: QTy| matches!(kind(ty), TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Null);
    match *problem {
        Problem::Arrow { base, arrow, called, library_argument } => {
            !matches!(shape(0), Shape::Name | Shape::Field | Shape::This)
                || library_argument && !called
                || arrow && is_address(base)
        }
        Problem::Comparison { .. } => !matches!(shape(1), Shape::Name | Shape::Literal),
        Problem::Argument { from, to, .. } => {
            let delegate = operands.get(1).is_some_and(|called| matches!(kind(called.ty), TyKind::Delegate(_)));
            let made = matches!((kind(from), kind(to)), (TyKind::Class(..), TyKind::Class(Owner::Script(_), _)));
            let field = delegate && made && shape(1) != Shape::Name;
            field || delegate && is_number(typer.types.referred(to).0)
        }
        Problem::VoidValue => operands
            .get(1)
            .is_some_and(|called| called.shape != Shape::Name && matches!(kind(called.ty), TyKind::Delegate(_))),
        Problem::Subscript { base, index, written } => {
            let class = matches!(kind(base), TyKind::Class(..));
            let float = matches!(kind(index), TyKind::Number(number) if number.is_float());
            let checked = class && (written || kind(index) == TyKind::Null || has_checked_index(typer, base));
            is_address(index) && !checked || class && float
        }
        Problem::Private { access, .. } => matches!(access, AccessUse::PlainWrite | AccessUse::Address),
        Problem::NoMember { name, call: true, .. } => {
            let name = typer.program.tokens.names.text(name);
            typer.library.has_function(name) && !NO_METHOD_EITHER.contains(&name)
        }
        Problem::Other { kind, parts } => kind.silent.is_some_and(|silent| silent(typer, &parts, operands)),
        _ => false,
    }
}

/// Refused as a method by the compiler. `step` and `sign` are accepted for any object, the others were not tried.
const NO_METHOD_EITHER: &[&str] = &[
    "abs",
    "clamp",
    "floor",
    "get",
    "hex_encode",
    "hypot",
    "key_down",
    "lerp",
    "log",
    "pow",
    "println",
    "round",
    "set",
    "time_ms",
];

fn has_checked_index(typer: &Typer, base: QTy) -> bool {
    match typer.types.kind(base.id) {
        TyKind::Class(Owner::Script(_), _) => true,
        TyKind::Class(Owner::Library(k), _) => matches!(typer.library.type_name(k), "std::map" | "std::unordered_map"),
        _ => false,
    }
}

fn has_written_type(typer: &Typer, operands: &[Value]) -> bool {
    let Some(expr) = operands.first().and_then(|value| value.expr) else { return false };
    if !matches!(typer.program.expr_kind(expr), ExprKind::Name { .. }) {
        return false;
    }
    let Found::Decl(decl) = typer.program.found(expr, &typer.library) else { return false };
    let decl = typer.program.decl(decl);
    match decl.ty.map(|ty| typer.program.node(ty)) {
        Some(TypeNode::Named { .. }) => true,
        Some(TypeNode::Auto) => matches!(decl.init, program::Init::Value(value)
            if matches!(typer.program.expr_kind(value), ExprKind::Literal(_))),
        _ => false,
    }
}

/// Problems about members are certain also for `std::vector<?>`, so they are not listed.
fn compared_types(problem: &Problem) -> [Option<QTy>; 2] {
    match *problem {
        Problem::Argument { from, to, .. }
        | Problem::Convert { from, to, .. }
        | Problem::Narrowing { from, to }
        | Problem::Cast { from, to }
        | Problem::ConstLost { from, to } => [Some(from), Some(to)],
        Problem::Operand { left, right, .. } => [Some(left), right],
        Problem::Comparison { pointer, number } => [Some(pointer), Some(number)],
        Problem::Arms { yes, no } => [Some(yes), Some(no)],
        Problem::Subscript { base, index, .. } => [Some(base), Some(index)],
        Problem::NotCallable { ty, .. }
        | Problem::TooMany { ty, .. }
        | Problem::NoDefault { ty }
        | Problem::Condition { ty }
        | Problem::Dereference { ty }
        | Problem::Iterate { ty }
        | Problem::NoSubscript { base: ty }
        | Problem::NotAClass { base: ty, .. }
        | Problem::BindTemporary { to: ty } => [Some(ty), None],
        Problem::Other { parts, .. } => parts.types,
        _ => [None, None],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::problem::{Kind, Parts};
    use crate::model::testing::Bench;
    use crate::model::typer::Init;
    use crate::model::words::Symbol;

    impl Bench {
        fn silent(&self, problem: Problem, shapes: &[(QTy, Shape)]) -> bool {
            let values: Vec<Value> = shapes.iter().map(|&(ty, shape)| Value::object(ty, shape)).collect();
            silent(&self.typer, &problem, &values)
        }
    }

    #[test]
    fn shape_decides_about_arrows_and_comparisons() {
        let mut case = Bench::new();
        let (vector, text, number) = (case.ty("vec3"), case.ty("const char*"), QTy::INT64);
        let arrow = |called, library_argument| Problem::Arrow { base: vector, arrow: true, called, library_argument };
        assert!(!case.silent(arrow(false, false), &[(vector, Shape::Name)]));
        assert!(!case.silent(arrow(true, true), &[(vector, Shape::Field)]));
        assert!(case.silent(arrow(false, true), &[(vector, Shape::Name)]));
        assert!(case.silent(arrow(true, false), &[(vector, Shape::Call)]));
        assert!(case.silent(arrow(true, false), &[(vector, Shape::Index)]));
        let compared = Problem::Comparison { pointer: text, number };
        assert!(!case.silent(compared, &[(text, Shape::Literal), (number, Shape::Name)]));
        assert!(case.silent(compared, &[(text, Shape::Literal), (number, Shape::Field)]));
        assert!(case.silent(compared, &[(text, Shape::Literal), (number, Shape::Call)]));
    }

    #[test]
    fn doubt_and_dead_code_are_silent() {
        let mut case = Bench::new();
        let open = case.ty("std::vector<what>");
        let problem = Problem::Convert { how: Init::Copy, from: open, to: QTy::INT32 };
        assert!(case.silent(problem, &[]));
        let missing = Problem::NoMember { base: open, name: Symbol::BEGIN, call: false };
        assert!(!case.silent(missing, &[]));
        case.typer.context.live = Live::Discarded;
        assert!(!case.silent(missing, &[]));
        assert!(case.silent(Problem::Condition { ty: QTy::INT32 }, &[]));
        case.typer.context.live = Live::WhenInstantiated;
        assert!(case.silent(missing, &[]));
    }

    #[test]
    fn kinds_from_other_files() {
        static HIDDEN: Kind = Kind {
            rule: "override",
            text: "`{name}` of {type} hides {number} methods of {type2}",
            live: &[Live::Always, Live::WhenInstantiated],
            silent: Some(|_, parts, _| parts.numbers[0] == 0),
        };
        let mut bench = Bench::new();
        let (known, open) = (bench.ty("vec2"), bench.ty("what"));
        let problem = |number, second| Problem::Other {
            kind: &HIDDEN,
            parts: Parts { names: [Symbol::BEGIN; 2], types: [Some(known), Some(second)], numbers: [number, 0] },
        };
        assert!(!bench.silent(problem(2, known), &[]));
        assert!(bench.silent(problem(0, known), &[]) && bench.silent(problem(2, open), &[]));
        let text = crate::model::render::message(&bench.typer, &problem(2, known));
        assert_eq!(text, "`begin` of `vec2` hides 2 methods of `vec2`");
        bench.typer.context.live = Live::WhenInstantiated;
        assert!(!bench.silent(problem(2, known), &[]));
        bench.typer.context.live = Live::Discarded;
        assert!(bench.silent(problem(2, known), &[]));
    }

    #[test]
    fn subscripts() {
        let mut case = Bench::new();
        let (vector, pointer, text) = (case.ty("std::vector<int32>"), case.ty("int32*"), case.ty("const char*"));
        let float = case.ty("float64");
        let at = |base, index, written| Problem::Subscript { base, index, written };
        assert!(case.silent(at(vector, text, false), &[]) && !case.silent(at(vector, text, true), &[]));
        case.class("G");
        let (own, map, queue) = (case.ty("G"), case.ty("std::map<int32, int32>"), case.ty("std::deque<int32>"));
        assert!(!case.silent(at(own, text, false), &[]) && !case.silent(at(map, text, false), &[]));
        assert!(case.silent(at(queue, text, false), &[]));
        assert!(case.silent(at(pointer, text, true), &[]) && case.silent(at(vector, float, false), &[]));
        assert!(!case.silent(at(pointer, float, false), &[]) && !case.silent(at(vector, vector, false), &[]));
    }
}

use super::problem::{AccessUse, Problem};
use super::program::{self, DeclKind, Extent, Flags, Found, Live, ScopeKind};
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
                || library_argument && !called && !typer.is_of(base, "std::weak_ptr")
                || arrow && is_address(base)
        }
        Problem::Comparison { .. } => !matches!(shape(1), Shape::Name | Shape::Literal),
        Problem::Argument { from, to, .. } => {
            let delegate = operands.get(1).is_some_and(|called| matches!(kind(called.ty), TyKind::Delegate(_)));
            let made = matches!((kind(from), kind(to)), (TyKind::Class(..), TyKind::Class(Owner::Script(_), _)));
            let field = delegate && made && shape(1) != Shape::Name;
            field || delegate && is_number(typer.types.referred(to).0) && !checked_delegate(typer, operands, to)
        }
        Problem::VoidValue => operands
            .get(1)
            .is_some_and(|called| called.shape != Shape::Name && matches!(kind(called.ty), TyKind::Delegate(_))),
        Problem::Subscript { base, index, written } => {
            let class = matches!(kind(base), TyKind::Class(..));
            let float = matches!(kind(index), TyKind::Number(number) if number.is_float());
            let text = matches!(kind(index), TyKind::Array(..));
            let checked = class && (written && text || kind(index) == TyKind::Null || has_checked_index(typer, base));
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

fn checked_delegate(typer: &Typer, operands: &[Value], to: QTy) -> bool {
    let [arg, called] = operands else { return false };
    let TyKind::Delegate(id) = typer.types.kind(called.ty.id) else { return false };
    let signature = typer.program.decl(id);
    if typer.program.extent != Extent::Whole
        || !typer.program.unread.is_empty()
        || typer.context.function.is_none()
        || typer.context.behind_return
        || typer.context.arguments.is_some()
        || typer.context.class.is_some()
        || signature.params.len() != 1
        || signature.flags.has(Flags::VARIADIC)
        || typer.types.referred(to).1.is_some()
    {
        return false;
    }
    let Some(expr) = called.expr else { return false };
    let ExprKind::Name { path, .. } = typer.program.expr_kind(expr) else { return false };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return false };
    let decl = typer.program.decl(id);
    let scope = typer.program.scope_of(decl.scope);
    if path.global
        || typer.program.path(path).len() != 1
        || !matches!(decl.kind, DeclKind::Parameter | DeclKind::Variable)
        || !matches!(scope.kind, ScopeKind::Function | ScopeKind::Block)
        || decl.live != Live::Always
        || scope.unsure
        || decl.flags.has(Flags::STATIC)
        || decl.flags.has(Flags::EXTERN)
    {
        return false;
    }
    match typer.types.kind(arg.ty.id) {
        TyKind::Null | TyKind::Array(..) => arg.shape == Shape::Literal,
        TyKind::Pointer(of) => !matches!(typer.types.kind(of.id), TyKind::Function(_)),
        TyKind::Enum(Owner::Script(_)) | TyKind::Class(Owner::Script(_), _) => {
            matches!(arg.shape, Shape::Name | Shape::Computed)
        }
        TyKind::Class(Owner::Library(k), _) => {
            arg.shape == Shape::Name && typer.is_owned_sequence(arg.ty) && typer.library.is_answered(k, "convert")
        }
        _ => false,
    }
}

/// Refused as a method by the compiler. `step`, `sign`, `ord` and others are accepted for any object of a class.
const NO_METHOD_EITHER: &[&str] = &[
    "Sleep",
    "abs",
    "acos",
    "acosh",
    "add_row",
    "alt_down",
    "ampm",
    "any_key_down",
    "asin",
    "asinh",
    "assert",
    "atan",
    "atan2",
    "atanh",
    "bind",
    "capture_window",
    "cbrt",
    "ceil",
    "clamp",
    "class_name",
    "color_from_rgba32",
    "confine_cursor",
    "contains_key",
    "copy_from_clipboard",
    "copy_to_clipboard",
    "copysign",
    "cos",
    "cosh",
    "cpu_active",
    "cpu_create",
    "cpu_features",
    "create_default_frame",
    "create_draggable_frame",
    "create_dropdown",
    "create_file_picker",
    "create_frame",
    "create_layer",
    "create_list",
    "create_menu",
    "create_multi_dropdown",
    "create_multi_options",
    "create_options",
    "create_popup",
    "create_sidebar_section",
    "create_sidebar_separator",
    "create_table",
    "create_tabs",
    "create_widget",
    "ctrl_down",
    "day",
    "day_name",
    "day_of_week",
    "day_of_year",
    "disable_cursor",
    "exp",
    "fabs",
    "find_window",
    "floor",
    "fmax",
    "fmin",
    "fmod",
    "free",
    "get",
    "get_all_hwnds",
    "get_default_layer",
    "get_focused_frame",
    "get_key_name",
    "get_key_state",
    "get_keys_down",
    "get_mouse_delta",
    "get_mouse_pos",
    "get_recent_key_input",
    "get_scroll_delta",
    "get_selected",
    "get_theme_color",
    "get_username",
    "get_window_class",
    "get_window_height",
    "get_window_pos",
    "get_window_process_id",
    "get_window_size",
    "get_window_thread_id",
    "get_window_title",
    "get_window_width",
    "gui_active",
    "hardware_threads",
    "hex_encode",
    "hour",
    "hour12",
    "hypot",
    "is_dark_theme",
    "is_foreground_window",
    "is_hovered",
    "is_leap",
    "is_window_active",
    "iso_parse",
    "key_combo",
    "key_down",
    "key_fired",
    "key_prev_down",
    "key_raw_down",
    "key_singlepress",
    "key_toggle",
    "keys_down_count",
    "last_sender_addr",
    "layer_count",
    "lerp",
    "load_sound",
    "load_sound_mem",
    "log",
    "log10",
    "log2",
    "malloc",
    "max",
    "min",
    "minute",
    "mono_us",
    "month",
    "month_name",
    "mouse_left_click",
    "mouse_middle_click",
    "mouse_move",
    "mouse_move_relative",
    "mouse_movement_received",
    "mouse_right_click",
    "mouse_scroll",
    "post_message",
    "pow",
    "print",
    "print_console",
    "println",
    "process_name",
    "push_bytes",
    "random_bool",
    "random_double",
    "random_gaussian",
    "random_seed",
    "realloc",
    "ref_process",
    "register_routine",
    "round",
    "scrolled_down",
    "scrolled_up",
    "second",
    "send_binary",
    "send_char",
    "send_key",
    "send_mouse_input",
    "send_text",
    "set",
    "set_dark_theme",
    "set_foreground_window",
    "set_items",
    "set_theme_color",
    "set_thread_priority",
    "shift_down",
    "show_toast",
    "sin",
    "sinh",
    "sleep_ms",
    "sleep_us",
    "sqrt",
    "stop_all_sounds",
    "tan",
    "tanh",
    "time_ms",
    "title",
    "unregister_routine",
    "year",
    "zydis_builder_build",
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
pub(crate) fn compared_types(problem: &Problem) -> [Option<QTy>; 2] {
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
        let (vector, pointer, text) = (case.ty("std::vector<int32>"), case.ty("int32*"), case.ty("const char[2]"));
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

mod formation;

use super::{format, kinds, named, typed, CONSTANT};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Arm, Constant, ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::{is_true, whole_range, Fault, Member, Typer};
use crate::model::types::{Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    NAMED_EXTENTS CONSTANT, "the compiler reads no `constexpr` array `{name}` with named sizes in both places; write the numbers or `const`";
    NAMED_EXTENT CONSTANT, "the compiler reads no `constexpr` array `{name}` with a named size here; write the numbers or `const`";
    TEMPLATE_SIZE CONSTANT, "a template argument cannot size the local object `{name}`; name its type instead";
    TEMPLATE_STATIC CONSTANT, "name the static member `{name}` through its class in a template argument";
    CONSTEXPR_VARIABLE CONSTANT, "a `constexpr` variable needs a constant, but `{name}` is known only at run time";
    CONSTEXPR_FUNCTION CONSTANT, "a `constexpr` variable needs a constant, but `{name}` is no `constexpr` function";
    CONSTEXPR_LATER CONSTANT, "a `constexpr` variable calls `{name}` before its definition";
    CONSTEXPR_LIST CONSTANT, "a `constexpr` variable cannot use the initializer list overload of `{name}`";
    CONSTEXPR_STRING CONSTANT, "a `constexpr` variable cannot read the length of a `std::string`";
    CONSTEXPR_ZERO CONSTANT, "a `constexpr` variable needs a constant, but this divides by zero";
    IF_VARIABLE CONSTANT, "`if constexpr` needs a constant, but `{name}` is known only at run time";
    IF_FUNCTION CONSTANT, "`if constexpr` needs a constant, but `{name}` is no `constexpr` function";
    ASSERT_FUNCTION CONSTANT, "`static_assert` needs a constant, but `{name}` is no `constexpr` function";
    SIZE_FUNCTION CONSTANT, "the size of an array must be a constant, but `{name}` is no `constexpr` function";
    TEMPLATE_FUNCTION CONSTANT, "a template argument must be a constant, but `{name}` is no `constexpr` function";
    CONSTINIT_VARIABLE CONSTANT, "a `constinit` variable needs a constant, but `{name}` is known only at run time";
    CONSTEXPR_FRACTION CONSTANT, "`{name}` is {type} and no constant for the compiler; declare it `constexpr`";
    ASSERT_VARIABLE CONSTANT, "`static_assert` needs a constant, but `{name}` is known only at run time";
    ASSERT_ZERO CONSTANT, "`static_assert` needs a constant, but this divides by zero";
    INDEX_ADDRESS super::DECLARATION, "cannot form this `decltype` template argument from the address of an indexed element";
    ASSERT_FALSE CONSTANT, "this `static_assert` is false";
    SIZE_VARIABLE CONSTANT, "the size of an array must be a constant, but `{name}` is known only at run time";
    SIZE_RANGE CONSTANT, "the size of an array must be positive, not {number}";
    ARRAY_COUNT CONSTANT, "the size of a `std::array` cannot be negative, but this is {number}";
    LABEL_VARIABLE "switch", "a `case` label must be a constant, but `{name}` is known only at run time";
    LABEL_FUNCTION "switch", "a `case` label must be a constant, but `{name}` is no `constexpr` function";
    ENUM_VARIABLE CONSTANT, "an enumerator needs a constant, but `{name}` is known only at run time";
    ENUM_FUNCTION CONSTANT, "an enumerator needs a constant, but `{name}` is no `constexpr` function";
    ENUM_LATER CONSTANT, "an enumerator needs a constant, but `{name}` is declared after it";
    ENUM_RANGE CONSTANT, "`{name}` = {number} does not fit the type of its enum";
    TEMPLATE_VARIABLE CONSTANT, "a template argument must be a constant, but `{name}` is known only at run time";
    TEMPLATE_ELEMENT CONSTANT, "a template argument cannot read an element of a plain array; use a `std::array` or a named constant";
    CONSTINIT_FUNCTION CONSTANT, "a `constinit` variable needs a constant, but `{name}` is no `constexpr` function";
    LABEL_FLOAT "switch", "a `case` label must be a whole number, not {type}";
    VECTOR CONSTANT, "`{name}` cannot be `constexpr`: {type} gets its memory at run time";
    FLOAT_RANGE CONSTANT, "this value does not fit `{name}`, which is {type}";
    UNSIZED CONSTANT, "the array `{name}` needs a size or values in braces";
    CONSTEVAL CONSTANT, "`{name}` runs at compile time, but `{name2}` is known only at run time";
    OVERFLOW CONSTANT, "this calculation leaves the range of {type}, so it is no constant";
    SHIFT CONSTANT, "a constant cannot be shifted by {number}: its type {type} has {number2} bits";
    IF_ZERO CONSTANT, "`if constexpr` needs a constant, but this divides by zero";
    SIZE_ZERO CONSTANT, "the size of an array must be a constant, but this divides by zero";
    LABEL_ZERO "switch", "a `case` label must be a constant, but this divides by zero";
    ENUM_ZERO CONSTANT, "an enumerator needs a constant, but this divides by zero";
    TEMPLATE_ZERO CONSTANT, "a template argument must be a constant, but this divides by zero";
    LOAD_ZERO CONSTANT, "`{name}` divides by zero, so the script stops while it is loaded";
    ASSERT_FRACTION CONSTANT, "`static_assert` cannot read `{name}`, because it is {type}; declare it `constexpr`";
    ENUM_WHOLE CONSTANT, "the value of `{name}` must be a whole number";
    SIZE_WHOLE CONSTANT, "the size of an array must be a whole number";
    TWO_LABELS "switch", "the value {number} has two `case` labels in this `switch`";
    ALWAYS_CALLS CONSTANT, "`{name}` cannot be `constexpr`: it always calls `{name2}`, which is not `constexpr`";
    CALL_OVERFLOW CONSTANT, "a constant is needed here, but this call leaves the range of {type}";
    CALL_INDEX CONSTANT, "a constant is needed here, but this call reads element {number} of {number2}";
    CALL_RANGE CONSTANT, "a constant is needed here, but this call loops over a `std::array`, which only works at run time";
    CALL_ZERO CONSTANT, "a constant is needed here, but this call divides by zero";
    CALL_THROWS CONSTANT, "a constant is needed here, but this call throws";
    INDEX CONSTANT, "index {number} is outside of `{name}`, which has {number2} elements";
}

/// For a variable, a function, a method, a function template and a division by zero; None: no message there.
struct Texts {
    of: [Option<&'static Kind>; 5],
    inside_constexpr: bool,
    parameters: bool,
}

fn texts(all: [Option<&'static Kind>; 5]) -> Texts {
    Texts { of: all, inside_constexpr: false, parameters: false }
}

fn of_constexpr() -> Texts {
    let function = Some(&CONSTEXPR_FUNCTION);
    let all = [Some(&CONSTEXPR_VARIABLE), function, function, function, Some(&CONSTEXPR_ZERO)];
    Texts { inside_constexpr: true, ..texts(all) }
}

fn of_constinit() -> Texts {
    let function = Some(&CONSTINIT_FUNCTION);
    texts([Some(&CONSTINIT_VARIABLE), function, function, function, None])
}

fn of_if() -> Texts {
    let function = Some(&IF_FUNCTION);
    Texts { inside_constexpr: true, ..texts([Some(&IF_VARIABLE), function, function, function, Some(&IF_ZERO)]) }
}

fn of_assert() -> Texts {
    let function = Some(&ASSERT_FUNCTION);
    Texts { parameters: true, ..texts([Some(&ASSERT_VARIABLE), function, function, function, Some(&ASSERT_ZERO)]) }
}

fn of_size() -> Texts {
    let function = Some(&SIZE_FUNCTION);
    Texts { inside_constexpr: true, ..texts([Some(&SIZE_VARIABLE), function, function, function, Some(&SIZE_ZERO)]) }
}

fn of_label() -> Texts {
    let function = Some(&LABEL_FUNCTION);
    Texts { parameters: true, ..texts([Some(&LABEL_VARIABLE), function, None, function, Some(&LABEL_ZERO)]) }
}

fn of_enum() -> Texts {
    let function = Some(&ENUM_FUNCTION);
    texts([Some(&ENUM_VARIABLE), function, function, function, Some(&ENUM_ZERO)])
}

fn of_template() -> Texts {
    let function = Some(&TEMPLATE_FUNCTION);
    texts([Some(&TEMPLATE_VARIABLE), function, None, function, Some(&TEMPLATE_ZERO)])
}

const DEPTH: u32 = 48;

const RUN_TIME: &[&str] = &[
    "abs",
    "acos",
    "align_up",
    "asin",
    "atan",
    "atan2",
    "bswap",
    "cbrt",
    "ceil",
    "chr",
    "clamp",
    "clz",
    "copysign",
    "cos",
    "cosh",
    "deg_to_rad",
    "ease_in",
    "exp",
    "fabs",
    "floor",
    "fmax",
    "fmin",
    "fmod",
    "fract",
    "get_tickcount64",
    "hex_to_int",
    "hypot",
    "int_to_str",
    "is_nan",
    "is_pow2",
    "lerp",
    "log",
    "log10",
    "log2",
    "max",
    "min",
    "mono_us",
    "next_pow2",
    "now_ms",
    "ord",
    "popcount",
    "pow",
    "rad_to_deg",
    "rand_int",
    "rotl",
    "round",
    "saturate",
    "set_bit",
    "sign",
    "sin",
    "smoothstep",
    "sqrt",
    "std::ceil",
    "std::floor",
    "std::fmod",
    "std::gcd",
    "std::hypot",
    "std::isdigit",
    "std::isnan",
    "std::lerp",
    "std::log",
    "std::popcount",
    "std::pow",
    "std::repeat",
    "std::round",
    "std::sin",
    "std::sqrt",
    "std::stod",
    "std::stoi",
    "std::to_string",
    "std::to_upper",
    "std::toupper",
    "std::trim",
    "step",
    "tan",
    "tanh",
    "test_bit",
    "time_ms",
    "unix_seconds",
    "uptime_ms",
    "wrap",
];
const ELEMENTS: &[&str] = &[
    "std::array",
    "std::optional",
    "std::shared_ptr",
    "std::string",
    "std::string_view",
    "std::unique_ptr",
    "std::vector",
];
const COMPILE_TIME: &[&str] = &["std::clamp", "std::max", "std::min", "std::move"];

#[derive(Clone, Copy)]
enum Blocker {
    Variable(Symbol, DeclKind, ScopeId),
    Function(Symbol),
    Method(Symbol),
    Template(Symbol),
    Zero,
}

impl Typer {
    pub(in crate::model) fn instance_enums(&mut self, decls: &[DeclId], function: Option<ScopeId>) {
        let Some(function) = function.filter(|_| self.program.extent == Extent::Whole) else { return };
        for &id in decls {
            let decl = self.program.decl(id);
            if decl.kind != DeclKind::Enumerator || decl.live != Live::WhenInstantiated {
                continue;
            }
            let Init::Value(value) = decl.init else { continue };
            let Some(outer) = self.program.scope_of(decl.scope).parent else { continue };
            let block = self.program.scope_of(outer);
            if block.kind != ScopeKind::Block || block.parent != Some(function) || block.unsure {
                continue;
            }
            let known = match self.program.expr_kind(value) {
                ExprKind::Literal(Literal::Number(..)) => true,
                ExprKind::Name { .. } => matches!(self.program.found(value, &self.library), Found::Decl(other)
                    if self.program.decl(other).scope == Program::FILE || self.program.decl(other).scope == decl.scope),
                ExprKind::Call { callee, args } if args.is_empty() => {
                    matches!(self.call_blocker(callee), Some(Blocker::Function(_)))
                }
                _ => false,
            };
            if known {
                enumerator(self, id, value);
            }
        }
    }

    pub(in crate::model) fn instance_constant(&mut self, id: DeclId) {
        let decl = *self.program.decl(id);
        if decl.kind != DeclKind::Variable
            || decl.flags.has(Flags::STATIC)
            || self.program.extent != Extent::Whole
            || self.context.lambda.is_some()
            || self.context.behind_return
        {
            return;
        }
        let Some(function) = self.context.function else { return };
        let caller = *self.program.decl(function);
        if caller.scope != Program::FILE
            || caller.templates.is_empty()
            || caller.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL))
        {
            return;
        }
        if decl.live == Live::WhenInstantiated && caller.constraint.is_none() {
            super::templates::instance_values(self, &decl, &caller);
        }
        let Init::Value(expr) = decl.init else { return };
        if !decl.flags.has(Flags::CONSTEXPR) {
            return;
        }
        let base = match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => expr,
            ExprKind::Member { base, arrow: false, .. } => base,
            _ => return,
        };
        let Found::Decl(source) = self.program.found(base, &self.library) else { return };
        let source = self.program.decl(source);
        let local = source.kind == DeclKind::Variable && source.scope == decl.scope && !source.flags.has(Flags::STATIC);
        if !local && source.kind != DeclKind::Parameter || source.flags.has(Flags::CONSTEXPR) || source.at >= decl.at {
            return;
        }
        let name = source.name;
        let (input, output) = (self.quiet(expr).ty, self.declared(id));
        if [input, output].iter().all(|ty| matches!(self.types.kind(ty.id), TyKind::Number(_)))
            && matches!(self.blocker(expr, 0), Some(Blocker::Variable(..)))
        {
            let problem = crate::model::problem::Problem::Other { kind: &CONSTEXPR_VARIABLE, parts: named(name) };
            self.report(self.start(expr), problem, &[]);
        }
    }

    fn blocker(&mut self, expr: ExprId, depth: u32) -> Option<Blocker> {
        if depth > DEPTH {
            return None;
        }
        let next = depth + 1;
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => match self.program.found(expr, &self.library) {
                Found::Decl(id) => self.variable_blocker(id, next),
                _ => None,
            },
            ExprKind::Unary { op: Op::Plus | Op::Minus | Op::Not | Op::Tilde, value, .. } => self.blocker(value, next),
            ExprKind::Binary { op: Op::And | Op::Or, left, .. } => self.blocker(left, next),
            ExprKind::Binary { op, left, right } => {
                if matches!(op, Op::Slash | Op::Percent) {
                    let zero = self.constant(right).is_some_and(|value| !is_true(value));
                    let number = self.quiet(left).ty;
                    if zero && matches!(self.types.kind(number.id), TyKind::Number(_)) {
                        return Some(Blocker::Zero);
                    }
                }
                let simple = matches!(op, Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent)
                    || matches!(op, Op::Equal | Op::NotEqual | Op::Less | Op::Greater | Op::LessEqual)
                    || matches!(op, Op::GreaterEqual | Op::Amp | Op::Pipe | Op::Caret);
                if !simple {
                    return None;
                }
                self.blocker(left, next).or_else(|| self.blocker(right, next))
            }
            ExprKind::Conditional { test, .. } => self.blocker(test, next),
            ExprKind::Cast { value, .. } => self.blocker(value, next),
            ExprKind::Call { callee, args } => self
                .call_blocker(callee)
                .or_else(|| self.argument_blocker(callee, args, next))
                .or_else(|| self.receiver_blocker(callee))
                .or_else(|| self.size_blocker(callee, args)),
            ExprKind::Member { .. } => {
                let ty = self.quiet(expr).ty;
                let is_plain = matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Enum(_));
                self.object_blocker(expr).filter(|_| is_plain)
            }
            ExprKind::Index { base, args } => {
                if !self.is_read_in_memory(base) {
                    return None;
                }
                let args: Vec<ExprId> = self.program.list(args).collect();
                self.object_blocker(base).or_else(|| args.into_iter().find_map(|arg| self.blocker(arg, next)))
            }
            ExprKind::Unary { op: Op::Star, value, .. } if self.is_read_in_memory(value) => self.object_blocker(value),
            _ => None,
        }
    }

    /// The compiler reads no element of a list, not even of a `const` one with known values, and follows no pointer.
    fn is_read_in_memory(&mut self, list: ExprId) -> bool {
        let ty = self.quiet(list).ty;
        let ty = self.types.referred(ty).0;
        match self.types.kind(ty.id) {
            TyKind::Array(..) => true,
            TyKind::Pointer(_) => true,
            TyKind::Class(Owner::Library(k), _) => ELEMENTS.contains(&self.library.type_name(k)),
            _ => false,
        }
    }

    /// Only a `constexpr` object has constant members, and `constexpr` members are no exception.
    fn object_blocker(&mut self, expr: ExprId) -> Option<Blocker> {
        let (mut next, mut member) = (expr, Symbol::NONE);
        for _ in 0..DEPTH {
            next = match self.program.expr_kind(next) {
                ExprKind::Member { base, path, .. } => {
                    member = self.program.path(path).last()?.name;
                    base
                }
                ExprKind::Index { base, .. } => base,
                ExprKind::This => return Some(Blocker::Variable(member, DeclKind::Field, Program::FILE)),
                ExprKind::Name { .. } => {
                    let Found::Decl(id) = self.program.found(next, &self.library) else { return None };
                    let decl = *self.program.decl(id);
                    let kept = match decl.kind {
                        DeclKind::Variable | DeclKind::Parameter => true,
                        DeclKind::Field => !decl.flags.has(Flags::STATIC),
                        _ => false,
                    };
                    let changes = kept && !decl.flags.has(Flags::CONSTEXPR);
                    return changes.then_some(Blocker::Variable(decl.name, decl.kind, decl.scope));
                }
                _ => return None,
            };
        }
        None
    }

    /// `std::size(list)` calls a method of a `std::vector` or `std::array`, which has no value at compile time.
    fn size_blocker(&mut self, callee: ExprId, args: List) -> Option<Blocker> {
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return None };
        let list = self.program.list::<ExprId>(args).next().filter(|_| args.len() == 1)?;
        if self.library.function_name(k) != "std::size" {
            return None;
        }
        let ty = self.quiet(list).ty;
        let is_list = matches!(self.types.kind(self.types.referred(ty).0.id), TyKind::Class(Owner::Library(_), _));
        is_list.then(|| Blocker::Function(self.program.tokens.names.add("std::size")))
    }

    fn receiver_blocker(&mut self, callee: ExprId) -> Option<Blocker> {
        let ExprKind::Member { base, .. } = self.program.expr_kind(callee) else { return None };
        let object = self.quiet(base).ty;
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.id) else { return None };
        self.object_blocker(base).filter(|_| self.library.type_name(k).starts_with("std::"))
    }

    fn variable_blocker(&mut self, id: DeclId, depth: u32) -> Option<Blocker> {
        let decl = *self.program.decl(id);
        let field = decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC);
        let kept = field || matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter);
        if !kept || decl.flags.has(Flags::CONSTEXPR) {
            return None;
        }
        let declared = self.declared(id);
        let (ty, binding) = self.types.referred(declared);
        let is_kind = match self.types.kind(ty.id) {
            TyKind::Number(_) | TyKind::Enum(_) => true,
            TyKind::Pointer(_) => !ty.constant && binding.is_none(),
            _ => false,
        };
        if self.is_open(ty) || !is_kind {
            return None;
        }
        let variable = Some(Blocker::Variable(decl.name, decl.kind, decl.scope));
        if field {
            return variable.filter(|_| binding.is_none());
        }
        if binding.is_some() {
            let around = self.program.scope_of(decl.scope).kind;
            let of_call = around == ScopeKind::Block && !decl.flags.has(Flags::STATIC);
            return variable.filter(|_| decl.kind == DeclKind::Parameter || of_call || !ty.constant);
        }
        if !ty.constant || decl.kind == DeclKind::Parameter {
            return variable;
        }
        match decl.init {
            Init::Value(value) => {
                let known = self.run_time_constants.get(&id).copied();
                let blocked = known.unwrap_or_else(|| {
                    self.run_time_constants.insert(id, false);
                    let blocked =
                        matches!(self.blocker(value, depth), Some(Blocker::Variable(..) | Blocker::Function(_)));
                    self.run_time_constants.insert(id, blocked);
                    blocked
                });
                variable.filter(|_| blocked)
            }
            _ => None,
        }
    }

    fn is_in_constexpr(&self, scope: ScopeId) -> bool {
        let mut next = Some(scope);
        while let Some(scope) = next {
            let here = self.program.scope_of(scope);
            let owner = here.owner.filter(|_| here.kind == ScopeKind::Function).map(|owner| self.program.decl(owner));
            if owner.is_some_and(|owner| owner.flags.has(Flags::CONSTEXPR) && !owner.flags.has(Flags::CONSTEVAL)) {
                return true;
            }
            next = here.parent;
        }
        false
    }

    fn call_blocker(&mut self, callee: ExprId) -> Option<Blocker> {
        let is_method = matches!(self.program.expr_kind(callee), ExprKind::Member { .. });
        let list = match self.program.expr_kind(callee) {
            ExprKind::Name { .. } => match self.program.found(callee, &self.library) {
                Found::Functions(list) => list,
                Found::Library(LibraryName::Function(k)) => {
                    let name = self.library.function_name(k);
                    let known = self.program.extent != Extent::Part && RUN_TIME.contains(&name);
                    return known.then(|| Blocker::Function(self.program.tokens.names.add(name)));
                }
                _ => return None,
            },
            ExprKind::Member { base, path, .. } if path.end == path.start + 1 => {
                let object = self.quiet(base).ty;
                let class = self.plain_class(self.types.referred(object).0)?;
                let name = self.program.path(path)[0].name;
                self.members_named(class, name)
            }
            _ => return None,
        };
        let plain = |&id: &DeclId| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Function && !decl.flags.has(Flags::CONSTEXPR)
        };
        if list.is_empty() || !list.iter().all(plain) {
            return None;
        }
        let name = self.program.decl(list[0]).name;
        let is_template = |&id: &DeclId| !self.program.decl(id).templates.is_empty();
        Some(match list.iter().any(is_template) {
            true if is_method => return None,
            true => Blocker::Template(name),
            false if is_method => Blocker::Method(name),
            false => Blocker::Function(name),
        })
    }

    /// A `constexpr` function reads the number it takes by value.
    fn argument_blocker(&mut self, callee: ExprId, args: List, depth: u32) -> Option<Blocker> {
        let ExprKind::Name { .. } = self.program.expr_kind(callee) else { return None };
        let list = match self.program.found(callee, &self.library) {
            Found::Functions(list) => list,
            Found::Library(LibraryName::Function(k)) if COMPILE_TIME.contains(&self.library.function_name(k)) => {
                let args: Vec<ExprId> = self.program.list::<ExprId>(args).collect();
                return args.into_iter().find_map(|arg| self.blocker(arg, depth));
            }
            _ => return None,
        };
        let [function] = list[..] else { return None };
        let decl = *self.program.decl(function);
        if !decl.flags.has(Flags::CONSTEXPR) || args.len() != decl.params.len() {
            return None;
        }
        let params: Vec<DeclId> = self.program.list::<DeclId>(decl.params).collect();
        let args: Vec<ExprId> = self.program.list::<ExprId>(args).collect();
        for (param, arg) in params.into_iter().zip(args) {
            let ty = self.declared(param);
            if matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Parameter(_)) {
                if let Some(blocker @ Blocker::Variable(..)) = self.blocker(arg, depth) {
                    return Some(blocker);
                }
            }
        }
        None
    }

    fn overflows(&mut self, expr: ExprId, depth: u32) -> bool {
        if depth > DEPTH {
            return false;
        }
        let whole = |typer: &mut Typer, expr| match typer.constant(expr) {
            Some(Constant::Int(value)) => Some(value),
            _ => None,
        };
        let at = self.start(expr);
        let ty = self.quiet(expr).ty.without_const();
        let bits: i64 = match self.types.kind(ty.id) {
            TyKind::Number(Number::Int32) => 32,
            TyKind::Number(Number::Int64) => 64,
            _ => 0,
        };
        let is_out = |value: i128| bits > 0 && !(-(1i128 << (bits - 1))..1i128 << (bits - 1)).contains(&value);
        match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus, value, .. } => {
                let Some(given) = whole(self, value) else { return self.overflows(value, depth + 1) };
                if is_out(-given) {
                    self.refuse(at, &OVERFLOW, typed(ty, Symbol::NONE));
                }
                is_out(-given)
            }
            ExprKind::Binary { op: Op::And | Op::Or, .. } => false,
            ExprKind::Binary { op, left, right } => {
                if self.overflows(left, depth + 1) || self.overflows(right, depth + 1) {
                    return true;
                }
                let (Some(a), Some(b)) = (whole(self, left), whole(self, right)) else { return false };
                let result = match op {
                    Op::Plus => a.checked_add(b),
                    Op::Minus => a.checked_sub(b),
                    Op::Star => a.checked_mul(b),
                    Op::ShiftLeft | Op::ShiftRight => {
                        let wrong = bits > 0 && !(0..i128::from(bits)).contains(&b);
                        if wrong {
                            let by = b.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
                            self.refuse(at, &SHIFT, Parts { numbers: [by, bits], ..typed(ty, Symbol::NONE) });
                        }
                        return wrong;
                    }
                    _ => return false,
                };
                let wrong = result.is_some_and(is_out);
                if wrong {
                    self.refuse(at, &OVERFLOW, typed(ty, Symbol::NONE));
                }
                wrong
            }
            _ => false,
        }
    }

    fn calls_own_method(&self, callee: ExprId) -> bool {
        matches!(self.program.found(callee, &self.library), Found::Functions(list)
            if self.program.scope_of(self.program.decl(list[0]).scope).kind == ScopeKind::Class)
    }

    /// A call with a parameter of the `constexpr` function may be a constant for the compiler, and so may one of an overload.
    fn always_same(&mut self, callee: ExprId, args: List) -> bool {
        let is_literal = |arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(_));
        if !self.program.list::<ExprId>(args).all(is_literal) {
            return false;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        list.iter().all(|&other| other == list[0] || self.same_parameters(list[0], other) == Some(true))
    }

    fn always_called(&mut self, expr: ExprId, depth: u32) -> Option<Symbol> {
        if depth > DEPTH {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Call { callee, args }
                if self.program.extent == Extent::Whole
                    && matches!(self.program.found(callee, &self.library), Found::Library(LibraryName::Function(k))
                        if self.library.function_name(k) == "std::max" && args.len() == 2) =>
            {
                let args: Vec<ExprId> = self.program.list(args).collect();
                args.into_iter().find_map(|arg| self.always_called(arg, depth + 1))
            }
            ExprKind::Call { callee, args } => match self.call_blocker(callee)? {
                Blocker::Function(name) if !self.calls_own_method(callee) && self.always_same(callee, args) => {
                    Some(name)
                }
                _ => None,
            },
            ExprKind::Binary { op: Op::And | Op::Or, left, .. } => self.always_called(left, depth + 1),
            ExprKind::Binary { left, right, .. } => {
                self.always_called(left, depth + 1).or_else(|| self.always_called(right, depth + 1))
            }
            ExprKind::Unary { value, .. } | ExprKind::Cast { value, .. } => self.always_called(value, depth + 1),
            ExprKind::Conditional { test, .. } => self.always_called(test, depth + 1),
            _ => None,
        }
    }

    fn fraction(&mut self, expr: ExprId, depth: u32) -> Option<(Symbol, QTy)> {
        if depth > DEPTH {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                let (decl, ty) = (*self.program.decl(id), self.declared(id));
                let read = decl.kind == DeclKind::Variable && ty.constant && !decl.flags.has(Flags::CONSTEXPR);
                let float = matches!(self.types.kind(ty.id), TyKind::Number(number) if number.is_float());
                (read && float).then_some((decl.name, ty.without_const()))
            }
            ExprKind::Cast { value, .. } | ExprKind::Unary { op: Op::Not, value, .. } => {
                self.fraction(value, depth + 1)
            }
            ExprKind::Binary { op: Op::Equal | Op::NotEqual | Op::Less | Op::Greater, left, right } => {
                self.fraction(left, depth + 1).or_else(|| self.fraction(right, depth + 1))
            }
            _ => None,
        }
    }

    /// `static_assert(part(7, 0) == 0)` with a `constexpr` function that divides
    fn fails(&mut self, expr: ExprId) -> bool {
        let span = self.program.expr_span(expr);
        let tokens = &self.program.tokens;
        let mut within = tokens.at_offset(span.start)..tokens.at_offset(span.end);
        if !within.any(|k| tokens.is(k, Op::OpenParen) || tokens.is(k, Op::OpenBracket)) {
            return false;
        }
        let Some(fault) = self.fault(expr) else { return false };
        if self.reported_in(span.start, span.end) {
            return true;
        }
        let (kind, parts) = match fault {
            Fault::Overflow(number) => (&CALL_OVERFLOW, typed(QTy::number(number), Symbol::NONE)),
            Fault::Shift(by, number) => {
                let bits = i64::from(number.bits());
                (&SHIFT, Parts { numbers: [by, bits], ..typed(QTy::number(number), Symbol::NONE) })
            }
            Fault::Index(at, count) => (&CALL_INDEX, Parts { numbers: [at, count], ..Parts::default() }),
            Fault::Range => (&CALL_RANGE, Parts::default()),
            Fault::Zero => (&CALL_ZERO, Parts::default()),
            Fault::Thrown => (&CALL_THROWS, Parts::default()),
        };
        self.refuse(span.start, kind, parts);
        true
    }

    fn need_constant(&mut self, expr: ExprId, texts: Texts) -> bool {
        let Some(blocker) = self.blocker(expr, 0) else { return !self.fails(expr) };
        if let Blocker::Variable(_, kind, scope) = blocker {
            let counts = texts.inside_constexpr || texts.parameters && kind == DeclKind::Parameter;
            if !counts && self.is_in_constexpr(scope) {
                return true;
            }
        }
        let (k, name) = match blocker {
            Blocker::Variable(name, ..) => (0, name),
            Blocker::Function(name) => (1, name),
            Blocker::Method(name) => (2, name),
            Blocker::Template(name) => (3, name),
            Blocker::Zero => (4, Symbol::NONE),
        };
        if let Some(kind) = texts.of[k] {
            self.refuse_name(self.start(expr), kind, name);
        }
        false
    }

    /// A method of a local class is not read before it is called.
    fn is_read_in_class(&self, value: ExprId, of: ScopeId) -> bool {
        let mut next = value;
        for _ in 0..DEPTH {
            next = match self.program.expr_kind(next) {
                ExprKind::Name { scope, .. } => return self.crosses(scope, of, |kind| kind == ScopeKind::Class),
                ExprKind::Unary { value, .. } | ExprKind::Cast { value, .. } => value,
                ExprKind::Binary { left: one, .. } | ExprKind::Conditional { test: one, .. } => one,
                _ => return false,
            };
        }
        false
    }

    fn is_no_argument(&mut self, blocker: Blocker) -> bool {
        let Blocker::Variable(name, kind, scope) = blocker else { return true };
        let local = self.program.scope_of(scope).kind == ScopeKind::Block;
        let same = |id: &DeclId| self.program.decl(*id).kind == kind;
        let found = self.program.scope_of(scope).named(name).find(same);
        kind == DeclKind::Parameter || local && found.is_some_and(|id| !self.declared(id).constant)
    }

    fn runtime_argument(&mut self, node: TypeNodeId, scope: ScopeId) -> Option<(u32, Symbol)> {
        let integer = |expr| {
            matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
        };
        let (path, at) = match self.program.node(node) {
            TypeNode::Named { path, .. } => (path, self.first_part(node)?),
            TypeNode::Value(value) => {
                let name = match self.program.expr_kind(value) {
                    ExprKind::Binary { op: Op::Plus, left, right } if integer(right) => left,
                    _ => value,
                };
                let ExprKind::Name { path, .. } = self.program.expr_kind(name) else { return None };
                (path, self.start(value))
            }
            _ => return None,
        };
        let &[part] = self.program.path(path) else { return None };
        if path.global || part.args.is_some() || self.reported_in(at, at) {
            return None;
        }
        let Found::Decl(id) = self.program.find_path(path, scope, &self.library) else { return None };
        let decl = *self.program.decl(id);
        let Init::Value(init) = decl.init else { return None };
        if decl.kind != DeclKind::Variable
            || decl.at >= at
            || decl.live != Live::Always
            || !decl.templates.is_empty()
            || decl.flags.has(Flags::STATIC.with(Flags::CONSTEXPR))
            || self.library.has_enumerator(self.program.tokens.names.text(part.name))
            || self.decls_named(part.name).any(|d| d.kind == DeclKind::Enumerator)
        {
            return None;
        }
        let literal = integer(init);
        let ty = self.declared(id);
        if !matches!(self.types.kind(ty.id), TyKind::Number(n) if !n.is_float()) {
            return None;
        }
        let runtime = if decl.scope == Program::FILE && !ty.constant {
            literal
        } else if decl.scope == scope && ty.constant {
            let Found::Decl(from) = self.program.found(init, &self.library) else { return None };
            matches!(self.variable_blocker(from, 0), Some(Blocker::Variable(_, DeclKind::Parameter, _)))
        } else {
            false
        };
        runtime.then_some((at, part.name))
    }

    fn made_values(&mut self, node: TypeNodeId) {
        let (node, pointer) = match self.program.node(node) {
            TypeNode::Pointer(inner) => (inner, true),
            _ => (node, false),
        };
        let TypeNode::Named { path, scope } = self.program.node(node) else { return };
        let Some(args) = self.program.path(path).last().and_then(|part| part.args) else { return };
        let here = self.program.scope_of(scope);
        let local = self.program.extent == Extent::Whole && here.kind == ScopeKind::Block;
        let owner = here.parent.map(|id| self.program.scope_of(id)).filter(|s| s.kind == ScopeKind::Function);
        let mut direct = local
            && !here.unsure
            && self.program.unread.is_empty()
            && owner.and_then(|s| s.owner).is_some_and(|id| {
                let f = self.program.decl(id);
                f.kind == DeclKind::Function
                    && f.scope == Program::FILE
                    && f.templates.is_empty()
                    && !f.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL))
            });
        let params: Vec<(bool, Option<TypeNodeId>)> = match self.program.find_path(path, scope, &self.library) {
            Found::Decl(class) if self.program.decl(class).kind == DeclKind::Class => {
                let decl = self.program.decl(class);
                direct = direct
                    && decl.scope == Program::FILE
                    && decl.inner.is_some()
                    && decl.constraint.is_none()
                    && args.len() == decl.templates.len()
                    && !self.program.is_specialised(class)
                    && self.program.scope_of(Program::FILE).named(decl.name).count() == 1;
                let params = self.program.list::<DeclId>(decl.templates);
                params
                    .map(|id| {
                        let param = self.program.decl(id);
                        let value = param.kind == DeclKind::ValueParameter;
                        direct &= !param.flags.has(Flags::PACK) && (!value || param.ty.is_some());
                        (value, param.ty)
                    })
                    .collect()
            }
            Found::Library(LibraryName::Type(k)) if !pointer && self.library.type_name(k) == "std::array" => {
                direct &= args.len() == 2;
                if local && args.len() == 2 {
                    let count = self.program.list(args).nth(1);
                    if let Some(TypeNode::Value(value)) = count.map(|node| self.program.node(node)) {
                        self.array_argument(value);
                    }
                }
                vec![(false, None), (true, None)]
            }
            _ => return,
        };
        let supplied = self.program.list::<TypeNodeId>(args).collect::<Vec<_>>();
        for (arg, (value_slot, target)) in supplied.into_iter().zip(params) {
            if !value_slot {
                continue;
            }
            let scalar = direct
                && target.is_none_or(|node| {
                    let ty = self.resolve(node);
                    matches!(self.types.kind(ty.id), TyKind::Number(n) if !n.is_float())
                });
            if scalar {
                if let Some((at, name)) = self.runtime_argument(arg, scope) {
                    self.refuse_name(at, &TEMPLATE_VARIABLE, name);
                    continue;
                }
            }
            let TypeNode::Value(value) = self.program.node(arg) else { continue };
            let at = self.start(value);
            if pointer {
                if scalar
                    && matches!(self.program.expr_kind(value), ExprKind::Index { .. })
                    && self.reads_plain_array(value, 0)
                    && !self.reported_in(at, at)
                {
                    self.refuse(at, &TEMPLATE_ELEMENT, Default::default());
                }
                continue;
            }
            if local && !self.reported_in(at, at) {
                self.object_argument(value);
            }
            if (self.reads_plain_array(value, 0) || local && self.returns_array_element(value))
                && !self.reported_in(at, at)
            {
                self.refuse(at, &TEMPLATE_ELEMENT, Default::default());
            }
        }
    }

    fn object_argument(&mut self, value: ExprId) {
        let at = self.start(value);
        match self.program.expr_kind(value) {
            ExprKind::SizeOf => {
                let Some(&scope) = self.program.homes.get(&value) else { return };
                let tokens = &self.program.tokens;
                let first = tokens.at_offset(at);
                let Some(name) = tokens.name(first + 2) else { return };
                if tokens.name(first) != Some(Symbol::SIZEOF)
                    || !tokens.is(first + 1, Op::OpenParen)
                    || !tokens.is(first + 3, Op::CloseParen)
                    || tokens.get(first + 3).end != self.program.expr_span(value).end
                {
                    return;
                }
                let Found::Decl(id) = self.program.find(&[name], false, scope, at, &self.library) else { return };
                let decl = self.program.decl(id);
                let local = decl.kind == DeclKind::Variable
                    && decl.scope == scope
                    && !decl.flags.has(Flags::STATIC.with(Flags::CONSTEXPR));
                if decl.at < at && (decl.kind == DeclKind::Parameter || local) {
                    let ty = self.declared(id);
                    let ty = self.types.referred(ty).0;
                    if matches!(self.types.kind(ty.id), TyKind::Class(..)) && !self.is_open(ty) {
                        self.refuse_name(at, &TEMPLATE_SIZE, name);
                    }
                }
            }
            ExprKind::Member { base, path, arrow: false } => {
                let Found::Decl(id) = self.program.found(base, &self.library) else { return };
                let decl = self.program.decl(id);
                if decl.kind != DeclKind::Variable || decl.scope != Program::FILE || !decl.flags.has(Flags::CONSTEXPR) {
                    return;
                }
                let &[part] = self.program.path(path) else { return };
                let object = self.quiet(base);
                let Some(class) = self.plain_class(object.ty) else { return };
                let [field] = self.members_named(class, part.name)[..] else { return };
                let member = self.program.decl(field);
                if member.kind == DeclKind::Field
                    && member.flags.has(Flags::STATIC)
                    && member.flags.has(Flags::CONSTEXPR)
                {
                    self.refuse_name(at, &TEMPLATE_STATIC, part.name);
                }
            }
            _ => {}
        }
    }

    fn array_argument(&mut self, value: ExprId) {
        let at = self.start(value);
        if self.reported_in(at, at) {
            return;
        }
        match self.constant(value) {
            Some(Constant::Int(n)) if n < 0 => {
                let Ok(n) = i64::try_from(n) else { return };
                self.refuse(at, &ARRAY_COUNT, Parts { numbers: [n, 0], ..Parts::default() });
            }
            Some(Constant::Float(_)) => {
                let name = self.program.tokens.names.add("N");
                self.refuse_name(at, &super::templates::VALUE_WHOLE, name);
            }
            _ => {}
        }
    }

    fn returns_array_element(&mut self, value: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(value) else { return false };
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        let &[id] = list.as_slice() else { return false };
        let decl = self.program.decl(id);
        if decl.scope != Program::FILE
            || !decl.flags.has(Flags::CONSTEXPR)
            || !decl.templates.is_empty()
            || decl.params.len() != args.len()
            || self.program.scope_of(decl.scope).named(decl.name).count() != 1
            || !self
                .program
                .list(args)
                .all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
        {
            return false;
        }
        let Some(StmtKind::Block(body)) = decl.body.map(|body| self.program.stmt_kind(body)) else { return false };
        let Some(stmt) = self.program.list(body).next().filter(|_| body.len() == 1) else { return false };
        let StmtKind::Return(Some(expr)) = self.program.stmt_kind(stmt) else { return false };
        let ExprKind::Index { base, .. } = self.program.expr_kind(expr) else { return false };
        let Found::Decl(array) = self.program.found(base, &self.library) else { return false };
        let table = self.program.decl(array);
        table.scope == Program::FILE && table.flags.has(Flags::CONSTEXPR) && self.reads_plain_array(expr, 0)
    }

    fn reads_plain_array(&mut self, value: ExprId, depth: u32) -> bool {
        match self.program.expr_kind(value) {
            _ if depth > DEPTH => false,
            ExprKind::Binary { left, right, .. } => {
                self.reads_plain_array(left, depth + 1) || self.reads_plain_array(right, depth + 1)
            }
            ExprKind::Index { base, .. } if matches!(self.program.expr_kind(base), ExprKind::Name { .. }) => {
                let ty = self.quiet(base).ty;
                matches!(self.types.kind(ty.id), TyKind::Array(..))
            }
            _ => false,
        }
    }

    pub(super) fn template_values(&mut self, node: TypeNodeId, depth: u32) {
        if depth > DEPTH {
            return;
        }
        let path = match self.program.node(node) {
            TypeNode::Named { path, .. } => path,
            TypeNode::Const(inner)
            | TypeNode::Pointer(inner)
            | TypeNode::Reference(inner, _)
            | TypeNode::Array(inner, _) => return self.template_values(inner, depth + 1),
            _ => return,
        };
        for part in self.program.path(path).to_vec() {
            let Some(args) = part.args else { continue };
            for arg in self.program.list::<TypeNodeId>(args).collect::<Vec<_>>() {
                match self.program.node(arg) {
                    TypeNode::Value(value) => {
                        let blocker = self.blocker(value, 0).filter(|&one| match one {
                            Blocker::Variable(_, _, of) => !self.is_read_in_class(value, of),
                            _ => true,
                        });
                        let is_read = matches!(
                            self.program.expr_kind(value),
                            ExprKind::Member { .. } | ExprKind::Index { .. } | ExprKind::Call { .. }
                        );
                        if blocker.is_some_and(|one| is_read || self.is_no_argument(one)) {
                            self.need_constant(value, of_template());
                        }
                    }
                    TypeNode::Named { path, scope } => {
                        let found = self.program.find_path(path, scope, &self.library);
                        let blocker = match found {
                            Found::Decl(id) => self.variable_blocker(id, 0),
                            _ => None,
                        };
                        let blocker = blocker.filter(
                            |one| !matches!(one, Blocker::Variable(_, _, scope) if self.is_in_constexpr(*scope)),
                        );
                        let blocker = blocker.filter(|&one| match one {
                            Blocker::Variable(_, _, of) => {
                                self.is_no_argument(one) && !self.crosses(scope, of, |kind| kind == ScopeKind::Class)
                            }
                            _ => true,
                        });
                        if let (Some(Blocker::Variable(name, ..)), Some(at)) = (blocker, self.first_part(arg)) {
                            self.refuse_name(at, &TEMPLATE_VARIABLE, name);
                        } else {
                            self.template_values(arg, depth + 1);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

pub(super) fn check(typer: &mut Typer) {
    let formed = formation::available(typer);
    if formed {
        formation::check(typer);
    }
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.live != Live::Always {
            continue;
        }
        match decl.kind {
            DeclKind::Assert => {
                let in_class = typer.program.scope_of(decl.scope).kind == ScopeKind::Class;
                let may_call = |typer: &mut Typer, test| matches!(typer.blocker(test, 0), Some(Blocker::Function(_)));
                if let Some(test) = decl.constraint.filter(|&test| !in_class || !may_call(typer, test)) {
                    if decl.scope == Program::FILE {
                        assertion_name(typer, test);
                    }
                    assertion(typer, test);
                }
            }
            DeclKind::Enumerator => {
                if let Init::Value(value) = decl.init {
                    let before = typer.reports.len();
                    enumerator(typer, id, value);
                    let Some([report]) = typer.reports.get(before..) else { continue };
                    let super::Problem::Other { kind, .. } = report.problem else { continue };
                    if formed
                        && report.local.is_none()
                        && report.at == typer.start(value)
                        && [&OVERFLOW, &ENUM_FUNCTION, &ENUM_VARIABLE, &CONSTEXPR_FRACTION].contains(&kind)
                    {
                        typer.reports[before].local = formation::enumerator(typer, &decl, value);
                    }
                }
            }
            DeclKind::Enum => counted(typer, id),
            _ => {}
        }
    }
}

fn enumerator(typer: &mut Typer, id: DeclId, value: ExprId) {
    let decl = *typer.program.decl(id);
    let first = match typer.program.expr_kind(value) {
        ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent, left, right }
            if typer.program.extent == Extent::Whole
                && matches!(typer.program.expr_kind(right), ExprKind::Literal(Literal::Number(..)))
                && typer.program.scope_of(decl.scope).owner.is_some_and(|owner| {
                    let owner = typer.program.decl(owner);
                    owner.scope == Program::FILE && owner.flags.has(Flags::SCOPED)
                }) =>
        {
            left
        }
        _ => value,
    };
    if let ExprKind::Name { .. } = typer.program.expr_kind(first) {
        if let Found::Decl(other) = typer.program.found(first, &typer.library) {
            let other = typer.program.decl(other);
            if other.kind == DeclKind::Enumerator
                && other.scope == decl.scope
                && other.at > decl.at
                && !typer.program.decls.iter().any(|one| one.name == other.name && one.kind == DeclKind::Variable)
            {
                typer.refuse_name(typer.start(first), &ENUM_LATER, other.name);
                return;
            }
        }
    }
    if !typer.need_constant(value, of_enum()) || typer.overflows(value, 0) {
        return;
    }
    if let (ExprKind::Name { .. } | ExprKind::Cast { .. }, Some((name, ty))) =
        (typer.program.expr_kind(value), typer.fraction(value, 0))
    {
        return typer.refuse(typer.start(value), &CONSTEXPR_FRACTION, typed(ty, name));
    }
    let value = match typer.constant(value) {
        Some(Constant::Int(value)) => value,
        Some(Constant::Float(_)) => return typer.refuse_name(typer.start(value), &ENUM_WHOLE, decl.name),
        None => return,
    };
    let Some(owner) = typer.program.scope_of(decl.scope).owner else { return };
    if enum_range(typer, owner).is_some_and(|(low, high)| value < low || value > high) {
        out_of_enum(typer, id, value);
    }
}

fn out_of_enum(typer: &mut Typer, id: DeclId, value: i128) {
    let decl = *typer.program.decl(id);
    let parts = Parts { numbers: [value.clamp(i64::MIN.into(), i64::MAX.into()) as i64, 0], ..named(decl.name) };
    typer.refuse(decl.at, &ENUM_RANGE, parts);
}

fn enum_range(typer: &mut Typer, id: DeclId) -> Option<(i128, i128)> {
    let decl = *typer.program.decl(id);
    let Some(base) = decl.ty else {
        return decl.flags.has(Flags::SCOPED).then(|| whole_range(Number::Int32)).flatten();
    };
    let base = typer.resolve(base);
    match typer.types.kind(base.id) {
        TyKind::Number(Number::Bool) => Some((0, 1)),
        TyKind::Number(number) => whole_range(number),
        _ => None,
    }
}

fn counted(typer: &mut Typer, id: DeclId) {
    let Some((_, high)) = enum_range(typer, id) else { return };
    let Some(inner) = typer.program.decl(id).inner else { return };
    let mut last = Some(-1);
    for one in typer.program.scope_of(inner).decls().collect::<Vec<_>>() {
        let decl = *typer.program.decl(one);
        if decl.kind != DeclKind::Enumerator {
            continue;
        }
        last = match decl.init {
            Init::None => last.map(|value| value + 1),
            Init::Value(value) => match typer.constant(value) {
                Some(Constant::Int(value)) if value <= high => Some(value),
                _ => None,
            },
            _ => None,
        };
        if let Some(value) = last.filter(|&value| decl.init == Init::None && value > high) {
            return out_of_enum(typer, one, value);
        }
    }
}

pub(super) fn body_assertion(typer: &mut Typer, within: Option<DeclId>, test: ExprId) {
    let before = typer.reports.len();
    if let Some(at) = within.and_then(|owner| formation::index_address(typer, owner, test)) {
        typer.refuse(at, &INDEX_ADDRESS, Parts::default());
        return;
    }
    assertion(typer, test);
    let Some([report]) = typer.reports.get(before..) else { return };
    let at = typer.start(test);
    if report.at == at && matches!(report.problem, super::Problem::Other { kind, .. } if kind == &ASSERT_VARIABLE) {
        if let Some(demand) = within.and_then(|id| formation::assertion(typer, id, test)) {
            typer.reports[before].local = Some(LocalCheck::Formation { demand, at });
        }
    }
}

fn assertion_name(typer: &mut Typer, test: ExprId) {
    let name = match typer.program.expr_kind(test) {
        ExprKind::Name { .. } => test,
        ExprKind::Call { callee, args } if args.is_empty() => callee,
        _ => return,
    };
    let ExprKind::Name { path, scope: Program::FILE } = typer.program.expr_kind(name) else { return };
    let [part] = typer.program.path(path) else { return };
    if !path.global
        && part.args.is_none()
        && typer.program.extent == Extent::Whole
        && typer.program.unread.is_empty()
        && typer.program.scope_of(Program::FILE).opened.is_empty()
        && typer.program.found(name, &typer.library) == Found::Nothing
        && !typer.library.is_known_somewhere(typer.program.tokens.names.text(part.name))
        && typer.is_whole()
    {
        typer.value(test, Default::default());
    }
}

pub(super) fn assertion(typer: &mut Typer, test: ExprId) {
    if !typer.need_constant(test, of_assert()) || typer.overflows(test, 0) {
        return;
    }
    if let Some((name, ty)) = typer.fraction(test, 0) {
        typer.refuse(typer.start(test), &ASSERT_FRACTION, typed(ty, name));
    } else if typer.constant(test).map_or_else(
        || {
            let program = &typer.program;
            let entry = |id| program.decl(id).kind == DeclKind::Function && program.decl(id).body.is_some();
            let has_main = program.scope_of(Program::FILE).named(Symbol::MAIN).any(entry);
            program.extent == Extent::Whole && has_main && typer.failed_comparison(test) && typer.is_whole()
        },
        |value| !is_true(value),
    ) && !needs_macro_of_includer(typer, test)
    {
        typer.refuse(typer.start(test), &ASSERT_FALSE, Parts::default());
    }
}

/// `enum { N = 0 ERROR_LIST(ONE) }; static_assert(N == 4);`: the file that includes this one can define `ERROR_LIST`.
fn needs_macro_of_includer(typer: &Typer, test: ExprId) -> bool {
    if typer.program.extent != Extent::Part {
        return false;
    }
    let tokens = &typer.program.tokens;
    let own_name = |k: u32| tokens.name(k).filter(|name| !name.is_reserved());
    let span = typer.program.expr_span(test);
    if !(tokens.at_offset(span.start)..tokens.at_offset(span.end)).any(|k| own_name(k).is_some()) {
        return false;
    }
    let declared: HashSet<Symbol> = typer.program.decls.iter().map(|decl| decl.name).collect();
    (0..tokens.len()).filter_map(own_name).any(|name| {
        let text = tokens.names.text(name);
        let in_capitals = text.len() > 1 && !text.contains(|c: char| c.is_ascii_lowercase());
        in_capitals && !declared.contains(&name) && !typer.library.is_known_somewhere(text)
    })
}

pub(super) fn run_time_name(typer: &mut Typer, test: ExprId) -> Option<Symbol> {
    match typer.blocker(test, 0)? {
        Blocker::Variable(name, _, scope) if !typer.is_in_constexpr(scope) => Some(name),
        _ => None,
    }
}

/// Labels written as numbers only belong to the old rule for repeated labels.
pub(super) fn labels(typer: &mut Typer, body: StmtId) {
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return };
    let mut seen: HashMap<i128, (bool, ExprId)> = HashMap::default();
    for stmt in typer.program.list::<StmtId>(list).collect::<Vec<_>>() {
        let StmtKind::Case(Some(value)) = typer.program.stmt_kind(stmt) else { continue };
        let is_name = matches!(typer.program.expr_kind(value), ExprKind::Name { .. })
            && matches!(typer.program.found(value, &typer.library), Found::Decl(id)
                if matches!(typer.program.decl(id).kind, DeclKind::Variable | DeclKind::Enumerator))
            || matches!(typer.program.expr_kind(value), ExprKind::Binary { .. } | ExprKind::Call { .. });
        let written = matches!(typer.program.expr_kind(value), ExprKind::Literal(_));
        let Some(Constant::Int(number)) = typer.constant(value).filter(|_| is_name || written) else { continue };
        if let Some((_, previous)) = seen.insert(number, (is_name, value)).filter(|&(before, _)| before || is_name) {
            let shown = number.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
            let parts = Parts { numbers: [shown, 0], ..Parts::default() };
            let before = typer.reports.len();
            typer.refuse(typer.start(value), &TWO_LABELS, parts);
            if let Some(&body) = typer.case_bodies.get(&value) {
                let literal = |expr| {
                    matches!(
                        typer.program.expr_kind(expr),
                        ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_))))
                    )
                };
                let closed = |expr| {
                    literal(expr)
                        || matches!(typer.program.expr_kind(expr), ExprKind::Binary { left, right, .. } if literal(left) && literal(right))
                };
                if typer.reports.len() > before
                    && i32::try_from(number).is_ok()
                    && typer.case_bodies.get(&previous) == Some(&body)
                    && closed(previous)
                    && closed(value)
                {
                    typer.reports[before].local = Some(LocalCheck::Body(body));
                }
            }
            return;
        }
    }
}

pub(super) fn always_calls(typer: &mut Typer, id: DeclId, body: StmtId) {
    let decl = *typer.program.decl(id);
    let checked = decl.kind == DeclKind::Function
        && decl.flags.has(Flags::CONSTEXPR)
        && !decl.flags.has(Flags::CONSTEVAL)
        && decl.templates.is_empty();
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return };
    for stmt in typer.program.list::<StmtId>(list).take_while(|_| checked).collect::<Vec<_>>() {
        let (called, last) = match typer.program.stmt_kind(stmt) {
            StmtKind::Local(locals) if locals.len() > 1 => return,
            StmtKind::Return(Some(value)) => (typer.always_called(value, 0), true),
            StmtKind::Local(locals) => {
                let Some(local) = typer.program.list::<DeclId>(locals).next() else { return };
                let Init::Value(value) = typer.program.decl(local).init else { return };
                let called = match typer.program.expr_kind(value) {
                    ExprKind::Braces { items, .. } if typer.program.extent == Extent::Whole => {
                        let ty = typer.declared(local);
                        if !matches!(typer.types.kind(ty.id), TyKind::Array(..)) {
                            continue;
                        }
                        let items: Vec<ExprId> = typer.program.list(items).collect();
                        items.into_iter().find_map(|item| typer.always_called(item, 0))
                    }
                    _ => typer.always_called(value, 0),
                };
                (called, false)
            }
            _ => return,
        };
        if let Some(name) = called {
            let parts = Parts { names: [decl.name, name], ..Parts::default() };
            typer.refuse(decl.at, &ALWAYS_CALLS, parts);
            return;
        }
        if last {
            return;
        }
    }
}

pub(super) fn condition(typer: &mut Typer, test: ExprId) {
    typer.need_constant(test, of_if());
}

pub(super) fn label(typer: &mut Typer, value: ExprId) {
    let ty = typer.quiet(value).ty;
    if matches!(typer.types.kind(ty.id), TyKind::Number(number) if number.is_float()) {
        let known = match typer.program.expr_kind(value) {
            ExprKind::Literal(_) => true,
            ExprKind::Name { .. } => matches!(typer.program.found(value, &typer.library), Found::Decl(id)
                if typer.program.decl(id).kind == DeclKind::Variable
                    && typer.program.decl(id).flags.has(Flags::CONSTEXPR)),
            _ => false,
        };
        if !known && typer.fraction(value, 0).is_none() {
            return;
        }
        let span = typer.program.expr_span(value);
        if !typer.reported_in(span.start, span.end) {
            let before = typer.reports.len();
            typer.refuse(span.start, &LABEL_FLOAT, typed(ty.without_const(), Symbol::NONE));
            if typer.reports.len() > before && matches!(typer.program.expr_kind(value), ExprKind::Literal(_)) {
                typer.reports[before].local = typer.case_bodies.get(&value).copied().map(LocalCheck::Body);
            }
        }
        return;
    }
    let before = typer.reports.len();
    typer.need_constant(value, of_label());
    let Some(&body) = typer.case_bodies.get(&value) else { return };
    let [report] = &mut typer.reports[before..] else { return };
    let super::Problem::Other { kind, .. } = report.problem else { return };
    let ExprKind::Call { callee, args } = typer.program.expr_kind(value) else { return };
    if kind != &LABEL_FUNCTION || !args.is_empty() {
        return;
    }
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return };
    let [id] = list[..] else { return };
    let function = typer.program.decl(id);
    if function.body.is_some() && function.params.is_empty() && !function.flags.has(Flags::CONSTEVAL) {
        report.local = Some(LocalCheck::Body(body));
    }
}

/// `constexpr int32 grid[N][N] = {{...}};` outside of a function; with written numbers it compiles.
fn named_extents(typer: &mut Typer, decl: &Decl) {
    let Some(TypeNode::Array(inner, Some(rows))) = decl.ty.map(|ty| typer.program.node(ty)) else { return };
    let TypeNode::Array(_, Some(columns)) = typer.program.node(inner) else { return };
    let is_name = |size| matches!(typer.program.expr_kind(size), ExprKind::Name { .. });
    let outside = matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
    let (Init::Braces(value) | Init::Value(value)) = decl.init else { return };
    let ExprKind::Braces { items, .. } = typer.program.expr_kind(value) else { return };
    let is_row = |item| matches!(typer.program.expr_kind(item), ExprKind::Braces { items, .. } if items.len() > 1);
    let is_listed = typer.program.list(items).any(is_row);
    let is_asked = decl.kind == DeclKind::Variable && decl.flags.has(Flags::CONSTEXPR) && outside && is_listed;
    if is_asked && is_name(rows) && is_name(columns) && !typer.reported_in(decl.at, decl.at) {
        typer.refuse_name(decl.at, &NAMED_EXTENTS, decl.name);
    } else if is_asked && (is_name(rows) || is_name(columns)) && !typer.reported_in(decl.at, decl.at) {
        typer.refuse_name(decl.at, &NAMED_EXTENT, decl.name);
    }
}

fn literal_calculation(program: &Program, value: ExprId) -> bool {
    let integer = |expr| {
        matches!(
            program.expr_kind(expr),
            ExprKind::Literal(Literal::Number(Number::Int32 | Number::Int64, Some(Constant::Int(_))))
        )
    };
    match program.expr_kind(value) {
        ExprKind::Literal(Literal::Number(Number::Float64, Some(Constant::Float(_)))) => true,
        ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::ShiftLeft | Op::ShiftRight, left, right } => {
            integer(left) && integer(right)
        }
        _ => false,
    }
}

pub(super) fn match_blocks(typer: &mut Typer, expr: ExprId) {
    if typer.program.extent != Extent::Whole {
        return;
    }
    let Some(found) = typer.program.matches.get(&expr) else { return };
    let literal = match typer.program.expr_kind(found.test) {
        ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n)))) => i64::try_from(n).ok(),
        _ => None,
    };
    for (index, arm) in found.arms.clone().into_iter().enumerate() {
        if let Arm::Block(body) = arm {
            let tokens = &typer.program.tokens;
            let open = tokens.at_offset(typer.program.stmts[body.0 as usize].1.start);
            let selected = index == 0
                && open >= 3
                && tokens.is(open - 3, Op::OpenBrace)
                && literal.is_some()
                && typer.number_at(open - 2) == literal;
            match_locals(typer, body, 0, selected);
        }
    }
}

fn ordinary_call(typer: &Typer, callee: ExprId, scope: ScopeId) -> bool {
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return false };
    let [id] = list[..] else { return false };
    let decl = typer.program.decl(id);
    decl.scope == scope
        && decl.kind == DeclKind::Function
        && decl.at < typer.start(callee)
        && decl.live == Live::Always
        && decl.body.is_some()
        && decl.params.is_empty()
        && decl.templates.is_empty()
        && decl.arguments.is_none()
        && decl.constraint.is_none()
        && !decl.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL).with(Flags::SPECIALIZED).with(Flags::VARIADIC))
        && typer.program.scope_of(scope).named(decl.name).eq([id])
}

fn match_test(typer: &mut Typer, test: ExprId) {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(test) else { return };
    let ExprKind::Name { scope, .. } = typer.program.expr_kind(callee) else { return };
    if !args.is_empty() || !ordinary_call(typer, callee, Program::FILE) {
        return;
    }
    if visited_match(typer, scope) {
        condition(typer, test);
    }
}

fn visited_match(typer: &Typer, mut scope: ScopeId) -> bool {
    while typer.program.scope_of(scope).kind == ScopeKind::Block {
        let block = typer.program.scope_of(scope);
        let Some(parent) = block.parent.filter(|_| !block.unsure && block.opened.is_empty()) else { return false };
        scope = parent;
    }
    formation::visited_function(typer, scope)
}

fn match_bound(typer: &mut Typer, decl: &Decl, selected: bool) {
    let Some(TypeNode::Array(element, size)) = decl.ty.map(|node| typer.program.node(node)) else { return };
    if decl.kind != DeclKind::Variable
        || decl.live != Live::Always
        || decl.init != Init::None
        || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
        || !typer.program.unread.is_empty()
        || std::iter::successors(Some(decl.scope), |&id| typer.program.scope_of(id).parent).any(|id| {
            let scope = typer.program.scope_of(id);
            scope.unsure
                || !scope.opened.is_empty()
                || scope.kind == ScopeKind::Class
                || scope.kind == ScopeKind::Function
                    && scope.owner.is_none_or(|id| {
                        let f = typer.program.decl(id);
                        f.kind != DeclKind::Function || f.scope != Program::FILE || !f.templates.is_empty()
                    })
        })
    {
        return;
    }
    let direct = selected
        && decl.tokens.is_none()
        && typer.program.stuck.is_empty()
        && visited_match(typer, decl.scope)
        && !crate::base::in_span(typer.after_exits(), decl.at as usize);
    let Some(size) = size else {
        if direct {
            let ty = typer.resolve(element);
            if matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
                typer.refuse_name(decl.at, &UNSIZED, decl.name);
            }
        }
        return;
    };
    let known = match typer.program.expr_kind(size) {
        ExprKind::Literal(Literal::Number(_, Some(Constant::Int(0)))) => direct,
        ExprKind::Literal(Literal::Number(_, Some(Constant::Float(_)))) => true,
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(size, &typer.library) else { return };
            let source = typer.program.decl(id);
            source.scope == Program::FILE
                && source.kind == DeclKind::Variable
                && source.at < decl.at
                && !source.flags.has(Flags::CONST.with(Flags::CONSTEXPR))
                && !typer.declared(id).constant
        }
        ExprKind::Call { callee, args } if args.is_empty() => {
            let Found::Functions(ids) = typer.program.found(callee, &typer.library) else { return };
            let [id] = ids[..] else { return };
            let f = typer.program.decl(id);
            f.scope == Program::FILE
                && f.params.is_empty()
                && f.templates.is_empty()
                && f.body.is_some()
                && f.at < decl.at
                && !f.flags.has(Flags::VARIADIC.with(Flags::CONSTEVAL).with(Flags::CONSTEXPR))
                && f.constraint.is_none()
        }
        _ => false,
    };
    if known {
        let ty = typer.resolve(element);
        if matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
            array_size(typer, size, decl);
        }
    }
}

fn match_locals(typer: &mut Typer, stmt: StmtId, depth: u32, selected: bool) {
    if depth > DEPTH {
        return;
    }
    match typer.program.stmt_kind(stmt) {
        StmtKind::Block(list) => {
            for k in list.start..list.end {
                match_locals(typer, StmtId(typer.program.lists[k as usize]), depth + 1, selected && k == list.start);
            }
        }
        StmtKind::Defer(inner) => match_locals(typer, inner, depth + 1, false),
        StmtKind::If { first: None, constant: true, test: Some(test), .. } => match_test(typer, test),
        StmtKind::Assert(test) if depth == 1 => match_assertion(typer, test),
        StmtKind::Local(locals) => {
            for k in locals.start..locals.end {
                let id = DeclId(typer.program.lists[k as usize]);
                let decl = *typer.program.decl(id);
                if depth == 1 {
                    match_bound(typer, &decl, selected);
                }
                let Init::Value(value) = decl.init else { continue };
                if decl.kind != DeclKind::Variable || decl.live != Live::Always || decl.flags.has(Flags::STATIC) {
                    continue;
                }
                if depth == 1 && !decl.flags.has(Flags::CONSTEXPR) {
                    match_format(typer, value);
                } else if decl.flags.has(Flags::CONSTEXPR) && literal_calculation(&typer.program, value) {
                    let ty = typer.declared(id);
                    if matches!(typer.types.kind(ty.id), TyKind::Number(_))
                        && typer.need_constant(value, of_constexpr())
                    {
                        constexpr_value(typer, id, value);
                    }
                }
            }
        }
        _ => {}
    }
}

fn match_assertion(typer: &mut Typer, test: ExprId) {
    let ExprKind::Binary { op: Op::Equal, left, right } = typer.program.expr_kind(test) else { return };
    let ExprKind::Literal(Literal::Number(_, Some(_))) = typer.program.expr_kind(right) else { return };
    let ExprKind::Call { callee, args } = typer.program.expr_kind(left) else { return };
    let ExprKind::Name { path, scope, .. } = typer.program.expr_kind(callee) else { return };
    let [part] = typer.program.path(path) else { return };
    if part.args.is_some() || !args.is_empty() || !visited_match(typer, scope) {
        return;
    }
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return };
    let [id] = list[..] else { return };
    let function = typer.program.decl(id);
    if function.scope == Program::FILE
        && function.live == Live::Always
        && function.body.is_some()
        && function.params.is_empty()
        && function.templates.is_empty()
        && !function.flags.has(Flags::CONSTEVAL.with(Flags::CONSTEXPR))
    {
        typer.refuse_name(typer.start(test), &ASSERT_FUNCTION, function.name);
    }
}

fn match_format(typer: &mut Typer, value: ExprId) {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(value) else { return };
    let ExprKind::Name { path, scope, .. } = typer.program.expr_kind(callee) else { return };
    let Some(first) = typer.program.list::<ExprId>(args).next() else { return };
    if typer.program.path(path).len() != 2
        || !matches!(typer.program.expr_kind(first), ExprKind::Literal(_) | ExprKind::Conditional { .. })
        || !visited_match(typer, scope)
        || format::checked_input(typer, args).is_none()
    {
        return;
    }
    let Found::Library(name) = typer.program.found(callee, &typer.library) else { return };
    format::call(typer, name, args);
}

fn setter_literal(typer: &Typer, decl: &Decl, value: ExprId) -> Option<LocalCheck> {
    if typer.program.extent != Extent::Whole || !typer.program.stuck.is_empty() || decl.live != Live::Always {
        return None;
    }
    let block = typer.program.scope_of(decl.scope);
    let scope = typer.program.scope_of(block.parent?);
    if block.kind != ScopeKind::Block || block.unsure || scope.kind != ScopeKind::Function || scope.unsure {
        return None;
    }
    let setter = scope.owner?;
    let function = typer.program.decl(setter);
    let tokens = &typer.program.tokens;
    if function.kind != DeclKind::Function
        || tokens.names.text(function.name) != "set"
        || !literal_calculation(&typer.program, value)
    {
        return None;
    }
    let body = typer.visited_body(setter, typer.start(value))?;
    (tokens.get(tokens.at_offset(function.at) + 1).at == body).then_some(LocalCheck::AccessorLiteral(body))
}

pub(super) fn variable(typer: &mut Typer, id: DeclId) {
    let decl = *typer.program.decl(id);
    named_extents(typer, &decl);
    let of_run_time = decl.flags.has(Flags::STATIC) && typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    if decl.flags.has(Flags::CONSTEXPR) && !of_run_time {
        let ty = typer.declared(id);
        let local = typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
        match decl.init {
            Init::Value(value) => {
                let of_address = match typer.types.kind(ty.id) {
                    TyKind::Reference(..) => {
                        !matches!(typer.program.expr_kind(value), ExprKind::Call { .. } | ExprKind::Binary { .. })
                    }
                    TyKind::Pointer(_) => !local,
                    _ => false,
                };
                if !of_address && typer.need_constant(value, of_constexpr()) {
                    let before = typer.reports.len();
                    constexpr_value(typer, id, value);
                    if let [report] = &typer.reports[before..] {
                        if local && report.at == typer.start(value) && !report.in_instance && report.local.is_none() {
                            typer.reports[before].local = setter_literal(typer, &decl, value);
                        }
                    }
                }
            }
            Init::None | Init::Braces(_) => runtime_list(typer, id),
            _ => {}
        }
    }
    if let Init::Value(value) = decl.init {
        load_zero(typer, id, value);
        let ty = typer.declared(id);
        let by_reference = matches!(typer.types.kind(ty.id), TyKind::Reference(..));
        let head = typer.head_of(&decl);
        let tokens = &typer.program.tokens;
        let local_static = decl.live == Live::Always
            && typer.program.extent == Extent::Whole
            && of_run_time
            && tokens.name(head) == Some(Symbol::STATIC)
            && tokens.name(head + 1) == Some(Symbol::CONSTINIT)
            && matches!(typer.types.kind(ty.id), TyKind::Number(_));
        if (tokens.name(head) == Some(Symbol::CONSTINIT) || local_static) && !by_reference {
            typer.need_constant(value, of_constinit());
        }
    }
    let mut node = decl.ty;
    if let (Some(TypeNode::Array(_, None)), Init::None) = (node.map(|node| typer.program.node(node)), decl.init) {
        let in_class = typer.program.scope_of(decl.scope).kind == ScopeKind::Class;
        let kept = decl.flags.has(Flags::EXTERN) || in_class && decl.flags.has(Flags::STATIC);
        if !kept && decl.tokens.is_none() && !typer.is_qualified(&decl) {
            typer.refuse_name(decl.at, &UNSIZED, decl.name);
        }
    }
    while let Some(TypeNode::Array(inner, size)) = node.map(|node| typer.program.node(node)) {
        if let Some(size) = size {
            array_size(typer, size, &decl);
        }
        node = Some(inner);
    }
    if let Some(node) = node {
        typer.template_values(node, 0);
        if decl.kind == DeclKind::Variable && decl.live == Live::Always && decl.templates.is_empty() {
            typer.made_values(node);
        }
    }
}

fn load_zero(typer: &mut Typer, id: DeclId, value: ExprId) {
    let decl = *typer.program.decl(id);
    let global = matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
    let ExprKind::Binary { op: Op::Slash, left, right } = typer.program.expr_kind(value) else { return };
    let whole = |expr| match typer.program.expr_kind(expr) {
        ExprKind::Literal(Literal::Number(_, Some(Constant::Int(value)))) => Some(value),
        _ => None,
    };
    if global && !decl.flags.has(Flags::CONSTEXPR) && whole(left).is_some() && whole(right) == Some(0) {
        typer.refuse_name(typer.start(value), &LOAD_ZERO, decl.name);
    }
}

fn is_runtime_list(typer: &Typer, ty: QTy) -> bool {
    matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
        if matches!(typer.library.type_name(k), "std::vector" | "std::map"))
}

fn runtime_list(typer: &mut Typer, id: DeclId) {
    let (ty, decl) = (typer.declared(id), *typer.program.decl(id));
    let local = typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
    let of_map = matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
        if typer.library.type_name(k) == "std::map");
    let proven = decl.scope == Program::FILE || local && !(of_map && decl.init != Init::None);
    if is_runtime_list(typer, ty) && proven {
        typer.refuse_local(&decl, decl.at, &VECTOR, typed(ty.without_const(), decl.name));
    }
}

fn runtime_field(typer: &mut Typer, value: ExprId) -> Option<Blocker> {
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(value) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let object = typer.quiet(base);
    let Member::Field { ty, decl: Some(field) } = typer.member(&object, part.name, false).yes()? else { return None };
    let field = typer.program.decl(field);
    if field.kind != DeclKind::Field
        || field.flags.has(Flags::STATIC)
        || !matches!(typer.types.kind(ty.id), TyKind::Number(_))
    {
        return None;
    }
    match typer.program.expr_kind(base) {
        ExprKind::Unary { op: Op::Star, value: pointer, .. } => {
            let Found::Decl(id) = typer.program.found(pointer, &typer.library) else { return None };
            let decl = *typer.program.decl(id);
            let ty = typer.declared(id);
            (decl.kind == DeclKind::Parameter && matches!(typer.types.kind(ty.id), TyKind::Pointer(_)))
                .then_some(Blocker::Variable(decl.name, decl.kind, decl.scope))
        }
        ExprKind::Call { callee, args } if args.is_empty() => typer.call_blocker(callee),
        _ => None,
    }
}

fn static_table(typer: &mut Typer, base: ExprId) -> Option<Symbol> {
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return None };
    let field = *typer.program.decl(id);
    if field.kind != DeclKind::Field
        || !field.flags.has(Flags::STATIC)
        || field.flags.has(Flags::CONSTEXPR)
        || field.init != Init::None
    {
        return None;
    }
    let ty = typer.declared(id);
    (matches!(typer.types.kind(ty.id), TyKind::Array(..)) || typer.is_of(ty, "std::array")).then_some(field.name)
}

fn runtime_source(typer: &mut Typer, value: ExprId) -> Option<Symbol> {
    match typer.program.expr_kind(value) {
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(value, &typer.library) else { return None };
            let decl = *typer.program.decl(id);
            if decl.kind == DeclKind::Binding && !decl.flags.has(Flags::CONSTEXPR.with(Flags::STATIC)) {
                let ty = typer.declared(id);
                return (!ty.constant && matches!(typer.types.kind(ty.id), TyKind::Number(_))).then_some(decl.name);
            }
            if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC.with(Flags::CONSTEXPR)) {
                return None;
            }
            let ty = typer.declared(id);
            (ty.constant && matches!(typer.types.kind(ty.id), TyKind::Number(_))).then_some(decl.name)
        }
        ExprKind::Index { base, args } if args.len() == 1 => {
            if let Some(name) = static_table(typer, base) {
                return Some(name);
            }
            let Found::Decl(id) = typer.program.found(base, &typer.library) else { return None };
            let source = *typer.program.decl(id);
            if source.kind != DeclKind::Parameter || source.flags.has(Flags::CONSTEXPR) {
                return None;
            }
            let ty = typer.declared(id);
            let class = typer.plain_class(typer.types.referred(ty).0)?;
            let [method] = typer.members_named(class, Symbol::operator(Op::Index))[..] else { return None };
            let method = typer.program.decl(method);
            (method.flags.has(Flags::CONSTEXPR) && method.templates.is_empty() && method.params.len() == 1)
                .then_some(source.name)
        }
        ExprKind::Call { callee, args } => {
            let object = match typer.program.expr_kind(callee) {
                ExprKind::Member { base, path, arrow: false } if args.is_empty() => {
                    let &[part] = typer.program.path(path) else { return None };
                    if typer.program.tokens.names.text(part.name) == "size" {
                        if let Some(name) = static_table(typer, base) {
                            return Some(name);
                        }
                    }
                    let ty = typer.quiet(base).ty;
                    let class = typer.plain_class(typer.types.referred(ty).0)?;
                    let [id] = typer.members_named(class, part.name)[..] else { return None };
                    let method = typer.program.decl(id);
                    if method.kind != DeclKind::Function
                        || !method.flags.has(Flags::CONSTEXPR)
                        || !method.templates.is_empty()
                        || !method.params.is_empty()
                        || part.args.is_some()
                    {
                        return None;
                    }
                    base
                }
                ExprKind::Name { .. } if args.len() == 1 => {
                    let found = typer.program.found(callee, &typer.library);
                    if let Found::Functions(list) = &found {
                        let &[function] = list.as_slice() else { return None };
                        let arg = typer.program.list(args).next()?;
                        return runtime_object_argument(typer, function, arg);
                    }
                    let Found::Library(LibraryName::Function(k)) = found else { return None };
                    if typer.library.function_name(k) != "std::size" {
                        return None;
                    }
                    let arg = typer.program.list(args).next()?;
                    let ty = typer.quiet(arg).ty;
                    if !matches!(typer.types.kind(typer.types.referred(ty).0.id), TyKind::Array(..)) {
                        return None;
                    }
                    let Blocker::Variable(name, DeclKind::Parameter | DeclKind::Field, _) =
                        typer.object_blocker(arg)?
                    else {
                        return None;
                    };
                    return Some(name);
                }
                _ => return None,
            };
            let Found::Decl(id) = typer.program.found(object, &typer.library) else { return None };
            let decl = typer.program.decl(id);
            let runtime = decl.kind == DeclKind::Parameter
                || decl.kind == DeclKind::Variable
                    && typer.program.scope_of(decl.scope).kind == ScopeKind::Block
                    && decl.init == Init::None;
            (runtime && !decl.flags.has(Flags::CONSTEXPR)).then_some(decl.name)
        }
        _ => None,
    }
}

fn runtime_object_argument(typer: &mut Typer, function: DeclId, arg: ExprId) -> Option<Symbol> {
    let decl = *typer.program.decl(function);
    if decl.scope != Program::FILE
        || decl.templates.len() != 1
        || decl.params.len() != 1
        || !decl.flags.has(Flags::CONSTEXPR)
        || decl.constraint.is_some()
        || decl.body.is_none()
        || typer.program.scope_of(decl.scope).named(decl.name).count() != 1
    {
        return None;
    }
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    let source = *typer.program.decl(id);
    if source.kind != DeclKind::Parameter || source.flags.has(Flags::CONSTEXPR) {
        return None;
    }
    let param = typer.program.list(decl.params).next()?;
    let ty = typer.declared(param);
    let (ty, binding) = typer.types.referred(ty);
    let input = typer.declared(id);
    let (input, _) = typer.types.referred(input);
    let by_value = binding.is_none() || binding == Some(crate::model::types::Binding::Lvalue) && ty.constant;
    (by_value && matches!(typer.types.kind(ty.id), TyKind::Parameter(_)) && typer.plain_class(input).is_some())
        .then_some(source.name)
}

fn constant_call(typer: &mut Typer, value: ExprId) -> Option<(&'static Kind, Symbol)> {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(value) else { return None };
    if let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) {
        let &[part] = typer.program.path(path) else { return None };
        if args.is_empty() && matches!(typer.program.tokens.names.text(part.name), "length" | "size") {
            let ty = typer.quiet(base).ty;
            if typer.is_of(ty, "std::string") {
                return Some((&CONSTEXPR_STRING, Symbol::NONE));
            }
        }
        return None;
    }
    let list = match typer.program.found(callee, &typer.library) {
        Found::Library(LibraryName::Function(k)) => {
            let name = typer.library.function_name(k);
            let kind = match name {
                "std::make_pair" if args.len() == 2 => &CONSTEXPR_FUNCTION,
                "std::max" if args.len() == 1 => {
                    let arg = typer.program.list(args).next()?;
                    let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(arg) else {
                        return None;
                    };
                    if items.is_empty() {
                        return None;
                    }
                    &CONSTEXPR_LIST
                }
                _ => return None,
            };
            return Some((kind, typer.program.tokens.names.add(name)));
        }
        Found::Functions(list) => list,
        _ => return None,
    };
    let [function] = list[..] else { return None };
    let decl = *typer.program.decl(function);
    let body = decl.body?;
    if decl.kind != DeclKind::Function
        || decl.live != Live::Always
        || !decl.flags.has(Flags::CONSTEXPR)
        || decl.flags.has(Flags::CONSTEVAL.with(Flags::SPECIALIZED).with(Flags::VARIADIC))
        || !decl.templates.is_empty()
        || decl.constraint.is_some()
        || decl.params.len() != args.len()
        || !typer
            .program
            .list(args)
            .all(|arg| matches!(typer.program.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
    {
        return None;
    }
    let scope = typer.program.scope_of(decl.scope);
    if scope.named(decl.name).count() != 1 {
        return None;
    }
    if decl.at > typer.start(callee) {
        let ordinary = decl.scope == Program::FILE || scope.kind == ScopeKind::Class && decl.flags.has(Flags::STATIC);
        return ordinary.then_some((&CONSTEXPR_LATER, decl.name));
    }
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return None };
    if decl.scope != Program::FILE || list.len() != 1 {
        return None;
    }
    let stmt = typer.program.list(list).next()?;
    let StmtKind::Return(Some(result)) = typer.program.stmt_kind(stmt) else { return None };
    let ExprKind::Call { callee, .. } = typer.program.expr_kind(result) else { return None };
    let Found::Library(LibraryName::Function(_)) = typer.program.found(callee, &typer.library) else { return None };
    let Blocker::Function(name) = typer.call_blocker(callee)? else { return None };
    Some((&CONSTEXPR_FUNCTION, name))
}

fn constexpr_value(typer: &mut Typer, id: DeclId, value: ExprId) {
    let (ty, decl) = (typer.declared(id), *typer.program.decl(id));
    if decl.kind == DeclKind::Variable
        && decl.live == Live::Always
        && typer.program.extent == Extent::Whole
        && matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::Block | ScopeKind::File)
        && !matches!(typer.types.kind(ty.id), TyKind::Reference(..) | TyKind::Pointer(_))
    {
        if let Some((kind, name)) = constant_call(typer, value) {
            return typer.refuse_name(typer.start(value), kind, name);
        }
    }
    match typer.types.kind(ty.id) {
        TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == "std::vector" => {
            let filled = matches!(typer.program.expr_kind(value), ExprKind::Braces { items, .. } if !items.is_empty());
            if filled {
                typer.refuse(decl.at, &VECTOR, typed(ty.without_const(), decl.name));
            }
        }
        TyKind::Number(number) => {
            if typer.program.scope_of(decl.scope).kind == ScopeKind::Block
                && decl.live == Live::Always
                && typer.program.extent == Extent::Whole
            {
                match runtime_field(typer, value) {
                    Some(Blocker::Function(name)) => {
                        return typer.refuse_name(typer.start(value), &CONSTEXPR_FUNCTION, name)
                    }
                    Some(Blocker::Variable(name, ..)) => {
                        return typer.refuse_name(typer.start(value), &CONSTEXPR_VARIABLE, name)
                    }
                    _ => {}
                }
                if let Some(name) = runtime_source(typer, value) {
                    return typer.refuse_name(typer.start(value), &CONSTEXPR_VARIABLE, name);
                }
            }
            if typer.overflows(value, 0) {
                return;
            }
            let source = match typer.program.expr_kind(value) {
                ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent, left, right }
                    if number.is_float()
                        && typer.program.extent == Extent::Whole
                        && decl.live == Live::Always
                        && matches!(typer.program.expr_kind(right), ExprKind::Literal(Literal::Number(..))) =>
                {
                    left
                }
                _ => value,
            };
            if let (ExprKind::Name { .. }, Some((name, ty))) =
                (typer.program.expr_kind(source), typer.fraction(source, 0))
            {
                return typer.refuse(typer.start(value), &CONSTEXPR_FRACTION, typed(ty, name));
            }
            let ExprKind::Literal(Literal::Number(..)) = typer.program.expr_kind(value) else { return };
            let (Some(Constant::Float(given)), Some((low, high))) = (typer.constant(value), whole_range(number)) else {
                return;
            };
            let at = typer.start(value);
            if (given.trunc() < low as f64 || given.trunc() > high as f64) && !typer.reported_in(decl.at, at) {
                typer.refuse(at, &FLOAT_RANGE, typed(ty.without_const(), decl.name));
            }
        }
        _ => {}
    }
}

fn array_size(typer: &mut Typer, size: ExprId, decl: &Decl) {
    if decl.kind == DeclKind::Parameter || !typer.need_constant(size, of_size()) {
        return;
    }
    let at = typer.start(size);
    if let ExprKind::Name { .. } = typer.program.expr_kind(size) {
        if let Found::Decl(id) = typer.program.found(size, &typer.library) {
            let decl = *typer.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) {
                return typer.refuse_name(at, &SIZE_VARIABLE, decl.name);
            }
        }
    }
    if let Some(Constant::Float(_)) = typer.constant(size) {
        return typer.refuse(at, &SIZE_WHOLE, Parts::default());
    }
    if let Some(Constant::Int(value)) = typer.constant(size).filter(|value| matches!(value, Constant::Int(..=0))) {
        let parts = Parts { numbers: [value.max(i64::MIN.into()) as i64, 0], ..Parts::default() };
        typer.refuse(typer.start(size), &SIZE_RANGE, parts);
    }
}

pub(super) fn immediate_statement(typer: &mut Typer, expr: ExprId, within: Option<DeclId>) {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) else { return };
    let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) else { return };
    let [part] = typer.program.path(path) else { return };
    if part.args.is_some() || typer.program.extent != Extent::Whole {
        return;
    }
    let name = part.name;
    let Some(caller) = within.map(|id| typer.program.decl(id)) else { return };
    if caller.scope != Program::FILE
        || caller.kind != DeclKind::Function
        || caller.live != Live::Always
        || !caller.templates.is_empty()
        || caller.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL))
    {
        return;
    }
    let Found::Decl(id) = typer.program.found(base, &typer.library) else { return };
    let object = *typer.program.decl(id);
    if object.kind != DeclKind::Variable
        || object.init != Init::None
        || object.flags.has(Flags::CONSTEXPR.with(Flags::STATIC))
        || typer.program.scope_of(object.scope).kind != ScopeKind::Block
    {
        return;
    }
    let ty = typer.declared(id);
    let TyKind::Class(Owner::Script(class), _) = typer.types.kind(ty.id) else { return };
    let owner = typer.program.decl(class);
    if !owner.flags.has(Flags::SPECIALIZED)
        || !owner.templates.is_empty()
        || !typer.program.bases_of(class).is_empty()
        || owner.inner.is_none_or(|id| typer.program.scope_of(id).unsure)
    {
        return;
    }
    let [method] = typer.members_named(class, name)[..] else { return };
    let method = typer.program.decl(method);
    if method.kind != DeclKind::Function
        || !method.flags.has(Flags::CONSTEVAL)
        || method.flags.has(Flags::STATIC.with(Flags::VARIADIC))
        || !method.templates.is_empty()
        || method.params.len() != args.len()
    {
        return;
    }
    let Some(StmtKind::Block(body)) = method.body.map(|id| typer.program.stmt_kind(id)) else { return };
    let Some(first) = typer.program.list::<StmtId>(body).next() else { return };
    let blocked = match typer.program.stmt_kind(first) {
        StmtKind::Quiet => {
            let at = typer.program.stmts[first.0 as usize].1.start;
            let tokens = &typer.program.tokens;
            tokens.name(tokens.at_offset(at)) == Some(Symbol::GOTO)
        }
        StmtKind::Local(locals) if locals.len() == 1 && body.len() == 2 => {
            let Some(id) = typer.program.list::<DeclId>(locals).next() else { return };
            let Some(last) = typer.program.list::<StmtId>(body).last() else { return };
            let StmtKind::Return(Some(value)) = typer.program.stmt_kind(last) else { return };
            let local = *typer.program.decl(id);
            let Init::Value(init) = local.init else { return };
            let ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))) = typer.program.expr_kind(init) else {
                return;
            };
            let ty = typer.declared(id);
            local.kind == DeclKind::Variable
                && local.flags.has(Flags::STATIC)
                && !local.flags.has(Flags::CONST.with(Flags::CONSTEXPR))
                && !ty.constant
                && matches!(typer.types.kind(ty.id), TyKind::Number(_))
                && typer.program.found(value, &typer.library) == Found::Decl(id)
        }
        _ => false,
    };
    if blocked {
        let parts = Parts { names: [name, object.name], ..Parts::default() };
        typer.refuse(typer.start(callee), &CONSTEVAL, parts);
    }
}

pub(super) fn consteval(
    typer: &mut Typer,
    function: DeclId,
    (call, callee, args): (ExprId, ExprId, List),
    within: Option<DeclId>,
) {
    let decl = *typer.program.decl(function);
    if !decl.flags.has(Flags::CONSTEVAL) || !decl.templates.is_empty() {
        return;
    }
    let at_run_time = within.is_some_and(|within| {
        let around = typer.program.decl(within);
        around.kind == DeclKind::Function && !around.flags.has(Flags::CONSTEVAL)
    });
    let params: Vec<DeclId> = typer.program.list(decl.params).collect();
    for (k, arg) in typer.program.list::<ExprId>(args).enumerate().collect::<Vec<_>>() {
        let found = typer.blocker(arg, 0).or_else(|| {
            let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
            let source = *typer.program.decl(id);
            if source.kind != DeclKind::Variable || source.flags.has(Flags::CONSTEXPR) {
                return None;
            }
            let ty = typer.declared(id);
            if !ty.constant || !matches!(typer.types.kind(ty.id), TyKind::Pointer(_)) {
                return None;
            }
            let target = typer.declared(*params.get(k)?);
            (target.id == ty.id).then_some(Blocker::Variable(source.name, source.kind, source.scope))
        });
        let found = found.filter(|found| match found {
            Blocker::Variable(_, DeclKind::Parameter, _) => at_run_time,
            _ => true,
        });
        let name = match found {
            Some(Blocker::Variable(name, ..)) => Some(name),
            Some(Blocker::Function(name))
                if at_run_time
                    && typer.program.extent == Extent::Whole
                    && args.len() == 1
                    && decl.params.len() == 1
                    && decl.scope == Program::FILE
                    && typer.program.scope_of(decl.scope).named(decl.name).count() == 1 =>
            {
                Some(name)
            }
            _ => None,
        };
        if let Some(name) = name {
            let parts = Parts { names: [decl.name, name], ..Parts::default() };
            typer.refuse(typer.start(callee), &CONSTEVAL, parts);
            return;
        }
    }
    typer.fails(call);
}

/// `&a[n]` may name the place behind the last element, and `&s.a[n]` and `&a[0][n]` any place.
pub(super) fn index(typer: &mut Typer, base: ExprId, args: List, address: bool) {
    let Some(arg) = typer.program.list::<ExprId>(args).next().filter(|_| args.len() == 1) else { return };
    let is_literal = |expr| matches!(typer.program.expr_kind(expr), ExprKind::Literal(Literal::Number(..)));
    let written = match typer.program.expr_kind(arg) {
        ExprKind::Unary { op: Op::Minus, value, .. } => is_literal(value),
        _ => is_literal(arg),
    };
    let is_name = matches!(typer.program.expr_kind(base), ExprKind::Name { .. });
    if !written || address && !is_name {
        return;
    }
    let ty = match typer.program.expr_kind(base) {
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(base, &typer.library) else { return };
            if typer.program.decl(id).kind != DeclKind::Variable {
                return;
            }
            let ty = typer.declared(id);
            typer.types.referred(ty).0
        }
        ExprKind::Member { .. } | ExprKind::Index { .. } => typer.quiet(base).ty,
        _ => return,
    };
    let TyKind::Array(_, Some(count @ 1..)) = typer.types.kind(ty.id) else { return };
    let Some(Constant::Int(value)) = typer.constant(arg) else { return };
    if value < 0 || value >= i128::from(count) + i128::from(address) {
        let shown = value.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
        let numbers = [shown, i64::try_from(count).unwrap_or(i64::MAX)];
        let parts = Parts { numbers, ..named(array_name(typer, base)) };
        typer.refuse(typer.start(arg), &INDEX, parts);
    }
}

fn array_name(typer: &Typer, mut base: ExprId) -> Symbol {
    while let ExprKind::Index { base: inner, .. } = typer.program.expr_kind(base) {
        base = inner;
    }
    match typer.program.expr_kind(base) {
        ExprKind::Name { path, .. } | ExprKind::Member { path, .. } => {
            typer.program.path(path).last().map_or(Symbol::NONE, |part| part.name)
        }
        _ => Symbol::NONE,
    }
}

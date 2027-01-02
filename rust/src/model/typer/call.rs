mod implicit;
mod indirect;
mod partial;
mod singleton;

use std::rc::Rc;

use super::operator::Converted;
use super::overload::LINEAR;
use super::{Answer, Call, Choice, Init, Member, Place, Several, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::{AccessUse, Callee, Kind, Parts, Problem};
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init as Start, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, Part, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, Signature, SignatureId, TyId, TyKind};
use crate::model::words::{Op, Symbol};

static PROPERTY_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text:
        "a template finds no type for the property `{name}`; copy it to a variable first or write the type in `<...>`",
    live: &[Live::Always],
    silent: None,
};
static CONST_FORMAT_INPUT: Kind = Kind {
    rule: "call-type",
    text: "`std::format` cannot forward this const object of type {type}; copy it to a variable first",
    live: &[Live::Always],
    silent: None,
};
static SHARED_TEXT: Kind = Kind {
    rule: "call-type",
    text: "`std::make_shared` cannot forward this text literal to construct {type}",
    live: &[Live::Always],
    silent: None,
};
static SHARED_ARRAY: Kind = Kind {
    rule: "call-type",
    text: "`std::make_shared` cannot forward this character array to construct {type}",
    live: &[Live::Always],
    silent: None,
};
static FORWARDED_LIST: Kind = Kind {
    rule: "call-type",
    text: "`{name}` cannot forward several values in one braced argument; write the argument type before the braces",
    live: &[Live::Always],
    silent: None,
};
static DELEGATE_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text: "a template finds no type for the result of the delegate `{name}`; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};
static COPIED_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text: "a template finds no type for `{name}`, because its `auto` comes from a property or a delegate",
    live: &[Live::Always],
    silent: None,
};
static SET_ARGUMENT: Kind = Kind {
    rule: "call-type",
    text: "a template finds no type for `{name}` of a `set`",
    live: &[Live::Always],
    silent: None,
};
static DEPENDENT_OPTIONAL: Kind = Kind {
    rule: "call-type",
    text: "the compiler finds two `{name}` for the result of a method of a class template; copy the result to a variable first",
    live: &[Live::Always],
    silent: None,
};
pub static DELETED_OVERLOAD: Kind = Kind {
    rule: "class",
    text: "`{name}` is deleted for arguments of these types and cannot be called",
    live: &[Live::Always],
    silent: None,
};
static DOUBLED_OPERATOR: Kind = Kind {
    rule: "call-type",
    text: "a template finds no type for `{name}(...)`, because its class declares `operator()` twice; copy it to a variable first",
    live: &[Live::Always],
    silent: None,
};
static DOUBLED_RESULT: Kind = Kind {
    rule: "call-type",
    text: "a template finds no type for the result of an overloaded `operator()`; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};
static ELEMENT_TEXT: Kind = Kind {
    rule: "call-type",
    text: "this method cannot take the text `{name}` of an element; copy it to a variable first",
    live: &[Live::Always],
    silent: None,
};
static THIS_CALLED: Kind =
    Kind { rule: "member", text: "`this` is a pointer and cannot be called", live: &[Live::Always], silent: None };
static PROPERTY_CALLED: Kind = Kind {
    rule: "member",
    text: "`{name}` is a property of type {type}; read it without `()`",
    live: &[Live::Always],
    silent: None,
};
static CONSTANT_KEY: Kind = Kind {
    rule: "const",
    text: "`std::{name}` cannot assign to a constant map key",
    live: &[Live::Always],
    silent: None,
};
static CONSTANT_RANGE: Kind = Kind {
    rule: "const",
    text: "`std::{name}` writes to the elements, but they are constant here; copy them first",
    live: &[Live::Always],
    silent: None,
};
static LACKS_OBJECT: Kind = Kind {
    rule: "class",
    text: "`{name}` is a method that needs an object, and there is none here; make it `static` or call it on an object",
    live: &[Live::Always],
    silent: None,
};
pub(super) static UNKNOWN_FUNCTION: Kind =
    Kind { rule: "undeclared", text: "there is no function `{name}`", live: &[Live::Always], silent: None };

const COMPLETE_IF_AMBIGUOUS: &[&str] = &[
    "abs",
    "acos",
    "acosh",
    "asin",
    "asinh",
    "atan",
    "atanh",
    "cbrt",
    "ceil",
    "clamp",
    "cos",
    "cosh",
    "exp",
    "fabs",
    "floor",
    "log",
    "log10",
    "log2",
    "max",
    "min",
    "round",
    "sin",
    "sinh",
    "sqrt",
    "std::to_string",
    "tan",
    "tanh",
];
const COMPLETE_IF_NOTHING_FITS: &[&str] = &[
    "create_table",
    "render::update_index_buffer",
    "std::to_upper",
    "abs",
    "acos",
    "acosh",
    "asin",
    "asinh",
    "atan",
    "atan2",
    "atanh",
    "cbrt",
    "ceil",
    "clamp",
    "copy_to_clipboard",
    "cos",
    "cosh",
    "exp",
    "fabs",
    "floor",
    "http_get",
    "lerp",
    "log",
    "log10",
    "log2",
    "max",
    "min",
    "pow",
    "println",
    "ref_process",
    "round",
    "sin",
    "sinh",
    "sqrt",
    "std::clamp",
    "std::filesystem::exists",
    "std::join",
    "std::max",
    "std::min",
    "std::pad_left",
    "std::pad_right",
    "std::reverse",
    "std::sort",
    "std::split",
    "std::stod",
    "std::stoi",
    "std::stoll",
    "std::stoull",
    "std::swap",
    "std::to_lower",
    "std::to_string",
    "std::trim",
    "tan",
    "tanh",
];

static MOVED_LIST: Kind = Kind {
    rule: "class",
    text: "passing {type} by value copies its elements even with `std::move`; take the vector by `&&` instead",
    live: &[Live::Always],
    silent: None,
};
static TYPELESS: Kind = Kind {
    rule: "call-type",
    text: "`{name2}` finds no type for `{name}`, which comes from a function with several results; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};
static NO_PART: Kind = Kind {
    rule: "call-type",
    text: "{type} has {number2} part(s), so there is no `std::get<{number}>`",
    live: &[Live::Always],
    silent: None,
};
static NO_OWNED_TYPE: Kind = Kind {
    rule: "call-type",
    text: "`std::{name}` cannot tell which type to make; write `std::{name}<T>(...)`",
    live: &[Live::Always],
    silent: None,
};
static NO_ALTERNATIVE: Kind =
    Kind { rule: "call-type", text: "{type} never holds {type2}", live: &[Live::Always], silent: None };
static NO_FORMAT: Kind =
    Kind { rule: "call-type", text: "`std::format` cannot write {type}", live: &[Live::Always], silent: None };
pub(super) static UNCHECKABLE: Kind = Kind {
    rule: "call-type",
    text: "the requirement of `{name}` cannot be evaluated for this argument",
    live: &[Live::Always],
    silent: None,
};
static UNCHECKED_REQUIREMENT: Kind = Kind {
    rule: "call-type",
    text: "the requirement of `{name}` cannot be evaluated: name the object in the `requires` parameter list",
    live: &[Live::Always],
    silent: None,
};
pub(super) static UNSATISFIED: Kind = Kind {
    rule: "call-type",
    text: "the constraint of the template `{name}` does not take {type}",
    live: &[Live::Always],
    silent: None,
};
static VALUE_PACK: Kind = Kind {
    rule: "call-type",
    text: "`{name}` cannot be called: a concept of `std` before `...` names the type of values; write `typename... T` and `requires`",
    live: &[Live::Always],
    silent: None,
};
static CONDITION: Kind = Kind {
    rule: "call-type",
    text: "the condition is called with 1 element, but it takes {number} argument(s)",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static COMPARISON: Kind = Kind {
    rule: "call-type",
    text: "the comparison is called with 2 elements, but it takes {number} argument(s)",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    fn refuse_argument(&mut self, at: u32, name: Symbol, ty: QTy) -> Value {
        let parts = Parts { names: [name; 2], types: [Some(ty), None], ..Parts::default() };
        self.report(at, Problem::Other { kind: &UNSATISFIED, parts }, &[]);
        Value::UNKNOWN
    }

    pub(super) fn call_value(&mut self, expr: ExprId, callee: ExprId, args: List) -> Value {
        if self.lacks_object(callee) {
            self.arguments(args, true);
            return Value::UNKNOWN;
        }
        if self.refuse_uncallable(callee) {
            self.arguments(args, true);
            return Value::UNKNOWN;
        }
        let called = self.value(callee, Use { called: true, ..Use::default() });
        if self.checks_index_use()
            && matches!(self.types.kind(called.ty.id), TyKind::Pointer(of) if self.is_function(of))
        {
            self.refuse_index(callee);
        }
        let part = self.called_part(callee);
        let (name, at) = part.map_or((Symbol::NONE, self.start(expr)), |part| (part.name, part.at));
        let set = match self.callable(&called) {
            Answer::Yes(set) => set,
            Answer::No
                if !matches!(
                    called.shape,
                    Shape::Name | Shape::Field | Shape::Call | Shape::Index | Shape::Pointee
                ) && !matches!(self.program.expr_kind(callee), ExprKind::Literal(_)) =>
            {
                self.arguments(args, true);
                if self.computed_noncallable(callee, called.ty) {
                    self.report(at, Problem::NotCallable { ty: called.ty, name }, &[called]);
                }
                return Value::UNKNOWN;
            }
            Answer::No => {
                let values = self.arguments(args, false);
                if self.is_open_name(callee)
                    && (self.program.may_find_by_argument(name, None)
                        || self.library_beside_arguments(name, &values).is_some())
                {
                    return Value::UNKNOWN;
                }
                self.report(at, Problem::NotCallable { ty: called.ty, name }, &[called]);
                return Value::UNKNOWN;
            }
            Answer::Unknown => {
                let count = self.reports.len();
                let values = self.arguments(args, true);
                self.drop_nested_reports(count, callee, args);
                if self.is_open_name(callee) && self.program.found(callee, &self.library) == Found::Nothing {
                    if let Some(value) = self.found_by_argument(callee, name, &values, count) {
                        return value;
                    }
                }
                if let TyKind::Closure(lambda) = self.types.kind(called.ty.id) {
                    let refused = self
                        .refused_auto(lambda, &values)
                        .or_else(|| self.refused_by_lambda(lambda, &values))
                        .or_else(|| self.refused_lambda_condition(expr, callee, lambda, &values));
                    if let Some(ty) = refused {
                        return self.refuse_argument(at, name, ty);
                    }
                    if let Some(problem) = self.undeduced_lambda_field(callee, lambda, &values) {
                        self.report(at, problem, &[]);
                    }
                    self.read_auto_arguments(lambda, &values);
                    if let [Value { expr: Some(arg), .. }] = values[..] {
                        let params = self.program.decl(lambda).params;
                        let param = self.program.list::<DeclId>(params).next().map(|id| self.program.decl(id));
                        let auto = param.filter(|decl| !decl.flags.has(Flags::PACK)).and_then(|decl| decl.ty);
                        if params.len() == 1
                            && auto.is_some_and(|ty| self.program.node(ty) == TypeNode::Auto)
                            && self.in_plain_function()
                            && self.is_local_name(callee)
                        {
                            self.check_integer_read(arg, None);
                        }
                    }
                    self.check_lambda_access(callee, lambda, &values);
                    let set = self.candidates(&[lambda], &[]);
                    if let Some(one) = set.list.first().copied() {
                        let call = Call { object: None, explicit: &[], args: &values, how: Init::Argument };
                        self.need_instance(&set, &one, call);
                    }
                }
                let expands = |expr: ExprId| matches!(self.program.expr_kind(expr), ExprKind::Expand(_));
                let counted = self.is_local_name(callee) && !self.program.list(args).any(expands);
                if let (TyKind::Closure(lambda), true) = (self.types.kind(called.ty.id), counted) {
                    let given = values.len() as u16;
                    let needed = self.parameters_needed(lambda);
                    if let Some((least, most)) = needed.filter(|&(least, most)| given < least || given > most) {
                        let callee = Callee::Value(name);
                        let problem = Problem::Count { callee, member: Symbol::NONE, given, least, most: Some(most) };
                        self.report(at, problem, &[called]);
                        return Value::UNKNOWN;
                    }
                }
                if self.is_format_pack(name) && self.reports.len() == count {
                    self.check_format_pack(callee, &values);
                }
                let is_lost = self.is_undeclared_beside(callee, true)
                    && values.iter().all(|value| self.brings_no_functions(value.ty));
                if !self.is_unlisted_call(name) && (is_lost || self.is_undeclared(callee)) {
                    let parts = Parts { names: [name, Symbol::NONE], ..Parts::default() };
                    self.report(at, Problem::Other { kind: &UNKNOWN_FUNCTION, parts }, &[]);
                }
                return Value::UNKNOWN;
            }
        };
        let first = self.program.list::<ExprId>(args).next();
        if let Some(first) = first.filter(|_| self.checks_arrow(callee, name)) {
            self.value(first, Use::default());
        }
        let count = self.reports.len();
        let library_argument = self.is_library_template(&set, args.len());
        let mut values = self.arguments(args, library_argument);
        let has_expansion =
            self.program.list(args).any(|arg| matches!(self.program.expr_kind(arg), ExprKind::Expand(_)));
        let mut unresolved_expansion = has_expansion;
        if has_expansion {
            let usage = Use { library_argument, ..Use::default() };
            if let Some(actual) = self.expanded_arguments(&values, usage) {
                unresolved_expansion = actual.iter().any(|arg| self.is_open(arg.ty));
                values = actual;
            }
        }
        self.drop_nested_reports(count, callee, args);
        if let [one] = &set.list[..] {
            if set.complete && one.library.is_none() {
                for (k, value) in values.iter().enumerate() {
                    let Some(&param) = self.types.signature(one.signature).params.get(k) else { break };
                    if let Some(expr) = value.expr.filter(|_| self.types.referred(param).1.is_some()) {
                        self.check_bound_element(expr);
                    }
                }
            }
        }
        if self.reports.len() > count {
            let args: Vec<ExprId> = self.program.list(args).collect();
            self.drop_bound_reads(count, &set, &args);
        }
        let explicit: Vec<TypeNodeId> =
            part.and_then(|part| part.args).map(|list| self.program.list(list).collect()).unwrap_or_default();
        let explicit: Vec<QTy> = explicit.into_iter().map(|node| self.resolve(node)).collect();
        let end = self.start(callee);
        let is_function = matches!(self.types.kind(called.ty.id), TyKind::Functions(_));
        let mut set = if is_function { self.with_other_functions(set, callee, name, &values, end) } else { set };
        if let ([one], [arg]) = (&set.list[..], &mut values[..]) {
            if set.complete && !has_expansion && explicit.is_empty() && self.reports.len() == count {
                if let Some(value) = self.moved_reference_argument(callee, one, arg) {
                    *arg = value;
                }
            }
        }
        if set.complete && !has_expansion && explicit.is_empty() && values.len() == 2 && self.reports.len() == count {
            self.deduce_constants(callee, &set, &mut values);
        }
        let object = if is_function { self.objects.get(&callee).copied() } else { Some(called) };
        let call = Call { object: object.as_ref(), explicit: &explicit, args: &values, how: Init::Argument };
        if !unresolved_expansion {
            if let Some(problem) = self.receiver_problem(callee, &set, call) {
                self.report(at, problem, &[]);
                return Value::UNKNOWN;
            }
        }
        let direct = !has_expansion && !self.instances.querying;
        let count = match (call.args, self.reports.get(count..)) {
            ([arg], Some([report]))
                if direct
                    && self.is_of(arg.ty, "std::string")
                    && arg.shape == Shape::Call
                    && arg.expr.is_some_and(|e| self.start(e) == report.at)
                    && matches!(report.problem, Problem::Other { kind, .. } if *kind == CONST_FORMAT_INPUT) =>
            {
                self.reports.len()
            }
            _ => count,
        };
        let site = (direct && self.reports.len() == count).then_some(callee);
        let (mut choice, selected) =
            if unresolved_expansion { (Choice::Unknown, None) } else { self.rank_call(&set, call, site) };
        // The control block can fail after the factory result has selected the outer function.
        let (count, site) = if direct
            && selected.is_some()
            && set.complete
            && set.list.len() == 1
            && self.shared_text_argument(callee, call, count)
        {
            (self.reports.len(), Some(callee))
        } else {
            (count, site)
        };
        if matches!(choice, Choice::Unknown) && !unresolved_expansion {
            if let Some(ty) = self.refused_pack(callee, &values) {
                return self.refuse_argument(at, name, ty);
            }
            if !values.is_empty() && explicit.is_empty() && self.takes_values(callee) {
                let parts = Parts { names: [name; 2], ..Parts::default() };
                self.report(at, Problem::Other { kind: &VALUE_PACK, parts }, &[]);
                return Value::UNKNOWN;
            }
        }
        let is_settled = matches!(choice, Choice::Argument { .. })
            && set.list.len() == 1
            && values.iter().all(|value| self.space_of(value.ty).is_none());
        let is_wrong =
            matches!(choice, Choice::Count { .. } | Choice::Argument { .. } | Choice::Const | Choice::Nothing);
        let fixed_count =
            matches!(choice, Choice::Count { .. }) && site.is_some() && self.count_stays_in_scope(callee, &set, call);
        if is_wrong && is_function && !is_settled && !fixed_count {
            let wider = self.with_other_functions(set.clone(), callee, name, &values, u32::MAX);
            if wider.list.len() > set.list.len() {
                choice = self.choose(&wider, call);
                set = wider;
            }
        }
        if matches!(choice, Choice::Count { .. }) && is_function && !fixed_count {
            let wider = self.with_functions_behind(&set, callee);
            if wider.list.len() > set.list.len() {
                let (later, picked) = self.rank_call(&wider, call, None);
                if !matches!(later, Choice::Count { .. }) {
                    let Some(last) = site.and_then(|id| self.later_arity(id, &wider, call)) else {
                        return Value::UNKNOWN;
                    };
                    match later {
                        Choice::Argument { candidate, .. } if candidate == last => {}
                        Choice::One { candidate, result }
                            if candidate == last
                                && picked == last.decl
                                && self.number_of(result).is_some()
                                && self.local_copy_result(expr, callee) =>
                        {
                            return self.value_of(result, Shape::Call);
                        }
                        _ => return Value::UNKNOWN,
                    }
                }
                choice = later;
                set = wider;
            }
        }
        if site.is_some() && matches!(choice, Choice::One { .. } | Choice::Unknown) {
            if let Some(refusal) = self.indirect_argument(callee, &set, call) {
                choice = refusal;
            } else if let Choice::One { candidate, .. } = choice {
                if let Some(to) = self.indirect_owner(callee, &set, call, candidate) {
                    choice = Choice::Argument { candidate, index: 0, to };
                }
            }
        }
        let unsatisfied = self.unsatisfied.filter(|_| matches!(choice, Choice::Nothing));
        // The compiler counts no arguments here: `[](int32 a) { return a; }(1, 2)` compiles.
        let checked = matches!(choice, Choice::One { .. } | Choice::Argument { .. });
        let written = matches!(self.program.expr_kind(callee), ExprKind::Lambda { .. });
        let lasting = matches!(choice, Choice::Argument { .. }) && self.is_lasting_lambda(callee, &called);
        let behind = matches!(self.types.kind(called.ty.id), TyKind::Delegate(_))
            && matches!(self.program.expr_kind(callee), ExprKind::Unary { op: Op::Star, .. });
        if written && !checked || lasting || behind {
            return self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call));
        }
        if !unresolved_expansion && self.refuses_arms(&set, &values) {
            return self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call));
        }
        let nothing = values.iter().find(|value| value.ty.id == QTy::VOID.id && value.shape == Shape::Call);
        if let Some(&value) = nothing.filter(|_| self.is_library_template(&set, values.len())) {
            self.report(value.expr.map_or(at, |expr| self.start(expr)), Problem::VoidValue, &[value]);
            return Value::UNKNOWN;
        }
        if site.is_some() && !set.complete && matches!(choice, Choice::Unknown) {
            if let Some(problem) = self.partial_argument(callee, &set, call) {
                let before = self.reports.len();
                self.report(at, problem, &values);
                self.mark_statement(before, self.start(expr));
            }
        }
        if let Some(problem) = site.filter(|_| !set.complete).and_then(|id| self.predicate_range(id, &set, &values)) {
            self.report(at, problem, &values);
            return Value::UNKNOWN;
        }
        if let Some((at, problem)) = site.and_then(|id| self.vector_algorithm(expr, id, &set, call, &choice)) {
            self.report(at, problem, &values);
            return Value::UNKNOWN;
        }
        if site.is_some() && self.scoped_range_operand(callee, &set, &values)
            || self.refuses_range_operation(callee, &set, &values, at)
            || self.writes_constant_range(&set, &values, at)
            || self.has_wrong_comparison(&set, &values)
            || self.has_wrong_text(&set, &values)
        {
            return Value::UNKNOWN;
        }
        if site.is_some() {
            self.check_format_operand(callee, &set, &values, false);
        }
        if let Some(found) = self.picked_part(callee, &values, at) {
            return found;
        }
        if self.makes_unnamed_type(callee) {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &NO_OWNED_TYPE, parts }, &[]);
            return Value::UNKNOWN;
        }
        if self.refuses_library_call(&set, call) || self.refuses_list(&set, args, name) {
            return self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call));
        }
        if let Some((at, typeless)) = self.typeless_argument(&set, call) {
            let parts = Parts { names: [typeless, name], ..Parts::default() };
            self.report(at, Problem::Other { kind: &TYPELESS, parts }, &[]);
            return Value::UNKNOWN;
        }
        if let Some(problem) = self.keyless(call, name) {
            self.report(at, problem, &[called]);
            return Value::UNKNOWN;
        }
        if let Some(problem) = self.unfit_entry(&set, call) {
            self.report(at, problem, &[called]);
            return Value::UNKNOWN;
        }
        if let Some(ty) = self.unmade_element(&set, call, name) {
            self.report(at, Problem::NoDefault { ty }, &[called]);
            return Value::UNKNOWN;
        }
        if let Some((at, field)) = self.element_text(&set, call, name) {
            let parts = Parts { names: [field; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &ELEMENT_TEXT, parts }, &[]);
            return self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call));
        }
        if self.doubled_operator(&set, call, name, &choice) {
            return Value::UNKNOWN;
        }
        if self.is_dependent_optional(callee, name) {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &DEPENDENT_OPTIONAL, parts }, &[]);
            return Value::UNKNOWN;
        }
        if let Some((problem, one)) = self.unfit_element(callee, &set, call, name, at, has_expansion) {
            self.report(one.expr.map_or(at, |expr| self.start(expr)), problem, &[one, called]);
            return Value::UNKNOWN;
        }
        if self.is_wrong_insert(call, name) {
            let (callee, member) = self.callee_of(&set, name);
            let problem = Problem::NoOverload { callee, member, given: 2 };
            self.report(at, problem, &[called]);
            return Value::UNKNOWN;
        }
        if let Some((to, one)) =
            self.wrong_element(call, name).filter(|(to, one)| !self.takes_converted(name, one, *to))
        {
            let (callee, member) = self.callee_of(&set, name);
            let problem = Problem::Argument { callee, member, index: 0, param: Symbol::NONE, from: one.ty, to };
            self.report(one.expr.map_or(at, |expr| self.start(expr)), problem, &[one, called]);
            return Value::UNKNOWN;
        }
        if let Some((at, name)) = self.undeduced_property(&choice, &set, call, name) {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind: &PROPERTY_ARGUMENT, parts }, &[]);
            return Value::UNKNOWN;
        }
        if let Some((at, (kind, name))) = self.unseen_argument(&choice, &set, call, name) {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            self.report(at, Problem::Other { kind, parts }, &[]);
            return Value::UNKNOWN;
        }
        // `std::max(y, 2)` compiles for an unseen `y` of any number type: only the 2 counts.
        let is_refused = !matches!(choice, Choice::One { .. } | Choice::Unknown);
        if !unresolved_expansion && !is_refused && self.reports.len() == count {
            if site.is_some() {
                if let Some(ty) = self.refused_member_test(callee, &set, call) {
                    return self.refuse_argument(at, name, ty);
                }
            }
            if let Some(problem) = site.and_then(|id| self.required_argument(expr, id, &set, call, &choice)) {
                self.report(at, problem, &[]);
                return Value::UNKNOWN;
            }
            if site.is_some() && self.uncheckable_call(callee, &set, call, &choice) {
                let parts = Parts { names: [name; 2], ..Parts::default() };
                self.report(at, Problem::Other { kind: &UNCHECKABLE, parts }, &[]);
                return Value::UNKNOWN;
            }
            if site.is_some() && self.unchecked_requirement(callee, &set, call, &choice) {
                let parts = Parts { names: [name; 2], ..Parts::default() };
                self.report(at, Problem::Other { kind: &UNCHECKED_REQUIREMENT, parts }, &[]);
                return Value::UNKNOWN;
            }
            if let Some(problem) = self.owner_argument(callee, &set, call) {
                self.report(at, problem, &[called]);
            } else if let Some((at, problem)) =
                site.and_then(|id| self.undeduced_in_place(expr, id, &set, call, name, &choice))
            {
                self.report(at, problem, &[]);
            } else if let Some((at, problem)) = self.implicit_argument(callee, &set, call) {
                self.report(at, problem, &[]);
            } else if let Some((at, problem)) = self.misplaced_callable(callee, &set, call) {
                self.report(at, problem, &[called]);
            } else if let Some(problem) =
                self.library_mismatch(callee, &set, call).or_else(|| self.property_operand(callee, &set, call))
            {
                self.report(at, problem, &[called]);
            } else if matches!(&set.list[..], [one] if one.templates == 1 && one.decl.is_some())
                && !self.is_unused_default(at)
            {
                if let Some(problem) = self.deduction_failure(callee, &set, call) {
                    self.report(at, problem, &[called]);
                } else if let Some(ty) = self.refused_array_constraint(callee, &set, call) {
                    self.refuse_argument(at, name, ty);
                }
            }
        }
        if is_refused && set.list.iter().any(|one| one.templates > 0) && self.has_unseen(&values) {
            return Value::UNKNOWN;
        }
        match (&choice, &set.list[..]) {
            (Choice::One { candidate, .. }, _) => {
                if !has_expansion || set.complete && set.list.len() == 1 {
                    let site = (!has_expansion && self.reports.len() == count).then_some((expr, selected));
                    self.request_instance(&set, candidate, call, site);
                }
                self.refuse_read_indexes(candidate, name, &values, set.complete);
            }
            (Choice::Unknown, [one])
                if !has_expansion && one.decl.is_some_and(|id| self.program.decl(id).constraint.is_some()) =>
            {
                self.need_instance(&set, one, call)
            }
            (Choice::Unknown, []) if !unresolved_expansion => self.need_open_instance(callee, call),
            _ => {}
        }
        let is_counted = matches!(choice, Choice::Count { .. }) && explicit.is_empty();
        if set.list.len() > 1 && set.list.iter().any(|one| one.decl.is_some_and(|id| self.returns_several(id))) {
            if !is_counted
                || site.is_none()
                || !set.complete
                || self.has_outer_defaults(&set, values.len())
                || self.context.live != Live::Always
                || self.context.arguments.is_some()
                || self.asked != 0
                || self.instances.element.is_some()
                || self.program.extent != Extent::Whole
                || !set.list.iter().all(|one| {
                    one.on_object
                        && one.templates == 0
                        && one.decl.is_some_and(|id| self.returns_several(id))
                        && !self.is_constrained(one)
                })
            {
                return Value::UNKNOWN;
            }
            choice = Choice::Nothing;
        }
        if is_refused && self.takes_anything(&set) && !(is_counted && set.list[0].templates > 0) {
            return Value::UNKNOWN;
        }
        let of_template = set.list.iter().any(|one| one.templates > 0);
        if matches!(choice, Choice::Nothing) && values.iter().any(|value| self.is_loosely_typed(value, of_template)) {
            return Value::UNKNOWN;
        }
        if site.is_some() && self.reports.len() == count && self.context.in_body_prefix {
            if let Some((at, problem)) = self.consumer_problem(expr, callee, &set, call, &choice, selected) {
                self.report(at, problem, &[]);
            }
        }
        if let Choice::One { candidate, .. } = &choice {
            if self.mixes_numbers(&set, candidate, &values) {
                return Value::UNKNOWN;
            }
            if site.is_some() && self.reports.len() == count && self.erased_argument(callee, &set, candidate, call) {
                return Value::UNKNOWN;
            }
            if candidate.library.is_some() && site.is_some() && self.reports.len() == count && set.complete {
                self.algorithm_callback(expr, callee, candidate, &values);
            }
            if let Some(id) = selected.filter(|_| site.is_some() && self.reports.len() == count) {
                if set.complete
                    && self.noreturn.contains(&id)
                    && call.object.is_none()
                    && matches!(self.program.expr_kind(callee), ExprKind::Name { .. })
                {
                    self.noreturn_calls.insert(expr);
                }
                if set.complete && set.list.len() == 1 && call.object.is_none() && call.args.is_empty() {
                    self.note_value_call(callee, id, call.explicit);
                    self.omitted_reference(expr, callee, id, candidate);
                }
                if set.complete && set.list.len() == 1 && call.args.is_empty() && call.explicit.is_empty() {
                    self.selected_query(expr, callee, id, candidate);
                }
                #[cfg(feature = "cli")]
                if set.complete && set.list.len() == 1 && candidate.on_object && call.explicit.is_empty() {
                    super::demand::selected_method(self, expr, callee, id);
                }
                self.note_prototype(callee, &set, id, call);
                self.selected_defaults(callee, &set, id, call);
                if set.complete && set.list.len() == 1 && values.iter().any(|arg| arg.place == Place::Moved) {
                    self.moved_list_parameter(callee, id, candidate, call);
                }
            }
        }
        if self.context.prefix_range.is_some() && site.is_some() && self.reports.len() == count {
            if let Some(problem) = self.alias_loop_argument(callee, &set, call, selected) {
                self.report(at, problem, &[]);
            }
        }
        let mut from_singleton = false;
        if let Some(refusal @ Choice::Argument { index, .. }) =
            site.and_then(|id| self.singleton_refusal(expr, id, &set, call, &choice))
        {
            if matches!(choice, Choice::One { .. }) {
                let (target, member) = self.callee_of(&set, name);
                if let Some(problem) = self.choice_problem(&refusal, target, member, call) {
                    let arg = values[usize::from(index)];
                    let before = self.reports.len();
                    self.report(arg.expr.map_or(at, |expr| self.start(expr)), problem, &[arg, called]);
                    self.mark_statement(before, self.start(expr));
                }
            } else {
                choice = refusal;
                from_singleton = true;
            }
        }
        if site.is_some() && self.reports.len() == count && matches!(choice, Choice::One { .. } | Choice::Unknown) {
            if let Some(problem) = self.missing_call_source(expr, callee, &set, call, selected) {
                self.report(self.start(expr), problem, &[]);
                self.mark_statement(count, self.start(self.context.prefix_range.unwrap_or(expr)));
            }
        }
        match choice {
            Choice::One { .. } | Choice::Unknown if self.is_move(&set) && self.is_moved_class(&values) => {
                Value { place: Place::Moved, ..Value::temporary(values[0].ty, Shape::Call) }
            }
            Choice::One { candidate, .. }
                if explicit.is_empty()
                    && (self.is_deleted_for(&set, &values)
                        || self.deleted_binding(callee, &set, candidate, call)
                        || !has_expansion
                            && selected.is_some_and(|id| {
                                self.program.decl(id).flags.has(Flags::DELETED)
                                    && self.direct_selection(callee, &set, id, call)
                            })) =>
            {
                let parts = Parts { names: [name; 2], ..Parts::default() };
                self.report(at, Problem::Other { kind: &DELETED_OVERLOAD, parts }, &[]);
                Value::UNKNOWN
            }
            Choice::One { candidate, result } if self.is_forwarded_auto(&candidate, result) => Value::UNKNOWN,
            Choice::One { result, .. } => self.value_of(result, Shape::Call),
            Choice::Unknown
                if !unresolved_expansion && self.lacks_fixed_arguments(callee, values.len(), at, called) =>
            {
                Value::UNKNOWN
            }
            Choice::Unknown => {
                let made = self.only_result(&set).or_else(|| self.formatted(&set, &values));
                made.map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call))
            }
            Choice::Count { .. } | Choice::Argument { .. } if self.is_class_too(&set) => Value::UNKNOWN,
            Choice::Count { .. } if self.has_outer_defaults(&set, values.len()) => Value::UNKNOWN,
            Choice::Ambiguous if set.list.iter().any(|one| matches!(one.library, Some(LibraryName::Type(_)))) => {
                if site.is_some()
                    && self.reports.len() == count
                    && self.tied_unsigned_member(callee, &set, call).is_some()
                {
                    let (callee, member) = self.callee_of(&set, name);
                    self.report(at, Problem::Ambiguous { callee, member }, &[called]);
                }
                self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call))
            }
            _ if unsatisfied.is_none() && !self.is_proven(&set)
                || self.is_unused_default(at)
                || self.may_fit_in_std(&set, name, call) =>
            {
                Value::UNKNOWN
            }
            _ if unsatisfied.is_some() => self.refuse_argument(at, name, unsatisfied.unwrap_or(QTy::UNKNOWN)),
            Choice::Nothing if self.shared_parameter_refuses_text(callee, name, &set, call) => {
                let (callee, member) = self.callee_of(&set, name);
                let problem = Problem::NoOverload { callee, member, given: values.len() as u16 };
                self.report(at, problem, &[values[0], called]);
                Value::UNKNOWN
            }
            _ => {
                let (callee, member) = self.callee_of(&set, name);
                if let Some(problem) = self.choice_problem(&choice, callee, member, call) {
                    let wrong = match choice {
                        Choice::Argument { index, .. } => values.get(usize::from(index)).copied(),
                        _ => None,
                    };
                    let at = wrong.and_then(|value| value.expr).map_or(at, |expr| self.start(expr));
                    let operand = wrong.or(values.first().copied()).unwrap_or(Value::UNKNOWN);
                    let checked = matches!(problem, Problem::ConstCall { .. })
                        && set.complete
                        && call.args.is_empty()
                        && matches!(&set.list[..], [one] if one.templates == 0 && one.on_object
                            && one.decl.is_some_and(|id| self.program.decl(id).body.is_some()))
                        && matches!(site.map(|id| self.program.expr_kind(id)), Some(ExprKind::Member { base, path, arrow: false })
                            if matches!(self.program.path(path), [part] if part.args.is_none())
                                && self.lambda_object(base).is_some());
                    let ambiguous =
                        matches!(problem, Problem::Ambiguous { callee: Callee::Library(LibraryName::Function(_)), .. })
                            && site.is_some()
                            && set.complete
                            && call.explicit.is_empty()
                            && call.object.is_none()
                            && matches!(call.args, [one] if one.ty.id == TyId::NULL)
                            && set.list.iter().all(|one| one.templates == 0 && one.library.is_some() && !one.on_object)
                            && self.direct_field_value(expr);
                    let before = self.reports.len();
                    if self.report_body(at, problem, &[operand, called], checked || ambiguous)
                        && matches!(problem, Problem::Ambiguous { .. })
                        && site.is_some()
                    {
                        if let Some(body) = self.local_accessor(at).filter(|_| self.getter_tie(expr, &set, call)) {
                            self.reports[before].local =
                                Some(crate::base::LocalCheck::AccessorBody { body, nested: false });
                        }
                    }
                    if from_singleton {
                        self.mark_statement(before, self.start(expr));
                    }
                }
                Value::UNKNOWN
            }
        }
    }

    fn getter_tie(&self, expr: ExprId, set: &Overloads, call: Call) -> bool {
        let Some(id) = self.context.function else { return false };
        let program = &self.program;
        let function = program.decl(id);
        let Some(list) = self.local_getter_statements(id) else { return false };
        let ExprKind::Call { callee, .. } = program.expr_kind(expr) else { return false };
        let ExprKind::Name { path, .. } = program.expr_kind(callee) else { return false };
        let &[part] = program.path(path) else { return false };
        let [arg] = call.args else { return false };
        if path.global
            || part.args.is_some()
            || call.object.is_some()
            || !call.explicit.is_empty()
            || !set.complete
            || set.list.len() < 2
            || !program.unread.is_empty()
            || program.may_find_by_argument(part.name, None)
            || !set.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.templates == 0
                    && !one.on_object
                    && !sig.variadic
                    && sig.required == 1
                    && matches!(&*sig.params, [p] if matches!(self.types.kind(p.id), TyKind::Number(_)))
            })
        {
            return false;
        }
        let file = program.scope_of(Program::FILE);
        match program.found(callee, &self.library) {
            Found::Functions(ids) => {
                !self.library.has_function_somewhere(program.tokens.names.text(part.name))
                    && file.named(part.name).count() == ids.len()
                    && ids.len() == set.list.len()
                    && arg.shape == Shape::Literal
                    && self.number_of(arg.ty).is_some_and(Number::is_float)
                    && set.list.iter().all(|one| {
                        one.decl.is_some_and(|id| {
                            let decl = program.decl(id);
                            ids.contains(&id)
                                && decl.scope == Program::FILE
                                && decl.body.is_some()
                                && decl.at < part.at
                                && decl.constraint.is_none()
                                && !decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
                                && self
                                    .number_of(self.types.signature(one.signature).params[0])
                                    .is_some_and(|num| num.is_signed() && !num.is_float())
                        })
                    })
                    && program.list(list).any(|stmt| program.stmt_kind(stmt) == StmtKind::Expr(expr))
            }
            Found::Library(name @ LibraryName::Function(_)) => {
                let Some(value) = arg.expr else { return false };
                let Found::Decl(id) = program.found(value, &self.library) else { return false };
                let local = program.decl(id);
                let initialized = |stmt| {
                    let StmtKind::Local(locals) = program.stmt_kind(stmt) else { return false };
                    program.list(locals).any(|id| program.decl(id).init == Start::Value(expr))
                };
                file.named(part.name).next().is_none()
                    && set.list.iter().all(|one| one.library == Some(name))
                    && self.number_of(arg.ty) == Some(Number::Uint64)
                    && local.kind == DeclKind::Variable
                    && local.at > function.at
                    && local.ty.is_some_and(|node| !self.has_auto(node))
                    && program.list(list).any(initialized)
            }
            _ => false,
        }
    }

    fn erased_argument(&mut self, callee: ExprId, set: &Overloads, one: &Candidate, call: Call) -> bool {
        let ([arg], Some(id)) = (call.args, one.decl) else { return false };
        if !matches!(self.types.kind(arg.ty.id), TyKind::Enum(Owner::Script(_)))
            || !set.complete
            || !matches!(&*set.list, [single] if single == one)
            || one.on_object
            || one.templates != 0
            || !call.explicit.is_empty()
            || call.object.is_some()
        {
            return false;
        }
        let decl = self.program.decl(id);
        let ([to], Some(expr)) = (&*self.types.signature(one.signature).params, arg.expr) else { return false };
        decl.scope == Program::FILE
            && decl.kind == DeclKind::Function
            && decl.body.is_some()
            && decl.constraint.is_none()
            && !decl.flags.has(Flags::SPECIALIZED.with(Flags::VARIADIC).with(Flags::DELETED))
            && self.checked_call(callee)
            && matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids.as_slice() == [id])
            && self.refuse_erasure(*to, expr)
    }

    fn moved_list_parameter(&mut self, callee: ExprId, id: DeclId, candidate: &Candidate, call: Call) {
        let function = *self.program.decl(id);
        if !call.explicit.is_empty()
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || function.params.len() != call.args.len()
            || self.types.signature(candidate.signature).variadic
            || self.is_constrained(candidate)
            || self.returns_several(id)
            || self.context.behind_return
            || self.asked != 0
            || self.instances.element.is_some()
        {
            return;
        }
        let scope = self.program.scope_of(function.scope);
        if scope.unsure || !scope.named(function.name).eq([id]) {
            return;
        }
        match (self.program.expr_kind(callee), call.object) {
            (ExprKind::Name { .. }, None)
                if function.scope == Program::FILE
                    && !function.templates.is_empty()
                    && self.checked_call(callee)
                    && !self.program.may_find_by_argument(function.name, None)
                    && !self.has_library_function(function.name) => {}
            (ExprKind::Member { base, path, arrow: false }, Some(object)) => {
                let TyKind::Class(Owner::Script(class), _) = self.types.kind(object.ty.id) else { return };
                let owner = self.program.decl(class);
                if self.program.scope_of(function.scope).owner != Some(class)
                    || !self.program.bases_of(class).is_empty()
                    || owner.scope != Program::FILE
                    || owner.templates.is_empty()
                    || owner.arguments.is_some()
                    || !self.program.scope_of(Program::FILE).named(owner.name).eq([class])
                    || self.is_open(object.ty)
                    || !self.checked_call(base)
                    || !matches!(self.program.path(path), [part] if part.args.is_none())
                {
                    return;
                }
            }
            _ => return,
        }
        let signature = self.types.signature(candidate.signature);
        for (&to, arg) in signature.params.iter().zip(call.args) {
            if arg.place != Place::Moved || arg.ty != to || !self.is_of(to, "std::vector") || self.is_open(to) {
                continue;
            }
            let TyKind::Class(_, args) = self.types.kind(to.id) else { continue };
            let [element] = self.types.args(args)[..] else { continue };
            let Some(expr) = arg.expr.filter(|_| self.is_of(element, "std::unique_ptr")) else { continue };
            let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { continue };
            let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { continue };
            if self.library.function_name(k) != "std::move" || args.len() != 1 || !self.checked_call(callee) {
                continue;
            }
            let source = ExprId(self.program.lists[args.start as usize]);
            let ExprKind::Name { scope, .. } = self.program.expr_kind(source) else { continue };
            let Found::Decl(local) = self.program.found(source, &self.library) else { continue };
            let local = self.program.decl(local);
            if local.kind != DeclKind::Variable
                || local.scope != scope
                || self.program.scope_of(scope).kind != ScopeKind::Block
                || local.init != Start::None
                || local.live != Live::Always
                || local.flags.has(Flags::STATIC.with(Flags::EXTERN))
            {
                continue;
            }
            let Some(TypeNode::Named { path, scope }) = local.ty.map(|ty| self.program.node(ty)) else { continue };
            let Found::Library(LibraryName::Type(vector)) = self.program.find_path(path, scope, &self.library) else {
                continue;
            };
            if self.library.type_name(vector) == "std::vector" {
                let parts = Parts { types: [Some(to), None], ..Parts::default() };
                self.report(self.start(expr), Problem::Other { kind: &MOVED_LIST, parts }, &[*arg]);
                break;
            }
        }
    }

    fn note_prototype(&mut self, callee: ExprId, set: &Overloads, id: DeclId, call: Call) {
        let decl = *self.program.decl(id);
        if !decl.flags.has(Flags::FORWARD)
            || decl.kind != DeclKind::Function
            || decl.scope != Program::FILE
            || decl.live != Live::Always
            || decl.body.is_some()
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED).with(Flags::EXTERN).with(Flags::VARIADIC))
            || !set.complete
            || set.list.len() != 1
            || call.object.is_some()
            || !call.explicit.is_empty()
            || self.asked != 0
            || self.context.behind_return
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
            || !self.program.scope_of(Program::FILE).named(decl.name).eq([id])
            || self.program.may_find_by_argument(decl.name, None)
        {
            return;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let &[part] = self.program.path(path) else { return };
        if !path.global
            && part.name == decl.name
            && part.args.is_none()
            && decl.at < part.at
            && self.checked_caller(scope, part.at)
            && !self.has_library_function(decl.name)
        {
            self.selected_prototypes.insert(part.at, decl.at);
        }
    }

    fn note_value_call(&mut self, callee: ExprId, id: DeclId, explicit: &[QTy]) {
        let &[arg] = explicit else { return };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let [part] = self.program.path(path) else { return };
        let decl = *self.program.decl(id);
        if !matches!(self.types.kind(arg.id), TyKind::Constant(_))
            || self.asked != 0
            || self.context.behind_return
            || path.global
            || decl.kind != DeclKind::Function
            || decl.scope != Program::FILE
            || decl.name != part.name
            || decl.body.is_none()
            || decl.constraint.is_some()
            || decl.templates.len() != 1
            || !decl.params.is_empty()
            || decl.flags.has(Flags::SPECIALIZED.with(Flags::VARIADIC))
            || !self.program.scope_of(decl.scope).named(decl.name).eq([id])
            || !self.checked_caller(scope, part.at)
            || !self.is_head_certain(id)
        {
            return;
        }
        self.instances.value_calls.insert((id, self.types.arguments(explicit)));
    }

    fn deduce_constants(&mut self, callee: ExprId, set: &Overloads, values: &mut [Value]) {
        let [left, right] = values else { return };
        let (missing, other) = match (left.ty.is_unknown(), right.ty.is_unknown()) {
            (true, false) => (left, right),
            (false, true) => (right, left),
            _ => return,
        };
        let Some(expr) = missing.expr else { return };
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let [space, part] = self.program.path(path) else { return };
        if self.instances.querying
            || self.asked != 0
            || self.context.live != Live::Always
            || self.context.behind_return
            || path.global
            || space.name != Symbol::STD
            || space.args.is_some()
            || part.args.is_some()
            || !matches!(self.library.function_name(k), "std::max" | "std::min")
            || !set.list.iter().all(|one| one.library == Some(LibraryName::Function(k)))
            || self.number_of(other.ty).is_none()
        {
            return;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Name { path, .. } => {
                let (Some(function), Some(args)) = (self.context.function, self.context.arguments) else { return };
                if !self.instances.value_calls.contains(&(function, args))
                    || self.context.lambda.is_some()
                    || path.global
                    || !matches!(self.program.path(path), [part] if part.args.is_none())
                    || !other.expr.is_some_and(|expr| self.integer_literal(expr))
                    || self.program.reaches(scope, |id| {
                        let here = self.program.scope_of(id);
                        here.unsure
                            || here.named(Symbol::STD).next().is_some()
                            || here.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
                    })
                {
                    return;
                }
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return };
                let decl = self.program.decl(id);
                if decl.kind != DeclKind::ValueParameter
                    || decl.flags.has(Flags::PACK)
                    || !self.program.list::<DeclId>(self.program.decl(function).templates).eq([id])
                {
                    return;
                }
            }
            ExprKind::Call { callee, args } if args.is_empty() => {
                let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return };
                let [space, limits, name] = self.program.path(path) else { return };
                if space.name != Symbol::STD
                    || space.args.is_some()
                    || self.program.tokens.names.text(limits.name) != "numeric_limits"
                    || name.args.is_some()
                    || !matches!(self.program.tokens.names.text(name.name), "max" | "min" | "lowest")
                    || !self.checked_caller(scope, part.at)
                {
                    return;
                }
                let Some(Found::Decl(id)) = other.expr.map(|arg| self.program.found(arg, &self.library)) else {
                    return;
                };
                if self.program.decl(id).kind != DeclKind::Parameter {
                    return;
                }
            }
            _ => return,
        }
        let Some((crate::model::syntax::Constant::Int(value), number)) = self.typed_constant(expr) else { return };
        let Some((low, high)) = super::constant::whole_range(number) else { return };
        if (low..=high).contains(&value) && other.ty.id != QTy::number(number).id {
            *missing = Value { expr: Some(expr), ..Value::temporary(QTy::number(number), Shape::Computed) };
        }
    }

    fn check_lambda_access(&mut self, callee: ExprId, lambda: DeclId, values: &[Value]) {
        let [value] = values else { return };
        let decl = *self.program.decl(lambda);
        if !self.in_plain_function()
            || !self.checks_index_use()
            || !decl.templates.is_empty()
            || decl.params.len() != 1
            || !decl.inits.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
        {
            return;
        }
        let Found::Decl(local) = self.program.found(callee, &self.library) else { return };
        let local = self.program.decl(local);
        let Start::Value(init) = local.init else { return };
        if local.kind != DeclKind::Variable
            || self.program.scope_of(local.scope).kind != ScopeKind::Block
            || local.scope != decl.scope
            || self.program.expr_kind(init) != ExprKind::Lambda(lambda)
        {
            return;
        }
        let Some(param) = self.program.list::<DeclId>(decl.params).next() else { return };
        let param = self.program.decl(param);
        if param.flags.has(Flags::PACK) || param.ty.is_none_or(|ty| self.program.node(ty) != TypeNode::Auto) {
            return;
        }
        if let Some(expr) = value.expr {
            self.private_lambda_field(expr, false);
        }
        let Some(StmtKind::Block(stmts)) = decl.body.map(|body| self.program.stmt_kind(body)) else { return };
        let Some(first) = self.program.list(stmts).next() else { return };
        if let StmtKind::Expr(expr) = self.program.stmt_kind(first) {
            if self.number_of(value.ty).is_some() && value.shape == Shape::Literal {
                self.private_lambda_field(expr, true);
            }
        }
    }

    fn private_lambda_field(&mut self, expr: ExprId, global: bool) {
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(expr) else { return };
        let &[part] = self.program.path(path) else { return };
        let ExprKind::Name { path: object, .. } = self.program.expr_kind(base) else { return };
        let Found::Decl(id) = self.program.found(base, &self.library) else { return };
        let decl = self.program.decl(id);
        let from = if global {
            decl.kind == DeclKind::Variable && decl.scope == Program::FILE
        } else {
            decl.kind == DeclKind::Parameter && self.program.scope_of(decl.scope).owner == self.context.function
        };
        if !from
            || part.args.is_some()
            || object.global
            || self.program.path(object).len() != 1
            || decl.live != Live::Always
            || decl.flags.has(Flags::EXTERN)
            || decl.at >= part.at
        {
            return;
        }
        let ty = self.declared(id);
        let (ty, _) = self.types.referred(ty);
        let Some((class, args)) = self.class_of(ty) else { return };
        let owner = self.program.decl(class);
        if !args.is_empty()
            || owner.scope != Program::FILE
            || !owner.templates.is_empty()
            || owner.arguments.is_some()
            || !self.program.bases_of(class).is_empty()
            || self.has_friends(class)
        {
            return;
        }
        let value = Value::object(ty, Shape::Name);
        let Answer::Yes(Member::Field { ty: of, decl: Some(field) }) = self.member(&value, part.name, false) else {
            return;
        };
        let decl = self.program.decl(field);
        if decl.kind == DeclKind::Field
            && decl.access == Access::Private
            && !decl.flags.has(Flags::STATIC)
            && self.number_of(of).is_some()
            && self.accessible(field, ty).is_no()
        {
            let problem = Problem::Private { class, name: part.name, access: AccessUse::Read };
            self.report(part.at, problem, &[]);
        }
    }

    fn read_auto_arguments(&mut self, lambda: DeclId, values: &[Value]) {
        let params = self.program.decl(lambda).params;
        if self.unread_indexes.is_empty() || !self.checks_index_use() || params.len() != values.len() {
            return;
        }
        let params: Vec<DeclId> = self.program.list(params).collect();
        for (param, value) in params.into_iter().zip(values) {
            let decl = self.program.decl(param);
            let (Some(node), Some(expr)) = (decl.ty, value.expr) else { continue };
            if !decl.flags.has(Flags::PACK) && self.has_auto(node) {
                let to = self.deduce_auto(node, value);
                self.refuse_index_for(to, expr);
            }
        }
    }

    fn refuse_read_indexes(&mut self, candidate: &Candidate, name: Symbol, values: &[Value], complete: bool) {
        if self.unread_indexes.is_empty() {
            return;
        }
        if candidate.decl.is_none() && !(complete && self.checks_index_use()) {
            let reads = match candidate.library {
                Some(LibraryName::Function(k)) => {
                    matches!(self.library.function_name(k), "abs" | "sqrt" | "pow" | "std::to_string")
                }
                Some(LibraryName::Type(k)) => matches!(
                    (self.library.type_name(k), self.program.tokens.names.text(name)),
                    ("std::vector", "at" | "resize") | ("std::string", "substr" | "push_back")
                ),
                _ => false,
            };
            if !reads {
                return;
            }
        }
        self.read_parameters(candidate, values);
    }

    pub(super) fn read_parameters(&mut self, candidate: &Candidate, values: &[Value]) {
        if self.unread_indexes.is_empty() {
            return;
        }
        let params = self.types.signature(candidate.signature).params.clone();
        for (&param, value) in params.iter().zip(values) {
            if let Some(expr) = value.expr {
                self.refuse_index_for(param, expr);
            }
        }
    }

    fn refuses_arms(&mut self, set: &Overloads, values: &[Value]) -> bool {
        let takes = |one: &&Candidate| {
            let signature = self.types.signature(one.signature);
            values.len() >= signature.required.into() && values.len() <= signature.params.len()
        };
        let list: Vec<Candidate> = set.list.iter().filter(takes).copied().collect();
        if !set.complete || list.is_empty() {
            return false;
        }
        let alone = matches!(list[..], [one] if one.library.is_none() || !one.on_object);
        values.iter().enumerate().any(|(k, value)| {
            let Some(expr) = value.expr else { return false };
            let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return false };
            let (a, b) = (self.value(yes, Use::default()), self.value(no, Use::default()));
            let class = self.is_class_value(&a) || self.is_class_value(&b);
            let refused = list.iter().all(|one| {
                let param = self.types.signature(one.signature).params[k];
                if class && (!alone || self.types.is_generic(param)) {
                    let (target, binding) = self.types.referred(param);
                    one.library.is_none() || binding != Some(Binding::Lvalue) || target.constant
                } else {
                    !self.binds_arms(param, &a, &b)
                }
            });
            refused && self.refuse_arms(expr)
        })
    }

    fn picked_part(&mut self, callee: ExprId, values: &[Value], at: u32) -> Option<Value> {
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let [space, part] = self.program.path(path) else { return None };
        let function = self.program.tokens.names.text(part.name);
        let of_variant = matches!(function, "get_if" | "holds_alternative");
        let is_get = space.name == Symbol::STD && (function == "get" || of_variant);
        let given = part.args.filter(|args| is_get && args.len() == 1)?;
        let [from] = values else { return None };
        let mut from = *from;
        if function == "get_if" {
            let TyKind::Pointer(to) = self.types.kind(from.ty.id) else { return None };
            from.ty = to;
        }
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(from.ty.id) else { return None };
        let name = self.library.type_name(k);
        if self.types.args(args).is_empty()
            || self.is_open(from.ty)
            || !matches!(name, "std::tuple" | "std::pair" | "std::variant")
            || of_variant && name != "std::variant"
        {
            return None;
        }
        let held = self.types.args(args).clone();
        let wanted = self.resolve(TypeNodeId(self.program.lists[given.start as usize]));
        let types = [Some(from.ty.without_const()), Some(wanted)];
        let parts = |number: i64| Parts { types, numbers: [number, held.len() as i64], ..Parts::default() };
        match self.types.kind(wanted.id) {
            TyKind::Constant(number) => {
                if (0..held.len() as i64).contains(&number) {
                    return None;
                }
                let parts = Parts { types: [types[0], None], ..parts(number) };
                self.report(at, Problem::Other { kind: &NO_PART, parts }, &[]);
                Some(Value::UNKNOWN)
            }
            TyKind::Class(..) | TyKind::Number(_) | TyKind::Enum(_)
                if !self.is_open(wanted) && !held.iter().any(|one| one.id == wanted.id) =>
            {
                let parts = parts(0);
                self.report(at, Problem::Other { kind: &NO_ALTERNATIVE, parts }, &[]);
                Some(Value::UNKNOWN)
            }
            _ => None,
        }
    }

    fn makes_unnamed_type(&self, callee: ExprId) -> bool {
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return false };
        let [space, part] = self.program.path(path) else { return false };
        space.name == Symbol::STD
            && part.args.is_none()
            && matches!(self.program.tokens.names.text(part.name), "make_unique" | "make_shared")
    }

    fn is_open_name(&self, callee: ExprId) -> bool {
        matches!(self.program.expr_kind(callee), ExprKind::Name { path, .. }
            if self.program.path(path).len() == 1 && !path.global)
    }

    /// The compiler accepts an unknown name in `f(m, m.read(a + nope))` with a template parameter as the type of `m`.
    /// Of an argument `object.field` for a reference the compiler checks all but the last step.
    fn drop_bound_reads(&mut self, count: usize, set: &Overloads, args: &[ExprId]) {
        for (k, &arg) in args.iter().enumerate() {
            let number = self.is_number_field(arg);
            let bound = |one: &&Candidate| {
                let Some(&param) = self.types.signature(one.signature).params.get(k) else { return false };
                let (of, reference) = self.types.referred(param);
                let is_other = number && one.library.is_some() && matches!(self.types.kind(of.id), TyKind::Class(..));
                reference.is_some() && !is_other
            };
            let Some(first) = set.list.iter().find(bound) else { continue };
            let arrows = first.library.is_none();
            self.drop_private_reads(count, &[arg], arrows);
        }
    }

    fn drop_nested_reports(&mut self, count: usize, callee: ExprId, args: List) {
        if self.reports.len() == count || self.context.live != Live::WhenInstantiated {
            return;
        }
        let args: Vec<ExprId> = self.program.list(args).collect();
        if !self.is_dependent(callee, 0) && !args.iter().any(|&arg| self.is_dependent(arg, 0)) {
            return;
        }
        let nested = |&&arg: &&ExprId| self.is_dependent(arg, 0);
        let nested: Vec<_> = args.iter().filter(nested).map(|&arg| self.program.expr_span(arg)).collect();
        let mut at = 0;
        self.reports.retain(|report| {
            at += 1;
            at <= count || !nested.iter().any(|span| (span.start..span.end).contains(&report.at))
        });
    }

    fn is_dependent(&self, expr: ExprId, depth: u32) -> bool {
        if depth > 24 || self.values[expr.0 as usize].is_some_and(|value| self.types.is_generic(value.ty)) {
            return true;
        }
        let inner = |expr| self.is_dependent(expr, depth + 1);
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let found = matches!(self.program.found(expr, &self.library), Found::Decl(_));
                found && self.values[expr.0 as usize].is_some_and(|value| self.is_open(value.ty))
            }
            ExprKind::Member { base, .. } => inner(base),
            ExprKind::Unary { value, .. } => inner(value),
            ExprKind::Binary { left, right, .. } => inner(left) || inner(right),
            ExprKind::Conditional { test, yes, no } => inner(test) || inner(yes) || inner(no),
            ExprKind::Construct { args, .. } => self.program.list(args).any(inner),
            ExprKind::Lambda(_) | ExprKind::Braces { .. } | ExprKind::Opaque => true,
            ExprKind::Index { base, args } | ExprKind::Call { callee: base, args } => {
                inner(base) || self.program.list(args).any(inner)
            }
            _ => false,
        }
    }

    /// `format("{}", text)` finds `std::format` through the type of `text`.
    fn library_beside_arguments(&self, name: Symbol, values: &[Value]) -> Option<LibraryName> {
        let found = self.library.find(&format!("std::{}", self.program.tokens.names.text(name)))?;
        let in_std = |value: &Value| {
            let ty = match self.types.kind(value.ty.id) {
                TyKind::Pointer(to) | TyKind::Array(to, _) => to,
                _ => value.ty,
            };
            match self.types.kind(ty.id) {
                TyKind::Class(Owner::Library(k), _) => self.library.type_name(k).starts_with("std::"),
                _ => self.is_open(ty),
            }
        };
        values.iter().any(in_std).then_some(found)
    }

    /// `None` if no argument brings a function of this name.
    fn found_by_argument(&mut self, callee: ExprId, name: Symbol, values: &[Value], before: usize) -> Option<Value> {
        let end = self.start(callee);
        let typed = matches!(self.program.expr_kind(callee), ExprKind::Name { path, .. }
            if self.program.path(path).iter().any(|part| part.args.is_some()));
        let none = Overloads { list: Rc::from([]), complete: true };
        let mut set = self.with_other_functions(none, callee, name, values, end);
        let call = Call { object: None, explicit: &[], args: values, how: Init::Argument };
        let mut associated = None;
        if set.list.is_empty() {
            let library = self.library_beside_arguments(name, values);
            let direct = set.complete && !typed && self.reports.len() == before;
            if direct && library.is_none() {
                if let Some(problem) = self.wrapped_argument(callee, call) {
                    self.report(end, problem, values);
                    self.mark_statement(before, end);
                    return Some(Value::UNKNOWN);
                }
            }
            let LibraryName::Function(k) = library? else {
                return Some(Value::UNKNOWN);
            };
            set = self.library.functions(k, &mut self.types);
            associated = direct.then_some(k);
            if !typed {
                self.check_format_operand(callee, &set, values, true);
                if let Some(problem) = self
                    .associated_count(callee, &set, values)
                    .or_else(|| self.associated_offset(callee, &set, values))
                    .or_else(|| self.predicate_range(callee, &set, values))
                {
                    self.report(self.start(callee), problem, values);
                }
            }
        }
        let choice = self.choose(&set, call);
        if let Some(k) = associated.filter(|_| self.reports.len() == before) {
            if self.associated_input(callee, k, &set, values, &choice).is_some() {
                self.mark_statement(before, end);
            }
        }
        Some(match choice {
            Choice::One { candidate, result } if !self.is_forwarded_auto(&candidate, result) => {
                self.need_instance(&set, &candidate, call);
                self.value_of(result, Shape::Call)
            }
            Choice::Unknown => self.only_result(&set).map_or(Value::UNKNOWN, |ty| self.value_of(ty, Shape::Call)),
            choice @ (Choice::Count { .. } | Choice::Argument { .. } | Choice::Nothing)
                if set.complete && !typed && self.is_proven(&set) && self.has_main() =>
            {
                let (named, member) = self.callee_of(&set, name);
                if let Some(problem) = self.choice_problem(&choice, named, member, call) {
                    self.report(self.start(callee), problem, &[values.first().copied().unwrap_or(Value::UNKNOWN)]);
                }
                Value::UNKNOWN
            }
            _ => Value::UNKNOWN,
        })
    }

    /// `object.level` or, in a method, `level`.
    fn plain_property(&self, arg: &Value) -> Option<(u32, Symbol)> {
        let expr = arg.expr?;
        let at = self.start(expr);
        match self.program.expr_kind(expr) {
            ExprKind::Member { path, arrow: false, .. } if arg.shape == Shape::Call => {
                Some((at, self.program.path(path).last()?.name))
            }
            ExprKind::Name { path, .. } => match self.program.found(expr, &self.library) {
                Found::Decl(id) if self.program.decl(id).kind == DeclKind::Property => {
                    Some((at, self.program.path(path).last()?.name))
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// `std::min(object.level, 1)` finds no type for a property `level`, `std::min<int64>(object.level, 1)` does.
    fn undeduced_property(&self, choice: &Choice, set: &Overloads, call: Call, name: Symbol) -> Option<(u32, Symbol)> {
        if let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) {
            if self.library.function_name(k) == "std::format" {
                return call.args.iter().skip(1).find_map(|arg| self.plain_property(arg));
            }
        }
        let Choice::One { candidate, .. } = choice else { return None };
        if matches!(candidate.library, Some(LibraryName::Function(k)) if self.library.function_name(k) == "std::exchange")
        {
            return None;
        }
        // `list.insert(it, object.property)` compiles, `emplace_back` does not.
        let inserts = call.object.is_some() && self.program.tokens.names.text(name) == "insert";
        if !call.explicit.is_empty() || inserts {
            return None;
        }
        let written = set
            .list
            .iter()
            .find(|one| one.templates > 0 && (one.decl, one.library) == (candidate.decl, candidate.library))?;
        let params = &self.types.signature(written.signature).params;
        let property = |arg: &Value| {
            let expr = arg.expr.filter(|_| arg.shape == Shape::Call)?;
            let ExprKind::Member { path, .. } = self.program.expr_kind(expr) else { return None };
            Some((self.start(expr), self.program.path(path).last()?.name))
        };
        let pattern = |param: QTy| self.types.referred(param).0.id;
        call.args.iter().zip(params.iter()).filter(|(_, &param)| self.types.is_generic(param)).find_map(
            |(arg, &param)| {
                let mut others = call.args.iter().zip(params.iter());
                let known = others.any(|(other, &one)| pattern(one) == pattern(param) && property(other).is_none());
                property(arg).filter(|_| !known)
            },
        )
    }

    pub(super) fn unseen(&mut self, expr: ExprId, depth: u32) -> Option<(&'static Kind, Symbol)> {
        if depth > 8 {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Member { path, .. } => {
                let is_read = self.value(expr, Use::default()).shape == Shape::Call;
                let name = self.program.path(path).last().filter(|_| is_read)?.name;
                Some((&PROPERTY_ARGUMENT, name))
            }
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                let decl = self.program.decl(id);
                let of_set = |owner: DeclId| self.program.decl(owner).at == decl.at;
                match decl.kind {
                    DeclKind::Property => Some((&PROPERTY_ARGUMENT, decl.name)),
                    DeclKind::Parameter if self.program.scope_of(decl.scope).owner.is_some_and(of_set) => {
                        Some((&SET_ARGUMENT, decl.name))
                    }
                    _ => self.unseen.contains(&id).then_some((&COPIED_ARGUMENT, decl.name)),
                }
            }
            ExprKind::Call { callee, .. } => {
                let called = self.value(callee, Use::default());
                let TyKind::Delegate(delegate) = self.types.kind(called.ty.id) else {
                    let ExprKind::Member { base, .. } = self.program.expr_kind(callee) else { return None };
                    let is_call = matches!(self.program.expr_kind(base), ExprKind::Call { .. });
                    return self.unseen(base, depth + 1).filter(|_| is_call);
                };
                let is_seen = match self.program.expr_kind(callee) {
                    ExprKind::Name { path, .. } => {
                        let in_loop = matches!(self.program.found(callee, &self.library), Found::Decl(id)
                            if self.loop_parts.contains(&id));
                        let result = self.value(expr, Use::default()).ty;
                        self.program.path(path).len() > 1
                            || !in_loop && !matches!(self.types.kind(result.id), TyKind::Class(..))
                    }
                    ExprKind::Member { .. } | ExprKind::Index { .. } | ExprKind::Call { .. } => false,
                    _ => true,
                };
                (!is_seen).then_some((&DELEGATE_ARGUMENT, self.program.decl(delegate).name))
            }
            ExprKind::Binary { op: Op::Plus, left, right } => {
                let right = self.value(right, Use::default()).ty;
                let is_float = self.number_of(right).is_some_and(Number::is_float);
                self.unseen(left, depth + 1).filter(|_| !is_float)
            }
            _ => None,
        }
    }

    fn property_operand(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<Problem> {
        if !call.explicit.is_empty() || call.object.is_some() {
            return None;
        }
        let first = set.list.first()?;
        let (target, property, expected) = match (first.library, call.args) {
            (None, [arg]) if first.templates == 1 && self.deduces_one_type(set, call) => {
                let expr = arg.expr?;
                let property = match self.program.expr_kind(expr) {
                    ExprKind::Unary { op: Op::Minus, value, .. } => value,
                    ExprKind::Binary { op: Op::Minus | Op::Star, left, right } if self.integer_literal(right) => left,
                    ExprKind::Conditional { yes, no, .. }
                        if self.integer_literal(no)
                            || self.property_type(no).is_some_and(|ty| ty.id == QTy::number(Number::Int64).id) =>
                    {
                        yes
                    }
                    _ => return None,
                };
                let id = first.decl?;
                let function = self.program.decl(id);
                let param = self.types.signature(first.signature).params[0];
                if function.body.is_none()
                    || self.types.signature(first.signature).required != 1
                    || !matches!(self.types.kind(param.id), TyKind::Parameter(0))
                    || self.returns_several(id)
                    || self.program.may_find_by_argument(function.name, None)
                    || self.has_library_function(function.name)
                {
                    return None;
                }
                (Callee::Script(id), property, Number::Int64)
            }
            (Some(target @ LibraryName::Function(k)), [format, arg])
                if self.library.function_name(k) == "std::format"
                    && format.shape == Shape::Literal
                    && arg.shape == Shape::Name
                    && !self.is_open(arg.ty) =>
            {
                let Found::Decl(id) = self.program.found(arg.expr?, &self.library) else { return None };
                let decl = self.program.decl(id);
                let Start::Value(source) = decl.init else { return None };
                let ExprKind::Binary { op: Op::Star, left, right } = self.program.expr_kind(source) else {
                    return None;
                };
                if !self.integer_literal(right)
                    || decl.kind != DeclKind::Variable
                    || decl.live != Live::Always
                    || decl.flags.has(Flags::STATIC)
                    || decl.flags.has(Flags::CONSTEXPR)
                    || self.program.node(decl.ty?) != TypeNode::Auto
                    || self.program.scope_of(decl.scope).kind != ScopeKind::Block
                    || !set.list.iter().all(|one| one.library == Some(target))
                    || self.program.found(callee, &self.library) != Found::Library(target)
                {
                    return None;
                }
                (Callee::Library(target), left, Number::Float64)
            }
            _ => return None,
        };
        if !self.checked_call(callee) {
            return None;
        }
        let ty = self.property_type(property)?;
        (ty.id == QTy::number(expected).id).then_some(Problem::NoOverload {
            callee: target,
            member: Symbol::NONE,
            given: call.args.len() as u16,
        })
    }

    fn integer_literal(&self, expr: ExprId) -> bool {
        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(Number::Int32, _)))
    }

    fn has_unseen(&mut self, values: &[Value]) -> bool {
        values.iter().filter_map(|value| value.expr).any(|expr| self.unseen(expr, 0).is_some())
    }

    fn unseen_argument(
        &mut self,
        choice: &Choice,
        set: &Overloads,
        call: Call,
        name: Symbol,
    ) -> Option<(u32, (&'static Kind, Symbol))> {
        if !call.explicit.is_empty() {
            return None;
        }
        let mut unseen: Vec<Option<(u32, (&'static Kind, Symbol))>> = Vec::with_capacity(call.args.len());
        for arg in call.args {
            let found = arg.expr.and_then(|expr| Some((self.start(expr), self.unseen(expr, 0)?)));
            unseen.push(found);
        }
        if let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) {
            return match self.library.function_name(k) {
                "std::format" => unseen.into_iter().skip(1).flatten().next(),
                "std::make_pair" | "std::make_tuple" => unseen.into_iter().flatten().next(),
                "std::move" => {
                    let of_property = |kind: &Kind| std::ptr::eq(kind, &PROPERTY_ARGUMENT);
                    unseen.into_iter().next().flatten().filter(|&(_, (kind, _))| !of_property(kind))
                }
                _ => None,
            };
        }
        let of_vector = call.object.is_some_and(|object| self.is_vector(object.ty));
        if of_vector && self.program.tokens.names.text(name) == "emplace_back" {
            return unseen.into_iter().flatten().next();
        }
        let Choice::One { candidate, .. } = choice else { return None };
        let written =
            set.list.iter().find(|one| one.templates > 0 && one.decl.is_some() && one.decl == candidate.decl)?;
        let params = self.types.signature(written.signature).params.clone();
        let [param] = params[..] else { return None };
        let is_plain = matches!(self.types.kind(self.types.referred(param).0.id), TyKind::Parameter(_));
        unseen.into_iter().next().flatten().filter(|_| is_plain)
    }

    /// `my_f()` makes an object if `my_f` is a class as well as a function.
    fn is_class_too(&self, set: &Overloads) -> bool {
        set.list.iter().filter_map(|one| one.decl).map(|id| self.program.decl(id)).any(|decl| {
            let mut same = self.program.scope_of(decl.scope).named(decl.name);
            decl.kind == DeclKind::Function && same.any(|id| self.program.decl(id).kind == DeclKind::Class)
        })
    }

    /// `static auto l = [](int32 a) { };` takes `l("a")`, only the number of arguments is checked.
    fn is_lasting_lambda(&self, callee: ExprId, called: &Value) -> bool {
        if !matches!(self.types.kind(called.ty.id), TyKind::Closure(_)) {
            return false;
        }
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return false };
        self.program.decl(id).flags.has(Flags::STATIC)
    }

    fn computed_noncallable(&mut self, callee: ExprId, ty: QTy) -> bool {
        if !self.plain_operator_body() || self.is_unused_default(self.start(callee)) {
            return false;
        }
        let numeric = |id: ExprId| {
            self.values[id.0 as usize]
                .is_some_and(|v| matches!(v.shape, Shape::Name | Shape::Literal) && self.number_of(v.ty).is_some())
        };
        match self.program.expr_kind(callee) {
            ExprKind::Binary { op: Op::Plus, left, right } => {
                self.number_of(ty).is_some() && numeric(left) && numeric(right) && self.written_operators(Op::Plus) == 0
            }
            ExprKind::Cast { kind: crate::model::syntax::CastKind::Static, value, .. } => {
                self.number_of(ty).is_some() && numeric(value)
            }
            ExprKind::Construct { args, braces: false, .. } => {
                args.is_empty() && self.is_script_class(ty) && self.has_no_bases_or_conversions(ty)
            }
            ExprKind::Conditional { yes, no, .. } => {
                self.is_script_class(ty)
                    && self.has_no_bases_or_conversions(ty)
                    && [yes, no].iter().all(|id| {
                        self.values[id.0 as usize].is_some_and(|v| {
                            v.ty.id == ty.id
                                && v.place == Place::Object
                                && matches!(v.shape, Shape::Name | Shape::Field)
                        })
                    })
            }
            _ => false,
        }
    }

    /// `this(5)`, and `a.count()` for a property that is no function
    fn refuse_uncallable(&mut self, callee: ExprId) -> bool {
        let (kind, part) = match self.program.expr_kind(callee) {
            ExprKind::This => (&THIS_CALLED, None),
            ExprKind::Member { path, .. } => match *self.program.path(path) {
                [part] => (&PROPERTY_CALLED, Some(part)),
                _ => return false,
            },
            _ => return false,
        };
        let at = self.start(callee);
        let Some(part) = part else { return self.report(at, Problem::Other { kind, parts: Parts::default() }, &[]) };
        let decls = &self.program.decls;
        let properties = self.members.properties.get_or_insert_with(|| {
            decls.iter().filter(|decl| decl.kind == DeclKind::Property).map(|decl| decl.name).collect()
        });
        if !properties.contains(&part.name) {
            return false;
        }
        let Some(ty) = self.property_type(callee) else { return false };
        if self.is_open(ty)
            || !matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Delegate(_) | TyKind::Class(..))
        {
            return false;
        }
        let parts = Parts { names: [part.name; 2], types: [Some(ty), None], ..Parts::default() };
        self.report(part.at, Problem::Other { kind, parts }, &[])
    }

    fn receiver_problem(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<Problem> {
        let context = self.context;
        if call.object.is_some()
            || !set.complete
            || !set.list.iter().any(|one| one.on_object)
            || context.this.is_some()
            || context.class.is_none()
            || context.lambda.is_some()
            || context.arguments.is_some()
            || context.live != Live::Always
            || self.program.extent != Extent::Whole
            || !call.explicit.is_empty()
            || call.args.iter().any(|arg| self.is_open(arg.ty) || self.is_script_class(arg.ty))
            || !context.function.is_some_and(|id| self.program.decl(id).flags.has(Flags::STATIC))
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let id = set.list[0].decl?;
        let decl = *self.program.decl(id);
        let here = self.program.scope_of(decl.scope);
        let owner = here.owner.filter(|_| here.kind == ScopeKind::Class && !here.unsure)?;
        let class = self.program.decl(owner);
        if !class.templates.is_empty()
            || class.arguments.is_some()
            || class.flags.has(Flags::INTERFACE)
            || !self.program.bases_of(owner).is_empty()
            || here.named(decl.name).count() != set.list.len()
        {
            return None;
        }
        let mut static_fit = false;
        for one in set.list.iter() {
            let method = self.program.decl(one.decl?);
            let sig = self.types.signature(one.signature);
            if method.scope != decl.scope
                || method.kind != DeclKind::Function
                || method.body.is_none()
                || method.constraint.is_some()
                || method.flags.has(Flags::FRIEND)
                || method.flags.has(Flags::VIRTUAL)
                || method.flags.has(Flags::OVERRIDE)
                || method.flags.has(Flags::FINAL)
                || method.live != Live::Always
                || one.templates != 0
                || sig.variadic
                || sig.params.iter().any(|&ty| self.is_open(ty))
                || method.ty.is_some_and(|ty| self.program.several.contains_key(&ty))
            {
                return None;
            }
            static_fit |= !one.on_object && (sig.required as usize..=sig.params.len()).contains(&call.args.len());
        }
        let ty = self.class_type(owner);
        match self.program.path(path) {
            [_] if context.class == Some(owner) && !path.global && !static_fit => {}
            [part, _] if part.args.is_none() => {
                if self.class_written_before(path, scope) != Some(ty) {
                    return None;
                }
            }
            _ => return None,
        }
        if static_fit {
            let tied = call.args.is_empty()
                && context.class == Some(owner)
                && !context.behind_return
                && self.asked == 0
                && self.instances.element.is_none()
                && set.list.len() == 2
                && set.list.iter().all(|one| {
                    let sig = self.types.signature(one.signature);
                    sig.required == 0 && one.on_object == sig.params.is_empty() && !self.is_constrained(one)
                });
            return tied.then_some(Problem::Ambiguous { callee: Callee::Script(id), member: Symbol::NONE });
        }
        let object = Value::object(ty, Shape::This);
        let call = Call { object: Some(&object), ..call };
        let parts = Parts { names: [decl.name; 2], ..Parts::default() };
        matches!(self.choose(set, call), Choice::One { candidate, .. } if candidate.on_object)
            .then_some(Problem::Other { kind: &LACKS_OBJECT, parts })
    }

    fn lacks_object(&mut self, callee: ExprId) -> bool {
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return false };
        let context = self.context;
        let (part, qualifier) = match self.program.path(path) {
            &[part] => (part, None),
            &[class, part] if !path.global && class.args.is_none() && part.args.is_none() => {
                if context.this.is_some()
                    || context.class.is_none()
                    || context.arguments.is_some()
                    || self.program.extent != Extent::Whole
                {
                    return false;
                }
                (part, Some(class))
            }
            _ => return false,
        };
        let is_static = |id: DeclId| self.program.decl(id).flags.has(Flags::STATIC);
        if context.lambda.is_some() || context.this.is_none() && !context.function.is_some_and(is_static) {
            return false;
        }
        let methods = self.method_names.get_or_init(|| {
            let in_class = |decl: &Decl| self.program.scope_of(decl.scope).kind == ScopeKind::Class;
            let methods = self.program.decls.iter().filter(|decl| decl.kind == DeclKind::Function && in_class(decl));
            methods.map(|decl| decl.name).collect()
        });
        if !methods.contains(&part.name) {
            return false;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        let mut owner = None;
        for &id in &list {
            let decl = self.program.decl(id);
            let scope = self.program.scope_of(decl.scope);
            let words = [Flags::STATIC, Flags::VIRTUAL, Flags::OVERRIDE, Flags::FRIEND];
            let is_plain = decl.kind == DeclKind::Function
                && decl.live == Live::Always
                && decl.templates.is_empty()
                && !words.iter().any(|&word| decl.flags.has(word))
                && !decl.ty.is_some_and(|ty| self.program.several.contains_key(&ty));
            if !is_plain || scope.kind != ScopeKind::Class || owner.is_some_and(|owner| scope.owner != Some(owner)) {
                return false;
            }
            owner = scope.owner;
        }
        let Some(owner) = owner.filter(|&owner| self.program.decl(owner).templates.is_empty()) else { return false };
        if let Some(class) = qualifier {
            let [id] = list[..] else { return false };
            let method = self.program.decl(id);
            let scope = self.program.scope_of(method.scope);
            let decl = self.program.decl(owner);
            if self.is_unused_default(class.at)
                || decl.name != class.name
                || decl.scope != Program::FILE
                || decl.arguments.is_some()
                || scope.unsure
                || scope.named(part.name).take(2).count() != 1
                || method.body.is_none()
            {
                return false;
            }
            if !self.program.bases_of(owner).is_empty() {
                let ty = self.class_type(owner);
                let Answer::Yes(bases) = self.bases(ty) else { return false };
                let [(base, _, false)] = bases[..] else { return false };
                if self.class_of(base).is_none()
                    || !matches!(self.lookup(base, part.name), super::bases::Lookup::Nothing)
                {
                    return false;
                }
            }
        }
        let owner = self.class_type(owner);
        if context.this.is_some_and(|this| !self.relation(this.without_const(), owner).is_no()) {
            return false;
        }
        let parts = Parts { names: [part.name; 2], ..Parts::default() };
        self.report(part.at, Problem::Other { kind: &LACKS_OBJECT, parts }, &[])
    }

    pub(super) fn certain_pack_call(&mut self, callee: ExprId, id: DeclId, call: Call) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return false };
        let decl = *self.program.decl(id);
        let qualified = path.global || self.program.path(path).len() > 1;
        !decl.flags.has(Flags::SPECIALIZED.with(Flags::VARIADIC).with(Flags::DELETED))
            && !self.program.scope_of(decl.scope).unsure
            && !self.has_library_function(decl.name)
            && (self.active_pack().is_some() || self.checked_caller(scope, self.start(callee)))
            && (qualified || call.args.iter().all(|arg| self.brings_no_functions(arg.ty)))
    }

    fn brings_no_functions(&self, ty: QTy) -> bool {
        match self.types.kind(ty.id) {
            TyKind::Number(_) | TyKind::Null | TyKind::Enum(Owner::Library(_)) | TyKind::Constant(_) => true,
            TyKind::Pointer(to) | TyKind::Array(to, _) => self.brings_no_functions(to),
            TyKind::Class(Owner::Library(_), args) => {
                self.types.args(args).iter().all(|&arg| self.brings_no_functions(arg))
            }
            _ => false,
        }
    }

    fn refused_array_constraint(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<QTy> {
        let ([one], [arg]) = (&set.list[..], call.args) else { return None };
        let id = one.decl?;
        let decl = *self.program.decl(id);
        if one.templates != 1
            || one.first != 0
            || !set.complete
            || call.object.is_some()
            || !call.explicit.is_empty()
            || arg.shape != Shape::Literal
            || !matches!(self.types.kind(arg.ty.id), TyKind::Array(..))
            || decl.templates.len() != 1
            || decl.scope != Program::FILE
            || decl.body.is_none()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::SPECIALIZED)
            || self.returns_several(id)
            || !self.checked_call(callee)
            || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            || self.program.scope_of(decl.scope).named(decl.name).count() != 1
            || self.program.may_find_by_argument(decl.name, None)
            || self.has_library_function(decl.name)
        {
            return None;
        }
        let template = self.program.decl(self.program.list(decl.templates).next()?);
        let [param] = self.types.signature(one.signature).params[..] else { return None };
        let (of, Some(Binding::Lvalue)) = self.types.referred(param) else { return None };
        if !of.constant
            || self.types.kind(of.id) != TyKind::Parameter(0)
            || template.kind != DeclKind::TypeParameter
            || template.constraint.is_none()
            || template.ty.is_some()
            || template.flags.has(Flags::PACK)
        {
            return None;
        }
        let array = arg.ty.without_const();
        let pointer = self.decayed_type(arg.ty);
        for ty in [array, pointer] {
            let given = self.types.arguments(&[ty]);
            if self.satisfied(one, given) != Some(false) {
                return None;
            }
        }
        Some(array)
    }

    pub(in crate::model) fn missing_type_input(&mut self, operand: ExprId) -> Option<(u32, Symbol)> {
        let count = self.reports.len();
        self.without_instances(|typer| typer.value(operand, Use::default()));
        let new = self.reports.split_off(count);
        new.into_iter().find_map(|report| match report.problem {
            Problem::Other { kind, parts } if *kind == UNKNOWN_FUNCTION && report.live == Live::Always => {
                let name = parts.names[0];
                (!self.program.may_find_by_argument(name, None)
                    && !self.library.is_known_somewhere(self.program.tokens.names.text(name)))
                .then_some((report.at, name))
            }
            _ => None,
        })
    }

    pub(in crate::model) fn missing_without_adl(&self, callee: ExprId, args: List) -> bool {
        self.is_open_name(callee)
            && self.checked_call(callee)
            && self.is_undeclared(callee)
            && self.program.found(callee, &self.library) == Found::Nothing
            && self.program.list::<ExprId>(args).all(|id| {
                self.values[id.0 as usize].is_some_and(|arg| !self.is_open(arg.ty) && self.brings_no_functions(arg.ty))
            })
    }

    fn is_format_pack(&self, name: Symbol) -> bool {
        self.program.tokens.names.text(name) == "make_format_args"
    }

    fn check_format_pack(&mut self, callee: ExprId, values: &[Value]) {
        let [arg] = values else { return };
        let Some(expr) = arg.expr else { return };
        let ExprKind::Literal(Literal::Number(_, Some(_))) = self.program.expr_kind(expr) else { return };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let [space, _] = self.program.path(path) else { return };
        if space.name == Symbol::STD
            && !self.context.behind_return
            && self.checked_call(callee)
            && matches!(
                self.program.find(&[space.name], path.global, scope, space.at, &self.library),
                Found::Library(LibraryName::Namespace(_))
            )
        {
            let to = self.types.reference(arg.ty, Binding::Lvalue);
            self.report(self.start(expr), Problem::BindTemporary { to }, &[]);
        }
    }

    pub(super) fn is_unlisted_call(&self, name: Symbol) -> bool {
        self.is_format_pack(name)
    }

    pub(super) fn is_undeclared(&self, callee: ExprId) -> bool {
        self.is_undeclared_beside(callee, false)
    }

    fn is_undeclared_beside(&self, callee: ExprId, arguments: bool) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return false };
        let [part] = self.program.path(path) else { return false };
        let find = |at: u32| self.program.find(&[part.name], path.global, scope, at, &self.library);
        let is_local = |decl: DeclId| {
            matches!(self.program.scope_of(self.program.decl(decl).scope).kind, ScopeKind::Block | ScopeKind::Function)
        };
        let text = self.program.tokens.names.text(part.name);
        let is_operator = text
            .strip_prefix("operator")
            .is_some_and(|sign| !sign.starts_with(|c: char| c.is_alphanumeric() || c == '_'));
        let known =
            is_operator || part.name.is_reserved() || !arguments && self.program.may_find_by_argument(part.name, None);
        !known
            && !self.is_unused_default(part.at)
            && find(part.at) == Found::Nothing
            && match find(u32::MAX) {
                Found::Nothing => true,
                Found::Decl(later) => is_local(later),
                _ => false,
            }
            && !text.starts_with("__")
    }

    pub(super) fn checked_call(&self, callee: ExprId) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return false };
        let parts = self.program.path(path);
        let ordinary = matches!(parts, [_]) || matches!(parts, [space, _] if space.name == Symbol::STD);
        ordinary
            && !path.global
            && parts.iter().all(|part| part.args.is_none())
            && self.checked_caller(scope, self.start(callee))
    }

    pub(super) fn checked_caller(&self, scope: ScopeId, at: u32) -> bool {
        self.program.unread.is_empty() && self.plain_caller(scope, at)
    }

    fn plain_caller(&self, scope: ScopeId, at: u32) -> bool {
        let Some(id) = self.context.function else { return false };
        let caller = self.program.decl(id);
        self.program.extent == Extent::Whole
            && self.program.tokens.names.find("main").is_some_and(|name| {
                self.program.scope_of(Program::FILE).named(name).any(|id| {
                    let entry = self.program.decl(id);
                    entry.kind == DeclKind::Function && entry.body.is_some() && entry.templates.is_empty()
                })
            })
            && self.context.live == Live::Always
            && self.context.arguments.is_none()
            && self.context.class.is_none()
            && self.context.lambda.is_none()
            && caller.kind == DeclKind::Function
            && caller.scope == Program::FILE
            && caller.live == Live::Always
            && caller.templates.is_empty()
            && caller.body.is_some()
            && !caller.flags.has(Flags::SPECIALIZED)
            && !self.is_unused_default(at)
            && !self.program.reaches(scope, |id| {
                let scope = self.program.scope_of(id);
                scope.unsure
                    || scope.named(Symbol::STD).next().is_some()
                    || scope.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            })
    }

    // The compiler reads default arguments only when a call needs them, and friends see names of their class.
    fn is_unused_default(&self, at: u32) -> bool {
        let Some(function) = self.context.lambda.or(self.context.function) else { return false };
        if self
            .instances
            .active_default
            .is_some_and(|(owner, span)| owner == function && (span.start..span.end).contains(&at))
        {
            return false;
        }
        let decl = self.program.decl(function);
        let first = self.program.list::<ExprId>(decl.inits).next().filter(|_| decl.kind == DeclKind::Constructor);
        let start =
            first.map(|init| self.start(init)).or(decl.body.map(|body| self.program.stmts[body.0 as usize].1.start));
        decl.flags.has(Flags::FRIEND) || start.is_some_and(|start| at < start)
    }

    fn lacks_fixed_arguments(&mut self, callee: ExprId, given: usize, at: u32, called: Value) -> bool {
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        let [function] = list[..] else { return false };
        let is_pack = |param: &DeclId| self.program.decl(*param).flags.has(Flags::PACK);
        let params: Vec<DeclId> = self.program.list(self.program.decl(function).params).collect();
        let Some(fixed) = params.iter().position(is_pack) else { return false };
        let has_default = params[..fixed].iter().any(|&param| self.program.decl(param).init != Start::None);
        if given >= fixed || has_default || self.program.may_find_by_argument(self.program.decl(function).name, None) {
            return false;
        }
        let callee = Callee::Script(function);
        let problem =
            Problem::Count { callee, member: Symbol::NONE, given: given as u16, least: fixed as u16, most: None };
        self.report(at, problem, &[Value::UNKNOWN, called])
    }

    // The compiler reports these inside of `std::sort`, `std::min` and `std::max`, which call it with two elements.
    fn has_wrong_comparison(&mut self, set: &Overloads, values: &[Value]) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let last = match (self.library.function_name(k), values) {
            ("std::max" | "std::min", &[one, _]) | ("std::clamp", &[one, _, _]) if self.is_script_class(one.ty) => {
                let same = values.iter().all(|value| value.ty.id == one.ty.id);
                if !same || !self.operator(Op::Less, &one, Some(&one)).is_no() {
                    return false;
                }
                let problem = Problem::Operand { op: Op::Less, left: one.ty, right: Some(one.ty) };
                return self.report(one.expr.map_or(0, |expr| self.start(expr)), problem, &[one, one]);
            }
            ("std::sort", &[first] | &[first, _]) if self.sorted_element(&first, values.len()).is_some() => {
                let Some(element) = self.sorted_element(&first, values.len()) else { return false };
                let value = Value { expr: first.expr, ..element };
                return self.is_script_class(element.ty) && self.has_wrong_operand(Op::Less, element, &value);
            }
            ("std::find", &[first, _, value]) => {
                return self.element_of(&first).is_some_and(|one| self.has_wrong_operand(Op::Equal, one, &value));
            }
            ("std::binary_search", &[first, _, value]) => {
                let element = self.element_of(&first).filter(|one| one.ty.without_const() == value.ty.without_const());
                return element.is_some_and(|one| self.has_wrong_operand(Op::Less, one, &value));
            }
            ("std::accumulate", &[first, _, value]) => {
                return self.element_of(&first).is_some_and(|one| self.has_wrong_operand(Op::Plus, one, &value));
            }
            ("std::fill", &[first, _, value]) => {
                let plain = value.shape == Shape::Literal
                    && (self.number_of(value.ty).is_some()
                        || matches!(self.types.kind(value.ty.id), TyKind::Array(..)));
                let element = self.element_of(&first).filter(|one| plain && self.is_script_class(one.ty));
                let (Some(element), Some(expr)) = (element, value.expr) else { return false };
                return self
                    .assignment_problem(element.ty, &value, expr)
                    .is_some_and(|problem| self.report(self.start(expr), problem, &[value]));
            }
            ("std::sort" | "std::min" | "std::max" | "std::find_if" | "std::count_if", [_, _, last]) => *last,
            ("std::sort", [range, last]) if self.is_vector(range.ty) => *last,
            _ => return false,
        };
        let is_condition = self.library.function_name(k).ends_with("_if");
        let (wanted, kind) = if is_condition { (1, &CONDITION) } else { (2, &COMPARISON) };
        let at = last.expr.map_or(0, |expr| self.start(expr));
        match self.callable(&last) {
            Answer::No => self.report(at, Problem::NotCallable { ty: last.ty, name: Symbol::NONE }, &[last]),
            Answer::Yes(own) if own.complete => {
                let [one] = own.list[..] else { return false };
                let signature = Rc::clone(self.types.signature(one.signature));
                let count = signature.params.len();
                if one.templates > 0 {
                    return false;
                }
                if signature.required <= wanted && (count >= usize::from(wanted) || signature.variadic) {
                    if !is_condition && count == 2 && signature.result.id == QTy::VOID.id {
                        return self.report(at, Problem::VoidValue, &[last]);
                    }
                    return self.has_wrong_element_type(&values[0], &signature.params, is_condition, &last);
                }
                let parts = Parts { numbers: [count as i64, 0], ..Parts::default() };
                self.report(at, Problem::Other { kind, parts }, &[last])
            }
            _ => false,
        }
    }

    fn vector_algorithm(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        choice: &Choice,
    ) -> Option<(u32, Problem)> {
        let Choice::One { candidate, result } = *choice else { return None };
        let lib @ LibraryName::Function(k) = candidate.library? else { return None };
        let [first, last, rest @ ..] = call.args else { return None };
        let predicate = match (self.library.function_name(k), rest) {
            ("std::any_of" | "std::all_of", []) => true,
            ("std::accumulate", [_]) => false,
            _ => return None,
        };
        let p = &self.program;
        let ExprKind::Name { scope, path } = p.expr_kind(callee) else { return None };
        let &[space, part] = p.path(path) else { return None };
        let sig = self.types.signature(candidate.signature);
        let mut choices = set.list.iter().filter(|one| {
            let sig = self.types.signature(one.signature);
            usize::from(sig.required) <= call.args.len() && (sig.variadic || sig.params.len() >= call.args.len())
        });
        if first.ty != last.ty
            || !call.explicit.is_empty()
            || candidate.templates != 0
            || candidate.decl.is_some()
            || sig.variadic
            || usize::from(sig.required) != call.args.len()
            || choices.next()?.templates != 2
            || choices.next().is_some()
            || !set.complete
            || !set.list.iter().all(|one| one.library == Some(lib))
            || call.object.is_some()
            || self.asked != 0
            || !p.stuck.is_empty()
            || space.name != Symbol::STD
            || !self.checked_call(callee)
            || p.found(callee, &self.library) != Found::Library(lib)
        {
            return None;
        }
        match self.forwarding_statement(expr, scope)? {
            StmtKind::Expr(statement) if statement == expr => {}
            StmtKind::Local(locals) if locals.len() == 1 => {
                let local = p.decl(p.list(locals).next()?);
                if local.init != Start::Value(expr) || p.node(local.ty?) != TypeNode::Auto {
                    return None;
                }
            }
            _ => return None,
        }
        let source = |value: &Value, method| {
            let ExprKind::Call { callee, args } = p.expr_kind(value.expr?) else { return None };
            let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
            let [part] = p.path(path) else { return None };
            let Found::Decl(id) = p.found(base, &self.library) else { return None };
            let ty = self.values[base.0 as usize]?.ty;
            (part.name == method && args.is_empty() && part.args.is_none() && self.is_vector(ty)).then_some((id, ty))
        };
        let (id, vector) = source(first, Symbol::BEGIN)?;
        let TyKind::Class(_, args) = self.types.kind(vector.id) else { return None };
        let [item] = self.types.args(args)[..] else { return None };
        let iterator = if vector.constant { "std::vector_const_iterator" } else { "std::vector_iterator" };
        if source(last, Symbol::END)? != (id, vector)
            || !self.is_of(first.ty, iterator)
            || !matches!(self.types.kind(first.ty.id), TyKind::Class(_, parts) if parts == args)
            || item.constant
            || self.is_open(item)
        {
            return None;
        }
        if predicate {
            let [range, test] = sig.params[..] else { return None };
            if set.list.len() != 1
                || result != QTy::BOOL
                || self.types.referred(range) != (first.ty.with_const(true), Some(Binding::Lvalue))
                || test != last.ty
                || vector.constant
                || self.number_of(item).is_none()
                || item.id == QTy::BOOL.id
                || !self.range_element(first).is_no()
            {
                return None;
            }
            let parts = Parts { names: [part.name; 2], types: [Some(first.ty), None], ..Parts::default() };
            return Some((part.at, Problem::Other { kind: &UNSATISFIED, parts }));
        }
        let [initial] = rest else { return None };
        let value = initial.expr?;
        if sig.params[..] != [first.ty, last.ty, initial.ty]
            || result != initial.ty
            || !vector.constant
            || initial.ty != QTy::INT32
            || !self.is_zero_literal(initial)
            || self.forwarding_record(item).is_none()
            || !self.has_no_bases_or_conversions(item)
            || !self.free_operator_decls(Symbol::operator(Op::Plus)).is_empty()
            || self.has_far_operator(Op::Plus, [Some(result), Some(item)])
        {
            return None;
        }
        let left = Value::object(result, Shape::Name);
        let right = Value::object(item.with_const(true), Shape::Pointee);
        let problem = Problem::Operand { op: Op::Plus, left: result, right: Some(right.ty) };
        self.operator(Op::Plus, &left, Some(&right)).is_no().then_some((self.start(value), problem))
    }

    fn scoped_range_operand(&mut self, callee: ExprId, set: &Overloads, values: &[Value]) -> bool {
        let [first, last, value] = values else { return false };
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let op = match self.library.function_name(k) {
            "std::find" => Op::Equal,
            "std::accumulate" => Op::Plus,
            _ => return false,
        };
        let Some(element) = self.element_of(first) else { return false };
        let TyKind::Enum(owner @ Owner::Script(_)) = self.types.kind(element.ty.id) else { return false };
        if first.ty != last.ty
            || self.is_scoped(owner) != Some(true)
            || value.shape != Shape::Literal
            || self.number_of(value.ty) != Some(Number::Int32)
            || !set.complete
            || set.list.iter().any(|one| one.library != Some(LibraryName::Function(k)))
            || !self.checked_call(callee)
            || self.is_open_name(callee)
            || !self.free_operator_decls(Symbol::operator(op)).is_empty()
            || self.has_far_operator(op, [Some(element.ty), Some(value.ty)])
        {
            return false;
        }
        self.has_wrong_operand(op, Value::object(element.ty, Shape::Index), value)
    }

    fn refuses_range_operation(&mut self, callee: ExprId, set: &Overloads, values: &[Value], at: u32) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let name = self.library.function_name(k);
        if !matches!(name, "std::sort" | "std::reverse" | "std::fill" | "std::accumulate")
            || !self.checked_call(callee)
            || self.is_open_name(callee)
            || !set.complete
            || set.list.iter().any(|one| one.library != Some(LibraryName::Function(k)))
        {
            return false;
        }
        let Some(first) = values.first() else { return false };
        let TyKind::Class(Owner::Library(class), args) = self.types.kind(first.ty.id) else { return false };
        let kind = self.library.type_name(class);
        if self.is_open(first.ty) || !self.brings_no_functions(first.ty) {
            return false;
        }
        if name == "std::sort" && values.len() == 1 {
            return matches!(kind, "std::list" | "std::set" | "std::unordered_set")
                && self.library.is_answered(class, "index")
                && self.report(at, Problem::NoSubscript { base: first.ty }, values);
        }
        let [first, last, extra @ ..] = values else { return false };
        if first.ty.id != last.ty.id || !kind.ends_with("_iterator") {
            return false;
        }
        let map = matches!(
            kind,
            "std::map_iterator"
                | "std::map_const_iterator"
                | "std::unordered_map_iterator"
                | "std::unordered_map_const_iterator"
        );
        let (op, right) = match (name, extra) {
            ("std::sort", [] | [_]) if self.library.refuses(class, "-:s") => (Op::Minus, Some(first)),
            ("std::reverse", []) if self.library.refuses(class, "--:1") => (Op::Decrement, None),
            ("std::fill", [value]) if kind == "std::vector_iterator" && value.shape == Shape::Literal => {
                let (Some(element), Some(expr)) = (self.element_of(first), value.expr) else { return false };
                return self.number_of(element.ty).is_some()
                    && matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
                    && self
                        .assignment_problem(element.ty, value, expr)
                        .is_some_and(|problem| self.report(self.start(expr), problem, &[*value]));
            }
            ("std::reverse", []) | ("std::fill", [_]) => {
                let constant = matches!(kind, "std::set_iterator" | "std::unordered_set_iterator")
                    || kind == "std::list_const_iterator"
                    || map && name == "std::fill" && kind.ends_with("_const_iterator");
                if !constant && !map {
                    return false;
                }
                let Some(name) = self.program.tokens.names.find(name.trim_start_matches("std::")) else { return false };
                let parts = Parts { types: [Some(first.ty), None], names: [name; 2], ..Parts::default() };
                let kind = if constant { &CONSTANT_RANGE } else { &CONSTANT_KEY };
                return self.report(at, Problem::Other { kind, parts }, &[]);
            }
            ("std::accumulate", [initial]) if map && self.number_of(initial.ty) == Some(Number::Int32) => {
                let Some(LibraryName::Type(pair)) = self.library.find("std::pair") else { return false };
                let &[key, value] = &self.types.args(args)[..] else { return false };
                if !self.free_operator_decls(Symbol::operator(Op::Plus)).is_empty() {
                    return false;
                }
                let ty = self.types.class(Owner::Library(pair), &[key.with_const(true), value]).plain();
                return self.has_wrong_operand(Op::Plus, Value::object(ty, Shape::Computed), initial);
            }
            _ => return false,
        };
        if !self.free_operator_decls(Symbol::operator(op)).is_empty() || !self.operator(op, last, right).is_no() {
            return false;
        }
        let problem = Problem::Operand { op, left: last.ty, right: right.map(|one| one.ty) };
        self.report(at, problem, &values[..2])
    }

    /// `std::sort(v.begin(), v.end())` for a constant `v`
    fn writes_constant_range(&mut self, set: &Overloads, values: &[Value], at: u32) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let written = match self.library.function_name(k) {
            "std::sort" | "std::reverse" | "std::fill" => values.first(),
            "std::copy" => values.get(2),
            _ => None,
        };
        let is_constant = |value: &Value| {
            self.is_of(value.ty, "std::vector_const_iterator") || self.is_of(value.ty, "std::deque_const_iterator")
        };
        let Some(ty) = written.filter(|value| values.len() > 1 && is_constant(value)).map(|value| value.ty) else {
            return false;
        };
        let Some(name) = self.program.tokens.names.find(self.library.function_name(k).trim_start_matches("std::"))
        else {
            return false;
        };
        let parts = Parts { types: [Some(ty), None], names: [name; 2], ..Parts::default() };
        self.report(at, Problem::Other { kind: &CONSTANT_RANGE, parts }, &[])
    }

    fn algorithm_callback(&mut self, expr: ExprId, callee: ExprId, one: &Candidate, args: &[Value]) {
        let Some(LibraryName::Function(k)) = one.library else { return };
        let name = self.library.function_name(k);
        let (first, last, callback) = match (name, args) {
            ("std::sort" | "std::count_if", [first, last, callback]) => (first, last, callback),
            ("std::accumulate", [first, last, initial, callback])
                if initial.ty == QTy::INT32 && initial.expr.is_some_and(|id| self.integer_literal(id)) =>
            {
                (first, last, callback)
            }
            _ => return,
        };
        let (TyKind::Closure(id), Some(arg)) = (self.types.kind(callback.ty.id), callback.expr) else { return };
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let signature = self.types.signature(one.signature);
        if one.templates != 0
            || signature.variadic
            || signature.required as usize != args.len()
            || !signature.params.iter().copied().eq(args.iter().map(|arg| arg.ty))
            || first.ty != last.ty
            || self.program.decl(id).scope != scope
            || self.asked != 0
            || self.instances.element.is_some()
            || !self.program.stuck.is_empty()
            || !self.checked_call(callee)
            || self.program.path(path).len() != 2
            || self.program.found(callee, &self.library) != Found::Library(LibraryName::Function(k))
        {
            return;
        }
        match self.forwarding_statement(expr, scope) {
            Some(StmtKind::Expr(call)) if call == expr => {}
            Some(StmtKind::Local(locals)) if locals.len() == 1 => {
                let Some(local) = self.program.list(locals).next() else { return };
                let decl = self.program.decl(local);
                if decl.init != Start::Value(expr) || decl.live != Live::Always || decl.flags.has(Flags::STATIC) {
                    return;
                }
            }
            _ => return,
        }
        let Some(item) = self.element_of(first) else { return };
        if name == "std::sort"
            && self.context.in_body_prefix
            && !self.instances.querying
            && (item.ty == QTy::INT32 || self.is_of(item.ty, "std::string"))
            && self.vector_range(first, last).is_some()
        {
            if let Some(at) = self.sorted_input(id, arg, item.ty == QTy::INT32) {
                self.sort_sites.insert(at, self.start(expr));
            }
        }
        if item.ty != QTy::INT32 || self.program.expr_kind(arg) != ExprKind::Lambda(id) {
            return;
        }
        if let Some(value) = self.algorithm_operand(id, name) {
            if self.checked_call(value) && self.is_undeclared(value) {
                self.value(value, Use::default());
            }
        }
    }

    /// The first argument of `std::format` has to be a text.
    fn element_of(&self, iterator: &Value) -> Option<Value> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(iterator.ty.id) else { return None };
        let element = *self.types.args(args).first()?;
        (self.library.type_name(k) == "std::vector_iterator" && !self.is_open(element))
            .then(|| Value::object(element, Shape::Computed))
    }

    fn sorted_element(&self, first: &Value, given: usize) -> Option<Value> {
        let (name, args) = match self.types.kind(first.ty.id) {
            TyKind::Class(Owner::Library(k), args) => (self.library.type_name(k), args),
            TyKind::Array(of, _) | TyKind::Pointer(of) if given == 2 && !self.is_open(of) => {
                return Some(Value::object(of, Shape::Computed));
            }
            _ => return None,
        };
        let holds = match given {
            1 => name == "std::vector",
            _ => matches!(name, "std::vector_iterator" | "std::deque_iterator"),
        };
        let element = self.types.args(args).first().copied().filter(|&one| holds && !self.is_open(one))?;
        Some(Value::object(element, Shape::Computed))
    }

    /// `std::sort` and `std::find` compare `element < value` and `element == value`, `std::accumulate` adds `value + element`.
    fn has_wrong_operand(&mut self, op: Op, element: Value, value: &Value) -> bool {
        let (left, right) = if op == Op::Plus { (*value, element) } else { (element, *value) };
        let has_operator = self.operators(op, left.ty, Some(right.ty)).list.iter().any(|one| one.decl.is_some());
        let own = |one: &Value| match self.types.kind(one.ty.id) {
            TyKind::Class(..) => true,
            TyKind::Enum(owner) => self.is_scoped(owner) == Some(true),
            _ => false,
        };
        let number = |one: &Value| self.number_of(one.ty).is_some();
        // `std::find(all.begin(), all.end(), 1)` compiles for a class without `==`.
        let is_class = matches!(self.types.kind(left.ty.id), TyKind::Class(..));
        if !(own(&left) && (own(&right) || number(&right) && (op == Op::Plus || !is_class || has_operator))
            || number(&left) && own(&right))
        {
            return false;
        }
        let from_number = number(&left);
        let result = self.operator(op, &left, Some(&right));
        let at = value.expr.map_or(0, |expr| self.start(expr));
        match result {
            Answer::Yes(sum) if op == Op::Plus && from_number && self.is_of(sum, "std::string") => {
                let problem = Problem::Convert { how: Init::Assign, from: sum, to: left.ty };
                return self.report(at, problem, &[left, right]);
            }
            Answer::No => {}
            _ => return false,
        }
        let problem = Problem::Operand { op, left: left.ty, right: Some(right.ty) };
        self.report(value.expr.map_or(0, |expr| self.start(expr)), problem, &[left, right])
    }

    fn has_wrong_element_type(&mut self, iterator: &Value, params: &[QTy], condition: bool, last: &Value) -> bool {
        let Some(element) = self.element_of(iterator) else { return false };
        for &param in &params[..if condition { 1 } else { 2 }.min(params.len())] {
            let classes = [element.ty, self.types.referred(param).0]
                .map(|ty| matches!(self.types.kind(ty.id), TyKind::Class(..)));
            if classes.contains(&true) && self.convert(&element, param, Init::Argument).is_no() {
                let problem = Problem::Convert { how: Init::Argument, from: element.ty, to: param };
                return self.report(last.expr.map_or(0, |expr| self.start(expr)), problem, &[element]);
            }
        }
        false
    }

    fn check_format_operand(&mut self, callee: ExprId, set: &Overloads, values: &[Value], by_argument: bool) {
        let [first, value] = values else { return };
        let Some(function @ LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return };
        let (Some(text), Some(expr)) = (first.expr, value.expr) else { return };
        if self.library.function_name(k) != "std::format"
            || self.instances.querying
            || self.context.behind_return
            || !self.checked_call(callee)
            || !set.list.iter().all(|one| one.library == Some(function))
            || !by_argument && self.program.found(callee, &self.library) != Found::Library(function)
            || !self.unprintable_local(text, value, expr, by_argument)
        {
            return;
        }
        let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
        self.report(self.start(expr), Problem::Other { kind: &NO_FORMAT, parts }, &[*value]);
    }

    fn has_wrong_text(&mut self, set: &Overloads, values: &[Value]) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let Some(first) = values.first().filter(|_| self.library.function_name(k) == "std::format") else {
            return false;
        };
        let asked = match self.types.kind(first.ty.id) {
            TyKind::Class(Owner::Script(_), _) | TyKind::Enum(_) | TyKind::Null => true,
            TyKind::Pointer(to) => {
                matches!(self.types.kind(to.id), TyKind::Number(number) if !matches!(number, Number::Char | Number::Wchar))
            }
            TyKind::Functions(_) => true,
            TyKind::Array(of, _) => self.types.kind(of.id) == TyKind::Number(Number::Wchar),
            _ => ["std::vector", "std::wstring", "vec2"].iter().any(|name| self.is_of(first.ty, name)),
        };
        for value in &values[1..] {
            let object =
                !self.is_open(value.ty) && ["std::pair", "std::optional"].iter().any(|name| self.is_of(value.ty, name));
            if object && self.has_own_text(value.ty) {
                continue;
            }
            if object || matches!(self.types.kind(value.ty.id), TyKind::Functions(_)) {
                let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
                let at = value.expr.map_or(0, |expr| self.start(expr));
                return self.report(at, Problem::Other { kind: &NO_FORMAT, parts }, &[*value]);
            }
        }
        let to = self.library.read("std::string_view", &mut self.types);
        let other = matches!(self.types.kind(first.ty.id), TyKind::Null | TyKind::Functions(_) | TyKind::Array(..));
        if !asked || !other && !self.convert(first, to, Init::Argument).is_no() {
            return false;
        }
        let name = self.program.tokens.names.find("format").unwrap_or(Symbol::NONE);
        let callee = Callee::Library(LibraryName::Function(k));
        let problem = Problem::Argument { callee, member: name, index: 0, param: Symbol::NONE, from: first.ty, to };
        self.report(first.expr.map_or(0, |expr| self.start(expr)), problem, &[*first])
    }

    fn has_own_text(&mut self, ty: QTy) -> bool {
        if self.program.scope_of(Program::FILE).unsure {
            return true;
        }
        let names = &self.program.tokens.names;
        if names.find("formatter").is_some_and(|name| self.program.decls.iter().any(|decl| decl.name == name)) {
            return true;
        }
        let Some(name) = names.find("to_string") else { return false };
        // Not even its own `to_string` helps a `std::optional<std::string>`.
        if let TyKind::Class(_, args) = self.types.kind(ty.id) {
            let first = self.types.args(args).first().copied();
            if self.is_of(ty, "std::optional") && first.is_some_and(|of| self.is_of(of, "std::string")) {
                return false;
            }
        }
        let is_used = self.program.decls.iter().any(|decl| decl.kind == DeclKind::Using && decl.name == name);
        let mut around = Vec::new();
        let mut next = self.context.function.map(|function| self.program.decl(function).scope);
        while let Some(scope) = next {
            around.push(scope);
            next = self.program.scope_of(scope).parent;
        }
        let is_visible = |id: &DeclId| {
            let decl = self.program.decl(*id);
            let scope = self.program.scope_of(decl.scope);
            let placed = scope.kind == ScopeKind::File
                || scope.kind == ScopeKind::Namespace
                    && (is_used || !scope.opened_by.is_empty() || around.contains(&decl.scope));
            decl.name == name
                && decl.kind == DeclKind::Function
                && decl.templates.is_empty()
                && !decl.flags.has(Flags::FRIEND)
                && placed
        };
        let list: Vec<DeclId> = (0..self.program.decls.len() as u32).map(DeclId).filter(is_visible).collect();
        list.into_iter().any(|id| {
            let Answer::Yes(signature) = self.signature(id) else { return true };
            let Some(&param) = self.types.signature(signature).params.first() else { return false };
            let (target, binding) = self.types.referred(param);
            self.is_open(target) || target.id == ty.id && (binding != Some(Binding::Lvalue) || target.constant)
        })
    }

    /// `std::optional<std::string>.value_or(x)` takes any `x` that converts to `const char*`, other methods do not.
    fn takes_converted(&mut self, name: Symbol, from: &Value, to: QTy) -> bool {
        let of_library = matches!(self.types.kind(self.types.referred(to).0.id), TyKind::Class(Owner::Library(_), _));
        let of_script = matches!(self.types.kind(from.ty.id), TyKind::Class(Owner::Script(_), _));
        self.program.tokens.names.text(name) == "value_or"
            && of_library
            && of_script
            && !matches!(self.converted_operand(from), Converted::Nothing)
    }

    fn reset_with_null(&mut self, callee: ExprId, set: &Overloads, object: QTy) -> Option<Problem> {
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(object.id) else { return None };
        if part.args.is_some()
            || self.program.tokens.names.text(part.name) != "reset"
            || self.library.type_name(k) != "std::shared_ptr"
            || !self.in_plain_function()
            || object.constant
            || !set.list.iter().all(|one| one.library == Some(LibraryName::Type(k)))
        {
            return None;
        }
        let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
        let declared = self.declared(id);
        let parameter = self.program.decl(id).kind == DeclKind::Parameter
            && self.types.referred(declared) == (object, Some(Binding::Lvalue))
            && self.types.args(args)[..] == [QTy::INT64];
        if !parameter && !(self.is_local_name(base) && declared == object && self.owned_class(object).is_some()) {
            return None;
        }
        Some(Problem::NoOverload { callee: Callee::Library(LibraryName::Type(k)), member: part.name, given: 1 })
    }

    fn constant_shared_this(&mut self, inner: ExprId, result: QTy, of: QTy) -> Option<QTy> {
        let ExprKind::Member { base, path, arrow: true } = self.program.expr_kind(inner) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let TyKind::Class(owner, _) = self.types.kind(result.id) else { return None };
        if part.args.is_some()
            || !matches!(self.program.expr_kind(base), ExprKind::This)
            || self.program.tokens.names.text(part.name) != "shared_from_this"
            || !self.is_of(result, "std::shared_ptr")
            || self.owned_class(result) != Some(of)
            || self.context.this != Some(of.with_const(true))
        {
            return None;
        }
        let TyKind::Functions(set) = self.types.kind(self.values[inner.0 as usize]?.ty.id) else { return None };
        let [method] = self.types.set(set).list[..] else { return None };
        let LibraryName::Type(k) = method.library? else { return None };
        if self.library.type_name(k) != "std::enable_shared_from_this" {
            return None;
        }
        Some(self.types.class(owner, &[of.with_const(true)]).plain())
    }

    fn owner_argument(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<Problem> {
        let [arg] = call.args else { return None };
        let expr = arg.expr?;
        if set.list.is_empty()
            || !set.complete
            || !call.explicit.is_empty()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Literal(Literal::Null) => return self.reset_with_null(callee, set, call.object?.ty),
            ExprKind::New { .. } | ExprKind::Call { .. } => {}
            _ => return None,
        }
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let decl = self.program.decl(id);
        let sig = self.types.signature(one.signature);
        let [to] = sig.params[..] else { return None };
        if one.templates != 0 || sig.variadic || decl.kind != DeclKind::Function || decl.body.is_none() {
            return None;
        }
        let of = self.owned_class(to)?;
        let param = self.program.decl(self.program.list::<DeclId>(decl.params).next()?).name;
        let from = match self.program.expr_kind(expr) {
            ExprKind::New { args: Some(args), size: None, braces: false, .. }
                if args.is_empty()
                    && one.on_object
                    && self.is_script_class(call.object?.ty)
                    && self.in_plain_function()
                    && !call.object?.ty.constant
                    && !self.is_open(call.object?.ty)
                    && matches!(self.program.expr_kind(callee), ExprKind::Member { base, path, arrow: false } if self.is_local_name(base)
                        && matches!(self.program.path(path), [part] if part.args.is_none()))
                    && matches!(self.types.kind(arg.ty.id), TyKind::Pointer(made) if made == of)
                    && !self.is_of(to, "std::weak_ptr") =>
            {
                arg.ty
            }
            ExprKind::Call { callee: inner, args }
                if args.is_empty()
                    && self.is_of(to, "std::weak_ptr")
                    && decl.scope == Program::FILE
                    && matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id]) =>
            {
                self.constant_shared_this(inner, arg.ty, of)?
            }
            _ => return None,
        };
        Some(Problem::Argument { callee: Callee::Script(id), member: Symbol::NONE, index: 0, param, from, to })
    }

    fn keyless(&mut self, called: Call, name: Symbol) -> Option<Problem> {
        let (object, first) = (called.object?.ty, called.args.first()?);
        let key = self.key_of(object)?;
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.id) else { return None };
        let name = self.program.tokens.names.text(name);
        let listed = matches!(self.types.kind(first.ty.id), TyKind::Braces(_));
        let asked = match self.library.type_name(k) {
            "std::set" => matches!(name, "insert" | "find" | "count" | "contains" | "erase"),
            "std::map" if listed => name == "insert",
            "std::map" => matches!(name, "emplace" | "find" | "count" | "contains" | "erase" | "at"),
            "std::unordered_map" => name == if listed { "insert" } else { "find" },
            _ => name == "insert",
        };
        if asked && (listed || first.ty.id == key.id) {
            self.unusable_key(object)
        } else {
            None
        }
    }

    fn typeless_argument(&self, set: &Overloads, call: Call) -> Option<(u32, Symbol)> {
        if self.typeless.is_empty() && self.const_results.is_empty() || !call.explicit.is_empty() {
            return None;
        }
        let named = |value: &Value, fits: fn(Several) -> bool| {
            let (name, _) = self.typeless_name(value, fits)?;
            Some((self.start(value.expr?), name))
        };
        let first = set.list.first()?;
        if let Some(LibraryName::Function(k)) = first.library {
            return match self.library.function_name(k) {
                "std::format" => call.args.iter().skip(1).find_map(|value| {
                    if let Some(found) = named(value, |_| true) {
                        return Some(found);
                    }
                    let expr = value.expr.filter(|_| !self.const_results.is_empty())?;
                    let ExprKind::Name { .. } = self.program.expr_kind(expr) else { return None };
                    let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                    self.const_results.contains(&id).then(|| (self.start(expr), self.program.decl(id).name))
                }),
                "std::max" | "std::min" => {
                    let all =
                        call.args.iter().all(|value| named(value, |several| several != Several::Copied).is_some());
                    call.args.first().filter(|_| all).and_then(|value| named(value, |_| true))
                }
                _ => None,
            };
        }
        let params = &self.types.signature(first.signature).params;
        let deduced = matches!(params[..], [param] if matches!(self.types.kind(param.id), TyKind::Parameter(_)));
        match call.args {
            [value] if set.list.len() == 1 && first.templates == 1 && deduced => {
                named(value, |several| several != Several::Copied)
            }
            _ => None,
        }
    }

    fn unfit_element(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        called: Call,
        name: Symbol,
        at: u32,
        has_expansion: bool,
    ) -> Option<(Problem, Value)> {
        let made = self.made_in_place(set, called, name)?;
        let unique = matches!(set.list.first()?.library, Some(LibraryName::Function(k))
            if self.library.function_name(k) == "std::make_unique" && called.explicit.len() == 1);
        let appends = called.explicit.is_empty() && called.object.is_some_and(|o| self.is_vector(o.ty));
        if (unique || appends) && matches!(set.list[..], [one] if one.library.is_some()) {
            let target = match self.program.expr_kind(callee) {
                ExprKind::Member { base, .. } => base,
                _ => callee,
            };
            if matches!(self.program.expr_kind(target), ExprKind::Name { scope, .. } if self.checked_caller(scope, at))
            {
                if let [one] = called.args {
                    if unique && self.is_script_class(made) && self.plain_operator_body() {
                        if let Some((yes, no, _)) = one.expr.and_then(|expr| self.sibling_arms(expr)) {
                            return Some((Problem::Arms { yes, no }, *one));
                        }
                    }
                }
                if let Some(problem) = self.forwarded_literal(made, called.args, unique) {
                    return Some((problem, called.args[0]));
                }
            }
        }
        if let Some(problem) = self.unfit_arguments(made, called.args, has_expansion) {
            let one = called.args.first().copied().unwrap_or(Value::UNKNOWN);
            return Some((problem, one));
        }
        if let [source] = set.list[..] {
            let sig = self.types.signature(source.signature);
            if source.library.is_some()
                && sig.variadic
                && sig.params.is_empty()
                && called.explicit.len() == usize::from(called.object.is_none())
                && !self.is_unused_default(at)
            {
                if let Some(problem) = self.unfit_forwarded(made, called, has_expansion) {
                    return Some((problem, *called.args.first()?));
                }
            }
        }
        let (first, one) = match *called.args {
            [one] => (None, one),
            [first, one] => (Some(first), one),
            _ => return None,
        };
        self.unfit_for(made, first.as_ref(), &one, at).map(|problem| (problem, one))
    }

    fn forwarding_statement(&self, expr: ExprId, scope: ScopeId) -> Option<StmtKind> {
        let p = &self.program;
        let at = self.start(expr);
        let caller = p.decl(self.context.function?);
        if self.context.behind_return
            || self.context.after_exit
            || caller.constraint.is_some()
            || caller.flags.has(Flags::FRIEND)
            || !self.checked_caller(scope, at)
        {
            return None;
        }
        self.direct_statement(caller.body?, at)
    }

    fn forwarding_record(&self, ty: QTy) -> Option<ScopeId> {
        let (class, args) = self.class_of(ty)?;
        let decl = self.program.decl(class);
        let scope = decl.inner?;
        (args.is_empty()
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && decl.scope == Program::FILE
            && !self.program.scope_of(scope).unsure
            && self.program.bases_of(class).is_empty())
        .then_some(scope)
    }

    fn shared_text_argument(&self, callee: ExprId, call: Call, count: usize) -> bool {
        let ([arg], Some([report])) = (call.args, self.reports.get(count..)) else { return false };
        call.object.is_none()
            && arg.shape == Shape::Call
            && arg.expr.is_some_and(|expr| self.start(expr) == report.at)
            && matches!(report.problem, Problem::Other { kind, .. } if *kind == SHARED_TEXT || *kind == SHARED_ARRAY)
            && self.checked_call(callee)
    }

    fn eager_text_use(&self, outer: ExprId, expr: ExprId) -> bool {
        let p = &self.program;
        if !p.stuck.is_empty() {
            return false;
        }
        match p.expr_kind(outer) {
            ExprKind::Assign { op: Op::Assign, value, .. } => value == expr,
            ExprKind::Call { callee, args } if args.len() == 1 && p.list::<ExprId>(args).next() == Some(expr) => {
                match p.expr_kind(callee) {
                    ExprKind::Name { .. } => {
                        self.checked_call(callee)
                            && matches!(p.found(callee, &self.library), Found::Functions(ids) if ids.len() == 1)
                    }
                    ExprKind::Member { base, arrow: false, .. } => matches!(p.expr_kind(base), ExprKind::Name { .. }),
                    _ => false,
                }
            }
            ExprKind::Call { callee, args } if args.is_empty() => {
                let ExprKind::Member { base, .. } = p.expr_kind(callee) else { return false };
                matches!(p.expr_kind(base), ExprKind::Member { base, arrow: true, .. } if base == expr)
            }
            _ => false,
        }
    }

    fn undeduced_in_place(
        &mut self,
        expr: ExprId,
        callee: ExprId,
        set: &Overloads,
        call: Call,
        name: Symbol,
        choice: &Choice,
    ) -> Option<(u32, Problem)> {
        let p = &self.program;
        let [one] = set.list[..] else { return None };
        let sig = self.types.signature(one.signature);
        if !sig.variadic || !sig.params.is_empty() || self.context.after_exit {
            return None;
        }
        let made = self.made_in_place(set, call, name)?;
        let single = match call.args {
            [arg] => Some((arg, arg.expr?)),
            _ => None,
        };
        let list_or_member = single.is_some_and(|(_, value)| {
            matches!(p.expr_kind(value), ExprKind::Braces { .. } | ExprKind::Member { arrow: false, .. })
        });
        let shared_text = matches!(one.library, Some(LibraryName::Function(k)) if self.library.function_name(k) == "std::make_shared")
            && call.args.len() <= 2
            && call.args.iter().any(|arg| {
                matches!(arg.shape, Shape::Literal | Shape::Name)
                    && matches!(self.types.kind(arg.ty.id), TyKind::Array(..))
            })
            && matches!(choice, Choice::One { result, .. } if self.is_of(*result, "std::shared_ptr")
                && matches!(self.types.kind(result.id), TyKind::Class(_, parts) if self.types.args(parts)[..] == [made]));
        let unique_slot = matches!(one.library, Some(LibraryName::Function(k)) if self.library.function_name(k) == "std::make_unique")
            && single.is_some_and(|(arg, _)| arg.ty == QTy::INT32 && arg.shape == Shape::Literal)
            && matches!(choice, Choice::One { result, .. } if self.owned_class(*result) == Some(made));
        if !list_or_member
            && !unique_slot
            && !shared_text
            && !call
                .args
                .iter()
                .any(|arg| matches!(arg.shape, Shape::Call | Shape::Name) && self.owned_class(arg.ty).is_some())
        {
            return None;
        }
        let (scope, factory) = match (p.expr_kind(callee), one.library?, call.object, call.explicit) {
            (ExprKind::Name { path, scope }, lib @ LibraryName::Function(_), None, [_]) => {
                let [space, _] = p.path(path) else { return None };
                if path.global
                    || space.name != Symbol::STD
                    || space.args.is_some()
                    || p.found(callee, &self.library) != Found::Library(lib)
                {
                    return None;
                }
                (scope, true)
            }
            (ExprKind::Member { base, path, arrow: false }, LibraryName::Type(k), Some(object), []) => {
                let ExprKind::Name { scope, .. } = p.expr_kind(base) else { return None };
                let Found::Decl(id) = p.found(base, &self.library) else { return None };
                let local = p.decl(id);
                if self.library.type_name(k) != "std::vector"
                    || object.ty.constant
                    || !matches!(p.path(path), [part] if part.args.is_none())
                    || local.kind != DeclKind::Variable
                    || local.scope != scope
                    || local.live != Live::Always
                {
                    return None;
                }
                (scope, false)
            }
            _ => return None,
        };
        if made.constant && !shared_text || self.is_open(made) {
            return None;
        }
        if shared_text && factory && self.context.live == Live::Always && self.asked == 0 {
            self.instances.text_sites.insert((expr, self.context.arguments), (name, made));
        }
        if !list_or_member && !self.context.in_body_prefix {
            if !shared_text || !p.stuck.is_empty() {
                return None;
            }
            let ctor = p.decl(self.construction_member(scope)?);
            if ctor.kind != DeclKind::Constructor || ctor.inits.len() != 1 || !ctor.params.is_empty() {
                return None;
            }
            let ExprKind::MemberInit { path, args, braces: false } = p.expr_kind(p.list(ctor.inits).next()?) else {
                return None;
            };
            let [part] = p.path(path) else { return None };
            let class = p.scope_of(ctor.scope);
            let id = class.named(part.name).next()?;
            let field = p.decl(id);
            if args.len() != 1
                || p.list::<ExprId>(args).next()? != expr
                || !class.named(part.name).eq([id])
                || part.args.is_some()
                || field.kind != DeclKind::Field
                || field.flags != Flags::default()
                || field.init != Start::None
                || !matches!(choice, Choice::One { result, .. } if self.declared(id) == *result)
            {
                return None;
            }
            return self.text_forwarding_problem(expr, name, made, call.args);
        }
        let statement = if shared_text && (self.context.class.is_some() || !p.unread.is_empty()) {
            let caller = if self.context.class.is_some() {
                self.construction_member(scope)?
            } else {
                if !self.supply_visit() || !self.plain_caller(scope, self.start(expr)) || !self.unread_folds() {
                    return None;
                }
                self.context.function?
            };
            let StmtKind::Local(locals) = self.direct_statement(p.decl(caller).body?, self.start(expr))? else {
                return None;
            };
            let local = p.decl(p.list(locals).next()?);
            if local.init != Start::Value(expr) || p.node(local.ty?) != TypeNode::Auto || !p.stuck.is_empty() {
                return None;
            }
            StmtKind::Local(locals)
        } else {
            self.forwarding_statement(expr, scope)?
        };
        match statement {
            StmtKind::Local(locals) if factory && locals.len() == 1 => {
                let local = p.decl(p.list(locals).next()?);
                let Start::Value(init) = local.init else { return None };
                if local.live != Live::Always || local.flags.has(Flags::STATIC.with(Flags::EXTERN)) {
                    return None;
                }
                if init != expr {
                    if !shared_text || !self.eager_text_use(init, expr) {
                        return None;
                    }
                } else if p.node(local.ty?) != TypeNode::Auto {
                    if !shared_text {
                        return None;
                    }
                    let ty = self.resolve(local.ty?);
                    let Choice::One { result, .. } = choice else { return None };
                    if ty != *result {
                        let parent = self.owned_class(ty)?;
                        if !self.is_of(ty, "std::shared_ptr")
                            || self.bases(made).yes()?[..] != [(parent, Access::Public, false)]
                        {
                            return None;
                        }
                    }
                }
            }
            StmtKind::Return(Some(result))
                if factory
                    && result == expr
                    && !list_or_member
                    && matches!(choice, Choice::One { result, .. } if self.owned_class(*result) == Some(made)) => {}
            StmtKind::Return(Some(result))
                if factory
                    && list_or_member
                    && matches!(p.expr_kind(result), ExprKind::Unary { op: Op::Star, value, .. } if value == expr) => {}
            StmtKind::Expr(statement) if (!factory || shared_text) && statement == expr => {}
            StmtKind::Expr(statement) if shared_text && self.eager_text_use(statement, expr) => {}
            _ => return None,
        }
        if shared_text {
            let issue = self.text_forwarding_problem(expr, name, made, call.args)?;
            if self.supply_visit() && matches!(statement, StmtKind::Local(_)) {
                self.conversion_sites.insert(issue.0);
            }
            return Some(issue);
        }
        if unique_slot {
            let StmtKind::Local(locals) = statement else { return None };
            let local = self.program.decl(self.program.list(locals).next()?);
            let site = local.at;
            if self.name_count(local.name) != 1 {
                return None;
            }
            let problem = self.factory_slot(made, callee, single?.0)?;
            return Some(self.conversion_issue((self.start(expr), problem), site));
        }
        if !list_or_member {
            return self.late_constructor(made, call.args).map(|problem| (self.start(expr), problem));
        }
        let p = &self.program;
        let (arg, value) = single?;
        let (kind, name) = match p.expr_kind(value) {
            ExprKind::Braces { items, designated: false } if items.len() > 1 => {
                self.forwarding_record(made)?;
                let literal = |item| {
                    matches!(
                        p.expr_kind(item),
                        ExprKind::Literal(Literal::Number(..) | Literal::Text { wide: false, .. })
                    )
                };
                if !p.list(items).all(literal) {
                    return None;
                }
                (&FORWARDED_LIST, name)
            }
            ExprKind::Member { base, path, arrow: false }
                if factory && arg.ty == made && arg.place == Place::Temporary && arg.shape == Shape::Call =>
            {
                let &[part] = p.path(path) else { return None };
                let Found::Decl(id) = p.found(base, &self.library) else { return None };
                let receiver = self.values[base.0 as usize]?;
                let class = self.forwarding_record(receiver.ty)?;
                let integer = self.number_of(made).is_some_and(|n| n.is_signed() && !n.is_float());
                if part.args.is_some()
                    || !matches!(p.decl(id).kind, DeclKind::Variable | DeclKind::Parameter)
                    || p.scope_of(class).named(part.name).count() != 1
                    || !(integer || self.is_of(made, "std::string"))
                    || self.property_type(value)? != made
                {
                    return None;
                }
                (&PROPERTY_ARGUMENT, part.name)
            }
            _ => return None,
        };
        let parts = Parts { names: [name; 2], ..Parts::default() };
        Some((self.start(value), Problem::Other { kind, parts }))
    }

    pub(super) fn text_forwarding_problem(
        &mut self,
        expr: ExprId,
        name: Symbol,
        made: QTy,
        args: &[Value],
    ) -> Option<(u32, Problem)> {
        let local = self.shared_text_constructor(name, made, args)?;
        let parts = Parts { types: [Some(made), None], ..Parts::default() };
        let kind = if args.iter().any(|v| v.shape == Shape::Name) { &SHARED_ARRAY } else { &SHARED_TEXT };
        let issue = (self.start(expr), Problem::Other { kind, parts });
        if local || !self.program.unread.is_empty() && self.supply_visit() {
            self.statement_issue(issue, issue.0);
        }
        Some(issue)
    }

    fn made_in_place(&self, set: &Overloads, called: Call, name: Symbol) -> Option<QTy> {
        match set.list.first().and_then(|one| one.library) {
            Some(LibraryName::Function(k)) => {
                let makes = matches!(self.library.function_name(k), "std::make_unique" | "std::make_shared");
                called.explicit.first().copied().filter(|_| makes)
            }
            _ => {
                let ty = called.object?.ty;
                let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
                let adds = match self.program.tokens.names.text(name) {
                    "emplace_back" => self.is_vector(ty),
                    "emplace" => self.is_of(ty, "std::optional"),
                    _ => false,
                };
                self.types.args(args).first().copied().filter(|_| adds)
            }
        }
    }

    fn doubled_operator(&mut self, set: &Overloads, call: Call, name: Symbol, choice: &Choice) -> bool {
        if !call.explicit.is_empty() || call.args.is_empty() {
            return false;
        }
        let (skip, shared) = match set.list.first().and_then(|one| one.library) {
            Some(LibraryName::Function(k)) => match self.library.function_name(k) {
                "std::format" => (1, false),
                "std::make_pair" | "std::swap" => (0, false),
                "std::move" if call.args.len() == 1 => (0, false),
                "std::min" => (0, true),
                "std::max" if call.args.len() == 2 => (0, true),
                _ => return false,
            },
            _ if call.args.len() == 1
                && self.program.tokens.names.text(name) == "emplace_back"
                && call.object.is_some_and(|object| self.is_vector(object.ty)) =>
            {
                (0, false)
            }
            _ if self.deduces_one_type(set, call) => (0, true),
            _ => return false,
        };
        let mut first = None;
        let mut known = false;
        for arg in &call.args[skip..] {
            let source = arg.expr.map(|expr| match self.program.expr_kind(expr) {
                ExprKind::Binary { op: Op::Plus, left, right }
                    if call.args.len() == 1
                        && call.object.is_none()
                        && self.program.extent == Extent::Whole
                        && self.program.unread.is_empty()
                        && self.integer_literal(right)
                        && self.values[left.0 as usize].is_some_and(|value| value.ty.id == arg.ty.id)
                        && self.deduces_one_type(set, call) =>
                {
                    left
                }
                _ => expr,
            });
            if let Some(found) = source.and_then(|expr| Some((self.start(expr), self.doubled_object(expr)?))) {
                first.get_or_insert(found);
                if !shared {
                    break;
                }
            } else {
                known = true;
            }
        }
        let Some((at, object)) = first else { return false };
        if shared && known {
            // Only the other argument counts for deduction, even if the two numbers have different types.
            return matches!(choice, Choice::Nothing)
                && call.args.len() == 2
                && call.args.iter().all(|arg| matches!(self.types.kind(arg.ty.id), TyKind::Number(_)));
        }
        let kind = if object == Symbol::NONE { &DOUBLED_RESULT } else { &DOUBLED_OPERATOR };
        let parts = Parts { names: [object; 2], ..Parts::default() };
        self.report(at, Problem::Other { kind, parts }, &[]);
        true
    }

    fn deduces_one_type(&self, set: &Overloads, call: Call) -> bool {
        let [one] = set.list[..] else { return false };
        let Some(id) = one.decl.filter(|_| set.complete && one.templates == 1 && call.args.len() <= 2) else {
            return false;
        };
        let function = self.program.decl(id);
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.constraint.is_some()
            || self.program.scope_of(function.scope).named(function.name).nth(1).is_some()
        {
            return false;
        }
        let Some(param) = self.program.list::<DeclId>(function.templates).next() else { return false };
        let param = self.program.decl(param);
        let signature = self.types.signature(one.signature);
        param.kind == DeclKind::TypeParameter
            && param.ty.is_none()
            && param.init == Start::None
            && !param.flags.has(Flags::PACK)
            && !signature.variadic
            && signature.params.len() == call.args.len()
            && signature
                .params
                .iter()
                .all(|&ty| matches!(self.types.kind(self.types.referred(ty).0.id), TyKind::Parameter(0)))
            && call.args.iter().all(|arg| matches!(self.types.kind(arg.ty.id), TyKind::Number(_)))
    }

    fn doubled_object(&mut self, expr: ExprId) -> Option<Symbol> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let name = match self.program.expr_kind(callee) {
            ExprKind::Name { path, .. } => {
                let &[part] = self.program.path(path) else { return None };
                part.name
            }
            ExprKind::Unary { op: Op::Star, value, .. }
                if matches!(self.program.expr_kind(value), ExprKind::This | ExprKind::Name { .. }) =>
            {
                let pointer = self.value(value, Use::default());
                if !matches!(self.types.kind(pointer.ty.id), TyKind::Pointer(_)) {
                    return None;
                }
                Symbol::NONE
            }
            ExprKind::Construct { args, braces: false, .. } if args.is_empty() => Symbol::NONE,
            _ => return None,
        };
        let object = self.value(callee, Use::default());
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(object.ty.id) else { return None };
        let decl = self.program.decl(class);
        let is_plain = self.program.bases_of(class).is_empty() && !decl.flags.has(Flags::SPECIALIZED);
        let inner = decl.inner.filter(|_| is_plain)?;
        let operator = |&id: &DeclId| self.program.decl(id).kind == DeclKind::Operator(Op::Call);
        let (first, second) = {
            let mut calls = self.program.scope_of(inner).named(Symbol::operator(Op::Call)).filter(operator);
            let pair = (calls.next()?, calls.next()?);
            calls.next().is_none().then_some(pair)?
        };
        let (one, other) = (self.program.decl(first), self.program.decl(second));
        let fixed = |decl: &Decl| {
            decl.params.len() >= args.len()
                && decl.templates.is_empty()
                && decl.constraint.is_none()
                && !decl.flags.has(Flags::VARIADIC)
        };
        let distinct = one.flags.has(Flags::CONST) != other.flags.has(Flags::CONST)
            || one.flags.has(Flags::CONST)
                && one.body.is_some()
                && other.body.is_some()
                && !self.program.has_same_parameters(first, second);
        if !fixed(one) || !fixed(other) || !distinct {
            return None;
        }
        for id in [first, second] {
            if args.len() < self.program.decl(id).params.len() {
                let signature = self.signature(id).yes()?;
                if args.len() < usize::from(self.types.signature(signature).required) {
                    return None;
                }
            }
        }
        (name == Symbol::NONE || !self.has_library_function(name)).then_some(name)
    }

    fn element_text(&mut self, set: &Overloads, call: Call, name: Symbol) -> Option<(u32, Symbol)> {
        let object = self.types.referred(call.object?.ty).0;
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.id) else { return None };
        let of_std = self.library.type_name(k).starts_with("std::");
        let method = self.program.tokens.names.text(name);
        let is_asked = matches!(method, "append" | "contains" | "find" | "starts_with");
        if of_std && !(is_asked && call.args.len() == 1 && self.is_of(object, "std::string")) {
            return None;
        }
        let is_text = |typer: &Typer, ty: QTy| {
            matches!(typer.types.kind(typer.types.referred(ty).0.id), TyKind::Pointer(to)
                if to.constant && to.id == QTy::number(Number::Char).id)
        };
        for (k, arg) in call.args.iter().enumerate() {
            if !is_text(self, arg.ty) {
                continue;
            }
            let Some(expr) = arg.expr else { continue };
            let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(expr) else { continue };
            let ExprKind::Index { base: list, .. } = self.program.expr_kind(base) else { continue };
            let ExprKind::Name { .. } = self.program.expr_kind(list) else { continue };
            let &[field] = self.program.path(path) else { continue };
            let element = self.value(base, Use::default());
            let Answer::Yes(Member::Field { decl: Some(own), .. }) = self.member(&element, field.name, false) else {
                continue;
            };
            let own = self.program.decl(own);
            if own.kind != DeclKind::Field || own.flags.has(Flags::STATIC) {
                continue;
            }
            let takes = set.list.iter().any(|one| {
                let params = &self.types.signature(one.signature).params;
                params.get(k).is_some_and(|&param| is_text(self, param))
            });
            if takes && self.is_script_class(self.types.referred(element.ty).0) {
                return Some((self.start(expr), field.name));
            }
        }
        None
    }

    fn is_dependent_optional(&mut self, callee: ExprId, name: Symbol) -> bool {
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return false };
        let is_deduced = matches!(self.program.path(path), [part] if part.args.is_none());
        let in_template = self.context.live != Live::Always || self.context.arguments.is_some();
        if self.program.tokens.names.text(name) != "value_or" || !is_deduced || in_template {
            return false;
        }
        let ExprKind::Call { callee, .. } = self.program.expr_kind(base) else { return false };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return false };
        let &[method] = self.program.path(path) else { return false };
        let object = self.value(base, Use::default()).ty;
        let object = self.types.referred(object).0;
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(object.id) else { return false };
        if self.types.args(args).is_empty() || self.program.decl(class).flags.has(Flags::SPECIALIZED) {
            return false;
        }
        let Some(inner) = self.program.decl(class).inner else { return false };
        let named: Vec<DeclId> = self.program.scope_of(inner).named(method.name).collect();
        let &[one] = &named[..] else { return false };
        let templates = self.program.decl(class).templates;
        let params: Vec<Symbol> =
            self.program.list::<DeclId>(templates).map(|param| self.program.decl(param).name).collect();
        let Some(TypeNode::Named { path, .. }) = self.program.decl(one).ty.map(|ty| self.program.node(ty)) else {
            return false;
        };
        let Some(last) = self.program.path(path).last().copied() else { return false };
        let Some(held) = last.args.and_then(|args| self.program.list::<TypeNodeId>(args).next()) else { return false };
        let is_parameter = matches!(self.program.node(held), TypeNode::Named { path, .. }
            if matches!(self.program.path(path), [part] if part.args.is_none() && params.contains(&part.name)));
        is_parameter
            && self.program.tokens.names.text(last.name) == "optional"
            && self.program.decl(one).templates.is_empty()
    }

    fn unmade_element(&mut self, set: &Overloads, called: Call, name: Symbol) -> Option<QTy> {
        let given = called.args.len();
        if let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) {
            let makes = matches!(self.library.function_name(k), "std::make_unique" | "std::make_shared");
            return called.explicit.first().filter(|_| makes && given == 0).and_then(|&ty| self.unmade(ty));
        }
        let ty = called.object?.ty;
        let made = match (self.program.tokens.names.text(name), given) {
            ("resize", 1) => self.is_vector(ty) || self.is_of(ty, "std::deque"),
            ("emplace_back", 0) => self.is_vector(ty),
            _ => false,
        };
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
        let element = self.types.args(args).first().copied().filter(|_| made)?;
        self.unmade(element)
    }

    /// `v.push_back(1)` for a `std::vector<K>` of an enum, and `o.value_or("a")` for a `std::optional<int32>`.
    /// `text.insert(0, 'a')`: only texts and `(position, count, character)` are taken.
    fn is_wrong_insert(&self, call: Call, name: Symbol) -> bool {
        let (Some(object), &[first, second]) = (call.object, call.args) else { return false };
        let text = self.is_of(object.ty, "std::string") || self.is_of(object.ty, "std::wstring");
        let literal = |value: &Value| value.shape == Shape::Literal && self.number_of(value.ty).is_some();
        text && self.program.tokens.names.text(name) == "insert" && literal(&first) && literal(&second)
    }

    fn wrong_element(&mut self, called: Call, name: Symbol) -> Option<(QTy, Value)> {
        let (ty, &[one]) = (called.object?.ty, called.args) else { return None };
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
        let element = self.types.args(args).first().copied()?;
        let asked = match self.program.tokens.names.text(name) {
            "push_back" => self.is_vector(ty) && matches!(self.types.kind(element.id), TyKind::Enum(_)),
            "value_or" => {
                let text = one.shape == Shape::Literal && matches!(self.types.kind(one.ty.id), TyKind::Array(..));
                let class = self.is_script_class(one.ty);
                let string = self.is_of(one.ty, "std::string");
                let number = self.number_of(one.ty).is_some();
                self.is_of(ty, "std::optional")
                    && match self.types.kind(element.id) {
                        TyKind::Number(Number::Bool) => text || class,
                        TyKind::Number(_) => text || class || string || one.ty.id == TyId::NULL,
                        TyKind::Class(Owner::Script(_), _) => class || string,
                        _ => self.is_of(element, "std::string") && (class || number),
                    }
            }
            _ => false,
        };
        (asked && self.convert(&one, element, Init::Argument).is_no()).then_some((element, one))
    }

    /// A function of `std` is found through an argument of a class of `std`.
    fn may_fit_in_std(&mut self, set: &Overloads, name: Symbol, call: Call) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        let of_std = |value: &Value| {
            matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Library(k), _)
                if self.library.type_name(k).starts_with("std::"))
        };
        if self.library.function_name(k).contains("::") || !call.args.iter().any(of_std) {
            return false;
        }
        let full = format!("std::{}", self.program.tokens.names.text(name));
        let Some(LibraryName::Function(other)) = self.library.find(&full) else { return false };
        let others = self.library.functions(other, &mut self.types);
        let choice = self.choose(&others, call);
        !self.is_proven(&others) || !matches!(choice, Choice::Count { .. } | Choice::Argument { .. } | Choice::Nothing)
    }

    pub(in crate::model) fn is_owned_sequence(&self, ty: QTy) -> bool {
        self.is_vector(ty) || self.is_of(ty, "std::string")
    }

    fn is_vector(&self, ty: QTy) -> bool {
        self.is_of(ty, "std::vector")
    }

    pub(in crate::model) fn is_of(&self, ty: QTy, name: &str) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(k), _) if self.library.type_name(k) == name)
    }

    fn called_part(&self, callee: ExprId) -> Option<Part> {
        match self.program.expr_kind(callee) {
            ExprKind::Name { path, .. } | ExprKind::Member { path, .. } => self.program.path(path).last().copied(),
            _ => None,
        }
    }

    fn callee_of(&self, set: &Overloads, name: Symbol) -> (Callee, Symbol) {
        match set.list.first() {
            Some(Candidate { decl: Some(decl), .. })
                if name == Symbol::NONE
                    || !matches!(self.program.decl(*decl).kind, DeclKind::Lambda | DeclKind::Delegate) =>
            {
                (Callee::Script(*decl), Symbol::NONE)
            }
            Some(Candidate { library: Some(library @ LibraryName::Type(_)), .. }) => (Callee::Library(*library), name),
            Some(Candidate { library: Some(library), .. }) => (Callee::Library(*library), Symbol::NONE),
            _ => (Callee::Value(name), Symbol::NONE),
        }
    }

    /// `std::max(a.prop, 9)` compiles for any number type: a template sees no type for a property,
    /// for `value` of a `set` and for the result of a delegate.
    fn reads_property(&mut self, expr: ExprId, depth: u32) -> bool {
        if depth > 8 {
            return true;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Member { base, .. } => {
                self.value(expr, Use::default()).shape == Shape::Call || self.reads_property(base, depth + 1)
            }
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
                let decl = *self.program.decl(id);
                let of_set = |owner: DeclId| self.program.decl(owner).at == decl.at;
                match (decl.kind, decl.init) {
                    (DeclKind::Property, _) => true,
                    (DeclKind::Parameter, _) => self.program.scope_of(decl.scope).owner.is_some_and(of_set),
                    (DeclKind::Variable, Start::Value(first)) => {
                        let is_auto = decl.ty.is_some_and(|node| self.has_auto(node));
                        is_auto && self.reads_property(first, depth + 1)
                    }
                    _ => false,
                }
            }
            ExprKind::Call { callee, .. } => {
                let called = self.value(callee, Use::default()).ty;
                let is_delegate = matches!(self.types.kind(called.id), TyKind::Delegate(_));
                is_delegate
                    || matches!(self.program.expr_kind(callee), ExprKind::Member { base, .. }
                        if self.reads_property(base, depth + 1))
            }
            ExprKind::Binary { left, right, .. } => {
                self.reads_property(left, depth + 1) || self.reads_property(right, depth + 1)
            }
            ExprKind::Unary { value, .. } => self.reads_property(value, depth + 1),
            ExprKind::Index { base, .. } => self.reads_property(base, depth + 1),
            _ => false,
        }
    }

    /// `auto y = object.property;` and `c ? 0 : long_value`: the compiler gives these another type than expected.
    fn is_loosely_typed(&mut self, value: &Value, of_template: bool) -> bool {
        if self.typeless_name(value, |_| true).is_some()
            || of_template && value.expr.is_some_and(|expr| self.reads_property(expr, 0))
        {
            return true;
        }
        let Some(ExprKind::Conditional { yes, no, .. }) = value.expr.map(|expr| self.program.expr_kind(expr)) else {
            return false;
        };
        self.value(yes, Use::default()).ty.id != self.value(no, Use::default()).ty.id
    }

    /// `std::pow(float32, uint8)` gives a float64: which overload the compiler takes is known for equal types only.
    fn mixes_numbers(&self, set: &Overloads, candidate: &Candidate, values: &[Value]) -> bool {
        let plain = |one: &Candidate| one.templates == 0 && matches!(one.library, Some(LibraryName::Function(_)));
        if set.list.len() < 2 || !set.list.iter().all(plain) {
            return false;
        }
        let result = |one: &Candidate| self.types.signature(one.signature).result;
        if set.list.iter().all(|one| result(one) == result(candidate)) {
            return false;
        }
        let params = &self.types.signature(candidate.signature).params;
        values.iter().zip(params.iter()).any(|(value, &param)| {
            let param = self.types.referred(param).0;
            matches!(self.types.kind(param.id), TyKind::Number(_)) && value.ty.id != param.id
        })
    }

    pub(super) fn only_result(&self, set: &Overloads) -> Option<QTy> {
        if set.list.iter().any(|one| self.is_forwarded_auto(one, self.types.signature(one.signature).result)) {
            return None;
        }
        let mut results = set.list.iter().map(|one| self.types.signature(one.signature).result);
        let first = results.next().filter(|&ty| set.complete && !self.is_open(ty))?;
        results.all(|other| other == first).then_some(first)
    }

    fn formatted(&self, set: &Overloads, values: &[Value]) -> Option<QTy> {
        let Some(LibraryName::Function(k)) = set.list.first()?.library else { return None };
        let TyKind::Array(of, _) = self.types.kind(values.first()?.ty.id) else { return None };
        let is_text = self.library.function_name(k) == "std::format" && self.number_of(of) == Some(Number::Char);
        is_text.then(|| self.types.signature(set.list[0].signature).result)
    }

    // `auto&&` as a result is `T&` for an object, and `signature` has only the type it was written with.
    fn is_forwarded_auto(&self, one: &Candidate, result: QTy) -> bool {
        let Some(node) = one.decl.and_then(|decl| self.program.decl(decl).ty) else { return false };
        self.types.referred(result).1 == Some(Binding::Rvalue) && self.has_auto(node)
    }

    pub fn returns_several(&self, id: DeclId) -> bool {
        let decl = self.program.decl(id);
        decl.kind == DeclKind::Function && decl.ty.is_some_and(|ty| self.program.several.contains_key(&ty))
    }

    /// The only `(int64, bool) f()` of its scope: the compiler checks neither the access nor the object of a call.
    pub(super) fn is_unchecked(&self, id: DeclId) -> bool {
        let decl = self.program.decl(id);
        let mut others = self.program.scope_of(decl.scope).named(decl.name).filter(|&other| other != id);
        let is_same = |other: DeclId| {
            let given = self.program.decl(other).params.len();
            given == decl.params.len() && self.program.has_same_parameters(id, other)
        };
        self.returns_several(id) && others.all(is_same)
    }

    /// The compiler compares arguments with the parameters of `(int64, bool) f(int64 a)` only to choose between overloads.
    pub fn takes_anything(&self, set: &Overloads) -> bool {
        let differ = |one: &Candidate, other: &Candidate| {
            let (Some(a), Some(b)) = (one.decl, other.decl) else { return false };
            let (x, y) = (self.types.signature(one.signature), self.types.signature(other.signature));
            let is_other = |(&a, &b): (&QTy, &QTy)| a != b && !self.types.is_open(a) && !self.types.is_open(b);
            self.program.decl(a).scope == self.program.decl(b).scope
                && (x.params.len() != y.params.len()
                    || x.constant != y.constant
                    || x.params.iter().zip(&y.params).any(is_other))
        };
        let list = &set.list[..];
        list.iter().any(|one| one.decl.is_some_and(|id| self.returns_several(id)))
            && !list.iter().enumerate().any(|(k, one)| list[..k].iter().any(|other| differ(one, other)))
    }

    fn is_proven(&self, set: &Overloads) -> bool {
        !set.list.iter().any(|one| {
            let unread = one.decl.is_some()
                && one.templates > 0
                && self.types.signature(one.signature).params.iter().any(|&param| self.types.is_open(param));
            unread
        })
    }

    fn has_outer_defaults(&self, set: &Overloads, given: usize) -> bool {
        let mut decls = set.list.iter().filter_map(|one| one.decl.map(|decl| *self.program.decl(decl)));
        decls.any(|own| {
            let class = self.program.scope_of(own.scope).kind == ScopeKind::Class;
            class
                && self.program.decls.iter().any(|other| {
                    let same = (other.scope, other.name, other.params.len()) == (own.scope, own.name, own.params.len());
                    let mut omitted = self.program.list::<DeclId>(other.params).skip(given);
                    same && given <= own.params.len()
                        && omitted.all(|param| self.program.decl(param).init != Start::None)
                })
        })
    }

    /// `scope` with the namespaces that count as the same one because they are `inline`.
    fn inline_spaces(&self, scope: ScopeId) -> Vec<ScopeId> {
        let is_inline = |scope: ScopeId| {
            let owner = self.program.scope_of(scope).owner;
            owner.is_some_and(|owner| self.program.decl(owner).flags.has(Flags::INLINE))
        };
        let mut outer = scope;
        while let Some(parent) = self.program.scope_of(outer).parent.filter(|_| is_inline(outer)) {
            outer = parent;
        }
        let mut spaces = vec![outer];
        let mut k = 0;
        while k < spaces.len() {
            for &(inner, _) in &self.program.scope_of(spaces[k]).opened {
                if is_inline(inner) && !spaces.contains(&inner) {
                    spaces.push(inner);
                }
            }
            k += 1;
        }
        spaces
    }

    fn with_other_functions(
        &mut self,
        set: Overloads,
        callee: ExprId,
        name: Symbol,
        args: &[Value],
        end: u32,
    ) -> Overloads {
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return set };
        if self.program.path(path).len() != 1 {
            return set;
        }
        let space = |kind: ScopeKind| matches!(kind, ScopeKind::File | ScopeKind::Namespace);
        let own = set.list.first().and_then(|one| one.decl).map(|decl| self.program.decl(decl).scope);
        if own.is_some_and(|scope| !space(self.program.scope_of(scope).kind)) {
            return set;
        }
        let mut scopes: Vec<ScopeId> = own.into_iter().collect();
        for value in args {
            for scope in self.space_of(value.ty).map(|scope| self.inline_spaces(scope)).unwrap_or_default() {
                if !scopes.contains(&scope) {
                    scopes.push(scope);
                }
            }
        }
        let mut more: Vec<DeclId> = Vec::new();
        let known: HashSet<DeclId> = set.list.iter().skip(LINEAR).filter_map(|one| one.decl).collect();
        for scope in scopes {
            for id in self.program.scope_of(scope).named(name) {
                let decl = self.program.decl(id);
                let listed = known.contains(&id) || set.list.iter().take(LINEAR).any(|one| one.decl == Some(id));
                if decl.kind == DeclKind::Function && decl.at < end && !decl.flags.has(Flags::SPECIALIZED) && !listed {
                    more.push(id);
                }
            }
        }
        more.retain(|&id| match self.signature(id) {
            Answer::Yes(signature) => !set.list.iter().any(|one| one.signature == signature),
            _ => true,
        });
        if more.is_empty() {
            return set;
        }
        let more = self.candidates(&more, &[]);
        Overloads {
            list: set.list.iter().chain(more.list.iter()).copied().collect(),
            complete: set.complete && more.complete,
        }
    }

    fn count_stays_in_scope(&self, callee: ExprId, set: &Overloads, call: Call) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return false };
        let [one] = &set.list[..] else { return false };
        let Some(id) = one.decl else { return false };
        let function = self.program.decl(id);
        let Some(caller) = self.context.function.map(|caller| self.program.decl(caller)) else { return false };
        if !set.complete
            || one.templates != 0
            || call.object.is_some()
            || !call.explicit.is_empty()
            || call.args.len() <= function.params.len()
            || call.args.iter().any(|arg| !matches!(self.types.kind(arg.ty.id), TyKind::Number(_)))
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.at >= self.start(callee)
            || self.program.extent != Extent::Whole
            || !self.has_main()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.class.is_some()
            || !caller.templates.is_empty()
            || caller.kind != DeclKind::Function
            || caller.flags.has(Flags::SPECIALIZED)
            || path.global
            || self.library.find(self.program.tokens.names.text(function.name)).is_some()
            || self.program.reaches(scope, |inner| {
                let here = self.program.scope_of(inner);
                here.unsure
                    || matches!(here.kind, ScopeKind::Block | ScopeKind::Function)
                        && (here.named(function.name).next().is_some() || !here.opened.is_empty())
            })
        {
            return false;
        }
        let space = self.program.scope_of(function.scope);
        let plain = self.program.path(path).len() == 1;
        if space.unsure
            || space.merges
            || !matches!(space.kind, ScopeKind::File | ScopeKind::Namespace)
            || space.kind == ScopeKind::Namespace && self.program.is_merged(function.scope)
        {
            return false;
        }
        if plain && caller.scope != function.scope {
            // File `using n::f` keeps the overloads at the import. A block import can see later overloads.
            let file = self.program.scope_of(Program::FILE);
            let mut named = file.named(function.name);
            let Some(import) = named.next().map(|id| self.program.decl(id)) else { return false };
            return import.kind == DeclKind::Using
                && named.next().is_none()
                && function.at < import.at
                && import.at < self.start(callee)
                && self.checked_call(callee)
                && space.named(function.name).all(|id| {
                    let decl = self.program.decl(id);
                    decl.kind == DeclKind::Function && decl.templates.is_empty() && !decl.flags.has(Flags::SPECIALIZED)
                });
        }
        if !plain {
            let [first, _] = self.program.path(path) else { return false };
            if !space.owner.is_some_and(|owner| self.program.decl(owner).name == first.name) {
                return false;
            }
        }
        space.named(function.name).eq([id])
            && space.opened.iter().any(|&(_, at)| at != ARGUMENT_DEPENDENT)
            && (space.kind != ScopeKind::File
                || space.opened.iter().all(|&(_, at)| at == ARGUMENT_DEPENDENT || at > self.start(callee)))
    }

    fn local_copy_result(&self, expr: ExprId, callee: ExprId) -> bool {
        let ExprKind::Name { scope, .. } = self.program.expr_kind(callee) else { return false };
        self.program.scope_of(scope).decls().any(|id| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Variable
                && decl.init == Start::Value(expr)
                && decl.live == Live::Always
                && decl.ty.is_some_and(|ty| !self.has_auto(ty))
                && matches!(self.declared[id.0 as usize], super::Known::Yes(ty) if self.is_of(ty, "std::string"))
        })
    }

    fn namespace_pair(&self, callee: ExprId, set: &Overloads) -> Option<[Candidate; 2]> {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let [space, part] = self.program.path(path) else { return None };
        let [before, after] = set.list[..] else { return None };
        let (first, last) = (before.decl?, after.decl?);
        let at = self.start(callee);
        let first_decl = self.program.decl(first);
        let ns = self.program.scope_of(first_decl.scope);
        let owner = ns.owner?;
        if !set.complete
            || path.global
            || space.args.is_some()
            || part.args.is_some()
            || self.library.find(self.program.tokens.names.text(space.name)).is_some()
            || self.asked != 0
            || self.instances.element.is_some()
            || self.context.behind_return
            || !self.checked_caller(scope, at)
            || ns.kind != ScopeKind::Namespace
            || ns.parent != Some(Program::FILE)
            || ns.unsure
            || ns.merges
            || !ns.opened.is_empty()
            || self.program.is_merged(first_decl.scope)
            || !self.program.scope_of(Program::FILE).named(space.name).eq([owner])
            || !ns.named(part.name).eq([first, last])
            || first_decl.at >= at
            || self.program.decl(last).at <= at
        {
            return None;
        }
        for one in set.list.iter() {
            let id = one.decl?;
            let decl = self.program.decl(id);
            let sig = self.types.signature(one.signature);
            if decl.kind != DeclKind::Function
                || decl.scope != first_decl.scope
                || decl.live != Live::Always
                || decl.body.is_none()
                || decl.flags != Flags::default()
                || !decl.templates.is_empty()
                || self.returns_several(id)
                || self.is_constrained(one)
                || one.templates != 0
                || one.on_object
                || sig.variadic
                || usize::from(sig.required) != decl.params.len()
                || sig.params.iter().any(|&param| self.number_of(param).is_none())
            {
                return None;
            }
        }
        Some([before, after])
    }

    fn later_arity(&self, callee: ExprId, set: &Overloads, call: Call) -> Option<Candidate> {
        if call.object.is_some() || !call.explicit.is_empty() {
            return None;
        }
        let [before, after] = self.namespace_pair(callee, set)?;
        if self.program.decl(after.decl?).params.len() != call.args.len()
            || self.program.decl(before.decl?).params.len() >= call.args.len()
        {
            return None;
        }
        for arg in call.args {
            match self.program.expr_kind(arg.expr?) {
                ExprKind::Literal(Literal::Number(_, Some(_)) | Literal::Text { wide: false, .. }) => {}
                _ => return None,
            }
        }
        Some(after)
    }

    /// Later overloads matter for a missing arity, not for changing the type of an earlier match.
    fn with_functions_behind(&mut self, set: &Overloads, callee: ExprId) -> Overloads {
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return set.clone() };
        let names: Vec<Symbol> = self.program.path(path).iter().map(|part| part.name).collect();
        let Some(&name) = names.last() else { return set.clone() };
        let mut all: Vec<DeclId> = set.list.iter().filter_map(|one| one.decl).collect();
        let count = all.len();
        let mut met: HashSet<DeclId> = all.iter().copied().collect();
        // A plain name stays in the namespace where the call found it, also if a nearer one declares it further down.
        let mut scope = match all.first() {
            Some(&first) if names.len() == 1 && !path.global => self.program.decl(first).scope,
            _ => scope,
        };
        while let Some(parent) = self.program.scope_of(scope).parent.filter(|_| self.program.is_merged(scope)) {
            scope = parent;
        }
        if let Found::Functions(found) = self.program.find(&names, path.global, scope, u32::MAX, &self.library) {
            all.extend(found.into_iter().filter(|&id| met.insert(id)));
        }
        let is_space =
            |scope: ScopeId| matches!(self.program.scope_of(scope).kind, ScopeKind::File | ScopeKind::Namespace);
        let mut spaces: Vec<ScopeId> = Vec::new();
        for &id in &all {
            let space = self.program.decl(id).scope;
            if is_space(space) && !spaces.contains(&space) {
                spaces.push(space);
            }
        }
        let mut k = 0;
        while k < spaces.len() {
            for &(opened, at) in &self.program.scope_of(spaces[k]).opened {
                if at != ARGUMENT_DEPENDENT && !spaces.contains(&opened) {
                    spaces.push(opened);
                }
            }
            for id in self.program.scope_of(spaces[k]).named(name) {
                let decl = self.program.decl(id);
                let is_function = decl.kind == DeclKind::Function && !decl.flags.has(Flags::SPECIALIZED);
                if is_function && met.insert(id) {
                    all.push(id);
                }
            }
            k += 1;
        }
        let more = self.candidates(&all[count..], &[]);
        Overloads {
            list: set.list.iter().chain(more.list.iter()).copied().collect(),
            complete: set.complete && more.complete,
        }
    }

    pub(super) fn space_of(&self, ty: QTy) -> Option<ScopeId> {
        let mut ty = ty;
        let owner = loop {
            match self.types.kind(ty.id) {
                TyKind::Pointer(to) | TyKind::Array(to, _) => ty = to,
                TyKind::Class(Owner::Script(owner), _) | TyKind::Enum(Owner::Script(owner)) => break owner,
                _ => return None,
            }
        };
        let mut scope = self.program.decl(owner).scope;
        while !matches!(self.program.scope_of(scope).kind, ScopeKind::File | ScopeKind::Namespace) {
            scope = self.program.scope_of(scope).parent?;
        }
        Some(scope)
    }

    fn is_library_template(&self, set: &Overloads, given: usize) -> bool {
        let mut fitting = set.list.iter().filter(|one| {
            let signature = self.types.signature(one.signature);
            given >= signature.required.into() && (signature.variadic || given <= signature.params.len())
        });
        set.list.iter().all(|one| one.library.is_some())
            && fitting.all(|one| match one.library {
                Some(LibraryName::Type(k)) => one.templates > 0 || self.library.parameter_count(k).1 != Some(0),
                _ => one.templates > 0 || self.types.signature(one.signature).variadic,
            })
    }

    /// `v.push_back(object->x)` compiles, `v.resize(object->x)` does not.
    fn checks_arrow(&self, callee: ExprId, name: Symbol) -> bool {
        let text = self.program.tokens.names.text(name);
        match self.program.expr_kind(callee) {
            ExprKind::Name { path, .. } => {
                text == "move" && matches!(self.program.path(path), [space, _] if space.name == Symbol::STD)
            }
            ExprKind::Member { .. } => {
                let vector = self.objects.get(&callee).is_some_and(|object| self.is_vector(object.ty));
                vector && matches!(text, "resize" | "at" | "assign")
            }
            _ => false,
        }
    }

    /// How many values `f()` returns, if `f` is declared as `(int64, bool) f()`
    pub(super) fn several_results(&self, call: ExprId) -> Option<(Symbol, u32)> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(call) else { return None };
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
        let &[id] = &list[..] else { return None };
        let decl = self.program.decl(id);
        Some((decl.name, *self.program.several.get(&decl.ty?)?))
    }

    /// `auto g = [](auto x) { ... };` in a function: at file level the compiler takes any number of arguments.
    fn is_local_name(&self, callee: ExprId) -> bool {
        let ExprKind::Name { .. } = self.program.expr_kind(callee) else { return false };
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return false };
        let decl = self.program.decl(id);
        decl.kind == DeclKind::Variable && self.program.scope_of(decl.scope).kind == ScopeKind::Block
    }

    fn parameters_needed(&self, lambda: DeclId) -> Option<(u16, u16)> {
        let decl = self.program.decl(lambda);
        let params: Vec<&Decl> = self.program.list(decl.params).map(|id: DeclId| self.program.decl(id)).collect();
        let fixed = params.iter().all(|param| !param.flags.has(Flags::PACK));
        let least = params.iter().filter(|param| param.init == Start::None).count();
        (fixed && !params.is_empty() && !decl.flags.has(Flags::VARIADIC)).then_some((least as u16, params.len() as u16))
    }

    pub fn callable(&mut self, value: &Value) -> Answer<Overloads> {
        let (signature, decl) = match self.types.kind(value.ty.id) {
            TyKind::Functions(set) => return Answer::Yes(self.types.set(set).clone()),
            TyKind::Delegate(decl) => (self.signature(decl).yes(), Some(decl)),
            TyKind::Closure(lambda) => (self.closure(lambda).yes(), Some(lambda)),
            TyKind::Function(id) => (Some(id), None),
            TyKind::Pointer(to) => match self.types.kind(to.id) {
                TyKind::Number(_) | TyKind::Enum(_) if value.shape == Shape::Name => return Answer::No,
                TyKind::Class(..) if value.shape == Shape::Name && !self.is_open(to) => return Answer::No,
                TyKind::Function(id) => (Some(id), None),
                _ => (None, None),
            },
            TyKind::Number(_) | TyKind::Enum(_) => return Answer::No,
            TyKind::Class(..) => return self.call_operators(value.ty),
            _ => (None, None),
        };
        signature.map_or(Answer::Unknown, |signature| Answer::Yes(single(signature, decl)))
    }

    fn call_operators(&mut self, ty: QTy) -> Answer<Overloads> {
        if self.is_open(ty) {
            return Answer::Unknown;
        }
        let set = self.operators(Op::Call, ty, None);
        if !set.list.is_empty() {
            return Answer::Yes(set);
        }
        let conversions = self.conversions(ty);
        let (answered, is_library) = match self.types.kind(ty.id) {
            TyKind::Class(Owner::Library(k), _) => (self.library.is_answered(k, "call"), true),
            _ => (true, false),
        };
        if answered && set.complete && conversions.complete && (conversions.list.is_empty() || is_library) {
            Answer::No
        } else {
            Answer::Unknown
        }
    }

    pub fn arguments(&mut self, args: List, library_template: bool) -> Vec<Value> {
        let args: Vec<ExprId> = self.program.list(args).collect();
        args.into_iter()
            .map(|arg| self.value(arg, Use { library_argument: library_template, ..Use::default() }))
            .collect()
    }

    /// The library data lacks overloads: `pow(1.0f, 2)` compiles, although it lists equal types only.
    fn is_open_overload(&mut self, choice: &Choice, callee: Callee, args: &[Value]) -> bool {
        let of_library = match callee {
            Callee::Type(ty) => matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(_), _)),
            Callee::Library(LibraryName::Type(_)) => true,
            _ => false,
        };
        // `std::string("a", i64, i64)` compiles, no constructor was ever refused as ambiguous.
        if of_library && matches!(choice, Choice::Ambiguous) {
            return true;
        }
        let Callee::Library(LibraryName::Function(k)) = callee else { return false };
        let complete = match choice {
            Choice::Ambiguous if ["atan2", "pow"].contains(&self.library.function_name(k)) => {
                let is_enum = |value: &Value| matches!(self.types.kind(value.ty.id), TyKind::Enum(_));
                let is_float = |value: &Value| self.number_of(value.ty).is_some_and(Number::is_float);
                return !args.iter().any(is_enum) || args.iter().any(is_float);
            }
            Choice::Ambiguous => COMPLETE_IF_AMBIGUOUS,
            Choice::Nothing => COMPLETE_IF_NOTHING_FITS,
            _ => return false,
        };
        !complete.contains(&self.library.function_name(k))
            && !(matches!(choice, Choice::Nothing) && self.has_hopeless_argument(k, args))
    }

    fn is_move(&self, set: &Overloads) -> bool {
        matches!(set.list.first().and_then(|one| one.library), Some(LibraryName::Function(k))
            if self.library.function_name(k) == "std::move")
    }

    fn is_moved_class(&self, values: &[Value]) -> bool {
        matches!(values, [one] if one.place == Place::Object
            && !one.ty.constant
            && !self.is_open(one.ty)
            && matches!(self.types.kind(one.ty.id), TyKind::Class(..)))
    }

    /// The deleted overload takes exactly these types, and no other one could fit as well.
    fn is_deleted_for(&self, set: &Overloads, args: &[Value]) -> bool {
        let is_same = |param: QTy, arg: &Value| self.types.referred(param).0.id == arg.ty.id;
        let is_deleted = |one: &Candidate| one.decl.is_some_and(|id| self.program.decl(id).flags.has(Flags::DELETED));
        let takes_all = |one: &&Candidate| {
            let params = &self.types.signature(one.signature).params;
            let takes = |(&param, arg): (&QTy, &Value)| {
                let (to, binding) = self.types.referred(param);
                is_same(param, arg) && (binding.is_none() || binding == Some(Binding::Lvalue) && to.constant)
            };
            is_deleted(one) && one.templates == 0 && params.len() == args.len() && params.iter().zip(args).all(takes)
        };
        let Some(gone) = set.list.iter().find(takes_all) else { return false };
        let is_worse = |one: &Candidate| {
            let signature = self.types.signature(one.signature);
            let differs = || signature.params.iter().zip(args).any(|(&param, arg)| !is_same(param, arg));
            let same_object = signature.constant == self.types.signature(gone.signature).constant;
            one.decl == gone.decl || one.templates == 0 && !signature.variadic && same_object && differs()
        };
        set.list.len() > 1
            && set.complete
            && !args.is_empty()
            && !args.iter().any(|arg| self.is_open(arg.ty))
            && set.list.iter().all(is_worse)
    }

    fn omitted_reference(&mut self, expr: ExprId, callee: ExprId, id: DeclId, one: &Candidate) {
        let signature = self.types.signature(one.signature);
        let [to] = signature.params[..] else { return };
        let (target, Some(Binding::Lvalue)) = self.types.referred(to) else { return };
        if !target.constant || self.number_of(target).is_none() || signature.variadic || one.templates != 0 {
            return;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return };
        let [part] = self.program.path(path) else { return };
        let function = *self.program.decl(id);
        if function.kind != DeclKind::Function
            || function.name != part.name
            || function.scope != Program::FILE
            || function.live != Live::Always
            || function.at >= self.start(callee)
            || function.body.is_none()
            || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || self.returns_several(id)
            || self.is_constrained(one)
            || self.instances.element.is_some()
            || self.context.behind_return
            || self.asked != 0
            || !self.program.stuck.is_empty()
            || !self.is_expression_statement(expr)
            || !self.checked_call(callee)
            || !self.program.scope_of(Program::FILE).named(function.name).eq([id])
            || self.program.may_find_by_argument(function.name, None)
            || self.has_library_function(function.name)
        {
            return;
        }
        let Some(param) = self.program.list(function.params).next() else { return };
        let Start::Value(value) = self.program.decl(param).init else { return };
        let ExprKind::Name { path, .. } = self.program.expr_kind(value) else { return };
        let Found::Decl(source) = self.program.found(value, &self.library) else { return };
        let decl = self.program.decl(source);
        let Some(from) = self.values[value.0 as usize] else { return };
        let parts = self.program.path(path);
        let Some(first) = parts.first() else { return };
        if decl.at >= function.at
            || self.is_open(from.ty)
            || parts.iter().any(|part| part.args.is_some())
            || self.program.reaches(scope, |id| {
                id != Program::FILE && self.program.scope_of(id).named(first.name).next().is_some()
            })
        {
            return;
        }
        let file = self.program.scope_of(Program::FILE);
        let closed = match (parts, self.types.kind(from.ty.id)) {
            ([_], TyKind::Class(Owner::Script(class), _)) => {
                decl.kind == DeclKind::Variable
                    && decl.scope == Program::FILE
                    && file.named(first.name).eq([source])
                    && self.program.decl(class).templates.is_empty()
                    && self.program.decl(class).arguments.is_none()
                    && self.program.bases_of(class).is_empty()
                    && self.has_no_conversions(from.ty)
            }
            ([_, _], TyKind::Enum(owner @ Owner::Script(class))) => {
                decl.kind == DeclKind::Enumerator
                    && file.named(first.name).eq([class])
                    && self.program.scope_of(decl.scope).owner == Some(class)
                    && self.is_scoped(owner) == Some(true)
            }
            _ => false,
        };
        if closed {
            self.expect(&from, to, Init::Argument, self.start(value));
        }
    }

    fn selected_defaults(&mut self, callee: ExprId, set: &Overloads, id: DeclId, call: Call) {
        let function = *self.program.decl(id);
        if function.kind == DeclKind::Operator(Op::Call) && call.args.len() < function.params.len() {
            if self.is_local_name(callee) && self.checked_call(callee) {
                self.note_member_defaults(set, call.args, self.start(callee));
            }
            return;
        }
        if let ([one], [arg]) = (&set.list[..], call.args) {
            if let [to] = self.types.signature(one.signature).params[..] {
                if set.complete
                    && one.templates == 0
                    && function.kind == DeclKind::Function
                    && function.scope == Program::FILE
                    && function.body.is_some()
                    && call.object.is_none()
                    && arg.shape == Shape::Literal
                    && self.is_script_class(to)
                    && self.program.scope_of(Program::FILE).named(function.name).eq([id])
                    && self.checked_call(callee)
                {
                    self.implicit_defaults(to, arg, self.start(callee));
                }
            }
        }
        if call.args.len() >= function.params.len()
            || !set.complete
            || call.object.is_some()
            || function.body.is_none()
            || self.instances.element.is_some()
            || self.asked != 0
            || !self.direct_selection(callee, set, id, call)
        {
            return;
        }
        let site = self.start(callee);
        for one in set.list.iter() {
            let Some(other) = one.decl else { return };
            let decl = self.program.decl(other);
            if one.templates != 0 || decl.at >= site || decl.body.is_none() || decl.live != Live::Always {
                return;
            }
        }
        self.note_defaults(function, call.args.len(), site);
    }

    pub(super) fn implicit_defaults(&mut self, to: QTy, value: &Value, site: u32) {
        if !self.is_script_class(to) || value.shape != Shape::Literal || self.number_of(value.ty).is_none() {
            return;
        }
        let set = self.constructors(to);
        let [one] = &set.list[..] else { return };
        let sig = self.types.signature(one.signature);
        if !one.explicit && sig.required <= 1 && sig.params.first().is_some_and(|param| param.id == value.ty.id) {
            self.note_member_defaults(&set, &[*value], site);
        }
    }

    pub(super) fn note_member_defaults(&mut self, set: &Overloads, args: &[Value], site: u32) {
        let [one] = &set.list[..] else { return };
        let Some(id) = one.decl else { return };
        let function = *self.program.decl(id);
        if args.len() >= function.params.len()
            || !set.complete
            || one.templates != 0
            || function.body.is_none()
            || function.at >= site
            || function.live != Live::Always
            || self.instances.querying
            || self.instances.element.is_some()
            || self.context.behind_return
            || self.asked != 0
            || !self.in_plain_function()
            || self.program.extent != Extent::Whole
            || !self.has_main()
            || self.is_unused_default(site)
            || self.is_constrained(one)
            || self.types.signature(one.signature).variadic
            || args.iter().any(|arg| arg.shape != Shape::Literal || self.number_of(arg.ty).is_none())
        {
            return;
        }
        let scope = self.program.scope_of(function.scope);
        let Some(class) = scope.owner else { return };
        let owner = self.program.decl(class);
        if scope.unsure
            || owner.scope != Program::FILE
            || !owner.templates.is_empty()
            || owner.arguments.is_some()
            || !self.program.bases_of(class).is_empty()
            || !scope.named(function.name).eq([id])
        {
            return;
        }
        self.note_defaults(function, args.len(), site);
    }

    fn note_defaults(&mut self, function: Decl, given: usize, site: u32) {
        for param in self.program.list::<DeclId>(function.params).skip(given) {
            let Start::Value(value) = self.program.decl(param).init else { continue };
            let ExprKind::Call { callee, .. } = self.program.expr_kind(value) else { continue };
            if let ExprKind::Name { path, .. } = self.program.expr_kind(callee) {
                if let [part] = self.program.path(path) {
                    self.instances.omitted.entry(part.at).or_default().push(site);
                }
            }
        }
    }

    fn direct_selection(&mut self, callee: ExprId, set: &Overloads, id: DeclId, call: Call) -> bool {
        let chosen = *self.program.decl(id);
        let deleted_methods = call.object.is_some()
            && set.complete
            && set.list.iter().all(|one| {
                one.on_object
                    && one.templates == 0
                    && one.decl.is_some_and(|id| self.program.decl(id).flags.has(Flags::DELETED))
            });
        if !chosen.templates.is_empty()
            || set.complete && set.list.len() < 2 && !deleted_methods
            || self.instances.querying
            || self.context.behind_return
        {
            return false;
        }
        let scope = self.program.scope_of(chosen.scope);
        if scope.unsure || set.complete && scope.named(chosen.name).count() != set.list.len() {
            return false;
        }
        let named = |typer: &Typer, expr| {
            let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return false };
            let decl = typer.program.decl(id);
            matches!(decl.kind, DeclKind::Parameter | DeclKind::Variable)
                && decl.ty.is_some_and(|ty| !typer.has_auto(ty))
        };
        match (self.program.expr_kind(callee), call.object) {
            (ExprKind::Name { .. }, None) => {
                if chosen.scope != Program::FILE
                    || !self.checked_call(callee)
                    || self.program.may_find_by_argument(chosen.name, None)
                    || self.has_library_function(chosen.name)
                {
                    return false;
                }
            }
            (ExprKind::Member { base, path, arrow: false }, Some(object)) => {
                let TyKind::Class(Owner::Script(class), _) = self.types.kind(object.ty.id) else { return false };
                let bases = self.program.bases_of(class);
                let hides_base = deleted_methods && bases.len() == 1 && self.program.decl(class).scope == Program::FILE;
                if scope.owner != Some(class)
                    || !hides_base && (!bases.is_empty() || set.complete && set.list.len() == 1)
                    || !self.program.decl(class).templates.is_empty()
                    || object.place != Place::Object
                    || !named(self, base)
                    || !self.checked_call(base)
                    || !matches!(self.program.path(path), [part] if part.args.is_none())
                {
                    return false;
                }
            }
            _ => return false,
        }
        for one in set.list.iter() {
            let Some(other) = one.decl else { return false };
            let decl = self.program.decl(other);
            if decl.name != chosen.name
                || decl.scope != chosen.scope
                || decl.kind != DeclKind::Function
                || decl.body.is_none() && !decl.flags.has(Flags::DELETED)
                || decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
                || decl.flags.has(Flags::LVALUE_ONLY.with(Flags::RVALUE_ONLY))
                || one.on_object != call.object.is_some()
                || self.types.signature(one.signature).variadic
                || self.is_constrained(one)
                || self.has_follower(one)
                || one.templates != 0 && !self.is_head_certain(other)
            {
                return false;
            }
        }
        call.args.iter().all(|arg| {
            let Some(expr) = arg.expr else { return false };
            if self.is_open(arg.ty) {
                return false;
            }
            match self.program.expr_kind(expr) {
                ExprKind::Literal(_) | ExprKind::Construct { .. } => true,
                ExprKind::Name { .. } => named(self, expr),
                ExprKind::Call { callee, .. } => {
                    arg.place == Place::Moved && matches!(self.program.found(callee, &self.library), Found::Library(_))
                }
                _ => false,
            }
        })
    }

    fn shared_parameter_refuses_text(&mut self, callee: ExprId, name: Symbol, set: &Overloads, call: Call) -> bool {
        let [a, b] = set.list[..] else { return false };
        let Some(target @ LibraryName::Function(_)) = a.library else { return false };
        if !set.complete
            || b.library != Some(target)
            || call.object.is_some()
            || !call.explicit.is_empty()
            || !self.in_plain_function()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
            || self.program.scope_of(Program::FILE).named(name).next().is_some()
            || self.program.may_find_by_argument(name, None)
            || self.program.found(callee, &self.library) != Found::Library(target)
        {
            return false;
        }
        let fixed = |one: Candidate| {
            let sig = self.types.signature(one.signature);
            one.templates == 0 && !sig.variadic && sig.params.len() == call.args.len()
        };
        if !fixed(a) || !fixed(b) || call.args.iter().any(|arg| self.is_open(arg.ty)) {
            return false;
        }
        let [a, b] = [a, b].map(|one| Rc::clone(self.types.signature(one.signature)));
        let letter = QTy::number(Number::Char).with_const(true);
        let pointer = self.types.pointer(letter);
        let mut different = false;
        let mut refused = false;
        for ((&x, &y), arg) in a.params.iter().zip(&b.params).zip(call.args) {
            let text = arg.shape == Shape::Literal
                && matches!(self.types.kind(arg.ty.id), TyKind::Array(of, Some(_)) if of == letter);
            if x != y {
                if different || !text {
                    return false;
                }
                let (ptr, class) = if x == pointer { (x, y) } else { (y, x) };
                let (to, binding) = self.types.referred(class);
                if ptr != pointer
                    || binding != Some(Binding::Lvalue)
                    || !to.constant
                    || !matches!(self.types.kind(to.id), TyKind::Class(Owner::Library(_), _))
                    || self.convert(arg, class, Init::Argument).yes() != Some(super::Rank::User)
                {
                    return false;
                }
                different = true;
            } else if text && self.is_value_of_host(x) {
                let TyKind::Class(Owner::Library(k), _) = self.types.kind(x.id) else { return false };
                refused |= self.library.is_answered(k, "convert")
                    && self.constructors(x).complete
                    && self.convert(arg, x, Init::Argument).is_no();
            }
        }
        different && refused
    }

    fn has_hopeless_argument(&mut self, function: u16, args: &[Value]) -> bool {
        let set = self.library.functions(function, &mut self.types);
        let rows: Vec<_> =
            set.list.iter().map(|one| (one.templates, self.types.signature(one.signature).clone())).collect();
        let fits = |signature: &Signature| {
            args.len() >= signature.required.into() && args.len() <= signature.params.len() && !signature.variadic
        };
        rows.iter().all(|(templates, signature)| *templates == 0 && !signature.variadic)
            && args.iter().enumerate().any(|(k, arg)| {
                let mut params = rows.iter().filter(|(_, one)| fits(one)).map(|(_, one)| one.params[k]).peekable();
                let integer = set.complete && arg.expr.is_some_and(|expr| {
                    matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(crate::model::syntax::Constant::Int(n)))) if n != 0)
                });
                params.peek().is_some() && params.all(|param| {
                    self.never_becomes(arg, param) || integer && matches!(self.types.kind(param.id), TyKind::Pointer(of)
                        if of.constant && self.number_of(of) == Some(Number::Char))
                })
            })
    }

    fn never_becomes(&mut self, from: &Value, to: QTy) -> bool {
        let to = self.types.referred(to).0;
        if self.is_script_class(from.ty) {
            let is_value = self.number_of(to).is_some() || self.is_value_of_host(to);
            return is_value && !self.is_open(from.ty) && self.has_no_conversions(from.ty);
        }
        let is_text = |ty: QTy| self.is_of(ty, "std::string") || self.is_of(ty, "std::string_view");
        match (self.types.kind(from.ty.id), self.types.kind(to.id)) {
            _ if self.is_open(from.ty) || self.is_open(to) => false,
            (TyKind::Pointer(of), TyKind::Number(number)) => !self.is_function(of) && number != Number::Bool,
            (TyKind::Null, TyKind::Number(_)) => true,
            (TyKind::Null, _) if self.is_of(to, "std::vector") => true,
            (TyKind::Null, _) => self.is_value_of_host(to),
            (TyKind::Pointer(of), _) if self.is_value_of_host(to) => of.id == to.id,
            _ if self.is_of(from.ty, "std::vector") && self.is_of(to, "std::vector") => from.ty.id != to.id,
            (TyKind::Class(Owner::Library(_), _), TyKind::Class(Owner::Library(_), _)) => {
                from.ty.id != to.id && (is_text(from.ty) || is_text(to)) && !(is_text(from.ty) && is_text(to))
                    || ["vec2", "vec3", "vec4", "color"].iter().any(|name| self.is_of(from.ty, name))
                        && from.ty.id != to.id
            }
            (TyKind::Class(Owner::Library(_), _), TyKind::Number(_) | TyKind::Pointer(_)) => true,
            (TyKind::Number(_), TyKind::Class(Owner::Library(k), _)) => {
                is_text(to) || matches!(self.library.type_name(k), "vec2" | "vec3" | "vec4" | "color")
            }
            (TyKind::Array(..), TyKind::Number(number)) => from.shape == Shape::Literal && number != Number::Bool,
            (TyKind::Array(..), TyKind::Class(Owner::Library(k), _)) => {
                from.shape == Shape::Literal && matches!(self.library.type_name(k), "vec2" | "vec3" | "vec4" | "color")
            }
            _ => false,
        }
    }

    /// `vec2`, `layer_t`: nothing but another such value is one.
    pub(super) fn is_value_of_host(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
            if !self.library.type_name(k).starts_with("std::") && self.library.type_name(k) != "json_value")
    }

    pub fn choice_problem(&mut self, choice: &Choice, callee: Callee, member: Symbol, call: Call) -> Option<Problem> {
        if self.is_open_overload(choice, callee, call.args) {
            return None;
        }
        let given = call.args.len() as u16;
        Some(match *choice {
            Choice::One { .. } | Choice::Unknown => return None,
            Choice::Count { least, most } => Problem::Count { callee, member, given, least, most },
            Choice::Argument { candidate, index, to } => {
                let from = &call.args[index as usize];
                match self.conversion_problem(from, to, call.how) {
                    Problem::Convert { .. } => {}
                    other => return Some(other),
                }
                let names = candidate.decl.map(|decl| self.program.decl(decl).params);
                let decl = names.and_then(|names| self.program.list::<DeclId>(names).nth(index as usize));
                let param = decl.map_or(Symbol::NONE, |decl| self.program.decl(decl).name);
                Problem::Argument { callee, member, index, param, from: from.ty, to }
            }
            Choice::Const => {
                let name = match callee {
                    Callee::Script(decl) => self.program.decl(decl).name,
                    _ => member,
                };
                Problem::ConstCall { base: call.object?.ty, name }
            }
            Choice::Nothing => Problem::NoOverload { callee, member, given },
            Choice::Ambiguous => Problem::Ambiguous { callee, member },
        })
    }
}

fn single(signature: SignatureId, decl: Option<DeclId>) -> Overloads {
    let one = Candidate { signature, decl, library: None, first: 0, templates: 0, explicit: false, on_object: false };
    Overloads { list: Rc::from([one]), complete: true }
}

#[cfg(test)]
pub(in crate::model::typer) mod tests {
    use crate::base::{literal_ranges, mask_literals};
    use crate::model::library::Library;
    use crate::model::program::Program;
    use crate::model::tokens::Tokens;
    use crate::model::typer::Typer;
    use crate::model::{index, parse, render};

    pub(in crate::model::typer) fn messages_of_instances(text: &str) -> Vec<String> {
        let mut typer = typed(text);
        typer.walk_instances();
        typer.reports.iter().map(|report| render::message(&typer, &report.problem)).collect()
    }

    fn messages(text: &str) -> Vec<String> {
        let typer = typed(text);
        typer.reports.iter().map(|report| render::message(&typer, &report.problem)).collect()
    }

    #[test]
    fn names_bound_to_several_results() {
        let head = "struct R { int64 a; }; struct S { (float64, float64) range() { return (1.0, 2.0); } };
            (float64, float64) range() { return (1.0, 2.0); } (R, R) cut() { R a; return (a, a); }
            namespace n { struct I { int64 a; }; (R, R) cut() { R a; return (a, a); } (I, I) own() { I a; return (a, a); } }";
        for (text, count) in [
            ("void f(S s) { auto (a, b) = s.range(); std::format(\"{}\", a); }", 1),
            ("void f() { auto (a, b) = range(); std::format(\"{}\", a); }", 1),
            ("void f() { auto [a, b] = range(); auto c = a; std::format(\"{}\", c); }", 1),
            ("void f() { auto (a, b) = range(); std::format(\"{}\", a + 1.0); }", 0),
            ("template<class T> void own(T x) { } void f() { auto (a, b) = range(); own(a); }", 1),
            ("template<class T> void own(T x) { } void f() { auto (a, b) = range(); own<float64>(a); }", 0),
            ("template<class T> void own(T x) { } template<class T> void f(T s) { auto (a, b) = s.range(); own(a); }", 0),
            ("void f() { auto (a, b) = range(); std::max(a, b); }", 1),
            ("void f() { auto (a, b) = range(); std::to_string(a); }", 0),
            ("void f(S s) { auto (a, b) = s.range(); float64 c = a; std::format(\"{}\", c); }", 0),
            ("void f() { auto (a, b) = n::own(); std::vector<n::I> v = {a, b}; }", 1),
            ("void f() { auto (a, b) = n::cut(); std::vector<R> v = {a, b}; }", 0),
            ("void f() { auto (a, b) = cut(); std::vector<R> v = {a, b}; }", 0),
        ] {
            assert_eq!(messages(&format!("{head} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn defaults_of_templates_are_read_when_a_call_leaves_them_out() {
        let head = "struct A { int64 a; }; A g_a; int64 one(int64 x) { return x; }";
        for (text, count) in [
            ("template<class T> void t(T x, int64 p = g_a.nope) { } void f() { t(1); }", 1),
            ("template<class T> void t(T x, int64 p = g_a.nope) { } void f() { t(1); t(2); }", 1),
            ("template<class T> void t(T x, int64 p = one(1, 2)) { } void f() { t(1); }", 1),
            ("template<class T> void t(T x, int64 p = one(1, 2)) { } void f() { t(1, 2); }", 0),
            ("template<class T> void t(T x, int64 p = one(1, 2)) { }", 0),
            ("template<class T> void t(T x, int64 p = one(1)) { } void f() { t(1); }", 0),
            ("template<class T> void t(T x, T p = T()) { } void f() { t(1); t(g_a); }", 0),
            ("template<class T> void t(T x, int64* p = 1) { } void f() { t(1); }", 0),
            ("template<class T> void t(T x, int64& p = 1) { } void f() { t(1); }", 1),
            ("template<class T> void t(T x, const int64& p = 1) { } void f() { t(1); }", 0),
            ("void f(int64 n) { match (n) { case 1 => { one(1, 2); }, _ => { } }; }", 1),
        ] {
            assert_eq!(messages_of_instances(&format!("{head} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn properties_in_a_format() {
        let head = "struct S { int64 v; property int64 p { get { return v; } } int64 get() { return v; }
            void own() { USE; } }; S g_s;";
        for (text, count) in [
            ("std::format(\"{}\", p)", 1),
            ("std::format(\"{} {}\", 1, g_s.p)", 1),
            ("std::format(\"{}\", g_s.v)", 0),
            ("std::format(\"{}\", g_s.get())", 0),
            ("std::format(\"{}\", g_s.p + 1)", 1),
            ("std::format(\"{}\", static_cast<int64>(g_s.p))", 0),
            ("int64 q = g_s.p; std::format(\"{}\", q)", 0),
        ] {
            assert_eq!(messages(&head.replace("USE", text)).len(), count, "{text}");
        }
    }

    #[test]
    fn places_nobody_reads() {
        let head = "struct A { int64 a; int64 b; }; template<class T> struct S { };";
        for (text, count) in [
            ("template<> struct S<int64> { struct I { void m() { A a = 1; } }; };", 0),
            ("template<> struct S<int64> { struct I { void m() { A a = 1; } }; }; S<int64> s;", 1),
            ("template<> struct S<int64> { struct I { void m() { auto a; A b{1, .b = 2}; } }; };", 2),
            ("template<> struct S<int64> { void m() { A a = 1; } }; struct D { S<int64>* p; };", 0),
            ("template<> struct S<int64> { void m() { A a = 1; } }; S<int64>* p = nullptr;", 1),
            ("template<> struct S<int64> { void m() { A a = 1; } }; template<class T> void f(T x) { S<int64> s; }", 0),
            ("template<> struct S<int64> { void m() { A a = 1; } }; void f() { if constexpr (false) { S<int64> s; } }", 0),
            ("template<> struct S<int64>; template<> struct S<int64> { void m() { A a = 1; } };", 0),
            ("template<> struct S<int64> { A a = 1; }; void f(S<int64>& s) { }", 0),
            ("template<> struct S<int64> { A a = 1; }; void f() { S<int64> s; }", 1),
            ("struct P { property int64 p { get { struct I { void m() { A a = 1; } }; return 1; } } };", 0),
            ("struct P { property int64 p { get { A a = 1; return 1; } } };", 1),
            ("void f() { struct I { void m() { A a = 1; } }; }", 1),
        ] {
            assert_eq!(messages(&format!("{head} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn mistakes_in_functions_found_by_argument() {
        let head = "namespace n { struct X { }; void take(X x) { } } int64 main() { return 0; }";
        for (text, count) in [
            ("void f(std::string s) { find(s, \"_\"); }", 1),
            ("void f(std::string s) { split(s, 1); }", 1),
            ("void f(std::string s) { split(s, \"a\"); }", 0),
            ("void f(n::X x) { take(x, 1); }", 1),
            ("void f(n::X x) { take(x); }", 0),
            ("namespace n { template<typename R, typename T> R as_t(T x) { return R(); } } void f(n::X x) { as_t<int32>(x); }", 0),
            ("void f() { auto* p = std::make_unique<int32>(4); }", 1),
            ("void f() { this.x = 1; }", 1),
            ("struct S { int32 x; void f() { this->x = 1; } friend void g(S s) { s.x = 1; } };", 0),
        ] {
            assert_eq!(messages(&format!("{head} {text}")).len(), count, "{text}");
        }
        assert_eq!(messages("void f(std::string s) { find(s, \"_\"); }").len(), 0);
    }

    #[test]
    fn places_the_compiler_skips() {
        let head =
            "struct A { int32 a; }; A g_a; int32 g_i = 1; std::vector<int32> v; int32 one(int32 x) { return x; }";
        for (text, count) in [
            ("class H { int32 hid = 0; }; void f(H& h) { std::format(\"{}\", h.hid); }", 0),
            ("class H { int32 hid = 0; }; void f(H& h) { one(h.hid); }", 1),
            ("class H { int32 hid = 0; }; void f(H& h) { const int32& a = h.hid; }", 0),
            ("class H { int32 hid = 0; }; void f(H& h) { int32 a = h.hid; }", 1),
            ("class H { int32 hid = 0; }; void two(const int32& x) { } void f(H& h) { two(h.hid); }", 0),
            ("class H { int32 hid = 0; }; void f(H& h) { h.hid[0] = 1; }", 0),
            ("void set(int32& x, int32 y) { } void f() { set(g_a->a, 1); }", 0),
            ("void set(int32& x, int32 y) { } void f() { set(g_a.a, g_a->a); }", 1),
            ("void set(int32& x, int32 y) { } void f() { set(nope, 1); }", 1),
            ("void set(A& x) { } void f() { set(*g_a); }", 1),
            ("void set(int32& x) { } void f() { set(g_a.nope); }", 1),
            ("void set(int32& x) { } void f() { void (*p)(int32&) = set; p(g_a->a); }", 0),
            ("struct U { U(int32& x) { } }; void f() { U u(g_a->a); }", 0),
            ("void f() { static int32 r[3]; r[g_a->a] = 1; }", 0),
            ("void f() { int32 r[3]; r[g_a->a] = 1; }", 1),
            ("void get(const int32& x) { } void f() { get(g_a->a); }", 0),
            ("void f() { g_a.nope[0] = 1; }", 0),
            ("void f() { (g_a.nope.x[0]) = 1; }", 0),
            ("void f() { one(1, 2)[0] = 1; }", 0),
            ("void f() { v[one(\"a\")] = 1; }", 0),
            ("void f() { nope[0] = 1; }", 1),
            ("void f() { g_a.nope[0] += 1; }", 1),
            ("void f() { g_a.nope[0].x = 1; }", 1),
            ("void f() { (one(1, 2), v)[0] = 1; }", 1),
            ("void f() { g_i[0] = 1; }", 1),
            ("void f() { if constexpr (false) { g_a.nope; g_i.x; } }", 0),
            ("void f(A a) { if constexpr (false) { a.nope; } }", 1),
            ("void f() { if constexpr (false) { A a; a.nope; int32 i = 1; i.x; } }", 2),
        ] {
            assert_eq!(messages(&format!("{head} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn programs_that_lead_back_to_themselves() {
        let used = "void f() { A a; a.x = 1; a.m(); A b(a); b = a; a == b; nope; }";
        for text in [
            "struct A : A, A, A, A, A { };",
            "struct B; struct A : B { int64 x; }; struct B : A { int64 y; void g() { q(); } };",
            "struct B; struct C; struct A : B, C { }; struct B : C, A { }; struct C : A, B { virtual void m() = 0; };",
            "struct B; struct D : B { }; struct B : B { }; struct A : D { };",
            "struct A : A::B { struct B : A { }; };",
            "template<class T> struct W : W<T> { }; using A = W<int64>;",
            "template<class T> struct W : W<W<T>> { }; using A = W<int64>;",
            "template<class T> struct W : W<std::pair<T, T>> { }; using A = W<int64>;",
            "template<class T> struct D : T { }; struct A : D<A> { };",
            "template<class T> struct A1 { A1<std::pair<T, T>> in; void m() { in.in.in.m(); } }; using A = A1<int64>;",
            "using A = B; using B = A;",
            "inline namespace a { using namespace a; using namespace a; } struct A { void m() { a::x = 1; } };",
            "inline namespace a { } inline namespace b { using namespace a; } inline namespace a { using namespace b; } struct A { void m() { a::x = b::y; } };",
            "struct A { A x; };",
            "template<class T> void g(T x) { g(std::make_pair(x, x)); } struct A { void m() { g(1); } };",
        ] {
            assert!(!messages_of_instances(&format!("{text} {used}")).is_empty(), "{text}");
        }
    }

    #[test]
    fn programs_that_double_with_every_line() {
        let lines = |first: &str, line: &dyn Fn(usize) -> String, last: &str| {
            let middle: String = (1..60).map(line).collect();
            messages_of_instances(&format!("{first} {middle} {last}"))
        };
        let used = "void f(T59 a) { T59 b = a; T59 c; b = a; a == b; auto l = [a]() { }; nope; }";
        let alias = |k: usize| format!("using T{k} = std::pair<T{0}, T{0}>; ", k - 1);
        assert!(!lines("using T0 = int64;", &alias, used).is_empty());
        let fields = |k: usize| format!("struct T{k} {{ T{0} a; T{0} b; }}; ", k - 1);
        assert!(!lines("struct T0 { int64 a; };", &fields, used).is_empty());
        let bases = |k: usize| {
            format!("struct L{k} : T{0} {{ }}; struct R{k} : T{0} {{ }}; struct T{k} : L{k}, R{k} {{ }}; ", k - 1)
        };
        assert!(!lines("struct T0 { int64 a; };", &bases, used).is_empty());
        let defaults =
            |k: usize| format!("template<class A = T{0}<>, class B = T{0}<>> struct T{k} {{ A a; B b; }}; ", k - 1);
        assert!(
            !lines("template<class A = int64> struct T0 { A a; };", &defaults, "void f(T59<> a) { nope; }").is_empty()
        );
    }

    #[test]
    fn calls_without_a_name() {
        let lambda = "struct S { auto make() { return [](int32 x) { return x; }; } }; void f(S s) { s.make()(); }";
        assert_eq!(messages(lambda), ["call to `lambda` passes 0 argument(s), but it takes 1"]);
        let delegate = "delegate int32 two(int32 a, int32 b); void f(std::vector<two> many) { many[0](1); }";
        assert_eq!(messages(delegate), ["call to `two` passes 1 argument(s), but it takes 2"]);
    }

    #[test]
    fn templates_nobody_calls() {
        let count = |text: &str| {
            let mut typer = typed(text);
            typer.walk_templates();
            typer.reports.len()
        };
        let head = "int32 g_n = 1; template<typename M> int32 one(M& m, uint64 a) { return 1; }";
        for (text, wanted) in [
            ("m.r(m.r(t + NOPE));", 0),
            ("one(m, m.r(NOPE));", 0),
            ("one(m, t + m.r(NOPE));", 0),
            ("one(m, *m.r(NOPE));", 0),
            ("one(m, m.r(1) ? NOPE : 1);", 0),
            ("one(m, [&]() { return NOPE; }());", 0),
            ("m.r(t + NOPE);", 1),
            ("one(m, static_cast<uint64>(m.r(NOPE)));", 1),
            ("auto q = t + m.r(NOPE);", 1),
            ("m.r(1).r(NOPE);", 1),
            ("m.size();", 0),
            ("g_n.size();", 0),
            ("auto n = g_n + 1; n.size();", 0),
            ("float64 n = 1; n.size();", 1),
            ("auto n = 1; n.x;", 1),
        ] {
            assert_eq!(
                count(&format!("{head} template<typename M> void f(M& m, uint64 t) {{ {text} }}")),
                wanted,
                "{text}"
            );
        }
    }

    fn typed(text: &str) -> Typer {
        let ranges = literal_ranges(text).unwrap();
        let literals: Vec<_> = ranges.iter().map(|&(a, b)| (a as u32, b as u32)).collect();
        let mut program = Program::new(Tokens::read(&mask_literals(text, &ranges), text, &literals));
        let library = Library::load();
        index::declare_file(&mut program, &library);
        parse::bodies(&mut program, &library);
        let mut typer = Typer::new(program, library);
        typer.walk();
        typer
    }

    fn refused(head: &str, body: &str, message: &str) {
        assert_eq!(messages(&format!("{head} void q0() {{ {body} }}")), [message], "{body}");
    }

    fn accepted(head: &str, body: &str) {
        assert_eq!(messages(&format!("{head} void q0() {{ {body} }}")), [""; 0], "{body}");
    }

    const OWN: &str = "struct S { int32 f; }; int32 one(int32 a) { return a; } int32 opt(int32 a, int32 b = 1); \
         S get() { return S{1}; }";

    #[test]
    fn own_functions() {
        accepted(OWN, "one(1); opt(1); opt(1, 2); int32 z = get().f; one(get().f);");
        refused(OWN, "one();", "call to `one` passes 0 argument(s), but it takes 1");
        refused(OWN, "opt(1, 2, 3);", "call to `opt` passes 3 argument(s), but it takes 1 to 2");
        refused(OWN, "S x; one(x);", "argument 1 (`a`) of `one` is `S`, but `int32` is wanted");
        refused(OWN, "int32 z = get();", "cannot convert `S` to `int32`");
        refused(OWN, "nope(1);", "there is no function `nope`");
        accepted(OWN, "one(nope_t{});");
    }

    #[test]
    fn packs_need_their_fixed_arguments() {
        let head = "template<typename... Ts> void group(int32 key, Ts... items) { }";
        accepted(head, "group(1); group(1, 2, 3);");
        refused(head, "group();", "call to `group` passes 0 argument(s), but it takes at least 1");
    }

    #[test]
    fn access_of_friends_and_bound_fields() {
        let head = "class L { int32 hid = 0; std::string s; public: int32 seen = 0; };
            struct Z { Z(const int32& x) { } }; void ref(const int32& x) { }";
        for text in [
            "Z z(h.hid);",
            "Z z{h.hid};",
            "const int32& a(h.hid);",
            "const int32& a{h.hid};",
            "auto l = [&a = h.hid]() { };",
            "println(h.s);",
            "ref(true ? h.hid : h.seen);",
        ] {
            assert_eq!(messages(&format!("{head} void f(L& h) {{ {text} }}")), Vec::<String>::new(), "{text}");
        }
        for text in
            ["int32 a = h.hid;", "auto l = [a = h.hid]() { };", "ref(h.hid + 1);", "std::vector<int32> a(h.hid);"]
        {
            assert_eq!(messages(&format!("{head} void f(L& h) {{ {text} }}")).len(), 1, "wrong: {text}");
        }
        let early = "class V; class T { public: int32 peek(V& v); int32 look(V& v); };";
        let peek = "int32 T::peek(V& v) { return v.gold; }";
        for (text, count) in [
            ("class V { int32 gold = 1; friend class T; };", 0),
            ("class V { int32 gold = 1; friend int32 T::peek(V& v); };", 0),
            ("class V { int32 gold = 1; friend class U; };", 1),
            ("class V { int32 gold = 1; };", 1),
        ] {
            assert_eq!(messages(&format!("{early} {text} {peek}")).len(), count, "{text}");
        }
        let coin = "class C { int32 v = 0; friend bool operator<(const C& a, const C& b); };";
        assert!(messages(&format!("{coin} bool operator<(const C& a, const C& b) {{ return a.v < b.v; }}")).is_empty());
        assert_eq!(messages(&format!("{coin} bool less(const C& a, const C& b) {{ return a.v < b.v; }}")).len(), 2);
    }

    #[test]
    fn declarations_in_the_style_of_c() {
        for text in [
            "struct A { int32 static n; }; int32 A::n = 4; int32 f() { return A::n; }",
            "struct A { int32 const static k = 4; }; int32 f() { int32 v[A::k] = {}; return v[0]; }",
            "struct A { static const int32 k = 3; }; const int32 A::k; int32 f() { return A::k; }",
            "typedef enum D { N, E } D, *P, L[2]; int32 f() { L all = {N, E}; P p = all; D d = *p; return d; }",
            "typedef struct { int32 x; } Pt, *Ref; int32 f(Ref p) { Pt q = {1}; return p->x + q.x; }",
            "typedef struct S { int32 x; } *Ref; int32 f(Ref p) { return p->x; }",
            "int32 f() { const struct { int32 a; } t[] = { {1}, {2} }; return t[1].a; }",
            "int32 f() { static const struct { int32 lo, hi; } r = {1, 9}; return r.hi; }",
            "static const struct { int32 lo; } r = {1}; int32 f() { return r.lo; }",
            "struct S { int32 a; }; void f() { S s; s.~S(); S* p = &s; p->~S(); }",
            "template<typename T> void kill(T* p) { p->~T(); } void f() { int32 a = 1; kill(&a); }",
        ] {
            assert_eq!(messages_of_instances(text), Vec::<String>::new(), "{text}");
        }
        for text in
            ["typedef struct { int32 x; } Pt, *Ref; int32 f(Ref p) { return p.x; }", "void f() { const int32 k; }"]
        {
            assert_eq!(messages_of_instances(text).len(), 1, "{text}");
        }
    }

    #[test]
    fn bodies_of_templates_left_out_of_the_choice() {
        let rest = "template<class T> int32 f(const T& t, ...) { return 1; } void g() { f(1.5); }";
        let twins = "template<class T> constexpr bool has_v = sizeof(T) == 1;
            template<class T> std::enable_if_t<has_v<T>, int32> f(const T& t) { return t.size(); }
            template<class T> std::enable_if_t<!has_v<T>, int32> f(const T& t) { return 1; } void g() { f(1.5); }";
        assert_eq!(messages_of_instances(twins), Vec::<String>::new());
        for head in [
            "template<class T> std::enable_if_t<sizeof(T) == 1, int32> f(const T& t)",
            "template<class T> int32 f(const T& t, std::enable_if_t<sizeof(T) == 1>* p = nullptr)",
            "template<class T, class = std::void_t<decltype(T().size())>> int32 f(const T& t)",
            "template<class T> auto f(const T& t) -> decltype(t.size())",
            "template<class T> typename T::value_type f(const T& t)",
            "template<class T> int32 f(const T& t) requires requires { t.size(); }",
            "template<class T> requires (sizeof(T) == 1) int32 f(const T& t)",
            "template<class T> concept Sized = requires(T t) { t.size(); }; template<Sized T> int32 f(const T& t)",
        ] {
            let text = format!("{head} {{ return t.size(); }} {rest}");
            assert_eq!(messages_of_instances(&text), Vec::<String>::new(), "{text}");
        }
        assert_eq!(
            messages_of_instances("template<class T> int32 f(const T& t) { return t.size(); } void g() { f(1.5); }")
                .len(),
            1
        );
    }

    #[test]
    fn values_added_by_a_later_declaration() {
        let decls = "int32 f(int32 a, int32 b, int32 c = 1); int32 f(int32 a, int32 b = 1, int32 c);";
        for (call, count) in [("f(1)", 0), ("f(1, 2)", 0), ("f()", 1), ("f(1, 2, 3, 4)", 1)] {
            let text = format!("{decls} void g() {{ {call}; }} int32 f(int32 a, int32 b, int32 c) {{ return a; }}");
            assert_eq!(messages(&text).len(), count, "{text}");
        }
    }

    #[test]
    fn results_of_own_assignments() {
        for (text, count) in [
            ("struct S { void operator+=(int32 a) { } }; void f(S& s) { return s += 1; }", 0),
            ("struct S { void operator=(int32 a) { } }; void f(S& s) { return s = 1; }", 0),
            ("struct S { S& operator+=(int32 a) { return *this; } }; void f(S& s) { return s += 1; }", 1),
            ("struct S { int32 a; }; void f(S& s, S& t) { return s = t; }", 1),
        ] {
            assert_eq!(messages(text).len(), count, "{text}");
        }
    }

    #[test]
    fn library_calls_with_several_ways() {
        for text in [
            "void f(int64 n) { std::string x(\"a\", n, n); }",
            "void f(std::wstring& o, int64 n) { std::wstring x{std::move(o), n}; }",
            "struct C { operator const char*() const { return \"a\"; } }; void f(std::optional<std::string>& o, C c) { o.value_or(c); }",
        ] {
            assert_eq!(messages(text), Vec::<String>::new(), "{text}");
        }
        assert_eq!(messages("void f() { std::string s{1, 2.5, 3}; }").len(), 1);
    }

    #[test]
    fn friends_of_derived_classes() {
        let base = "struct B { protected: int32 v = 1; int32 g() { return v; } private: int32 p = 1; };";
        for (text, count) in [
            ("struct D : B { friend int32 peek(D& d); }; int32 peek(D& d) { return d.v; }", 0),
            ("struct D : B { friend int32 peek(D& d); }; int32 peek(D& d) { return d.g(); }", 0),
            ("struct D : B { friend int32 peek(D* d) { return d->v; } };", 0),
            ("struct D : B { friend bool operator==(const D& a, const D& b) { return a.v == b.v; } };", 0),
            ("struct M : B { }; struct D : M { friend int32 peek(D& d); }; int32 peek(D& d) { return d.v; }", 0),
            ("struct D : B { friend int32 peek(D& d); }; int32 peek(D& d) { return d.p; }", 1),
            ("struct D : B { friend struct F; }; struct F { int32 peek(D& d) { return d.v; } };", 1),
            ("class D : protected B { friend class F; }; struct F { int32 peek(D& d) { return d.v; } };", 1),
            ("class D : B { friend class F; }; struct F { int32 peek(D& d) { return d.v; } };", 0),
            ("class D : B { friend struct F; }; struct F { struct G { int32 peek(D& d) { return d.g(); } }; };", 0),
            ("class D : B { friend class F; }; struct E : D { }; struct F { int32 peek(E& e) { return e.v; } };", 0),
            ("struct M : B { }; class D : M { friend class F; }; struct F { int32 peek(D& d) { return d.v; } };", 0),
            ("class D : B { friend class F; }; struct G { int32 peek(D& d) { return d.v; } };", 1),
            ("struct D : B { }; int32 peek(D& d) { return d.v; }", 1),
        ] {
            assert_eq!(messages(&format!("{base} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn friends_named_by_a_template_parameter() {
        for (text, count) in [
            ("template<typename T> class S { friend T; int32 v = 1; }; struct A { S<A> s; int32 f() { return s.v; } };", 0),
            ("template<typename T> class S { friend T; int32 v = 1; }; struct D : S<D> { int32 f() { return v; } };", 0),
            ("template<typename T, typename U> class S { friend U; void go() { } }; struct A { S<int32, A> s; void f() { s.go(); } };", 0),
            ("template<typename T> class S { int32 v = 1; }; struct A { S<A> s; int32 f() { return s.v; } };", 1),
        ] {
            assert_eq!(messages(text).len(), count, "{text}");
        }
    }

    #[test]
    fn copies_in_nested_lambdas() {
        for (text, count) in [
            ("void f() { int32 n = 0; auto a = [n] { auto b = [n]() mutable { n++; }; }; }", 0),
            ("void f() { std::vector<int32> n; auto a = [=] { auto b = [=]() mutable { n.push_back(1); }; }; }", 0),
            ("void f() { int32 n = 0; auto a = [n] { auto b = [&n] { n++; }; }; }", 1),
            ("void f() { int32 n = 0; auto a = [n] { n++; }; }", 1),
        ] {
            assert_eq!(messages(text).len(), count, "{text}");
        }
    }

    #[test]
    fn constant_pointers_beside_plain_ones() {
        for text in [
            "struct B { }; struct D : B { }; void h(const B* p) { } void h(B* p) { } void f(D* p, const D* q) { h(p); h(q); }",
            "void h(const void* p) { } void h(void* p) { } void f(int32* p, const int32* q) { h(p); h(q); }",
        ] {
            assert_eq!(messages(text), Vec::<String>::new(), "{text}");
        }
    }

    #[test]
    fn library_operands_with_operators_of_the_script() {
        let own = "namespace n { std::string operator*(const std::string& s, int32 k) { return s; }";
        for (text, count) in [
            (format!("{own} std::string f(std::string s) {{ return s * 2; }} }}"), 0),
            (format!("{own} }} using namespace n; void f(std::string s) {{ s * 2; }}"), 0),
            (format!("{own} }} using n::operator*; void f(std::string s) {{ s * 2; }}"), 0),
            ("namespace n { struct A { }; A operator*(const A& a, A k) { return a; } } void f(std::string s) { s * 2; }".into(), 1),
            ("struct N { operator std::string() const { return \"a\"; } }; void f(std::string s, N n) { s += n; }".into(), 0),
            ("struct W { operator vec2() const { return vec2(1, 2); } }; void f(vec2 v, W w) { v += w; v = v + w; }".into(), 0),
            ("struct N { }; void f(std::string s, N n) { s += n; }".into(), 1),
            ("void f(std::error_code c) { bool b = c != std::errc::invalid_argument; }".into(), 0),
        ] {
            assert_eq!(messages(&text).len(), count, "{text}");
        }
    }

    #[test]
    fn private_texts_as_operands() {
        let class = "class C { std::string s; int32 n = 0; };";
        for (text, count) in [
            ("bool operator==(const C& a, const C& b) { return a.s == b.s; }", 0),
            ("bool f(const C& a, const C& b) { return a.s < b.s; }", 0),
            ("bool f(const C& a, const C& b) { return a.n == b.n; }", 2),
            ("void f(const C& a) { std::string t = a.s + \"a\"; }", 1),
        ] {
            assert_eq!(messages(&format!("{class} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn returned_owners_of_derived_classes() {
        let classes = "struct N { virtual int32 run() = 0; }; struct C : N { }; struct O { };
            struct S : C { int32 run() override { return 1; } }; using P = std::unique_ptr<N>;";
        for (text, count) in [
            ("P f() { auto a = std::make_unique<S>(); return a; }", 0),
            ("std::unique_ptr<C> f() { auto a = std::make_unique<S>(); return a; }", 0),
            ("P f(std::unique_ptr<S> a) { return a; }", 0),
            ("P f(std::unique_ptr<S> a) { return std::move(a); }", 0),
            ("std::shared_ptr<N> f() { auto a = std::make_shared<S>(); return a; }", 0),
            ("P f() { return std::make_unique<O>(); }", 1),
            ("std::shared_ptr<O> f() { return std::make_shared<S>(); }", 1),
        ] {
            assert_eq!(messages(&format!("{classes} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn declarations_the_parser_reads_in_part() {
        for text in [
            "void f() { struct { int32 a; } const list[] = { {1}, {2} }; for (const auto& one : list) { int32 k = one.a; } }",
            "void f() { struct { int32 a; } static list[2]; list[0].a = 1; }",
            "void f() { struct P { int32 a; } const one = {1}, *two = &one; int32 k = one.a + two->a; }",
            "void f() { enum { A, B } const kind = A; int32 k = kind; }",
            "struct { int32 a; } const g_list[] = { {1} }; void f() { int32 k = g_list[0].a; }",
            "void f() { int32 (a)(6); int32 (b){a}; int32 (c) = b; int32 k = a + b + c; }",
            "template<bool B> struct A { bool v = B; }; void f() { A<(1 > 0) && (2 > 1)> a; a.v = false; }",
            "template<int32 N> struct A { int32 v = N; }; constexpr int32 K = 2; void f() { A<K < 3 ? 1 : 2> a; a.v = 1; }",
            "struct A { int32 f(int32 (x)); }; int32 A::f(int32 (x)) { return x; } void g() { A().f(2); }",
            "struct A { int32 (x)(int32 a) { return a; } int32 h() { return x(1); } }; void g() { A a; a.h(); a.x(2); }",
            "struct A { int32 h() { return 1; } }; int32 (g)(int32 a, int32 b) { return A().h() + g(a, b); }",
            "struct S { int32 n = 1; static int32 m(S& s) { int32 S::*p = &S::n; return s.*p; } };",
            "void f() { int32 r = 0; for (int32 i = 0; bool ok = i < 3; ++i) { r += ok; } bool ok = true; r += ok; }",
            "struct S { }; void f() { S (*p){nullptr}; S (*q); q = p; }",
            "int32 list[3]; void f() { int32 (&r)[3]{list}; r[0] = 1; }",
            "void f() { int32 a = 1; defer -a; }",
            "struct S { struct interface { int32 a = 1; }; interface own; }; void f(S s) { s.own.a = 2; }",
            "enum F { X, Y }; struct A { friend enum F pick(const A& a, enum F b) { return b; } }; void f(A a) { pick(a, Y); }",
            "struct S { S() { } S(int32 a, int32 b) { } }; void f() { S a({1, 2}); S({1, 2}); }",
            "struct S { virtual int32 f() { return 1; } int32 v = 1; }; S a; S b{a};",
            "constexpr int32 N = 2; template<int32 M> struct V { int32 v = M; }; int32 f(V<N >= 1> a, int32 n) { return n; }
                void g() { V<N >= 1> a; f(a, 1); }",
            "struct N { int32 left = 0; int32 right = 0; void go(bool c) { int32&& s = c ? left : right; int32&& t = left; } };",
            "void f() { std::wstring j = std::join({L\"x\", L\"y\"}, L\"/\"); }",
            "void g(float32& x) { } void f() { auto z = lerp(1.0f, 2.0f, 0.5f); g(z); }",
            "auto f(float32 x, uint8 n) { if (n == 0) return 1.0; return std::pow(x, n); }",
            "template<class T> T big(T a, T b) { return a; } void f(int64 a) { big(a < 0 ? 0 : a, 5); }",
            "(int64, int64) min(int64 x, int64 y) { return (x, y); } void g() { auto (a, b) = min(1, 2); int64 c = a + b; }",
            "(int64, int64) get() { return (1, 2); } void g() { int64 a; int64 b; (a, b) = get(); }",
            "struct A { int64 n = 1; property int64 p { get { return n; } } }; void g(A& a) { auto y = a.p; std::max(y, 2); }",
            "template<bool B> struct D { int32 v = B; }; void f() { D<true && true> c; c.v = 1; }",
            "template<class T> struct B { T v; int32 n() { return v.size(); } }; template<> int32 B<int32>::n() { return v; }
                void f() { B<int32> b; b.n(); }",
            "namespace z { struct I { }; bool operator<(const std::vector<I>& a, const std::vector<I>& b) { return true; } }
                void f(std::vector<z::I> a) { bool b = a < a; }",
            "void f() { enum { a = 1 }; int32 (*h)() = [] { return a; }; }",
            "template<class T> int32 g(T k) { { int32 x = 1; } return x; } void f() { bool b = noexcept(g(1)); }",
        ] {
            assert_eq!(messages(text), Vec::<String>::new(), "{text}");
        }
        for (text, count) in [
            ("struct S { int32 n = 1; static int32 m() { return n; } };", 1),
            ("void f() { int32 (a)(6); nope = a; }", 1),
        ] {
            assert_eq!(messages(text).len(), count, "{text}");
        }
    }

    #[test]
    fn templates_that_see_no_type_for_an_argument() {
        let head = "delegate std::string say_t(int64 x); template<class T> void both(T a, T b) { }
            struct A { int64 num = 1; property int64 prop { get { return num; } set { num = USE; } } };";
        for (value, text, count) in [
            ("value", "std::max(a.prop, 9);", 0),
            ("value", "std::clamp(a.prop, 0, 9);", 0),
            ("value", "both(a.prop, 1);", 0),
            ("value", "both(a.prop + 1, 1);", 0),
            ("value", "auto y = a.prop; std::max(y, 2);", 0),
            ("value", "both(d(1), \"a\");", 0),
            ("value", "int64 k = 1; std::exchange(k, a.prop);", 0),
            ("std::clamp(value, 0, 9)", "", 0),
            ("std::min(value, 5)", "", 0),
            ("value", "println(a.prop);", 1),
            ("value", "std::max(a.num, 9);", 1),
            ("value", "both(a.num, 1);", 1),
        ] {
            let head = head.replace("USE", value);
            let found = messages(&format!("{head} void f(A& a, say_t d) {{ {text} }}"));
            assert_eq!(found.len(), count, "{value} {text} {found:?}");
        }
    }

    #[test]
    fn operators_called_by_name() {
        let space = "namespace c { struct N { int32 v; }; N operator-(const N& a, const N& b) { return a; } }";
        assert_eq!(messages(&format!("{space} void f(c::N a) {{ c::N b = operator-(a, a); }}")), [""; 0]);
        assert_eq!(messages("void f() { operator_x(1); }"), ["there is no function `operator_x`"]);
    }

    #[test]
    fn values_read_through_a_pointer_in_a_cast() {
        let head = "struct P { int32 x = 1; int32* q = nullptr; };";
        for text in [
            "int64 f(P* p) { int64 a(int64(*p->q)); a += 1; return a; }",
            "int64 f(P s) { int64 a(int64(*s.q)); a = 1; return a; }",
            "int64 f(int32* p) { int64 a(int64(*p + 1)); a = 1; return a; }",
            "void g(int64(*call)(int32), int64(*list)[2], int64(*one)) { } int64 f(int64(*p)(int32)) { return p(1); }",
        ] {
            assert_eq!(messages(&format!("{head} {text}")), Vec::<String>::new(), "{text}");
        }
        let one = "template<class T> requires (sizeof(T) == 4) && requires(T a) { a + a; } int32 f(T a) { return 1; }";
        let other = one.replace('4', "8");
        assert_eq!(messages(&format!("{one} {other}")), Vec::<String>::new());
    }

    #[test]
    fn static_methods_beside_others_of_the_name() {
        let class = "struct W { void put(const std::string& a) { }
            static int32 put(std::string p, const std::string& n) { return 1; } };";
        for (text, count) in [
            ("void f() { int32 k = W::put(\"a\", std::string(\"a\")); }", 0),
            ("int32 f(bool b) { return b ? 1 : W::put(\"a\", std::string(\"a\")); }", 0),
            ("void f(W w) { int32 k = w.put(\"a\"); }", 1),
        ] {
            assert_eq!(messages(&format!("{class} {text}")).len(), count, "{text}");
        }
    }

    #[test]
    fn objects_made_from_a_moved_one() {
        let class = "struct A { int32 v = 1; A() { } A(int32 a, int32 b) { } };";
        for text in [
            "void f() { A a; A b(std::move(a)); auto c = A(std::move(b)); A* d = new A(std::move(c)); }",
            "struct E { A k; E(A n) : k(std::move(n)) { } };",
            "struct D : A { D(A a) : A(std::move(a)) { } };",
            "void f(std::vector<A>& l, std::unique_ptr<A> p) { A b(std::move(l[0])); A c(std::move(*p)); }",
        ] {
            assert_eq!(messages(&format!("{class} {text}")), Vec::<String>::new(), "{text}");
        }
        assert_eq!(messages(&format!("{class} void f() {{ A a(1); A b(1, 2, 3); }}")).len(), 2);
    }

    #[test]
    fn vectors_times_numbers() {
        for name in ["vec2", "vec3", "vec4"] {
            for (text, count) in [("v * f", 1), ("v * 2.0f", 1), ("v * d", 0), ("v * 2.0", 0), ("v * 2", 1)] {
                let text = format!("void f({name} v, float32 f, float64 d) {{ auto r = {text}; }}");
                assert_eq!(messages(&text).len(), count, "{text}");
            }
        }
    }

    #[test]
    fn mixed_numbers_in_library_functions() {
        accepted("", "float32 a = 1.0f; float64 b = 2.0; std::pow(a, 2); std::pow(a, b); pow(a, 2); std::atan2(a, b);");
        accepted("", "float32 a = 1.0f; float64 b = 2.0; std::fmod(a, b); std::hypot(b, 1);");
        refused("", "uint64 a = 1; abs(a);", "call to `abs` is ambiguous: more than one overload fits equally well");
    }

    #[test]
    fn methods_of_the_host() {
        accepted("", "vec2 v; v.add(v); println(\"a\");");
        refused("", "vec2 v; v.add();", "call to `vec2.add` passes 0 argument(s), but it takes 1");
        refused("", "later(1); auto later = [](int32 a) { };", "there is no function `later`");
    }

    #[test]
    fn functions_after_the_call_and_in_other_namespaces() {
        let later = "void f(int32 a) { } void q1() { f(1, 2); } void f(int32 a, int32 b) { }";
        accepted(later, "");
        accepted("int32 f(int64 a) { return 1; } void q1() { f(1); } int32 f(float64 a) { return 1; }", "");
        accepted(
            "struct P { }; void put(const P& p) { } namespace n { void put(int32 a) { } void g(P p) { put(p); } }",
            "",
        );
        accepted("struct A { void set(int32 a, int32 b); }; void A::set(int32 a, int32 b = 0) { }", "A a; a.set(1);");
        accepted("void h(int32 a = nope()) { }", "");
    }

    #[test]
    fn later_functions_help_only_with_another_count() {
        let head = "void a(int32 x) { }";
        assert_eq!(
            messages(&format!("{head} void use() {{ a(\"t\"); }} void a(const char* x) {{ }}")),
            ["argument 1 (`x`) of `a` is a string literal, but `int32` is wanted"]
        );
        accepted("void a(int32 x) { a(x, 1); } void a(int32 x, int32 y) { }", "");
        let one = "void g(int32 a) { }";
        let two = "void g(int32 a, int32 b) { }";
        for text in [
            format!("namespace n {{ {one} }} void f() {{ n::g(1, 2); }} namespace n {{ {two} }}"),
            format!("namespace a::b {{ {one} }} void f() {{ a::b::g(1, 2); }} namespace a::b {{ {two} }}"),
            format!("namespace n {{ {one} }} namespace m = n; void f() {{ m::g(1, 2); }} namespace n {{ {two} }}"),
            format!("namespace a {{ inline namespace v {{ {one} }} }} void f() {{ a::g(1, 2); }} namespace a {{ {two} }}"),
            format!("namespace {{ {one} }} void f() {{ g(1, 2); }} namespace {{ {two} }}"),
            format!("namespace m {{ {two} }} namespace n {{ {one} }} void f() {{ n::g(1, 2); }} namespace n {{ using m::g; }}"),
        ] {
            accepted(&text, "");
        }
        let nearer = format!("{one} namespace n {{ void f() {{ g(1, 2); }} {two} }}");
        assert_eq!(messages(&nearer), ["call to `g` passes 2 argument(s), but it takes 1"]);
        for (behind, given, wanted) in
            [(one.replace("int32 a", "const char* a"), "\"x\"", None), (two.to_string(), "1, 2, 3", Some("1 to 2"))]
        {
            let text = format!("namespace n {{ {one} }} void f() {{ n::g({given}); }} namespace n {{ {behind} }}");
            let wanted = wanted
                .map_or("argument 1 (`a`) of `n::g` is a string literal, but `int32` is wanted".to_string(), |count| {
                    format!("call to `n::g` passes 3 argument(s), but it takes {count}")
                });
            assert_eq!(messages(&text), [wanted]);
        }
    }

    #[test]
    fn library_classes_with_an_answer() {
        let own = "struct A { int32 x; }; enum class K { a };";
        refused("", "std::string s; auto z = s();", "`s` is `std::string` and cannot be called");
        refused("", "std::string s; bool z = s == 'a';", "no `==` for `std::string` and `char`");
        refused(
            "",
            "std::deque<int32> a; std::deque<int32> b; bool z = a == b;",
            "no `==` for `std::deque<int32>` and `std::deque<int32>`",
        );
        refused(
            "",
            "std::vector<int32> v(\"a\");",
            "no overload of `std::vector<int32>` takes arguments of these types",
        );
        refused(own, "std::string s(K::a);", "no overload of `std::string` takes arguments of these types");
        accepted("", "std::string s; s = 5; s = 'a'; s += 1.5; std::string t(3, 5); bool z = s == nullptr;");
        accepted("", "std::optional<int32> o; bool z = o == \"a\"; std::vector<int32> v(1.5);");
        accepted("void take(std::initializer_list<int32> l) { }", "take({1, 2}); std::vector<int32> v{1, 2};");
    }

    #[test]
    fn library_classes_without_an_answer() {
        accepted("", "std::error_code t; std::error_code u; auto z = t < u;");
        let own = "enum class K { a, b }; struct M { K k; M() : k(1) { } };";
        accepted(own, "K k[2] = {1};");
        refused(own, "K k = 1;", "cannot convert `int32` to `K`");
        accepted("enum class K { a };", "vec2 t; bool a = t == K::a; auto b = t + \"a\"; auto c = t - 5;");
        accepted("bool operator==(const std::error_code& a, int32 b) { return true; }", "std::error_code e; e == 5;");
        accepted("", "std::string s; s.append(\"a\", 1, 1);");
        accepted("int32 one(int32 a) { return a; } void h(int32 x, int32 y = one(1, 2)) { }", "");
        accepted("", "std::pair<const char*, int64> p(\"a\", 1);");
        refused("", "std::vector<int32> v; std::string z = *v.begin();", "cannot convert `int32` to `std::string`");
    }

    #[test]
    fn values_for_an_enum_field() {
        let field = |rest: &str| format!("enum class K {{ a }}; enum E {{ e_a }}; struct A {{ int32 x; }}; {rest}");
        for text in
            ["struct M { K k; M() : k(1) { } };", "struct M { K k = 1; };", "struct M { E k; M() : k(K::a) { } };"]
        {
            accepted(&field(text), "");
        }
        accepted(&field("struct M { K k; };"), "M m{1}; K k[2] = {nullptr}; K one{e_a};");
        refused(&field("struct M { K k; M() : k(\"a\") { } };"), "", "cannot convert a string literal to `K`");
        refused(&field("struct M { E k = nullptr; };"), "", "cannot convert `nullptr` to `E`");
        refused(&field("struct M { K k; };"), "M m{A{1}};", "cannot convert `A` to `K`");
        refused(&field(""), "K k = nullptr;", "cannot convert `nullptr` to `K`");
        refused(&field(""), "K k{1.5};", "`float64` does not fit `K` in braces without loss; cast it");
    }

    #[test]
    fn numbers_and_texts_as_fields() {
        let own = "enum class K { a }; struct A { int32 x; };";
        for text in [
            "struct M { int32 k; M() : k(K::a) { } };",
            "struct M { float64 k = K::a; };",
            "struct M { bool k = nullptr; };",
            "struct M { std::string k; M() : k(A{1}) { } };",
        ] {
            accepted(&format!("{own} {text}"), "");
        }
        refused(&format!("{own} struct M {{ int32 k; M() : k{{K::a}} {{ }} }};"), "", "cannot convert `K` to `int32`");
        refused(own, "int32 k = K::a;", "cannot convert `K` to `int32`");
    }

    #[test]
    fn elements_and_the_functions_over_them() {
        let own = "struct A { int32 x; }; enum class K { a }; std::vector<int32> v; std::vector<A> all;";
        accepted(own, "std::find(v.begin(), v.end(), \"a\"); std::accumulate(v.begin(), v.end(), std::string());");
        accepted(own, "std::find_if(v.begin(), v.end(), [](int64 a) { return true; });");
        accepted(
            "struct A { int32 x; bool operator<(const A& o) const { return x < o.x; } };",
            "std::vector<A> v; std::sort(v.begin(), v.end());",
        );
        refused(own, "std::sort(all.begin(), all.end());", "no `<` for `A` and `A`");
        refused(own, "std::map<A, int32> m; A a; m[a] = 1;", "no `<` for `A` and `A`");
        refused(own, "std::find(v.begin(), v.end(), K::a);", "no `==` for `int32` and `K`");
        refused(own, "std::accumulate(v.begin(), v.end(), A{1});", "no `+` for `A` and `int32`");
        refused(
            own,
            "std::find_if(v.begin(), v.end(), []() { return true; });",
            "the condition is called with 1 element, but it takes 0 argument(s)",
        );
        refused(own, "auto r = std::max(A{1}, A{2});", "no `<` for `A` and `A`");
    }

    #[test]
    fn pointers_in_lists() {
        let own = "struct A { int32 x; }; enum class K { a }; int64 n = 1; void take(std::vector<int32*> v) { }              std::vector<int32*> made() { return {1, 2}; } struct M { int32* p; std::vector<int32*> v = {1}; }; using v_t = std::vector<int32*>; struct O { int32* p; };";
        for body in [
            "std::vector<int32*> v = {1};",
            "std::vector<int32*> v = {\"a\", 5};",
            "std::vector<int32*> v = {K::a}; v = {n};",
            "std::vector<A*> v = {1, 2}; std::set<int32*> s = {1}; std::deque<int32*> d = {\"a\"};",
            "bool b[2] = {nullptr}; take({1, 2}); std::vector<std::vector<int32*>> w = {{1}}; v_t t = {\"a\"};",
        ] {
            accepted(own, body);
        }
        refused(
            own,
            "std::vector<int32*> v = {A{1}};",
            "no overload of `std::vector<int32*>` takes arguments of these types",
        );
        refused(
            own,
            "std::vector<bool> v = {nullptr};",
            "no overload of `std::vector<bool>` takes arguments of these types",
        );
        for body in
            ["int32* p{1};", "int32* p = {1};", "int32* r[2] = {1};", "O m{1};", "std::array<int32*, 2> r = {1};"]
        {
            refused(own, body, "cannot convert `int32` to `int32*`");
        }
        refused("struct M { int32* p; M() : p{1} { } };", "", "cannot convert `int32` to `int32*`");
    }

    #[test]
    fn values_nobody_looks_at() {
        for text in [
            "void f(const char*& p = static_cast<char*>(nullptr)) { }",
            "bool f(vec2&& p = std::vector<vec2>{vec2(3.0, 1.0)}[0]) { return true; }",
            "struct Z { std::string s = 2; Z(std::string a) : s(a) { } };",
            "struct A { int32 x; virtual ~A() { } }; void f(const nope_t& n) { A* a = new A(n.a); }",
            "namespace n { namespace a { int64 p(int64 v) { return 1; } } namespace b { int64 p(float64 v) { return 2; } } \
             using namespace a; using namespace b; } using namespace n; int64 f() { int64 i = 1; return p(i) + p(1.5); }",
            "std::pair<int32, int32> f(std::pair<int32, int32>& p) { return std::pair<int32, int32>(p->first, 1); }",
            "int32 f() { return [](int32 a, int32 b) { return a; }(1); }",
            "struct Z { std::string s; bool f() { return std::optional<std::string>(this.s).has_value(); } };",
            "void f() { try { throw std::string(\"a\"); } catch (const std::string& e) { e = e; } }",
            "int32 g(int32 a) { return a; } void f() { int32 t[2]; t[0] = g; std::vector<int32> v(2); v[0] = g; }",
            "void n() { } struct Z { int32 t = n(); }; struct Y { int32 t; }; void f() { Y y{n()}; }",
            "void f() { int32* p = new int64[4]; }",
            "template<typename T> struct S { T v; explicit(sizeof(T) > 4) S(T a) : v(a) { } }; void f() { S<int32> s = 5; }",
            "namespace n { struct S { int64 a = 1; }; int64 normal(const S& s) { return s.a; } } int64 f() { n::S s; return normal(s); }",
            "(int64, bool) g() { return (1, true); } void f() { auto (a, b) = g(); g(); }",
            "void f() { auto l = (int64 x) => x * x; }",
            "void f(float32 x) { uint32 s = std::bit_cast<uint32>(-3.14f) >> 31; uint32 t = static_cast<uint32>(x); }",
            "int64 f() { return 0; defer { nope(1); } }",
            "struct S { int32 f; }; void f(S s, std::vector<int32> v) { std::vector<int32> t(2, s->f); v.push_back(s->f); }",
            "struct A { int32 a; }; void f(A* p) { A r(*p); new A(*p); A q{*p}; A s(std::move(*p)); }",
            "void f(int32 i) { std::string z = match (i) { 1 => \"a\", _ => \"b\" }; auto y = match (i) { 1 => \"a\", _ => \"b\" }; }",
            "void f(std::string s) { s.insert(0, \"a\"); s.insert(0, 1, 'a'); }",
            "namespace a { int32 n = 1; int32 f() { return 1; } } namespace b { int32 n = 2; } using namespace a; int32 g() { return n + f() + b::n; }",
            "namespace a { int32 f(); } namespace a { int32 f() { return 1; } } using namespace a; void g() { f(); }",
            "void f(std::string s) { const auto& r = std::move(s); auto& t = \"a\"; }",
            "enum class K { a }; void f() { std::vector<K> v = {K::a}; std::vector<K> w{{1}, {2}}; }",
            "struct S { std::vector<int32> m; }; void f(S& s) { s->m[0] = 1; }",
            "std::string f(std::string s) { return format(\"{}\", s); }",
            "struct A { int32 a; }; void f() { auto z = std::make_unique<A>(nullptr); }",
            "struct A { bool a; }; void f(A* p) { auto z = std::make_unique<A>(p); }",
            "struct A { std::string a; }; void f() { auto z = std::make_unique<A>(\"a\"); }",
            "struct Q { Q(const std::string& x) { } }; void f() { auto z = std::make_unique<Q>(\"a\"); }",
            "void f() { auto l = []() { return 1; }; auto z = l == 1; bool y = 1 != l; }",
            "struct M { int32 raw[4]; }; void f(M& g) { int32 k = 0; k = g->raw[0]; }",
            "template<typename T> struct N { }; template<> struct N<int32> { void m() { nope(); } }; void f() { N<bool> n; }",
            "void f(bool b) { auto z = b ? 0 : \"a\"; }",
            "void f(bool b) { auto z = b ? false : \"a\"; }",
            "void f(bool b, int32* p) { auto z = b ? (0) : p; }",
            "struct A { int32 a; }; void f(A& a) { std::vector<A> v; v.emplace_back(a); }",
            "struct Z { template<typename T> Z(T x) { } }; void f() { Z z = []() { return 1; }; }",
            "struct Z { Z(std::function<int32()> x) { } }; void f() { Z z = []() { return 1; }; }",
            "void f(std::string s) { for (std::string line : split(s, \"a\")) { } }",
            "namespace n { struct S { int64 a; }; int64 get_a(S s) { return s.a; } } int64 f() { n::S s; return get_a(s); }",
            "namespace n { inline namespace v { struct S { int64 a; }; } int64 get_a(S s) { return s.a; } } int64 f() { n::S s; return get_a(s); }",
            "namespace n { struct S { int64 a; }; inline namespace v { int64 get_a(S s) { return s.a; } } } int64 f() { n::S s; return get_a(s); }",
            "auto g_g = [](auto x) { return x; }; void f() { g_g(); g_g(1, 2); }",
            "void f() { auto g = [](auto x, auto... y) { return x; }; g(); }",
            "void f() { auto l = (int64& x) => 1; auto k = (auto x) => 1; }",
            "void f(uint32 u, bool b) { int64 r{u}; uint8 k{b}; int32 c{'a'}; uint64 z{static_cast<int64>(1)}; }",
            "void f() { const int64 c = 1; uint64 r{c}; uint64 q{sizeof(c)}; }",
            "struct A { int32 a; }; A f(A* p) { return A(p); }",
            "struct S { int32 f; }; void f(S s) { std::tuple<int32, int32> t(s->f, 1); }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f() { S s; auto l = [=]() mutable { return s.p; }; }",
            "enum class K { a }; void f() { std::array<K, 2> v = {1, 2}; K w[2] = {1, 2}; }",
            "void f() { auto g = [](auto... a) { return 1; }; g(); auto h = [](auto a = 1) { return a; }; h(); }",
            "struct V { virtual ~V() { } int32 v; }; struct Z { V v{V()}; }; void f() { auto v = V{V()}; V* p = new V{V()}; V w(v); }",
            "void h(const char* t = 5) { } void k(int32* t = 5) { }",
            "struct g { }; template<typename T> T g(const T& a, int32 b = 1) { return a; } void f() { g(); }",
            "void f() { struct L { int32 x = {{1}}; }; }",
            "void f() { std::shared_ptr<int64> p; std::shared_ptr<const int64> q = p; }",
            "constexpr int32 n(int32 a) { return a; } void f() { int64 o[n(2)] = {}; o[0]++; const int64 p[n(2)] = {1, 2}; o[1] = p[1]; }",
            "int32 g[2][3]; void h(const int32* a) { } void f() { h(&g[0][1]); h(g[1]); }",
            "void f(std::vector<int32> v) { std::vector<int32> t = v[0]; }",
            "delegate void d_t(); void f(std::string s) { auto l = [s]() -> d_t { return s; }; }",
            "struct Z { std::vector<vec2>& a() & { return v; } const std::vector<vec2>& a() const& { return v; }              std::vector<vec2> v; }; void f() { Z z; z.a(1)[0] = vec2(); }",
            "struct Z { void h(const int32& t = nullptr) { } void k(int32& t = 1.5f * 2) { } };",
            "struct Z { void h(int32* const& t = 5) { } void k(const std::string& t = nullptr) { } };",
            "struct P { int64 v; property int64 p { get { return v; } } }; template<typename T> T g(T a) { return a; }              void h(int64 a) { } void f(P p) { g<int64>(p.p); h(p.p); int64 a = p.p; g(a); std::abs(p.p); std::min(a, p.p); }",
            "struct A { int32 x; }; delegate void d_t(A a); struct Z { d_t d; }; void f(Z z) { z.d(std::vector<A>()); }",
        ] {
            assert_eq!(messages(text), [""; 0], "{text}");
        }
        for text in [
            "struct Z { std::string s = 2; Z(std::string a) : s(a) { } Z() { } };",
            "struct Z { std::string s = 2; };",
            "struct P { int64 v; property int64 p { get { return v; } } }; void f(P p) { std::min(p.p, p.p); }",
            "struct P { int64 v; property int64 p { get { return v; } } }; void f(P p) { std::make_pair(p.p, 1); }",
            "struct Z { std::string s = 2; Z() = default; Z(int32 a) : s(\"a\") { } };",
            "void f(const vec2& v = 1.0 * vec2(3.0, 2.25)) { }",
            "struct Z { void h(const int32& t = \"a\") { } };",
            "int32 g(int32 a) { return a; } struct Z { int32 t = g; };",
            "void n() { } void f() { int32 t[2]; t[0] = n(); }",
            "void f() { int32* p = new int64(4); }",
            "void f(int32 v) { std::vector<int32> t = v; }",
            "struct S { int32 f; }; void f(S s) { std::vector<int32> t(s->f); }",
            "struct S { int32 f; }; void f(S s) { std::string t(s->f, 'a'); }",
            "struct S { int32 f; }; void f(S* s, std::vector<int32> v) { v.resize(s.f); }",
            "struct A { int32 a; }; void f(A* p) { A r(p); }",
            "struct A { int32 a; }; void f(std::string s) { new A(s); }",
            "struct A { private: int32 a; }; void f(A* p) { A r{*p}; }",
            "struct V { virtual ~V() { } int32 v; }; V f() { return {V()}; }",
            "void f(std::string s) { auto& r = std::move(s); }",
            "void f() { auto& r = std::make_pair(1, 2).first; }",
            "void f(int64 i) { uint64 r{i}; }",
            "void f(std::string s) { s.insert(0, 'a'); }",
            "int64 f() { defer { nope(1); } return 0; }",
            "void f() { uint32 s = reinterpret_cast<uint32>(-3.14f) >> 31; }",
            "struct S { std::vector<int32> m; }; void f(S& s) { s->m.push_back(0); }",
            "void f(std::string s) { std::string z = split(s, \"a\"); }",
            "struct A { int32 a; }; void f(std::string s) { auto z = std::make_unique<A>(s); }",
            "struct A { int32 a; int32 b; }; void f(std::string s) { auto z = std::make_unique<A>(1, s); }",
            "struct A { int32 a; }; struct Z { A a; }; void f() { auto z = std::make_unique<Z>(nullptr); }",
            "struct B { int32 b; }; struct Q { Q(const std::string& x) { } }; void f(B b) { auto z = std::make_unique<Q>(b); }",
            "void f() { auto l = []() { return 1; }; auto z = l / 1; }",
            "template<typename T> struct N { }; template<> struct N<int32> { void m() { nope(); } }; void f() { N<int32> n; }",
            "struct A { int32 a; }; void f(bool b, A* p, int32 i) { auto z = b ? i % 2 : p; }",
            "struct Q { Q(int32 x) { } }; void f(std::string s) { auto z = std::make_shared<Q>(s); }",
            "struct Q { Q(int32 x) { } }; void f() { std::vector<Q> v; v.emplace_back(\"a\"); }",
            "struct Z { Z(const char* x) { } }; void f() { Z z = []() { return 1; }; }",
            "enum class K { a }; void f() { std::vector<K> v{1, 2}; }",
            "float64 f(float64 w) { auto z = w > 0.0 ? w + w : \"none\"; return 1; }",
            "void f(std::string s) { auto z = s / 0; }",
            "void f() { format(\"{}\", 1); }",
"void f(std::string s) { ::format(\"{}\", s); }",
            "struct S { int32 v; explicit(true) S(int32 a) : v(a) { } }; void f() { S s = 5; }",
            "(int64, bool) g() { return (1, true); } void f() { int64 a = g(); }",
            "(int64, bool) g() { return (1, true); } void f() { int64 a; bool b; (a, b) = g(); }",
            "struct S { int32 v; }; void f(std::vector<S> v) { std::sort(v.begin(), v.end(), (const S& a, const S& b) => a.v < b.v); }",
            "struct S { int32 f; }; struct Z { S t; }; void n() { } void f() { Z z{n()}; }",
            "void f(int32 i) { int32 z = match (i) { 1 => \"a\", _ => \"b\" }; }",
            "struct S { int32 f; }; std::optional<uint8> f() { return S{1}; }",
            "namespace a { int32 n = 1; } namespace b { int32 n = 2; } using namespace a; using namespace b; int32 f() { return n; }",
            "namespace a { int32 f() { return 1; } } namespace b { int32 f() { return 2; } } using namespace a; using namespace b; void g() { f(); }",
            "enum class K { a }; void f() { std::vector<K> v = {1, 2}; }",
            "void f() { auto g = [](const auto& a) { return a; }; g(); }",
            "void f() { auto g = [](auto a) { return a; }; g(1, 2); }",
            "void f() { auto g = [](auto a, int32 b = 1) { return a; }; g(); }",
            "void f() { auto l = (const int64 x) => 1; }",
            "void f() { auto l = (int64 y, const auto& x) => 1; }",
            "void f(int32 i) { uint64 r{i}; }",
            "void f(int64 i) { uint64 r{i + 1}; }",
            "void f(uint8 i) { char r{i}; }",
            "struct A { int32 a; }; A f(std::string s) { return A(s); }",
            "struct A { int32 a; }; void f() { auto r = A(\"a\"); }",
            "struct S { int32 f; }; void f(S s) { color t(s->f, 1, 1, 1); }",
            "struct S { int32 f; }; void f(S s) { std::list<int32> t(s->f); }",
            "struct S { int32 f; }; void f(S s) { std::string t(1, s->f); }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f(const S& s) { int64 k = s.p; }",
            "struct S { int64 v; property int64 p { set { v = value; } } }; void f(S s) { int64 k = s.p; }",
            "struct S { int32 f; }; void f(S s) { auto& r = std::move(s.f); }",
            "void f(int32 i) { int32& r = std::move(i); }",
            "std::string g; std::string& f() { return std::move(g); }",
            "enum E { a }; void f() { std::vector<E> v = {1}; }",
            "struct V { virtual ~V() { } int32 v; }; void f() { V v; V w{v}; }",
            "struct A { int32 a; }; struct B { int32 b; }; void g(A a) { } void f() { g(new B()); }",
            "void f(int32 i) { while ([&]() { return i; }) { } }",
            "void f(int32 i) { int32 z = i - [&]() { return i; }; }",
            "void f(int32 i) { auto z = match (i) { 1 => 1, 2 => 2, _ => \"a\" }; }",
            "std::array<int32, 2> f(std::string s) { return s; }",
            "struct A { int32 a; }; void g(std::optional<int32> z) { } void f() { g(std::optional<A>()); }",
            "void f() { std::shared_ptr<int64> p; std::shared_ptr<int32> q = p; }",
            "struct Z { void h(int32& t = 5) { } };",
            "struct Z { void h(int32*& t = nullptr) { } };",
            "struct Z { void h(std::string&& t = 5) { } };",
            "std::array<int32, 2> f(std::pair<int32, int32>& p) { return std::array<int32, 2>{p->first, 1}; }",
        ] {
            assert_eq!(messages(text).len(), 1, "{text}");
        }
    }

    #[test]
    fn lambdas_pointers_and_arms() {
        let own = "struct A { int32 a; }; struct B { int32 b; }; struct D : A { }; struct C { int32 c; C(int32 x) { c = x; } };             enum class K : uint8 { a }; int32 i = 1; std::string str; A g_a; bool b = true; int32* ip = &i;             int64 twice(int64 a) { return a; } int32 other(int32 a) { return a; } void take_b(bool a) { }             void take_s(const std::string& a) { } void take_p(std::shared_ptr<A> p) { } \
            struct V { virtual ~V() { } }; struct W : V { int64 n = 1; }; template<typename T> struct box { T v; \
            box(T a) : v(a) { } static box make(T a) { return box(a); } static void same(T a) { } T get() const { return v; } };";
        for body in [
            "bool q = []() { return 1; }; if ([]() { return 1; }) { } take_b([&]() { return i; }); int64 r; r = [&]() { return i; };",
            "auto z = b ? nullptr : 0; int32 y = b ? 0 : nullptr; auto x = b ? std::optional<int32>(1) : 1;",
            "auto z = match (i) { 1 => [&](int32 a) { return i; }, _ => [&](int32 a) { return i + 1; } };",
            "auto z = match (i) { 1 => str, _ => \"a\" }; auto y = match (i) { 1 => g_a, _ => D{} };",
            "auto z = match (i) { 1 => twice, _ => other }; auto y = match (i) { 1 => nullptr, _ => ip };",
            "std::shared_ptr<A> p = std::make_shared<D>(); p = std::make_shared<D>(); take_p(std::make_shared<D>()); p = std::make_unique<A>();",
            "std::array<std::string, 2> t = {nullptr, \"a\"}; std::array<C, 2> u = {5, C(1)}; std::array<K, 2> v = {1, K::a};",
            "box<vec2>::same(vec2()); int32 k = box<int32>::make(1).get(); V v; V w{v}; std::vector<C> u = {1, 2};",
            "int64 (*const q)(int64) = 0; int64 (*p)(int64) = 0; p = 0;",
            "std::optional<bool> o; o = \"a\"; std::optional<int32> p; p = 5; p.value_or(1.5);",
        ] {
            accepted(own, body);
        }
        for body in [
            "bool q = [&]() { return i; };",
            "if ([&]() { return i; }) { }",
            "auto q = i * []() { return 1; };",
            "std::string q = []() { return 1; };",
            "take_s([]() { return 1; });",
            "C q{[]() { return 1; }};",
            "K q = []() { return 1; };",
            "int32* q = []() { return 1; };",
            "auto z = b ? std::vector<int32>() : std::array<int32, 2>{0, 1};",
            "auto z = match (i) { 1 => str, _ => 5 };",
            "auto z = match (i) { 1 => nullptr, _ => 0 };",
            "auto z = b ? [&](int32 a) { return i; } : [&](int32 a) { return i; };",
            "auto z = b ? twice : other;",
            "auto z = b ? &g_a : ip;",
            "int64 z = b ? nullptr : 0;",
            "uint64 (*q)(int64) = b ? twice : twice;",
            "int64 (*q)(int64) = 5;",
            "A* q = twice;",
            "std::shared_ptr<int32> p = std::make_shared<int64>(1);",
            "std::shared_ptr<D> p; p = std::make_shared<A>();",
            "take_p(std::make_shared<B>());",
            "std::unique_ptr<A> p = std::make_shared<A>();",
            "std::array<std::string, 2> t = {5, \"a\"};",
            "std::array<C, 2> t = {g_a, C(1)};",
            "std::optional<int32> o; o = K::a;",
            "std::optional<K> o; o = 5;",
            "std::optional<A> o; o.value_or(str);",
            "box<vec2>::same(str);",
            "box<int32>::make(\"a\");",
            "V v{V()};",
            "W w = {W()};",
            "std::array<int64, 2> t = 5;",
            "std::array<int32, 2> t = {nullptr, 5};",
            "std::optional<int32> t = std::make_pair(1, 2);",
            "std::unique_ptr<A> t; bool c = t < nullptr;",
            "std::vector<A> v = {1, 2};",
        ] {
            assert_eq!(messages(&format!("{own} void q0() {{ {body} }}")).len(), 1, "{body}");
        }
    }

    #[test]
    fn several_results_and_match_blocks() {
        for text in [
            "(int64, bool) f(int64 n) { return (n, true); }",
            "(int64, bool) f() { auto g = []() { return 1; }; return (g(), true); }",
            "void f(int32* p = match (3) { 1 => std::string(\"a\"), _ => std::string(\"b\") }) { }",
            "void f(int32 a) { match (a) { 1 => { int32 c = 2; a = c; }, _ => { a = 3; } } }",
            "void f(int32 a) { auto z = match (a) { n => n + 1 }; }",
            "struct S { int64 v; property int64 p { get { return v; } set { v = value; } } }; void f(S s) { s.p = 1; s.p++; }",
            "struct S { int64 v; property S& p { get { return *this; } } }; void f(S s) { s.p.v = 1; }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f() { S s; auto l = [&]() { return s.p; }; }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f() { auto l = (int64 a) => { S s; return s.p; }; }",
        ] {
            assert_eq!(messages(text), [""; 0], "{text}");
        }
        for text in [
            "(int64, bool) f(int64 n) { return n, true; }",
            "(int64, bool) f() { return 1; }",
            "(int64, bool) f() { return (1, true); } (int64, bool) g() { return f(); }",
            "struct S { int64 v; property int64& p { get { return v; } } }; void f(S s) { s.p = 1; }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f(S s) { s.p++; }",
            "struct S { int64 v; property int64 p { get { return v; } } }; void f() { S s; auto l = (int64 a) => s.p; }",
            "(int64, int64) f() { return (1, 2, 3); }",
            "void f(int32 a) { match (a) { 1 => { int32 c = \"a\"; }, _ => { a = 3; } } }",
        ] {
            assert_eq!(messages(text).len(), 1, "{text}");
        }
    }

    #[test]
    fn delegates_behind_the_wrong_arrow() {
        let own = "delegate int32 one_t(int32 a); struct F { int32 operator()(int32 a) { return a; } }; \
            struct S { one_t one; int32 (*fp)(int32); F fun; int32 f; void set(int32 a) { } }; S s; S* p = &s;";
        accepted(own, "s->one(1); s->fp(1); s->fun(1); p.one(1); p.fp(1);");
        accepted(own, "S t; auto l = [&t]() { t->set(1); }; l(); auto m = [&]() { t->set(1); }; m();");
        for body in [
            "S t; auto l = [t]() { t->set(1); };",
            "s->one();",
            "p.one();",
            "s->set(1);",
            "p.set(1);",
            "p.fun(1);",
            "s->f = 1;",
            "s->none();",
        ] {
            assert_eq!(messages(&format!("{own} void q0() {{ {body} }}")).len(), 1, "{body}");
        }
    }

    #[test]
    fn lambdas_called_where_they_are_written() {
        for args in ["", "1", "1, 2"] {
            accepted("", &format!("int32 k = [](int32 a) {{ return a; }}({args});"));
        }
        assert_eq!(messages("void q0() { [](int32 a, int32 b) { return a; }(1, \"a\"); }").len(), 1);
        assert_eq!(messages("void q0() { [](const std::string& a) { return 1; }(5); }").len(), 1);
        assert_eq!(messages("void q0() { [](int32& a) { return 1; }(5); }").len(), 1);
        accepted(
            "delegate int32 one_t(int32 a); void nothing() { }",
            "one_t e[1]; e[0](nothing()); one_t* p = &e[0]; (*p)();",
        );
        refused(
            "delegate int32 one_t(int32 a); void nothing() { }",
            "one_t d; d(nothing());",
            "a call without a result is used as a value",
        );
        accepted("", "static auto l = [](int32 a) { return a; }; l(nullptr);");
        assert_eq!(messages("void q0() { static auto l = [](int32 a) { return a; }; l(1, 2); }").len(), 1);
        assert_eq!(messages("void q0() { auto l = [](int32 a) { return a; }; l(nullptr); }").len(), 1);
    }

    #[test]
    fn single_forms() {
        let own = "struct A { int32 a; }; struct B { int32 b; }; struct D : A { }; enum class K { a }; enum class L { a }; \
            class P { static int32 s; P(int32 x) { } public: P() { } static P make() { return P(1); } }; A a; K k; std::unique_ptr<A> u;";
        accepted(
            own,
            "const char* p = \"x\"; D d; A* b = static_cast<A*>(&d); D* c = static_cast<D*>(&a); u = nullptr; P p1;",
        );
        accepted(own, "switch (k) { case K::a: break; }");
        for body in [
            "char* p = \"x\";",
            "switch (k) { case L::a: break; }",
            "B* b = static_cast<B*>(&a);",
            "u = new A();",
            "P p(1);",
            "int32 z = P::s;",
        ] {
            assert_eq!(messages(&format!("{own} void q0() {{ {body} }}")).len(), 1, "{body}");
        }
    }

    #[test]
    fn keys_and_containers_of_classes() {
        let own = "struct A { int32 x; }; struct P { int32 x; bool operator<(const P& o) const { return x < o.x; } }; enum class K { a };";
        accepted(
            own,
            "std::set<P> s; s.insert(P{1}); std::map<P, int32> m; m.find(P{1}); std::set<A> t; t.size(); t.clear();",
        );
        accepted(
            own,
            "std::vector<P> v; bool b = v < v; std::vector<A> w; w.empty(); std::map<int32, A> n; n.find(1);",
        );
        accepted(
            "struct A { int32 x; }; bool operator<(const A& a, const A& b) { return a.x < b.x; }",
            "std::set<A> s; s.insert(A{1});",
        );
        accepted(
            "struct A { int32 x; }; struct L { bool operator()(const A& a, const A& b) const { return a.x < b.x; } };",
            "std::set<A, L> s; s.insert(A{1});",
        );
        accepted("struct A { int32 x; }; namespace std { template<> struct hash<A> { uint64 operator()(const A& a) const { return 1; } }; }", "std::unordered_set<A> s; s.insert(A{1});");
        for body in [
            "std::set<A> s; s.insert(A{1});",
            "std::map<A, int32> m; m.find(A{1});",
            "std::map<A, int32> m; m.insert({A{1}, 1});",
            "std::vector<A> v; bool b = v < v;",
            "std::vector<A> v; std::sort(v);",
        ] {
            refused(own, body, "no `<` for `A` and `A`");
        }
        refused(
            own,
            "std::unordered_map<P, int32> u; u[P{1}] = 1;",
            "`P` has no `std::hash`, so it cannot be a key here",
        );
        refused(own, "std::vector<A> v; bool b = v != v;", "no `==` for `A` and `A`");
        refused(own, "std::vector<K> v = {nullptr};", "cannot convert `nullptr` to `K`");
    }

    #[test]
    fn lists_for_library_classes() {
        let own = "struct A { int32 x; }; int64 n = 1; int32 i = 1; std::string s; int32 fn(int32 a) { return a; }";
        accepted(own, "std::vector<A> v{1}; std::vector<A> w = {{1}, {2}}; std::array<A, 2> a = {1, 2}; std::map<int32, int32> m = {{1, 2}};");
        accepted(
            own,
            "bool b{nullptr}; bool c{true}; const int32 one = 1; bool d{one}; std::find(s.begin(), s.end(), 'a');",
        );
        accepted(own, "std::vector<A> v; std::find(v.begin(), v.end(), 1); auto t = std::format(\"{}\", i);");
        refused(own, "bool b{i};", "`int32` does not fit `bool` in braces without loss; cast it");
        refused(
            own,
            "std::vector<A> v = {1};",
            "the constructor of `std::vector<A>` for this value is `explicit`; write it as a call",
        );
        refused(own, "std::array<A, 2> a = {1, 2, 3};", "3 values for `std::array<A, 2>`, which takes 2");
        refused(
            own,
            "auto t = std::format(\"{}\", std::make_pair(1, 2));",
            "`std::format` cannot write `std::pair<int32, int32>`",
        );
        refused(
            own,
            "std::sort(s.begin(), s.end(), [](int32 a, int32 b) { });",
            "a call without a result is used as a value",
        );
        refused(
            own,
            "std::vector<int32> v; bool b = v.begin() == s.begin();",
            "no `==` for `std::vector_iterator<int32>` and `char*`",
        );
    }

    #[test]
    fn classes_without_a_default() {
        let own = "struct C { C(int32 a) { } }; struct M { C c; };";
        accepted(own, "std::optional<C> o; std::vector<C> v; v.reserve(2); M m{1};");
        let message = "`C` needs constructor arguments";
        for body in [
            "std::vector<C> v(3);",
            "auto p = std::make_unique<C>();",
            "std::pair<int32, C> p;",
            "std::vector<C> v; v.emplace_back();",
            "std::vector<M> v; v.resize(2);",
            "M m{};",
        ] {
            refused(own, body, message);
        }
    }

    #[test]
    fn values_of_library_classes() {
        let own = "struct A { int32 x; }; struct D : A { }; std::string str; int32 fn(int32 a) { return a; }";
        accepted(own, "auto r = clamp(str, str, str); std::optional<std::string> o(A{1});");
        accepted(own, "std::shared_ptr<D> d; std::shared_ptr<A> a = d; a = nullptr; label_t t(5); step(true, 1);");
        accepted(own, "std::array<int32, 2> a = {1, 2}; std::any x(5); mutex m; std::queue<int32> q;");
        refused(own, "std::string text; delete text;", "`std::string` is not a pointer, so it cannot be deleted");
        refused(
            own,
            "std::shared_ptr<A> a; std::shared_ptr<D> d = a;",
            "cannot convert `std::shared_ptr<A>` to `std::shared_ptr<D>`",
        );
        refused(
            own,
            "std::array<int32, 2> a; std::array<int32, 3> b = a;",
            "cannot convert `std::array<int32, 2>` to `std::array<int32, 3>`",
        );
        refused(own, "std::array<int32, 2> a = {1, 2, 3};", "3 values for `std::array<int32, 2>`, which takes 2");
        refused(own, "std::queue<int32> q(5);", "no overload of `std::queue<int32>` takes arguments of these types");
        refused(own, "label_t t(\"a\");", "argument 1 of `label_t` is a string literal, but `int64` is wanted");
        refused(own, "json_value j; j = A{1};", "cannot convert `A` to `json_value`");
        refused(own, "sleep_ms(vec2());", "argument 1 of `sleep_ms` is `vec2`, but `int64` is wanted");
        refused(own, "A{1}.x++;", "the target of the assignment is a value of type `int32`, not an object");
    }

    #[test]
    fn library_forms_the_compiler_refuses() {
        let own = "struct A { int32 x; }; enum class K { a };";
        refused("", "std::error_code t; auto z = t < 5;", "no `<` for `std::error_code` and `int32`");
        refused("", "std::optional<int32> t; auto z = t * 5;", "no `*` for `std::optional<int32>` and `int32`");
        refused("", "std::vector<int32> t; auto z = -t;", "no `-` for `std::vector<int32>`");
        refused(
            "",
            "std::map<int32, int32> t(5, 5);",
            "no overload of `std::map<int32, int32>` takes arguments of these types",
        );
        refused(
            "",
            "std::string t; t.append('a');",
            "no overload of `std::string.append` takes arguments of these types",
        );
        refused("", "std::runtime_error e = \"a\";", "cannot convert a string literal to `std::runtime_error`");
        refused(
            own,
            "std::shared_ptr<A> p(\"a\");",
            "no overload of `std::shared_ptr<A>` takes arguments of these types",
        );
        refused(own, "println(K::a);", "no overload of `println` takes arguments of these types");
        refused("", "int32 x = 1; int32* p = &x; p();", "`p` is `int32*` and cannot be called");
    }

    #[test]
    fn templates_of_the_library() {
        let own = "struct A { int32 x; }; struct C { C(int32 a) { } }; void text(std::string s) { } void nothing() { }";
        accepted(own, "std::max(1, 2); std::max({1, 2}); std::max<float64>(1, 2.5); std::clamp(1, 0, 3); text(0);");
        refused("", "auto r = std::max(1, 2.5);", "no overload of `std::max` takes arguments of these types");
        refused(
            "",
            "int64 n = 2; auto r = std::max(1, n);",
            "no overload of `std::max` takes arguments of these types",
        );
        refused(
            "",
            "float64 a = 1.0; auto r = std::min(a);",
            "no overload of `std::min` takes arguments of these types",
        );
        refused(own, "A a; std::format(a, 1);", "argument 1 of `std::format` is `A`, but `std::string_view` is wanted");
        refused(own, "text(-0);", "argument 1 (`s`) of `text` is `int32`, but `std::string` is wanted");
        refused(own, "text(false);", "argument 1 (`s`) of `text` is `bool`, but `std::string` is wanted");
        refused(own, "std::map<int32, C> m; m[1];", "`C` needs constructor arguments");
        refused(own, "std::vector<C> v; v.resize(3);", "`C` needs constructor arguments");
        refused(own, "std::string s = \"a\"; int32 z = s + \"b\";", "cannot convert `std::string` to `int32`");
        assert_eq!(messages(&format!("{own} void q0() {{ A a; true ? nothing() : a; }}")).len(), 1);
    }

    #[test]
    fn objects_that_cannot_be_made() {
        let own = "struct C { C(int32 a) { } }; struct M { C c; }; struct D { int32 a; D() = delete; }; struct N { C c; N() = default; };";
        refused(own, "M m;", "`C` needs constructor arguments");
        refused(own, "D d;", "the constructor of `D` for these values is deleted");
        refused(
            "struct B { int32 y; };",
            "B{1}.y = 2;",
            "the target of the assignment is a value of type `int32`, not an object",
        );
        refused(
            "struct V { virtual int32 f() { return 1; } };",
            "V v{1};",
            "no overload of `V` takes arguments of these types",
        );
        refused("", "int64 n = 3; float64 f{n};", "`int64` does not fit `float64` in braces without loss; cast it");
        accepted(own, "");
        let moved =
            "struct T { T(int32 x) { } T(const T& o) = delete; }; struct S { operator T() const { return T(1); } };";
        accepted(moved, "S s; T a{s}; T b(s);");
        assert_eq!(
            messages("struct A { int32 x; }; struct M { A a; M() : a(1, 2) { } };"),
            ["2 values for `A`, which takes 1"]
        );
        assert_eq!(
            messages("struct C { C(int32 a) { } }; struct M { C c; M(const M& o) { } };"),
            ["`C` needs constructor arguments"]
        );
    }

    #[test]
    fn values_that_are_called() {
        let head = "delegate int32 dg(int32 a, S b); struct S { int32 f; }; dg gd; int32 (*gp)(int32); \
             struct F { int32 operator()(int32 a) const { return a; } }; F ff;";
        accepted(head, "S s; gd(1, s); gd(\"a\", s); gp(1); (*gp)(1); int32 z = ff(1);");
        refused(head, "gd(1);", "call to `gd` passes 1 argument(s), but it takes 2");
        refused(head, "gp(1, 2);", "call to `gp` passes 2 argument(s), but it takes 1");
        refused(head, "gp(\"a\");", "argument 1 of `gp` is a string literal, but `int32` is wanted");
        refused(head, "ff();", "call to `F::operator()` passes 0 argument(s), but it takes 1");
        refused(head, "S x; x(1);", "`x` is `S` and cannot be called");
        refused(head, "int32 n = 1; n();", "`n` is `int32` and cannot be called");
    }

    #[test]
    fn lambdas_have_a_signature() {
        let head = "struct S { int32 f; }; delegate int32 dg(int32 a); void run(dg f) { }";
        accepted(
            head,
            "auto f = [](int32 a) { return a; }; int32 z = f(1); run(f); auto g = [](auto a) { return a.x; };",
        );
        refused(head, "auto f = [](int32 a) { return a; }; f();", "call to `f` passes 0 argument(s), but it takes 1");
        refused(head, "auto f = [](int32 a) { return S{a}; }; int32 z = f(1);", "cannot convert `S` to `int32`");
        assert_eq!(messages(&format!("{head} void q0() {{ run([](int32 a, int32 b) {{ return 1; }}); }}")).len(), 1);
        refused(head, "auto f = [](int32 a) -> int32 { return S{a}; };", "returns `S`, but the result is `int32`");
        accepted("", "auto at = [](int64& x) -> auto&& { return x; }; int64 n = 1; at(n) = 2;");
    }

    #[test]
    fn library_templates_hide_a_wrong_arrow() {
        let head = "struct S { int32 f; }; void take(int32 a) { }";
        accepted(head, "S x; int32 z = std::min(1, x->f); println(std::format(\"{}\", x->f));");
        refused(head, "S x; take(x->f);", "`S` is not a pointer; use `.`");
        refused(head, "S x; std::to_string(x->f);", "`S` is not a pointer; use `.`");
    }

    #[test]
    fn comparisons_of_sort() {
        let head = "std::vector<int32> v;";
        accepted(
            head,
            "std::sort(v.begin(), v.end()); std::sort(v.begin(), v.end(), [](int32 a, int32 b) { return a < b; });",
        );
        refused(head, "std::sort(v.begin(), v.end(), 5);", "`int32` cannot be called");
        refused(head, "std::sort(v, 1);", "`int32` cannot be called");
        refused(
            head,
            "std::sort(v.begin(), v.end(), [](int32 a) { return true; });",
            "the comparison is called with 2 elements, but it takes 1 argument(s)",
        );
    }

    #[test]
    fn competing_text_overloads_share_a_handle() {
        let head = "frame_t frame; int64 id = 1;";
        accepted(head, r#"create_widget(frame, "a", 1, true); create_widget(id, "a", 1, true);"#);
        accepted(head, r#"create_widget({}, "a", 1, true);"#);
        refused(
            head,
            r#"create_widget("a", "b", 1, true);"#,
            "no overload of `create_widget` takes arguments of these types",
        );
    }

    #[test]
    fn const_objects_need_const_methods() {
        let head = "struct M { int32 get() const { return 1; } void put() { } };";
        accepted(head, "M m; m.put(); const M c{}; c.get();");
        let found = messages(&format!("{head} void q0(const M& c) {{ c.put(); }}"));
        assert!(found.len() == 1 && found[0].contains("`put` is not a const method"), "{found:?}");
    }
}

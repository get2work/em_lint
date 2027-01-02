mod choice;
mod defaults;
mod values;

use super::constant::is_true;
use super::{Answer, Call, Choice, Context, Init as How, Member, Place, Several, Shape, Typer, Use, Value};
use crate::base::{merge_spans, span_index, SpanIndex};
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Kind, Parts, Problem, Report};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, SignatureId, TyId, TyKind};
use crate::model::words::{Op, Symbol};

pub(super) static NO_INITIALIZER: Kind = Kind {
    rule: "convert",
    text: "`{name}` is `auto` and needs an initializer to get its type from",
    live: &[Live::Always],
    silent: None,
};
static NO_SINGLE_VALUE: Kind = Kind {
    rule: "operand",
    text: "`{name}` does not name a single value for `auto`",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static VOID_VARIABLE: Kind =
    Kind { rule: "convert", text: "`{name}` cannot be a variable of type `void`", live: &[Live::Always], silent: None };
static VARIADIC_FLOAT_CALL: Kind = Kind {
    rule: "call-type",
    text: "a call through a variadic function pointer cannot return a floating-point value; call the function by name",
    live: &[Live::Always],
    silent: None,
};
static NULL_DELEGATE_RESULT: Kind = Kind {
    rule: "convert",
    text: "a lambda returning `nullptr` here deduces `void*`, but the delegate returns `std::nullptr_t`",
    live: &[Live::Always],
    silent: None,
};
static REBOUND_CHOICE: Kind = Kind {
    rule: "convert",
    text: "cannot bind {type} to `{name}`: its `auto&` has no common type for the two objects",
    live: &[Live::Always],
    silent: None,
};
static WRONG_DEFAULT: Kind = Kind {
    rule: "convert",
    text: "the default for `{name}` cannot be converted from {type} to {type2}",
    live: &[Live::Always],
    silent: None,
};
static UNRELATED_INSTANCE: Kind = Kind {
    rule: "convert",
    text: "cannot convert an instance of `{name}` to {type}",
    live: &[Live::Always],
    silent: None,
};
static BINDING_COUNT: Kind = Kind {
    rule: "convert",
    text: "{type} has {number} fields, but {number2} names are bound to it",
    live: &[Live::Always],
    silent: None,
};
static RESULT_LIST: Kind = Kind {
    rule: "return",
    text: "return multiple results in parentheses, not in braces",
    live: &[Live::Always],
    silent: None,
};
static RETURN_LIST: Kind = Kind {
    rule: "return",
    text: "a list in braces cannot determine the return type; write the type before the list",
    live: &[Live::Always],
    silent: None,
};
static RETURN_COUNT: Kind = Kind {
    rule: "return",
    text: "the function returns {number} values, but this `return` gives {number2}; write `return (a, b);`",
    live: &[Live::Always],
    silent: None,
};
/// Classes of the host with the type and the number of their fields
const PLAIN_VALUES: [(&str, QTy, usize); 18] = [
    ("vec2", QTy::number(Number::Float64), 2),
    ("vec3", QTy::number(Number::Float64), 3),
    ("vec4", QTy::number(Number::Float64), 4),
    ("quat", QTy::number(Number::Float64), 4),
    ("mat4", QTy::number(Number::Float64), 16),
    ("color", QTy::number(Number::Uint8), 4),
    ("http_response_t", QTy::UNKNOWN, 2),
    ("json_value", QTy::UNKNOWN, 7),
    ("key_state_t", QTy::UNKNOWN, 6),
    ("window_info_t", QTy::UNKNOWN, 6),
    ("frame_t", QTy::UNKNOWN, 1),
    ("layer_t", QTy::UNKNOWN, 1),
    ("colorpicker_t", QTy::UNKNOWN, 1),
    ("dropdown_t", QTy::UNKNOWN, 1),
    ("keybind_t", QTy::UNKNOWN, 1),
    ("slider_t", QTy::UNKNOWN, 1),
    ("text_input_t", QTy::UNKNOWN, 1),
    ("proc_t", QTy::UNKNOWN, 1),
];
static HIDDEN_RESULTS: Kind = Kind {
    rule: "call-type",
    text:
        "the compiler counts the results of `std::get` here, not those of your `get`; give your function another name",
    live: &[Live::Always],
    silent: None,
};
static RESULTS_BY_VALUE: Kind = Kind {
    rule: "const",
    text: "cannot bind multiple return values by reference; use `auto` with one name per result",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static NO_PARTS: Kind = Kind {
    rule: "convert",
    text: "{type} has no fields or elements to bind names to",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static SWITCH: Kind = Kind {
    rule: "operand",
    text: "`switch` needs an integer or enum, not {type}",
    live: &[Live::Always],
    silent: None,
};
static SWITCH_COMPARISON: Kind =
    Kind { rule: "operand", text: "`switch` has no usable comparison for {type}", live: &[Live::Always], silent: None };
static CASE: Kind =
    Kind { rule: "operand", text: "a `case` for {type2} cannot be {type}", live: &[Live::Always], silent: None };

static PRIVATE_FIELD: Kind = Kind {
    rule: "convert",
    text: "`{name}` of {type} is private, so its fields cannot be bound to names",
    live: &[Live::Always],
    silent: None,
};
static SPLIT_FIELDS: Kind = Kind {
    rule: "convert",
    text: "the fields of {type} come from two classes, so they cannot be bound to names",
    live: &[Live::Always],
    silent: None,
};
static ALIASED_TUPLE: Kind = Kind {
    rule: "convert",
    text: "the compiler cannot decompose {type} through an alias; write the tuple type directly in the declaration",
    live: &[Live::Always],
    silent: None,
};
static ONE_VALUE: Kind = Kind {
    rule: "convert",
    text: "`{name}` is `auto`, so its list takes exactly one value",
    live: &[Live::Always],
    silent: None,
};
static TWO_RESULTS: Kind = Kind {
    rule: "return",
    text: "an earlier `return` gives {type}, this one {type2}, so `auto` has no single type",
    live: &[Live::Always],
    silent: None,
};
static EMPTY_LIST: Kind = Kind {
    rule: "convert",
    text: "`{name}` is `auto`, but an empty list gives no element type",
    live: &[Live::Always],
    silent: None,
};
static NARROW_TEXT: Kind = Kind {
    rule: "convert",
    text: "a `wchar` array needs a wide string literal; use `L\"...\"`",
    live: &[Live::Always],
    silent: None,
};
static MIXED_LIST: Kind = Kind {
    rule: "convert",
    text: "`{name}` is `auto`, but its list holds {type} and {type2}",
    live: &[Live::Always],
    silent: None,
};
static ASSERT_INSTANCE: Kind = Kind {
    rule: "constant",
    text: "this `static_assert` is false for the template arguments of a call",
    live: &[Live::Always],
    silent: None,
};
static VECTOR_RESULTS: Kind = Kind {
    rule: "declaration",
    text: "cannot form the parameter `std::vector<{name}>` for this call to `{name2}` with multiple results; use a concrete element type",
    live: &[Live::Always],
    silent: None,
};
static RESULT_COUNT: Kind = Kind {
    rule: "return",
    text: "`{name}` returns {number} values, but {number2} names are bound to them",
    live: &[Live::Always],
    silent: None,
};
const NOT_ITERATED: &[&str] = &[
    "color",
    "json_value",
    "mat4",
    "quat",
    "std::error_code",
    "std::optional",
    "std::pair",
    "std::queue",
    "std::shared_ptr",
    "std::stack",
    "std::unique_ptr",
    "std::vector_iterator",
    "vec2",
    "vec3",
    "vec4",
];
static RANGE_TYPE: Kind = Kind {
    rule: "operand",
    text: "a loop needs a range value, not the type `{name}`",
    live: &[Live::Always],
    silent: None,
};
static RANGE_ELEMENT: Kind = Kind {
    rule: "operand",
    text: "cannot loop over `std::vector<>` without an element type",
    live: &[Live::Always],
    silent: None,
};
static RANGE_LIST: Kind = Kind {
    rule: "convert",
    text: "a loop cannot run over an empty list or over lists without a type; write `std::vector<...>{{...}}`",
    live: &[Live::Always],
    silent: None,
};
static RANGE_MIXED: Kind = Kind {
    rule: "convert",
    text: "a loop needs values of one type, but this list holds {type} and {type2}",
    live: &[Live::Always],
    silent: None,
};
static RANGE_TEXT: Kind = Kind {
    rule: "convert",
    text: "a loop over text literals gives `const char*`, not {type}; write `const char* {name}` or `auto`",
    live: &[Live::Always],
    silent: None,
};
static NO_POINTER: Kind = Kind {
    rule: "convert",
    text: "`{name}` is `auto*`, but its value is {type}, not a pointer",
    live: &[Live::Always],
    silent: None,
};

enum Wanted {
    Deduced,
    Known(QTy),
    Nothing,
}

impl Typer {
    pub fn walk(&mut self) {
        self.noreturn = self.noreturn_functions();
        self.operator_overrides();
        let constructors: Vec<DeclId> = (0..self.program.decls.len() as u32)
            .map(DeclId)
            .filter(|&id| {
                let decl = self.program.decl(id);
                let empty = decl.flags.has(Flags::DEFAULTED) && decl.params.is_empty();
                decl.kind == DeclKind::Constructor && (decl.body.is_some() || empty)
            })
            .collect();
        for k in 0..self.program.decls.len() {
            let id = DeclId(k as u32);
            let decl = self.program.decl(id);
            if decl.live != Live::Always {
                if decl.kind == DeclKind::Function && decl.live == Live::WhenInstantiated && decl.arguments.is_some() {
                    if let Some(context) = self.specialised_method(id) {
                        self.walk_body(id, context);
                    }
                }
                continue;
            }
            match decl.kind {
                DeclKind::Field if decl.init == Init::None || self.is_always_given(id, &constructors) => {}
                DeclKind::Variable | DeclKind::Field => {
                    let scope = self.program.scope_of(decl.scope).kind;
                    if matches!(scope, ScopeKind::File | ScopeKind::Namespace | ScopeKind::Class) {
                        let field = decl.kind == DeclKind::Field;
                        let before = self.reports.len();
                        let context = self.context_of(id);
                        self.within(context, |typer| {
                            typer.local(id);
                            if typer.reports.len() == before {
                                if let Some((at, problem)) = typer.stored_alternatives(id) {
                                    typer.report(at, problem, &[]);
                                }
                            }
                        });
                        if field && self.reports.len() == before + 1 && self.reports[before].local.is_none() {
                            self.reports[before].local = self.local_field_check(id, self.reports[before]);
                        }
                    }
                }
                DeclKind::Function
                | DeclKind::Constructor
                | DeclKind::Destructor
                | DeclKind::Conversion
                | DeclKind::Operator(_) => {
                    self.walk_function(id);
                }
                DeclKind::Enumerator => {
                    let (init, context) = (decl.init, self.context_of(id));
                    self.within(context, |typer| typer.visit_init(init));
                }
                _ => {}
            }
        }
        self.drop_unread();
        self.check_void_initializers();
        self.drop_calls_of_a_fragment();
    }

    /// Only names are certain in a template. The rules take a body without types for one nobody checks, so they run before.
    pub fn walk_templates(&mut self) {
        for k in 0..self.program.decls.len() {
            let id = DeclId(k as u32);
            let decl = self.program.decl(id);
            let function = matches!(
                decl.kind,
                DeclKind::Function
                    | DeclKind::Constructor
                    | DeclKind::Destructor
                    | DeclKind::Conversion
                    | DeclKind::Operator(_)
            );
            // `int64 Box<int64>::get() { return own; }` stands in the scope of `Box`, but may use fields of `Box<int64>`.
            let scope = self.program.scope_of(decl.scope);
            let class = scope.owner.map(|owner| self.program.decl(owner));
            let inside = class.is_some_and(|class| class.arguments.is_none() && class.live == Live::WhenInstantiated)
                || class.is_some_and(|class| class.arguments.is_none() && !class.templates.is_empty());
            let generic = !decl.templates.is_empty() || inside && scope.named(decl.name).any(|one| one == id);
            if function && generic && decl.live == Live::WhenInstantiated && decl.body.is_some() {
                self.walk_function(id);
            }
        }
        self.deferred_names();
    }

    pub(super) fn has_main(&self) -> bool {
        let file = self.program.scope_of(Program::FILE);
        self.program.tokens.names.find("main").is_some_and(|name| file.named(name).next().is_some())
    }

    /// A file for `#include` may call functions its includer declares under the name of a host function.
    fn drop_calls_of_a_fragment(&mut self) {
        let unknown =
            |report: &Report| matches!(report.problem, Problem::Other { kind, .. } if kind.rule == "undeclared");
        if self.has_main() || !self.reports.iter().any(unknown) {
            return;
        }
        let library = &self.library;
        self.reports.retain(|report| match report.problem {
            Problem::Count { callee: Callee::Library(LibraryName::Function(k)), .. }
            | Problem::Argument { callee: Callee::Library(LibraryName::Function(k)), .. }
            | Problem::NoOverload { callee: Callee::Library(LibraryName::Function(k)), .. }
            | Problem::Ambiguous { callee: Callee::Library(LibraryName::Function(k)), .. } => {
                library.function_name(k).contains("::")
            }
            _ => true,
        });
    }

    fn specialised_method(&mut self, id: DeclId) -> Option<Context> {
        let decl = *self.program.decl(id);
        let class = self.class_around(decl.scope)?;
        let owner = self.program.decl(class);
        let scope = self.program.scope_of(decl.scope);
        if decl.body.is_none()
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || owner.templates.is_empty()
            || owner.constraint.is_some()
            || !matches!(self.program.scope_of(owner.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            || scope.unsure
        {
            return None;
        }
        let method = {
            let mut methods = scope.named(decl.name);
            let (Some(method), None) = (methods.next(), methods.next()) else { return None };
            method
        };
        let primary = self.program.decl(method);
        if primary.kind != DeclKind::Function
            || !primary.templates.is_empty()
            || primary.constraint.is_some()
            || primary.flags.has(Flags::FRIEND)
        {
            return None;
        }
        let templates = owner.templates;
        let receiver = self.script_class(class, decl.arguments, owner.scope, 0);
        let TyKind::Class(Owner::Script(chosen), args) = self.types.kind(receiver.id) else { return None };
        if chosen != class || self.is_open(receiver) {
            return None;
        }
        let args = self.types.args(args).clone();
        for (param, arg) in self.program.list::<DeclId>(templates).zip(args.iter()) {
            let param = self.program.decl(param);
            let value = matches!(self.types.kind(arg.id), TyKind::Constant(_));
            if param.constraint.is_some() || value != (param.kind == DeclKind::ValueParameter) {
                return None;
            }
        }
        let signature = self.signature(method).yes()?;
        let expected = self.types.substitute_signature(signature, &args);
        let actual = self.signature(id).yes()?;
        let written = self.types.signature(actual);
        if expected != actual || self.is_open(written.result) || written.params.iter().any(|&ty| self.is_open(ty)) {
            return None;
        }
        let this = (!decl.flags.has(Flags::STATIC)).then(|| receiver.with_const(written.constant));
        Some(Context { function: Some(id), class: Some(class), this, ..Context::default() })
    }

    pub fn walk_function(&mut self, function: DeclId) {
        if self.bodies.contains_key(&function) {
            return;
        }
        let context = if self.program.decl(function).kind == DeclKind::Lambda {
            Context { lambda: Some(function), ..self.context }
        } else {
            Context { function: Some(function), ..self.context_of(function) }
        };
        self.walk_body(function, context);
    }

    fn walk_body(&mut self, function: DeclId, context: Context) {
        self.bodies.insert(function, QTy::UNKNOWN);
        let decl = *self.program.decl(function);
        let around = std::mem::take(&mut self.returned);
        let result = self.within(context, |typer| {
            if decl.kind != DeclKind::Lambda {
                typer.defaults(decl.params, decl.kind == DeclKind::Constructor);
            }
            if decl.kind == DeclKind::Constructor {
                typer.member_inits(function);
            }
            let Some(body) = decl.body else { return QTy::UNKNOWN };
            typer.statement(body);
            typer.deduced(decl.ty)
        });
        self.returned = around;
        self.bodies.insert(function, result);
    }

    pub(super) fn context_of(&mut self, id: DeclId) -> Context {
        let decl = self.program.decl(id);
        let (live, flags, constructor) = (decl.live, decl.flags, decl.kind == DeclKind::Constructor);
        let class = self.class_around(decl.scope).or_else(|| {
            let around = decl.inner.and_then(|inner| self.program.scope_of(inner).parent)?;
            self.class_around(around)
        });
        let class = class.filter(|_| !flags.has(Flags::FRIEND));
        let object = class.filter(|_| !flags.has(Flags::STATIC));
        let this = object.map(|class| self.own_type(class).with_const(flags.has(Flags::CONST) && !constructor));
        Context { live, class, this, ..Context::default() }
    }

    pub(in crate::model) fn field_statement(&self, lambda: DeclId, at: u32) -> Option<StmtKind> {
        let p = &self.program;
        let decl = p.decl(lambda);
        let class = p.scope_of(decl.scope);
        if self.instances.querying
            || decl.kind != DeclKind::Lambda
            || class.kind != ScopeKind::Class
            || class.unsure
            || p.scope_of(class.parent?).kind != ScopeKind::Block
        {
            return None;
        }
        self.visited_body(lambda, at)?;
        self.direct_statement(decl.body?, at)
    }

    pub(in crate::model) fn direct_statement(&self, block: StmtId, at: u32) -> Option<StmtKind> {
        let p = &self.program;
        let StmtKind::Block(list) = p.stmt_kind(block) else { return None };
        let items = &p.lists[list.start as usize..list.end as usize];
        let index = items.partition_point(|&stmt| p.stmts[stmt as usize].1.start <= at);
        let (kind, span) = p.stmts[items[index.checked_sub(1)?] as usize];
        (at < span.end).then_some(kind)
    }

    pub(in crate::model) fn field_variable(&self, lambda: DeclId, at: u32) -> Option<&Decl> {
        let StmtKind::Local(locals) = self.field_statement(lambda, at)? else { return None };
        self.single_field_local(locals)
    }

    fn single_field_local(&self, locals: List) -> Option<&Decl> {
        let id = self.program.list(locals).next()?;
        let decl = self.program.decl(id);
        let scope = self.program.scope_of(decl.scope);
        (locals.len() == 1
            && decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && !decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
            && !self.inactive_locals.contains(&id)
            && scope.kind == ScopeKind::Block
            && !scope.unsure
            && scope.opened.is_empty())
        .then_some(decl)
    }

    fn deferred_copy(&self, decl: &Decl, inner: StmtId) -> Option<u32> {
        let p = &self.program;
        let Init::Value(expr) = decl.init else { return None };
        let ExprKind::Lambda(id) = p.expr_kind(expr) else { return None };
        let closure = p.decl(id);
        let StmtKind::Block(list) = p.stmt_kind(closure.body?) else { return None };
        let StmtKind::Return(Some(value)) = p.stmt_kind(p.list(list).next()?) else { return None };
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(value) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Decl(source) = p.found(base, &self.library) else { return None };
        let local = p.decl(source);
        let StmtKind::Local(locals) = self.direct_statement(inner, local.at)? else { return None };
        (self.single_field_local(locals)?.at == local.at
            && local.scope == decl.scope
            && local.at < decl.at
            && closure.live == Live::Always
            && self.bodies.contains_key(&id)
            && p.tokens.is(p.tokens.at_offset(closure.at), Op::OpenParen)
            && p.stmts[closure.body?.0 as usize].1.start == self.start(value))
        .then_some(part.at)
    }

    fn deferred_field(&self, lambda: DeclId, inner: StmtId, report: Report) -> Option<crate::base::LocalCheck> {
        use crate::base::LocalCheck;
        let p = &self.program;
        let at = report.at;
        if report.live != Live::Always
            || report.in_instance
            || !p.unread.is_empty()
            || self.field_statement(lambda, at)? != StmtKind::Defer(inner)
        {
            return None;
        }
        let body = self.checked_body(at)?;
        let stmt = self.direct_statement(inner, at)?;
        let block = p.stmts[inner.0 as usize].1.start;
        if report.local.is_some_and(|check| check != LocalCheck::Body(body)) {
            return None;
        }
        let literal = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(_))));
        let local = |expr| {
            let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
            let Found::Decl(id) = p.found(expr, &self.library) else { return None };
            let decl = self.field_variable(lambda, p.decl(id).at)?;
            let Init::Value(value) = decl.init else { return None };
            (!path.global && p.path(path).len() == 1 && decl.at == p.decl(id).at && decl.at < block && literal(value))
                .then_some(decl)
        };
        let checked = match (stmt, report.problem) {
            (StmtKind::Local(locals), Problem::Other { kind, .. }) => {
                let decl = self.single_field_local(locals)?;
                if kind == &super::member::CONST_GETTER && p.node(decl.ty?) == TypeNode::Auto {
                    return (self.deferred_copy(decl, inner)? == at)
                        .then_some(LocalCheck::DeferredField { body, block });
                }
                if at != decl.at {
                    return None;
                }
                match (p.node(decl.ty?), decl.init) {
                    (TypeNode::Auto, Init::None) => kind == &NO_INITIALIZER,
                    (TypeNode::Auto, Init::Braces(expr)) if kind == &ONE_VALUE => {
                        matches!(p.expr_kind(expr), ExprKind::Braces { items, designated: false }
                            if items.len() > 1 && p.list(items).all(literal))
                    }
                    (TypeNode::Reference(_, Binding::Lvalue), Init::None) => {
                        kind == &super::init::REFERENCE && report.local.is_some()
                    }
                    _ => false,
                }
            }
            (StmtKind::Bindings { locals, value }, Problem::Other { kind, .. }) => {
                kind == &NO_PARTS && at == p.decl(p.list(locals).next()?).at && literal(value)
            }
            (StmtKind::Each { range, bindings: false, .. }, Problem::Iterate { .. }) => {
                at == self.start(range) && literal(range)
            }
            (StmtKind::Switch { first: None, test: Some(test), .. }, Problem::Other { kind, .. }) => {
                kind == &SWITCH && at == self.start(test) && literal(test) && report.local.is_some()
            }
            (StmtKind::Expr(expr), problem) => match (p.expr_kind(expr), problem) {
                (ExprKind::Construct { args, braces: true, .. }, Problem::Other { kind, .. })
                    if kind == &super::init::MIXED =>
                {
                    let mut items = p.list::<ExprId>(args);
                    let first = items.next()?;
                    let ExprKind::Designated { value, .. } = p.expr_kind(first) else { return None };
                    let other = items.next()?;
                    literal(value) && literal(other) && at == self.start(other)
                }
                (ExprKind::Delete { value, array: false }, Problem::Other { kind, parts }) => {
                    let Found::Decl(id) = p.found(value, &self.library) else { return None };
                    let decl = p.decl(id);
                    let StmtKind::Local(locals) = self.direct_statement(inner, decl.at)? else { return None };
                    kind == &super::init::DELETE
                        && at == self.start(expr)
                        && report.local.is_some()
                        && matches!(p.expr_kind(value), ExprKind::Name { .. })
                        && matches!(self.types.kind(parts.types[0]?.id), TyKind::Array(..))
                        && self.single_field_local(locals)?.at == decl.at
                        && decl.at < at
                        && matches!(p.node(decl.ty?), TypeNode::Array(_, Some(size)) if literal(size))
                }
                (ExprKind::Call { callee, args }, Problem::NotCallable { ty, name }) => {
                    args.is_empty()
                        && at == self.start(callee)
                        && self.number_of(ty).is_some()
                        && local(callee)?.name == name
                }
                (ExprKind::Member { base, path, arrow: false }, Problem::NotAClass { base: ty, name }) => {
                    self.number_of(ty).is_some()
                        && local(base).is_some()
                        && matches!(p.path(path), [part] if part.at == at && part.name == name && part.args.is_none())
                }
                _ => false,
            },
            _ => false,
        };
        checked.then_some(LocalCheck::DeferredField { body, block })
    }

    pub(super) fn direct_field_value(&self, expr: ExprId) -> bool {
        let Some(lambda) = self.context.lambda else { return false };
        let at = self.start(expr);
        match self.field_statement(lambda, at) {
            Some(StmtKind::Expr(value) | StmtKind::Return(Some(value))) => value == expr,
            Some(StmtKind::Local(locals)) => {
                self.single_field_local(locals).is_some_and(|d| d.init == Init::Value(expr))
            }
            _ => false,
        }
    }

    fn choice_parameters(&self, params: List, signature: SignatureId) -> bool {
        let p = &self.program;
        let sig = self.types.signature(signature);
        sig.required as usize == sig.params.len()
            && params.len() == sig.params.len()
            && p.list(params).zip(sig.params.iter()).all(|(id, &ty)| {
                self.number_of(ty).is_some()
                    && p.decl(id).ty.is_some_and(|node| matches!(p.node(node), TypeNode::Named { .. }))
            })
    }

    fn check_void_initializers(&mut self) {
        let mut choices = crate::base::HashMap::default();
        for (i, report) in self.reports.iter().enumerate() {
            if matches!(report.problem, Problem::Arms { yes: QTy::VOID, .. })
                && report.live == Live::Always
                && !report.in_instance
                && report.local.is_none()
            {
                choices.insert(report.at, i);
            }
        }
        if choices.is_empty()
            || self.program.extent != Extent::Whole
            || !self.has_main()
            || !self.program.stuck.is_empty()
            || !self.program.unread.is_empty()
        {
            return;
        }
        let selected = self.direct_property_uses();
        for k in 0..self.program.decls.len() {
            let id = DeclId(k as u32);
            let Init::Value(expr) = self.program.decl(id).init else { continue };
            let ExprKind::Conditional { test, yes, no } = self.program.expr_kind(expr) else { continue };
            let Some(&i) = choices.get(&self.start(yes)) else { continue };
            let Some(owner) = self.initializer_body(id, &selected) else { continue };
            if !self.selected_void(id, test, yes, no) {
                continue;
            }
            let at = self.start(yes);
            let body = self.visited_body(owner, at);
            self.reports[i].problem = Problem::VoidValue;
            self.reports[i].local = body.map(crate::base::LocalCheck::Body);
        }
    }

    fn selected_void(&mut self, local: DeclId, test: ExprId, yes: ExprId, no: ExprId) -> bool {
        let p = &self.program;
        let decl = p.decl(local);
        let ExprKind::Call { callee, args } = p.expr_kind(yes) else { return false };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return false };
        let Some(target) = self.plain_result_call(yes) else { return false };
        let source = p.decl(target);
        if !matches!(p.expr_kind(test), ExprKind::Literal(Literal::Number(Number::Bool, Some(Constant::Int(1)))))
            || !matches!(p.expr_kind(no), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
            || !matches!(self.values[yes.0 as usize], Some(Value { ty: QTy::VOID, shape: Shape::Call, .. }))
            || !args.is_empty()
            || scope != decl.scope
            || path.global
            || !matches!(p.path(path), [part] if part.args.is_none())
            || source.kind != DeclKind::Function
            || source.live != Live::Always
            || !source.params.is_empty()
            || source.at >= decl.at
            || source.flags != Flags::default()
            || !p.scope_of(Program::FILE).named(source.name).eq([target])
            || self.library.has_function_somewhere(p.tokens.names.text(source.name))
        {
            return false;
        }
        let to = self.declared(local);
        self.number_of(to).is_some() && self.selected_function(callee, &[]) == Some(target)
    }

    fn initializer_body(&self, local: DeclId, selected: &crate::base::HashSet<(u32, bool)>) -> Option<DeclId> {
        let p = &self.program;
        let decl = p.decl(local);
        let block = p.scope_of(decl.scope);
        let owner = p.scope_of(block.parent?).owner?;
        let function = p.decl(owner);
        let scope = p.scope_of(function.scope);
        let class = scope.owner?;
        let record = p.decl(class);
        let StmtKind::Local(locals) = self.direct_statement(function.body?, decl.at)? else { return None };
        if self.single_field_local(locals)?.at != decl.at
            || !self.bodies.contains_key(&owner)
            || function.live != Live::Always
            || !function.templates.is_empty()
            || function.constraint.is_some()
            || function.arguments.is_some()
            || scope.kind != ScopeKind::Class
            || scope.unsure
            || !scope.opened.is_empty()
            || record.live != Live::Always
            || !record.templates.is_empty()
            || record.constraint.is_some()
            || !p.bases_of(class).is_empty()
            || record.flags.has(Flags::UNION.with(Flags::INCOMPLETE))
            || !matches!(p.node(decl.ty?), TypeNode::Named { .. })
            || !block.named(decl.name).eq([local])
        {
            return None;
        }
        match function.kind {
            DeclKind::Function if record.scope == Program::FILE && self.selected_accessor(owner, selected) => {}
            DeclKind::Function
                if function.params.is_empty()
                    && function.flags == Flags::default()
                    && p.tokens.is(p.tokens.at_offset(function.at) + 1, Op::OpenParen)
                    && scope.local_object.is_some()
                    && scope.named(function.name).eq([owner])
                    && (p.scope_of(record.scope).kind == ScopeKind::Block || record.flags.has(Flags::SPECIALIZED)) => {}
            DeclKind::Lambda
                if function.params.is_empty()
                    && !self.has_captures(owner)
                    && record.arguments.is_none()
                    && scope.named(Symbol::CONSTRUCTOR).next().is_none() =>
            {
                let invoked = scope.decls().any(|id| {
                    let field = p.decl(id);
                    let Init::Value(expr) = field.init else { return false };
                    let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return false };
                    field.kind == DeclKind::Field
                        && field.flags == Flags::default()
                        && args.is_empty()
                        && p.expr_kind(callee) == ExprKind::Lambda(owner)
                });
                if !invoked || record.scope != Program::FILE && scope.local_object.is_none() {
                    return None;
                }
                self.visited_body(owner, decl.at)?;
            }
            _ => return None,
        }
        Some(owner)
    }

    fn choice_function(&self, expr: ExprId) -> Option<SignatureId> {
        let p = &self.program;
        let ExprKind::Name { path, .. } = p.expr_kind(expr) else { return None };
        let [part] = p.path(path) else { return None };
        let Found::Functions(ids) = p.found(expr, &self.library) else { return None };
        let [id] = ids[..] else { return None };
        let function = p.decl(id);
        let signature = self.single_function(expr)?;
        let sig = self.types.signature(signature);
        (!path.global
            && part.args.is_none()
            && function.kind == DeclKind::Function
            && function.live == Live::Always
            && function.scope == Program::FILE
            && function.arguments.is_none()
            && function.constraint.is_none()
            && function.at < part.at
            && p.scope_of(Program::FILE).named(part.name).eq([id])
            && matches!(p.node(function.ty?), TypeNode::Named { .. })
            && self.number_of(sig.result).is_some()
            && self.choice_parameters(function.params, signature))
        .then_some(signature)
    }

    fn choice_closure(&mut self, id: DeclId) -> Option<SignatureId> {
        let p = &self.program;
        let closure = *p.decl(id);
        let StmtKind::Block(list) = p.stmt_kind(closure.body?) else { return None };
        let first = p.list(list).next()?;
        let list = match p.stmt_kind(first) {
            StmtKind::Block(inner) if list.len() == 1 => inner,
            _ => list,
        };
        let last = p.list(list).last()?;
        if closure.constraint.is_some()
            || !self.bodies.contains_key(&id)
            || p.stmt_kind(last) != StmtKind::Return(None)
            || !p.list(list).all(|stmt| stmt == last || matches!(p.stmt_kind(stmt), StmtKind::Expr(_)))
        {
            return None;
        }
        let signature = self.closure(id).yes()?;
        let sig = self.types.signature(signature);
        (self.fixed_signature(signature)
            && sig.result == QTy::VOID
            && self.choice_parameters(closure.params, signature))
        .then_some(signature)
    }

    fn field_choice(&mut self, field: DeclId, report: Report) -> Option<crate::base::LocalCheck> {
        let p = &self.program;
        let field = p.decl(field);
        let scope = p.scope_of(field.scope);
        let owner = scope.owner?;
        let class = p.decl(owner);
        let Init::Value(call) = field.init else { return None };
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        let ExprKind::Lambda(id) = p.expr_kind(callee) else { return None };
        let lambda = p.decl(id);
        let at = report.at;
        let body = self.visited_body(id, at)?;
        let StmtKind::Local(locals) = self.direct_statement(lambda.body?, at)? else { return None };
        let local = self.single_field_local(locals)?;
        let Init::Value(value) = local.init else { return None };
        let ExprKind::Conditional { test, yes, no } = p.expr_kind(value) else { return None };
        let Problem::Arms { yes: left, no: right } = report.problem else { return None };
        if report.live != Live::Always
            || report.in_instance
            || p.extent != Extent::Whole
            || class.flags.has(Flags::INTERFACE)
            || class.constraint.is_some()
            || !scope.opened.is_empty()
            || field.scope != lambda.scope
            || field.flags != Flags::default()
            || !args.is_empty()
            || !matches!(p.node(lambda.ty?), TypeNode::Named { .. })
            || p.node(local.ty?) != TypeNode::Auto
            || self.start(yes) != at
            || self.values[test.0 as usize]?.ty.id != QTy::BOOL.id
            || self.values[yes.0 as usize]?.ty != left
            || self.values[no.0 as usize]?.ty != right
        {
            return None;
        }
        if class.scope == Program::FILE && class.arguments.is_none() && !class.flags.has(Flags::SPECIALIZED) {
            let StmtKind::Block(stmts) = p.stmt_kind(lambda.body?) else { return None };
            let first = p.list(stmts).next()?;
            if p.stmt_kind(first) != StmtKind::Local(locals)
                || !lambda.params.is_empty()
                || !lambda.inits.is_empty()
                || lambda.constraint.is_some()
                || !p.scope_of(class.scope).named(class.name).eq([owner])
            {
                return None;
            }
            return self.callable_result(yes, no).is_no().then_some(crate::base::LocalCheck::CommonResult { body, at });
        }
        let refused = match (p.expr_kind(yes), p.expr_kind(no)) {
            (ExprKind::Name { .. }, ExprKind::Name { .. }) => self.choice_function(yes)? != self.choice_function(no)?,
            (ExprKind::Lambda(a), ExprKind::Lambda(b)) if !self.has_captures(a) && !self.has_captures(b) => {
                self.choice_closure(a)? != self.choice_closure(b)?
            }
            (ExprKind::Lambda(a), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n)))))
                if n != 0 && right == QTy::INT32 && p.decl(a).params.is_empty() =>
            {
                let captures = p.decl(a).inits;
                captures.len() == 1
                    && matches!(
                        p.expr_kind(p.list(captures).next()?),
                        ExprKind::Capture { name: None, by_reference: true, value: None }
                    )
                    && self.choice_closure(a).is_some()
            }
            _ => false,
        };
        refused.then_some(crate::base::LocalCheck::FieldChoice { body, at })
    }

    fn local_field_check(&mut self, id: DeclId, report: Report) -> Option<crate::base::LocalCheck> {
        use crate::base::LocalCheck;
        let p = &self.program;
        let field = p.decl(id);
        let scope = p.scope_of(field.scope);
        let owner = scope.owner?;
        let class = p.decl(owner);
        if class.live != Live::Always
            || class.flags.has(Flags::UNION.with(Flags::ANONYMOUS).with(Flags::INCOMPLETE))
            || !class.templates.is_empty()
            || !p.bases_of(owner).is_empty()
            || scope.unsure
            || scope.named(Symbol::CONSTRUCTOR).next().is_some()
            || field.flags.has(Flags::STATIC)
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
        {
            return None;
        }
        let local = p.scope_of(class.scope).kind == ScopeKind::Block;
        if matches!(report.problem, Problem::Arms { .. })
            && (local
                || class.flags.has(Flags::SPECIALIZED)
                || class.scope == Program::FILE && class.arguments.is_none())
        {
            return self.field_choice(id, report);
        }
        if !local {
            return None;
        }
        let number = |expr| matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(_))));
        match (field.init, report.problem) {
            (Init::Value(expr), Problem::Signature { from, to }) if self.start(expr) == report.at => {
                let ExprKind::Unary { op: Op::Amp, value, .. } = p.expr_kind(expr) else { return None };
                let ExprKind::Name { path, .. } = p.expr_kind(value) else { return None };
                let [name] = p.path(path) else { return None };
                if name.args.is_some() || self.single_function(value)? != from || !self.fixed_signature(to) {
                    return None;
                }
                let (a, b) = (self.types.signature(from), self.types.signature(to));
                let ([left], [right]) = (&*a.params, &*b.params) else { return None };
                return (a.result == b.result
                    && left.id != right.id
                    && self.is_of(*left, "std::vector")
                    && self.is_of(*right, "std::vector"))
                .then_some(LocalCheck::Expression);
            }
            (Init::Braces(expr), Problem::Narrowing { from, to }) => {
                let ExprKind::Braces { items, designated: false } = p.expr_kind(expr) else { return None };
                if !self.number_of(from)?.is_float()
                    || self.number_of(to)?.is_float()
                    || items.len() != 1
                    || !p.list(items).any(|item| number(item) && self.start(item) == report.at)
                {
                    return None;
                }
            }
            (Init::Value(expr), Problem::Convert { how: How::Copy, from, to }) => {
                let ExprKind::Construct { args, braces: true, .. } = p.expr_kind(expr) else { return None };
                if to != QTy::BOOL
                    || !self.is_of(from, "std::vector")
                    || self.is_open(from)
                    || self.start(expr) != report.at
                    || args.len() != 1
                    || !p.list(args).all(number)
                {
                    return None;
                }
            }
            _ => return None,
        }
        let mut outer = p.scope_of(class.scope);
        while outer.kind == ScopeKind::Block {
            if outer.unsure || !outer.opened.is_empty() {
                return None;
            }
            outer = p.scope_of(outer.parent?);
        }
        let method = p.decl(outer.owner?);
        let home = p.scope_of(method.scope);
        let parent = p.decl(home.owner?);
        let open = p.tokens.at_offset(class.at) + 1;
        (outer.kind == ScopeKind::Function
            && method.kind == DeclKind::Function
            && method.live == Live::Always
            && method.body.is_some()
            && method.templates.is_empty()
            && method.arguments.is_none()
            && method.constraint.is_none()
            && home.kind == ScopeKind::Class
            && parent.scope == Program::FILE
            && parent.templates.is_empty()
            && parent.arguments.is_none()
            && p.tokens.is(open, Op::OpenBrace))
        .then_some(LocalCheck::MethodField(p.tokens.get(open).at))
    }

    fn class_around(&self, scope: ScopeId) -> Option<DeclId> {
        let scope = self.program.scope_of(scope);
        scope.owner.filter(|_| scope.kind == ScopeKind::Class)
    }

    fn own_type(&mut self, class: DeclId) -> QTy {
        let decl = self.program.decl(class);
        if decl.arguments.is_some() {
            return QTy::UNKNOWN;
        }
        let count = decl.templates.len() as u16;
        let args: Vec<QTy> = (0..count).map(|k| self.types.id(TyKind::Parameter(k)).plain()).collect();
        self.types.class(Owner::Script(class), &args).plain()
    }

    /// The compiler checks the parts of a default argument only where a call uses it.
    fn unused_value(&mut self, value: ExprId) {
        let needs_wanted = match self.program.expr_kind(value) {
            ExprKind::Name { path, .. } => self.program.path(path).len() == 1,
            kind => matches!(kind, ExprKind::Literal(_) | ExprKind::Lambda { .. } | ExprKind::Braces { .. }),
        };
        if !needs_wanted {
            let count = self.reports.len();
            let context = Context { live: Live::WhenInstantiated, ..self.context };
            self.within(context, |typer| typer.value(value, Use::default()));
            self.reports.truncate(count);
        }
    }

    /// The compiler never looks at `std::string s = 2;` if every constructor of the class gives `s` another value.
    fn is_always_given(&self, field: DeclId, constructors: &[DeclId]) -> bool {
        let Decl { scope, name, .. } = *self.program.decl(field);
        let mut own =
            constructors.iter().map(|&id| self.program.decl(id)).filter(|decl| decl.scope == scope).peekable();
        let gives = |decl: &Decl| {
            self.program.list::<ExprId>(decl.inits).any(|init| {
                let ExprKind::MemberInit { path, .. } = self.program.expr_kind(init) else { return false };
                let last = self.program.path(path).last().map(|part| part.name);
                last == Some(name)
                    || last == self.program.scope_of(scope).owner.map(|class| self.program.decl(class).name)
            })
        };
        own.peek().is_some() && own.all(gives)
    }

    /// Where no call uses the default, the compiler refuses these pairs only, and fewer for a constructor.
    fn checks_default(&mut self, to: QTy, value: ExprId, of_constructor: bool) -> bool {
        let (of, Some(binding)) = self.types.referred(to) else {
            let from = self.value(value, Use::default()).ty;
            let from = self.types.kind(from.id);
            let is_function = |to: QTy| matches!(self.types.kind(to.id), TyKind::Function(_));
            let is_class = matches!(from, TyKind::Class(..));
            return match self.types.kind(to.id) {
                TyKind::Number(_) | TyKind::Enum(_) if of_constructor => is_class,
                TyKind::Number(_) => !matches!(from, TyKind::Null | TyKind::Enum(_)),
                TyKind::Enum(_) => is_class || matches!(from, TyKind::Array(..)),
                TyKind::Delegate(_) => !of_constructor && self.is_function_or_number(from),
                TyKind::Pointer(of) if is_function(of) => !of_constructor && self.is_function_or_number(from),
                TyKind::Pointer(_) => match from {
                    TyKind::Pointer(from) => !is_function(from),
                    TyKind::Array(..) => true,
                    _ => false,
                },
                _ => true,
            };
        };
        let literal = matches!(self.program.expr_kind(value), ExprKind::Literal(_));
        let written = literal && binding == Binding::Lvalue && !of.constant;
        let from = self.value(value, Use::default());
        match self.types.kind(of.id) {
            TyKind::Number(_) => written || literal && matches!(self.types.kind(from.ty.id), TyKind::Array(..)),
            TyKind::Pointer(_) => written,
            TyKind::Class(..) => {
                let fits = !self.convert(&from, of.without_const(), How::Copy).is_no();
                written || self.is_open(from.ty) || from.ty.id != TyId::NULL && !fits
            }
            _ => binding == Binding::Lvalue && of.constant,
        }
    }

    fn is_function_or_number(&self, from: TyKind) -> bool {
        match from {
            TyKind::Number(_) | TyKind::Enum(_) | TyKind::Function(_) | TyKind::Functions(_) | TyKind::Closure(_) => {
                true
            }
            TyKind::Pointer(to) => matches!(self.types.kind(to.id), TyKind::Function(_)),
            _ => false,
        }
    }

    fn callable_default(&self, from: &Value) -> bool {
        match self.types.kind(from.ty.id) {
            TyKind::Functions(id) if from.shape == Shape::Name => {
                let set = self.types.set(id);
                let [one] = set.list[..] else { return false };
                set.complete
                    && one.templates == 0
                    && !one.on_object
                    && one.decl.is_some_and(|id| {
                        let decl = self.program.decl(id);
                        decl.scope == Program::FILE && decl.kind == DeclKind::Function && decl.body.is_some()
                    })
            }
            TyKind::Closure(id) => {
                self.program.decl(id).templates.is_empty()
                    && !self.has_captures(id)
                    && from.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Lambda { .. }))
            }
            _ => false,
        }
    }

    fn fixed_default_function(&self, id: DeclId) -> bool {
        let decl = self.program.decl(id);
        let file = self.program.scope_of(Program::FILE);
        decl.kind == DeclKind::Function
            && decl.scope == Program::FILE
            && decl.live == Live::Always
            && decl.body.is_some()
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && decl.constraint.is_none()
            && !decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND).with(Flags::VARIADIC))
            && decl.ty.is_some_and(|node| !self.has_auto(node))
            && !self.returns_several(id)
            && !self.library.has_function(self.program.tokens.names.text(decl.name))
            && !file.unsure
            && file.named(decl.name).eq([id])
            && !self.program.may_find_by_argument(decl.name, Some(Program::FILE))
    }

    fn refused_value_default(&mut self, value: ExprId, to: QTy) -> Option<Value> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(to.id) else { return None };
        let integer = |ty: QTy| !ty.constant && self.number_of(ty).is_some_and(|n| !n.is_float() && n != Number::Bool);
        let held = match (self.library.type_name(k), &self.types.args(args)[..]) {
            ("std::string", []) => None,
            ("std::optional", &[ty]) if integer(ty) => Some(ty),
            _ => return None,
        };
        let function = self.context.function?;
        if self.program.extent != Extent::Whole
            || !self.has_main()
            || !self.in_plain_function()
            || to.constant
            || self.program.scope_of(Program::FILE).named(Symbol::STD).next().is_some()
        {
            return None;
        }
        let from = self.values[value.0 as usize]?;
        match (self.program.expr_kind(value), self.types.kind(from.ty.id)) {
            (ExprKind::Name { path, .. }, TyKind::Functions(set)) => {
                let [part] = self.program.path(path) else { return None };
                self.single_function(value)?;
                let source = self.types.set(set).list.first()?.decl?;
                if part.args.is_some()
                    || !self.fixed_default_function(source)
                    || self.program.decl(source).at >= self.start(value)
                {
                    return None;
                }
            }
            (ExprKind::Lambda(id), TyKind::Closure(lambda)) if held.is_some() && id == lambda => {
                let tokens = &self.program.tokens;
                if !tokens.is(tokens.at_offset(self.start(value)), Op::OpenBracket)
                    || !self.callable_default(&from)
                    || self.program.decl(id).constraint.is_some()
                    || !self.closure(id).yes().is_some_and(|sig| self.fixed_signature(sig))
                {
                    return None;
                }
            }
            (ExprKind::Name { path, .. }, TyKind::Enum(owner @ Owner::Script(id))) if held.is_some() => {
                let [class, item] = self.program.path(path) else { return None };
                let Found::Decl(member) = self.program.found(value, &self.library) else { return None };
                let decl = self.program.decl(id);
                if self.is_scoped(owner) != Some(true)
                    || decl.scope != Program::FILE
                    || class.name != decl.name
                    || class.args.is_some()
                    || item.args.is_some()
                    || self.program.decl(member).kind != DeclKind::Enumerator
                {
                    return None;
                }
            }
            _ => return None,
        }
        if !self.fixed_default_function(function) || !self.constructors(to).complete {
            return None;
        }
        let signature = self.signature(function).yes()?;
        (self.fixed_signature(signature) && held.is_none_or(|ty| self.convert(&from, ty, How::Copy).is_no()))
            .then_some(from)
    }

    fn check_default_type(&mut self, param: DeclId, value: ExprId, to: QTy) {
        let Some(function) = self.context.function else { return };
        let function = self.program.decl(function);
        if self.program.extent != Extent::Whole
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || function.kind != DeclKind::Function
            || function.live != Live::Always
            || !function.templates.is_empty()
            || function.flags.has(Flags::SPECIALIZED)
            || function.flags.has(Flags::FRIEND)
            || function.scope != Program::FILE
                && !self.context.class.is_some_and(|class| {
                    let owner = self.program.decl(class);
                    owner.scope == Program::FILE
                        && owner.templates.is_empty()
                        && owner.arguments.is_none()
                        && owner.inner == Some(function.scope)
                        && !self.program.scope_of(function.scope).unsure
                })
        {
            return;
        }
        let decl = *self.program.decl(param);
        let source = self.program.expr_kind(value);
        let from = match self.types.kind(to.id) {
            TyKind::Number(_) | TyKind::Enum(_) => {
                if let ExprKind::Braces { items, designated: false } = source {
                    if items.len() > 1
                        && self.program.list(items).all(|id| matches!(self.program.expr_kind(id), ExprKind::Literal(_)))
                    {
                        let problem = Problem::TooMany { ty: to, given: items.len() as u16, most: 1 };
                        self.report(decl.at, problem, &[]);
                    }
                    return;
                }
                let text =
                    |id| matches!(self.program.expr_kind(id), ExprKind::Literal(Literal::Text { wide: false, .. }));
                let joined =
                    matches!(source, ExprKind::Binary { op: Op::Plus, left, right } if text(left) && text(right));
                if !(self.number_of(to) == Some(Number::Bool) && text(value) || self.number_of(to).is_some() && joined)
                {
                    return;
                }
                self.types.pointer(QTy::number(Number::Char).with_const(true))
            }
            TyKind::Delegate(_) => {
                let number = matches!(source, ExprKind::Literal(Literal::Number(_, Some(_))));
                let enumerator = matches!(self.program.found(value, &self.library), Found::Decl(id) if self.program.decl(id).kind == DeclKind::Enumerator);
                if !number && !enumerator {
                    return;
                }
                let from = self.value(value, Use::default());
                if self.is_open(from.ty) || self.is_zero_literal(&from) {
                    return;
                }
                from.ty
            }
            _ => return,
        };
        let parts = Parts { names: [decl.name, Symbol::NONE], types: [Some(from), Some(to)], ..Parts::default() };
        self.report(decl.at, Problem::Other { kind: &WRONG_DEFAULT, parts }, &[]);
    }

    fn defaults(&mut self, params: List, of_constructor: bool) {
        for k in 0..params.len() {
            let Some(param) = self.program.list::<DeclId>(params).nth(k) else { return };
            let init = self.program.decl(param).init;
            if matches!(init, Init::Value(value) if self.program.matches.contains_key(&value)) {
                continue;
            }
            if let Init::Value(value) = init {
                self.unused_value(value);
            }
            let count = self.reports.len();
            if init != Init::None {
                self.local(param);
            }
            if let Init::Value(value) = init {
                let start = self.start(value);
                let mut new = self.reports.split_off(count);
                let to = self.declared(param);
                if let [report] = &mut new[..] {
                    self.local_reference_default(param, value, to, report);
                }
                if new.is_empty()
                    && self.is_of(to, "std::unique_ptr")
                    && self.owned_class(to).is_some()
                    && self.in_plain_function()
                    && self.context.function.is_some_and(|id| self.program.decl(id).body.is_some())
                {
                    let from = self.value(value, Use::default());
                    if self.callable_default(&from) {
                        self.report(start, Problem::Convert { how: How::Copy, from: from.ty, to }, &[from]);
                    }
                }
                if new.is_empty() {
                    if let Some(from) = self.refused_value_default(value, to) {
                        self.report(start, Problem::Convert { how: How::Copy, from: from.ty, to }, &[from]);
                    } else if let Some(problem) = self.missing_tuple_part(value, to, Some(param)) {
                        self.report(self.program.decl(param).at, problem, &[]);
                    }
                }
                if new.iter().all(|report| report.at > start) {
                    self.check_default_type(param, value, to);
                }
                let reference = !self.checks_default(to, value, of_constructor);
                self.reports.extend(new.into_iter().filter(|report| report.at <= start && !reference));
            }
        }
    }

    fn deduced(&mut self, result: Option<TypeNodeId>) -> QTy {
        let Some(node) = result.filter(|&node| self.has_auto(node)) else { return QTy::UNKNOWN };
        let returned = std::mem::take(&mut self.returned);
        let Some(&(_, first)) = returned.first() else { return QTy::VOID };
        if returned.iter().any(|(_, value)| self.is_open(value.ty)) {
            return QTy::UNKNOWN;
        }
        if first.ty.id == QTy::VOID.id {
            return if returned.iter().all(|(_, value)| value.ty.id == first.ty.id) { QTy::VOID } else { QTy::UNKNOWN };
        }
        let result = self.deduce_auto(node, &first);
        let same = returned[1..].iter().all(|(_, value)| self.deduce_auto(node, value) == result);
        if same {
            return result;
        }
        let pointed = |ty: QTy| match self.types.kind(ty.id) {
            TyKind::Pointer(to) => Some(to),
            _ => None,
        };
        let odd = returned[1..].iter().find(|(_, value)| match (pointed(first.ty), pointed(value.ty)) {
            (Some(one), Some(other)) => one.id == other.id && one.constant != other.constant,
            _ => first.ty.id == TyId::NULL && self.number_of(value.ty).is_some(),
        });
        if let Some(&(at, value)) = odd {
            let parts = Parts { types: [Some(first.ty), Some(value.ty)], ..Parts::default() };
            self.report(at, Problem::Other { kind: &TWO_RESULTS, parts }, &[value]);
        }
        QTy::UNKNOWN
    }

    pub fn returns(&mut self, function: DeclId) -> QTy {
        let decl = self.program.decl(function);
        if decl.live != Live::Always || decl.body.is_none() {
            return QTy::UNKNOWN;
        }
        self.walk_function(function);
        self.bodies.get(&function).copied().unwrap_or(QTy::UNKNOWN)
    }

    pub(super) fn has_auto(&self, node: TypeNodeId) -> bool {
        self.program.auto_leaf(node).is_some()
    }

    pub fn statement(&mut self, stmt: StmtId) {
        self.statement_after(stmt, None);
    }

    fn mark_operator_statement(&mut self, before: usize, stmt: StmtId) {
        let Some([report]) = self.reports.get(before..) else { return };
        let Some(id) = self.context.function else { return };
        let (kind, span) = self.program.stmts[stmt.0 as usize];
        if report.in_instance
            && (span.start..span.end).contains(&report.at)
            && matches!(kind, StmtKind::Local(_) | StmtKind::Expr(_) | StmtKind::Return(_))
            && self.is_in_instance(id)
            && matches!(self.program.decl(id).kind, DeclKind::Conversion | DeclKind::Operator(Op::Arrow | Op::Equal))
        {
            self.statement_issue((report.at, report.problem), span.start);
        }
    }

    fn statement_after(&mut self, stmt: StmtId, guard: Option<u32>) -> bool {
        let statement = self.program.stmt_kind(stmt);
        match statement {
            StmtKind::Local(locals) => self.each(locals, |typer, local| {
                if typer.context.behind_return || typer.context.live == Live::Discarded {
                    typer.inactive_locals.insert(DeclId(local));
                } else if let Some(at) = guard {
                    typer.local_guards.insert(DeclId(local), at);
                }
                typer.local(DeclId(local));
                if typer.context.arguments.is_some() && typer.context.live == Live::Always {
                    typer.instance_constant(DeclId(local));
                }
            }),
            StmtKind::Bindings { locals, value } => {
                let before = self.reports.len();
                let result = self.value(value, Use::default());
                self.bind(locals, result);
                if self.reports.len() == before && !self.program.results.is_empty() {
                    if let Some((at, names)) = self.vector_result_parameter(locals, value) {
                        let parts = Parts { names, ..Parts::default() };
                        self.report(at, Problem::Other { kind: &VECTOR_RESULTS, parts }, &[]);
                    }
                }
            }
            StmtKind::Expr(expr) => {
                let count = self.reports.len();
                self.value(expr, Use::default());
                if self.reports.len() == count {
                    self.check_assigned_results(expr);
                    if let Some((at, problem)) = self.shared_read(expr) {
                        self.report(at, problem, &[]);
                    }
                }
                self.refuse_arms(expr);
                self.refuse_index(expr);
                return self.noreturn_calls.contains(&expr);
            }
            StmtKind::Return(value) => self.returned_value(value, self.program.stmts[stmt.0 as usize].1.start),
            StmtKind::Block(list) => {
                // The compiler never reads a `defer` behind the `return` of its block.
                let mut returned = false;
                let mut exited = false;
                let outer_exit = self.context.after_exit;
                let outside = self.context.behind_return;
                let prefix = self.context.in_body_prefix;
                let empty_test = self.instances.empty_test.take();
                self.context.in_body_prefix =
                    self.context.function.and_then(|id| self.program.decl(id).body) == Some(stmt);
                let mut guard = guard;
                for k in list.start..list.end {
                    let inner = StmtId(self.program.lists[k as usize]);
                    let kind = self.program.stmt_kind(inner);
                    if returned && matches!(kind, StmtKind::Defer(_)) {
                        continue;
                    }
                    if (returned || exited) && self.starts_path(inner) {
                        self.context.behind_return = outside;
                        exited = false;
                    }
                    self.context.after_exit = outer_exit || exited;
                    if let (Some(function), Some(args)) = (self.context.function, self.context.arguments) {
                        if !self.instance_statement(inner, function, args) {
                            continue;
                        }
                    } else if exited && !outer_exit && self.context.arguments.is_none() {
                        let span = self.program.stmts[inner.0 as usize].1;
                        self.skipped.push((span.start as usize, span.end as usize));
                    }
                    let before = self.reports.len();
                    exited |= self.statement_after(inner, guard);
                    if self.context.in_body_prefix && self.reports.len() == before {
                        if let Some((at, problem)) = self.constraint_query(kind) {
                            self.report(at, problem, &[]);
                        }
                        self.check_omission(kind);
                        let owner = self.shared_vector_statement(kind).or_else(|| self.demanded_owner(kind));
                        if let Some((at, problem)) = owner {
                            self.report(at, problem, &[]);
                        }
                    } else if self.context.in_body_prefix && self.context.arguments.is_some() {
                        self.mark_operator_statement(before, inner);
                    }
                    if (self.context.in_body_prefix || self.instances.empty_test.is_some())
                        && !self.straight_line(inner)
                    {
                        self.context.in_body_prefix = false;
                        if !matches!(kind, StmtKind::If { test, .. } if test == self.instances.empty_test) {
                            self.instances.empty_test = None;
                        }
                    }
                    guard = match kind {
                        StmtKind::If { test, yes, no: None, constant: false, .. } => self.guarded_return(test, yes),
                        StmtKind::Local(_) | StmtKind::Expr(_) => guard,
                        _ => None,
                    };
                    if matches!(kind, StmtKind::Return(_)) {
                        returned = true;
                        self.context.behind_return = true;
                    }
                }
                self.context.behind_return = outside;
                self.context.after_exit = outer_exit;
                self.context.in_body_prefix = prefix;
                self.instances.empty_test = empty_test;
                return exited;
            }
            StmtKind::If { first, test, yes, no, constant } => {
                self.condition(first, test, true);
                let chosen = if constant { test.and_then(|test| self.constant(test)).map(is_true) } else { None };
                let left = self.arm(yes, constant && chosen != Some(true), chosen.is_none());
                let right = no.is_some_and(|no| {
                    if constant {
                        self.arm(no, chosen != Some(false), chosen.is_none())
                    } else {
                        self.statement_after(no, self.guarded_return(test, yes))
                    }
                });
                let selected = chosen.or_else(|| self.literal_test(test?));
                return match selected {
                    Some(true) => left,
                    Some(false) => right,
                    None => left && right,
                };
            }
            StmtKind::While { first, test, body } => {
                self.condition(first, test, false);
                self.statement(body);
                return test.and_then(|test| self.literal_test(test)) == Some(true) && !self.breaks_loop(body);
            }
            StmtKind::Do { body, test } => {
                let exits = self.statement_after(body, None);
                self.condition(None, Some(test), false);
                return exits && self.without_jump(body)
                    || self.literal_test(test) == Some(true) && !self.breaks_loop(body);
            }
            StmtKind::For { first, test, step, body } => {
                if let Some(first) = first {
                    self.statement(first);
                }
                if test.is_some() {
                    self.condition(None, test, false);
                }
                if let Some(step) = step {
                    self.value(step, Use::default());
                }
                self.statement(body);
                return test.is_none_or(|test| self.literal_test(test) == Some(true)) && !self.breaks_loop(body);
            }
            StmtKind::Each { locals, bindings, range, body } => {
                self.each_of(locals, bindings, range);
                let prefix_range = self.context.in_body_prefix.then_some(range);
                self.within(Context { prefix_range, ..self.context }, |typer| typer.statement(body));
            }
            StmtKind::Switch { first, test, body } => return self.switch(first, test, body),
            StmtKind::Case(Some(value)) => {
                self.value(value, Use::default());
            }
            StmtKind::Throw(Some(value)) => {
                let thrown = self.value(value, Use::default());
                self.refuse_index_for(thrown.ty, value);
            }
            StmtKind::Assert(value) => {
                if let ExprKind::Binary { op: Op::Greater, left, .. } = self.program.expr_kind(value) {
                    self.check_size_argument(left);
                }
                self.value(value, Use::default());
                let in_instance = self.context.live == Live::Always && self.context.arguments.is_some();
                if in_instance && self.constant(value).is_some_and(|value| !is_true(value)) {
                    self.refuse_assert(self.start(value));
                }
            }
            StmtKind::Try { body, handlers } => {
                let mut exits = self.statement_after(body, None) && !handlers.is_empty();
                for k in handlers.start..handlers.end {
                    exits &= self.handler(StmtId(self.program.lists[k as usize]));
                }
                return exits;
            }
            StmtKind::Defer(inner) => {
                let before = self.reports.len();
                self.statement(inner);
                if let Some(proof) = self.deferred_choice(inner, before) {
                    self.reports[before].local = Some(proof);
                } else if let Some(lambda) = self.context.lambda {
                    for index in before..self.reports.len() {
                        if let Some(check) = self.deferred_field(lambda, inner, self.reports[index]) {
                            self.reports[index].local = Some(check);
                        }
                    }
                }
            }
            StmtKind::Opaque => self.returned.push((0, Value::UNKNOWN)),
            StmtKind::Case(None) | StmtKind::Throw(None) | StmtKind::Quiet => {}
        }
        matches!(statement, StmtKind::Return(_) | StmtKind::Throw(_))
    }

    fn guarded_return(&self, test: Option<ExprId>, yes: StmtId) -> Option<u32> {
        if self.context.live != Live::Always || self.context.behind_return {
            return None;
        }
        let last = match self.program.stmt_kind(yes) {
            StmtKind::Block(list) if !list.is_empty() => StmtId(self.program.lists[list.end as usize - 1]),
            _ => yes,
        };
        if !matches!(self.program.stmt_kind(last), StmtKind::Return(_)) {
            return None;
        }
        let test = test?;
        self.number_of(self.values[test.0 as usize]?.ty)?;
        let Found::Decl(id) = self.program.found(test, &self.library) else { return None };
        (self.program.decl(id).kind == DeclKind::Parameter).then_some(self.program.stmts[last.0 as usize].1.start)
    }

    fn straight_line(&self, stmt: StmtId) -> bool {
        match self.program.stmt_kind(stmt) {
            StmtKind::Local(_) | StmtKind::Bindings { .. } | StmtKind::Expr(_) | StmtKind::Assert(_) => true,
            StmtKind::Block(list) => self.program.list(list).all(|inner| self.straight_line(inner)),
            StmtKind::Defer(inner) => self.straight_line(inner),
            StmtKind::Quiet => {
                let tokens = &self.program.tokens;
                let span = self.program.stmts[stmt.0 as usize].1;
                let k = tokens.at_offset(span.start);
                let Some(word) = tokens.name(k) else { return tokens.is(k, Op::Semicolon) };
                !matches!(word, Symbol::BREAK | Symbol::CONTINUE | Symbol::GOTO)
                    && !tokens.is(k + 1, Op::Colon)
                    && tokens.is(tokens.at_offset(span.end).saturating_sub(1), Op::Semicolon)
            }
            _ => false,
        }
    }

    pub(crate) fn after_exits(&self) -> &SpanIndex {
        self.after_exits.get_or_init(|| span_index(merge_spans(self.skipped.iter().copied())))
    }

    fn starts_path(&self, stmt: StmtId) -> bool {
        match self.program.stmt_kind(stmt) {
            StmtKind::Case(_) => true,
            StmtKind::Quiet => {
                let tokens = &self.program.tokens;
                let k = tokens.at_offset(self.program.stmts[stmt.0 as usize].1.start);
                tokens.name(k).is_some() && tokens.is(k + 1, Op::Colon)
            }
            _ => false,
        }
    }

    pub(super) fn refuse_assert(&mut self, at: u32) {
        self.report(at, Problem::Other { kind: &ASSERT_INSTANCE, parts: Parts::default() }, &[]);
    }

    fn each(&mut self, list: List, run: impl Fn(&mut Typer, u32)) {
        for k in list.start..list.end {
            run(self, self.program.lists[k as usize]);
        }
    }

    /// `catch (const std::string& e) { e = e; }` compiles.
    fn caught(&mut self, locals: List) {
        for local in self.program.list::<DeclId>(locals).collect::<Vec<_>>() {
            let ty = self.declared(local);
            let (of, binding) = self.types.referred(ty);
            if binding == Some(Binding::Lvalue) && matches!(self.types.kind(of.id), TyKind::Number(_)) {
                continue;
            }
            let of = of.without_const();
            let ty = binding.map_or(of, |binding| self.types.reference(of, binding));
            self.set_declared(local, ty);
        }
    }

    fn handler(&mut self, handler: StmtId) -> bool {
        let StmtKind::Block(list) = self.program.stmt_kind(handler) else { return self.statement_after(handler, None) };
        let mut exits = false;
        for k in list.start..list.end {
            let stmt = StmtId(self.program.lists[k as usize]);
            let caught = k == list.start && k + 1 < list.end;
            match self.program.stmt_kind(stmt) {
                StmtKind::Local(locals) if caught => self.caught(locals),
                _ => exits = self.statement_after(stmt, None),
            }
        }
        exits
    }

    fn arm(&mut self, body: StmtId, dead: bool, unsure: bool) -> bool {
        if !dead {
            return self.statement_after(body, None);
        }
        if self.context.arguments.is_some() {
            self.returned.push((0, Value::UNKNOWN));
            return false;
        }
        let live = if self.context.live == Live::Always { Live::Discarded } else { self.context.live };
        let count = self.returned.len();
        let exits = self.within(Context { live, ..self.context }, |typer| typer.statement_after(body, None));
        if self.returned.len() > count {
            self.returned.truncate(count);
            if unsure {
                self.returned.push((0, Value::UNKNOWN));
            }
        }
        exits
    }

    fn condition(&mut self, first: Option<StmtId>, test: Option<ExprId>, is_if: bool) {
        if let Some(first) = first {
            self.statement(first);
        }
        let Some((value, at)) = self.tested(first, test) else { return };
        if !is_if && matches!(self.types.kind(value.ty.id), TyKind::Closure(lambda) if !self.has_captures(lambda)) {
            return;
        }
        if value.ty.id != QTy::VOID.id && self.truth(&value).is_no() {
            self.report(at, Problem::Condition { ty: value.ty }, &[value]);
        }
    }

    fn tested(&mut self, first: Option<StmtId>, test: Option<ExprId>) -> Option<(Value, u32)> {
        if let Some(test) = test {
            let value = self.value(test, Use::default());
            self.refuses_several(test);
            self.refuse_arms(test);
            self.refuse_index(test);
            return Some((value, self.start(test)));
        }
        let StmtKind::Local(locals) = self.program.stmt_kind(first?) else { return None };
        let local = self.program.list::<DeclId>(locals).last()?;
        let ty = self.declared(local);
        Some((Value::object(self.types.referred(ty).0, Shape::Name), self.program.decl(local).at))
    }

    fn literal_test(&self, test: ExprId) -> Option<bool> {
        match self.program.expr_kind(test) {
            ExprKind::Literal(Literal::Number(_, Some(value))) => Some(is_true(value)),
            _ => None,
        }
    }

    fn breaks_loop(&self, stmt: StmtId) -> bool {
        let p = &self.program;
        match p.stmt_kind(stmt) {
            StmtKind::Block(list) => p.list(list).any(|id| self.breaks_loop(id)),
            StmtKind::If { test, yes, no, .. } => {
                let selected = test.and_then(|test| self.literal_test(test));
                selected != Some(false) && self.breaks_loop(yes)
                    || selected != Some(true) && no.is_some_and(|no| self.breaks_loop(no))
            }
            StmtKind::Try { body, handlers } => {
                self.breaks_loop(body) || p.list(handlers).any(|id| self.breaks_loop(id))
            }
            StmtKind::Opaque => true,
            StmtKind::Quiet | StmtKind::Expr(_) => {
                let span = p.stmts[stmt.0 as usize].1;
                (p.tokens.at_offset(span.start)..p.tokens.at_offset(span.end))
                    .any(|k| matches!(p.tokens.name(k), Some(Symbol::BREAK | Symbol::GOTO)))
            }
            _ => false,
        }
    }

    fn without_jump(&self, body: StmtId) -> bool {
        let span = self.program.stmts[body.0 as usize].1;
        let tokens = &self.program.tokens;
        (tokens.at_offset(span.start)..tokens.at_offset(span.end))
            .all(|k| !matches!(tokens.name(k), Some(Symbol::BREAK | Symbol::CONTINUE | Symbol::GOTO)))
    }

    fn switch(&mut self, first: Option<StmtId>, test: Option<ExprId>, body: StmtId) -> bool {
        if let Some(first) = first {
            self.statement(first);
        }
        let tested = self.tested(first, test);
        let exits = self.statement_after(body, None);
        if let Some((value, at)) = tested.filter(|(value, _)| !self.is_open(value.ty)) {
            self.switch_cases(test, body, value, at);
        }
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return false };
        exits
            && self.program.list(list).any(|id| self.program.stmt_kind(id) == StmtKind::Case(None))
            && self.without_jump(body)
    }

    fn switch_cases(&mut self, test: Option<ExprId>, body: StmtId, value: Value, at: u32) {
        let fits = match self.types.kind(value.ty.id) {
            TyKind::Number(number) => !number.is_float(),
            TyKind::Enum(_) => true,
            TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Null => false,
            TyKind::Class(..) => return self.class_cases(body, value, at),
            _ => return,
        };
        if !fits {
            let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
            let checked = test.is_some() && value.shape == Shape::Literal;
            self.report_body(at, Problem::Other { kind: &SWITCH, parts }, &[value], checked);
            return;
        }
        let integer = test.is_some() && matches!(self.types.kind(value.ty.id), TyKind::Number(_));
        if integer
            && self.context.in_body_prefix
            && !self.context.after_exit
            && self.context.class.is_none()
            && self.context.lambda.is_none()
            && self.context.live == Live::Always
            && !self.instances.querying
            && self.program.extent == Extent::Whole
        {
            self.check_case_entry(body);
        }
        let checked = self.checked_body(at).filter(|_| integer);
        for case in self.cases(body) {
            let label = self.value(case, Use::default());
            if let Some(start) = checked.filter(|_| matches!(self.types.kind(label.ty.id), TyKind::Number(_))) {
                self.case_bodies.insert(case, start);
            }
            let scoped = |ty: QTy| match self.types.kind(ty.id) {
                TyKind::Enum(owner) => self.is_scoped(owner) == Some(true),
                _ => false,
            };
            let wrong = match self.types.kind(label.ty.id) {
                TyKind::Array(..) => label.shape == Shape::Literal,
                TyKind::Pointer(_) => {
                    label.shape == Shape::Name && matches!(self.types.kind(value.ty.id), TyKind::Number(_))
                }
                TyKind::Null => true,
                TyKind::Number(_) => scoped(value.ty),
                TyKind::Enum(_) => {
                    let other = scoped(value.ty) && value.ty.id != label.ty.id;
                    scoped(label.ty) && (other || matches!(self.types.kind(value.ty.id), TyKind::Number(_)))
                }
                _ => false,
            };
            if wrong {
                let parts = Parts { types: [Some(label.ty), Some(value.ty)], ..Parts::default() };
                self.report(self.start(case), Problem::Other { kind: &CASE, parts }, &[label]);
            }
        }
    }

    fn class_cases(&mut self, body: StmtId, value: Value, at: u32) {
        let conversions = self.conversions(value.ty);
        if !conversions.complete || !conversions.list.is_empty() && !self.is_of(value.ty, "std::string") {
            return;
        }
        let held =
            ["std::vector", "std::deque", "std::list", "std::map", "std::set", "std::unordered_map", "json_value"];
        let refused = self.is_script_class(value.ty) || held.iter().any(|name| self.is_of(value.ty, name));
        if refused && self.cases(body).is_empty() {
            let mut skipped_generic = false;
            let mut compares = |typer: &mut Typer, op| {
                let set = typer.operators(op, value.ty, None);
                !set.complete
                    || typer.takes_first(&set, value.ty, &mut skipped_generic)
                    || typer.has_far_operator(op, [Some(value.ty), None])
            };
            if self.is_script_class(value.ty) && (compares(self, Op::Equal) || compares(self, Op::Spaceship)) {
                return;
            }
            let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
            let kind = if skipped_generic { &SWITCH_COMPARISON } else { &SWITCH };
            self.report(at, Problem::Other { kind, parts }, &[value]);
            return;
        }
        for case in self.cases(body) {
            let label = self.value(case, Use::default());
            if self.operator(Op::Equal, &value, Some(&label)).is_no() {
                let problem = Problem::Operand { op: Op::Equal, left: value.ty, right: Some(label.ty) };
                self.report(self.start(case), problem, &[value, label]);
                return;
            }
        }
    }

    fn takes_first(&mut self, set: &Overloads, class: QTy, skipped_generic: &mut bool) -> bool {
        set.list.iter().any(|one| {
            let first = self.types.signature(one.signature).params.first().copied();
            let first = first.map(|param| self.types.referred(param).0);
            if one.templates > 0
                && first.is_some_and(|ty| self.types.is_generic(ty))
                && !self.is_constrained(one)
                && one.decl.is_some_and(|id| {
                    let decl = self.program.decl(id);
                    decl.name == Symbol::operator(Op::Equal)
                        && decl.body.is_some()
                        && !decl.flags.has(Flags::SPECIALIZED)
                })
            {
                *skipped_generic = true;
                return false;
            }
            one.on_object || first.is_none_or(|first| self.is_open(first) || !self.relation(class, first).is_no())
        })
    }

    fn cases(&self, body: StmtId) -> Vec<ExprId> {
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return Vec::new() };
        self.program
            .list::<StmtId>(list)
            .filter_map(|stmt| match self.program.stmt_kind(stmt) {
                StmtKind::Case(value) => value,
                _ => None,
            })
            .collect()
    }

    fn wanted_result(&mut self) -> Wanted {
        let Some(function) = self.context.lambda.or(self.context.function) else { return Wanted::Deduced };
        match self.program.decl(function).ty {
            Some(node) if self.has_auto(node) => Wanted::Deduced,
            Some(_) => {
                let ty = self.declared(function);
                Wanted::Known(self.for_instance(ty))
            }
            None if self.program.decl(function).kind == DeclKind::Lambda => Wanted::Deduced,
            None => Wanted::Nothing,
        }
    }

    fn deduces_result(&self) -> bool {
        let Some(id) = self.context.lambda.or(self.context.function) else { return false };
        let decl = self.program.decl(id);
        match decl.ty.map(|ty| self.program.node(ty)) {
            Some(TypeNode::Auto) => decl.kind == DeclKind::Function,
            Some(TypeNode::Opaque) if decl.kind == DeclKind::Lambda => {
                let Some(body) = decl.body else { return false };
                let tokens = &self.program.tokens;
                let open = tokens.at_offset(self.program.stmts[body.0 as usize].1.start);
                open >= 5
                    && tokens.is(open - 5, Op::Arrow)
                    && tokens.name(open - 4) == Some(Symbol::DECLTYPE)
                    && tokens.is(open - 3, Op::OpenParen)
                    && tokens.name(open - 2) == Some(Symbol::AUTO)
                    && tokens.is(open - 1, Op::CloseParen)
            }
            _ => false,
        }
    }

    fn returned_count(&self, expr: ExprId) -> Option<(u32, u32)> {
        let function = self.context.function.filter(|_| self.context.lambda.is_none())?;
        let most = *self.program.several.get(&self.program.decl(function).ty?)?;
        if self.several_results(expr).is_some_and(|(_, count)| count == most) {
            return Some((most, 1));
        }
        let given = match self.program.yields.get(&expr) {
            Some(&given) => given,
            None => return self.is_one_value(expr).then_some((most, 1)),
        };
        (most != given).then_some((most, given))
    }

    fn is_one_value(&self, expr: ExprId) -> bool {
        let found = match self.program.expr_kind(expr) {
            ExprKind::Literal(_) => return true,
            ExprKind::Call { callee, args } if args.len() == 2 => {
                return matches!(self.program.found(callee, &self.library), Found::Library(LibraryName::Function(k))
                    if self.library.function_name(k) == "std::make_pair");
            }
            ExprKind::Name { .. } => self.program.found(expr, &self.library),
            _ => return false,
        };
        matches!(found, Found::Decl(id) if matches!(self.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter | DeclKind::Field))
    }

    fn comma_for_tuple(&self, expr: ExprId, from: QTy, to: QTy) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(to.id) else { return false };
        if self.library.type_name(k) != "std::tuple" || self.context.lambda.is_some() {
            return false;
        }
        let Some(id) = self.context.function else { return false };
        let function = self.program.decl(id);
        let parts = self.types.args(args);
        function.kind == DeclKind::Function
            && function.live == Live::Always
            && function.templates.is_empty()
            && self.program.yields.get(&expr) == Some(&2)
            && matches!(self.types.kind(from.id), TyKind::Number(_))
            && parts.len() == 2
            && parts.iter().all(|arg| matches!(self.types.kind(arg.id), TyKind::Number(_)))
    }

    fn braced_results(&self, items: List, at: u32) -> bool {
        let p = &self.program;
        let Some(caller) = self.context.function.map(|id| p.decl(id)) else { return false };
        let Some(&results) = caller.ty.and_then(|node| p.results.get(&node)) else { return false };
        self.context.in_body_prefix
            && !self.context.behind_return
            && self.checked_caller(caller.scope, at)
            && p.stuck.is_empty()
            && items.len() == 2
            && items.len() == results.len()
            && p.list(results).all(|ty| matches!(p.node(ty), TypeNode::Named { path, .. }
                if matches!(p.path(path), [one] if one.args.is_none() && Number::named(p.tokens.names.text(one.name)).is_some())))
    }

    fn returned_value(&mut self, value: Option<ExprId>, at: u32) {
        let wanted = self.wanted_result();
        let Some(expr) = value else {
            self.returned.push((at, Value::temporary(QTy::VOID, Shape::Computed)));
            return;
        };
        let at = self.start(expr);
        if let Some((most, given)) = self.returned_count(expr) {
            self.value(expr, Use::default());
            let parts = Parts { numbers: [most.into(), given.into()], ..Parts::default() };
            let single = given == 1 && most > 1 && matches!(self.program.expr_kind(expr), ExprKind::Literal(_));
            self.report_body(at, Problem::Other { kind: &RETURN_COUNT, parts }, &[], single);
            return;
        }
        if matches!(self.program.expr_kind(expr), ExprKind::Braces { .. }) && self.deduces_result() {
            self.report(at, Problem::Other { kind: &RETURN_LIST, parts: Parts::default() }, &[]);
        }
        if let (Wanted::Known(to), None, ExprKind::Braces { items, designated: false }) =
            (&wanted, self.context.lambda, self.program.expr_kind(expr))
        {
            if self.braced_results(items, at) {
                self.report(at, Problem::Other { kind: &RESULT_LIST, parts: Parts::default() }, &[]);
            }
            let (to, items) = (*to, self.program.list(items).collect::<Vec<ExprId>>());
            if matches!(items[..], [one] if self.refuses_copy_in_braces(to, one, at)) {
                return;
            }
        }
        match wanted {
            Wanted::Known(to) if to.id != QTy::VOID.id => {
                if self.refuses_moved(to, expr) {
                    self.report(at, Problem::BindTemporary { to }, &[]);
                    return;
                }
                let before = self.reports.len();
                let from = self.value(expr, Use { wanted: Some(to), ..Use::default() });
                if before == self.reports.len() && self.is_open(from.ty) {
                    if let Some(problem) = self.missing_tuple_part(expr, to, None) {
                        self.report(at, problem, &[]);
                    }
                }
                if self.comma_for_tuple(expr, from.ty, to) {
                    self.report(at, Problem::Convert { how: How::Return, from: from.ty, to }, &[from]);
                } else if self.is_lost(expr, &from, to) {
                    self.report(at, Problem::BindTemporary { to }, &[from]);
                } else if !self.is_other_object(&from, to) {
                    self.initialise(to, &[expr], How::Return, at);
                }
            }
            Wanted::Deduced => {
                let from = self.value(expr, Use::default());
                let owner = self.context.lambda.or(self.context.function);
                let written = owner.and_then(|id| self.program.decl(id).ty);
                if let Some(TypeNode::Reference(inner, Binding::Rvalue)) = written.map(|node| self.program.node(node)) {
                    if self.context.lambda.is_some()
                        && self.program.node(inner) == TypeNode::Auto
                        && from.shape == Shape::Literal
                        && self.number_of(from.ty).is_some()
                    {
                        let to = self.types.reference(from.ty, Binding::Rvalue);
                        self.report(at, Problem::BindTemporary { to }, &[from]);
                    }
                }
                let by_value =
                    written.map_or(self.context.lambda.is_some(), |node| self.program.node(node) == TypeNode::Auto);
                if by_value && (self.context.lambda.is_some() || self.checks_index_use()) {
                    if self.context.lambda.is_some() {
                        self.refuse_arms(expr);
                    }
                    self.refuse_index(expr);
                }
            }
            Wanted::Known(_) | Wanted::Nothing => {
                let from = self.value(expr, Use::default());
                let kind = self.types.kind(from.ty.id);
                let function = self.context.function.map(|function| self.program.decl(function).kind);
                let asked = !matches!(wanted, Wanted::Nothing)
                    || matches!(function, Some(DeclKind::Constructor | DeclKind::Destructor));
                let refused = asked
                    && matches!(
                        kind,
                        TyKind::Number(_)
                            | TyKind::Null
                            | TyKind::Pointer(_)
                            | TyKind::Array(..)
                            | TyKind::Braces(_)
                            | TyKind::Class(..)
                            | TyKind::Enum(_)
                    );
                if refused {
                    let checked = function == Some(DeclKind::Constructor)
                        && self.context.lambda.is_none()
                        && match self.program.expr_kind(expr) {
                            ExprKind::Braces { items, designated: false } => items.is_empty(),
                            ExprKind::Literal(Literal::Number(_, Some(_))) => true,
                            _ => false,
                        };
                    let problem = Problem::Convert { how: How::Return, from: from.ty, to: QTy::VOID };
                    self.report_body(at, problem, &[from], checked);
                } else if asked
                    && matches!(kind, TyKind::Functions(_))
                    && self.context.in_body_prefix
                    && !self.context.after_exit
                    && self.program.stuck.is_empty()
                    && self.name_count(Symbol::IMPORT) == 0
                {
                    if let Some(name) = self.library_nonvalue(expr, from) {
                        static OVERLOAD: Kind = Kind {
                            rule: "undeclared",
                            text: "`std::{name}` names several functions, not a value to return",
                            live: &[Live::Always],
                            silent: None,
                        };
                        let parts = Parts { names: [name; 2], ..Parts::default() };
                        let before = self.reports.len();
                        if self.report(at, Problem::Other { kind: &OVERLOAD, parts }, &[]) {
                            self.reports[before].local = Some(crate::base::LocalCheck::Lookup);
                        }
                    }
                }
            }
        }
        let value = self.value(expr, Use::default());
        self.returned.push((at, value));
    }

    /// Only the forms the compiler is known to refuse: an own conversion operator may still give a lasting object.
    fn is_lost(&mut self, expr: ExprId, from: &Value, to: QTy) -> bool {
        let (target, Some(binding)) = self.types.referred(to) else { return false };
        let made = target.constant || binding == Binding::Rvalue;
        match (self.types.kind(from.ty.id), self.types.kind(target.id)) {
            (TyKind::Number(_), TyKind::Number(_)) => {
                let own = self.program.expr_kind(expr);
                matches!(own, ExprKind::Literal(_) | ExprKind::Binary { .. }) && from.place == Place::Temporary
                    || made && (from.ty.id != target.id || from.place == Place::Temporary)
            }
            (TyKind::Enum(owner), TyKind::Number(_)) => made && self.is_scoped(owner) == Some(false),
            (TyKind::Null, TyKind::Class(..)) => made && self.is_of(target, "std::string"),
            (TyKind::Array(..), TyKind::Class(Owner::Library(k), _)) => {
                from.shape == Shape::Literal && self.library.type_name(k) == "std::string"
            }
            (TyKind::Class(..), TyKind::Class(..)) => {
                let text = self.is_of(from.ty, "std::string") && self.is_of(target, "std::string");
                if text {
                    return from.place == Place::Temporary || from.place == Place::Moved && !made;
                }
                let constructed = matches!(self.program.expr_kind(expr), ExprKind::Binary { op: Op::Comma, right, .. }
                    if matches!(self.program.expr_kind(right), ExprKind::Construct { .. }));
                made && constructed
                    && from.place == Place::Temporary
                    && from.ty.id == target.id
                    && self.is_script_class(target)
                    && self.has_no_bases_or_conversions(target)
            }
            _ => false,
        }
    }

    fn is_fresh(&self, value: &Value) -> bool {
        let kind = self.types.kind(value.ty.id);
        let kept = match value.shape {
            Shape::Field => value.place != Place::Moved,
            Shape::Index | Shape::Pointee => true,
            _ => false,
        };
        value.place != Place::Object
            && !kept
            && !self.is_open(value.ty)
            && matches!(
                kind,
                TyKind::Number(_) | TyKind::Null | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Class(..)
            )
    }

    fn is_no_pointer(&mut self, value: &Value) -> bool {
        match self.types.kind(value.ty.id) {
            TyKind::Number(_) => value.shape != Shape::Literal && !value.ty.constant,
            TyKind::Enum(owner) => self.is_scoped(owner) == Some(true),
            TyKind::Class(Owner::Script(_), _) => {
                let conversions = self.conversions(value.ty);
                conversions.complete && conversions.list.is_empty()
            }
            TyKind::Class(Owner::Library(k), _) => {
                matches!(
                    self.library.type_name(k),
                    "std::string" | "std::vector" | "std::vector_iterator" | "std::unique_ptr"
                )
            }
            _ => false,
        }
    }

    /// `const B& f() { return a; }` compiles for an `A a`: the compiler does not compare these types.
    fn is_other_object(&self, from: &Value, to: QTy) -> bool {
        let (target, Some(_)) = self.types.referred(to) else { return false };
        let is_class = matches!(self.types.kind(from.ty.id), TyKind::Class(..));
        is_class && from.place == Place::Object && from.ty.id != target.id
    }

    fn note_local_object(&mut self, decl: &Decl, class: DeclId) {
        let owner = self.program.decl(class);
        let Some(inner) = owner.inner else { return };
        let block = self.program.scope_of(decl.scope);
        if block.kind != ScopeKind::Block
            || block.unsure
            || self.context.live != Live::Always
            || self.context.behind_return
            || self.context.arguments.is_some()
            || decl.live != Live::Always
            || decl.flags.has(Flags::EXTERN)
            || decl.at <= owner.at
        {
            return;
        }
        if owner.flags.has(Flags::SPECIALIZED) {
            if self.context.after_exit {
                return;
            }
            let Some(parent) = block.parent else { return };
            let scope = self.program.scope_of(parent);
            let Some(id) = scope.owner.filter(|_| scope.kind == ScopeKind::Function) else { return };
            let function = self.program.decl(id);
            if function.kind != DeclKind::Function || function.scope != Program::FILE || !function.templates.is_empty()
            {
                return;
            }
        } else if decl.scope != owner.scope || !owner.templates.is_empty() || owner.arguments.is_some() {
            return;
        }
        if self.uses_default_fields(decl) {
            self.program.scopes[inner.0 as usize].local_object.get_or_insert(decl.at);
        }
    }

    pub(super) fn uses_default_fields(&self, decl: &Decl) -> bool {
        match decl.init {
            Init::None => true,
            Init::Braces(value) => {
                matches!(self.program.expr_kind(value), ExprKind::Braces { items, .. } if items.is_empty())
            }
            _ => false,
        }
    }

    pub fn local(&mut self, id: DeclId) {
        let decl = *self.program.decl(id);
        if !matches!(decl.kind, DeclKind::Variable | DeclKind::Field | DeclKind::Parameter) {
            return;
        }
        let named = |kind| Problem::Other { kind, parts: Parts { names: [decl.name; 2], ..Parts::default() } };
        let Some(node) = decl.ty else {
            self.visit_init(decl.init);
            return;
        };
        self.check_formed_local(&decl, node);
        if let (TypeNode::Reference(..), Init::Value(expr)) = (self.program.node(node), decl.init) {
            if matches!(self.program.expr_kind(expr), ExprKind::Member { .. }) {
                let count = self.reports.len();
                self.value(expr, Use::default());
                self.drop_private_reads(count, &[expr], true);
                self.drop_arrows_in(count, expr);
            } else {
                self.check_bound_element(expr);
            }
        }
        if let (DeclKind::Variable, Init::Value(expr)) = (decl.kind, decl.init) {
            self.check_static_source(&decl, expr);
        }
        if self.has_auto(node) {
            let before = self.reports.len();
            let mut found = self.visit_init(decl.init);
            let mut from_temporary = false;
            if self.reports.len() == before
                && matches!(self.program.node(node), TypeNode::Reference(inner, Binding::Lvalue)
                    if self.program.node(inner) == TypeNode::Auto)
            {
                if let Some((value, _)) = &mut found {
                    if let Some(result) = self.temporary_result(*value) {
                        *value = result;
                        from_temporary = true;
                    }
                }
            }
            if let (TypeNode::Auto, DeclKind::Variable, Init::Value(expr)) =
                (self.program.node(node), decl.kind, decl.init)
            {
                self.check_callable_result(&decl, expr, before);
                if before == self.reports.len() {
                    if let Some((at, problem)) = self.shared_choice(expr, None) {
                        self.report(at, problem, &[]);
                        return;
                    }
                }
            }
            if let Some(problem) = self.auto_problem(node, decl.name, decl.init, found) {
                let checked = match (self.program.node(node), decl.init) {
                    (TypeNode::Pointer(_), Init::Value(expr)) => {
                        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(..)))
                    }
                    (TypeNode::Auto, Init::Value(expr)) => {
                        matches!(self.program.expr_kind(expr), ExprKind::Braces { items, designated: false }
                            if self.program.list(items).any(|item| matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Text { .. }))))
                    }
                    _ => false,
                };
                let at = found.map_or(decl.at, |(_, at)| at);
                let before = self.reports.len();
                if self.report_body(at, problem, &[], checked)
                    && matches!(problem, Problem::Other { kind, .. } if kind == &MIXED_LIST)
                {
                    let Some(body) = self.local_accessor(at) else { return };
                    let Init::Value(expr) = decl.init else { return };
                    let ExprKind::Braces { items, .. } = self.program.expr_kind(expr) else { return };
                    let literal = |id| matches!(self.program.expr_kind(id), ExprKind::Literal(Literal::Number(..)));
                    if self.program.list(items).all(literal) {
                        self.reports[before].local = Some(crate::base::LocalCheck::AccessorLiteral(body));
                    }
                }
                if from_temporary {
                    self.mark_statement(before, decl.at);
                }
                return;
            }
            let plain = matches!(self.program.node(node), TypeNode::Auto) && matches!(decl.init, Init::Value(_));
            if let Some((_, ty)) = found.filter(|_| plain).and_then(|(value, _)| self.typeless_name(&value, |_| true)) {
                self.typeless.insert(id, (Several::Copied, ty));
            }
            let is_auto = match self.program.node(node) {
                TypeNode::Const(inner) => matches!(self.program.node(inner), TypeNode::Auto),
                other => matches!(other, TypeNode::Auto),
            };
            if let Init::Value(expr) = decl.init {
                if self.reports.len() == before
                    && decl.kind == DeclKind::Variable
                    && self.program.scope_of(decl.scope).kind == ScopeKind::Block
                    && self.refuse_deduced_arms(node, expr)
                {
                    return;
                }
            }
            if let (true, Some((Value { expr: Some(expr), .. }, _))) = (is_auto, found) {
                if self.refuse_arms(expr) || self.refuse_index(expr) {
                    return;
                }
            }
            if let (true, Init::Value(expr)) = (is_auto, decl.init) {
                if let Some((value, _)) = found {
                    if plain
                        && before == self.reports.len()
                        && self.is_of(value.ty, "std::vector")
                        && (decl.flags == Flags::default() || !self.shared_vector(value.ty))
                        && matches!(self.program.expr_kind(expr), ExprKind::Construct { braces: true, .. })
                    {
                        self.check_owner_initializer(value.ty, &decl);
                    }
                }
                if decl.kind == DeclKind::Variable && self.program.scope_of(decl.scope).kind == ScopeKind::Block {
                    self.refuses_several(expr);
                }
                if self.unseen(expr, 0).is_some() {
                    self.unseen.insert(id);
                }
            }
            match found {
                Some((value, at)) if value.ty.id == QTy::VOID.id => {
                    self.report(at, Problem::VoidValue, &[value]);
                }
                None if decl.init == Init::None && decl.kind == DeclKind::Variable => {
                    self.report(decl.at, named(&NO_INITIALIZER), &[]);
                }
                _ => {}
            }
            return;
        }
        let to = self.declared(id);
        if self.is_open(to) {
            if decl.live == Live::Always && self.checked_caller(decl.scope, decl.at) {
                self.check_local_query(&decl, node);
                self.required_arguments(node, to);
            }
        } else if let (DeclKind::Variable, TyKind::Class(Owner::Script(class), _)) = (decl.kind, self.types.kind(to.id))
        {
            self.note_local_object(&decl, class);
        }
        if to.id == QTy::VOID.id {
            let local = decl.kind == DeclKind::Variable && self.program.scope_of(decl.scope).kind == ScopeKind::Block;
            self.report_body(decl.at, named(&VOID_VARIABLE), &[], local);
            self.visit_init(decl.init);
            return;
        }
        let given = match decl.init {
            Init::Value(expr) => Some(expr),
            Init::Paren(args) => self.program.list(args).next(),
            _ => None,
        };
        if let (Some(expr), TyKind::Pointer(of), DeclKind::Variable) = (given, self.types.kind(to.id), decl.kind) {
            if !of.constant && matches!(self.program.expr_kind(expr), ExprKind::Literal(_)) {
                let from = self.value(expr, Use::default());
                if matches!(self.types.kind(from.ty.id), TyKind::Array(own, _) if own.id == of.id) {
                    self.report(self.start(expr), Problem::ConstLost { from: from.ty, to }, &[from]);
                    return;
                }
            }
        }
        if decl.kind == DeclKind::Variable {
            self.need_methods(to);
            if let Init::Value(expr) | Init::Braces(expr) = decl.init {
                if let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) {
                    let items: Vec<ExprId> = self.program.list(items).collect();
                    if matches!(items[..], [one] if self.refuses_copy_in_braces(to, one, self.start(expr))) {
                        return;
                    }
                }
            }
        }
        if let (DeclKind::Variable, Init::Value(expr)) = (decl.kind, decl.init) {
            if self.number_of(to).is_some() && self.refuses_several(expr) {
                return;
            }
            if let (field, Some(Binding::Lvalue)) = self.types.referred(to) {
                if !field.constant && self.number_of(field).is_some() && self.checks_index_use() {
                    self.check_weak_binding(expr, field);
                }
            }
            if self.refuses_moved(to, expr) {
                self.report(self.start(expr), Problem::BindTemporary { to }, &[]);
                return;
            }
        }
        match decl.init {
            Init::None => {
                // `const int32 A::k;` only repeats a field that has its value in the class.
                let first = self.program.tokens.at_offset(decl.at);
                let repeats = to.constant && first > 0 && self.program.tokens.is(first - 1, Op::Scope);
                if decl.kind == DeclKind::Variable && !decl.flags.has(Flags::EXTERN) && !repeats {
                    self.default_init(to, decl.name, decl.at);
                }
            }
            Init::Value(expr) => {
                let before = self.reports.len();
                let fits = self.initialise(to, &[expr], How::Copy, self.start(expr));
                if before == self.reports.len()
                    && decl.kind == DeclKind::Variable
                    && matches!(self.program.expr_kind(expr), ExprKind::Conditional { .. })
                    && self.is_of(to, "std::shared_ptr")
                {
                    if let Some((at, problem)) = self.shared_choice(expr, Some(to)) {
                        self.report(at, problem, &[]);
                        return;
                    }
                }
                if fits && decl.kind == DeclKind::Variable && self.program.scope_of(decl.scope).kind == ScopeKind::Block
                {
                    if matches!(self.program.node(node), TypeNode::Array(_, None))
                        && matches!(self.types.kind(to.id), TyKind::Array(of, _) if self.number_of(of) == Some(Number::Wchar))
                        && matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
                        && self.checked_caller(decl.scope, decl.at)
                        && !self.context.behind_return
                    {
                        self.report(self.start(expr), named(&NARROW_TEXT), &[]);
                    }
                    if before == self.reports.len() {
                        if let Some(problem) = self.missing_tuple_part(expr, to, None) {
                            self.report(self.start(expr), problem, &[]);
                        } else if self.variadic_float_call(&decl, expr, to) {
                            self.report(self.start(expr), named(&VARIADIC_FLOAT_CALL), &[]);
                        } else if let Some(problem) = self.choice_binding(to, expr, decl.flags.has(Flags::STATIC)) {
                            self.report(self.start(expr), problem, &[]);
                        }
                    }
                    self.check_local_list(to, expr);
                    if before == self.reports.len() {
                        self.check_owner_initializer(to, &decl);
                    }
                }
                self.refuse_bound_arms(to, expr);
                let from = self.value(expr, Use::default());
                if let Some(proof) = self.constructor_choice(&decl, expr, to, before) {
                    self.reports[before].local = Some(proof);
                }
                if fits && decl.kind == DeclKind::Variable && self.is_open(from.ty) {
                    if let Some(name) = self.unrelated_instance(to, node, expr) {
                        let parts = Parts { names: [name; 2], types: [Some(to), None], ..Parts::default() };
                        self.report(self.start(expr), Problem::Other { kind: &UNRELATED_INSTANCE, parts }, &[from]);
                    }
                }
                let text = from.shape == Shape::Literal && matches!(self.types.kind(from.ty.id), TyKind::Array(..));
                if fits && text && to.id == QTy::BOOL.id && decl.flags.has(Flags::CONSTEXPR) {
                    self.report(
                        self.start(expr),
                        Problem::Convert { how: How::Copy, from: from.ty, to: QTy::BOOL },
                        &[from],
                    );
                }
            }
            Init::Paren(args) => {
                let args: Vec<ExprId> = self.program.list(args).collect();
                if !args.is_empty() && args.iter().all(|&arg| self.may_be_parameter(arg)) {
                    return;
                }
                if decl.kind == DeclKind::Variable
                    && (self.refuses_member(to, &args, false)
                        || self.refuses_given_arms(to, &args)
                        || self.program.scope_of(decl.scope).kind == ScopeKind::Block
                            && self.refuses_local_constructor(to, &args, decl.at))
                {
                    return;
                }
                let before = self.reports.len();
                let fits = self.initialise(to, &args, How::Direct, decl.at);
                if decl.kind == DeclKind::Variable && !self.is_open(to) {
                    self.check_converted_fields(to, &args);
                    if fits && before == self.reports.len() {
                        self.check_owner_initializer(to, &decl);
                    }
                }
            }
            Init::Braces(expr) => {
                let ExprKind::Braces { items, .. } = self.program.expr_kind(expr) else { return };
                let items: Vec<ExprId> = self.program.list(items).collect();
                let before = self.reports.len();
                if self.initialise(to, &items, How::Braces, self.start(expr))
                    && decl.kind == DeclKind::Variable
                    && self.program.scope_of(decl.scope).kind == ScopeKind::Block
                {
                    if !self.ambiguous_owner(to, &items, decl.at) {
                        self.check_vector_size(to, &items);
                        if before == self.reports.len() {
                            self.check_owner_initializer(to, &decl);
                        }
                    }
                }
            }
        }
    }

    fn shared_vector_statement(&mut self, stmt: StmtKind) -> Option<(u32, Problem)> {
        if self.instances.querying
            || self.asked != 0
            || self.context.behind_return
            || !self.program.stuck.is_empty()
            || !self.in_plain_function()
        {
            return None;
        }
        let p = &self.program;
        let list = |id| matches!(p.expr_kind(id), ExprKind::Braces { designated: false, .. });
        let (to, expr) = match stmt {
            StmtKind::Local(locals) => {
                let local = *self.single_field_local(locals)?;
                let Init::Value(expr) = local.init else { return None };
                let to = match p.expr_kind(expr) {
                    ExprKind::Construct { braces: true, .. } => self.values[expr.0 as usize]?.ty,
                    ExprKind::Braces { .. } => {
                        let id: DeclId = p.list(locals).next()?;
                        let &super::Known::Yes(ty) = self.declared.get(id.0 as usize)? else { return None };
                        ty
                    }
                    _ => return None,
                };
                return self.aggregate_initializer(&local, to, expr);
            }
            StmtKind::Each { range, .. } if matches!(p.expr_kind(range), ExprKind::Construct { braces: true, .. }) => {
                (self.values[range.0 as usize]?.ty, range)
            }
            StmtKind::Return(Some(expr)) if list(expr) => {
                let Wanted::Known(to) = self.wanted_result() else { return None };
                if self.is_script_class(to) {
                    let function = *self.program.decl(self.context.function?);
                    return self.aggregate_initializer(&function, to, expr);
                }
                if self.variant_vector(to) {
                    let function = *self.program.decl(self.context.function?);
                    return self.variant_sequence(to, &function, Init::Value(expr));
                }
                (to, expr)
            }
            StmtKind::Expr(expr) => match p.expr_kind(expr) {
                ExprKind::Assign { op: Op::Assign, target, value } if list(value) => {
                    let Found::Decl(id) = p.found(target, &self.library) else { return None };
                    let local = p.decl(id);
                    if local.kind != DeclKind::Variable
                        || local.init != Init::None
                        || local.flags != Flags::default()
                        || p.scope_of(local.scope).kind != ScopeKind::Block
                        || local.at >= self.start(target)
                    {
                        return None;
                    }
                    let to = self.values[target.0 as usize]?.ty;
                    if self.variant_vector(to) {
                        let body = p.decl(self.context.function?).body?;
                        let StmtKind::Local(locals) = self.direct_statement(body, local.at)? else { return None };
                        let local = *self.single_field_local(locals)?;
                        return self.variant_sequence(to, &local, Init::Value(value));
                    }
                    (to, value)
                }
                ExprKind::Call { callee, args } if args.len() == 1 => {
                    let arg = p.list(args).next()?;
                    if matches!(p.expr_kind(callee), ExprKind::Member { .. }) {
                        return self.pair_argument(callee, arg).or_else(|| self.aggregate_push(callee, arg));
                    }
                    if !list(arg) || !self.checked_call(callee) {
                        return None;
                    }
                    let id = self.plain_result_call(expr)?;
                    let f = p.decl(id);
                    if f.at >= self.start(callee)
                        || f.params.len() != 1
                        || f.flags != Flags::default()
                        || f.arguments.is_some()
                        || f.live != Live::Always
                        || p.may_find_by_argument(f.name, None)
                        || !p.scope_of(Program::FILE).named(f.name).eq([id])
                    {
                        return None;
                    }
                    let parameter = *p.decl(p.list(f.params).next()?);
                    let sig = self.signature(id).yes()?;
                    let [param] = self.types.signature(sig).params[..] else { return None };
                    let (to, Some(Binding::Lvalue)) = self.types.referred(param) else { return None };
                    if !to.constant {
                        return None;
                    }
                    if self.variant_vector(to) {
                        return self.variant_sequence(to.without_const(), &parameter, Init::Value(arg));
                    }
                    (to.without_const(), arg)
                }
                _ => return None,
            },
            _ => return None,
        };
        if !self.shared_vector(to) {
            return None;
        }
        self.late_initializer(to, Init::Value(expr), self.start(expr))
    }

    fn check_owner_initializer(&mut self, to: QTy, local: &Decl) {
        if !self.context.in_body_prefix
            || self.instances.querying
            || self.asked != 0
            || !(self.in_plain_function()
                || self.context.class.is_some() && (self.shared_vector(to) || self.variant_vector(to)))
            || !(matches!(self.types.kind(to.id), TyKind::Pointer(_))
                || self.is_of(to, "std::vector")
                || self.is_of(to, "std::list")
                || self.is_of(to, "std::deque")
                || self.is_of(to, "std::map")
                || self.is_of(to, "std::unique_ptr")
                || self.is_of(to, "std::pair"))
        {
            return;
        }
        let Some(body) = self.context.function.and_then(|id| self.program.decl(id).body) else { return };
        let Some(StmtKind::Local(locals)) = self.direct_statement(body, local.at) else { return };
        let issue = if self.single_field_local(locals).is_some_and(|one| one.at == local.at) {
            self.late_initializer(to, local.init, local.at)
                .or_else(|| self.paired_initializer(to, local))
                .or_else(|| self.converted_list(to, local))
                .or_else(|| self.listed_variant(to.without_const(), local))
        } else if local.flags == Flags::STATIC
            && local.live == Live::Always
            && self.in_plain_function()
            && locals.len() == 1
            && self.variant_vector(to)
            && matches!(local.init, Init::Value(expr) if matches!(self.program.expr_kind(expr), ExprKind::Braces { .. }))
            && self
                .program
                .list(locals)
                .next()
                .is_some_and(|id| self.program.decl(id).at == local.at && !self.inactive_locals.contains(&id))
        {
            self.listed_variant(to, local)
        } else {
            None
        };
        if let Some((at, problem)) = issue {
            if self.report(at, problem, &[]) && self.supply_visit() && matches!(local.init, Init::Value(_)) {
                self.conversion_issue((at, problem), local.at);
            }
        }
    }

    fn variadic_float_call(&mut self, local: &Decl, expr: ExprId, to: QTy) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
        let Some(called) = self.values[callee.0 as usize] else { return false };
        let TyKind::Pointer(of) = self.types.kind(called.ty.id) else { return false };
        let TyKind::Function(id) = self.types.kind(of.id) else { return false };
        let sig = self.types.signature(id);
        if !sig.variadic
            || sig.result != to
            || !self.number_of(to).is_some_and(Number::is_float)
            || args.len() <= sig.params.len()
            || sig.params.iter().any(|&ty| self.number_of(ty).is_none())
            || self.context.behind_return
            || self.instances.querying
            || self.program.extent != Extent::Whole
            || !self.in_plain_function()
            || !self.has_main()
            || !matches!(self.program.expr_kind(callee), ExprKind::Name { .. })
        {
            return false;
        }
        let Found::Decl(pointer) = self.program.found(callee, &self.library) else { return false };
        let decl = self.program.decl(pointer);
        let Some(body) = self.context.function.and_then(|id| self.program.decl(id).body) else { return false };
        for at in [decl.at, local.at] {
            let Some(StmtKind::Local(locals)) = self.direct_statement(body, at) else { return false };
            if self.single_field_local(locals).is_none_or(|one| one.at != at) {
                return false;
            }
        }
        if decl.scope != local.scope
            || decl.at >= local.at
            || decl.ty.is_none_or(|ty| self.has_auto(ty))
            || !self
                .program
                .list(args)
                .all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(..))))
        {
            return false;
        }
        let Init::Value(init) = decl.init else { return false };
        let ExprKind::Unary { op: Op::Amp, value, .. } = self.program.expr_kind(init) else { return false };
        let Found::Functions(list) = self.program.found(value, &self.library) else { return false };
        let [source] = list.as_slice() else { return false };
        let function = self.program.decl(*source);
        function.kind == DeclKind::Function
            && function.scope == Program::FILE
            && function.templates.is_empty()
            && function.body.is_some()
            && function.flags.has(Flags::VARIADIC)
            && self.signature(*source).yes() == Some(id)
    }

    fn unrelated_instance(&mut self, to: QTy, node: TypeNodeId, expr: ExprId) -> Option<Symbol> {
        let TyKind::Class(Owner::Script(target), _) = self.types.kind(to.id) else { return None };
        let TypeNode::Named { path, .. } = self.program.node(node) else { return None };
        let [dest] = self.program.path(path) else { return None };
        let wanted = self.program.decl(target);
        if dest.name != wanted.name || dest.args.is_some() || !wanted.templates.is_empty() {
            return None;
        }
        let ExprKind::Construct { ty, args, braces: true } = self.program.expr_kind(expr) else { return None };
        let TypeNode::Named { path, scope } = self.program.node(ty) else { return None };
        let [part] = self.program.path(path) else { return None };
        if part.args.is_none() || !args.is_empty() || part.name == wanted.name {
            return None;
        }
        if self.context.arguments.is_some() || self.context.class.is_some() || self.context.lambda.is_some() {
            return None;
        }
        let Found::Decl(source) = self.program.find_path(path, scope, &self.library) else { return None };
        let own = *self.program.decl(source);
        if own.name != part.name || own.templates.is_empty() {
            return None;
        }
        let hidden = [Flags::SPECIALIZED, Flags::INCOMPLETE, Flags::UNION, Flags::INTERFACE, Flags::FORWARD];
        for id in [source, target] {
            let class = self.program.decl(id);
            let home = self.program.scope_of(class.scope);
            let body = self.program.scope_of(class.inner?);
            if class.kind != DeclKind::Class
                || home.kind != ScopeKind::File
                || home.unsure
                || !home.named(class.name).eq([id])
                || hidden.into_iter().any(|flag| class.flags.has(flag))
                || class.constraint.is_some()
                || !self.program.bases_of(id).is_empty()
                || body.unsure
                || body.named(Symbol::CONVERSION).next().is_some()
                || body.named(Symbol::CONSTRUCTOR).next().is_some()
                || self.class_text(id).may_convert
            {
                return None;
            }
        }
        self.is_head_certain(source).then_some(own.name)
    }

    /// `int32& r = std::move(i);`
    fn refuses_moved(&mut self, to: QTy, expr: ExprId) -> bool {
        let (target, Some(Binding::Lvalue)) = self.types.referred(to) else { return false };
        !target.constant && !self.is_open(target) && self.moved_value(expr, false).is_some_and(|ty| ty == target)
    }

    fn literal_tuple_index(&self, expr: ExprId) -> Option<(ExprId, ExprId, List)> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let [space, part] = self.program.path(path) else { return None };
        if space.name != Symbol::STD || space.args.is_some() || args.len() != 1 || self.context.behind_return {
            return None;
        }
        let Found::Library(LibraryName::Function(get)) = self.program.found(callee, &self.library) else {
            return None;
        };
        let given = part.args.filter(|list| list.len() == 1 && self.library.function_name(get) == "std::get")?;
        let TypeNode::Value(index) = self.program.node(self.program.list(given).next()?) else { return None };
        let tuple = self.program.list(args).next()?;
        let ExprKind::Call { callee, args } = self.program.expr_kind(tuple) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let Found::Library(LibraryName::Function(make)) = self.program.found(callee, &self.library) else {
            return None;
        };
        (self.library.function_name(make) == "std::make_tuple" && self.program.path(path).len() == 2)
            .then_some((index, callee, args))
    }

    fn moved_tuple_element(&self, init: Init) -> Option<QTy> {
        let Init::Value(expr) = init else { return None };
        let (index, callee, args) = self.literal_tuple_index(expr)?;
        let ExprKind::Literal(Literal::Number(_, Some(Constant::Int(index)))) = self.program.expr_kind(index) else {
            return None;
        };
        if !self.checked_call(callee)
            || !self.program.list(args).all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(_)))
        {
            return None;
        }
        let item = self.program.list(args).nth(usize::try_from(index).ok()?)?;
        let ExprKind::Literal(Literal::Number(number, Some(_))) = self.program.expr_kind(item) else { return None };
        Some(QTy::number(number))
    }

    /// The type of `x` in `= std::move(x)`
    fn moved_object(&mut self, init: Init) -> Option<QTy> {
        let Init::Value(expr) = init else { return None };
        self.moved_value(expr, true)
    }

    fn moved_value(&mut self, expr: ExprId, deduced: bool) -> Option<QTy> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let named = matches!(self.program.path(path), [space, name]
            if space.name == Symbol::STD && self.program.tokens.names.text(name.name) == "move");
        let arg = self.program.list::<ExprId>(args).next().filter(|_| named && args.len() == 1)?;
        let value = self.value(arg, Use::default());
        if value.place != Place::Object || self.is_open(value.ty) {
            return None;
        }
        if deduced && value.shape == Shape::Index && self.number_of(value.ty).is_some() {
            let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else {
                return None;
            };
            if self.library.function_name(k) != "std::move" || self.program.path(path)[1].args.is_some() {
                return None;
            }
            let ExprKind::Index { base, .. } = self.program.expr_kind(arg) else { return None };
            let vector = self.value(base, Use::default());
            return (vector.shape == Shape::Name && self.is_of(vector.ty, "std::vector")).then_some(value.ty);
        }
        matches!(value.shape, Shape::Name | Shape::Field).then_some(value.ty)
    }

    fn library_nonvalue(&self, expr: ExprId, value: Value) -> Option<Symbol> {
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return None };
        let [space, part] = self.program.path(path) else { return None };
        if space.name != Symbol::STD || space.args.is_some() || part.args.is_some() || self.context.behind_return {
            return None;
        }
        match self.program.found(expr, &self.library) {
            Found::Library(LibraryName::Type(_)) => self.range_type_name(&value),
            Found::Library(LibraryName::Function(_)) => {
                let TyKind::Functions(index) = self.types.kind(value.ty.id) else { return None };
                let set = self.types.set(index);
                (set.complete && set.list.len() > 1 && self.checked_caller(scope, part.at)).then_some(part.name)
            }
            _ => None,
        }
    }

    fn choice_binding(&mut self, to: QTy, expr: ExprId, stored: bool) -> Option<Problem> {
        if let TyKind::Delegate(delegate) = self.types.kind(to.id) {
            if let ExprKind::Lambda(lambda) = self.program.expr_kind(expr) {
                return self.null_delegate_result(delegate, lambda);
            }
            if !stored {
                return self.delegate_overloads(delegate, expr);
            }
        }
        let (target, Some(Binding::Lvalue)) = self.types.referred(to) else { return None };
        if target.constant || self.is_open(target) {
            return None;
        }
        if let ExprKind::Name { .. } = self.program.expr_kind(expr) {
            if !self.is_script_class(target) || !self.values[expr.0 as usize].is_some_and(|v| self.is_open(v.ty)) {
                return None;
            }
            let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
            let decl = *self.program.decl(id);
            let Init::Value(init) = decl.init else { return None };
            let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(decl.ty?) else { return None };
            if decl.kind != DeclKind::Variable
                || self.program.node(inner) != TypeNode::Auto
                || !self.plain_operator_body()
            {
                return None;
            }
            let (_, _, parent) = self.sibling_arms(init)?;
            let parts = Parts { names: [decl.name; 2], types: [Some(to), None], ..Parts::default() };
            return (parent == target).then_some(Problem::Other { kind: &REBOUND_CHOICE, parts });
        }
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return None };
        if !self.plain_operator_body() {
            return None;
        }
        if self.is_script_class(target) {
            let (yes, no, parent) = self.sibling_arms(expr)?;
            if target != parent {
                return None;
            }
            if stored {
                return Some(Problem::Arms { yes, no });
            }
            return (yes.constant || no.constant).then_some(Problem::ConstLost { from: parent.with_const(true), to });
        }
        let TyKind::Pointer(of) = self.types.kind(target.id) else { return None };
        let (a, b) = (self.values[yes.0 as usize]?, self.values[no.0 as usize]?);
        if !self.is_script_class(of)
            || of.constant
            || ![a, b].iter().all(|v| v.shape == Shape::Name && v.place == Place::Object)
        {
            return None;
        }
        let from = match (self.types.kind(a.ty.id), self.types.kind(b.ty.id)) {
            (_, TyKind::Pointer(y)) if a.ty == target && y == QTy::VOID => b.ty,
            (TyKind::Pointer(x), _) if b.ty == target && self.number_of(x).is_some() => a.ty,
            _ => return None,
        };
        Some(Problem::Convert { how: How::Copy, from, to })
    }

    fn null_delegate_result(&mut self, delegate: DeclId, lambda: DeclId) -> Option<Problem> {
        let decl = self.program.decl(lambda);
        if self.program.node(decl.ty?) != TypeNode::Auto || !decl.params.is_empty() || !self.plain_operator_body() {
            return None;
        }
        let block = decl.body?;
        let tokens = &self.program.tokens;
        let open = tokens.at_offset(self.program.stmts[block.0 as usize].1.start);
        if open == 0 || !tokens.is(open - 1, Op::CloseParen) {
            return None;
        }
        let StmtKind::Block(body) = self.program.stmt_kind(block) else { return None };
        let stmt = self.program.list(body).next().filter(|_| body.len() == 1)?;
        let StmtKind::Return(Some(value)) = self.program.stmt_kind(stmt) else { return None };
        let null = ExprKind::Literal(Literal::Null);
        let returned = self.program.expr_kind(value);
        if returned != null && !matches!(returned, ExprKind::Conditional { .. }) {
            return None;
        }
        let from = self.closure(lambda).yes()?;
        let to = self.signature(delegate).yes()?;
        let wanted = self.types.signature(to);
        if !wanted.params.is_empty() || wanted.variadic || self.types.signature(from).result.id != TyId::NULL {
            return None;
        }
        match (returned, self.types.kind(wanted.result.id)) {
            (ExprKind::Literal(Literal::Null), TyKind::Null) if !self.has_captures(lambda) => {
                Some(Problem::Other { kind: &NULL_DELEGATE_RESULT, parts: Parts::default() })
            }
            (ExprKind::Conditional { yes, no, .. }, TyKind::Pointer(of))
                if self.number_of(of).is_some()
                    && self.program.expr_kind(yes) == null
                    && self.program.expr_kind(no) == null =>
            {
                Some(Problem::Signature { from, to })
            }
            _ => None,
        }
    }

    fn refuse_deduced_arms(&mut self, node: TypeNodeId, expr: ExprId) -> bool {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return false };
        if !self.plain_operator_body() {
            return false;
        }
        let (a, b) = (self.value(yes, Use::default()), self.value(no, Use::default()));
        let Some(number) = self.number_of(a.ty) else { return false };
        match self.program.node(node) {
            TypeNode::Reference(inner, Binding::Rvalue) if self.program.node(inner) == TypeNode::Auto => {
                return a.shape == Shape::Name
                    && b.shape == Shape::Name
                    && self.class_of(b.ty).is_some_and(|(id, args)| {
                        let class = self.program.decl(id);
                        args.is_empty() && class.templates.is_empty() && class.arguments.is_none()
                    })
                    && self.has_no_bases_or_conversions(b.ty)
                    && self.refuse_arms(expr);
            }
            TypeNode::Auto => {}
            _ => return false,
        }
        let integer = |id: ExprId| {
            matches!(self.program.expr_kind(id), ExprKind::Name { .. } | ExprKind::Literal(_))
                && self.values[id.0 as usize]
                    .and_then(|v| self.number_of(v.ty))
                    .is_some_and(|n| !n.is_float() && n.bits() >= 32)
        };
        let refused = match self.program.expr_kind(no) {
            ExprKind::Literal(Literal::Null) => match self.program.expr_kind(yes) {
                ExprKind::SizeOf => {
                    let tokens = &self.program.tokens;
                    tokens.name(tokens.at_offset(self.start(yes))) == Some(Symbol::SIZEOF)
                }
                ExprKind::Binary { op: Op::Star | Op::Minus, left, right } => integer(left) && integer(right),
                _ => false,
            },
            ExprKind::Literal(Literal::Text { wide: false, .. }) => number == Number::Bool && a.shape == Shape::Literal,
            _ => false,
        };
        refused && self.report(self.start(yes), Problem::Arms { yes: a.ty, no: b.ty }, &[a, b])
    }

    fn auto_problem(
        &mut self,
        node: TypeNodeId,
        name: Symbol,
        init: Init,
        found: Option<(Value, u32)>,
    ) -> Option<Problem> {
        let other = |kind, ty| Problem::Other {
            kind,
            parts: Parts { names: [name; 2], types: [ty, None], ..Parts::default() },
        };
        if let (TypeNode::Auto, Init::Value(list)) = (self.program.node(node), init) {
            if let Some(part) = found.and_then(|(value, _)| self.library_nonvalue(list, value)) {
                let parts = Parts { names: [part; 2], ..Parts::default() };
                return Some(Problem::Other { kind: &NO_SINGLE_VALUE, parts });
            }
            let ExprKind::Braces { items, designated: false } = self.program.expr_kind(list) else { return None };
            if items.is_empty() && self.in_plain_function() && !self.context.behind_return {
                return Some(other(&EMPTY_LIST, None));
            }
            let values = self.arguments(items, false);
            let first = values.first()?.ty;
            let is_text = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Array(..));
            let is_plain = |ty: QTy| {
                matches!(
                    self.types.kind(ty.id),
                    TyKind::Number(_) | TyKind::Enum(_) | TyKind::Array(..) | TyKind::Class(..)
                )
            };
            if values.iter().any(|value| self.is_open(value.ty) || !is_plain(value.ty)) {
                return None;
            }
            let odd = values.iter().find(|value| value.ty.id != first.id && !(is_text(value.ty) && is_text(first)))?;
            let parts = Parts { names: [name; 2], types: [Some(first), Some(odd.ty)], ..Parts::default() };
            return Some(Problem::Other { kind: &MIXED_LIST, parts });
        }
        if let (TypeNode::Auto, Init::Braces(list)) = (self.program.node(node), init) {
            let ExprKind::Braces { items, designated: false } = self.program.expr_kind(list) else { return None };
            return (items.len() > 1 && self.arguments(items, false).len() == items.len())
                .then(|| other(&ONE_VALUE, None));
        }
        let (value, _) = found?;
        if let Some(moved) = self.moved_object(init) {
            let reference = matches!(self.program.node(node), TypeNode::Reference(inner, Binding::Lvalue)
                if matches!(self.program.node(inner), TypeNode::Auto));
            if reference && !moved.constant {
                return Some(Problem::BindTemporary { to: self.types.reference(moved, Binding::Lvalue) });
            }
        }
        let is_auto = |inner| matches!(self.program.node(inner), TypeNode::Auto);
        match self.program.node(node) {
            TypeNode::Reference(inner, Binding::Lvalue) if is_auto(inner) => {
                let ty = self.is_fresh(&value).then_some(value.ty).or_else(|| self.moved_tuple_element(init));
                if let Some(ty) = ty {
                    return Some(Problem::BindTemporary { to: self.types.reference(ty, Binding::Lvalue) });
                }
            }
            TypeNode::Pointer(inner) if is_auto(inner) && self.is_no_pointer(&value) => {
                return Some(other(&NO_POINTER, Some(value.ty)));
            }
            _ => {}
        }
        let literal = value.expr.map(|expr| self.program.expr_kind(expr));
        let Some(ExprKind::Literal(Literal::Number(_, number))) = literal else { return None };
        match self.program.node(node) {
            TypeNode::Reference(inner, Binding::Lvalue) if matches!(self.program.node(inner), TypeNode::Auto) => {
                let to = self.types.reference(value.ty, Binding::Lvalue);
                Some(Problem::BindTemporary { to })
            }
            TypeNode::Pointer(inner) if matches!(self.program.node(inner), TypeNode::Auto) => {
                let wrong = matches!(number, Some(Constant::Int(1..) | Constant::Int(..=-1) | Constant::Float(_)));
                wrong.then(|| other(&NO_POINTER, Some(value.ty)))
            }
            _ => None,
        }
    }

    /// `Box h(Box());` declares a function.
    fn may_be_parameter(&self, arg: ExprId) -> bool {
        matches!(self.program.expr_kind(arg), ExprKind::Construct { args, braces: false, .. } if args.is_empty())
    }

    pub(super) fn visit_init(&mut self, init: Init) -> Option<(Value, u32)> {
        let list = match init {
            Init::None => return None,
            Init::Value(expr) => return Some((self.value(expr, Use::default()), self.start(expr))),
            Init::Paren(list) => list,
            Init::Braces(expr) => match self.program.expr_kind(expr) {
                ExprKind::Braces { items, .. } => items,
                _ => return None,
            },
        };
        let mut last = None;
        for value in self.arguments(list, false) {
            last = value.expr.map(|expr| (value, self.start(expr)));
        }
        last.filter(|_| list.len() == 1)
    }

    fn range_list(&mut self, locals: List, bindings: bool, range: ExprId) -> Option<(&'static Kind, Parts)> {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(range) else { return None };
        let is_list = |item| matches!(self.program.expr_kind(item), ExprKind::Braces { .. });
        if self.program.list::<ExprId>(items).all(is_list) {
            return Some((&RANGE_LIST, Parts::default()));
        }
        let types: Vec<QTy> = self.arguments(items, false).iter().map(|value| value.ty.without_const()).collect();
        let is_text =
            |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Array(of, _) if of.id == QTy::number(Number::Char).id);
        let is_library = |ty: QTy, names: &[&str]| {
            matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
                if names.contains(&self.library.type_name(k)))
        };
        let is_number = |ty: QTy| {
            let numbers = [Number::Int32, Number::Int64, Number::Float32, Number::Float64];
            numbers.iter().any(|&number| ty.id == QTy::number(number).id)
        };
        let first = types[0];
        let other = types.iter().copied().find(|&ty| {
            is_number(ty) && is_number(first) && ty.id != first.id
                || is_text(ty) && is_library(first, &["std::string"])
                || is_text(first) && is_library(ty, &["std::string"])
        });
        if let Some(other) = other {
            return Some((&RANGE_MIXED, Parts { types: [Some(first), Some(other)], ..Parts::default() }));
        }
        let literal = |item| matches!(self.program.expr_kind(item), ExprKind::Literal(_));
        if bindings || !types.iter().all(|&ty| is_text(ty)) || !self.program.list::<ExprId>(items).all(literal) {
            return None;
        }
        let local = self.program.list::<DeclId>(locals).next()?;
        let (name, ty) = (self.program.decl(local).name, self.declared(local));
        let of = self.types.referred(ty).0.without_const();
        let refused = matches!(self.types.kind(of.id), TyKind::Class(Owner::Library(k), _)
            if matches!(self.library.type_name(k), "std::string" | "std::string_view"));
        let parts = Parts { types: [Some(of), None], names: [name, Symbol::NONE], ..Parts::default() };
        refused.then_some((&RANGE_TEXT, parts))
    }

    fn range_type_name(&self, value: &Value) -> Option<Symbol> {
        if !value.ty.is_unknown() || self.context.behind_return {
            return None;
        }
        let expr = value.expr?;
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return None };
        if !self.checked_caller(scope, self.start(expr)) {
            return None;
        }
        match (self.program.path(path), self.program.found(expr, &self.library)) {
            ([part], Found::Decl(id)) if part.args.is_none() => {
                let decl = self.program.decl(id);
                let rival = |home| self.program.scope_of(home).named(part.name).any(|d| d != id);
                let certain = decl.is_type()
                    && decl.kind != DeclKind::TypeParameter
                    && decl.at < part.at
                    && decl.templates.is_empty()
                    && !self.program.reaches(scope, rival);
                certain.then_some(part.name)
            }
            ([part], Found::Library(LibraryName::Type(k))) if part.args.is_none() => {
                let name = self.library.type_name(k);
                let rival = |home| self.program.scope_of(home).named(part.name).next().is_some();
                (name == self.program.tokens.names.text(part.name)
                    && NOT_ITERATED.contains(&name)
                    && !self.program.reaches(scope, rival)
                    && !self.has_free_begin())
                .then_some(part.name)
            }
            ([space, part], Found::Library(LibraryName::Type(_))) if space.args.is_none() => {
                let owner = self.program.find(&[space.name], path.global, scope, space.at, &self.library);
                matches!(owner, Found::Library(LibraryName::Namespace(_))).then_some(part.name)
            }
            _ => None,
        }
    }

    fn missing_range_element(&self, range: ExprId) -> bool {
        let ExprKind::Name { scope: caller, .. } = self.program.expr_kind(range) else { return false };
        let Found::Decl(id) = self.program.found(range, &self.library) else { return false };
        let decl = self.program.decl(id);
        let Some(mut node) = decl.ty.filter(|_| decl.kind == DeclKind::Parameter) else { return false };
        if let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(node) {
            node = inner;
        }
        if let TypeNode::Const(inner) = self.program.node(node) {
            node = inner;
        }
        let TypeNode::Named { path, scope } = self.program.node(node) else { return false };
        let [space, part] = self.program.path(path) else { return false };
        space.name == Symbol::STD
            && space.args.is_none()
            && part.args.is_some_and(|args| args.is_empty())
            && matches!(self.program.find_path(path, scope, &self.library), Found::Library(LibraryName::Type(k))
                if self.library.type_name(k) == "std::vector")
            && self.checked_caller(caller, self.start(range))
            && !self.has_free_begin()
    }

    fn each_of(&mut self, locals: List, bindings: bool, range: ExprId) {
        if let Some((kind, parts)) = self.range_list(locals, bindings, range) {
            self.report(self.start(range), Problem::Other { kind, parts }, &[]);
            return;
        }
        let value = self.value(range, Use::default());
        if let Some(name) = self.range_type_name(&value) {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            self.report(self.start(range), Problem::Other { kind: &RANGE_TYPE, parts }, &[]);
        } else if value.ty.is_unknown() && !self.context.behind_return && self.missing_range_element(range) {
            self.report(self.start(range), Problem::Other { kind: &RANGE_ELEMENT, parts: Parts::default() }, &[]);
        }
        let element = match self.range_element(&value) {
            Answer::Yes(element) => self.value_of(element, Shape::Pointee),
            Answer::No => {
                self.report(self.start(range), Problem::Iterate { ty: value.ty }, &[value]);
                Value::UNKNOWN
            }
            Answer::Unknown => Value::UNKNOWN,
        };
        self.check_steps(&value, range);
        if !self.is_open(element.ty) && self.alias_range(range, value.ty, bindings) {
            if let Some(id) = self.program.list::<DeclId>(locals).nth(usize::from(bindings)) {
                self.alias_elements.insert(id);
            }
        }
        if bindings {
            self.loop_parts.extend(self.program.list::<DeclId>(locals));
            return self.bind(locals, element);
        }
        let Some(local) = self.program.list::<DeclId>(locals).next() else { return };
        let decl = *self.program.decl(local);
        match decl.ty {
            Some(node) if self.has_auto(node) => {
                let ty = if self.is_open(element.ty) { QTy::UNKNOWN } else { self.deduce_auto(node, &element) };
                self.set_declared(local, ty);
            }
            Some(_) => {
                let to = self.declared(local);
                if self.drops_key_const(range, value.ty, element.ty, to, decl.ty) {
                    let problem = Problem::Convert { how: How::Copy, from: element.ty, to };
                    self.report(decl.at, problem, &[element]);
                } else {
                    self.expect(&element, to, How::Copy, self.start(range));
                }
            }
            None => {}
        }
    }

    fn drops_key_const(&self, range: ExprId, map: QTy, from: QTy, to: QTy, written: Option<TypeNodeId>) -> bool {
        if !self.is_of(map, "std::map") || !self.is_of(to, "std::pair") || map.constant || to.constant {
            return false;
        }
        let TyKind::Class(_, args) = self.types.kind(map.id) else { return false };
        let [key, value] = self.types.args(args)[..] else { return false };
        let ExprKind::Name { scope, .. } = self.program.expr_kind(range) else { return false };
        let Found::Decl(id) = self.program.found(range, &self.library) else { return false };
        let Some(body) = self.context.function.and_then(|id| self.program.decl(id).body) else { return false };
        let Some(TypeNode::Named { path, scope: at_type }) = written.map(|ty| self.program.node(ty)) else {
            return false;
        };
        let at = self.start(range);
        !key.constant
            && !value.constant
            && matches!(self.program.find_path(path, at_type, &self.library), Found::Library(LibraryName::Type(_)))
            && !self.alias_range(range, map, false)
            && self.number_of(key).is_some()
            && self.number_of(value).is_some()
            && self.is_of(from, "std::pair")
            && matches!(self.types.kind(from.id), TyKind::Class(_, parts) if self.types.args(parts)[..] == [key.with_const(true), value])
            && matches!(self.types.kind(to.id), TyKind::Class(_, parts) if parts == args)
            && self.program.decl(id).kind == DeclKind::Parameter
            && !self.context.behind_return
            && self.checked_caller(scope, at)
            && matches!(self.direct_statement(body, at), Some(StmtKind::Each { range: expr, .. }) if expr == range)
            && !self.has_free_begin()
    }

    fn alias_range(&self, range: ExprId, ty: QTy, bindings: bool) -> bool {
        if self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || !(self.is_of(ty, "std::map") || !bindings && self.is_of(ty, "std::vector"))
        {
            return false;
        }
        if !bindings && self.is_of(ty, "std::vector") {
            let TyKind::Class(_, args) = self.types.kind(ty.id) else { return false };
            let [item] = self.types.args(args)[..] else { return false };
            if !matches!(self.types.kind(item.id), TyKind::Class(Owner::Script(_), _)) {
                return false;
            }
        }
        let Found::Decl(id) = self.program.found(range, &self.library) else { return false };
        let object = self.program.decl(id);
        let Some(mut node) = object.ty else { return false };
        if let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(node) {
            node = inner;
        }
        let TypeNode::Named { path, scope } = self.program.node(node) else { return false };
        let Found::Decl(id) = self.program.find_path(path, scope, &self.library) else { return false };
        let alias = self.program.decl(id);
        matches!(object.kind, DeclKind::Variable | DeclKind::Parameter)
            && matches!(self.program.scope_of(object.scope).kind, ScopeKind::Block | ScopeKind::Function)
            && alias.kind == DeclKind::Alias
            && alias.templates.is_empty()
    }

    pub(super) fn range_element(&mut self, range: &Value) -> Answer<QTy> {
        let lvalue = |typer: &mut Typer, ty: QTy| Answer::Yes(typer.types.reference(ty, Binding::Lvalue));
        match self.types.kind(range.ty.id) {
            TyKind::Array(of, _) => lvalue(self, of.with_const(range.ty.constant)),
            TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Null => Answer::No,
            TyKind::Functions(_) => Answer::No,
            TyKind::Enum(owner) if self.is_scoped(owner).is_some() => Answer::No,
            TyKind::Braces(list) => {
                let ExprKind::Braces { items, designated: false } = self.program.expr_kind(list) else {
                    return Answer::Unknown;
                };
                let values = self.arguments(items, false);
                let Some(first) = values.first().map(|value| value.ty.without_const()) else { return Answer::Unknown };
                if self.is_open(first) || values.iter().any(|value| value.ty.without_const() != first) {
                    return Answer::Unknown;
                }
                lvalue(self, first.with_const(true))
            }
            TyKind::Class(owner, args) => {
                if let Owner::Library(k) = owner {
                    let args = self.types.args(args).clone();
                    let constant = range.ty.constant;
                    let of = match (self.library.type_name(k), args.first()) {
                        ("std::vector", Some(&of)) if of.id == QTy::BOOL.id => return Answer::Unknown,
                        ("std::vector" | "std::list" | "std::deque" | "std::array", Some(&of)) => {
                            of.with_const(constant)
                        }
                        ("std::initializer_list" | "std::set" | "std::unordered_set", Some(&of)) => of.with_const(true),
                        ("std::map" | "std::unordered_map", Some(&key)) if args.len() > 1 => {
                            let Some(LibraryName::Type(pair)) = self.library.find("std::pair") else {
                                return Answer::Unknown;
                            };
                            let parts = [key.with_const(true), args[1]];
                            self.types.class(Owner::Library(pair), &parts).plain().with_const(constant)
                        }
                        ("std::string", _) => QTy::number(Number::Char).with_const(constant),
                        ("std::string_view", _) => QTy::number(Number::Char).with_const(true),
                        (name, _) if NOT_ITERATED.contains(&name) && !self.has_free_begin() => return Answer::No,
                        _ => return self.iterated(range),
                    };
                    return lvalue(self, of);
                }
                self.iterated(range)
            }
            _ => Answer::Unknown,
        }
    }

    fn iterated(&mut self, range: &Value) -> Answer<QTy> {
        let set = match self.member(range, Symbol::BEGIN, false) {
            Answer::Yes(Member::Methods(set)) => set,
            Answer::No if self.is_script_class(range.ty) && !self.has_free_begin() => return Answer::No,
            _ => return Answer::Unknown,
        };
        let call = Call { object: Some(range), explicit: &[], args: &[], how: How::Argument };
        let Choice::One { result, .. } = self.choose(&set, call) else { return Answer::Unknown };
        let iterator = self.value_of(result, Shape::Call);
        match self.types.kind(iterator.ty.id) {
            TyKind::Pointer(to) => Answer::Yes(self.types.reference(to, Binding::Lvalue)),
            TyKind::Class(..) => match self.operator(Op::Star, &iterator, None) {
                Answer::Yes(ty) => Answer::Yes(ty),
                _ => Answer::Unknown,
            },
            _ => Answer::Unknown,
        }
    }

    fn check_steps(&mut self, range: &Value, expr: ExprId) {
        if !self.is_script_class(range.ty) || self.is_open(range.ty) {
            return;
        }
        let [Some(from), Some(end)] = [Symbol::BEGIN, Symbol::END].map(|name| self.made_by(range, name)) else {
            return;
        };
        if from.ty.id != end.ty.id || !self.is_script_class(from.ty) || self.is_open(from.ty) {
            return;
        }
        let object = Value::object(from.ty.without_const(), Shape::Name);
        let last = Value::object(end.ty.without_const(), Shape::Name);
        let problem = if self.operator(Op::NotEqual, &object, Some(&last)).is_no() {
            Problem::Operand { op: Op::NotEqual, left: from.ty, right: Some(end.ty) }
        } else if self.operator(Op::Increment, &object, None).is_no() {
            Problem::Operand { op: Op::Increment, left: from.ty, right: None }
        } else if self.operator(Op::Star, &object, None).is_no() {
            Problem::Dereference { ty: from.ty }
        } else {
            return;
        };
        self.report(self.start(expr), problem, &[object]);
    }

    fn made_by(&mut self, range: &Value, name: Symbol) -> Option<Value> {
        let Answer::Yes(Member::Methods(set)) = self.member(range, name, false) else { return None };
        let call = Call { object: Some(range), explicit: &[], args: &[], how: How::Argument };
        let Choice::One { result, .. } = self.choose(&set, call) else { return None };
        Some(self.value_of(result, Shape::Call))
    }

    pub(super) fn is_script_class(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(Owner::Script(_), _))
    }

    fn has_free_begin(&self) -> bool {
        let is_free = |decl: &Decl| self.program.scope_of(decl.scope).kind != ScopeKind::Class;
        self.program.decls.iter().any(|decl| decl.name == Symbol::BEGIN && is_free(decl))
    }

    pub(super) fn own_fields(&self, class: DeclId) -> Vec<DeclId> {
        let Some(inner) = self.program.decl(class).inner else { return Vec::new() };
        let is_field = |&id: &DeclId| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC)
        };
        self.program.scope_of(inner).decls().filter(is_field).collect()
    }

    fn hidden_fields(&mut self, ty: QTy) -> Option<(&'static Kind, Symbol)> {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return None };
        if self.program.tokens.names.find("tuple_size").is_some() {
            return None;
        }
        let fields = self.own_fields(class);
        for &field in &fields {
            if self.accessible(field, ty).is_no() {
                return Some((&PRIVATE_FIELD, self.program.decl(field).name));
            }
        }
        for (base, ..) in self.bases(ty).yes().unwrap_or_default() {
            let TyKind::Class(Owner::Script(base), _) = self.types.kind(base.id) else { continue };
            if !fields.is_empty() && !self.own_fields(base).is_empty() {
                return Some((&SPLIT_FIELDS, Symbol::NONE));
            }
        }
        None
    }

    fn plain_result_call(&self, value: ExprId) -> Option<DeclId> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(value) else { return None };
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
        let [id] = list[..] else { return None };
        let decl = self.program.decl(id);
        (decl.scope == Program::FILE
            && decl.templates.is_empty()
            && decl.constraint.is_none()
            && decl.body.is_some()
            && !decl.flags.has(Flags::VARIADIC))
        .then_some(id)
    }

    fn check_assigned_results(&mut self, expr: ExprId) {
        let ExprKind::Assign { op: Op::Assign, target, value } = self.program.expr_kind(expr) else { return };
        if self.program.several.is_empty() || !self.plain_operator_body() {
            return;
        }
        let number = |id: ExprId| self.values[id.0 as usize].is_some_and(|v| self.number_of(v.ty).is_some());
        let local = |id| {
            number(id)
                && matches!(self.program.found(id, &self.library), Found::Decl(d)
                    if self.program.decl(d).kind == DeclKind::Variable
                        && self.program.scope_of(self.program.decl(d).scope).kind == ScopeKind::Block)
        };
        let call = match (self.program.expr_kind(target), self.program.expr_kind(value)) {
            (ExprKind::Binary { op: Op::Comma, left, right }, ExprKind::Call { args, .. })
                if local(left) && local(right) && !args.is_empty() =>
            {
                value
            }
            (_, ExprKind::Binary { op: Op::Plus, left, right }) if local(target) && number(right) => left,
            (_, ExprKind::Call { args, .. }) if local(target) && args.len() == 1 => {
                let Some(arg) = self.program.list(args).next() else { return };
                if self.several_results(arg).is_none() {
                    return;
                }
                let Some(id) = self.plain_result_call(value) else { return };
                let outer = self.program.decl(id);
                if outer.params.len() != 1 || self.returns_several(id) {
                    return;
                }
                let Some(param) = self.program.list(outer.params).next() else { return };
                let ty = self.declared(param);
                if self.number_of(ty).is_none() {
                    return;
                }
                arg
            }
            _ => return,
        };
        if self.plain_result_call(call).is_some() {
            self.refuses_several(call);
        }
    }

    fn result_count(&mut self, call: ExprId) -> Option<(Symbol, u32)> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(call) else { return None };
        let called = self.value(callee, Use::default());
        let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
        let [Candidate { decl: Some(id), .. }] = self.types.set(set).list[..] else { return None };
        let decl = self.program.decl(id);
        Some((decl.name, *self.program.several.get(&decl.ty?)?))
    }

    fn several_call(&mut self, call: ExprId, reference: bool) -> Option<(Several, Vec<TypeNodeId>)> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(call) else { return None };
        let qualified = match self.program.expr_kind(callee) {
            ExprKind::Member { .. } => false,
            ExprKind::Name { path, .. } => self.program.path(path).len() == 2,
            _ => return None,
        };
        let called = self.value(callee, Use::default());
        let TyKind::Functions(set) = self.types.kind(called.ty.id) else { return None };
        let [Candidate { decl: Some(id), .. }] = self.types.set(set).list[..] else { return None };
        let decl = *self.program.decl(id);
        let results = *self.program.results.get(&decl.ty?)?;
        if reference && (decl.body.is_none() || decl.scope != Program::FILE || !decl.templates.is_empty()) {
            return None;
        }
        let in_namespace = qualified && self.program.scope_of(decl.scope).kind == ScopeKind::Namespace;
        let several = if in_namespace { Several::InNamespace } else { Several::Other };
        (self.context.live == Live::Always && self.context.arguments.is_none())
            .then(|| (several, self.program.list(results).collect()))
    }

    /// `get(1)` for an own `(int64, int64) get(int64 x)`: the compiler takes `std::get` when it counts the results.
    pub(super) fn is_hidden_call(&self, call: ExprId) -> bool {
        self.context.arguments.is_none() && self.hidden_results(call)
    }

    fn hidden_results(&self, call: ExprId) -> bool {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(call) else { return false };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return false };
        let is_get = !path.global
            && matches!(self.program.path(path), [name] if self.program.tokens.names.text(name.name) == "get");
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        is_get
            && !list.is_empty()
            && (list.len() == 1 || self.plain_operator_body())
            && list.iter().all(|&id| {
                let decl = self.program.decl(id);
                decl.templates.is_empty()
                    && self.program.scope_of(decl.scope).kind == ScopeKind::File
                    && decl.ty.is_some_and(|ty| self.program.results.contains_key(&ty))
            })
            && self.context.live == Live::Always
    }

    fn vector_result_parameter(&self, locals: List, call: ExprId) -> Option<(u32, [Symbol; 2])> {
        let p = &self.program;
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [name] = p.path(path) else { return None };
        let caller = self.context.function?;
        let body = p.decl(caller);
        let binding = p.decl(p.list(locals).next()?);
        if path.global
            || args.len() != 1
            || locals.len() != 2
            || p.extent != Extent::Whole
            || !self.has_main()
            || !p.stuck.is_empty()
            || !p.unread.is_empty()
            || self.context.live != Live::Always
            || self.context.behind_return
            || self.context.lambda.is_some()
            || body.kind != DeclKind::Function
            || body.flags.has(Flags::SPECIALIZED)
            || body.scope != Program::FILE && !body.flags.has(Flags::STATIC)
            || self.instances.querying
            || self.instances.active_default.is_some()
            || self.context.arguments.is_some_and(|args| !self.instances.binding_calls.contains(&(caller, args)))
            || p.node(binding.ty?) != TypeNode::Auto
            || !p.tokens.is(p.tokens.at_offset(binding.at).checked_sub(1)?, Op::OpenParen)
            || scope != binding.scope
            || self.context.after_exit
            || p.may_find_by_argument(name.name, None)
            || p.reaches(scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            })
        {
            return None;
        }
        let Found::Functions(ids) = p.found(callee, &self.library) else { return None };
        let &[id] = ids.as_slice() else { return None };
        let function = p.decl(id);
        let results = *p.results.get(&function.ty?)?;
        let parameter = p.list(function.templates).next()?;
        let param = p.decl(parameter);
        let formal = p.decl(p.list(function.params).next()?);
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.at >= name.at
            || function.flags != Flags::default()
            || function.constraint.is_some()
            || function.body.is_none()
            || function.templates.len() != 1
            || function.params.len() != 1
            || results.len() != locals.len()
            || formal.init != Init::None
            || formal.flags.has(Flags::PACK.with(Flags::OUT))
            || param.kind != DeclKind::TypeParameter
            || param.flags.has(Flags::PACK)
            || param.ty.is_some()
            || !param.templates.is_empty()
            || !p.scope_of(Program::FILE).opened.is_empty()
            || !p.scope_of(Program::FILE).named(function.name).eq([id])
            || self.library.has_function_somewhere(p.tokens.names.text(function.name))
            || self.library.is_known_somewhere(p.tokens.names.text(param.name))
            || self.decls_named(param.name).any(|decl| decl.kind != DeclKind::TypeParameter)
        {
            return None;
        }
        let vector_element = |ty| {
            let TypeNode::Named { path, scope } = p.node(ty) else { return None };
            let [root, vector] = p.path(path) else { return None };
            let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &self.library) else { return None };
            let args = vector.args?;
            if root.name != Symbol::STD || self.library.type_name(k) != "std::vector" || args.len() != 1 {
                return None;
            }
            p.list::<TypeNodeId>(args).next()
        };
        let argument = match (name.args, p.expr_kind(p.list(args).next()?)) {
            (None, ExprKind::Construct { ty, braces: true, .. }) => vector_element(ty)?,
            (Some(explicit), ExprKind::Braces { designated: false, .. }) if explicit.len() == 1 => {
                p.list(explicit).next()?
            }
            _ => return None,
        };
        let TypeNode::Named { path, .. } = p.node(argument) else { return None };
        let [number] = p.path(path) else { return None };
        Number::named(p.tokens.names.text(number.name))?;
        let TypeNode::Reference(inner, Binding::Lvalue) = p.node(formal.ty?) else { return None };
        let TypeNode::Const(vector) = p.node(inner) else { return None };
        let written = |ty| {
            matches!(p.node(ty), TypeNode::Named { path, scope }
            if !path.global && matches!(p.path(path), [part] if part.name == param.name && part.args.is_none())
                && p.find_path(path, scope, &self.library) == Found::Decl(parameter))
        };
        (written(vector_element(vector)?) && p.list(results).any(written)).then_some((name.at, [param.name, name.name]))
    }

    fn demanded_binding(&self, locals: List, call: ExprId) -> Option<DeclId> {
        let arguments = self.context.arguments?;
        let owner = self.context.lambda.or(self.context.function)?;
        if !self.instances.binding_calls.contains(&(owner, arguments)) {
            return None;
        }
        let p = &self.program;
        let first = p.list(locals).next()?;
        let binding = p.decl(first);
        let site = self.direct_statement(p.decl(owner).body?, binding.at)?;
        let first_token = p.tokens.at_offset(binding.at);
        if site != (StmtKind::Bindings { locals, value: call })
            || !self.is_in_instance(first)
            || self.context.behind_return
            || self.instances.querying
            || locals.len() != 2
            || p.node(binding.ty?) != TypeNode::Auto
            || !p.tokens.is(first_token.checked_sub(1)?, Op::OpenParen)
            || !self.hidden_results(call)
        {
            return None;
        }
        let ExprKind::Call { callee, args } = p.expr_kind(call) else { return None };
        let ExprKind::Name { path, scope } = p.expr_kind(callee) else { return None };
        let [name] = p.path(path) else { return None };
        let id = self.plain_result_call(call)?;
        let f = p.decl(id);
        let arg = p.list(args).next()?;
        let param = p.decl(p.list(f.params).next()?);
        let number = |node| {
            let TypeNode::Named { path, .. } = p.node(node) else { return None };
            let [part] = p.path(path) else { return None };
            Number::named(p.tokens.names.text(part.name)).filter(|_| !path.global && part.args.is_none())
        };
        let results = *p.results.get(&f.ty?)?;
        let n = number(param.ty?)?;
        (f.kind == DeclKind::Function
            && f.live == Live::Always
            && f.at < binding.at
            && f.params.len() == 1
            && args.len() == 1
            && !n.is_float()
            && n != Number::Bool
            && name.args.is_none()
            && scope == binding.scope
            && p.list::<DeclId>(locals).all(|id| p.scope_of(scope).named(p.decl(id).name).eq([id]))
            && matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
            && results.len() == locals.len()
            && p.list(results).all(|ty| number(ty).is_some())
            && p.scope_of(Program::FILE).named(f.name).eq([id])
            && !p.reaches(scope, |id| {
                let scope = p.scope_of(id);
                scope.unsure || !scope.opened.is_empty() || scope.named(Symbol::STD).next().is_some()
            }))
        .then_some(id)
    }

    pub(super) fn typeless_name(&self, value: &Value, fits: fn(Several) -> bool) -> Option<(Symbol, QTy)> {
        let expr = value.expr?;
        let ExprKind::Name { .. } = self.program.expr_kind(expr) else { return None };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let &(several, ty) = self.typeless.get(&id)?;
        fits(several).then(|| (self.program.decl(id).name, ty))
    }

    pub(in crate::model) fn number_from_results(&self, id: DeclId) -> Option<Number> {
        let &(Several::Other, ty) = self.typeless.get(&id)? else { return None };
        self.number_of(ty)
    }

    fn inherited_count(&self, first: DeclId, value: Value) -> Option<usize> {
        use crate::model::program::Access;
        let p = &self.program;
        let binding = p.decl(first);
        self.checked_body(binding.at)?;
        if p.node(binding.ty?) != TypeNode::Auto || !p.stuck.is_empty() || !p.unread.is_empty() {
            return None;
        }
        let ExprKind::Construct { ty, args, braces: true } = p.expr_kind(value.expr?) else { return None };
        let literal = |arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(_))));
        if !p.list(args).all(literal) {
            return None;
        }
        let record = |node| {
            let TypeNode::Named { path, scope } = p.node(node) else { return None };
            let [part] = p.path(path) else { return None };
            let Found::Decl(id) = p.find_path(path, scope, &self.library) else { return None };
            let class = p.decl(id);
            let body = p.scope_of(class.inner?);
            let field = |id| {
                let decl = p.decl(id);
                decl.kind == DeclKind::Field && decl.access == Access::Public && decl.flags == Flags::default()
            };
            (part.args.is_none()
                && class.kind == DeclKind::Class
                && class.name == part.name
                && class.scope == Program::FILE
                && p.scope_of(class.scope).named(class.name).eq([id])
                && class.templates.is_empty()
                && class.flags == Flags::default()
                && !body.unsure
                && body.decls().all(field))
            .then_some(id)
        };
        let class = record(ty)?;
        let [base] = p.bases_of(class) else { return None };
        if base.is_virtual
            || base.access != Access::Public
            || !matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Script(id), _) if id == class)
        {
            return None;
        }
        let parent = record(base.ty)?;
        let count = self.own_fields(parent).len() + self.own_fields(class).len();
        (p.bases_of(parent).is_empty() && args.len() == count).then_some(count)
    }

    fn bind(&mut self, locals: List, value: Value) {
        let names: Vec<DeclId> = self.program.list(locals).collect();
        let Some(&first) = names.first() else { return };
        let at = self.program.decl(first).at;
        let is_array = matches!(self.types.kind(value.ty.id), TyKind::Array(..));
        let whole = match self.program.decl(first).ty {
            Some(node) if is_array => value.ty.with_const(matches!(self.program.node(node), TypeNode::Const(_))),
            Some(node) if !self.is_open(value.ty) => {
                let ty = self.deduce_auto(node, &value);
                self.types.referred(ty).0
            }
            _ => value.ty,
        };
        if let Some((kind, name)) = self.hidden_fields(whole) {
            let parts = Parts { names: [name; 2], types: [Some(value.ty), None], ..Parts::default() };
            let checked = value.shape == Shape::Name
                && !self.is_open(whole)
                && matches!(self.types.kind(whole.id), TyKind::Class(Owner::Script(class), _)
                    if self.program.bases_of(class).is_empty()
                        && self.program.decl(class).templates.is_empty()
                        && self.program.decl(class).inner.is_some_and(|scope| !self.program.scope_of(scope).unsure)
                        && self.own_fields(class).len() == names.len());
            let count = (kind == &SPLIT_FIELDS).then(|| self.inherited_count(first, value)).flatten();
            if let Some(count) = count.filter(|&count| count < names.len()) {
                let parts = Parts { numbers: [count as i64, names.len() as i64], ..parts };
                self.report_body(at, Problem::Other { kind: &BINDING_COUNT, parts }, &[value], true);
            } else {
                self.report_body(at, Problem::Other { kind, parts }, &[value], checked);
            }
            for &name in &names {
                self.set_declared(name, QTy::UNKNOWN);
            }
            return;
        }
        let parts = match self.parts(whole) {
            Answer::Unknown if names.len() == 2 && self.is_text_or_vector(whole) => Answer::No,
            Answer::Unknown if names.len() == 2 && self.is_map_iterator(whole) => Answer::No,
            Answer::Unknown if names.len() == 3 && self.is_of(whole, "std::string") => Answer::No,
            other => other,
        };
        let parts = match parts {
            Answer::Yes(parts) => parts,
            Answer::No if self.program.extent == Extent::Part && value.shape == Shape::Call => Vec::new(),
            Answer::No if value.expr.is_some_and(|call| self.several_results(call).is_some()) => Vec::new(),
            Answer::No => {
                let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
                self.report(at, Problem::Other { kind: &NO_PARTS, parts }, &[value]);
                Vec::new()
            }
            Answer::Unknown => Vec::new(),
        };
        if !parts.is_empty() && parts.len() != names.len() && self.counts_fields(whole) {
            let numbers = [parts.len() as i64, names.len() as i64];
            let parts = Parts { types: [Some(value.ty), None], numbers, ..Parts::default() };
            let checked = is_array && !self.is_open(whole) && value.shape == Shape::Name;
            self.report_body(at, Problem::Other { kind: &BINDING_COUNT, parts }, &[value], checked);
        }
        let tuple =
            parts.len() == names.len() && parts.len() > 1 && self.is_of(whole, "std::tuple") && !self.is_open(whole);
        if tuple && value.expr.is_some_and(|expr| self.binds_tuple_alias(first, expr)) {
            let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
            self.report(at, Problem::Other { kind: &ALIASED_TUPLE, parts }, &[value]);
        }
        let results = value.expr.and_then(|call| self.result_count(call));
        if let Some((name, count)) = results.filter(|&(_, count)| count as usize != names.len()) {
            let numbers = [count.into(), names.len() as i64];
            let parts = Parts { names: [name; 2], numbers, ..Parts::default() };
            self.report(at, Problem::Other { kind: &RESULT_COUNT, parts }, &[]);
        }
        if value.expr.is_some_and(|call| self.is_hidden_call(call) || self.demanded_binding(locals, call).is_some()) {
            self.report(at, Problem::Other { kind: &HIDDEN_RESULTS, parts: Parts::default() }, &[value]);
        }
        let written = self.program.decl(first).ty.map(|node| self.program.node(node));
        let plain = matches!(written, Some(TypeNode::Auto));
        let reference = match written {
            Some(TypeNode::Reference(inner, Binding::Lvalue)) => match self.program.node(inner) {
                TypeNode::Auto => true,
                TypeNode::Const(of) => matches!(self.program.node(of), TypeNode::Auto),
                _ => false,
            },
            _ => false,
        };
        if matches!(written, Some(TypeNode::Const(inner)) if self.program.node(inner) == TypeNode::Auto)
            && results.is_some_and(|(_, count)| count as usize == names.len())
            && self.program.extent == Extent::Whole
        {
            if let Some((Several::Other, nodes)) = value.expr.and_then(|call| self.several_call(call, true)) {
                for (&id, node) in names.iter().zip(nodes) {
                    let ty = self.resolve(node);
                    if self.number_of(ty).is_some() {
                        self.const_results.insert(id);
                    }
                }
            }
        }
        let several = value.expr.filter(|_| plain || reference).and_then(|call| self.several_call(call, reference));
        if reference && several.as_ref().is_some_and(|(_, nodes)| nodes.len() == names.len()) {
            self.report(at, Problem::Other { kind: &RESULTS_BY_VALUE, parts: Parts::default() }, &[value]);
        }
        let several = several.filter(|_| plain);
        if tuple && plain && several.is_none() && value.expr.is_some() && self.context.live == Live::Always {
            self.tuple_parts.extend(names.iter().copied());
        }
        for (k, &name) in names.iter().enumerate() {
            if let Some((several, node)) =
                several.as_ref().and_then(|(several, nodes)| Some((*several, *nodes.get(k)?)))
            {
                let ty = self.resolve(node);
                self.typeless.insert(name, (several, ty));
            }
            let known = if parts.len() == names.len() { parts[k] } else { QTy::UNKNOWN };
            self.set_declared(name, known);
        }
    }

    fn binds_tuple_alias(&self, first: DeclId, expr: ExprId) -> bool {
        if self.context.live != Live::Always || self.context.arguments.is_some() || self.context.lambda.is_some() {
            return false;
        }
        let plain = |mut node| {
            if let TypeNode::Reference(inner, Binding::Lvalue) = self.program.node(node) {
                node = inner;
            }
            if let TypeNode::Const(inner) = self.program.node(node) {
                node = inner;
            }
            self.program.node(node)
        };
        if self.program.decl(first).ty.map(plain) != Some(TypeNode::Auto) {
            return false;
        }
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let object = self.program.decl(id);
        let local = matches!(self.program.scope_of(object.scope).kind, ScopeKind::Block | ScopeKind::Function);
        if !local || !matches!(object.kind, DeclKind::Variable | DeclKind::Parameter) {
            return false;
        }
        let Some(TypeNode::Named { path, scope }) = object.ty.map(plain) else { return false };
        let Found::Decl(id) = self.program.find_path(path, scope, &self.library) else { return false };
        let alias = self.program.decl(id);
        let tokens = &self.program.tokens;
        let source = tokens.at_offset(self.start(expr));
        alias.kind == DeclKind::Alias
            && alias.templates.is_empty()
            && tokens.name(tokens.at_offset(alias.at).saturating_sub(1)) == Some(Symbol::USING)
            && tokens.is(source.saturating_sub(1), Op::Assign)
            && tokens.name(source) == Some(object.name)
            && tokens.is(source + 1, Op::Semicolon)
    }

    fn is_map_iterator(&self, ty: QTy) -> bool {
        ["std::map_iterator", "std::map_const_iterator"].iter().any(|name| self.is_of(ty, name))
    }

    fn is_text_or_vector(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Class(Owner::Library(k), _)
            if matches!(self.library.type_name(k), "std::string" | "std::vector" | "std::set"))
    }

    fn counts_fields(&self, ty: QTy) -> bool {
        match self.types.kind(ty.id) {
            TyKind::Class(Owner::Library(k), _) => {
                let name = self.library.type_name(k);
                matches!(name, "std::pair" | "std::tuple" | "std::array")
                    || PLAIN_VALUES.iter().any(|one| one.0 == name)
            }
            TyKind::Class(..) | TyKind::Array(..) => true,
            _ => false,
        }
    }

    fn parts(&mut self, ty: QTy) -> Answer<Vec<QTy>> {
        const MOST: u64 = 256;
        match self.types.kind(ty.id) {
            TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Null => Answer::No,
            TyKind::Enum(owner) if self.is_scoped(owner) == Some(true) => Answer::No,
            TyKind::Array(of, Some(count)) if (1..=MOST).contains(&count) => {
                Answer::Yes(vec![of.with_const(ty.constant); count as usize])
            }
            TyKind::Class(Owner::Library(k), args) => {
                let args = self.types.args(args).clone();
                match self.library.type_name(k) {
                    "std::pair" | "std::tuple" if !args.is_empty() => {
                        Answer::Yes(args.iter().map(|arg| arg.with_const(ty.constant)).collect())
                    }
                    "std::array" => match args.get(1).map(|count| self.types.kind(count.id)) {
                        Some(TyKind::Constant(count)) if (1..=MOST as i64).contains(&count) => {
                            Answer::Yes(vec![args[0].with_const(ty.constant); count as usize])
                        }
                        _ => Answer::Unknown,
                    },
                    name => match PLAIN_VALUES.iter().find(|one| one.0 == name) {
                        Some(&(_, element, count)) => Answer::Yes(vec![element.with_const(ty.constant); count]),
                        None => Answer::Unknown,
                    },
                }
            }
            TyKind::Class(Owner::Script(class), _) => {
                let adapted = self.program.tokens.names.find("tuple_size").is_some();
                if adapted || !self.program.bases_of(class).is_empty() {
                    return Answer::Unknown;
                }
                let Some(fields) = self.fields(ty).filter(|fields| !fields.is_empty()) else { return Answer::Unknown };
                let access = |&(field, _): &(DeclId, QTy)| {
                    self.program.decl(field).access == crate::model::program::Access::Public
                };
                if !fields.iter().all(access) {
                    return Answer::Unknown;
                }
                let constant = |field: QTy| match self.types.kind(field.id) {
                    TyKind::Reference(..) => field,
                    _ => field.with_const(ty.constant),
                };
                Answer::Yes(fields.into_iter().map(|(_, field)| constant(field)).collect())
            }
            _ => Answer::Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::syntax::Span;
    use crate::model::testing::Bench;

    impl Bench {
        fn stmt(&mut self, kind: StmtKind) -> StmtId {
            self.typer.program.stmt(kind, Span::default())
        }

        fn number(&mut self, value: i128) -> ExprId {
            self.expr(ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(value)))))
        }

        fn auto_function(&mut self, returns: &[Option<ExprId>]) -> DeclId {
            let returns: Vec<StmtId> = returns.iter().map(|&value| self.stmt(StmtKind::Return(value))).collect();
            let list = self.typer.program.add_list(returns);
            let body = self.stmt(StmtKind::Block(list));
            let function = self.declare(DeclKind::Function, "f", Program::FILE);
            let auto = self.typer.program.type_node(TypeNode::Auto);
            let decl = &mut self.typer.program.decls[function.0 as usize];
            (decl.ty, decl.body) = (Some(auto), Some(body));
            function
        }
    }

    #[test]
    fn a_body_is_walked_once() {
        let mut bench = Bench::new();
        let one = bench.number(1);
        let function = bench.auto_function(&[Some(one)]);
        bench.typer.returned.push((7, Value::UNKNOWN));
        bench.typer.walk_function(function);
        assert_eq!(bench.typer.returned, [(7, Value::UNKNOWN)]);
        bench.typer.bodies.insert(function, QTy::BOOL);
        bench.typer.walk();
        assert_eq!(bench.typer.returns(function), QTy::BOOL);
    }

    #[test]
    fn returns_without_values_are_void() {
        let mut bench = Bench::new();
        let function = bench.auto_function(&[None]);
        assert_eq!(bench.typer.returns(function), QTy::VOID);
    }

    #[test]
    fn a_text_that_was_not_understood_hides_the_result() {
        let mut bench = Bench::new();
        let function = bench.auto_function(&[None]);
        let body = bench.stmt(StmtKind::Opaque);
        bench.typer.program.decls[function.0 as usize].body = Some(body);
        assert_eq!(bench.typer.returns(function), QTy::UNKNOWN);
    }

    #[test]
    fn caught_references_need_no_initializer() {
        let mut bench = Bench::new();
        let local = bench.declare(DeclKind::Variable, "e", Program::FILE);
        let reference = bench.typer.program.type_node(TypeNode::Auto);
        let reference = bench.typer.program.type_node(TypeNode::Reference(reference, Binding::Lvalue));
        bench.typer.program.decls[local.0 as usize].ty = Some(reference);
        let locals = bench.typer.program.add_list([local]);
        let (first, body) = (bench.stmt(StmtKind::Local(locals)), bench.stmt(StmtKind::Quiet));
        let list = bench.typer.program.add_list([first, body]);
        let handler = bench.stmt(StmtKind::Block(list));
        let handlers = bench.typer.program.add_list([handler]);
        let whole = bench.stmt(StmtKind::Try { body, handlers });
        bench.typer.statement(whole);
        assert!(bench.messages().is_empty());
        bench.typer.statement(first);
        assert_eq!(bench.messages().len(), 1);
    }

    #[test]
    fn elements_of_ranges() {
        let mut bench = Bench::new();
        for (range, wanted) in [
            ("std::vector<int32>", "int32&"),
            ("const std::vector<int32>", "const int32&"),
            ("std::set<int32>", "const int32&"),
            ("std::map<int32, bool>", "std::pair<const int32, bool>&"),
            ("float64[4]", "float64&"),
        ] {
            let (value, wanted) = (bench.object(range, Shape::Name), bench.ty(wanted));
            assert_eq!(bench.typer.range_element(&value).yes(), Some(wanted), "{range}");
        }
        for range in ["int32", "int32*"] {
            let value = bench.object(range, Shape::Name);
            assert!(bench.typer.range_element(&value).is_no());
        }
    }

    #[test]
    fn bindings_take_fields_and_count_them() {
        let mut bench = Bench::new();
        let class = bench.class("P");
        bench.field(class, "a", "int32");
        bench.field(class, "b", "bool");
        let names = ["x", "y", "z"].map(|name| bench.declare(DeclKind::Binding, name, Program::FILE));
        let value = bench.object("P", Shape::Name);
        let two = bench.typer.program.add_list(names[..2].iter().copied());
        bench.typer.bind(two, value);
        assert_eq!(
            names[..2].iter().map(|&name| bench.typer.declared(name)).collect::<Vec<_>>(),
            [QTy::INT32, QTy::BOOL]
        );
        assert!(bench.messages().is_empty());
        let three = bench.typer.program.add_list(names);
        bench.typer.bind(three, value);
        let number = bench.object("int32", Shape::Name);
        bench.typer.bind(two, number);
        assert_eq!(
            bench.messages(),
            ["`P` has 2 fields, but 3 names are bound to it", "`int32` has no fields or elements to bind names to"]
        );
    }

    #[test]
    fn dead_arms_lose_their_returns() {
        let mut bench = Bench::new();
        let (yes, no) = (bench.number(1), bench.number(2));
        let (yes, no) = (bench.stmt(StmtKind::Return(Some(yes))), bench.stmt(StmtKind::Return(Some(no))));
        bench.typer.arm(yes, false, false);
        bench.typer.arm(no, true, false);
        assert_eq!(bench.typer.returned.len(), 1);
        bench.typer.arm(no, true, true);
        assert_eq!(bench.typer.returned[1].1, Value::UNKNOWN);
    }

    const CLASSES: &str = "struct S { int32 a; float64 b; std::string t; };\nstruct P2 { int32 a; int32 b; };\n\
        struct C { int32 n; C(int32 a, int32 b) { n = a; } };\nstruct X { int32 n; explicit X(int32 a) { n = a; } };\n\
        struct D : P2 { int32 c; };\nclass V { int32 n; public: int32 m; };\nenum E { e_a, e_b };\n\
        enum class K { a, b };\n";

    fn found(source: &str) -> Vec<String> {
        let unit = crate::base::Unit::new(&format!("{CLASSES}{source}"), "t.em").expect("readable");
        let library = crate::model::library::Library::load();
        let program = Program::build(&unit, &crate::base::State::default(), &library);
        let mut typer = Typer::new(program, library);
        typer.walk();
        typer.reports.iter().map(|one| crate::model::render::message(&typer, &one.problem)).collect()
    }

    fn check(rows: &[(&str, &str)]) {
        for (source, wanted) in rows {
            let wanted: &[&str] = if wanted.is_empty() { &[] } else { &[*wanted] };
            assert_eq!(found(source), wanted, "{source}");
        }
    }

    #[test]
    fn only_concrete_method_specializations_are_read() {
        let head = "namespace n { template<typename T> struct Box { T item; void put(T v) const { } }; }";
        let check = |method: &str| found(&format!("{head} {method}"));
        assert_eq!(check("template<> void n::Box<S>::put(S v) const { item.none; }"), ["no field `none` on type `S`"]);
        for method in [
            "template<> void n::Box<S>::put(S v) const { item.a; }",
            "template<typename U> void n::Box<U>::put(U v) const { S x; x.none; }",
            "template<> void n::Box<Unknown>::put(S v) const { S x; x.none; }",
            "template<> void n::Box<S>::put(int32 v) const { S x; x.none; }",
            "void n::Box<S>::put(S v) const { S x; x.none; }",
        ] {
            assert!(check(method).is_empty(), "{method}");
        }
        let shadow =
            "namespace n { struct S { int32 other; }; template<typename T> struct Box { T item; void read() { } }; }";
        assert!(found(&format!("{shadow} template<> void n::Box<S>::read() {{ item.a; }}")).is_empty());
    }

    #[test]
    fn lists_of_real_programs() {
        check(&[
            ("void f() { S x{1, 2.0, \"a\", 4}; }", "4 values for `S`, which takes 3"),
            ("void f() { S x{\"a\", 2.0, \"a\"}; }", "cannot convert a string literal to `int32`"),
            ("void f() { S x{1.5, 2.0, \"a\"}; }", "`float64` does not fit `int32` in braces without loss; cast it"),
            ("void f() { S x{.b = 1.0, .a = 1}; }", "`.a` must stand in the order of the fields"),
            ("void f() { S x{.a = 1, 2.0}; }", "a list in braces names all fields with `.field =` or none of them"),
            ("void f() { C x; }", "`C` needs constructor arguments"),
            ("void f() { C x{}; }", "`C` needs constructor arguments"),
            ("void f() { X x = {1}; }", "the constructor of `X` for this value is `explicit`; write it as a call"),
            ("void f() { S x{1, 2.0, \"a\"}; S y{}; S z = {.b = 1.0}; C c{1, 2}; X e{1}; V v; }", ""),
            ("void f() { D x{1, 2, 3, 4}; }", "4 values for `D`, which takes 3"),
            ("void f() { D x = {{1, 2}, 3}; D y = {{1}, 3}; D z = {1, 2, 3}; }", ""),
            ("struct B { B() { } }; void f() { C c(B()); }", ""),
        ]);
    }

    #[test]
    fn variables_of_real_programs() {
        check(&[
            ("void f() { auto x; }", "`x` is `auto` and needs an initializer to get its type from"),
            ("void f() { const int32 x; }", "`x` is const and needs an initializer"),
            ("void f() { int32& r; }", "`r` is a reference and needs an initializer"),
            ("void f() { try { } catch (std::exception& e) { } catch (...) { } }", ""),
            (
                "void f(std::unique_ptr<S> u) { std::unique_ptr<S> w = u; }",
                "`std::unique_ptr<S>` cannot be copied; use `std::move`",
            ),
            ("int32 key = \"text\";", "cannot convert a string literal to `int32`"),
            ("constexpr bool K = \"text\";", "cannot convert a string literal to `bool`"),
            ("const bool K = \"text\";", ""),
        ]);
    }

    #[test]
    fn assignments_of_real_programs() {
        let computed = "the target of the assignment is a value of type `int32`, not an object";
        check(&[
            ("void f() { int32 a = 0; 5 = a; }", computed),
            ("void f() { int32 a = 0; (a) = 1; }", ""),
            ("void f() { if constexpr (false) { 5 = 2; } }", ""),
            ("P2 make() { P2 w; return w; } void f() { P2 w; make() = w; }", ""),
            ("void f() { int32 r[2]; r = r; }", "an array cannot be assigned; copy its elements"),
            ("void f() { S x; int32 z{}; z = x; }", "cannot convert `S` to `int32`"),
            ("void f() { int32 x = 1; std::string z{}; z = x; }", ""),
            ("void f() { int32 x = 1; delete x; }", "`int32` is not a pointer, so it cannot be deleted"),
            ("void f() { S* p = new S(); delete p; }", ""),
        ]);
    }

    #[test]
    fn returns_of_real_programs() {
        check(&[
            ("void f() { return true; }", "returns `bool`, but the result is `void`"),
            ("void f() { return \"\"; }", "returns a string literal, but the result is `void`"),
            ("int32 f() { return \"a\"; }", "returns a string literal, but the result is `int32`"),
            ("P2 f() { return {1, 2}; } void g() { return; }", ""),
        ]);
    }

    #[test]
    fn statements_of_real_programs() {
        check(&[
            ("void f() { switch (1.5) { case 1: break; } }", "`switch` needs an integer or enum, not `float64`"),
            (
                "void f() { int32 x = 1; switch (x) { case \"a\": break; } }",
                "a `case` for `int32` cannot be a string literal",
            ),
            ("void f() { switch (e_a) { case 5: break; } }", ""),
            ("void f() { for (auto x : 5) { } }", "cannot loop over `int32`"),
            ("void f() { auto [a, b, c] = P2{1, 2}; }", "`P2` has 2 fields, but 3 names are bound to it"),
            ("void f() { auto [a, b] = 5; }", "`int32` has no fields or elements to bind names to"),
            ("void f() { if constexpr (false) { S s = 1; } }", ""),
            ("void f() { if (false) { S s = 1; } }", "cannot convert `int32` to `S`"),
            ("void f() { std::map<int32, S> m; for (auto [k, v] : m) { int32 n = k; } }", ""),
            (
                "void f() { std::map<int32, S> m; for (auto [k, v] : m) { int32 n = v; } }",
                "cannot convert `S` to `int32`",
            ),
        ]);
    }

    #[test]
    fn answers_about_switch_and_delete() {
        let switch = |ty: &str| format!("`switch` needs an integer or enum, not {ty}");
        let no_pointer = |ty: &str| format!("`{ty}` is not a pointer, so it cannot be deleted");
        let nothing = |ty: &str| format!("`{ty}` is not a pointer, so this `delete` has nothing to free");
        check(&[
            ("void f() { int32 x = 1; int32* p = &x; switch (p) { default: break; } }", &switch("`int32*`")),
            ("void f() { switch (nullptr) { default: break; } }", &switch("`nullptr`")),
            ("void f() { int32 r[2]; switch (r) { default: break; } }", &switch("`int32[2]`")),
            ("void f() { bool b = true; switch (b) { case true: break; } }", ""),
            (
                "void f() { int32 x = 1; switch (x) { case nullptr: break; } }",
                "a `case` for `int32` cannot be `nullptr`",
            ),
            ("void f() { int32 x = 1; switch (x) { case K::a: break; } }", "a `case` for `int32` cannot be `K`"),
            ("void f() { int32 x = 1; switch (x) { case e_a: break; } }", ""),
            ("void f() { K k = K::a; switch (k) { case 1: break; } }", "a `case` for `K` cannot be `int32`"),
            ("void f() { delete nullptr; }", ""),
            ("void f() { std::unique_ptr<S> u; delete u; }", &no_pointer("std::unique_ptr<S>")),
            ("void f() { int32 r[2]; delete r; }", &no_pointer("int32[2]")),
            ("void f() { std::string s; delete s; }", &no_pointer("std::string")),
            ("struct Q { P2 p; }; void f() { P2 p; Q q; p.a = 1; delete q.p; }", &no_pointer("P2")),
            ("int32 one() { return 1; } void f() { delete one(); }", &no_pointer("int32")),
            ("void f() { int32 n = 1; int32* p = &n; delete p + 1; }", ""),
            ("struct Q { int32 n; ~Q() { delete n; } }; void f() { Q q; }", &nothing("int32")),
            ("struct Q { int32 n; }; void f() { Q q; delete q.n; }", &nothing("int32")),
            ("int32 n; void f() { delete n; }", &nothing("int32")),
            ("void f() { static int32 n = 1; delete n; }", &nothing("int32")),
            ("void f() { int32 n = 1; int32* p = &n; delete *p; }", &nothing("int32")),
            ("void f() { std::vector<S> v; delete v[0]; }", &nothing("S")),
        ]);
    }

    #[test]
    fn answers_about_targets() {
        let no_object = |ty: &str| format!("the target of the assignment is a value of type `{ty}`, not an object");
        let arrays = "an array cannot be assigned; copy its elements";
        check(&[
            ("void f() { e_a = e_b; }", &no_object("E")),
            ("void f() { K::a = K::b; }", &no_object("K")),
            ("int32 one() { return 1; } void f() { one = one; }", "a function cannot be assigned to"),
            ("void f() { nullptr = nullptr; }", &no_object("nullptr")),
            (
                "void f() { std::string s; \"a\" = s; }",
                "the target of the assignment is a value of type a string literal, not an object",
            ),
            ("P2 make() { P2 p; return p; } void f() { make() = make(); }", ""),
            ("P2 make() { P2 p; return p; } void f() { make().a = 1; }", &no_object("int32")),
            (
                "struct B { P2 own; operator P2&() { return own; } };\n\
                 void f(bool c) { P2 a; B b; (!c ? a : b).a = 1; }",
                "",
            ),
            ("void f() { int32 r[2]; r = 5; }", ""),
            ("void f() { int32 r[2]; int32 q[3]; r = q; }", arrays),
            ("void f() { int32 r[2]; r = {1, 2}; }", arrays),
            ("void f() { P2 s; s = {1, 2}; }", ""),
            ("void f() { int32 x = 1; x = {2}; }", ""),
            (
                "struct Q { int32 n; const int32 k = 1; void operator=(const Q& o) { n = o.n; } };\n\
                void f() { Q a{}; Q b{}; a = b; }",
                "",
            ),
        ]);
    }

    #[test]
    fn answers_about_constructors() {
        check(&[
            ("struct M { int32 n; M() : n(\"a\") {} };", "cannot convert a string literal to `int32`"),
            (
                "struct M { int32 n; M() : n{1.5} {} };",
                "`float64` does not fit `int32` in braces without loss; cast it",
            ),
            ("struct M { int32 n; M() : n(1, 2) {} };", "2 values for `int32`, which takes 1"),
            ("struct M { C c; M() : c(1) {} };", "call to `C` passes 1 argument(s), but it takes 2"),
            ("struct M { C c; M() {} };", "`C` needs constructor arguments"),
            ("struct M { C c{1, 2}; M() {} };", ""),
            ("struct M { C c; M() : c(1, 2) {} };", ""),
            ("struct M { C c; M(int32 a) : c(a, a) {} M() : M(1) {} };", ""),
            ("struct M { int32& r; M(int32& a) : r(a) {} };", ""),
            ("struct M : C { M() : C(1) {} };", "call to `C` passes 1 argument(s), but it takes 2"),
            ("struct M : C { M() {} };", "`C` needs constructor arguments"),
            ("using T = C; struct M : C { M() : T(1, 2) {} };", ""),
            ("struct M { C c; using Self = M; M(int32 a) : c(a, a) {} M() : Self(1) {} };", ""),
            ("struct M : C { M() : C(1, 2) {} };", ""),
            ("struct M { P2 s; M() : s(1, 2) {} };", ""),
            ("struct M { int32 n; M() : n() {} };", ""),
        ]);
    }

    #[test]
    fn answers_about_lists() {
        check(&[
            ("void f() { P2 s(1); }", ""),
            ("void f() { D d(1, 2); }", "cannot convert `int32` to `P2`"),
            ("void f() { char r[2] = \"abc\"; }", "the text needs 4 characters with its end mark, but the array has 2"),
            ("void f() { char r[4] = \"abc\"; }", ""),
            ("void f() { int32 x{{1}}; }", "a list inside a list cannot give one value of type `int32`"),
            ("void f() { K x = {1}; }", "cannot convert `int32` to `K`"),
            ("void f() { bool b{1}; }", ""),
            ("void f() { bool b{2}; }", "`int32` does not fit `bool` in braces without loss; cast it"),
            ("void f() { float32 x{1}; }", ""),
            (
                "void f() { int32 n = 3; float32 x{n}; }",
                "`int32` does not fit `float32` in braces without loss; cast it",
            ),
            ("void f() { int32* p = {nullptr}; }", ""),
            ("void f() { P2* p = new P2{1, 2, 3}; }", "3 values for `P2`, which takes 2"),
            ("void f() { P2* p = new P2(1); }", ""),
            ("void f() { C* p = new C(); }", "`C` needs constructor arguments"),
            ("void f() { C* p = new C; }", "`C` needs constructor arguments"),
            ("void f() { C* p = new C[2]; }", "`C` needs constructor arguments"),
            ("void f() { int32* p = new int32(\"a\"); }", "cannot convert a string literal to `int32`"),
            ("void f() { int32* p = new int32(1, 2); }", "2 values for `int32`, which takes 1"),
            ("void f() { int32* p = new int32[2]{1, 2}; }", ""),
        ]);
    }

    #[test]
    fn answers_about_variables() {
        check(&[
            ("struct Q { int32 x = 0; int32 y = 0; }; void f() { const Q q; }", ""),
            ("void f() { const std::string s; }", ""),
            ("void f() { int32* const p; }", "`p` is const and needs an initializer"),
            ("void f() { const int32 r[2]; }", "`r` is const and needs an initializer"),
            ("void f() { int32&& r; }", "`r` is a reference and needs an initializer"),
            ("void f() { auto x{1}; }", ""),
            ("void f() { auto x{1, 2}; }", "`x` is `auto`, so its list takes exactly one value"),
            ("void f() { auto& r = 5; }", "`int32&` needs an object with a name, not a temporary value"),
            ("void f() { const auto& r = 5; }", ""),
            ("void f() { auto* p = 5; }", "`p` is `auto*`, but its value is `int32`, not a pointer"),
            ("void f() { auto x = {1, 2}; }", ""),
        ]);
    }

    #[test]
    fn answers_about_bindings_and_loops() {
        let no_loop = |ty: &str| format!("cannot loop over `{ty}`");
        check(&[
            ("void f() { P2 s; auto [a] = s; }", "`P2` has 2 fields, but 1 names are bound to it"),
            (
                "void f() { D d{1, 2, 3}; auto [a, b, c] = d; }",
                "the fields of `D` come from two classes, so they cannot be bound to names",
            ),
            ("void f() { V v; auto [a, b] = v; }", "`n` of `V` is private, so its fields cannot be bound to names"),
            ("class I { int32 n; public: void f() { I i; auto [a] = i; } };", ""),
            ("void f() { int32 r[2] = {1, 2}; auto [a, b] = r; }", ""),
            (
                "void f() { int32 r[2] = {1, 2}; auto [a, b, c] = r; }",
                "`int32[2]` has 2 fields, but 3 names are bound to it",
            ),
            (
                "void f() { int32* p = nullptr; auto [a, b] = p; }",
                "`int32*` has no fields or elements to bind names to",
            ),
            (
                "void f() { std::vector<int32> v; auto [a, b] = v; }",
                "`std::vector<int32>` has no fields or elements to bind names to",
            ),
            (
                "void f() { std::array<int32, 2> r; auto [a, b, c] = r; }",
                "`std::array<int32, 2>` has 2 fields, but 3 names are bound to it",
            ),
            ("void f() { P2 s; for (auto x : s) { } }", &no_loop("P2")),
            ("int32* begin(P2& p) { return &p.a; } void f() { P2 s; for (auto x : s) { } }", ""),
            ("void f() { for (auto x : nullptr) { } }", &no_loop("nullptr")),
            ("void f() { for (auto x : K::a) { } }", &no_loop("K")),
            ("void f() { for (auto x : \"abc\") { } }", ""),
            ("void f() { std::queue<int32> v; for (auto x : v) { } }", &no_loop("std::queue<int32>")),
        ]);
    }

    #[test]
    fn binding_depends_on_the_written_tuple_type() {
        check(&[
            (
                "using Row = std::tuple<int64, int64>; void f() { Row row; auto& [a, b] = row; }",
                "the compiler cannot decompose `std::tuple<int64, int64>` through an alias; write the tuple type directly in the declaration",
            ),
            ("using Row = std::tuple<int64, int64>; void f() { std::tuple<int64, int64> row; auto [a, b] = row; }", ""),
            ("using Row = std::tuple<int64, int64>; void f() { Row row; auto [a] = row; }", "`std::tuple<int64, int64>` has 2 fields, but 1 names are bound to it"),
        ]);
    }

    #[test]
    fn answers_about_results() {
        check(&[
            ("void f() { return nullptr; }", "returns `nullptr`, but the result is `void`"),
            ("void n() { } void f() { return n(); }", ""),
            ("void f() { return {}; }", "returns a list in braces, but the result is `void`"),
            ("int32& f() { return 5; }", "`int32&` needs an object with a name, not a temporary value"),
            ("int32& f() { static int32 x = 1; return x; }", ""),
            (
                "const std::string& f() { return \"a\"; }",
                "`const std::string&` needs an object with a name, not a temporary value",
            ),
            ("std::vector<P2> all; const std::vector<std::string>& f() { return all; }", ""),
            ("P2 one; C f() { return one; }", "returns `P2`, but the result is `C`"),
            ("const int32& f() { return 5; }", "`const int32&` needs an object with a name, not a temporary value"),
            ("float64 g; int32& f() { return g; }", "returns `float64`, but the result is `int32&`"),
            ("C g(1, 2); int32& f() { return g; }", ""),
            ("void f(int32* p) { return p; }", "returns `int32*`, but the result is `void`"),
            ("struct M { M() { return nullptr; } };", "returns `nullptr`, but the result is `void`"),
            ("void f(int32 x, int32* p) { switch (x) { case p: break; } }", "a `case` for `int32` cannot be `int32*`"),
            ("void f() { auto* p = 0; auto& r = \"a\"; }", ""),
            (
                "void f() { std::tuple<int32, int32> t; auto [a, b, c] = t; }",
                "`std::tuple<int32, int32>` has 2 fields, but 3 names are bound to it",
            ),
            ("void f() { later(1); log(1, \"a\", 2); }", "there is no function `later`"),
            ("void f() { log(1, 2, 3); }", "call to `log` passes 3 argument(s), but it takes 1"),
            ("struct M { M() { return 1; } };", "returns `int32`, but the result is `void`"),
            ("struct M { ~M() { return 1; } };", "returns `int32`, but the result is `void`"),
            ("void f() { auto g = [](int32 a = \"a\") { return a; }; g(1); }", ""),
            ("int32 f(int32 a = \"a\") { return a; }", "cannot convert a string literal to `int32`"),
            ("auto f() { return; }", ""),
        ]);
    }

    #[test]
    fn unnamed_unions_leave_the_fields_unknown() {
        check(&[("struct U { union { int32 a; float32 b; }; int32 c; }; void f() { U u{1, 2, 3}; }", "")]);
    }
}

use std::rc::Rc;

use super::operator::Outcome;
use super::{Answer, Call, Choice, Init, Place, Rank, Several, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::problem::{Callee, Kind, Parts, Problem};
use crate::model::program::{
    Access, DeclId, DeclKind, Extent, Flags, Found, Init as Written, Live, ScopeId, ScopeKind,
};
use crate::model::quirks;
use crate::model::syntax::{CastKind, Constant, ExprId, ExprKind, List, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

pub(super) static MIXED: Kind = Kind {
    rule: "convert",
    text: "a list in braces names all fields with `.field =` or none of them",
    live: &[Live::Always],
    silent: None,
};
static NEW_TOO_EARLY: Kind = Kind {
    rule: "order",
    text: "`new` needs the size of {type}, which is defined below; move the definition up",
    live: &[Live::Always],
    silent: None,
};
static NAMES_FIELDS: Kind = Kind {
    rule: "convert",
    text: "{type} has a constructor, so its fields cannot be set by name with `.field =`; call the constructor",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static EXPLICIT: Kind = Kind {
    rule: "convert",
    text: "the constructor of {type} for this value is `explicit`; write it as a call",
    live: &[Live::Always],
    silent: None,
};
static NULL_INDEX: Kind =
    Kind { rule: "operand", text: "`nullptr` cannot be an index into {type}", live: &[Live::Always], silent: None };
static ERASED_ENUMERATOR: Kind = Kind {
    rule: "convert",
    text: "`{name}` has no type for `typeid` in the `std::any` constructor; bind it to a variable first",
    live: &[Live::Always],
    silent: None,
};
static TYPELESS: Kind = Kind {
    rule: "convert",
    text: "`{name}` has no type in this list, because it comes from a function of a namespace with several results; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};
pub static NO_COPY: Kind =
    Kind { rule: "convert", text: "{type} cannot be copied; use `std::move`", live: &[Live::Always], silent: None };
pub(super) static REFERENCE: Kind = Kind {
    rule: "convert",
    text: "`{name}` is a reference and needs an initializer",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static CONSTANT: Kind =
    Kind { rule: "convert", text: "`{name}` is const and needs an initializer", live: &[Live::Always], silent: None };
pub(in crate::model) static DELETE: Kind = Kind {
    rule: "operand",
    text: "{type} is not a pointer, so it cannot be deleted",
    live: &[Live::Always],
    silent: None,
};
pub static DELETE_NOTHING: Kind = Kind {
    rule: "operand",
    text: "{type} is not a pointer, so this `delete` has nothing to free",
    live: &[Live::Always],
    silent: None,
};
pub static MAP_OF_POINTERS: Kind = Kind {
    rule: "convert",
    text: "{type} cannot be built from a list of pairs, because it holds pointers; fill it with `m[key] = value` or `m.insert(...)`",
    live: &[Live::Always],
    silent: None,
};
static MAP_RANGE: Kind = Kind {
    rule: "convert",
    text: "{type} cannot be built from a range of pairs, because it holds pointers; copy the map instead",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static ARRAYS: Kind = Kind {
    rule: "convert",
    text: "an array cannot be assigned; copy its elements",
    live: &[Live::Always],
    silent: None,
};

pub(super) static PRIVATE: Kind = Kind {
    rule: "access",
    text: "the constructor of {type} for these values is private",
    live: &[Live::Always],
    silent: None,
};
pub static DELETED: Kind = Kind {
    rule: "convert",
    text: "the constructor of {type} for these values is deleted",
    live: &[Live::Always],
    silent: None,
};
static NO_TARGET: Kind = Kind {
    rule: "operand",
    text: "the target of the assignment is a value of type {type}, not an object",
    live: &[Live::Always],
    silent: None,
};
static SEVERAL_RESULTS: Kind = Kind {
    rule: "return",
    text: "`{name}` returns {number} values, but one is needed here; write `auto (a, b) = {name2}(...)`",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static FUNCTION_TARGET: Kind =
    Kind { rule: "operand", text: "a function cannot be assigned to", live: &[Live::Always], silent: None };
pub(in crate::model) static NESTED: Kind = Kind {
    rule: "convert",
    text: "a list inside a list cannot give one value of type {type}",
    live: &[Live::Always],
    silent: None,
};
static LIST_THROUGH_CALL: Kind = Kind {
    rule: "convert",
    text: "a list with several values cannot be assigned through this call; build a {type} first",
    live: &[Live::Always],
    silent: None,
};
static ONE_FILE: Kind = Kind {
    rule: "convert",
    text: "nothing can be assigned to a {type}; declare a new variable for the next file",
    live: &[Live::Always],
    silent: None,
};
static UNSIGNED_JSON: Kind = Kind {
    rule: "convert",
    text: "a `json_value` cannot be set to {type}; write `(int64)` before the value",
    live: &[Live::Always],
    silent: None,
};
static LONG_TEXT: Kind = Kind {
    rule: "convert",
    text: "the text needs {number} characters with its end mark, but the array has {number2}",
    live: &[Live::Always],
    silent: None,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    Text,
    Null,
    Object,
    String,
    Class,
}

impl<'a> Call<'a> {
    pub(super) fn constructor(args: &'a [Value], how: Init) -> Self {
        let how = if how == Init::Direct { Init::Argument } else { Init::Braces };
        Call { object: None, explicit: &[], args, how }
    }
}

enum Fit {
    Fits(Rank),
    Unknown,
    Bad { at: u32, problem: Problem, operands: [Value; 2] },
}

impl Fit {
    fn bad(at: u32, problem: Problem, operand: Value) -> Fit {
        Fit::Bad { at, problem, operands: [operand, Value::UNKNOWN] }
    }

    fn other(at: u32, kind: &'static Kind, ty: QTy) -> Fit {
        let parts = Parts { types: [Some(ty), None], ..Parts::default() };
        Fit::bad(at, Problem::Other { kind, parts }, Value::UNKNOWN)
    }
}

fn wanting(to: QTy) -> Use {
    Use { wanted: Some(to), ..Use::default() }
}

impl Typer {
    /// `std::pair<int32, int32> t(object->field, 1);` compiles.
    fn skip_arrows(&mut self, to: QTy, args: &[ExprId], direct: bool) {
        if !matches!(self.types.kind(to.id), TyKind::Class(Owner::Library(_), _)) || self.is_of(to, "std::array") {
            return;
        }
        let any = direct || self.is_of(to, "std::pair") || self.is_of(to, "std::optional");
        let first = self.is_of(to, "std::vector") && args.len() < 3 && direct
            || self.is_of(to, "std::string") && args.len() == 2;
        let every = direct
            && ["vec2", "vec3", "color", "std::deque", "std::list", "std::wstring"]
                .iter()
                .any(|name| self.is_of(to, name))
            || self.is_of(to, "std::string") && args.len() == 2;
        if every {
            return;
        }
        for &arg in args.iter().skip(usize::from(first)) {
            if matches!(self.program.expr_kind(arg), ExprKind::Member { arrow, .. } if arrow || any) {
                self.value(arg, Use { library_argument: true, ..Use::default() });
            }
        }
    }

    fn bound_to_references(&mut self, to: QTy, args: &[ExprId]) -> Vec<ExprId> {
        if self.types.referred(to).1.is_some() {
            return args.to_vec();
        }
        if !matches!(self.types.kind(to.id), TyKind::Class(..)) {
            return Vec::new();
        }
        let set = self.constructors(to.without_const());
        let is_reference = |k: usize| {
            let mut bound = false;
            for one in set.list.iter() {
                let signature = self.types.signature(one.signature);
                let Some(&param) = signature.params.get(k) else { continue };
                let fits = args.len() >= signature.required.into() && args.len() <= signature.params.len();
                if one.library.is_some() && fits && self.number_of(param).is_some() {
                    return false;
                }
                bound |= self.types.referred(param).1.is_some();
            }
            bound
        };
        args.iter().enumerate().filter(|&(k, _)| is_reference(k)).map(|(_, &arg)| arg).collect()
    }

    pub(super) fn refuse_erasure(&mut self, to: QTy, expr: ExprId) -> bool {
        let (ty, binding) = self.types.referred(to);
        if !self.is_of(ty, "std::any")
            || binding.is_some() && !(binding == Some(Binding::Lvalue) && ty.constant)
            || self.asked != 0
            || self.instances.querying
            || self.context.behind_return
            || !self.checked_call(expr)
        {
            return false;
        }
        let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return false };
        let [part] = self.program.path(path) else { return false };
        let Some(value) = self.values[expr.0 as usize] else { return false };
        let TyKind::Enum(Owner::Script(owner)) = self.types.kind(value.ty.id) else { return false };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let item = self.program.decl(id);
        let decl = self.program.decl(owner);
        if item.kind != DeclKind::Enumerator
            || item.name != part.name
            || item.at >= part.at
            || self.program.scope_of(item.scope).owner != Some(owner)
            || decl.kind != DeclKind::Enum
            || decl.flags.has(Flags::SCOPED)
            || self.program.scope_of(decl.scope).kind != ScopeKind::File
        {
            return false;
        }
        let parts = Parts { names: [item.name; 2], ..Parts::default() };
        self.report(self.start(expr), Problem::Other { kind: &ERASED_ENUMERATOR, parts }, &[value])
    }

    pub fn initialise(&mut self, to: QTy, args: &[ExprId], how: Init, at: u32) -> bool {
        self.skip_arrows(to, args, how == Init::Direct);
        let count = self.reports.len();
        let fit = self.init_fit(to, args, how, at);
        for &arg in args {
            self.visit(arg);
        }
        if self.reports.len() > count && matches!(how, Init::Direct | Init::Braces) {
            let bound = self.bound_to_references(to, args);
            let by_script =
                matches!(self.types.kind(to.id), TyKind::Class(Owner::Script(_), _) | TyKind::Reference(..));
            self.drop_private_reads(count, &bound, by_script);
            for &arg in bound.iter().filter(|_| by_script) {
                self.drop_arrows_in(count, arg);
            }
        }
        if let (Init::Direct, &[size, fill]) = (how, args) {
            if self.unread_indexes.contains_key(&fill)
                && self.is_of(to, "std::string")
                && matches!(self.program.expr_kind(size), ExprKind::Literal(Literal::Number(Number::Int32, _)))
                && self.values[fill.0 as usize].is_some_and(|v| v.ty == QTy::INT32)
                && self.read_array_index(fill)
            {
                return false;
            }
        }
        if matches!(how, Init::Copy | Init::Direct)
            && self.reports.len() == count
            && matches!(args, &[one] if self.refuse_erasure(to, one))
        {
            return false;
        }
        if matches!(how, Init::Direct | Init::Braces) && !args.is_empty() && matches!(fit, Fit::Fits(_)) {
            self.need_constructor(to, args, how);
        }
        if let (Init::Copy, &[one], Fit::Fits(_)) = (how, args, &fit) {
            self.need_conversion(to, one);
            if matches!(fit, Fit::Fits(Rank::User)) && self.is_script_class(to) {
                let value = self.value(one, Use::default());
                self.implicit_defaults(to, &value, at);
            }
        }
        let checked = matches!(&fit, Fit::Bad { at, problem, .. }
            if self.checked_body(*at).is_some() && self.checked_init(to, args, how, *at, *problem));
        self.settle_body(fit, checked)
    }

    fn checked_init(&self, to: QTy, args: &[ExprId], how: Init, site: u32, problem: Problem) -> bool {
        if self.is_open(to) {
            return false;
        }
        if let [arg] = *args {
            if let (Init::Return, Problem::Convert { how: Init::Return, from, .. }) = (how, problem) {
                if matches!(self.types.kind(from.id), TyKind::Functions(_)) && self.number_of(to).is_some() {
                    return self.start(arg) == site
                        && self.direct_field_value(arg)
                        && matches!(self.program.expr_kind(arg), ExprKind::Name { path, .. }
                            if !path.global && matches!(self.program.path(path), [part] if part.args.is_none()))
                        && self.single_function(arg).is_some();
                }
            }
            if let Problem::NoOverload { callee: Callee::Type(made), given: 2, .. } = problem {
                return how == Init::Copy && made == to && self.start(arg) == site && self.mixed_field_list(to, arg);
            }
            if how == Init::Copy
                && self.is_unique(to)
                && matches!(problem, Problem::Other { kind, .. } if kind == &NO_COPY)
            {
                return self.start(arg) == site
                    && matches!(self.program.expr_kind(arg), ExprKind::Name { .. })
                    && self.is_local(arg);
            }
            if self.start(arg) == site && matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Text { .. }))
            {
                return match (how, self.types.kind(to.id), problem) {
                    (Init::Return, TyKind::Number(_), Problem::Convert { how: Init::Return, .. }) => true,
                    (Init::Copy, TyKind::Array(_, Some(_)), Problem::Other { kind, .. }) => kind == &LONG_TEXT,
                    _ => false,
                };
            }
        }
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return false };
        if !self.program.bases_of(class).is_empty() || !self.program.decl(class).templates.is_empty() {
            return false;
        }
        if self.context.lambda.is_none()
            && matches!(problem, Problem::Other { kind, .. } if kind == &MIXED || kind == &EXPLICIT)
        {
            let owner = self.program.decl(class);
            if owner.arguments.is_some() || owner.flags.has(Flags::INCOMPLETE) || owner.flags.has(Flags::UNION) {
                return false;
            }
            if matches!(problem, Problem::Other { kind, .. } if kind == &MIXED) {
                return how == Init::Braces
                    && args.iter().any(|&item| self.start(item) == site)
                    && args.iter().any(|&item| self.is_designated(item))
                    && args.iter().any(|&item| !self.is_designated(item));
            }
            let (Init::Copy, &[arg]) = (how, args) else { return false };
            let ExprKind::Braces { items, designated: false } = self.program.expr_kind(arg) else { return false };
            return self.start(arg) == site
                && items.len() == 1
                && self.program.list(items).all(|item| {
                    matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(_, Some(_))))
                });
        }
        let at_site = |item| self.start(item) == site && self.is_designated(item);
        let direct = match (how, args) {
            (Init::Braces, _) => args.iter().copied().any(at_site),
            (Init::Copy, &[arg]) => matches!(self.program.expr_kind(arg), ExprKind::Braces { items, .. }
                if self.program.list(items).any(at_site)),
            _ => false,
        };
        direct && matches!(problem, Problem::NoField { .. } | Problem::FieldOrder { .. })
    }

    fn mixed_field_list(&self, to: QTy, arg: ExprId) -> bool {
        let TyKind::Class(Owner::Library(_), types) = self.types.kind(to.id) else { return false };
        let [element] = self.types.args(types)[..] else { return false };
        if !self.is_of(to, "std::vector") || self.number_of(element).is_none() || !self.direct_field_value(arg) {
            return false;
        }
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(arg) else { return false };
        let [a, b] = self.program.lists[items.start as usize..items.end as usize] else { return false };
        let [Some(first), Some(second)] = [self.values[a as usize], self.values[b as usize]] else { return false };
        first.shape == Shape::Literal && self.number_of(first.ty).is_some() && self.is_of(second.ty, "std::string")
    }

    fn need_constructor(&mut self, to: QTy, args: &[ExprId], how: Init) {
        let TyKind::Class(Owner::Script(_), _) = self.types.kind(to.id) else { return };
        if args.iter().any(|&arg| matches!(self.program.expr_kind(arg), ExprKind::Braces { .. } | ExprKind::Expand(_)))
        {
            return;
        }
        let set = self.constructors(to);
        if set.list.is_empty() {
            return;
        }
        let values: Vec<Value> = args.iter().map(|&arg| self.value(arg, Use::default())).collect();
        let object = Value::temporary(to, Shape::Computed);
        let call = Call::constructor(&values, how);
        if let Choice::One { candidate, .. } = self.choose(&set, call) {
            if let (Init::Braces, Some(&first)) = (how, args.first()) {
                self.note_member_defaults(&set, call.args, self.start(first));
            }
            self.need_instance(&set, &candidate, Call { object: Some(&object), ..call });
        }
    }

    /// `A a(text);` and `new A(text)` for a class without constructors, whose first field is a number.
    pub(super) fn refuses_member(&mut self, to: QTy, args: &[ExprId], as_value: bool) -> bool {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return false };
        let listed =
            |&arg: &ExprId| matches!(self.program.expr_kind(arg), ExprKind::Braces { .. } | ExprKind::Expand(_));
        if args.is_empty()
            || as_value && args.len() > 1
            || args.iter().any(listed)
            || self.is_open(to)
            || !self.program.bases_of(class).is_empty()
        {
            return false;
        }
        let Answer::Yes(members) = self.aggregate(to) else { return false };
        if args.len() > members.len() || members.iter().take(args.len()).any(|&member| self.number_of(member).is_none())
        {
            return false;
        }
        for (&arg, member) in args.iter().zip(members) {
            let value = self.value(arg, Use::default());
            let refused = match self.types.kind(value.ty.id) {
                TyKind::Class(Owner::Script(_), _) => value.ty.id != to.id && self.has_no_conversions(value.ty),
                TyKind::Class(Owner::Library(_), _) => self.is_of(value.ty, "std::string"),
                TyKind::Pointer(_) => member.id != QTy::BOOL.id && !as_value,
                TyKind::Null => member.id != QTy::BOOL.id,
                TyKind::Array(..) => member.id != QTy::BOOL.id && value.shape == Shape::Literal,
                _ => false,
            };
            if refused && !matches!(self.relation(value.ty, to), Answer::Yes(_)) {
                let problem = Problem::Convert { how: Init::Copy, from: value.ty, to: member };
                self.report(self.start(arg), problem, &[value]);
                return true;
            }
        }
        false
    }

    /// `int32 k = s;` through a conversion function of a class template
    fn need_conversion(&mut self, to: QTy, value: ExprId) {
        let value = self.value(value, Use::default());
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(value.ty.id) else { return };
        if self.program.decl(class).templates.is_empty() || self.number_of(to).is_none() {
            return;
        }
        let set = self.conversions(value.ty);
        if let [one] = set.list[..] {
            let call = Call { object: Some(&value), explicit: &[], args: &[], how: Init::Argument };
            self.need_instance(&set, &one, call);
        }
    }

    /// `V v{V()};` as a variable; `V{V()}`, `new V{V()}` and a field compile.
    pub(super) fn refuses_copy_in_braces(&mut self, to: QTy, item: ExprId, at: u32) -> bool {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return false };
        let is_virtual = matches!(self.is_virtual(to), Answer::Yes(true));
        let implemented = !is_virtual && self.in_plain_function() && self.implements_interface(to);
        let hidden = self.program.bases_of(class).is_empty() && self.has_hidden_field(class);
        let outside = self.context.function.is_none() && self.context.lambda.is_none();
        if outside || !(is_virtual || hidden || implemented) || !self.constructors(to).list.is_empty() {
            return false;
        }
        let value = self.value(item, wanting(to));
        if implemented && (value.place != Place::Temporary || value.ty.id != to.id) {
            return false;
        }
        if hidden && !is_virtual && (value.place != Place::Object || value.ty.id != to.id) {
            return false;
        }
        let class = matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Script(_), _));
        let asked = value.place != Place::Object || self.fields(to).is_some_and(|fields| !fields.is_empty());
        let refused =
            class && asked && !self.is_open(value.ty) && matches!(self.relation(value.ty, to), Answer::Yes(_));
        if refused {
            let fit = self.no_constructor(to, 1, at);
            self.settle(fit);
        }
        refused
    }

    fn implements_interface(&mut self, to: QTy) -> bool {
        let Some((class, args)) = self.class_of(to) else { return false };
        if !args.is_empty() || self.program.bases_of(class).is_empty() || !self.constructors(to).complete {
            return false;
        }
        let Answer::Yes(bases) = self.bases(to) else { return false };
        let [(base, Access::Public, false)] = bases[..] else { return false };
        let Some((id, _)) = self.class_of(base) else { return false };
        let decl = self.program.decl(id);
        decl.flags.has(Flags::INTERFACE)
            && decl.inner.is_some_and(|scope| {
                self.program.scope_of(scope).decls().any(|id| self.program.decl(id).kind == DeclKind::Function)
            })
    }

    fn settle(&mut self, fit: Fit) -> bool {
        self.settle_body(fit, false)
    }

    fn settle_body(&mut self, fit: Fit, checked: bool) -> bool {
        if let Fit::Bad { at, problem, operands } = fit {
            self.report_body(at, problem, &operands, checked);
            return false;
        }
        true
    }

    pub fn braces_fit(&mut self, to: QTy, braces: ExprId, how: Init) -> Answer<Rank> {
        let unread = std::mem::take(&mut self.unread_indexes);
        let fit = self.one(to, braces, how);
        self.unread_indexes.extend(unread);
        match fit {
            Fit::Fits(rank) => Answer::Yes(rank),
            Fit::Bad { problem, operands, .. } if !quirks::silent(self, &problem, &operands) => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn visit(&mut self, expr: ExprId) {
        if self.values[expr.0 as usize].is_some() {
            return;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Braces { items, .. } => self.visit_all(items),
            ExprKind::Designated { value, .. } | ExprKind::Expand(value) => self.visit(value),
            _ => {
                self.value(expr, Use::default());
            }
        }
    }

    fn visit_all(&mut self, list: List) {
        for k in list.start..list.end {
            self.visit(ExprId(self.program.lists[k as usize]));
        }
    }

    fn init_fit(&mut self, to: QTy, args: &[ExprId], how: Init, at: u32) -> Fit {
        let listed = matches!(args, &[one] if matches!(self.program.expr_kind(one), ExprKind::Braces { .. }));
        let (target, binding) = self.types.referred(to);
        if how == Init::Direct && listed && self.is_script_class(target)
            || how == Init::Braces && binding.is_some() && matches!(self.types.kind(target.id), TyKind::Array(..))
        {
            return Fit::Unknown;
        }
        match (how, args) {
            (Init::Direct, _) => self.direct(to, args, at),
            (Init::Braces, &[one]) if self.number_of(to).is_some() && self.in_plain_function() => {
                let fit = self.list(to, args, how, at);
                if matches!(fit, Fit::Unknown) {
                    let value = self.value(one, wanting(to));
                    if let Some(from) = self.narrowed_integer(&value, to) {
                        return Fit::bad(self.start(one), Problem::Narrowing { from, to }, value);
                    }
                }
                fit
            }
            (Init::Braces, _) => self.list(to, args, how, at),
            (_, &[one]) => self.one(to, one, how),
            _ => Fit::Unknown,
        }
    }

    fn is_owner(&self, ty: QTy) -> bool {
        self.is_of(ty, "std::unique_ptr") || self.is_of(ty, "std::shared_ptr")
    }

    fn one(&mut self, to: QTy, expr: ExprId, how: Init) -> Fit {
        let at = self.start(expr);
        match self.program.expr_kind(expr) {
            ExprKind::Braces { items, .. } => {
                let items: Vec<ExprId> = self.program.list(items).collect();
                return self.list(to, &items, how, at);
            }
            ExprKind::Designated { .. } | ExprKind::Expand(_) => return Fit::Unknown,
            ExprKind::New { .. } if how == Init::Copy && self.is_owner(to) => return Fit::Unknown,
            _ => {}
        }
        let outside = self.context.function.is_none() && self.context.lambda.is_none();
        if matches!(self.types.kind(to.id), TyKind::Enum(_)) && (how == Init::Element || how == Init::Copy && outside) {
            return if how == Init::Copy && self.context.class.is_some() {
                self.enum_field(to, expr, false, false)
            } else {
                Fit::Unknown
            };
        }
        if let (Init::Copy, TyKind::Array(of, Some(size))) = (how, self.types.kind(to.id)) {
            if let ExprKind::Literal(Literal::Text { wide: false, length }) = self.program.expr_kind(expr) {
                let needed = u64::from(length) + 1;
                if self.types.kind(of.id) == TyKind::Number(Number::Char) && needed > size {
                    let parts = Parts { numbers: [needed as i64, size as i64], ..Parts::default() };
                    return Fit::bad(at, Problem::Other { kind: &LONG_TEXT, parts }, Value::UNKNOWN);
                }
            }
        }
        if let (ExprKind::Conditional { yes, .. }, TyKind::Number(Number::Int32 | Number::Int64)) =
            (self.program.expr_kind(expr), self.types.kind(to.id))
        {
            if matches!(how, Init::Copy | Init::Return) && self.is_null(yes) {
                let null = Value::temporary(TyId::NULL.plain(), Shape::Literal);
                return Fit::bad(at, Problem::Convert { how, from: null.ty, to }, null);
            }
        }
        let before = self.reports.len();
        let value = self.value(expr, wanting(to));
        // `list` has lost the reference of `const int32& r{a[1.5]};`.
        if how != Init::Braces && self.refuse_index_for(to, expr) {
            return Fit::Unknown;
        }
        // `int32 k = K::a;` compiles for a field, but not for a variable.
        let is_field = outside && self.context.class.is_some();
        if how == Init::Copy && is_field && self.is_unchecked_field(value.ty, to) {
            return Fit::Unknown;
        }
        if how == Init::Return && self.is_open(value.ty) && self.reports.len() == before {
            if let Some(source) = self.return_source(expr, to) {
                return self.value_fits(to, &Value::temporary(source, Shape::Computed), how, at);
            }
        }
        let fit = self.value_fits(to, &value, how, at);
        if matches!(fit, Fit::Unknown) && self.reports.len() == before && self.refuses_source(to, &value, how) {
            return Fit::bad(at, Problem::Convert { how, from: value.ty, to }, value);
        }
        if let (Fit::Unknown, TyKind::Pointer(of), Init::Copy | Init::Assign) = (&fit, self.types.kind(to.id), how) {
            let local = !outside && self.context.arguments.is_none() && self.reports.len() == before;
            if local && self.number_of(of).is_some() {
                if let Some(from) = self.raw_pointer_source(expr, value, how) {
                    return Fit::bad(at, Problem::Convert { how, from: from.ty, to }, from);
                }
            }
        }
        fit
    }

    fn return_source(&mut self, expr: ExprId, to: QTy) -> Option<QTy> {
        if self.context.lambda.is_some() || self.context.class.is_some() || !self.checks_index_use() {
            return None;
        }
        let p = &self.program;
        if let ExprKind::Requires { .. } = p.expr_kind(expr) {
            self.context.arguments?;
            let (params, item) = p.single_requirement(expr)?;
            let call = matches!(p.expr_kind(item), ExprKind::Call { .. });
            let TyKind::Class(Owner::Library(_), args) = self.types.kind(to.id) else { return None };
            let pair = self.is_of(to, "std::pair")
                && self.types.args(args).len() == 2
                && self.types.args(args).iter().all(|&ty| self.number_of(ty).is_some());
            return (params.is_empty() && call && (pair || self.is_of(to, "vec2"))).then_some(QTy::BOOL);
        }
        let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
        let ExprKind::Lambda(function) = p.expr_kind(callee) else { return None };
        let decl = p.decl(function);
        if !self.plain_operator_body()
            || args.len() != 1
            || decl.params.len() != 1
            || !decl.inits.is_empty()
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::VARIADIC)
            || p.node(decl.ty?) != TypeNode::Auto
        {
            return None;
        }
        let StmtKind::Block(body) = p.stmt_kind(decl.body?) else { return None };
        let StmtKind::Return(Some(name)) = p.stmt_kind(p.list(body).next()?) else { return None };
        let Found::Decl(param) = p.found(name, &self.library) else { return None };
        if body.len() != 1 || p.list(decl.params).next() != Some(param) {
            return None;
        }
        match p.node(p.decl(param).ty?) {
            TypeNode::Auto => {}
            TypeNode::Reference(inner, Binding::Rvalue) if p.node(inner) == TypeNode::Auto => {}
            _ => return None,
        }
        let arg: ExprId = p.list(args).next()?;
        let given = self.values[arg.0 as usize]?;
        match p.expr_kind(arg) {
            ExprKind::Literal(Literal::Text { wide: false, .. }) if self.number_of(to).is_some() => {
                Some(self.decayed_type(given.ty))
            }
            _ if self.is_of(to, "std::string")
                && self.number_of(given.ty).is_some()
                && self.integer_calculation(given, Init::Return) =>
            {
                Some(given.ty.without_const())
            }
            _ => None,
        }
    }

    fn refuses_source(&self, to: QTy, value: &Value, how: Init) -> bool {
        let Some(expr) = value.expr else { return false };
        match (how, self.program.expr_kind(expr), self.types.kind(to.id)) {
            (Init::Return, ExprKind::Literal(Literal::Text { wide: false, .. }), TyKind::Pointer(of)) => {
                of.constant && self.number_of(of) == Some(Number::Int8) && self.plain_operator_body()
            }
            (Init::Copy, ExprKind::New { size: None, .. }, TyKind::Class(..)) => {
                self.is_of(to, "std::string")
                    && matches!(self.types.kind(value.ty.id), TyKind::Pointer(of) if of.id == to.id)
                    && self.plain_operator_body()
            }
            _ => false,
        }
    }

    pub(super) fn refuses_parameter_copy(&mut self, to: QTy, value: &Value) -> bool {
        let Some(expr) = value.expr else { return false };
        match self.types.kind(to.id) {
            TyKind::Pointer(of) if self.number_of(of).is_some() && self.number_of(value.ty).is_some() => {
                matches!(value.shape, Shape::Name | Shape::Cast)
                    && self.raw_pointer_source(expr, *value, Init::Argument).is_some()
            }
            TyKind::Class(_, args) if self.is_of(to, "std::optional") && value.shape == Shape::Name => {
                let [held] = self.types.args(args)[..] else { return false };
                self.number_of(held).is_some_and(|n| n != Number::Bool)
                    && value.place == Place::Object
                    && self.is_local(expr)
                    && match self.types.kind(value.ty.id) {
                        TyKind::Class(Owner::Script(id), _) => {
                            self.program.decl(id).templates.is_empty() && self.has_no_bases_or_conversions(value.ty)
                        }
                        TyKind::Class(Owner::Library(_), _) => true,
                        _ => false,
                    }
                    && self.refuses_value(to, value, Init::Copy)
            }
            _ => false,
        }
    }

    fn raw_pointer_source(&mut self, expr: ExprId, value: Value, how: Init) -> Option<Value> {
        let written = self.program.expr_kind(expr);
        if let ExprKind::Conditional { yes, no, .. } = written {
            if how != Init::Copy || !self.is_open(value.ty) {
                return None;
            }
            let [a, b] = [yes, no].map(|arm| self.value(arm, Use::default()));
            let address = |v: Value| match self.types.kind(v.ty.id) {
                TyKind::Pointer(of) => self.number_of(of).is_some(),
                TyKind::Null => true,
                _ => false,
            };
            let arm = if address(b) {
                a
            } else if address(a) {
                b
            } else {
                return None;
            };
            return match self.types.kind(arm.ty.id) {
                TyKind::Enum(owner) if arm.shape == Shape::Name && self.is_scoped(owner) == Some(false) => Some(arm),
                TyKind::Number(number) if !number.is_float() && number.bits() >= 32 => {
                    (arm.shape == Shape::Name || self.integer_calculation(arm, how)).then_some(arm)
                }
                _ => None,
            };
        }
        if let ExprKind::Name { path, .. } = written {
            let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
            let decl = self.program.decl(id);
            if decl.kind == DeclKind::Property && how == Init::Assign && self.program.path(path).len() == 1 {
                let ty = self.declared(id);
                return self.number_of(ty).map(|_| Value { ty, ..value });
            }
            let captured = decl.kind == DeclKind::Parameter && self.context.lambda.is_some() && value.ty.constant;
            if captured && how == Init::Assign && self.number_of(value.ty).is_some() && !self.declared(id).constant {
                return Some(value);
            }
        }
        let number = self.number_of(value.ty)?;
        if number.is_float() || number.bits() < 32 {
            return None;
        }
        let zero = matches!(value.shape, Shape::Name | Shape::Cast) && self.constant(expr) == Some(Constant::Int(0));
        (zero || how == Init::Assign && self.integer_calculation(value, how)).then_some(value)
    }

    fn integer_calculation(&mut self, value: Value, how: Init) -> bool {
        if value.place != Place::Temporary {
            return false;
        }
        let Some(expr) = value.expr else { return false };
        let integer = |typer: &mut Typer, expr| {
            let operand = typer.value(expr, Use::default());
            if !typer.number_of(operand.ty).is_some_and(|n| !n.is_float() && n != Number::Bool) {
                return false;
            }
            match typer.program.expr_kind(expr) {
                ExprKind::Name { .. } | ExprKind::Literal(_) => true,
                ExprKind::Call { .. } => operand.place == Place::Temporary,
                ExprKind::SizeOf => how == Init::Copy,
                _ => typer.integer_calculation(operand, how),
            }
        };
        match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus | Op::Tilde, value, .. } => integer(self, value),
            ExprKind::Binary { op: Op::Plus | Op::Minus | Op::ShiftLeft, left, right } => {
                integer(self, left) && integer(self, right)
            }
            ExprKind::Construct { args, braces: false, .. } if args.len() == 1 => {
                let one = self.program.list(args).next();
                one.is_some_and(|arg| integer(self, arg))
            }
            _ => false,
        }
    }

    fn is_unchecked_field(&self, from: QTy, to: QTy) -> bool {
        matches!(
            (self.types.kind(from.id), self.types.kind(to.id)),
            (TyKind::Enum(_), TyKind::Number(_)) | (TyKind::Null, TyKind::Number(Number::Bool))
        )
    }

    /// The same for `k(K::a)` in front of a constructor, and for a text from an object.
    fn takes_unchecked(&mut self, to: QTy, items: &[ExprId]) -> bool {
        let &[one] = items else { return false };
        if matches!(self.program.expr_kind(one), ExprKind::Braces { .. } | ExprKind::Expand(_)) {
            return false;
        }
        let is_class = matches!(self.types.kind(to.id), TyKind::Class(..));
        let value = self.value(one, if is_class { Use::default() } else { wanting(to) });
        self.is_unchecked_field(value.ty, to) || self.is_of(to, "std::string") && self.is_script_class(value.ty)
    }

    /// The compiler gives a field of an enum type any number, and an array element also a text or `nullptr`.
    fn enum_field(&mut self, to: QTy, expr: ExprId, braces: bool, in_array: bool) -> Fit {
        if matches!(self.program.expr_kind(expr), ExprKind::Braces { .. } | ExprKind::Expand(_)) {
            self.visit(expr);
            return Fit::Unknown;
        }
        let value = self.value(expr, wanting(to));
        let refused = match self.types.kind(value.ty.id) {
            TyKind::Number(_) if in_array => braces && self.is_fraction(&value),
            TyKind::Number(number) => braces && (number.is_float() || self.is_long(&value)),
            TyKind::Array(..) => !in_array && value.shape == Shape::Literal,
            TyKind::Null => !in_array,
            TyKind::Class(Owner::Script(_), _) => self.has_no_conversions(value.ty),
            _ => false,
        };
        if !refused {
            return Fit::Unknown;
        }
        Fit::bad(self.start(expr), Problem::Convert { how: Init::Argument, from: value.ty, to }, value)
    }

    fn is_long(&self, value: &Value) -> bool {
        let is_variable = value.shape == Shape::Name && !value.ty.constant;
        is_variable && self.types.kind(value.ty.id) == TyKind::Number(Number::Int64)
    }

    fn is_fraction(&mut self, value: &Value) -> bool {
        let whole = value.expr.and_then(|expr| self.constant(expr)).is_some_and(|known| match known {
            Constant::Float(number) => number.fract() == 0.0,
            _ => false,
        });
        !whole && self.number_of(value.ty).is_some_and(Number::is_float)
    }

    pub(super) fn has_no_conversions(&mut self, ty: QTy) -> bool {
        let conversions = self.conversions(ty);
        !self.is_open(ty) && conversions.complete && conversions.list.is_empty()
    }

    /// The values the compiler is known to refuse for `std::optional<T>`, `std::unique_ptr<T>` and the like.
    pub(super) fn refuses_value(&mut self, to: QTy, value: &Value, how: Init) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(to.id) else { return false };
        let element = self.types.args(args).first().copied();
        let own = matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Script(_), _));
        let object = own && self.has_no_conversions(value.ty);
        let text = value.shape == Shape::Literal && matches!(self.types.kind(value.ty.id), TyKind::Array(..));
        let number = self.number_of(value.ty).is_some();
        let assigned = how == Init::Assign;
        match self.library.type_name(k) {
            "std::variant" => {
                let held = self.types.args(args).to_vec();
                (object || text || number)
                    && matches!(how, Init::Copy | Init::Assign)
                    && !held.is_empty()
                    && held
                        .into_iter()
                        .all(|one| self.is_script_class(one) && self.convert(value, one, Init::Copy).is_no())
            }
            "std::optional" => {
                let Some(element) = element else { return false };
                let scoped = |typer: &Typer, ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Enum(owner) if typer.is_scoped(owner) == Some(true));
                let foreign = matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Library(k), _)
                if match self.library.type_name(k) {
                    "std::string" => matches!(how, Init::Direct | Init::Copy | Init::Assign),
                    "std::vector" if matches!(how, Init::Direct | Init::Copy) => true,
                    "std::vector" | "json_value" if matches!(how, Init::Copy | Init::Assign) => {
                        self.number_of(element) == Some(Number::Int64)
                            && value.shape == Shape::Name && value.expr.is_some_and(|expr| self.is_local(expr))
                    }
                    "std::pair" | "std::shared_ptr" => how == Init::Copy,
                    _ => false,
                });
                let pointer = matches!(self.types.kind(value.ty.id), TyKind::Pointer(to) if self.number_of(to).is_some_and(|to| !matches!(to, Number::Char | Number::Wchar)));
                let address = matches!(self.types.kind(value.ty.id), TyKind::Pointer(_));
                if self.number_of(element).is_some() {
                    foreign && !self.is_open(value.ty)
                        || (text || address) && element.id != QTy::BOOL.id
                        || object
                        || assigned && (value.ty.id == TyId::NULL || scoped(self, value.ty))
                } else if scoped(self, element) {
                    let other = matches!(self.types.kind(value.ty.id), TyKind::Enum(_)) && value.ty.id != element.id;
                    assigned && (other || number || text || object)
                } else {
                    !assigned
                        && self.is_of(element, "std::string")
                        && (number || (object || pointer) && how == Init::Copy)
                }
            }
            "std::unique_ptr" | "std::shared_ptr" => {
                let other = match self.types.kind(value.ty.id) {
                    TyKind::Class(owner, of)
                        if matches!(how, Init::Copy | Init::Assign) && owner == Owner::Library(k) =>
                    {
                        element.zip(self.types.args(of).first().copied())
                    }
                    _ => None,
                };
                let pointer = matches!(self.types.kind(value.ty.id), TyKind::Pointer(_));
                let plain =
                    matches!(self.types.kind(value.ty.id), TyKind::Enum(owner) if self.is_scoped(owner).is_some());
                assigned
                    && (text
                        || object
                        || pointer
                        || plain
                        || self.is_plain_library_value(value.ty)
                        || number && !self.is_zero_literal(value))
                    || other.is_some_and(|(to, from)| {
                        self.is_script_class(to) && self.is_script_class(from) && self.relation(from, to).is_no()
                    })
            }
            "std::array" => {
                let TyKind::Class(owner, of) = self.types.kind(value.ty.id) else { return false };
                how == Init::Copy
                    && owner == Owner::Library(k)
                    && !self.is_open(value.ty)
                    && !self.is_open(to)
                    && self.types.args(of).first() == element.as_ref()
                    && self.types.args(of).get(1) != self.types.args(args).get(1)
            }
            "std::map" => {
                let plain = matches!(self.types.kind(value.ty.id), TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Null);
                assigned && (number || text || object || plain || self.is_plain_library_value(value.ty))
            }
            "json_value" => assigned && object,
            _ => false,
        }
    }

    fn is_plain_library_value(&self, ty: QTy) -> bool {
        ["std::string", "std::string_view", "vec2", "vec3", "vec4", "color"].iter().any(|name| self.is_of(ty, name))
    }

    /// `(:i` in the library table stands for one integer in parentheses, `(:ii` for two.
    fn refuses_values(&mut self, to: QTy, values: &[Value]) -> bool {
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(to.id) else { return false };
        let mut form = String::from("(:");
        for value in values {
            match self.types.kind(value.ty.id) {
                TyKind::Class(Owner::Library(of), _) => form += self.library.type_name(of),
                TyKind::Class(Owner::Script(_), _) if !self.has_no_conversions(value.ty) => return false,
                _ => match self.operand_kind(value) {
                    Some(kind) => form += kind,
                    None => return false,
                },
            }
        }
        self.library.refuses(k, &form)
    }

    /// `int32&& r = left;` compiles in a method: the compiler takes the field `left` for the key of this name.
    fn may_be_host_constant(&self, expr: ExprId) -> bool {
        match self.program.expr_kind(expr) {
            ExprKind::Conditional { yes, no, .. } => self.may_be_host_constant(yes) && self.may_be_host_constant(no),
            ExprKind::Name { path, .. } if self.program.path(path).len() == 1 => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
                let decl = self.program.decl(id);
                decl.kind == DeclKind::Field
                    && self.library.is_known_somewhere(self.program.tokens.names.text(decl.name))
            }
            _ => false,
        }
    }

    fn value_fits(&mut self, to: QTy, value: &Value, how: Init, at: u32) -> Fit {
        if value.ty.id == QTy::VOID.id {
            let field =
                self.context.function.is_none() && self.context.lambda.is_none() && self.context.class.is_some();
            let target = self.types.referred(to).0;
            let class = self.is_script_class(target) || self.is_of(target, "std::optional");
            if how == Init::Element && !class || how == Init::Copy && field {
                return Fit::Unknown;
            }
            let problem = match how {
                Init::Return => Problem::Convert { how, from: value.ty, to },
                _ => Problem::VoidValue,
            };
            return Fit::bad(at, problem, *value);
        }
        let target = self.types.kind(to.id);
        if self.types.referred(to).1 == Some(Binding::Rvalue)
            && value.expr.is_some_and(|expr| self.may_be_host_constant(expr))
        {
            return Fit::Unknown;
        }
        let class = matches!(self.types.kind(value.ty.id), TyKind::Class(..));
        let is_moved = how == Init::Return
            && class
            && value.place == Place::Object
            && self.types.referred(to).1.is_none()
            && value.expr.is_some_and(|expr| self.is_local(expr));
        let value = &if is_moved { Value { place: Place::Moved, ..*value } } else { *value };
        let returned = how == Init::Return && self.context.lambda.is_some();
        if returned && class && matches!(target, TyKind::Delegate(_)) {
            return Fit::Unknown;
        }
        let element = value.shape == Shape::Index && self.number_of(value.ty).is_some();
        if how == Init::Copy && element && self.is_of(to, "std::vector") {
            return Fit::Unknown;
        }
        if how == Init::Copy && self.is_unique(to) && value.ty.id == to.id && value.place == Place::Object {
            return Fit::other(at, &NO_COPY, to);
        }
        let to_scoped = matches!(self.types.kind(to.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true));
        let wide = self.is_long(value) || self.number_of(value.ty).is_some_and(Number::is_float);
        if how == Init::Braces && to_scoped && wide {
            return Fit::bad(at, Problem::Narrowing { from: value.ty, to }, *value);
        }
        if matches!(how, Init::Copy | Init::Assign) && self.refuses_value(to, value, how) {
            return Fit::bad(at, Problem::Convert { how, from: value.ty, to }, *value);
        }
        match self.convert(value, to, how) {
            Answer::Unknown if matches!(how, Init::Braces | Init::Element) && self.changes_sign(value, to) => {
                Fit::bad(at, Problem::Narrowing { from: value.ty, to }, *value)
            }
            Answer::Unknown if matches!(how, Init::Braces | Init::Element) && self.narrows(value, to) => {
                Fit::bad(at, Problem::Narrowing { from: value.ty, to }, *value)
            }
            Answer::Yes(rank) => Fit::Fits(rank),
            Answer::No => Fit::bad(at, self.conversion_problem(value, to, how), *value),
            Answer::Unknown => Fit::Unknown,
        }
    }

    /// `std::vector<int32*> v = {1, "a"}` compiles, an array or a variable does not: here only objects are checked.
    fn is_unchecked_item(&mut self, element: QTy, item: ExprId) -> bool {
        let TyKind::Pointer(to) = self.types.kind(element.id) else { return false };
        let nested = matches!(self.program.expr_kind(item), ExprKind::Braces { .. });
        let object = !nested && {
            let value = self.value(item, wanting(element));
            matches!(self.types.kind(value.ty.id), TyKind::Class(..))
        };
        !object && !matches!(self.types.kind(to.id), TyKind::Function(_))
    }

    /// Whether the value cannot be a constant: `i64 + 1`, `-i64`, `(int64)i`, `words.size()`
    fn holds_variable(&self, expr: ExprId, depth: u32) -> bool {
        if depth > 6 {
            return false;
        }
        let inner = |expr| self.holds_variable(expr, depth + 1);
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
                let decl = self.program.decl(id);
                let constant = [Flags::CONST, Flags::CONSTEXPR].iter().any(|&flag| decl.flags.has(flag));
                let written = decl.ty.is_some_and(|node| matches!(self.program.node(node), TypeNode::Const(_)));
                matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter) && !constant && !written
            }
            ExprKind::Unary { op: Op::Minus | Op::Star | Op::Amp, value, .. } | ExprKind::Cast { value, .. } => {
                inner(value)
            }
            ExprKind::Binary { op: Op::Plus | Op::Minus, left, right } => inner(left) || inner(right),
            ExprKind::Conditional { yes, no, .. } => inner(yes) && inner(no),
            ExprKind::Member { base, .. } => inner(base),
            ExprKind::Call { callee, .. } => {
                matches!(self.program.expr_kind(callee), ExprKind::Member { .. }) && inner(callee)
            }
            _ => false,
        }
    }

    /// `uint64 r{i64};` with a variable
    fn changes_sign(&self, value: &Value, to: QTy) -> bool {
        let (TyKind::Number(own), TyKind::Number(wanted)) = (self.types.kind(value.ty.id), self.types.kind(to.id))
        else {
            return false;
        };
        let changes = matches!(
            (own, wanted),
            (Number::Int64 | Number::Int32, Number::Uint64)
                | (Number::Int32, Number::Uint32 | Number::Float64)
                | (Number::Uint32, Number::Int32)
                | (Number::Uint64, Number::Int64)
                | (Number::Uint8, Number::Int8 | Number::Char)
        );
        changes && !value.ty.constant && value.expr.is_some_and(|expr| self.holds_variable(expr, 0))
    }

    pub(super) fn narrows_float_list(&mut self, list: &Value, vector: bool) -> bool {
        let Some(expr) = list.expr else { return false };
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return false };
        if !self.in_plain_function() || vector && items.len() != 2 {
            return false;
        }
        let to = QTy::number(Number::Float64);
        let items: Vec<ExprId> = self.program.list(items).collect();
        let mut narrowed = None;
        for item in items {
            let value = self.value(item, wanting(to));
            if self.number_of(value.ty).is_none() {
                return false;
            }
            if value.ty.id != QTy::INT32.id || narrowed.is_some() {
                continue;
            }
            let varies = match self.program.expr_kind(item) {
                ExprKind::Name { .. } if vector => self.is_local(item) && self.changes_sign(&value, to),
                ExprKind::Member { base, path, arrow: false } if !vector && value.shape == Shape::Field => {
                    let Found::Decl(id) = self.program.found(base, &self.library) else { continue };
                    let ty = self.declared(id);
                    let (record, binding) = self.types.referred(ty);
                    let decl = self.program.decl(id);
                    let &[part] = self.program.path(path) else { continue };
                    let Some((class, args)) = self.class_of(record) else { continue };
                    let Some(inner) = self.program.decl(class).inner else { continue };
                    let scope = self.program.scope_of(inner);
                    let Some(field) = scope.named(part.name).next() else { continue };
                    let member = self.program.decl(field);
                    decl.kind == DeclKind::Variable
                        && decl.init == Written::None
                        && self.is_local(base)
                        && binding == Some(Binding::Lvalue)
                        && record.constant
                        && args.is_empty()
                        && !scope.unsure
                        && scope.named(part.name).nth(1).is_none()
                        && member.kind == DeclKind::Field
                        && member.access == Access::Public
                        && !member.flags.has(Flags::STATIC)
                        && self.declared(field) == QTy::INT32
                }
                _ => false,
            };
            if varies {
                narrowed = Some((self.start(item), value));
            }
        }
        narrowed.is_some_and(|(at, value)| self.report(at, Problem::Narrowing { from: QTy::INT32, to }, &[value]))
    }

    fn narrows(&mut self, value: &Value, to: QTy) -> bool {
        let (TyKind::Number(own), TyKind::Number(to)) = (self.types.kind(value.ty.id), self.types.kind(to.id)) else {
            return false;
        };
        match (to, value.shape) {
            (Number::Bool, Shape::Literal) => {
                let known = value.expr.and_then(|expr| self.constant(expr));
                matches!(known, Some(Constant::Int(value)) if !(0..=1).contains(&value))
            }
            (Number::Bool, Shape::Name) => !value.ty.constant && own != Number::Bool,
            (Number::Float32, Shape::Name) => !value.ty.constant && !own.is_float() && own.bits() >= 32,
            _ => false,
        }
    }

    fn is_unique(&self, ty: QTy) -> bool {
        self.is_of(ty, "std::unique_ptr")
    }

    pub(super) fn lacks_arguments(&self, ty: QTy) -> bool {
        let TyKind::Class(owner, args) = self.types.kind(ty.id) else { return false };
        let given = self.types.args(args).len();
        match owner {
            Owner::Library(k) => given < self.library.parameter_count(k).0,
            Owner::Script(class) => given == 0 && !self.program.decl(class).templates.is_empty(),
        }
    }

    pub(super) fn in_plain_function(&self) -> bool {
        self.context.live == Live::Always
            && self.context.arguments.is_none()
            && self.context.lambda.is_none()
            && self.context.class.is_none()
            && self.context.function.is_some_and(|id| {
                let decl = self.program.decl(id);
                self.program.scope_of(decl.scope).kind == ScopeKind::File
                    && decl.templates.is_empty()
                    && !decl.flags.has(Flags::SPECIALIZED)
            })
    }

    pub(super) fn owned_class(&self, ty: QTy) -> Option<QTy> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(ty.id) else { return None };
        let &[of] = &self.types.args(args)[..] else { return None };
        let (id, parts) = self.class_of(of)?;
        let decl = self.program.decl(id);
        (!ty.constant
            && !of.constant
            && !self.is_open(ty)
            && matches!(self.library.type_name(k), "std::unique_ptr" | "std::shared_ptr" | "std::weak_ptr")
            && parts.is_empty()
            && decl.inner.is_some()
            && decl.arguments.is_none()
            && decl.templates.is_empty())
        .then_some(of)
    }

    pub(super) fn ambiguous_owner(&mut self, to: QTy, args: &[ExprId], at: u32) -> bool {
        let &[one] = args else { return false };
        if self.is_unique(to)
            && matches!(
                self.program.expr_kind(one),
                ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(0))))
            )
            && self.owned_class(to).is_some()
            && self.in_plain_function()
        {
            let problem = Problem::Ambiguous { callee: Callee::Type(to), member: Symbol::NONE };
            return self.report(at, problem, &[]);
        }
        false
    }

    pub(super) fn refuses_local_constructor(&mut self, to: QTy, args: &[ExprId], at: u32) -> bool {
        if self.ambiguous_owner(to, args, at) {
            return true;
        }
        if let (TyKind::Class(Owner::Script(class), _), &[one]) = (self.types.kind(to.id), args) {
            if !self.in_plain_function()
                || !self.program.bases_of(class).is_empty()
                || !self.program.decl(class).templates.is_empty()
                || self.program.decl(class).arguments.is_some()
                || self.is_open(to)
            {
                return false;
            }
            let integer = matches!(self.program.expr_kind(one),
                ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) if n > 0);
            if let ExprKind::Lambda(id) = self.program.expr_kind(one) {
                let Some((_, field)) = self.single_field(to) else { return false };
                if self.has_captures(id) || self.number_of(field).is_none() {
                    return false;
                }
                let value = self.value(one, Use::default());
                if !self.convert(&value, field, Init::Copy).is_no() {
                    return false;
                }
                let problem = Problem::Convert { how: Init::Direct, from: value.ty, to };
                return !self.settle(Fit::bad(self.start(one), problem, value));
            }
            if !integer && !matches!(self.program.expr_kind(one), ExprKind::Name { .. }) {
                return false;
            }
            let value = self.value(one, Use::default());
            if let Some(field) = self.unfit_record_field(to, &value, integer) {
                let problem = Problem::Convert { how: Init::Copy, from: value.ty, to: field };
                return !self.settle(Fit::bad(self.start(one), problem, value));
            }
            if !integer {
                return false;
            }
            let set = self.constructors(to);
            if !self.tied_constructors(&set, &value) {
                return false;
            }
            let problem = Problem::Ambiguous { callee: Callee::Type(to), member: Symbol::NONE };
            return !self.settle(Fit::bad(at, problem, value));
        }
        let TyKind::Class(Owner::Library(k), parts) = self.types.kind(to.id) else { return false };
        let wrong = match (self.library.type_name(k), args) {
            ("std::vector", &[count]) if self.in_plain_function() && self.checks_index_use() && !self.is_open(to) => {
                let &[of] = &self.types.args(parts)[..] else { return false };
                let number = self.program.expr_kind(count);
                if !matches!(number, ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) if n > 0)
                {
                    return false;
                }
                return self.private_default(of).is_some_and(|problem| self.report(at, problem, &[]));
            }
            ("std::vector", &[count, null]) if self.is_null(null) && !to.constant => {
                let &[of] = &self.types.args(parts)[..] else { return false };
                let TyKind::Class(_, args) = self.types.kind(of.id) else { return false };
                self.is_unique(of)
                    && (self.owned_class(of).is_some() || self.types.args(args)[..] == [QTy::INT32])
                    && matches!(self.program.expr_kind(count), ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) if n > 0)
            }
            ("std::string", &[count, text]) => {
                let number = self.program.expr_kind(count);
                matches!(number, ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(n)))) if n > 0)
                    && matches!(self.program.expr_kind(text), ExprKind::Literal(Literal::Text { wide: false, .. }))
            }
            ("std::optional", &[one]) => {
                let &[of] = &self.types.args(parts)[..] else { return false };
                let ExprKind::Name { path, .. } = self.program.expr_kind(one) else { return false };
                if self.program.path(path).len() != 2 || !self.is_of(of, "std::string") {
                    return false;
                }
                let Found::Decl(id) = self.program.found(one, &self.library) else { return false };
                let decl = self.program.decl(id);
                let owner = self.program.scope_of(decl.scope).owner;
                decl.kind == DeclKind::Enumerator
                    && owner.is_some_and(|id| self.is_scoped(Owner::Script(id)) == Some(true))
            }
            _ => false,
        };
        if !wrong || !self.in_plain_function() {
            return false;
        }
        let fit = self.no_constructor(to, args.len(), at);
        !self.settle(fit)
    }

    fn unfit_record_field(&mut self, to: QTy, value: &Value, integer: bool) -> Option<QTy> {
        let (_, field) = self.single_field(to)?;
        let text = self.is_of(field, "std::string");
        if integer {
            let pointer = matches!(self.types.kind(field.id), TyKind::Pointer(of) if self.number_of(of).is_some());
            return (text || pointer && self.convert(value, field, Init::Copy).is_no()).then_some(field);
        }
        if value.shape != Shape::Name || value.ty.constant || value.ty.id == to.id || self.is_open(value.ty) {
            return None;
        }
        let Found::Decl(id) = self.program.found(value.expr?, &self.library) else { return None };
        let decl = self.program.decl(id);
        if decl.kind != DeclKind::Variable || self.program.scope_of(decl.scope).kind != ScopeKind::File {
            return None;
        }
        let accepts_text = match self.types.kind(field.id) {
            TyKind::Pointer(QTy::INT32) => false,
            TyKind::Enum(owner) if self.is_scoped(owner) == Some(true) => false,
            _ if text => true,
            _ => return None,
        };
        let refused = !accepts_text && self.is_of(value.ty, "std::string")
            || self.is_script_class(value.ty) && self.has_no_bases_or_conversions(value.ty);
        refused.then_some(field)
    }

    fn single_field(&mut self, ty: QTy) -> Option<(DeclId, QTy)> {
        let (class, args) = self.class_of(ty)?;
        let decl = self.program.decl(class);
        if !args.is_empty() || !decl.templates.is_empty() || !self.program.bases_of(class).is_empty() {
            return None;
        }
        let scope = self.program.scope_of(decl.inner?);
        if scope.unsure || scope.decls().nth(1).is_some() {
            return None;
        }
        let &(field, of) = self.fields(ty)?.first()?;
        (self.program.decl(field).access == Access::Public).then_some((field, of))
    }

    pub(super) fn refuses_record_cast(&mut self, from: &Value, to: QTy) -> bool {
        if !self.is_script_class(to) || !self.in_plain_function() {
            return false;
        }
        let source = match self.types.kind(from.ty.id) {
            TyKind::Pointer(of) => from.shape == Shape::Name && of.id == to.id,
            TyKind::Array(..) => from.shape == Shape::Literal,
            TyKind::Class(Owner::Library(k), _) => {
                from.shape == Shape::Name
                    && matches!(self.library.type_name(k), "std::string" | "std::vector" | "json_value")
            }
            _ => false,
        };
        source && self.single_field(to).is_some_and(|(_, ty)| self.number_of(ty) == Some(Number::Int64))
    }

    pub(super) fn check_vector_size(&mut self, to: QTy, items: &[ExprId]) {
        if items.len() == 2 && self.in_plain_function() && self.checks_index_use() && !self.is_open(to) {
            if let Some(fit) = self.typeless_item(to, items) {
                if self.typeless_item(to, &items[1..]).is_some() {
                    self.settle(fit);
                }
            }
        }
        let &[item] = items else { return };
        if let Some(count) = self.explicit_vector_count(to, item, false) {
            let fit = self.one(count, item, Init::Braces);
            self.settle(fit);
        }
    }

    fn explicit_vector_count(&mut self, to: QTy, item: ExprId, copied: bool) -> Option<QTy> {
        if !matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(Number::Float64, _)))
            || !self.is_of(to, "std::vector")
            || self.is_open(to)
            || !self.in_plain_function()
        {
            return None;
        }
        let (element, _) = self.list_element(to)?;
        let value = self.value(item, wanting(element));
        let nested =
            self.is_of(element, "std::vector") && self.list_element(element).is_some_and(|(of, _)| of == QTy::INT32);
        let record = matches!(self.single_field(element), Some((_, QTy::INT32)));
        if !(record || copied && (nested || self.is_of(element, "std::string")))
            || !self.convert(&value, element, Init::Copy).is_no()
        {
            return None;
        }
        let set = self.constructors(to);
        set.list.iter().find_map(|one| match &self.types.signature(one.signature).params[..] {
            &[ty] if one.explicit && one.templates == 0 && self.number_of(ty) == Some(Number::Int64) => Some(ty),
            _ => None,
        })
    }

    pub(super) fn check_local_list(&mut self, to: QTy, expr: ExprId) {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return };
        if items.is_empty() || to.constant || !self.in_plain_function() || self.is_open(to) {
            return;
        }
        let at = self.start(expr);
        let items: Vec<ExprId> = self.program.list(items).collect();
        if items.len() == 1 && self.checks_index_use() {
            if let Some(fit) = self.typeless_item(to, &items) {
                self.settle(fit);
                return;
            }
        }
        let fit = match (self.types.kind(to.id), &items[..]) {
            (TyKind::Array(QTy::BOOL, Some(_)), &[one])
                if matches!(self.program.expr_kind(one), ExprKind::Literal(Literal::Text { wide: false, .. })) =>
            {
                self.one(QTy::BOOL, one, Init::Element)
            }
            (_, &[one]) if self.is_of(to, "std::map") => self.map_entry(to, one, false),
            (_, &[one]) if self.explicit_vector_count(to, one, true).is_some() => Fit::other(at, &EXPLICIT, to),
            _ if self.refuses_vector_list(to, &items, false)
                || self.is_script_class(to) && self.needs_inner_storage(to, &items) =>
            {
                self.no_constructor(to, items.len(), at)
            }
            _ => return,
        };
        self.settle(fit);
    }

    fn map_entry(&mut self, to: QTy, entry: ExprId, braced_only: bool) -> Fit {
        let (items, typed) = match self.program.expr_kind(entry) {
            ExprKind::Braces { items, designated: false } => (items, None),
            ExprKind::Construct { ty, args, braces: false } if !braced_only => (args, Some(ty)),
            _ => return Fit::Unknown,
        };
        let Some((pair, _)) = self.list_element(to) else { return Fit::Unknown };
        let TyKind::Class(_, parts) = self.types.kind(pair.id) else { return Fit::Unknown };
        if items.len() != 2 || !self.is_of(pair, "std::pair") || typed.is_some_and(|ty| self.resolve(ty) != pair) {
            return Fit::Unknown;
        }
        let parts = Rc::clone(self.types.args(parts));
        let &[key, mapped] = &parts[..] else { return Fit::Unknown };
        if braced_only && self.is_of(mapped, "std::map") && !self.is_open(mapped) {
            let value = ExprId(self.program.lists[items.start as usize + 1]);
            if self.listed_map_of_pointers(mapped, value) {
                return Fit::other(self.start(value), &MAP_OF_POINTERS, mapped);
            }
        }
        let integer =
            |item| matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(Number::Int32, _)));
        if key == QTy::INT32
            && self.is_of(mapped, "std::shared_ptr")
            && self.owned_class(mapped).is_some()
            && integer(ExprId(self.program.lists[items.start as usize]))
            && self.is_null(ExprId(self.program.lists[items.start as usize + 1]))
        {
            return self.no_constructor(pair, 2, self.start(entry));
        }
        if braced_only || typed.is_some() || !self.program.list(items).all(integer) {
            return Fit::Unknown;
        }
        for k in 0..2 {
            let ty = parts[k];
            if parts[1 - k] == QTy::INT32
                && matches!(self.types.kind(ty.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true))
            {
                let item = ExprId(self.program.lists[items.start as usize + k]);
                return self.enum_item(ty, item);
            }
        }
        Fit::Unknown
    }

    fn needs_inner_storage(&mut self, to: QTy, items: &[ExprId]) -> bool {
        let inner = |&expr| match self.program.expr_kind(expr) {
            ExprKind::Braces { items, designated: false } if items.len() > 1 => self.program.list(items).all(|item| {
                matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(Number::Int32, _)))
            }),
            _ => false,
        };
        if items.len() < 2 || !items.iter().all(inner) {
            return false;
        }
        let Some((of, false)) = self.list_element(to) else { return false };
        let TyKind::Class(_, parts) = self.types.kind(of.id) else { return false };
        if !self.is_of(of, "std::initializer_list") || self.types.args(parts)[..] != [QTy::INT64] {
            return false;
        }
        let set = self.constructors(to);
        let mut params = set.list.iter().map(|c| self.types.signature(c.signature)).filter(|s| !s.params.is_empty());
        set.complete
            && params
                .next()
                .is_some_and(|s| !s.variadic && s.params.len() == 1 && self.is_of(s.params[0], "std::initializer_list"))
            && params.next().is_none()
    }

    fn refuses_vector_list(&mut self, to: QTy, items: &[ExprId], temporary: bool) -> bool {
        let Some((&first, rest)) = items.split_first() else { return false };
        if rest.len() > 1 || !self.is_of(to, "std::vector") || !self.in_plain_function() || self.is_open(to) {
            return false;
        }
        let Some((of, _)) = self.list_element(to) else { return false };
        let Some(value) = self.values[first.0 as usize] else { return false };
        let TyKind::Class(Owner::Library(_), parts) = self.types.kind(value.ty.id) else { return false };
        if self.is_open(value.ty) || self.lacks_arguments(value.ty) {
            return false;
        }
        let numbers = self.types.args(parts).first().is_some_and(|&ty| self.number_of(ty).is_some());
        match (self.number_of(of), rest) {
            (Some(Number::Int32), &[other]) if !temporary && self.is_of(value.ty, "std::string") => {
                value.shape == Shape::Name
                    && self.values[other.0 as usize]
                        .is_some_and(|item| item.ty == value.ty && item.shape == Shape::Name)
            }
            (None, []) if self.is_of(of, "std::optional") && self.is_of(value.ty, "std::vector") => {
                matches!((temporary, value.shape), (true, Shape::Computed) | (false, Shape::Name))
                    && numbers
                    && self.refuses_value(of, &value, Init::Copy)
            }
            _ => false,
        }
    }

    fn direct(&mut self, to: QTy, args: &[ExprId], at: u32) -> Fit {
        if self.is_open(to) || self.lacks_arguments(to) {
            return Fit::Unknown;
        }
        if let &[first, last] = args {
            if self.in_plain_function() && !self.context.behind_return && self.pointer_map_range(to, first, last) {
                return Fit::other(at, &MAP_RANGE, to.without_const());
            }
        }
        if matches!(args, &[one] if self.listed_map_of_pointers(to, one)) {
            return Fit::other(at, &MAP_OF_POINTERS, to.without_const());
        }
        match self.types.kind(to.id) {
            TyKind::Class(..) => {
                let values: Vec<Value> = args.iter().map(|&arg| self.value(arg, Use::default())).collect();
                if self.has_pack(args) {
                    if let Some(actual) = self.expanded_arguments(&values, Use::default()) {
                        if let Some(problem) = self.unfit_arguments(to, &actual, true) {
                            return Fit::bad(at, problem, Value::UNKNOWN);
                        }
                        return Fit::Unknown;
                    }
                }
                if let &[one] = args {
                    let braces = matches!(self.program.expr_kind(one), ExprKind::Braces { .. });
                    if !braces && self.refuses_value(to, &values[0], Init::Direct) {
                        return self.no_constructor(to, 1, at);
                    }
                }
                if !args.is_empty() && self.refuses_values(to, &values) {
                    return self.no_constructor(to, args.len(), at);
                }
                if let Some(ty) = self.unmade_part(to).filter(|_| args.is_empty()) {
                    return Fit::bad(at, Problem::NoDefault { ty }, Value::UNKNOWN);
                }
                match self.aggregate(to) {
                    Answer::Yes(_) | Answer::Unknown if args.is_empty() => {
                        return match self.unmade_field(to).or_else(|| self.unmade_base(to)) {
                            Some(ty) => Fit::bad(at, Problem::NoDefault { ty }, Value::UNKNOWN),
                            None => Fit::Fits(Rank::User),
                        };
                    }
                    Answer::Yes(members) if self.is_overfull(&members, args) => {
                        return self.too_many(to, args, members.len());
                    }
                    Answer::Yes(members) => return self.base_first(to, &members, &values, at),
                    Answer::Unknown => return Fit::Unknown,
                    Answer::No => {}
                }
                self.construct(to, &values, Init::Direct, at)
            }
            TyKind::Array(..) => Fit::Unknown,
            _ => match args {
                [] => Fit::Fits(Rank::Exact),
                &[one] if matches!(self.program.expr_kind(one), ExprKind::Braces { .. }) => Fit::Unknown,
                &[one] => self.one(to, one, Init::Direct),
                more if matches!(self.types.kind(to.id), TyKind::Number(_) | TyKind::Pointer(_)) => {
                    self.too_many(to, more, 1)
                }
                _ => Fit::Unknown,
            },
        }
    }

    fn pointer_map_range(&mut self, to: QTy, first: ExprId, last: ExprId) -> bool {
        if !self.is_of(to, "std::map") {
            return false;
        }
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return false };
        let [_, value] = self.types.args(args)[..] else { return false };
        let TyKind::Pointer(of) = self.types.kind(value.id) else { return false };
        if !matches!(self.types.kind(of.id), TyKind::Number(_) | TyKind::Class(Owner::Script(_), _)) {
            return false;
        }
        let endpoint = |expr, name| {
            let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
            let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return None };
            let &[part] = self.program.path(path) else { return None };
            if !args.is_empty() || part.args.is_some() || self.program.tokens.names.text(part.name) != name {
                return None;
            }
            let ExprKind::Name { .. } = self.program.expr_kind(base) else { return None };
            let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
            Some(id)
        };
        let Some(id) = endpoint(first, "begin") else { return false };
        let source = self.program.decl(id);
        if endpoint(last, "end") != Some(id)
            || !matches!(source.kind, DeclKind::Parameter | DeclKind::Variable)
            || !matches!(self.program.scope_of(source.scope).kind, ScopeKind::Function | ScopeKind::Block)
        {
            return false;
        }
        let ty = self.declared(id);
        self.types.referred(ty).0 == to
    }

    fn base_first(&mut self, to: QTy, members: &[QTy], values: &[Value], at: u32) -> Fit {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return Fit::Unknown };
        let (Some(&base), Some(first)) = (members.first(), values.first()) else { return Fit::Unknown };
        let number = matches!(self.types.kind(first.ty.id), TyKind::Number(_));
        if self.program.bases_of(class).is_empty() || !number || !self.convert(first, base, Init::Copy).is_no() {
            return Fit::Unknown;
        }
        let at = first.expr.map_or(at, |expr| self.start(expr));
        Fit::bad(at, Problem::Convert { how: Init::Copy, from: first.ty, to: base }, *first)
    }

    fn too_many(&mut self, ty: QTy, items: &[ExprId], most: usize) -> Fit {
        let problem = Problem::TooMany { ty, given: items.len() as u16, most: most as u16 };
        Fit::bad(self.start(items[most]), problem, Value::UNKNOWN)
    }

    fn list(&mut self, to: QTy, items: &[ExprId], how: Init, at: u32) -> Fit {
        let (to, binding) = self.types.referred(to);
        let is_list = matches!(self.types.kind(to.id), TyKind::Class(Owner::Library(k), _)
            if self.library.type_name(k) == "std::initializer_list");
        if is_list || self.is_open(to) || self.lacks_arguments(to) || self.has_pack(items) {
            return Fit::Unknown;
        }
        let named = items.iter().filter(|&&item| self.is_designated(item)).count();
        if named > 0 && named < items.len() {
            let first = self.is_designated(items[0]);
            let odd = items.iter().find(|&&item| self.is_designated(item) != first);
            let at = odd.map_or(at, |&item| self.start(item));
            return Fit::bad(at, Problem::Other { kind: &MIXED, parts: Parts::default() }, Value::UNKNOWN);
        }
        if self.is_map_of_pointers(to, items) {
            return Fit::other(at, &MAP_OF_POINTERS, to.without_const());
        }
        match self.types.kind(to.id) {
            TyKind::Class(..) => self.class_list(to, items, named > 0, how, at),
            _ if named > 0 => Fit::Unknown,
            TyKind::Array(..) => self.whole_list(to, items),
            TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Null | TyKind::Delegate(_) => {
                match items {
                    [] => Fit::Fits(Rank::Exact),
                    &[one] if matches!(self.program.expr_kind(one), ExprKind::Braces { .. }) => {
                        let inside = self.context.function.is_some() || self.context.lambda.is_some();
                        match (how, self.types.kind(to.id)) {
                            (Init::Braces | Init::Copy, TyKind::Number(_)) if inside => {
                                Fit::other(self.start(one), &NESTED, to)
                            }
                            _ => Fit::Unknown,
                        }
                    }
                    &[one] if how == Init::Copy && matches!(self.types.kind(to.id), TyKind::Enum(_)) => {
                        self.one(to, one, Init::Copy)
                    }
                    &[one] => {
                        self.value(one, wanting(to));
                        if binding.is_none() && self.refuse_index_for(to, one) {
                            return Fit::Unknown;
                        }
                        self.one(to, one, Init::Braces)
                    }
                    more => match self.types.kind(to.id) {
                        TyKind::Number(_) | TyKind::Pointer(_) => self.too_many(to, more, 1),
                        TyKind::Enum(_) => self.too_many(to, more, 1),
                        _ => Fit::Unknown,
                    },
                }
            }
            _ => Fit::Unknown,
        }
    }

    /// The compiler builds each pair with a `const T*&` for its `const T&`, which binds nothing.
    fn is_map_of_pointers(&mut self, to: QTy, items: &[ExprId]) -> bool {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return false };
        let is_pointer = |ty: &QTy| matches!(self.types.kind(ty.id), TyKind::Pointer(of) if !matches!(self.types.kind(of.id), TyKind::Function(_)));
        // The default of a field is compiled only when an object is made.
        let is_default =
            self.context.class.is_some() && self.context.function.is_none() && self.context.lambda.is_none();
        !is_default
            && self.is_of(to, "std::map")
            && self.types.args(args).iter().take(2).any(is_pointer)
            && !items.is_empty()
            && items.iter().all(|&item| match self.program.expr_kind(item) {
                ExprKind::Braces { items, designated } => !designated && items.len() == 2,
                _ => {
                    let value = self.value(item, Use::default());
                    self.is_of(value.ty, "std::pair")
                }
            })
    }

    pub fn listed_map_of_pointers(&mut self, to: QTy, value: ExprId) -> bool {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(value) else { return false };
        let items: Vec<ExprId> = self.program.list(items).collect();
        self.is_map_of_pointers(to, &items)
    }

    fn has_pack(&self, items: &[ExprId]) -> bool {
        items.iter().any(|&item| matches!(self.program.expr_kind(item), ExprKind::Expand(_)))
    }

    fn is_designated(&self, item: ExprId) -> bool {
        matches!(self.program.expr_kind(item), ExprKind::Designated { .. })
    }

    fn held_array(&mut self, ty: QTy) -> Option<(QTy, usize)> {
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return None };
        let &[of, size] = &self.types.args(args)[..] else { return None };
        let TyKind::Constant(size) = self.types.kind(size.id) else { return None };
        let size = usize::try_from(size).ok().filter(|&size| size > 0 && self.is_of(ty, "std::array"))?;
        let pointer = matches!(self.types.kind(of.id), TyKind::Pointer(_));
        let holds =
            pointer || self.number_of(of).is_some() || self.is_script_class(of) && self.aggregate(of).yes().is_some();
        holds.then_some((of, size))
    }

    fn wrong_array_item(&mut self, to: QTy, items: &[ExprId]) -> Option<Fit> {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return None };
        let of = self.types.args(args).first().copied().filter(|_| self.is_of(to, "std::array"))?;
        let own = self.is_script_class(of) && matches!(self.aggregate(of), Answer::No);
        let text = self.is_of(of, "std::string");
        if of.id == QTy::INT32.id && items.iter().any(|&item| self.is_null(item)) {
            let null = Value::temporary(TyId::NULL.plain(), Shape::Literal);
            let problem = Problem::Convert { how: Init::Copy, from: null.ty, to: of };
            return Some(Fit::bad(self.start(items[0]), problem, null));
        }
        if !(own || text || self.is_of(of, "vec2") || self.is_of(of, "color")) || self.is_open(of) {
            return None;
        }
        for &item in items {
            if matches!(self.program.expr_kind(item), ExprKind::Braces { .. } | ExprKind::Expand(_)) {
                return None;
            }
            let value = self.value(item, wanting(of));
            let asked = match self.types.kind(value.ty.id) {
                TyKind::Number(_) | TyKind::Pointer(_) => !own,
                TyKind::Array(..) => own && value.shape == Shape::Literal,
                TyKind::Class(..) => !text || self.is_script_class(value.ty),
                _ => false,
            };
            if asked && self.convert(&value, of, Init::Copy).is_no() {
                let problem = Problem::Convert { how: Init::Copy, from: value.ty, to: of };
                return Some(Fit::bad(self.start(item), problem, value));
            }
        }
        None
    }

    fn class_list(&mut self, to: QTy, items: &[ExprId], named: bool, how: Init, at: u32) -> Fit {
        if self.is_of(to, "std::pair") || self.is_of(to, "std::optional") {
            self.skip_arrows(to, items, true);
        }
        if items.is_empty() && self.aggregate(to).yes().is_some() {
            if let Some(ty) = self.unmade_field(to).or_else(|| self.unmade_base(to)) {
                return Fit::bad(at, Problem::NoDefault { ty }, Value::UNKNOWN);
            }
        }
        if let &[one] = items {
            if !named && !matches!(self.program.expr_kind(one), ExprKind::Braces { .. }) {
                let value = self.value(one, wanting(to));
                if self.is_open(value.ty) {
                    return Fit::Unknown;
                }
                if matches!(self.types.kind(value.ty.id), TyKind::Class(..)) {
                    match self.relation(value.ty, to) {
                        Answer::Yes(_) => return Fit::Fits(Rank::Exact),
                        Answer::Unknown => return Fit::Unknown,
                        Answer::No => {}
                    }
                }
            }
        }
        if let Some(fit) = self.wrong_array_item(to, items).filter(|_| !named) {
            return fit;
        }
        if let Some((of, size)) = self.held_array(to).filter(|_| !named && !self.has_pack(items)) {
            if !items.iter().any(|&item| matches!(self.program.expr_kind(item), ExprKind::Braces { .. })) {
                if self.number_of(of).is_some() && items.len() > size {
                    return self.too_many(to, items, size);
                }
                let array = self.types.id(TyKind::Array(of, Some(size as u64))).plain();
                return match self.whole_list(array, items) {
                    Fit::Bad { at, problem: Problem::TooMany { given, most, .. }, operands } => {
                        Fit::Bad { at, problem: Problem::TooMany { ty: to, given, most }, operands }
                    }
                    fit => fit,
                };
            }
        }
        match self.aggregate(to) {
            Answer::Yes(_) if named => self.designated(to, items),
            Answer::Yes(_) => self.whole_list(to, items),
            Answer::Unknown
                if named
                    && matches!(how, Init::Copy | Init::Braces | Init::Argument | Init::Return)
                    && self.in_plain_function()
                    && self.exceeds_inherited_constructor(to, items.len(), at) =>
            {
                Fit::other(self.start(items[0]), &NAMES_FIELDS, to)
            }
            Answer::Unknown => Fit::Unknown,
            Answer::No if named => match self.types.kind(to.id) {
                TyKind::Class(Owner::Script(class), _) if self.declares_constructor(class) => {
                    let first = self.start(items[0]);
                    Fit::other(first, &NAMES_FIELDS, to)
                }
                TyKind::Class(Owner::Script(class), _)
                    if self.has_hidden_field(class) || matches!(self.is_virtual(to), Answer::Yes(true)) =>
                {
                    self.no_constructor(to, items.len(), at)
                }
                _ => Fit::Unknown,
            },
            Answer::No => self.listed(to, items, how, at),
        }
    }

    fn no_constructor(&mut self, to: QTy, given: usize, at: u32) -> Fit {
        let problem = Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: given as u16 };
        Fit::bad(at, problem, Value::UNKNOWN)
    }

    fn listed(&mut self, to: QTy, items: &[ExprId], how: Init, at: u32) -> Fit {
        if how == Init::Copy {
            if let Some(fit) = self.typeless_item(to, items) {
                return fit;
            }
        }
        let of_number = |typer: &Typer, ty: QTy| typer.number_of(typer.types.referred(ty).0).is_some();
        // `std::wstring{text, 1}` is no list of characters.
        let is_mixed = self.list_element(to).is_some_and(|(element, _)| of_number(self, element))
            && ["std::string", "std::wstring"].iter().any(|name| self.is_of(to, name))
            && items.len() > 1
            && items.iter().any(|&item| {
                let ty = self.value(item, Use::default()).ty;
                !of_number(self, ty) && !matches!(self.types.kind(ty.id), TyKind::Enum(_))
            });
        if !items.is_empty() && !is_mixed {
            let mut checked = false;
            match self.element_list(to, items, how, at, &mut checked) {
                Some(Fit::Bad { problem, at, operands })
                    if checked
                        || matches!(problem, Problem::Narrowing { .. })
                        || matches!(problem, Problem::Other { kind, .. } if *kind == EXPLICIT) =>
                {
                    return Fit::Bad { problem, at, operands };
                }
                Some(Fit::Bad { .. }) | None => {}
                Some(fit) => return fit,
            }
        } else if self.list_element(to).is_some() {
            return Fit::Fits(Rank::User);
        }
        let values: Vec<Value> = items.iter().map(|&item| self.value(item, Use::default())).collect();
        if values.len() == 2
            && self.is_of(to, "std::vector")
            && values.iter().all(|one| self.number_of(one.ty).is_some())
        {
            let element = match self.types.kind(to.id) {
                TyKind::Class(_, args) => self.types.args(args).first().copied(),
                _ => None,
            };
            let plain = |typer: &mut Typer, ty: QTy| {
                typer.is_script_class(ty) && typer.constructors(ty).list.is_empty() || typer.is_of(ty, "std::vector")
            };
            if element.is_some_and(|ty| !self.is_open(ty) && plain(self, ty)) {
                return self.no_constructor(to, 2, at);
            }
        }
        self.construct(to, &values, how, at)
    }

    fn typeless_item(&mut self, to: QTy, items: &[ExprId]) -> Option<Fit> {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return None };
        let element = self.types.args(args).first().copied()?;
        if !self.is_of(to, "std::vector") || !self.is_script_class(element) {
            return None;
        }
        let first = self.value(*items.first()?, wanting(element));
        let (name, ty) = self.typeless_name(&first, |several| several == Several::InNamespace)?;
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(element.id) else { return None };
        let inside = self.program.scope_of(self.program.decl(class).scope).kind == ScopeKind::Namespace;
        (inside && ty.id == element.id).then(|| {
            let parts = Parts { names: [name; 2], ..Parts::default() };
            Fit::bad(self.start(items[0]), Problem::Other { kind: &TYPELESS, parts }, Value::UNKNOWN)
        })
    }

    fn enum_item(&mut self, to: QTy, item: ExprId) -> Fit {
        if matches!(self.program.expr_kind(item), ExprKind::Braces { .. } | ExprKind::Expand(_)) {
            return Fit::Unknown;
        }
        let value = self.value(item, wanting(to));
        let refused = match self.types.kind(value.ty.id) {
            TyKind::Number(_) | TyKind::Null => true,
            TyKind::Array(..) => value.shape == Shape::Literal,
            TyKind::Class(Owner::Script(_), _) => self.has_no_conversions(value.ty),
            _ => self.is_of(value.ty, "std::string"),
        };
        if refused {
            Fit::bad(self.start(item), Problem::Convert { how: Init::Argument, from: value.ty, to }, value)
        } else {
            Fit::Unknown
        }
    }

    /// `checked`: a mistake inside of an inner list, which no other constructor can take either.
    fn element_list(&mut self, to: QTy, items: &[ExprId], how: Init, at: u32, checked: &mut bool) -> Option<Fit> {
        let (element, explicit) = self.list_element(to)?;
        let mut result = Fit::Fits(Rank::User);
        let scoped = matches!(self.types.kind(element.id), TyKind::Enum(owner)
            if self.is_scoped(owner) == Some(true) || self.is_of(to, "std::vector"));
        for &item in items {
            let nested = matches!(self.program.expr_kind(item), ExprKind::Braces { .. });
            let fit = if scoped {
                self.enum_item(element, item)
            } else if self.is_script_class(element) && !nested {
                self.one(element, item, Init::Copy)
            } else {
                self.one(element, item, Init::Element)
            };
            match fit {
                Fit::Fits(_) => {}
                Fit::Unknown => result = Fit::Unknown,
                _ if self.is_unchecked_item(element, item) => result = Fit::Unknown,
                bad => {
                    let counted = |typer: &mut Typer, item: ExprId| {
                        let value = typer.value(item, wanting(element));
                        typer.number_of(value.ty).is_some()
                    };
                    let numbers = scoped
                        && matches!(self.types.kind(element.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true))
                        && items.iter().all(|&item| counted(self, item));
                    *checked = scoped && how == Init::Copy
                        || numbers && how == Init::Braces && self.is_of(to, "std::vector")
                        || nested && (self.is_script_class(element) || self.is_of(element, "std::pair"));
                    return Some(bad);
                }
            }
        }
        if explicit && how != Init::Braces && matches!(result, Fit::Fits(_)) {
            return Some(Fit::other(at, &EXPLICIT, to));
        }
        Some(result)
    }

    pub(super) fn list_element(&mut self, class: QTy) -> Option<(QTy, bool)> {
        let set = self.constructors(class);
        set.list.iter().find_map(|one| {
            let signature = self.types.signature(one.signature);
            let &first = signature.params.first().filter(|_| signature.required <= 1)?;
            match self.types.kind(self.types.referred(first).0.id) {
                TyKind::Class(Owner::Library(k), args)
                    if self.library.type_name(k) == "std::initializer_list" && one.templates == 0 =>
                {
                    self.types.args(args).first().map(|&element| (element, one.explicit))
                }
                _ => None,
            }
        })
    }

    fn construct(&mut self, to: QTy, args: &[Value], how: Init, at: u32) -> Fit {
        let to = to.without_const();
        if let [one] = args {
            if matches!(self.types.kind(one.ty.id), TyKind::Class(..)) {
                match self.relation(one.ty, to) {
                    Answer::Yes(_) => return Fit::Fits(Rank::Exact),
                    Answer::Unknown => return Fit::Unknown,
                    Answer::No => {}
                }
            }
        }
        if let (Init::Direct, [one], TyKind::Class(_, parts)) = (how, args, self.types.kind(to.id)) {
            let element = self.types.args(parts).first().copied();
            let sized = self.is_of(to, "std::vector") && self.number_of(one.ty).is_some();
            if let Some(ty) = element.filter(|_| sized).and_then(|element| self.unmade(element)) {
                return Fit::bad(at, Problem::NoDefault { ty }, Value::UNKNOWN);
            }
        }
        let set = self.constructors(to);
        if set.list.is_empty() {
            return match self.types.kind(to.id) {
                _ if !set.complete || matches!(args, [one] if self.is_open(one.ty)) => Fit::Unknown,
                TyKind::Class(Owner::Script(class), _)
                    if !args.is_empty()
                        && (self.has_hidden_field(class) || matches!(self.is_virtual(to), Answer::Yes(true))) =>
                {
                    self.no_constructor(to, args.len(), at)
                }
                _ => Fit::Unknown,
            };
        }
        self.constructed(to, &set, args, how, at)
    }

    pub(super) fn forwarded_literal(&mut self, made: QTy, args: &[Value], unique: bool) -> Option<Problem> {
        let first = match args {
            [one] if unique => one,
            [one, second] if !unique && second.shape == Shape::Literal && second.ty == QTy::INT32 => one,
            _ => return None,
        };
        if first.shape != Shape::Literal || made.constant || self.is_open(made) {
            return None;
        }
        let (class, _) = self.class_of(made)?;
        let decl = self.program.decl(class);
        if !decl.templates.is_empty() || decl.arguments.is_some() || !self.program.bases_of(class).is_empty() {
            return None;
        }
        if unique && self.number_of(first.ty) == Some(Number::Float64) {
            let (_, field) = self.single_field(made)?;
            let problem = Problem::Convert { how: Init::Copy, from: first.ty, to: field };
            return self.is_of(field, "std::string").then_some(problem);
        }
        let ExprKind::Literal(Literal::Text { wide: false, .. }) = self.program.expr_kind(first.expr?) else {
            return None;
        };
        let set = self.constructors(made);
        let [one] = set.list[..] else { return None };
        let sig = self.types.signature(one.signature);
        let decl = self.program.decl(one.decl?);
        let template = self.program.decl(self.program.list(decl.templates).next()?);
        let (&param, rest) = sig.params.split_first()?;
        if !set.complete
            || one.templates != 1
            || one.first != 0
            || one.explicit
            || sig.variadic
            || usize::from(sig.required) != args.len()
            || sig.params.len() != args.len()
            || decl.body.is_none()
            || decl.access != Access::Public
            || template.kind != DeclKind::TypeParameter
            || template.flags.has(Flags::PACK)
            || self.is_constrained(&one)
            || self.has_follower(&one)
            || self.types.kind(param.id) != TyKind::Parameter(0)
            || param.constant
            || !unique && rest != [QTy::INT64]
        {
            return None;
        }
        Some(Problem::NoOverload { callee: Callee::Type(made), member: Symbol::NONE, given: args.len() as u16 })
    }

    /// What `std::make_unique<T>(one)`, `std::make_unique<T>(1, one)` and `v.emplace_back(one)` find wrong with `one`.
    pub(super) fn unfit_for(&mut self, to: QTy, first: Option<&Value>, one: &Value, at: u32) -> Option<Problem> {
        let named = one.shape == Shape::Name;
        let given = match self.types.kind(one.ty.id) {
            TyKind::Array(..) if one.shape == Shape::Literal => Given::Text,
            TyKind::Null => Given::Null,
            TyKind::Pointer(of) if named && self.is_script_class(of) => Given::Object,
            TyKind::Class(..) if named && self.is_of(one.ty, "std::string") => Given::String,
            TyKind::Class(..) if named && self.is_script_class(one.ty) && self.has_no_conversions(one.ty) => {
                Given::Class
            }
            _ => return None,
        };
        let is_written = |value: &Value| value.shape == Shape::Literal && self.number_of(value.ty).is_some();
        if !self.is_script_class(to)
            || self.is_open(to)
            || self.is_open(one.ty)
            || first.is_some_and(|one| !is_written(one))
        {
            return None;
        }
        if first.is_none() && !self.relation(one.ty, to).is_no() && matches!(given, Given::Class | Given::String) {
            return None;
        }
        let place = usize::from(first.is_some());
        let set = self.constructors(to);
        if set.list.is_empty() {
            let fields = self.aggregate(to).yes()?;
            let &field = fields.get(place)?;
            if place == 1 && self.number_of(fields[0]).is_none() {
                return None;
            }
            let refused = self.refuses_given(field, given, one);
            return refused.then_some(Problem::Convert { how: Init::Copy, from: one.ty, to: field });
        }
        let is_whole = |typer: &Typer, param: QTy| {
            typer.number_of(param).is_some_and(|number| number != Number::Bool && !number.is_float())
        };
        let takes = |typer: &Typer, made: &Candidate| match typer.types.signature(made.signature).params[..] {
            _ if made.templates > 0 => false,
            [a, b] => first.is_some() && is_whole(typer, a) && is_whole(typer, b),
            [param] if first.is_none() => {
                let text = typer.is_of(typer.types.referred(param).0, "std::string");
                is_whole(typer, param) || text && matches!(given, Given::Class | Given::Object)
            }
            _ => false,
        };
        if !set.complete || !set.list.iter().all(|made| takes(self, made)) {
            return None;
        }
        let args: Vec<Value> = first.copied().into_iter().chain([*one]).collect();
        match self.construct(to, &args, Init::Direct, at) {
            Fit::Bad { problem, .. } => Some(problem),
            _ => None,
        }
    }

    fn refuses_given(&mut self, field: QTy, given: Given, one: &Value) -> bool {
        match self.types.kind(field.id) {
            TyKind::Number(Number::Bool) => matches!(given, Given::Class | Given::String),
            TyKind::Number(_) => given != Given::Null,
            TyKind::Enum(owner) => given != Given::Null && self.is_scoped(owner) == Some(true),
            TyKind::Pointer(to) => {
                let to = self.types.kind(to.id);
                given != Given::Null
                    && matches!(to, TyKind::Number(number) if !matches!(number, Number::Char | Number::Wchar))
            }
            TyKind::Class(Owner::Script(_), _) => {
                let plain = self.constructors(field);
                plain.complete
                    && plain.list.is_empty()
                    && !self.is_open(field)
                    && (one.ty.id == TyId::NULL || self.relation(one.ty, field).is_no())
            }
            _ => matches!(given, Given::Class | Given::Object) && self.is_of(field, "std::string"),
        }
    }

    fn exceeds_inherited_constructor(&mut self, to: QTy, given: usize, at: u32) -> bool {
        let tokens = &self.program.tokens;
        given >= 2
            && tokens.name(tokens.at_offset(at)) != Some(Symbol::NEW)
            && self.inherits_numeric_constructor(to, 1, false)
    }

    pub(in crate::model) fn constructor_base(&mut self, to: QTy) -> Option<(QTy, u32)> {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return None };
        let decl = self.program.decl(class);
        let scope = self.program.scope_of(decl.inner?);
        if scope.unsure || !decl.templates.is_empty() || decl.arguments.is_some() || decl.flags.has(Flags::INCOMPLETE) {
            return None;
        }
        let using = self.program.decl(scope.named(Symbol::CONSTRUCTOR).next()?);
        if using.kind != DeclKind::Using
            || scope.named(Symbol::CONSTRUCTOR).nth(1).is_some()
            || self.program.bases_of(class).len() != 1
        {
            return None;
        }
        let TypeNode::Named { path, .. } = self.program.node(using.ty?) else { return None };
        let &[part, _] = self.program.path(path) else { return None };
        let at = using.at;
        let bases = self.bases(to).yes()?;
        let &[(base, Access::Public, false)] = &bases[..] else { return None };
        let TyKind::Class(Owner::Script(parent), _) = self.types.kind(base.id) else { return None };
        let decl = self.program.decl(parent);
        (decl.name == part.name && decl.templates.is_empty() && decl.arguments.is_none()).then_some((base, at))
    }

    fn inherits_numeric_constructor(&mut self, to: QTy, count: usize, required: bool) -> bool {
        let Some((base, _)) = self.constructor_base(to) else { return false };
        let set = self.constructors(base);
        let [one] = &set.list[..] else { return false };
        let signature = self.types.signature(one.signature);
        set.complete
            && one.templates == 0
            && !signature.variadic
            && signature.params.len() == count
            && signature.params.iter().all(|&param| self.number_of(param).is_some())
            && (!required
                || signature.required > 0
                    && !self.is_constrained(one)
                    && one.decl.is_some_and(|id| {
                        let decl = self.program.decl(id);
                        decl.body.is_some() && decl.access == Access::Public
                    }))
    }

    fn declares_constructor(&self, class: DeclId) -> bool {
        let scope = self.program.decl(class).inner.map(|inner| self.program.scope_of(inner));
        scope.is_some_and(|scope| scope.decls().any(|id| self.program.decl(id).kind == DeclKind::Constructor))
    }

    fn has_hidden_field(&self, class: DeclId) -> bool {
        self.own_fields(class).into_iter().any(|field| self.program.decl(field).access != Access::Public)
    }

    fn constructed(&mut self, to: QTy, set: &Overloads, args: &[Value], how: Init, at: u32) -> Fit {
        let call = Call::constructor(args, how);
        let choice = self.choose(set, call);
        // `A b(std::move(a))`: every class can be made from another object of it.
        if matches!((&choice, args), (Choice::Count { .. }, [one]) if self.is_open(one.ty)) {
            return Fit::Unknown;
        }
        if let Choice::One { candidate, .. } = choice {
            if how == Init::Direct && set.complete && self.checks_index_use() {
                self.read_parameters(&candidate, args);
            }
            let made = args.iter().any(|arg| match self.types.kind(arg.ty.id) {
                TyKind::Class(Owner::Library(_), _) => self.is_open(arg.ty),
                TyKind::Class(..) | TyKind::Braces(_) => true,
                _ => false,
            });
            let deleted = |decl| self.program.decl(decl).flags.has(Flags::DELETED);
            if !made && candidate.decl.is_some_and(deleted) {
                return Fit::other(at, &DELETED, to);
            }
            if let Some(decl) = candidate.decl.filter(|_| matches!(how, Init::Direct | Init::Braces) && !made) {
                let hidden = self.program.decl(decl).access == Access::Private;
                if hidden && self.accessible(decl, to).is_no() {
                    return Fit::other(at, &PRIVATE, to);
                }
            }
            let copied = !matches!(how, Init::Direct | Init::Braces);
            return if copied && candidate.explicit { Fit::other(at, &EXPLICIT, to) } else { Fit::Fits(Rank::User) };
        }
        let (at, operand) = match choice {
            Choice::Argument { index, .. } => {
                let value = args[index as usize];
                (value.expr.map_or(at, |expr| self.start(expr)), value)
            }
            _ => (at, args.first().copied().unwrap_or(Value::UNKNOWN)),
        };
        match self.choice_problem(&choice, Callee::Type(to), Symbol::NONE, call) {
            None => Fit::Unknown,
            Some(_) if args.is_empty() => Fit::bad(at, Problem::NoDefault { ty: to }, Value::UNKNOWN),
            Some(problem) => Fit::Bad { at, problem, operands: [operand, Value::temporary(to, Shape::Computed)] },
        }
    }

    pub(super) fn fields(&mut self, ty: QTy) -> Option<Vec<(DeclId, QTy)>> {
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(ty.id) else { return None };
        let decl = self.program.decl(class);
        let hidden = [Flags::INCOMPLETE, Flags::FORWARD, Flags::UNION, Flags::ANONYMOUS];
        if hidden.into_iter().any(|flag| decl.flags.has(flag)) {
            return None;
        }
        let scope = self.program.scope_of(decl.inner?);
        if scope.unsure {
            return None;
        }
        let fields: Vec<DeclId> = scope
            .decls()
            .filter(|&id| {
                let decl = self.program.decl(id);
                decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC)
            })
            .collect();
        let args = self.types.args(args).clone();
        Some(
            fields
                .into_iter()
                .map(|field| {
                    let ty = self.declared(field);
                    (field, self.types.substitute(ty, &args))
                })
                .collect(),
        )
    }

    pub(super) fn aggregate(&mut self, ty: QTy) -> Answer<Vec<QTy>> {
        let TyKind::Class(owner, _) = self.types.kind(ty.id) else { return Answer::Unknown };
        let Owner::Script(class) = owner else { return Answer::No };
        let Some(scope) = self.program.decl(class).inner else { return Answer::Unknown };
        let scope = self.program.scope_of(scope);
        if scope.unsure {
            return Answer::Unknown;
        }
        for id in scope.decls() {
            let decl = self.program.decl(id);
            let object = !decl.flags.has(Flags::STATIC);
            match decl.kind {
                DeclKind::Unsure | DeclKind::Using => return Answer::Unknown,
                DeclKind::Constructor => return Answer::No,
                DeclKind::Field if object && decl.access != Access::Public => return Answer::No,
                _ if decl.flags.has(Flags::VIRTUAL) || decl.flags.has(Flags::PURE) => return Answer::No,
                _ => {}
            }
        }
        let mut members = Vec::new();
        if !self.program.bases_of(class).is_empty() {
            let Answer::Yes(bases) = self.bases(ty) else { return Answer::Unknown };
            for (base, access, is_virtual) in bases {
                if access != Access::Public || is_virtual {
                    return Answer::No;
                }
                match self.is_virtual(base) {
                    Answer::Yes(false) => members.push(base),
                    Answer::Yes(true) => return Answer::No,
                    _ => return Answer::Unknown,
                }
            }
        }
        match self.fields(ty) {
            Some(fields) => {
                members.extend(fields.into_iter().map(|(_, field)| field));
                Answer::Yes(members)
            }
            None => Answer::Unknown,
        }
    }

    pub fn is_virtual(&mut self, class: QTy) -> Answer<bool> {
        self.has_virtual(class, &mut HashSet::default())
    }

    fn has_virtual(&mut self, class: QTy, met: &mut HashSet<TyId>) -> Answer<bool> {
        if !met.insert(class.id) {
            return Answer::Yes(false);
        }
        let TyKind::Class(Owner::Script(decl), _) = self.types.kind(class.id) else { return Answer::Unknown };
        let Some(scope) = self.program.decl(decl).inner else { return Answer::Unknown };
        let scope = self.program.scope_of(scope);
        if scope.unsure {
            return Answer::Unknown;
        }
        if scope.decls().any(|id| self.program.decl(id).flags.has(Flags::VIRTUAL)) {
            return Answer::Yes(true);
        }
        let Answer::Yes(bases) = self.bases(class) else { return Answer::Unknown };
        for (base, ..) in bases {
            match self.has_virtual(base, met) {
                Answer::Yes(false) => {}
                other => return other,
            }
        }
        Answer::Yes(false)
    }

    fn designated(&mut self, to: QTy, items: &[ExprId]) -> Fit {
        let Some(fields) = self.fields(to) else { return Fit::Unknown };
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(to.id) else { return Fit::Unknown };
        let (mut next, mut result) = (0, Fit::Fits(Rank::User));
        for &item in items {
            let ExprKind::Designated { name, value } = self.program.expr_kind(item) else { return Fit::Unknown };
            let at = self.start(item);
            let Some(k) = fields.iter().position(|&(field, _)| self.program.decl(field).name == name) else {
                return Fit::bad(at, Problem::NoField { class, name }, Value::UNKNOWN);
            };
            if k < next {
                return Fit::bad(at, Problem::FieldOrder { name }, Value::UNKNOWN);
            }
            next = k + 1;
            match self.one(fields[k].1, value, Init::Element) {
                Fit::Fits(_) => {}
                Fit::Unknown => result = Fit::Unknown,
                bad => return bad,
            }
        }
        result
    }

    fn whole_list(&mut self, to: QTy, items: &[ExprId]) -> Fit {
        if let (TyKind::Array(of, size), &[one]) = (self.types.kind(to.id), items) {
            let pointers =
                size.is_some_and(|n| n > 0) && matches!(self.types.kind(of.id), TyKind::Pointer(ty) if !ty.constant);
            if self.is_text(one) && !(pointers && self.in_plain_function()) {
                return Fit::Unknown;
            }
        }
        let mut next = 0;
        match self.members(to, items, &mut next, 0) {
            None => Fit::Unknown,
            Some(Fit::Fits(_) | Fit::Unknown) if next < items.len() => self.too_many(to, items, next),
            Some(fit) => fit,
        }
    }

    fn is_null(&self, expr: ExprId) -> bool {
        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Null))
    }

    fn is_text(&self, expr: ExprId) -> bool {
        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { .. }))
    }

    /// None: nobody knows which member the next item belongs to, so they cannot be counted either.
    fn members(&mut self, to: QTy, items: &[ExprId], next: &mut usize, depth: usize) -> Option<Fit> {
        const DEEPEST: usize = 16;
        let (members, count) = match self.types.kind(to.id) {
            TyKind::Array(of, Some(size)) => (vec![of], size as usize),
            TyKind::Array(of, None) if depth == 0 => (vec![of], usize::MAX),
            TyKind::Array(..) => return None,
            _ => {
                let members = self.aggregate(to).yes()?;
                let count = members.len();
                (members, count)
            }
        };
        if depth > DEEPEST || depth > 0 && count == 0 {
            return None;
        }
        let mut result = Fit::Fits(Rank::User);
        for k in 0..count {
            let Some(&item) = items.get(*next) else { break };
            let member = members[k.min(members.len() - 1)];
            if self.is_open(member) {
                return None;
            }
            let fit = if self.nested(member, item)? {
                self.members(member, items, next, depth + 1)?
            } else {
                *next += 1;
                let in_array = matches!(self.types.kind(to.id), TyKind::Array(..));
                match self.types.kind(member.id) {
                    TyKind::Enum(_) => self.enum_field(member, item, true, in_array),
                    TyKind::Number(_) if in_array && self.is_null(item) => Fit::Unknown,
                    _ => self.one(member, item, Init::Element),
                }
            };
            match fit {
                Fit::Fits(_) => {}
                Fit::Unknown => result = Fit::Unknown,
                bad => return Some(bad),
            }
        }
        Some(result)
    }

    fn nested(&mut self, member: QTy, item: ExprId) -> Option<bool> {
        if matches!(self.program.expr_kind(item), ExprKind::Braces { .. }) {
            return Some(false);
        }
        match self.types.kind(member.id) {
            TyKind::Array(..) if self.is_text(item) => None,
            TyKind::Array(..) => {
                let value = self.value(item, Use::default());
                let kind = self.types.kind(value.ty.id);
                (!self.is_open(value.ty) && !matches!(kind, TyKind::Array(..))).then_some(true)
            }
            TyKind::Class(Owner::Script(_), _) => {
                match self.aggregate(member) {
                    Answer::No => return Some(false),
                    Answer::Unknown => return None,
                    Answer::Yes(_) => {}
                }
                let value = self.value(item, wanting(member));
                if value.ty.id == QTy::VOID.id {
                    return Some(false);
                }
                match self.convert(&value, member, Init::Copy) {
                    Answer::Yes(_) => Some(false),
                    Answer::No => Some(true),
                    Answer::Unknown => None,
                }
            }
            _ => Some(false),
        }
    }

    fn implicit_default_problem(&mut self, ty: QTy) -> Option<Problem> {
        if !self.in_plain_function() || self.is_open(ty) || self.lacks_arguments(ty) {
            return None;
        }
        let missing = |ty: QTy| Problem::NoDefault { ty: ty.without_const() };
        if let TyKind::Class(Owner::Library(k), args) = self.types.kind(ty.id) {
            let name = self.library.type_name(k);
            let parts = Rc::clone(self.types.args(args));
            let mut required = |&part: &QTy| self.is_script_class(part) && self.needs_values(part);
            return match name {
                "std::tuple" => parts.iter().copied().find(required).map(missing),
                "std::variant" if required(parts.first()?) => Some(missing(ty)),
                _ => None,
            };
        }
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return None };
        let decl = self.program.decl(class);
        if !decl.templates.is_empty() || decl.arguments.is_some() {
            return None;
        }
        if decl.flags.has(Flags::UNION) {
            let scope = self.program.scope_of(decl.inner?);
            if !self.checks_index_use()
                || self.program.scope_of(decl.scope).kind != ScopeKind::File
                || decl.flags.has(Flags::ANONYMOUS.with(Flags::INCOMPLETE))
                || scope.unsure
            {
                return None;
            }
            let first = scope.decls().next()?;
            let plain = |id| {
                let field = self.program.decl(id);
                field.kind == DeclKind::Field
                    && field.init == Written::None
                    && field.tokens.is_none()
                    && !field.flags.has(Flags::STATIC)
            };
            if !scope.decls().all(plain) {
                return None;
            }
            let member = self.declared(first);
            return self.is_of(member, "std::string").then(|| missing(ty));
        }
        let set = self.constructors(ty);
        if !set.complete {
            return self.inherits_numeric_constructor(ty, 1, true).then(|| missing(ty));
        }
        if !set.list.is_empty() {
            return None;
        }
        if self.program.bases_of(class).is_empty() {
            let (id, of) = self.single_field(ty)?;
            return (self.program.decl(id).init == Written::None && self.inherits_numeric_constructor(of, 2, true))
                .then(|| missing(of));
        }
        if self.program.bases_of(class).len() != 1 {
            return None;
        }
        let bases = self.bases(ty).yes()?;
        let &[(base, Access::Public, false)] = &bases[..] else { return None };
        self.private_default(base)
    }

    fn private_default(&mut self, base: QTy) -> Option<Problem> {
        let TyKind::Class(Owner::Script(parent), _) = self.types.kind(base.id) else { return None };
        let set = self.constructors(base);
        let [one] = set.list[..] else { return None };
        let id = one.decl?;
        let decl = self.program.decl(id);
        let signature = self.types.signature(one.signature);
        if set.complete
            && one.templates == 0
            && !signature.variadic
            && signature.params.is_empty()
            && decl.body.is_some()
            && decl.access == Access::Private
            && !self.is_constrained(&one)
            && self.program.decl(parent).templates.is_empty()
            && self.program.decl(parent).arguments.is_none()
            && !self.has_friends(parent)
            && self.accessible(id, base).is_no()
        {
            let parts = Parts { types: [Some(base), None], ..Parts::default() };
            return Some(Problem::Other { kind: &PRIVATE, parts });
        }
        None
    }

    fn deleted_field_default(&self, to: QTy, at: u32) -> bool {
        let Some(local) = self.context.lambda.and_then(|id| self.field_variable(id, at)) else { return false };
        if local.at != at || local.init != Written::None || self.is_open(to) {
            return false;
        }
        let TyKind::Class(Owner::Script(id), args) = self.types.kind(to.id) else { return false };
        let class = self.program.decl(id);
        let Some(scope) = class.inner.map(|inner| self.program.scope_of(inner)) else { return false };
        if scope.unsure
            || !self.types.args(args).is_empty()
            || !class.templates.is_empty()
            || class.arguments.is_some()
            || class.flags.has(Flags::INCOMPLETE.with(Flags::UNION))
            || !self.program.bases_of(id).is_empty()
        {
            return false;
        }
        let mut constructors = scope.named(Symbol::CONSTRUCTOR).map(|id| self.program.decl(id));
        let Some(only) = constructors.next() else { return false };
        constructors.next().is_none()
            && only.kind == DeclKind::Constructor
            && only.params.is_empty()
            && only.templates.is_empty()
            && only.constraint.is_none()
            && only.flags.has(Flags::DELETED)
            && !only.flags.has(Flags::VARIADIC)
    }

    pub(super) fn default_init(&mut self, to: QTy, name: Symbol, at: u32) {
        let named = |kind| Problem::Other { kind, parts: Parts { names: [name; 2], ..Parts::default() } };
        match self.types.kind(to.id) {
            TyKind::Reference(..) => {
                self.report_body(at, named(&REFERENCE), &[], !self.is_open(to));
            }
            TyKind::Enum(owner) if self.is_scoped(owner).is_none() => {}
            TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) if to.constant => {
                self.report_body(at, named(&CONSTANT), &[], self.number_of(to).is_some());
            }
            TyKind::Array(of, _) if matches!(self.types.kind(of.id), TyKind::Number(_)) => {
                self.default_init(of, name, at);
            }
            TyKind::Array(of, _) if matches!(self.types.kind(of.id), TyKind::Class(..)) => {
                let fit = self.direct(of, &[], at);
                self.settle(fit);
            }
            TyKind::Class(..) => {
                let fit = self.direct(to, &[], at);
                let checked = matches!(&fit, Fit::Bad { at: site, problem: Problem::Other { kind, .. }, .. }
                    if *site == at && *kind == &DELETED && self.deleted_field_default(to, at));
                if self.settle_body(fit, checked) {
                    if let Some(problem) = self.implicit_default_problem(to) {
                        self.report(at, problem, &[]);
                    }
                }
            }
            _ => {}
        }
    }

    fn member_entry(&mut self, ty: QTy, args: &[ExprId]) -> Fit {
        let [value] = *args else { return Fit::Unknown };
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(value) else { return Fit::Unknown };
        if items.len() != 1 || ty.constant || self.is_open(ty) || self.context.live != Live::Always {
            return Fit::Unknown;
        }
        let Some(key) = self.key_of(ty) else { return Fit::Unknown };
        if self.context.arguments.is_some() || self.list_element(ty).is_none_or(|(of, _)| of.id == key.id) {
            return Fit::Unknown;
        }
        let entry = ExprId(self.program.lists[items.start as usize]);
        self.map_entry(ty, entry, true)
    }

    fn unrelated_reference(&mut self, ty: QTy, arg: ExprId) -> bool {
        let TyKind::Reference(target, Binding::Lvalue) = self.types.kind(ty.id) else { return false };
        if !target.constant || self.context.live != Live::Always || self.context.arguments.is_some() {
            return false;
        }
        let Found::Decl(id) = self.program.found(arg, &self.library) else { return false };
        if self.program.decl(id).kind != DeclKind::Parameter {
            return false;
        }
        let source = self.declared(id);
        let TyKind::Reference(from, Binding::Lvalue) = self.types.kind(source.id) else { return false };
        let record =
            |typer: &mut Typer, ty| typer.single_field(ty).is_some_and(|(_, of)| typer.number_of(of).is_some());
        from.constant && from.id != target.id && record(self, from) && record(self, target)
    }

    pub(super) fn member_inits(&mut self, constructor: DeclId) {
        let decl = *self.program.decl(constructor);
        let mut named = Vec::new();
        for k in decl.inits.start..decl.inits.end {
            let expr = ExprId(self.program.lists[k as usize]);
            let ExprKind::MemberInit { path, args, braces } = self.program.expr_kind(expr) else {
                self.visit(expr);
                continue;
            };
            let items: Vec<ExprId> = self.program.list(args).collect();
            let part = self.program.path(path).last().copied();
            let ty = part.and_then(|part| self.initialised_member(decl.scope, part.name));
            named.push(part.filter(|_| ty.is_some()).map_or(Symbol::NONE, |part| part.name));
            match (part, ty) {
                (Some(_), Some(ty)) if matches!(self.types.kind(ty.id), TyKind::Enum(_)) => match items[..] {
                    [one] => {
                        let fit = self.enum_field(ty, one, braces, false);
                        self.settle(fit);
                    }
                    _ => self.visit_all(args),
                },
                (Some(_), Some(ty)) if !braces && self.takes_unchecked(ty, &items) => {}
                (Some(part), Some(ty)) => {
                    if let [one] = items[..] {
                        if !braces && self.refuses_member_arms(ty, one) {
                            continue;
                        }
                        if !braces && self.unrelated_reference(ty, one) {
                            let value = self.value(one, wanting(ty));
                            let problem = Problem::Convert { how: Init::Direct, from: value.ty, to: ty };
                            self.report(part.at, problem, &[value]);
                            continue;
                        }
                    }
                    if let ([one], TyKind::Number(Number::Bool)) = (&items[..], self.types.kind(ty.id)) {
                        if braces && self.is_null(*one) {
                            let null = TyId::NULL.plain();
                            let problem = Problem::Convert { how: Init::Direct, from: null, to: ty };
                            self.report(self.start(*one), problem, &[Value::temporary(null, Shape::Literal)]);
                            continue;
                        }
                    }
                    if !braces {
                        let fit = self.member_entry(ty, &items);
                        if !self.settle(fit) {
                            continue;
                        }
                    }
                    let is_pointer = matches!(self.types.kind(ty.id), TyKind::Pointer(_));
                    let nested = |&item: &ExprId| matches!(self.program.expr_kind(item), ExprKind::Braces { .. });
                    let direct = !braces || is_pointer && items.len() == 1 && !items.iter().any(nested);
                    let before = self.reports.len();
                    let fits = self.initialise(ty, &items, if direct { Init::Direct } else { Init::Braces }, part.at);
                    if fits && braces && before == self.reports.len() {
                        let issue = if self.shared_vector(ty) {
                            self.late_initializer(ty, Written::Braces(expr), part.at)
                        } else if self.variant_vector(ty) {
                            let scope = self.program.scope_of(decl.scope);
                            let Some(id) = scope.named(part.name).next() else { continue };
                            if !scope.named(part.name).eq([id]) {
                                continue;
                            }
                            let field = *self.program.decl(id);
                            self.variant_sequence(ty, &field, Written::Braces(expr))
                        } else {
                            None
                        };
                        if let Some((at, problem)) = issue {
                            self.report(at, problem, &[]);
                        }
                    }
                }
                _ => self.visit_all(args),
            }
        }
        if decl.body.is_some() {
            self.members_left(&named, decl.params, decl.at);
        }
    }

    /// `a(1, 2)` for a struct with one field.
    fn is_overfull(&self, members: &[QTy], items: &[ExprId]) -> bool {
        let numbers = members.iter().all(|member| matches!(self.types.kind(member.id), TyKind::Number(_)));
        numbers && !members.is_empty() && items.len() > 1 && items.len() > members.len() && !self.has_pack(items)
    }

    /// The class in `ty` that cannot be made without values.
    pub(super) fn unmade(&mut self, ty: QTy) -> Option<QTy> {
        if !self.is_script_class(ty) {
            return None;
        }
        if self.needs_values(ty) {
            return Some(ty.without_const());
        }
        self.aggregate(ty).yes()?;
        self.unmade_field(ty)
    }

    fn unmade_part(&mut self, ty: QTy) -> Option<QTy> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(ty.id) else { return None };
        let parts = Rc::clone(self.types.args(args));
        match self.library.type_name(k) {
            "std::pair" => parts.iter().find_map(|&part| self.unmade(part)),
            "std::array" => self.unmade(*parts.first()?),
            _ => None,
        }
    }

    /// The class of the first field that keeps an object from being made without values.
    fn unmade_field(&mut self, ty: QTy) -> Option<QTy> {
        let fields = self.fields(ty)?;
        fields.into_iter().find_map(|(field, of)| {
            let of = match self.types.kind(of.id) {
                TyKind::Array(of, _) => of,
                _ => of,
            };
            let empty = self.program.decl(field).init == Written::None && self.is_script_class(of);
            (empty && (self.needs_values(of) || self.unmade_base(of).is_some())).then_some(of)
        })
    }

    /// `struct B { B(int64 a) { } }; struct A : B { };`: no `A` can be made without values.
    pub(super) fn unmade_base(&mut self, ty: QTy) -> Option<QTy> {
        if let Some(&known) = self.members.unmade.get(&ty.id) {
            return known.then(|| ty.without_const());
        }
        self.members.unmade.insert(ty.id, false);
        let is_unmade = self.has_unmade_base(ty);
        self.members.unmade.insert(ty.id, is_unmade);
        is_unmade.then(|| ty.without_const())
    }

    fn has_unmade_base(&mut self, ty: QTy) -> bool {
        if self.is_open(ty) || self.lacks_arguments(ty) || !self.is_script_class(ty) {
            return false;
        }
        let set = self.constructors(ty);
        if !set.complete || !set.list.is_empty() {
            return false;
        }
        let bases = self.bases(ty).yes().unwrap_or_default();
        bases.into_iter().any(|(base, ..)| self.needs_values(base) || self.unmade_base(base).is_some())
    }

    pub(super) fn needs_values(&mut self, class: QTy) -> bool {
        if self.is_open(class) || self.lacks_arguments(class) {
            return false;
        }
        let set = self.constructors(class);
        set.complete
            && !set.list.is_empty()
            && set.list.iter().all(|one| {
                let signature = self.types.signature(one.signature);
                one.templates == 0 && !signature.variadic && signature.required > 0
            })
    }

    fn members_left(&mut self, named: &[Symbol], params: List, at: u32) {
        let Some(this) = self.context.this.map(QTy::without_const) else { return };
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(this.id) else { return };
        let first = self.program.list::<DeclId>(params).next();
        let copies = first
            .map(|param| self.declared(param))
            .is_some_and(|ty| self.is_open(ty) || self.types.referred(ty).0.id == this.id);
        let unsure = first.map(|param| self.declared(param)).is_some_and(|ty| self.is_open(ty));
        if unsure || named.contains(&Symbol::NONE) || named.contains(&self.program.decl(class).name) {
            return;
        }
        let Some(fields) = self.fields(this) else { return };
        for (field, ty) in fields {
            let decl = *self.program.decl(field);
            if decl.init != Written::None || named.contains(&decl.name) {
                continue;
            }
            let ty = match self.types.kind(ty.id) {
                TyKind::Array(of, _) => of,
                _ => ty,
            };
            if self.is_script_class(ty) {
                let fit = self.direct(ty, &[], at);
                self.settle(fit);
            }
        }
        if copies {
            return;
        }
        for (base, ..) in self.bases(this).yes().unwrap_or_default() {
            let TyKind::Class(Owner::Script(class), _) = self.types.kind(base.id) else { continue };
            if self.program.bases_of(class).is_empty() && !named.contains(&self.program.decl(class).name) {
                let fit = self.direct(base, &[], at);
                self.settle(fit);
            }
        }
    }

    pub(super) fn refuses_given_arms(&mut self, to: QTy, args: &[ExprId]) -> bool {
        matches!(args, &[one] if self.is_script_class(to) && self.refuse_arms(one))
    }

    /// Unlike a variable, a member and a base bind both arms to a constructor's `T&`.
    fn refuses_member_arms(&mut self, to: QTy, arg: ExprId) -> bool {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(arg) else { return false };
        let (a, b) = (self.value(yes, Use::default()), self.value(no, Use::default()));
        let classes = self.is_class_value(&a) && self.is_class_value(&b);
        let delegates = self.context.this == Some(to)
            && self.context.live == Live::Always
            && self.context.arguments.is_none()
            && [a, b].iter().all(|arm| arm.shape == Shape::Name && self.is_script_class(arm.ty));
        let refused = if self.types.referred(to).1.is_some() || delegates {
            classes
        } else {
            classes && self.is_script_class(to) && {
                let set = self.constructors(to);
                let by_value = |one: &Candidate| {
                    let params = &self.types.signature(one.signature).params;
                    one.templates == 0 && params.first().is_none_or(|&param| self.types.referred(param).1.is_none())
                };
                set.complete && set.list.iter().all(by_value)
            }
        };
        refused && self.refuse_arms(arg)
    }

    fn initialised_member(&mut self, class: ScopeId, name: Symbol) -> Option<QTy> {
        let is_field = |&id: &DeclId| self.program.decl(id).kind == DeclKind::Field;
        let field = self.program.scope_of(class).named(name).find(is_field);
        if let Some(field) = field {
            return Some(self.declared(field));
        }
        let this = self.context.this?.without_const();
        let bases = self.bases(this).yes().unwrap_or_default();
        let is_named = |ty: QTy| {
            matches!(self.types.kind(ty.id), TyKind::Class(Owner::Script(class), _)
                if self.program.decl(class).name == name)
        };
        std::iter::once(this).chain(bases.into_iter().map(|(base, ..)| base)).find(|&ty| is_named(ty))
    }

    fn refuses_list_temporary(&mut self, to: QTy, items: &[ExprId]) -> bool {
        let TyKind::Class(_, parts) = self.types.kind(to.id) else { return false };
        let Some(&of) = self.types.args(parts).first() else { return false };
        if items.len() < 2 || self.context.function.is_none() || !self.is_of(to, "std::initializer_list") {
            return false;
        }
        if self.is_of(of, "std::string") {
            return items.iter().all(|&item| match self.program.expr_kind(item) {
                ExprKind::Literal(Literal::Text { wide: false, .. }) => true,
                ExprKind::Construct { .. } | ExprKind::Call { .. } => self.value(item, Use::default()).ty.id == of.id,
                _ => false,
            });
        }
        let Some(number) = self.number_of(of) else { return false };
        (number == Number::Float64 || number == Number::Int32 && items.len() > 2)
            && items.iter().all(
                |&item| matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(n, _)) if n == number),
            )
    }

    pub(super) fn construct_value(&mut self, _expr: ExprId, ty: TypeNodeId, args: List, braces: bool) -> Value {
        let to = self.resolve(ty);
        let items: Vec<ExprId> = self.program.list(args).collect();
        let at = self.start(_expr);
        if !braces && (self.refuses_member(to, &items, true) || self.refuses_given_arms(to, &items)) {
            return Value::UNKNOWN;
        }
        let class = matches!(self.types.kind(to.id), TyKind::Class(..));
        let fits = match items[..] {
            [one] if !braces && !class => {
                let value = self.value(one, wanting(to));
                !self.refuse_index_for(to, one) && self.cast_fits(&value, to, at)
            }
            _ => self.initialise(to, &items, if braces { Init::Braces } else { Init::Direct }, at),
        };
        if let ([one], TyKind::Class(_, parts)) = (&items[..], self.types.kind(to.id)) {
            if braces
                && self.in_plain_function()
                && self.is_of(to, "std::vector")
                && matches!(&self.types.args(parts)[..], &[of] if self.number_of(of).is_some())
            {
                self.check_integer_read(*one, None);
            }
        }
        if !fits || self.lacks_arguments(to) {
            return Value::UNKNOWN;
        }
        if braces && (self.refuses_list_temporary(to, &items) || self.refuses_vector_list(to, &items, true)) {
            let fit = self.no_constructor(to, items.len(), at);
            self.settle(fit);
            return Value::UNKNOWN;
        }
        Value::temporary(to, Shape::Computed)
    }

    fn cast_fits(&mut self, value: &Value, to: QTy, at: u32) -> bool {
        if to.id == QTy::VOID.id || !self.cast(value, to, CastKind::Plain).is_no() {
            return true;
        }
        self.report(at, Problem::Cast { from: value.ty, to }, &[*value]);
        false
    }

    pub(super) fn braces_value(&mut self, expr: ExprId, _usage: Use) -> Value {
        self.visit(expr);
        Value::temporary(self.types.id(TyKind::Braces(expr)).plain(), Shape::Computed)
    }

    pub(super) fn new_value(
        &mut self,
        expr: ExprId,
        ty: TypeNodeId,
        args: Option<List>,
        braces: bool,
        size: Option<ExprId>,
    ) -> Value {
        if let Some(size) = size {
            let length = self.value(size, Use::default());
            if self.checks_index_use() {
                self.refuse_index_for(length.ty, size);
            }
        }
        let to = self.resolve(ty);
        let at = self.start(expr);
        if self.is_used_too_early(to, at) {
            let parts = Parts { types: [Some(to), None], ..Parts::default() };
            self.report(at, Problem::Other { kind: &NEW_TOO_EARLY, parts }, &[]);
            return Value::UNKNOWN;
        }
        match args {
            Some(args) if size.is_none() => {
                let items: Vec<ExprId> = self.program.list(args).collect();
                if !braces && (self.refuses_member(to, &items, false) || self.refuses_given_arms(to, &items)) {
                    return Value::UNKNOWN;
                }
                self.initialise(to, &items, if braces { Init::Braces } else { Init::Direct }, at);
            }
            Some(args) => self.visit_all(args),
            None if matches!(self.types.kind(to.id), TyKind::Class(..)) => {
                let fit = self.direct(to, &[], at);
                self.settle(fit);
            }
            None => {}
        }
        if self.lacks_arguments(to) {
            return Value::UNKNOWN;
        }
        let of = match self.types.kind(to.id) {
            TyKind::Array(..) if size.is_some() => return Value::UNKNOWN,
            TyKind::Array(of, _) => of,
            _ => to,
        };
        Value::temporary(self.types.pointer(of), Shape::Computed)
    }

    pub(super) fn delete_value(&mut self, expr: ExprId, value: ExprId) -> Value {
        let operand = self.value(value, Use::default());
        let wrong = match self.types.kind(operand.ty.id) {
            TyKind::Number(_) | TyKind::Array(..) | TyKind::Functions(_) => true,
            TyKind::Enum(owner) => self.is_scoped(owner).is_some(),
            TyKind::Class(Owner::Library(k), _)
                if matches!(self.library.type_name(k), "std::string" | "std::unique_ptr" | "std::map") =>
            {
                true
            }
            TyKind::Class(Owner::Library(k), _)
                if self.library.type_name(k).starts_with("std::")
                    && self.library.is_complete(crate::model::library::LibraryName::Type(k))
                    && matches!(self.program.expr_kind(value), ExprKind::Name { .. })
                    && self.checks_delete(value, &operand) =>
            {
                let conversions = self.conversions(operand.ty);
                conversions.complete
                    && conversions.list.iter().all(|candidate| {
                        let result = self.types.signature(candidate.signature).result;
                        matches!(self.types.kind(result.id), TyKind::Number(_))
                    })
            }
            TyKind::Closure(_) => {
                matches!(self.program.expr_kind(value), ExprKind::Name { .. }) && self.checks_delete(value, &operand)
            }
            TyKind::Class(Owner::Script(_), _) => {
                let conversions = self.conversions(operand.ty);
                conversions.complete && conversions.list.is_empty()
            }
            _ => false,
        };
        if wrong {
            let kind = if self.checks_delete(value, &operand) { &DELETE } else { &DELETE_NOTHING };
            let fit = Fit::other(self.start(expr), kind, operand.ty);
            let checked = kind == &DELETE
                && match self.types.kind(operand.ty.id) {
                    TyKind::Array(..) => true,
                    TyKind::Functions(set) => {
                        let functions = self.types.set(set);
                        functions.complete && functions.list.len() == 1 && functions.list[0].templates == 0
                    }
                    _ => false,
                };
            self.settle_body(fit, checked);
        }
        Value::UNKNOWN
    }

    /// `delete size;` compiles for a field, a global variable and an element, whatever their type.
    fn checks_delete(&self, expr: ExprId, operand: &Value) -> bool {
        let local = |expr: ExprId| {
            self.is_local(expr)
                && matches!(self.program.found(expr, &self.library), Found::Decl(id)
                    if !self.program.decl(id).flags.has(Flags::STATIC))
        };
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => operand.place != Place::Object || local(expr),
            ExprKind::Member { base, arrow: false, .. } => {
                matches!(self.types.kind(operand.ty.id), TyKind::Class(..))
                    && matches!(self.program.expr_kind(base), ExprKind::Name { .. })
                    && local(base)
            }
            ExprKind::Literal(literal) => !matches!(literal, Literal::Text { .. }),
            ExprKind::Unary { op, .. } => matches!(op, Op::Minus | Op::Not),
            ExprKind::Call { .. }
            | ExprKind::Construct { .. }
            | ExprKind::Cast { .. }
            | ExprKind::Binary { .. }
            | ExprKind::SizeOf => true,
            ExprKind::Conditional { .. } => operand.place != Place::Object,
            _ => false,
        }
    }

    fn is_local(&self, expr: ExprId) -> bool {
        let ExprKind::Name { .. } = self.program.expr_kind(expr) else { return true };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        matches!(self.program.scope_of(self.program.decl(id).scope).kind, ScopeKind::Block | ScopeKind::Function)
    }

    fn defined_results(&self, value: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(value) else { return false };
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return false };
        let [id] = list[..] else { return false };
        let function = self.program.decl(id);
        function.templates.is_empty()
            && function.body.is_some()
            && function.constraint.is_none()
            && function.params.len() == args.len()
            && !function.flags.has(Flags::VARIADIC)
    }

    pub(super) fn refuses_several(&mut self, value: ExprId) -> bool {
        let several = self.several_results(value).filter(|_| !self.is_hidden_call(value));
        let Some((name, count)) = several else { return false };
        let parts = Parts { names: [name; 2], numbers: [count.into(), 0], ..Parts::default() };
        let checked = self.checked_body(self.start(value)).is_some() && self.defined_results(value);
        self.report_body(self.start(value), Problem::Other { kind: &SEVERAL_RESULTS, parts }, &[], checked)
    }

    fn numeric_element(&self, target: ExprId, to: &Value) -> bool {
        let ExprKind::Index { base, args } = self.program.expr_kind(target) else { return false };
        let Some(array) = self.method_storage(base, DeclKind::Variable) else { return false };
        let TyKind::Array(element, Some(length)) = self.types.kind(array.id) else { return false };
        let Some(index) = self.program.list(args).next() else { return false };
        args.len() == 1
            && to.place == Place::Object
            && element == to.ty
            && self.number_of(element).is_some()
            && matches!(self.program.expr_kind(index), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n))))
                if (0..i128::from(length)).contains(&n))
    }

    fn updated_offset(&mut self, target: ExprId, to: &Value, from: &Value) -> bool {
        if to.shape != Shape::Index || self.number_of(to.ty) != Some(Number::Float64) || from.ty != to.ty {
            return false;
        }
        let ExprKind::Index { base, args } = self.program.expr_kind(target) else { return false };
        let Some(arg) = self.program.list::<ExprId>(args).next() else { return false };
        if args.len() != 1
            || !self.values[arg.0 as usize].is_some_and(|v| v.ty.id == TyId::NULL && v.shape == Shape::Literal)
            || !self.checks_index_use()
            || !self.has_main()
            || !self.program.unread.is_empty()
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.function.is_none()
        {
            return false;
        }
        let object = self.value(base, Use::default());
        if !matches!(self.types.kind(object.ty.id), TyKind::Array(_, Some(_)) | TyKind::Pointer(_)) {
            return false;
        }
        let parts = Parts { types: [Some(object.ty), None], ..Parts::default() };
        self.report(self.start(target), Problem::Other { kind: &NULL_INDEX, parts }, &[object])
    }

    fn assigned_map_field(&mut self, target: ExprId) -> bool {
        let ExprKind::Member { base, arrow: false, .. } = self.program.expr_kind(target) else { return false };
        let ExprKind::Index { base: map, args } = self.program.expr_kind(base) else { return false };
        let Some(key) = self.program.list::<ExprId>(args).next() else { return false };
        if args.len() != 1 || !self.unread_indexes.contains_key(&key) {
            return false;
        }
        let object = self.value(map, Use::default());
        object.shape == Shape::Name
            && self.is_of(object.ty, "std::map")
            && self.key_of(object.ty) == Some(QTy::INT32)
            && self.values[key.0 as usize].is_some_and(|v| v.ty == QTy::INT32)
            && self.values[base.0 as usize].is_some_and(|v| self.is_script_class(v.ty))
            && self.read_array_index(key)
    }

    fn updated_arm(&mut self, target: ExprId, to: &Value) -> bool {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(target) else { return false };
        if to.place != Place::Object || self.number_of(to.ty).is_none() || !self.plain_operator_body() {
            return false;
        }
        for arm in [yes, no] {
            let Some((_, [base, index])) = self.unread_indexes.get(&arm) else { continue };
            if matches!(self.types.kind(base.ty.id), TyKind::Array(element, Some(_)) if element == to.ty)
                && self.number_of(index.ty).is_some_and(Number::is_float)
                && self.refuse_index(arm)
            {
                return true;
            }
        }
        false
    }

    fn assigned_row(&mut self, target: ExprId, to: &Value) -> Option<QTy> {
        let ExprKind::Index { base, args } = self.program.expr_kind(target) else { return None };
        if args.is_empty() || !matches!(self.program.expr_kind(base), ExprKind::Name { .. }) {
            return None;
        }
        let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
        let decl = *self.program.decl(id);
        if decl.kind != DeclKind::Variable
            || self.program.scope_of(decl.scope).kind != ScopeKind::Block
            || !self.plain_operator_body()
            || !self.program.list(args).all(|arg| {
                matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_)))))
            })
        {
            return None;
        }
        let row = match self.program.node(decl.ty?) {
            TypeNode::Array(..) if to.place == Place::Object => to.ty,
            TypeNode::Auto if self.is_open(to.ty) => {
                let Written::Value(init) = decl.init else { return None };
                let ExprKind::New { ty, size: Some(_), .. } = self.program.expr_kind(init) else { return None };
                let TypeNode::Array(..) = self.program.node(ty) else { return None };
                self.resolve(ty)
            }
            _ => return None,
        };
        let TyKind::Array(element, Some(_)) = self.types.kind(row.id) else { return None };
        self.number_of(element).map(|_| row)
    }

    pub(super) fn assign_value(&mut self, expr: ExprId, op: Op, target: ExprId, value: ExprId) -> Value {
        let to = self.value(target, Use { written: true, assigned: op == Op::Assign, ..Use::default() });
        let from = self.value(value, wanting(to.ty));
        if op == Op::Assign && (self.refuse_arms(target) || self.refuse_index(target)) {
            return Value::UNKNOWN;
        }
        let assigned = op == Op::Assign && self.checks_index_use() && self.is_class_value(&to) && !self.is_open(to.ty);
        if self.refuse_index_for(if assigned { from.ty } else { to.ty }, value) {
            return Value::UNKNOWN;
        }
        let at = self.start(expr);
        let list = matches!(self.program.expr_kind(target), ExprKind::Binary { op: Op::Comma, .. });
        if op == Op::Assign && list && to.ty.id != QTy::INT64.id && self.refuses_several(value) {
            return Value::UNKNOWN;
        }
        let before = self.reports.len();
        let is_method = matches!(self.types.kind(to.ty.id), TyKind::Functions(_))
            && matches!(self.program.expr_kind(target), ExprKind::Member { .. });
        if op == Op::Assign || is_method || self.is_of_new_object(&to) {
            if let Some(kind) = self.no_target(target, &to) {
                let fit = Fit::other(at, kind, to.ty);
                self.settle(fit);
                return Value::UNKNOWN;
            }
        }
        self.check_write(&to, at);
        if self.reports.len() > before {
            return Value::UNKNOWN;
        }
        if op == Op::Assign && to.ty == QTy::INT32 && !self.unread_indexes.is_empty() && self.assigned_map_field(target)
        {
            return Value::UNKNOWN;
        }
        if op == Op::PlusAssign && self.updated_offset(target, &to, &from) {
            return Value::UNKNOWN;
        }
        if op == Op::PlusAssign && self.number_of(from.ty).is_some() && self.updated_arm(target, &to) {
            return Value::UNKNOWN;
        }
        if op != Op::Assign {
            self.compound(op, &to, &from, at);
        } else {
            if self.refuse_erasure(to.ty, value) {
                return Value::UNKNOWN;
            }
            let fit = self.assigned(&to, &from, value, at);
            let checked = matches!(&fit, Fit::Bad { at, problem: Problem::VoidValue, .. } if *at == self.start(value))
                && from.ty == QTy::VOID
                && from.shape == Shape::Call
                && self.defined_results(value)
                && self.numeric_element(target, &to);
            self.settle_body(fit, checked);
        }
        if self.reports.len() > before {
            return Value::UNKNOWN;
        }
        if matches!(self.types.kind(to.ty.id), TyKind::Class(Owner::Script(_), _)) {
            let own = self.operators(op, to.ty, Some(from.ty));
            if own.list.iter().any(|one| one.decl.is_some()) {
                return match self.declared_operator(op, &to, Some(&from)) {
                    Outcome::Yes(ty) => self.value_of(ty, Shape::Computed),
                    Outcome::No if op == Op::Assign && self.program.extent == Extent::Whole => {
                        if let Some(param) = self.unbound_copy(&own, &to, &from) {
                            self.report(at, Problem::BindTemporary { to: param }, &[from]);
                        }
                        Value::UNKNOWN
                    }
                    _ => Value::UNKNOWN,
                };
            }
        }
        Value::object(to.ty, Shape::Computed)
    }

    fn unbound_copy(&self, set: &Overloads, to: &Value, from: &Value) -> Option<QTy> {
        let [one] = &set.list[..] else { return None };
        if !one.on_object || one.templates != 0 || to.ty.id != from.ty.id || from.place == Place::Object {
            return None;
        }
        let made = matches!(self.program.expr_kind(from.expr?), ExprKind::Construct { .. } | ExprKind::Call { .. });
        if !made || self.is_open(to.ty) {
            return None;
        }
        let [param] = self.types.signature(one.signature).params[..] else { return None };
        let (class, binding) = self.types.referred(param);
        (binding == Some(Binding::Lvalue) && !class.constant && class.id == to.ty.id).then_some(param)
    }

    pub(super) fn refuse_target(&mut self, target: &Value, at: u32) {
        let fit = Fit::other(at, &NO_TARGET, target.ty);
        self.settle(fit);
    }

    /// `A{1}.x`
    pub(super) fn is_of_new_object(&self, value: &Value) -> bool {
        let Some(ExprKind::Member { base, arrow: false, .. }) = value.expr.map(|expr| self.program.expr_kind(expr))
        else {
            return false;
        };
        value.place == Place::Moved
            && self.number_of(value.ty).is_some()
            && matches!(self.program.expr_kind(base), ExprKind::Construct { .. })
    }

    fn no_target(&self, target: ExprId, to: &Value) -> Option<&'static Kind> {
        let written = self.program.expr_kind(target);
        match (self.types.kind(to.ty.id), to.place, written) {
            (TyKind::Enum(_), Place::Temporary, ExprKind::Name { .. }) => Some(&NO_TARGET),
            (TyKind::Null | TyKind::Array(..), _, ExprKind::Literal(_)) => Some(&NO_TARGET),
            (TyKind::Number(_), Place::Moved, ExprKind::Member { base, arrow: false, .. })
                if !to.ty.constant
                    && matches!(self.program.expr_kind(base), ExprKind::Call { .. } | ExprKind::Construct { .. }) =>
            {
                Some(&NO_TARGET)
            }
            (TyKind::Functions(_), _, ExprKind::Name { .. } | ExprKind::Member { .. }) => Some(&FUNCTION_TARGET),
            _ => None,
        }
    }

    pub(super) fn assignment_problem(&mut self, to: QTy, from: &Value, value: ExprId) -> Option<Problem> {
        match self.assigned(&Value::object(to, Shape::Computed), from, value, 0) {
            Fit::Bad { problem, .. } => Some(problem),
            _ => None,
        }
    }

    /// `m.find("a")->second = "x"` compiles for a number.
    fn is_behind_library_arrow(&mut self, value: &Value) -> bool {
        let Some(ExprKind::Member { base, arrow: true, .. }) = value.expr.map(|expr| self.program.expr_kind(expr))
        else {
            return false;
        };
        let object = self.value(base, Use::default()).ty;
        matches!(self.types.kind(self.types.referred(object).0.id), TyKind::Class(Owner::Library(_), _))
    }

    pub(super) fn has_no_bases_or_conversions(&mut self, ty: QTy) -> bool {
        self.has_no_conversions(ty) && matches!(self.bases(ty), Answer::Yes(bases) if bases.is_empty())
    }

    fn refuses_handle_assignment(&mut self, to: &Value, from: &Value) -> bool {
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(to.ty.id) else { return false };
        let TyKind::Class(Owner::Library(source), _) = self.types.kind(from.ty.id) else { return false };
        if to.shape != Shape::Name
            || from.shape != Shape::Name
            || !self.in_plain_function()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
            || !self.library.refuses(k, &format!("=:{}", self.library.type_name(source)))
        {
            return false;
        }
        let set = self.operators(Op::Assign, to.ty, Some(from.ty));
        let [one] = set.list[..] else { return false };
        let [param] = self.types.signature(one.signature).params[..] else { return false };
        let (own, binding) = self.types.referred(param);
        one.on_object
            && one.templates == 0
            && binding.is_some()
            && own.id == to.ty.id
            && self.convert(from, own.without_const(), Init::Copy).is_no()
    }

    fn refuses_container_assignment(&mut self, to: &Value, from: &Value) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(to.ty.id) else { return false };
        if to.shape == Shape::Name && self.is_of(to.ty, "std::vector") {
            let TyKind::Pointer(of) = self.types.kind(from.ty.id) else { return false };
            return self.number_of(of).is_some()
                && self.types.args(args)[..] == [of]
                && to.expr.is_some_and(|expr| self.is_local(expr))
                && from
                    .expr
                    .is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::New { size: Some(_), .. }))
                && self.plain_operator_body();
        }
        if to.shape != Shape::Name || !matches!(from.shape, Shape::Name | Shape::Literal) || self.is_open(from.ty) {
            return false;
        }
        let name = self.library.type_name(k);
        let other = self.is_of(from.ty, "std::vector") || self.is_of(from.ty, "json_value");
        match name {
            "std::map" | "std::shared_ptr" | "std::unique_ptr" => return other,
            "std::array" | "std::deque" | "std::list" | "std::set" | "std::unordered_set" | "std::unordered_map"
            | "std::weak_ptr" => {}
            _ => return false,
        }
        match self.types.kind(from.ty.id) {
            TyKind::Number(Number::Int32 | Number::Int64) => !self.is_zero_literal(from),
            TyKind::Enum(Owner::Script(_)) => true,
            TyKind::Null => name != "std::weak_ptr",
            TyKind::Array(of, _) => from.shape == Shape::Literal && self.number_of(of) == Some(Number::Char),
            TyKind::Pointer(of) => self.is_script_class(of),
            TyKind::Class(Owner::Script(_), _) => self.has_no_bases_or_conversions(from.ty),
            _ => other || self.is_of(from.ty, "std::string") || self.is_of(from.ty, "vec3"),
        }
    }

    fn list_through_call(&self, to: &Value, items: List) -> bool {
        if to.shape != Shape::Call
            || to.place != Place::Object
            || to.ty.constant
            || items.len() < 2
            || !self.checks_index_use()
        {
            return false;
        }
        if !self.in_plain_function() {
            let (Some(id), Some(class)) = (self.context.function, self.context.class) else { return false };
            let owner = self.program.decl(class);
            let function = self.program.decl(id);
            if self.context.arguments.is_some()
                || self.context.lambda.is_some()
                || function.kind != DeclKind::Constructor
                || !function.templates.is_empty()
                || function.constraint.is_some()
                || self.program.scope_of(owner.scope).kind != ScopeKind::File
                || !owner.templates.is_empty()
                || owner.arguments.is_some()
            {
                return false;
            }
        }
        let Some(ExprKind::Call { callee, args }) = to.expr.map(|id| self.program.expr_kind(id)) else { return false };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return false };
        let &[method] = self.program.path(path) else { return false };
        let Some(receiver) = self.values[base.0 as usize] else { return false };
        let TyKind::Class(_, parts) = self.types.kind(receiver.ty.id) else { return false };
        if receiver.ty.constant
            || receiver.place != Place::Object
            || !matches!(receiver.shape, Shape::Name | Shape::Field)
            || method.args.is_some()
            || self.types.args(parts)[..] != [to.ty]
        {
            return false;
        }
        let vector = self.is_of(receiver.ty, "std::vector");
        let known = match (self.program.tokens.names.text(method.name), args.len()) {
            ("at", 1) => {
                vector
                    && self.program.list::<ExprId>(args).all(|index| {
                        self.values[index.0 as usize].and_then(|v| self.number_of(v.ty)).is_some_and(|n| !n.is_float())
                    })
            }
            ("front" | "back", 0) => vector || self.is_of(receiver.ty, "std::list"),
            _ => false,
        };
        let TyKind::Class(_, parts) = self.types.kind(to.ty.id) else { return false };
        known
            && (self.is_of(to.ty, "std::vector") || self.is_of(to.ty, "std::pair"))
            && !self.lacks_arguments(to.ty)
            && self.types.args(parts).iter().all(|&part| self.number_of(part).is_some())
            && self.program.list(items).all(|item| {
                matches!(
                    self.program.expr_kind(item),
                    ExprKind::Literal(_) | ExprKind::Cast { .. } | ExprKind::Name { .. } | ExprKind::Member { .. }
                )
            })
    }

    fn separate_pair_values(&mut self, to: QTy, items: List) -> bool {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return false };
        let &[of] = &self.types.args(args)[..] else { return false };
        let TyKind::Class(_, parts) = self.types.kind(of.id) else { return false };
        if !self.is_of(of, "std::pair") || self.types.args(parts)[..] != [QTy::INT32, QTy::INT32] {
            return false;
        }
        if !self.program.list(items).all(|item| {
            matches!(self.program.expr_kind(item), ExprKind::Literal(Literal::Number(Number::Int32, Some(_))))
        }) {
            return false;
        }
        let set = self.constructors(to);
        set.complete
            && !set.list.is_empty()
            && set.list.iter().all(|one| {
                let signature = self.types.signature(one.signature);
                signature.params.len() < items.len()
                    && (!signature.variadic
                        || matches!(&signature.params[..], &[tag] if self.is_of(tag, "std::in_place_t")))
            })
    }

    fn assigned(&mut self, to: &Value, from: &Value, value: ExprId, at: u32) -> Fit {
        if from.shape == Shape::Literal
            && self.number_of(from.ty).is_some()
            && (self.is_open(to.ty) || matches!(self.types.kind(to.ty.id), TyKind::Array(..)))
        {
            if let Some(row) = to.expr.and_then(|target| self.assigned_row(target, to)) {
                return Fit::other(at, &ARRAYS, row);
            }
            if self.is_open(to.ty) {
                if let Some(target) = to.expr.and_then(|expr| self.copied_enumerator(expr)) {
                    return self.one(target, value, Init::Assign);
                }
            }
        }
        if self.is_open(to.ty) {
            if let Some(ExprKind::Unary { op: Op::Star, value: base, .. }) =
                to.expr.map(|id| self.program.expr_kind(id))
            {
                let Some(operand) = self.values[base.0 as usize] else { return Fit::Unknown };
                if operand.shape == Shape::Name
                    && self.number_of(operand.ty).is_some_and(|n| !n.is_float() && n != Number::Bool)
                    && !operand.ty.constant
                    && self.is_local(base)
                    && from.shape == Shape::Name
                    && self.is_local(value)
                    && self.is_script_class(from.ty)
                    && self.plain_operator_body()
                    && self.has_no_bases_or_conversions(from.ty)
                {
                    return self.one(operand.ty, value, Init::Assign);
                }
            }
            return Fit::Unknown;
        }
        let target = to.ty.without_const();
        if let ExprKind::Braces { items, designated: false } = self.program.expr_kind(value) {
            if self.list_through_call(to, items) {
                return Fit::other(self.start(value), &LIST_THROUGH_CALL, target);
            }
            if items.len() == 2
                && to.shape == Shape::Name
                && to.expr.is_some_and(|expr| self.is_local(expr))
                && self.is_of(target, "std::optional")
                && self.in_plain_function()
                && self.checks_index_use()
                && self.separate_pair_values(target, items)
            {
                return self.no_constructor(target, 2, self.start(value));
            }
            if items.len() == 1 && to.shape == Shape::Name && self.is_of(target, "std::map") && self.in_plain_function()
            {
                if let Some(Found::Decl(id)) = to.expr.map(|expr| self.program.found(expr, &self.library)) {
                    let declared = self.declared(id);
                    if self.program.decl(id).kind == DeclKind::Parameter
                        && self.types.referred(declared) == (target, Some(Binding::Lvalue))
                    {
                        let entry = ExprId(self.program.lists[items.start as usize]);
                        if let bad @ Fit::Bad { .. } = self.map_entry(target, entry, true) {
                            return bad;
                        }
                    }
                }
            }
        }
        if self.listed_map_of_pointers(target, value) {
            return Fit::other(at, &MAP_OF_POINTERS, target);
        }
        if self.is_of(target, "std::filesystem::file_t") {
            return Fit::other(at, &ONE_FILE, target);
        }
        if self.is_of(target, "json_value") && self.in_plain_function() && self.program.extent == Extent::Whole {
            let refused = match (to.shape, from.shape, self.types.kind(from.ty.id)) {
                (Shape::Name, Shape::Name, TyKind::Pointer(of)) => {
                    self.is_script_class(of) && self.has_no_bases_or_conversions(of)
                }
                (Shape::Name, _, _) => self.is_of(from.ty, "color") && self.has_no_conversions(from.ty),
                (Shape::Index, Shape::Name, TyKind::Class(Owner::Library(k), args)) => {
                    self.library.type_name(k) == "std::optional"
                        && self.types.args(args).first().is_some_and(|&of| self.number_of(of) == Some(Number::Int64))
                }
                _ => false,
            };
            if refused {
                return Fit::bad(at, Problem::Convert { how: Init::Assign, from: from.ty, to: target }, *from);
            }
        }
        let unsigned = matches!(self.number_of(from.ty), Some(Number::Uint32 | Number::Uint64));
        if unsigned && from.shape != Shape::Literal && self.is_of(target, "json_value") {
            return Fit::other(at, &UNSIGNED_JSON, from.ty);
        }
        let function = matches!(self.types.kind(from.ty.id), TyKind::Functions(_));
        if to.shape == Shape::Index && function && self.number_of(target).is_some() {
            return Fit::Unknown;
        }
        let is_text = from.shape == Shape::Literal && matches!(self.types.kind(from.ty.id), TyKind::Array(..));
        if is_text && self.number_of(target).is_some() && self.is_behind_library_arrow(to) {
            return Fit::Unknown;
        }
        match self.types.kind(to.ty.id) {
            TyKind::Array(..) if self.is_open(from.ty) => return Fit::Unknown,
            TyKind::Array(..) => {
                return match self.types.kind(from.ty.id) {
                    TyKind::Array(..) => Fit::other(at, &ARRAYS, target),
                    TyKind::Braces(_) => Fit::other(at, &ARRAYS, target),
                    _ => Fit::Unknown,
                };
            }
            TyKind::Class(..) => {}
            TyKind::Enum(_) if !matches!(to.shape, Shape::Name | Shape::Field) => return Fit::Unknown,
            _ => return self.one(target, value, Init::Assign),
        }
        let fit = self.one(target, value, Init::Assign);
        if !matches!(fit, Fit::Fits(_))
            && (self.refuses_container_assignment(to, from) || self.refuses_handle_assignment(to, from))
        {
            return Fit::bad(at, Problem::Convert { how: Init::Assign, from: from.ty, to: target }, *from);
        }
        let pointers = self.is_owner(target) && self.is_owner(from.ty) && from.place != Place::Object;
        let settled = from.ty.id == QTy::VOID.id
            || pointers
            || self.is_known_refusal(from, target, None, Init::Assign)
            || self.refuses_value(target, from, Init::Assign);
        if !matches!(fit, Fit::Bad { .. }) || settled {
            return fit;
        }
        let set = self.operators(Op::Assign, target, Some(from.ty));
        let args = [*to, *from];
        match self.choose(&set, Call { object: None, explicit: &[], args: &args, how: Init::Argument }) {
            Choice::One { .. } | Choice::Ambiguous | Choice::Const => Fit::Fits(Rank::User),
            _ if set.complete => fit,
            _ => Fit::Unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::syntax::Span;
    use crate::model::testing::Bench;

    impl Bench {
        fn values(&mut self, count: usize) -> Vec<ExprId> {
            let kind = ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(1))));
            (0..count).map(|_| self.expr(kind)).collect()
        }

        fn braces(&mut self, items: &[ExprId]) -> ExprId {
            let items = self.typer.program.add_list(items.iter().copied());
            self.expr(ExprKind::Braces { items, designated: false })
        }

        fn named(&mut self, name: &str, value: ExprId) -> ExprId {
            let name = self.symbol(name);
            self.expr(ExprKind::Designated { name, value })
        }

        fn fill(&mut self, ty: &str, items: &[ExprId]) -> Vec<String> {
            let to = self.ty(ty);
            self.typer.reports.clear();
            self.typer.initialise(to, items, Init::Braces, 0);
            self.messages()
        }
    }

    fn points() -> Bench {
        let mut bench = Bench::new();
        let point = bench.class("P");
        bench.field(point, "x", "int32");
        bench.field(point, "y", "int32");
        let line = bench.class("L");
        bench.field(line, "a", "int32[2]");
        bench.field(line, "n", "int32");
        bench
    }

    #[test]
    fn list_arguments_are_implicit_even_when_the_constructor_is_explicit() {
        use crate::model::typer::call::tests::messages_of_instances as messages;

        for text in [
            "struct A { A(int32 n) { } }; void f() { std::vector<A> a{1, 2}; }",
            "void f(int32* first, int32* last) { std::vector<int32> a{first, last}; }",
            "void f(std::vector<int32> row) { std::vector<std::vector<int32>> rows{2, row}; }",
            "void f(std::vector<int32> row) { std::vector<std::vector<int32>> rows{row, row}; }",
        ] {
            assert!(messages(text).is_empty(), "{text}");
        }
        let text = "std::vector<int16> samples = std::vector<int16>{std::make_shared<int64>(8), int16(0)};";
        assert_eq!(messages(text), ["no overload of `std::vector<int16>` takes arguments of these types"]);
    }

    #[test]
    fn lists_hold_no_more_than_their_fields() {
        let mut bench = points();
        let items = bench.values(4);
        assert!(bench.fill("P", &items[..2]).is_empty() && bench.fill("P", &[]).is_empty());
        assert_eq!(bench.fill("P", &items[..3]), ["3 values for `P`, which takes 2"]);
        assert_eq!(bench.fill("int32", &items[..2]), ["2 values for `int32`, which takes 1"]);
        assert_eq!(bench.fill("int32[2]", &items[..3]), ["3 values for `int32[2]`, which takes 2"]);
    }

    #[test]
    fn inner_braces_may_be_left_out() {
        let mut bench = points();
        let items = bench.values(4);
        assert!(bench.fill("L", &items[..3]).is_empty());
        let inner = bench.braces(&items[..1]);
        assert!(bench.fill("L", &[inner, items[1]]).is_empty());
        assert_eq!(bench.fill("L", &[inner, items[1], items[2]]), ["3 values for `L`, which takes 2"]);
        let full = bench.braces(&items[..3]);
        assert_eq!(bench.fill("L", &[full]), ["3 values for `int32[2]`, which takes 2"]);
    }

    #[test]
    fn one_inner_list_is_not_the_outer_one() {
        let mut bench = points();
        let rows = bench.class("R");
        bench.field(rows, "cells", "int32[2]");
        let items = bench.values(2);
        let inner = bench.braces(&items);
        assert!(bench.fill("R", &[inner]).is_empty());
        assert_eq!(bench.fill("R", &[inner, items[0]]), ["2 values for `R`, which takes 1"]);
    }

    #[test]
    fn named_fields() {
        let mut bench = points();
        let items = bench.values(3);
        let (x, y, z) = (bench.named("x", items[0]), bench.named("y", items[1]), bench.named("z", items[2]));
        assert!(bench.fill("P", &[x, y]).is_empty() && bench.fill("P", &[y]).is_empty());
        assert_eq!(bench.fill("P", &[y, x]), ["`.x` must stand in the order of the fields"]);
        assert_eq!(bench.fill("P", &[z]), ["`P` has no field `z`"]);
        assert_eq!(bench.fill("P", &[x, items[1]]).len(), 1);
    }

    #[test]
    fn open_types_and_unlisted_members_stay_silent() {
        let mut bench = points();
        let items = bench.values(3);
        assert!(bench.fill("what", &items).is_empty());
        let scope = bench.typer.program.decl(DeclId(0)).inner.expect("a class");
        bench.typer.program.scopes[scope.0 as usize].unsure = true;
        assert!(bench.fill("P", &items).is_empty());
    }

    #[test]
    fn some_variables_need_a_value() {
        let mut bench = Bench::new();
        let name = bench.symbol("n");
        let constant = QTy::INT32.with_const(true);
        let reference = bench.ty("int32&");
        for ty in [QTy::INT32, constant, reference] {
            bench.typer.default_init(ty, name, 0);
        }
        assert_eq!(
            bench.messages(),
            ["`n` is const and needs an initializer", "`n` is a reference and needs an initializer"]
        );
    }

    #[test]
    fn only_pointers_are_deleted() {
        let mut bench = Bench::new();
        let value = bench.values(1)[0];
        let expr = bench.typer.program.expr(ExprKind::Delete { value, array: false }, Span::default());
        bench.typer.grow();
        bench.typer.value(expr, Use::default());
        assert_eq!(bench.messages(), ["`int32` is not a pointer, so it cannot be deleted"]);
    }
}

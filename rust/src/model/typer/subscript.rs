use super::operator::{is_stored, Converted};
use super::{Answer, Call, Candidate, Choice, Init, Overloads, Place, Shape, Typer, Use, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{Access, Extent, Live};
use crate::model::syntax::{ExprId, ExprKind, List, Literal};
use crate::model::types::{Binding, Number, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

static NO_HASH: Kind = Kind {
    rule: "operand",
    text: "{type} has no `std::hash`, so it cannot be a key here",
    live: &[Live::Always],
    silent: None,
};

static SINGLE_INDEX: Kind = Kind {
    rule: "operand",
    text: "`[]` passes one index, but `operator[]` on {type} requires two",
    live: &[Live::Always],
    silent: None,
};

enum Check {
    Always,
    WhereRead,
    Never,
}

impl Typer {
    pub(super) fn index_value(&mut self, expr: ExprId, base: ExprId, args: List, usage: Use) -> Value {
        self.unread_indexes.remove(&expr);
        let object = self.value(base, Use::default());
        let indexes = self.arguments(args, false);
        if self.is_open(object.ty) {
            return Value::UNKNOWN;
        }
        let at = self.start(base);
        let Some(index) = indexes.last() else { return Value::UNKNOWN };
        if index.expr.is_some_and(|expr| self.refuse_arms(expr)) {
            return Value::UNKNOWN;
        }
        // `m[a[1.5]] += 1` binds the key of a map.
        if let Some(key) = index.expr.filter(|_| !self.has_bound_key(object.ty)) {
            self.refuse_index(key);
        }
        if matches!(self.types.kind(object.ty.id), TyKind::Pointer(_)) {
            self.refuse_index(base);
        }
        if index.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Opaque)) {
            return Value::UNKNOWN;
        }
        if self.is_class_value(&object) {
            return self.class_element(expr, &object, &indexes, usage, at);
        }
        if matches!(self.types.kind(object.ty.id), TyKind::Functions(_)) {
            self.report(at, Problem::NoSubscript { base: object.ty }, &[object, *index]);
            return Value::UNKNOWN;
        }
        let ty = self.decayed_type(object.ty);
        match self.types.kind(ty.id) {
            TyKind::Pointer(of) => self.pointed_element(expr, &object, of, index, usage),
            TyKind::Number(_) | TyKind::Enum(_)
                if !self.may_be_address(index) && (is_stored(&object) || self.number_of(ty).is_some()) =>
            {
                self.report(at, Problem::NoSubscript { base: object.ty }, &[object, *index]);
                Value::UNKNOWN
            }
            _ => Value::UNKNOWN,
        }
    }

    fn may_be_address(&self, value: &Value) -> bool {
        self.is_open(value.ty)
            || matches!(self.types.kind(value.ty.id), TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Class(..))
    }

    fn has_bound_key(&self, ty: QTy) -> bool {
        self.is_of(ty, "std::map") || self.is_of(ty, "std::unordered_map")
    }

    pub(super) fn checks_index_use(&self) -> bool {
        self.program.extent == Extent::Whole && !self.context.behind_return && self.context.live == Live::Always
    }

    fn pointed_element(&mut self, expr: ExprId, object: &Value, of: QTy, index: &Value, usage: Use) -> Value {
        let at = self.start(expr);
        let bound = usage.address || usage.wanted.is_some_and(|to| self.types.referred(to).1.is_some());
        if bound
            && self.checks_index_use()
            && self.number_of(of).is_some()
            && matches!(self.types.kind(object.ty.id), TyKind::Array(..))
        {
            if let Some(row) = object.expr {
                self.refuse_index(row);
            }
        }
        if of.id == TyId::VOID {
            if usage.written {
                return Value::UNKNOWN;
            }
            self.report(at, Problem::NoSubscript { base: object.ty }, &[*object, *index]);
            return Value::UNKNOWN;
        }
        if matches!(self.types.kind(of.id), TyKind::Function(_)) {
            return Value::UNKNOWN;
        }
        if self.is_index(index).is_no() {
            let problem = Problem::Subscript { base: object.ty, index: index.ty, written: usage.assigned };
            if self.context.this.is_some()
                && self.context.function.is_none()
                && self.is_script_class(index.ty)
                && matches!(self.converted_operand(index), Converted::One(_))
            {
                self.defer_field_operand(at, problem);
            }
            match self.index_check(object, of, index, usage) {
                Check::Always => {
                    self.report(at, problem, &[*object, *index]);
                    return Value::UNKNOWN;
                }
                Check::WhereRead => {
                    self.unread_indexes.insert(expr, (problem, [*object, *index]));
                }
                Check::Never => {}
            }
        }
        let is_array = matches!(self.types.kind(object.ty.id), TyKind::Array(..));
        let temporary = is_array && object.place != Place::Object;
        let ty = self.types.reference(of, if temporary { Binding::Rvalue } else { Binding::Lvalue });
        self.value_of(ty, Shape::Index)
    }

    /// The compiler takes any type for the index in `&a[k]`, `int32& r = a[k];`, `a[k][1]` and `grid[1][k] += 1`.
    fn index_check(&self, object: &Value, of: QTy, index: &Value, usage: Use) -> Check {
        let scoped = matches!(self.types.kind(index.ty.id), TyKind::Enum(_));
        let in_row = object.shape == Shape::Index && matches!(self.types.kind(object.ty.id), TyKind::Array(..));
        let of_class = matches!(self.types.kind(of.id), TyKind::Class(..));
        let of_row = matches!(self.types.kind(of.id), TyKind::Array(..));
        let never = if self.is_class_value(object) {
            scoped
        } else if self.checks_index_use()
            && self.is_script_class(of)
            && (usage.address || usage.written && !usage.assigned && scoped)
        {
            return Check::WhereRead;
        } else if usage.address {
            true
        } else if usage.assigned {
            of_class && in_row
        } else {
            usage.written && (scoped || of_row || in_row && !of_class)
        };
        let always = self.is_class_value(object) || of_class || usage.written && !usage.assigned;
        match (never, always) {
            (true, _) => Check::Never,
            (false, true) => Check::Always,
            (false, false) => Check::WhereRead,
        }
    }

    pub(super) fn refuse_index(&mut self, expr: ExprId) -> bool {
        if self.unread_indexes.is_empty() {
            return false;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Conditional { yes, no, .. } => {
                let refused = self.refuse_index(yes);
                return self.refuse_index(no) || refused;
            }
            ExprKind::Binary { op: Op::Comma, right, .. }
                if self.checks_index_use()
                    && self.values[expr.0 as usize].is_some_and(|value| !self.is_open(value.ty)) =>
            {
                return self.refuse_index(right);
            }
            _ => {}
        }
        if let Some((problem, operands)) = self.unread_indexes.remove(&expr) {
            return self.report(self.start(expr), problem, &operands);
        }
        let ExprKind::Index { args, .. } = self.program.expr_kind(expr) else { return false };
        let key = self.program.list::<ExprId>(args).last();
        key.is_some_and(|key| self.refuse_index(key))
    }

    pub(super) fn refuse_index_for(&mut self, to: QTy, expr: ExprId) -> bool {
        if self.unread_indexes.contains_key(&expr) && self.is_of(self.types.referred(to).0, "std::string") {
            let value = self.value(expr, Use::default());
            if matches!(self.types.kind(value.ty.id), TyKind::Pointer(of) if of.constant && self.number_of(of) == Some(Number::Char))
            {
                return self.refuse_index(expr);
            }
        }
        let reads = matches!(self.types.kind(to.id), TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_))
            || to.id == TyId::VOID && self.checks_index_use();
        reads && self.refuse_index(expr)
    }

    pub(super) fn read_array_index(&mut self, expr: ExprId) -> bool {
        let Some((Problem::Subscript { .. }, [base, index])) = self.unread_indexes.get(&expr) else { return false };
        base.shape == Shape::Name
            && matches!(self.types.kind(base.ty.id), TyKind::Array(_, Some(_)))
            && index.shape == Shape::Name
            && matches!(self.types.kind(index.ty.id), TyKind::Number(Number::Float64) | TyKind::Enum(Owner::Script(_)))
            && self.plain_operator_body()
            && self.refuse_index(expr)
    }

    fn is_index(&mut self, index: &Value) -> Answer<()> {
        if self.is_open(index.ty) {
            return Answer::Unknown;
        }
        match self.types.kind(index.ty.id) {
            TyKind::Number(number) if number.is_float() => Answer::No,
            TyKind::Number(_) => Answer::Yes(()),
            TyKind::Enum(owner) => match self.is_scoped(owner) {
                Some(true) => Answer::No,
                Some(false) => Answer::Yes(()),
                None => Answer::Unknown,
            },
            TyKind::Class(..) => match self.converted_operand(index) {
                Converted::Nothing => Answer::No,
                Converted::One(inner)
                    if !self.context.behind_return
                        && self.program.extent == Extent::Whole
                        && self.is_script_class(index.ty)
                        && self.conversions(index.ty).list.len() == 1
                        && matches!(self.types.kind(inner.ty.id), TyKind::Number(_) | TyKind::Enum(_)) =>
                {
                    self.is_index(&inner)
                }
                _ => Answer::Unknown,
            },
            _ => Answer::Unknown,
        }
    }

    fn key_problem(&mut self, object: &Value, index: &Value, written: bool) -> Option<Problem> {
        let key = self.key_of(object.ty)?;
        if self.is_script_class(index.ty) {
            return if key.id == index.ty.id { self.unusable_key(object.ty) } else { None };
        }
        let scoped = matches!(self.types.kind(key.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true));
        let refused = scoped && written && self.is_of(object.ty, "std::map") && self.number_of(index.ty).is_some();
        refused.then_some(Problem::Subscript { base: object.ty, index: index.ty, written })
    }

    /// None as well for a container with an order or a hash of its own.
    pub(super) fn key_of(&self, container: QTy) -> Option<QTy> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(container.id) else { return None };
        let held = match self.library.type_name(k) {
            "std::set" | "std::unordered_set" => 1,
            "std::map" | "std::unordered_map" => 2,
            _ => return None,
        };
        let args = self.types.args(args);
        args.first().filter(|_| args.len() == held).map(|key| key.without_const())
    }

    pub(super) fn unusable_key(&mut self, container: QTy) -> Option<Problem> {
        let key = self.key_of(container).filter(|&key| self.is_script_class(key) && !self.is_open(key))?;
        if self.is_of(container, "std::set") || self.is_of(container, "std::map") {
            if self.program.tokens.names.find("less").is_some() {
                return None;
            }
            let one = Value::object(key.with_const(true), Shape::Computed);
            let refused = self.operator(Op::Less, &one, Some(&one)).is_no();
            return refused.then_some(Problem::Operand { op: Op::Less, left: key, right: Some(key) });
        }
        let parts = Parts { types: [Some(key), None], ..Parts::default() };
        let own_hash = self.program.tokens.names.find("hash").is_some();
        (!own_hash).then_some(Problem::Other { kind: &NO_HASH, parts })
    }

    fn fixed_index(&mut self, object: &Value, set: &Overloads) -> bool {
        let [one] = &set.list[..] else { return false };
        let Some((class, args)) = self.class_of(object.ty) else { return false };
        set.complete
            && object.shape == Shape::Name
            && args.is_empty()
            && self.program.decl(class).templates.is_empty()
            && self.program.bases_of(class).is_empty()
            && one.on_object
            && one.templates == 0
            && self.fixed_signature(one.signature)
            && !self.is_constrained(one)
            && one.decl.is_some_and(|id| {
                let method = self.program.decl(id);
                method.body.is_some() && method.access == Access::Public && !self.program.scope_of(method.scope).unsure
            })
            && self.plain_operator_body()
            && self.has_no_conversions(object.ty)
    }

    fn class_element(&mut self, expr: ExprId, object: &Value, indexes: &[Value], usage: Use, at: u32) -> Value {
        let changed = usage.written && !usage.assigned;
        let mut update = false;
        let set = self.operators(Op::Index, object.ty, None);
        let index = indexes[indexes.len() - 1];
        let problem = if set.list.is_empty() {
            if !set.complete || !self.is_answered(object, "index") {
                return Value::UNKNOWN;
            }
            match self.converted_operand(object) {
                Converted::Nothing => Problem::NoSubscript { base: object.ty },
                Converted::One(inner) => match self.types.kind(inner.ty.id) {
                    TyKind::Pointer(of) => return self.pointed_element(expr, object, of, &index, usage),
                    TyKind::Number(_) if !self.may_be_address(&index) => Problem::NoSubscript { base: object.ty },
                    _ => return Value::UNKNOWN,
                },
                Converted::Unknown => return Value::UNKNOWN,
            }
        } else {
            if let Some(problem) = self.key_problem(object, &index, usage.written) {
                self.report(at, problem, &[*object, index]);
                return Value::UNKNOWN;
            }
            // `v[1, 2]` is `v[2]`.
            let first = if self.is_of(object.ty, "std::vector") { indexes.len() - 1 } else { 0 };
            let call = Call { object: Some(object), explicit: &[], args: &indexes[first..], how: Init::Argument };
            let passed = self.decayed_type(index.ty);
            match self.choose(&set, call) {
                Choice::One { result, candidate } => {
                    if indexes.len() == 2
                        && !usage.address
                        && !changed
                        && indexes.iter().all(|v| v.shape == Shape::Literal && v.ty == QTy::INT32)
                        && self.fixed_index(object, &set)
                    {
                        let sig = self.types.signature(candidate.signature);
                        if sig.required == 2 && sig.params[..] == [QTy::INT64; 2] {
                            let parts = Parts { types: [Some(object.ty), None], ..Parts::default() };
                            self.report(at, Problem::Other { kind: &SINGLE_INDEX, parts }, &[*object, index]);
                        }
                    }
                    self.need_instance(&set, &candidate, call);
                    let made = self.types.referred(result).0;
                    if self.is_of(object.ty, "std::map") || self.is_of(object.ty, "std::unordered_map") {
                        if let Some(ty) = self.unmade(made) {
                            self.report(at, Problem::NoDefault { ty }, &[*object, index]);
                            return Value::UNKNOWN;
                        }
                    }
                    return self.value_of(result, Shape::Index);
                }
                // `m[1] += 1` compiles for a const map.
                Choice::Const if changed => {
                    if set.complete && indexes.len() == 1 && self.reads_const_element(object, &index, &set) {
                        let problem = Problem::ConstCall { base: object.ty, name: Symbol::operator(Op::Index) };
                        self.unread_indexes.insert(expr, (problem, [*object, index]));
                    }
                    return Value::UNKNOWN;
                }
                Choice::Const if set.complete => {
                    Problem::ConstCall { base: object.ty, name: Symbol::operator(Op::Index) }
                }
                Choice::Argument { candidate, to, .. }
                    if to == QTy::INT32
                        && !usage.written
                        && !usage.address
                        && indexes.len() == 1
                        && index.expr.is_some_and(|expr| {
                            matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
                        })
                        && self.types.signature(candidate.signature).result == QTy::INT32
                        && self.fixed_index(object, &set) =>
                {
                    Problem::Subscript { base: object.ty, index: index.ty, written: false }
                }
                // `s["a"]` compiles for an own `operator[](int64)`.
                Choice::Argument { .. } | Choice::Nothing
                    if self.is_script_class(object.ty) && matches!(self.types.kind(passed.id), TyKind::Pointer(_)) =>
                {
                    return Value::UNKNOWN;
                }
                Choice::Argument { candidate, to, .. }
                    if index.ty.id == TyId::NULL
                        && index.shape == Shape::Literal
                        && indexes.len() == 1
                        && set.complete
                        && set.list.len() == 1
                        && candidate.on_object
                        && candidate.templates == 0
                        && !self.is_constrained(&candidate)
                        && matches!(self.types.kind(to.id), TyKind::Enum(owner @ Owner::Script(_)) if self.is_scoped(owner) == Some(true))
                        && self.plain_operator_body()
                        && candidate.decl.is_some_and(|id| {
                            let method = self.program.decl(id);
                            method.body.is_some() && !self.program.scope_of(method.scope).unsure
                        })
                        && self.is_script_class(object.ty)
                        && self.has_no_conversions(object.ty) =>
                {
                    Problem::Subscript { base: object.ty, index: index.ty, written: usage.assigned }
                }
                Choice::Argument { candidate, to, .. }
                    if usage.address
                        && self.plain_operator_body()
                        && set.complete
                        && set.list.len() == 1
                        && indexes.len() == 1
                        && candidate.on_object
                        && candidate.templates == 0
                        && self.fixed_signature(candidate.signature)
                        && !self.is_constrained(&candidate)
                        && candidate.decl.is_some_and(|id| self.program.decl(id).body.is_some())
                        && object.shape == Shape::Name
                        && matches!(self.types.kind(object.ty.id), TyKind::Class(Owner::Script(id), _)
                            if self.program.decl(id).templates.is_empty() && self.program.bases_of(id).is_empty())
                        && matches!(
                            self.types.referred(to),
                            (_, None) | (QTy { constant: true, .. }, Some(Binding::Lvalue))
                        )
                        && self.refuses_read_key(object, &index, to) =>
                {
                    Problem::Subscript { base: object.ty, index: index.ty, written: false }
                }
                Choice::Argument { to, .. }
                    if set.complete
                        && indexes.len() == 1
                        && !usage.assigned
                        && !usage.address
                        && !self.context.behind_return
                        && self.refuses_read_key(object, &index, to) =>
                {
                    let problem = Problem::Subscript { base: object.ty, index: index.ty, written: false };
                    self.defer_field_operand(self.start(expr), problem);
                    self.unread_indexes.insert(expr, (problem, [*object, index]));
                    return Value::UNKNOWN;
                }
                Choice::Nothing
                    if changed && indexes.len() == 1 && self.refused_map_update(expr, object, &index, &set) =>
                {
                    update = true;
                    Problem::Subscript { base: object.ty, index: index.ty, written: false }
                }
                Choice::Argument { .. } | Choice::Nothing if self.takes_any_index(object, &index, &set, usage) => {
                    return Value::UNKNOWN;
                }
                Choice::Argument { .. } | Choice::Nothing if set.complete => {
                    Problem::Subscript { base: object.ty, index: index.ty, written: usage.assigned }
                }
                _ => return Value::UNKNOWN,
            }
        };
        if self.report(at, problem, &[*object, index]) && update {
            self.direct_updates.insert(at);
        }
        Value::UNKNOWN
    }

    fn refused_map_update(&mut self, expr: ExprId, object: &Value, index: &Value, set: &Overloads) -> bool {
        let TyKind::Pointer(of) = self.types.kind(index.ty.id) else { return false };
        let Some(key) = self.key_of(object.ty) else { return false };
        let integer = |ty| matches!(self.number_of(ty), Some(Number::Int32 | Number::Int64));
        !object.ty.constant
            && object.place == Place::Object
            && object.shape == Shape::Name
            && index.shape == Shape::Name
            && self.has_bound_key(object.ty)
            && integer(key)
            && integer(of)
            && set.complete
            && set.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.library.is_some()
                    && one.on_object
                    && matches!(sig.params[..], [param] if self.types.referred(param).0.id == key.id)
                    && integer(self.types.referred(sig.result).0)
            })
            && matches!(self.scalar_update(expr), Some(Op::PlusAssign | Op::MinusAssign))
    }

    fn reads_const_element(&mut self, object: &Value, index: &Value, set: &Overloads) -> bool {
        if !object.ty.constant
            || object.shape != Shape::Name
            || !matches!(index.shape, Shape::Literal | Shape::Name)
            || !self.number_of(index.ty).is_some_and(|n| !n.is_float())
            || !self.plain_operator_body()
        {
            return false;
        }
        if self.is_of(object.ty, "std::map") {
            return self.key_of(object.ty).is_some_and(|key| key.id == index.ty.id);
        }
        let [one] = &set.list[..] else { return false };
        let sig = self.types.signature(one.signature);
        one.on_object
            && one.templates == 0
            && !self.is_constrained(one)
            && matches!(sig.params[..], [ty] if ty.id == index.ty.id)
            && self.number_of(self.types.referred(sig.result).0).is_some()
            && one.decl.is_some_and(|id| self.program.decl(id).body.is_some())
            && self.is_script_class(object.ty)
            && self.has_no_conversions(object.ty)
    }

    fn refuses_read_key(&mut self, object: &Value, index: &Value, to: QTy) -> bool {
        if self.program.extent != Extent::Whole || !self.is_script_class(object.ty) || !is_stored(index) {
            return false;
        }
        let key = self.types.referred(to).0;
        let scoped = |ty| matches!(self.types.kind(ty), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true));
        let refused = match self.types.kind(index.ty.id) {
            TyKind::Null => matches!(self.number_of(key), Some(Number::Int32 | Number::Int64)) || scoped(key.id),
            TyKind::Number(Number::Int32 | Number::Int64) => {
                !self.is_zero_literal(index) && self.is_of(key, "std::string")
            }
            TyKind::Enum(_) => scoped(index.ty.id) && self.is_of(key, "std::string"),
            _ => false,
        };
        refused && self.has_no_conversions(object.ty)
    }

    /// `v[pointer] = 1`, and for an own `operator[](const std::string&)` also `s[1] = 1`.
    fn takes_any_index(&self, object: &Value, index: &Value, set: &Overloads, usage: Use) -> bool {
        let is_number = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Enum(_));
        if !self.is_script_class(object.ty) {
            let changed = usage.written && !usage.assigned;
            let TyKind::Pointer(of) = self.types.kind(index.ty.id) else { return false };
            if !self.has_bound_key(object.ty) {
                return true;
            }
            let Some(key) = self.key_of(object.ty) else { return changed };
            let scoped = matches!(self.types.kind(key.id), TyKind::Enum(owner) if self.is_scoped(owner) == Some(true));
            let integer = matches!(self.number_of(of), Some(Number::Int32 | Number::Int64));
            return changed && !(integer && (scoped || self.is_of(key, "std::string")));
        }
        let takes_number = |one: &Candidate| {
            let params = &self.types.signature(one.signature).params;
            params.first().is_some_and(|&param| is_number(self.types.referred(param).0))
        };
        index.ty.id == TyId::NULL || is_number(index.ty) && !set.list.iter().all(takes_number)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::{DeclKind, Flags, Program};
    use crate::model::testing::Bench;

    fn bench() -> Bench {
        let mut bench = Bench::new();
        bench.declare(DeclKind::Enum, "E", Program::FILE);
        let scoped = bench.declare(DeclKind::Enum, "K", Program::FILE);
        bench.typer.program.decls[scoped.0 as usize].flags = Flags::SCOPED;
        bench.class("S");
        let flag = bench.class("Y");
        let scope = bench.typer.program.decl(flag).inner.expect("a class");
        bench.callable(DeclKind::Conversion, "<conversion>", scope, "bool ()", Flags::CONST);
        let class = bench.class("G");
        let scope = bench.typer.program.decl(class).inner.expect("a class");
        bench.callable(DeclKind::Operator(Op::Index), "operator[]", scope, "int32& (int32)", Flags::default());
        bench
    }

    impl Bench {
        fn index_type(&mut self, base: (&str, Shape), index: &str) -> String {
            let (base, index) = (self.object(base.0, base.1), self.object(index, Shape::Name));
            let [base, index] = [base, index].map(|value| {
                let expr = self.expr(ExprKind::This);
                self.typer.remember(expr, value);
                expr
            });
            let args = self.typer.program.add_list([index]);
            let expr = self.expr(ExprKind::Index { base, args });
            let value = self.typer.value(expr, Use::default());
            self.typer.refuse_index(expr);
            self.typer.spell(value.ty)
        }
    }

    #[test]
    fn elements() {
        let mut bench = bench();
        assert_eq!(bench.index_type(("int32[4]", Shape::Name), "int64"), "int32");
        assert_eq!(bench.index_type(("const S*", Shape::Field), "E"), "const S");
        assert_eq!(bench.index_type(("int32[2][3]", Shape::Name), "bool"), "int32[2]");
        assert_eq!(bench.index_type(("G", Shape::Name), "float64"), "int32");
        assert_eq!(bench.index_type(("what", Shape::Name), "S"), "?");
        assert!(bench.messages().is_empty());
    }

    #[test]
    fn temporary_arrays_and_slices() {
        let mut bench = bench();
        let array = bench.temporary("int32[3]");
        let base = bench.expr(ExprKind::This);
        bench.typer.remember(base, array);
        let one = ExprKind::Literal(crate::model::syntax::Literal::Number(crate::model::types::Number::Int32, None));
        for (index, wanted) in [(one, ("int32", Place::Moved)), (ExprKind::Opaque, ("?", Place::Temporary))] {
            let index = bench.expr(index);
            let args = bench.typer.program.add_list([index]);
            let expr = bench.expr(ExprKind::Index { base, args });
            let value = bench.typer.value(expr, Use::default());
            assert_eq!((bench.typer.spell(value.ty).as_str(), value.place), wanted);
        }
    }

    #[test]
    fn indexes_count_where_the_element_is_read() {
        let mut bench = bench();
        let [array, index] = ["int32[4]", "K"].map(|ty| {
            let (value, expr) = (bench.object(ty, Shape::Name), bench.expr(ExprKind::This));
            bench.typer.remember(expr, value);
            expr
        });
        let changed = Use { written: true, ..Use::default() };
        for usage in [Use::default(), Use { address: true, ..Use::default() }, changed] {
            let args = bench.typer.program.add_list([index]);
            let expr = bench.expr(ExprKind::Index { base: array, args });
            let value = bench.typer.value(expr, usage);
            assert_eq!(bench.typer.spell(value.ty), "int32");
            assert!(bench.messages().is_empty());
            assert_eq!(bench.typer.refuse_index(expr), usage == Use::default());
            bench.typer.reports.clear();
        }
    }

    #[test]
    fn wrong_subscripts() {
        let mut bench = bench();
        bench.index_type(("int32*", Shape::Name), "const char*");
        bench.index_type(("G", Shape::Name), "const char*");
        bench.index_type(("G", Shape::Name), "int32*");
        assert!(bench.messages().is_empty());
        bench.index_type(("int32*", Shape::Name), "float64");
        bench.index_type(("int32*", Shape::Name), "S");
        bench.index_type(("int32*", Shape::Name), "K");
        bench.index_type(("int32", Shape::Call), "int32");
        bench.index_type(("E", Shape::Field), "int32");
        bench.index_type(("K", Shape::Call), "int32");
        bench.index_type(("void*", Shape::Name), "int32");
        bench.index_type(("S", Shape::Name), "int32");
        bench.index_type(("Y", Shape::Name), "int32");
        bench.index_type(("G", Shape::Name), "S");
        bench.index_type(("const G", Shape::Name), "int32");
        assert_eq!(
            bench.messages(),
            [
                "`float64` cannot be an index into `int32*`",
                "`S` cannot be an index into `int32*`",
                "`K` cannot be an index into `int32*`",
                "`int32` has no `[]`",
                "`E` has no `[]`",
                "`void*` has no `[]`",
                "`S` has no `[]`",
                "`Y` has no `[]`",
                "`S` cannot be an index into `G`",
                "`operator[]` is not a const method, but the object is `const G`",
            ]
        );
    }
}

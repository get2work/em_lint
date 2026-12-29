use super::operator::{is_plain, is_stored, is_stored_or_called};
use super::{Answer, Init, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{Flags, Live};
use crate::model::syntax::{CastKind, ExprId, ExprKind, TypeNodeId};
use crate::model::types::{Number, Owner, QTy, TyId, TyKind};
use crate::model::words::Op;

fn sure(proven: bool) -> Answer<()> {
    if proven {
        Answer::No
    } else {
        Answer::Unknown
    }
}

static BITS_OR_VALUE: Kind = Kind {
    rule: "convert",
    text: "`reinterpret_cast` cannot turn {type} into {type2}; use `std::bit_cast` for its bits or `static_cast` for its value",
    live: &[Live::Always],
    silent: None,
};
static PLUS_LAMBDA: Kind = Kind {
    rule: "convert",
    text: "`reinterpret_cast` cannot turn a lambda with unary `+` into `int64`; use a named function",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static ONLY_VALUE: Kind = Kind {
    rule: "convert",
    text: "`reinterpret_cast` cannot turn {type} into {type2}; use `static_cast` for its value",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn cast_value(&mut self, expr: ExprId, kind: CastKind, ty: TypeNodeId, value: ExprId) -> Value {
        let to = self.resolve(ty);
        let wanted = (!self.is_open(to)).then_some(to);
        let from = self.value(value, Use { wanted, ..Use::default() });
        if self.refuse_index_for(to, value) {
            return Value::UNKNOWN;
        }
        if !self.context.behind_return
            && kind == CastKind::Reinterpret
            && self.number_of(to) == Some(Number::Int64)
            && self.is_plus_lambda(value)
        {
            let problem = Problem::Other { kind: &PLUS_LAMBDA, parts: Parts::default() };
            self.defer_field_operand(self.start(expr), problem);
            self.report(self.start(expr), problem, &[from]);
            return Value::UNKNOWN;
        }
        if matches!(kind, CastKind::Static | CastKind::Plain) && self.refuse_erasure(to, value) {
            return Value::UNKNOWN;
        }
        if self.cast(&from, to, kind).is_no() {
            let problem = self.cast_problem(&from, to, kind);
            let late = match (kind, self.number_of(to)) {
                (CastKind::Static, Some(Number::Int64)) => matches!(self.types.kind(from.ty.id), TyKind::Functions(_)),
                (CastKind::Reinterpret, Some(number)) if from.shape == Shape::Call && !number.is_float() => {
                    self.number_of(from.ty).is_some_and(Number::is_float)
                        || number == Number::Int64 && self.is_of(from.ty, "std::string")
                }
                _ => false,
            };
            if late {
                self.defer_field_operand(self.start(expr), problem);
            }
            let checked = kind == CastKind::Reinterpret
                && matches!(from.shape, Shape::Name | Shape::Literal)
                && self.number_of(from.ty).is_some_and(Number::is_float)
                && self.number_of(to).is_some_and(|number| !number.is_float());
            let at = self.start(expr);
            let before = self.reports.len();
            if self.report_body(at, problem, &[from], checked) && checked && from.shape == Shape::Literal {
                if let Some(body) = self.local_accessor(at) {
                    self.reports[before].local = Some(crate::base::LocalCheck::AccessorLiteral(body));
                }
            }
            return Value::UNKNOWN;
        }
        self.value_of(to, Shape::Cast)
    }

    fn is_plus_lambda(&mut self, expr: ExprId) -> bool {
        let ExprKind::Unary { op: Op::Plus, value, .. } = self.program.expr_kind(expr) else { return false };
        let ExprKind::Lambda(id) = self.program.expr_kind(value) else { return false };
        !self.has_captures(id) && self.closure(id).yes().is_some()
    }

    pub fn cast(&mut self, from: &Value, to: QTy, kind: CastKind) -> Answer<()> {
        if self.is_open(from.ty) || self.is_open(to) {
            return Answer::Unknown;
        }
        if to.id == TyId::VOID {
            return Answer::Yes(());
        }
        let source = self.decayed_type(from.ty);
        if source.id == to.id && kind != CastKind::Const {
            return Answer::Yes(());
        }
        let to_handle = matches!(self.types.kind(to.id), TyKind::Number(Number::Int64));
        if matches!(self.types.kind(source.id), TyKind::Closure(_)) && to_handle {
            return Answer::No;
        }
        match kind {
            CastKind::Static if !self.context.behind_return && self.refuses_record_cast(from, to) => Answer::No,
            CastKind::Static | CastKind::Plain if self.refuses_value(to, from, Init::Direct) => Answer::No,
            CastKind::Static | CastKind::Plain => match self.convert(from, to, Init::Cast(kind)) {
                Answer::Yes(_) => Answer::Yes(()),
                Answer::No => Answer::No,
                Answer::Unknown => self.static_cast(from, source, to, kind == CastKind::Plain),
            },
            CastKind::Reinterpret => self.reinterpret_cast(from, source, to),
            CastKind::Const => match self.types.kind(to.id) {
                TyKind::Number(_) | TyKind::Enum(_) | TyKind::Class(..) => Answer::No,
                _ => Answer::Unknown,
            },
            CastKind::Dynamic => self.dynamic_cast(source, to),
        }
    }

    /// Going down needs a virtual function in the class that is cast.
    fn dynamic_cast(&mut self, source: QTy, to: QTy) -> Answer<()> {
        let behind = |typer: &Typer, ty: QTy| match typer.types.kind(typer.types.referred(ty).0.id) {
            TyKind::Pointer(to) => to,
            _ => typer.types.referred(ty).0,
        };
        let (own, wanted) = (behind(self, source), behind(self, to));
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(own.id) else { return Answer::Unknown };
        let goes_up = self.is_script_class(wanted) && !self.relation(own, wanted).is_no();
        if goes_up || !matches!(self.is_virtual(own), Answer::Yes(false)) {
            return Answer::Unknown;
        }
        let (mut open, mut met) = (vec![(own, class)], HashSet::default());
        while let Some((ty, class)) = open.pop() {
            if self.program.decl(class).flags.has(Flags::INTERFACE) {
                return Answer::Unknown;
            }
            let Answer::Yes(bases) = self.bases(ty) else { return Answer::Unknown };
            for (base, ..) in bases {
                let TyKind::Class(Owner::Script(class), _) = self.types.kind(base.id) else { return Answer::Unknown };
                if met.insert(base.id) {
                    open.push((base, class));
                }
            }
        }
        Answer::No
    }

    fn static_cast(&mut self, from: &Value, source: QTy, to: QTy, plain: bool) -> Answer<()> {
        match (self.types.kind(source.id), self.types.kind(to.id)) {
            (TyKind::Functions(set), TyKind::Number(Number::Int64)) if !plain && !self.context.behind_return => {
                let set = self.types.set(set);
                let [one] = &set.list[..] else { return Answer::Unknown };
                let defined = one.decl.is_some_and(|id| self.program.decl(id).body.is_some());
                sure(set.complete && one.templates == 0 && !one.on_object && defined)
            }
            (TyKind::Pointer(_), TyKind::Number(Number::Bool)) => Answer::Yes(()),
            (TyKind::Pointer(_), TyKind::Number(Number::Int64 | Number::Uint64)) if plain => Answer::Yes(()),
            (TyKind::Pointer(of), TyKind::Number(_)) if !self.is_function(of) => sure(is_stored_or_called(from)),
            (TyKind::Number(number), TyKind::Pointer(_)) if !plain || number.is_float() => sure(is_stored(from)),
            (TyKind::Pointer(own), TyKind::Pointer(wanted)) if !plain => {
                let is_void = own.id == TyId::VOID || wanted.id == TyId::VOID;
                let drops_const = own.constant && !wanted.constant;
                let related = own.id == wanted.id || is_void;
                let taken = from
                    .expr
                    .is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Unary { op: Op::Amp, .. }));
                let strange = self.are_numbers(own, wanted) || self.are_strangers(own, wanted);
                sure((is_stored(from) || taken) && if related { drops_const } else { strange })
            }
            _ => Answer::Unknown,
        }
    }

    fn is_negative_literal(&self, value: &Value) -> bool {
        let literal = |expr| matches!(self.program.expr_kind(expr), ExprKind::Literal(_));
        value.expr.is_some_and(|expr| {
            matches!(self.program.expr_kind(expr), ExprKind::Unary { op: Op::Minus, value, .. } if literal(value))
        })
    }

    fn cast_problem(&self, from: &Value, to: QTy, kind: CastKind) -> Problem {
        let (Some(own), Some(wanted)) = (self.number_of(from.ty), self.number_of(to)) else {
            return Problem::Cast { from: from.ty, to };
        };
        if kind != CastKind::Reinterpret || own.is_float() == wanted.is_float() {
            return Problem::Cast { from: from.ty, to };
        }
        let kind = if own.bits() == wanted.bits() { &BITS_OR_VALUE } else { &ONLY_VALUE };
        Problem::Other { kind, parts: Parts { types: [Some(from.ty.without_const()), Some(to)], ..Parts::default() } }
    }

    fn reinterpret_cast(&mut self, from: &Value, source: QTy, to: QTy) -> Answer<()> {
        let proven = is_plain(from);
        match (self.types.kind(source.id), self.types.kind(to.id)) {
            (TyKind::Void, TyKind::Number(_)) if from.shape == super::Shape::Call => Answer::No,
            (TyKind::Number(own), TyKind::Number(wanted)) => {
                let floating = own.is_float() && !wanted.is_float();
                let called = from.shape == Shape::Call && !self.context.behind_return;
                sure(is_stored(from) || floating && (called || self.is_negative_literal(from)))
            }
            (TyKind::Number(number), TyKind::Pointer(_)) if number.is_float() => sure(proven),
            (TyKind::Pointer(of), TyKind::Number(number)) if !self.is_function(of) => match number {
                Number::Int64 | Number::Uint64 => Answer::Yes(()),
                _ => sure(is_stored(from)),
            },
            (TyKind::Pointer(own), TyKind::Pointer(wanted)) if own.constant && !wanted.constant => {
                sure(is_stored(from) && (own.id == wanted.id || self.are_numbers(own, wanted)))
            }
            (TyKind::Class(..), TyKind::Number(Number::Int64)) if from.shape == Shape::Call => {
                sure(!self.context.behind_return && self.is_of(source, "std::string"))
            }
            (TyKind::Class(..), TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Class(..)) => sure(proven),
            (TyKind::Number(_) | TyKind::Pointer(_), TyKind::Class(..)) => sure(proven),
            _ => Answer::Unknown,
        }
    }

    fn are_strangers(&mut self, own: QTy, wanted: QTy) -> bool {
        self.is_script_class(own)
            && self.is_script_class(wanted)
            && self.relation(own, wanted).is_no()
            && self.relation(wanted, own).is_no()
    }

    fn are_numbers(&self, own: QTy, wanted: QTy) -> bool {
        self.number_of(own).is_some() && self.number_of(wanted).is_some()
    }

    pub(super) fn is_function(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Function(_))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::testing::Bench;

    impl Bench {
        fn cast_answer(&mut self, kind: CastKind, from: &str, to: &str) -> &'static str {
            let (from, to) = (self.object(from, Shape::Name), self.ty(to));
            match self.typer.cast(&from, to, kind) {
                Answer::Yes(()) => "yes",
                Answer::No => "no",
                Answer::Unknown => "?",
            }
        }
    }

    #[test]
    fn static_and_plain_casts() {
        let mut bench = Bench::new();
        for (from, to, named, plain) in [
            ("float64", "int32", "yes", "yes"),
            ("int32*", "bool", "yes", "yes"),
            ("int32*", "int64", "no", "yes"),
            ("const char*", "uint64", "no", "yes"),
            ("const char*", "int32", "no", "no"),
            ("int32*", "float64", "no", "no"),
            ("int32*", "void*", "yes", "yes"),
            ("float64", "int32*", "no", "no"),
            ("const int32*", "int32*", "no", "?"),
            ("int32", "int32*", "no", "?"),
            ("int32*", "int64*", "no", "?"),
            ("int32*", "uint32*", "no", "?"),
            ("int32", "void", "yes", "yes"),
            ("what", "int32", "?", "?"),
        ] {
            assert_eq!(bench.cast_answer(CastKind::Static, from, to), named, "static {from} to {to}");
            assert_eq!(bench.cast_answer(CastKind::Plain, from, to), plain, "plain {from} to {to}");
        }
    }

    #[test]
    fn reinterpret_and_const_casts() {
        let mut bench = Bench::new();
        bench.class("S");
        for (from, to, wanted) in [
            ("int32*", "int64", "yes"),
            ("int32*", "int32", "no"),
            ("int32", "int32", "yes"),
            ("int32", "int64", "no"),
            ("int64", "float64", "no"),
            ("float64", "int32*", "no"),
            ("S", "int64", "no"),
            ("const int32*", "int32*", "no"),
            ("const int32*", "int64*", "no"),
        ] {
            assert_eq!(bench.cast_answer(CastKind::Reinterpret, from, to), wanted, "{from} to {to}");
        }
        assert_ne!(bench.cast_answer(CastKind::Reinterpret, "int64", "int32*"), "no");
        assert_eq!(bench.cast_answer(CastKind::Const, "int64", "int64"), "no");
        assert_ne!(bench.cast_answer(CastKind::Const, "const int64", "int64&"), "no");
    }
}

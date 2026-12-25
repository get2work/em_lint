use super::operator::{is_stored, Converted};
use super::{Answer, Call, Choice, Init, Place, Shape, Typer, Use, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::Live;
use crate::model::syntax::{ExprId, ExprKind, List};
use crate::model::types::{Binding, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

static NO_HASH: Kind = Kind {
    rule: "operand",
    text: "{type} has no `std::hash`, so it cannot be a key here",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn index_value(&mut self, _expr: ExprId, base: ExprId, args: List, usage: Use) -> Value {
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
        if index.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::Opaque)) {
            return Value::UNKNOWN;
        }
        if self.is_class_value(&object) {
            return self.class_element(&object, &indexes, usage, at);
        }
        if matches!(self.types.kind(object.ty.id), TyKind::Functions(_)) {
            self.report(at, Problem::NoSubscript { base: object.ty }, &[object, *index]);
            return Value::UNKNOWN;
        }
        let ty = self.decayed_type(object.ty);
        match self.types.kind(ty.id) {
            TyKind::Pointer(of) => self.pointed_element(&object, of, index, usage, at),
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

    fn pointed_element(&mut self, object: &Value, of: QTy, index: &Value, usage: Use, at: u32) -> Value {
        if of.id == TyId::VOID {
            self.report(at, Problem::NoSubscript { base: object.ty }, &[*object, *index]);
            return Value::UNKNOWN;
        }
        if matches!(self.types.kind(of.id), TyKind::Function(_)) {
            return Value::UNKNOWN;
        }
        if self.is_index(index).is_no() {
            let problem = Problem::Subscript { base: object.ty, index: index.ty, written: usage.written };
            self.report(at, problem, &[*object, *index]);
            return Value::UNKNOWN;
        }
        let is_array = matches!(self.types.kind(object.ty.id), TyKind::Array(..));
        let temporary = is_array && object.place != Place::Object;
        let ty = self.types.reference(of, if temporary { Binding::Rvalue } else { Binding::Lvalue });
        self.value_of(ty, Shape::Index)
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

    fn class_element(&mut self, object: &Value, indexes: &[Value], usage: Use, at: u32) -> Value {
        let set = self.operators(Op::Index, object.ty, None);
        let index = indexes[indexes.len() - 1];
        let problem = if set.list.is_empty() {
            if !set.complete || !self.is_answered(object, "index") {
                return Value::UNKNOWN;
            }
            match self.converted_operand(object) {
                Converted::Nothing => Problem::NoSubscript { base: object.ty },
                Converted::One(inner) => match self.types.kind(inner.ty.id) {
                    TyKind::Pointer(of) => return self.pointed_element(object, of, &index, usage, at),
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
                Choice::Const if set.complete => {
                    Problem::ConstCall { base: object.ty, name: Symbol::operator(Op::Index) }
                }
                // `s["a"]` compiles for an own `operator[](int64)`.
                Choice::Argument { .. } | Choice::Nothing
                    if self.is_script_class(object.ty) && matches!(self.types.kind(passed.id), TyKind::Pointer(_)) =>
                {
                    return Value::UNKNOWN;
                }
                Choice::Argument { .. } | Choice::Nothing if set.complete => {
                    Problem::Subscript { base: object.ty, index: index.ty, written: usage.written }
                }
                _ => return Value::UNKNOWN,
            }
        };
        self.report(at, problem, &[*object, index]);
        Value::UNKNOWN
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

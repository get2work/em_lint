use std::cmp::Ordering;
use std::rc::Rc;

use super::{Answer, Place, Typer, Value};
use crate::model::program::{DeclId, Flags, Init};
use crate::model::types::{Binding, Candidate, QTy, SignatureId, TyKind};

struct Bound {
    first: u16,
    types: Vec<Option<QTy>>,
}

impl Bound {
    fn new(candidate: &Candidate) -> Bound {
        Bound { first: candidate.first, types: vec![None; candidate.templates.into()] }
    }
}

impl Typer {
    pub fn deduce(&mut self, candidate: &Candidate, explicit: &[QTy], args: &[Value]) -> Answer<SignatureId> {
        if candidate.templates == 0 {
            return if explicit.is_empty() { Answer::Yes(candidate.signature) } else { Answer::Unknown };
        }
        match self.deduced_arguments(candidate, explicit, args) {
            Answer::Yes(args) => Answer::Yes(self.types.substitute_signature(candidate.signature, &args)),
            Answer::No => Answer::No,
            Answer::Unknown => Answer::Unknown,
        }
    }

    pub(super) fn deduced_arguments(
        &mut self,
        candidate: &Candidate,
        explicit: &[QTy],
        args: &[Value],
    ) -> Answer<Vec<QTy>> {
        let parameters: Option<Vec<DeclId>> =
            candidate.decl.map(|decl| self.program.list(self.program.decl(decl).templates).collect());
        let is_pack = |typer: &Typer, decl: &DeclId| typer.program.decl(*decl).flags.has(Flags::PACK);
        if parameters.as_ref().is_some_and(|all| all.iter().any(|decl| is_pack(self, decl))) {
            return Answer::Unknown;
        }
        let mut bound = Bound::new(candidate);
        if explicit.len() > bound.types.len() {
            return if parameters.is_some() { Answer::No } else { Answer::Unknown };
        }
        for (place, &written) in bound.types.iter_mut().zip(explicit) {
            *place = Some(written);
        }
        let stated = self.arguments_of(&bound);
        let signature = Rc::clone(self.types.signature(candidate.signature));
        let mut unknown = false;
        for (&param, arg) in signature.params.iter().zip(args) {
            let param = self.types.substitute(param, &stated);
            if !self.types.is_generic(param) {
                unknown |= self.types.is_open(param);
                continue;
            }
            match self.deduce_from(param, arg, &mut bound) {
                Answer::Yes(()) => {}
                Answer::No => return Answer::No,
                Answer::Unknown if candidate.decl.is_none() && self.is_free_of(signature.result, param, &bound) => {}
                Answer::Unknown => unknown = true,
            }
        }
        if unknown {
            return Answer::Unknown;
        }
        if let Some(k) = bound.types.iter().position(Option::is_none) {
            let Some(&parameter) = parameters.as_ref().and_then(|all| all.get(k)) else { return Answer::Unknown };
            let decl = self.program.decl(parameter);
            let has_default = decl.ty.is_some() || decl.init != Init::None;
            return if has_default { Answer::Unknown } else { Answer::No };
        }
        Answer::Yes(self.arguments_of(&bound))
    }

    fn is_free_of(&mut self, result: QTy, param: QTy, bound: &Bound) -> bool {
        let TyKind::Parameter(k) = self.types.kind(self.types.referred(param).0.id) else { return false };
        let place = k.checked_sub(bound.first).and_then(|k| bound.types.get(usize::from(k)).copied().flatten());
        let is_array = place.is_some_and(|ty| matches!(self.types.kind(ty.id), TyKind::Array(..)));
        let without = (0..=k).map(|at| if at == k { QTy::VOID } else { self.types.id(TyKind::Parameter(at)).plain() });
        let without: Vec<QTy> = without.collect();
        is_array && !self.types.is_open(result) && self.types.substitute(result, &without) == result
    }

    fn arguments_of(&mut self, bound: &Bound) -> Vec<QTy> {
        let class = (0..bound.first).map(|_| None);
        class
            .chain(bound.types.iter().copied())
            .enumerate()
            .map(|(k, ty)| ty.unwrap_or_else(|| self.types.id(TyKind::Parameter(k as u16)).plain()))
            .collect()
    }

    fn deduce_from(&mut self, param: QTy, arg: &Value, bound: &mut Bound) -> Answer<()> {
        if self.types.is_open(arg.ty)
            || matches!(self.types.kind(arg.ty.id), TyKind::Braces(_) | TyKind::Functions(_) | TyKind::Function(_))
        {
            return Answer::Unknown;
        }
        let (pattern, binding) = self.types.referred(param);
        let own = |k: u16| k >= bound.first;
        let forwards = binding == Some(Binding::Rvalue)
            && !pattern.constant
            && matches!(self.types.kind(pattern.id), TyKind::Parameter(k) if own(k));
        let actual = match binding {
            None => self.decayed_type(arg.ty).without_const(),
            Some(_) if forwards && arg.place == Place::Object => self.types.reference(arg.ty, Binding::Lvalue),
            Some(_) if pattern.constant => arg.ty.without_const(),
            Some(_) => arg.ty,
        };
        let answer = self.unify(pattern.without_const(), actual, bound);
        let keeps_array = matches!(self.types.kind(self.types.referred(actual).0.id), TyKind::Array(..));
        match answer {
            Answer::Yes(()) if keeps_array => Answer::Unknown,
            other => other,
        }
    }

    fn unify(&mut self, pattern: QTy, actual: QTy, bound: &mut Bound) -> Answer<()> {
        if !self.types.is_generic(pattern) {
            return if self.types.is_open(pattern) || self.types.is_open(actual) {
                Answer::Unknown
            } else if pattern == actual {
                Answer::Yes(())
            } else {
                Answer::No
            };
        }
        match (self.types.kind(pattern.id), self.types.kind(actual.id)) {
            (_, TyKind::Unknown) => Answer::Unknown,
            (TyKind::Parameter(k), _) => {
                let Some(place) = k.checked_sub(bound.first).map(usize::from) else { return Answer::Unknown };
                if pattern.constant && !actual.constant {
                    return Answer::No;
                }
                let value = if pattern.constant { actual.without_const() } else { actual };
                match bound.types.get(place).copied() {
                    None => Answer::Unknown,
                    Some(None) => {
                        bound.types[place] = Some(value);
                        Answer::Yes(())
                    }
                    Some(Some(old)) if old == value => Answer::Yes(()),
                    Some(Some(old)) => {
                        let is_array = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Array(..));
                        let doubt = self.types.is_open(old) || self.types.is_open(value);
                        if doubt || (is_array(old) && is_array(value)) {
                            Answer::Unknown
                        } else {
                            Answer::No
                        }
                    }
                }
            }
            (TyKind::Pointer(inner), TyKind::Pointer(own)) => self.unify(inner, own.with_const(inner.constant), bound),
            (TyKind::Reference(inner, a), TyKind::Reference(own, b)) if a == b => self.unify(inner, own, bound),
            (TyKind::Class(a, wanted), TyKind::Class(b, own)) if a == b => {
                let (wanted, own) = (Rc::clone(self.types.args(wanted)), Rc::clone(self.types.args(own)));
                if wanted.len() != own.len() {
                    return Answer::Unknown;
                }
                self.unify_all(&wanted, &own, bound)
            }
            (TyKind::Class(..), TyKind::Class(..)) => match self.bases(actual) {
                Answer::Yes(bases) if bases.is_empty() => Answer::No,
                _ => Answer::Unknown,
            },
            (TyKind::Function(wanted), TyKind::Function(own)) => {
                let (wanted, own) = (Rc::clone(self.types.signature(wanted)), Rc::clone(self.types.signature(own)));
                if wanted.params.len() != own.params.len() || wanted.variadic != own.variadic {
                    return Answer::No;
                }
                match self.unify_all(&wanted.params, &own.params, bound) {
                    Answer::Yes(()) => self.unify(wanted.result, own.result, bound),
                    other => other,
                }
            }
            (TyKind::Class(..), TyKind::Array(..)) => Answer::No,
            (TyKind::Array(..), _) | (_, TyKind::Array(..) | TyKind::Closure(_) | TyKind::Delegate(_)) => {
                Answer::Unknown
            }
            _ => Answer::No,
        }
    }

    fn unify_all(&mut self, wanted: &[QTy], own: &[QTy], bound: &mut Bound) -> Answer<()> {
        let mut unknown = false;
        for (&wanted, &own) in wanted.iter().zip(own) {
            match self.unify(wanted, own, bound) {
                Answer::Yes(()) => {}
                Answer::No => return Answer::No,
                Answer::Unknown => unknown = true,
            }
        }
        if unknown {
            Answer::Unknown
        } else {
            Answer::Yes(())
        }
    }

    pub(super) fn more_specialized(&mut self, left: &Candidate, right: &Candidate, count: usize) -> Option<Ordering> {
        let fits_left = self.accepts(left, right, count)?;
        let fits_right = self.accepts(right, left, count)?;
        match (fits_left, fits_right) {
            (true, false) => Some(Ordering::Greater),
            (false, true) => Some(Ordering::Less),
            (true, true) => self.stricter_references(left, right, count),
            (false, false) => None,
        }
    }

    fn stricter_references(&self, left: &Candidate, right: &Candidate, count: usize) -> Option<Ordering> {
        let (left, right) = (self.types.signature(left.signature), self.types.signature(right.signature));
        let mut found = Ordering::Equal;
        for (&a, &b) in left.params.iter().zip(right.params.iter()).take(count) {
            let ((a, Some(own)), (b, Some(other))) = (self.types.referred(a), self.types.referred(b)) else { continue };
            let order = match (own, other) {
                (Binding::Lvalue, Binding::Rvalue) => Ordering::Less,
                (Binding::Rvalue, Binding::Lvalue) => Ordering::Greater,
                _ => b.constant.cmp(&a.constant),
            };
            if order != Ordering::Equal && found == order.reverse() {
                return None;
            }
            found = found.then(order);
        }
        (found != Ordering::Equal).then_some(found)
    }

    fn accepts(&mut self, general: &Candidate, special: &Candidate, count: usize) -> Option<bool> {
        let (wanted, own) =
            (Rc::clone(self.types.signature(general.signature)), Rc::clone(self.types.signature(special.signature)));
        let mut bound = Bound::new(general);
        for (&wanted, &own) in wanted.params.iter().zip(own.params.iter()).take(count) {
            let (wanted, own) = (self.types.referred(wanted).0, self.types.referred(own).0);
            match self.unify(wanted.without_const(), own.without_const(), &mut bound) {
                Answer::Yes(()) => {}
                Answer::No => return Some(false),
                Answer::Unknown => return None,
            }
        }
        Some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::{Decl, DeclKind, Program};
    use crate::model::testing::Bench;
    use crate::model::typer::Shape;
    use crate::model::types::{Named, Owner};
    use crate::model::words::Symbol;

    impl Bench {
        pub(in crate::model::typer) fn template_candidate(&mut self, name: &str, signature: &str) -> Candidate {
            self.class_if_missing("Box");
            self.class_if_missing("S");
            let decl = self.function(name, "void ()");
            let parameters = ["T", "U"].map(|name| {
                let name = self.symbol(name);
                self.typer.program.declare(Decl::new(DeclKind::TypeParameter, name, 0, Program::FILE))
            });
            let count = if signature.contains('U') { 2 } else { 1 };
            let list = self.typer.program.add_list(parameters.into_iter().take(count));
            self.typer.program.decls[decl.0 as usize].templates = list;
            self.typer.grow();
            let Typer { program, library, types, .. } = &mut self.typer;
            let class = |name: &str| {
                let symbol = program.tokens.names.find(name)?;
                let decl = program.scope_of(Program::FILE).named(symbol).next()?;
                Some(Named::Class(Owner::Script(decl)))
            };
            let ty = types.read(signature, &|name| match name {
                "T" => Some(Named::Type(TyKind::Parameter(0))),
                "U" => Some(Named::Type(TyKind::Parameter(1))),
                _ => class(name).or_else(|| library.type_named(name)),
            });
            let TyKind::Function(id) = types.kind(ty.id) else { panic!("no signature: {signature}") };
            Candidate { signature: id, templates: count as u16, ..self.typer.candidates(&[decl], &[]).list[0] }
        }

        fn class_if_missing(&mut self, name: &str) {
            let symbol: Symbol = self.symbol(name);
            if self.typer.program.scope_of(Program::FILE).named(symbol).next().is_none() {
                self.class(name);
            }
        }

        fn deduced_type(&mut self, signature: &str, args: &[Value]) -> String {
            let candidate = self.template_candidate("f", signature);
            match self.typer.deduce(&candidate, &[], args) {
                Answer::Yes(id) => {
                    let ty = self.typer.types.function_type(id);
                    self.typer.spell(ty)
                }
                Answer::No => "no".to_string(),
                Answer::Unknown => "?".to_string(),
            }
        }
    }

    #[test]
    fn deduces_from_the_arguments() {
        let mut bench = Bench::new();
        bench.template_candidate("first", "void (T)");
        let (int, real) = (bench.temporary("int32"), bench.temporary("float64"));
        let (object, fixed) = (bench.object("int32", Shape::Name), bench.object("const int32", Shape::Name));
        let (pointer, boxed) = (bench.temporary("const int32*"), bench.temporary("Box<S*>"));
        for (signature, args, wanted) in [
            ("T (const T&, const T&)", vec![int, real], "no"),
            ("T (const T&, const T&)", vec![int, fixed], "int32 (const int32&, const int32&)"),
            ("T (T&)", vec![fixed], "const int32 (const int32&)"),
            ("void (T&&)", vec![object], "void (int32&)"),
            ("void (T&&)", vec![int], "void (int32&&)"),
            ("void (T*)", vec![pointer], "void (const int32*)"),
            ("void (const T*)", vec![pointer], "void (const int32*)"),
            ("void (T*)", vec![int], "no"),
            ("T (Box<T>)", vec![boxed], "S* (Box<S*>)"),
            ("T (Box<T>)", vec![int], "no"),
            ("void (Box<T*>)", vec![boxed], "void (Box<S*>)"),
            ("U (T)", vec![int], "no"),
        ] {
            assert_eq!(bench.deduced_type(signature, &args), wanted, "{signature}");
        }
        let text = bench.literal(crate::model::syntax::Literal::Text { wide: false, length: 1 });
        assert_eq!(bench.deduced_type("void (T)", &[text]), "void (const char*)");
        let string = bench.object("std::string", Shape::Name);
        assert_eq!(bench.deduced_type("T (const T&, const T&)", &[string, text]), "no");
        let open = bench.temporary("what");
        assert_eq!(bench.deduced_type("T (const T&, const T&)", &[int, open]), "?");
        assert_eq!(bench.deduced_type("T (what*)", &[int]), "?");
    }

    #[test]
    fn written_arguments_come_first() {
        let mut bench = Bench::new();
        let candidate = bench.template_candidate("f", "U (T, U)");
        let args = [bench.temporary("int32"), bench.temporary("int8")];
        let explicit = [bench.ty("float64")];
        let Answer::Yes(id) = bench.typer.deduce(&candidate, &explicit, &args) else { panic!() };
        let ty = bench.typer.types.function_type(id);
        assert_eq!(bench.typer.spell(ty), "int8 (float64, int8)");
        assert!(bench.typer.deduce(&candidate, &[explicit[0]; 3], &args).is_no());
    }
}

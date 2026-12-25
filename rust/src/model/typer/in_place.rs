use super::init::PRIVATE;
use super::{Call, Choice, Init, Shape, Typer, Value};
use crate::model::problem::{Callee, Parts, Problem};
use crate::model::program::Access;
use crate::model::syntax::ExprKind;
use crate::model::types::{Candidate, Number, QTy, TyKind};
use crate::model::words::Symbol;

impl Typer {
    /// `std::make_unique<T>(...)`, `v.emplace_back(...)`: the arguments are handed on, so only what no conversion can
    /// repair is certain.
    pub(super) fn unfit_arguments(&mut self, made: QTy, args: &[Value]) -> Option<Problem> {
        let expands = |value: &Value| {
            value.expr.is_none_or(|expr| {
                matches!(self.program.expr_kind(expr), ExprKind::Expand(_) | ExprKind::Braces { .. })
            })
        };
        if self.is_open(made) || args.iter().any(expands) {
            return None;
        }
        let nothing =
            Problem::NoOverload { callee: Callee::Type(made), member: Symbol::NONE, given: args.len() as u16 };
        if !self.is_script_class(made) {
            return matches!(args, [one] if self.never_fits(one, made)).then_some(nothing);
        }
        let set = self.constructors(made);
        if let Some(ty) = self.unmade_base(made).filter(|_| args.is_empty()) {
            return Some(Problem::NoDefault { ty });
        }
        if set.list.is_empty() {
            let fields = self.aggregate(made).yes()?;
            let overfull = !fields.is_empty()
                && args.len() > fields.len()
                && fields.iter().copied().chain(args.iter().map(|arg| arg.ty)).all(|ty| self.number_of(ty).is_some());
            let most = fields.len() as u16;
            return overfull.then_some(Problem::TooMany { ty: made, given: args.len() as u16, most });
        }
        let plain = |one: &Candidate| one.templates == 0 && !self.types.signature(one.signature).variadic;
        if !set.complete || !set.list.iter().all(plain) {
            return None;
        }
        if let [one] = args {
            if self.is_open(one.ty) || !self.relation(one.ty, made).is_no() && self.is_script_class(one.ty) {
                return None;
            }
        }
        let call = Call { object: None, explicit: &[], args, how: Init::Argument };
        let choice = self.choose(&set, call);
        match choice {
            Choice::Count { .. } => self.choice_problem(&choice, Callee::Type(made), Symbol::NONE, call),
            Choice::One { candidate, .. } => {
                let decl = candidate.decl.filter(|&decl| self.program.decl(decl).access == Access::Private)?;
                let parts = Parts { types: [Some(made), None], ..Parts::default() };
                self.accessible(decl, made).is_no().then_some(Problem::Other { kind: &PRIVATE, parts })
            }
            Choice::Argument { .. } | Choice::Nothing => {
                let unfit = set.list.iter().all(|one| {
                    let signature = self.types.signature(one.signature).clone();
                    args.len() < signature.required.into()
                        || args.len() > signature.params.len()
                        || args.iter().zip(&signature.params).any(|(arg, &param)| self.never_fits(arg, param))
                });
                unfit.then_some(nothing)
            }
            _ => None,
        }
    }

    fn never_fits(&mut self, arg: &Value, to: QTy) -> bool {
        let to = self.types.referred(to).0;
        if self.is_open(arg.ty) || self.is_open(to) {
            return false;
        }
        let to_text = self.is_of(to, "std::string");
        let to_number = self.number_of(to).is_some_and(|number| number != Number::Bool);
        match self.types.kind(arg.ty.id) {
            TyKind::Array(..) => to_number && arg.shape == Shape::Literal,
            TyKind::Number(_) => to_text,
            TyKind::Class(..) if self.is_of(arg.ty, "std::string") => to_number,
            TyKind::Class(..) => {
                (to_text || to_number) && self.is_script_class(arg.ty) && self.has_no_conversions(arg.ty)
            }
            _ => false,
        }
    }
}

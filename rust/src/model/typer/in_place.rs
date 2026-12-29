use super::init::PRIVATE;
use super::{Call, Choice, Init, Shape, Typer, Value};
use crate::model::problem::{Callee, Parts, Problem};
use crate::model::program::Access;
use crate::model::syntax::ExprKind;
use crate::model::types::{Binding, Candidate, Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::Symbol;

impl Typer {
    /// `std::make_unique<T>(...)`, `v.emplace_back(...)`: the arguments are handed on, so only what no conversion can
    /// repair is certain.
    pub(super) fn unfit_arguments(&mut self, made: QTy, args: &[Value], has_expansion: bool) -> Option<Problem> {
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
            let aggregate = self.aggregate(made);
            if let [one] = args {
                if set.complete
                    && aggregate.is_no()
                    && self.is_script_class(one.ty)
                    && self.has_no_bases_or_conversions(one.ty)
                    && self.has_no_bases_or_conversions(made)
                    && self.relation(one.ty, made).is_no()
                {
                    return Some(nothing);
                }
            }
            let fields = aggregate.yes()?;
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
        let call = Call::constructor(args, Init::Direct);
        let choice = self.choose(&set, call);
        match choice {
            Choice::Count { .. } => self.choice_problem(&choice, Callee::Type(made), Symbol::NONE, call),
            Choice::One { candidate, .. } => {
                if (has_expansion || self.instances.element.is_some())
                    && (set.list.len() != 1 || args.iter().any(|arg| self.is_open(arg.ty)))
                {
                    return None;
                }
                let decl = candidate.decl.filter(|&decl| self.program.decl(decl).access == Access::Private)?;
                let parts = Parts { types: [Some(made), None], ..Parts::default() };
                self.accessible(decl, made).is_no().then_some(Problem::Other { kind: &PRIVATE, parts })
            }
            Choice::Argument { .. } | Choice::Nothing => self.refused_parameters(&set, args, false).then_some(nothing),
            _ => None,
        }
    }

    pub(super) fn unfit_forwarded(&mut self, made: QTy, call: Call, expanded: bool) -> Option<Problem> {
        let TyKind::Class(Owner::Library(_), parts) = self.types.kind(made.id) else { return None };
        let args = call.args;
        if self.is_open(made)
            || !(self.in_plain_function() || expanded && self.active_pack().is_some())
            || args.iter().any(|arg| {
                self.is_open(arg.ty) || arg.expr.is_none() || matches!(self.types.kind(arg.ty.id), TyKind::Braces(_))
            })
        {
            return None;
        }
        if let [one] = args {
            let TyKind::Array(element, Some(_)) = self.types.kind(one.ty.id) else { return None };
            self.number_of(element)?;
            let of = self.owned_class(made)?;
            let set = self.constructors(made);
            let pointer = set.list.iter().any(|candidate| {
                let [param] = self.types.signature(candidate.signature).params[..] else { return false };
                candidate.explicit && self.types.kind(param.id) == TyKind::Pointer(of)
            });
            if !set.complete || !pointer {
                return None;
            }
            let direct = Call::constructor(args, Init::Direct);
            return matches!(self.choose(&set, direct), Choice::Argument { .. } | Choice::Nothing)
                .then_some(Problem::NoOverload { callee: Callee::Type(made), member: Symbol::NONE, given: 1 });
        }
        let parts = self.types.args(parts).clone();
        if parts.len() < 2 || parts.len() != args.len() {
            return None;
        }
        let set = self.constructors(made);
        let takes = |(&param, &part): (&QTy, &QTy)| {
            self.types.referred(param) == (part.with_const(true), Some(Binding::Lvalue))
        };
        let by_parts = set.list.iter().any(|one| {
            let sig = self.types.signature(one.signature);
            one.templates == 0 && sig.params.len() == parts.len() && sig.params.iter().zip(parts.iter()).all(takes)
        });
        if !by_parts {
            return None;
        }
        self.unfit_components(made, args)
    }

    pub(super) fn unfit_entry(&mut self, set: &Overloads, call: Call) -> Option<Problem> {
        let container = call.object?.ty;
        let key = self.key_of(container)?;
        let TyKind::Class(_, fields) = self.types.kind(container.id) else { return None };
        if !call.explicit.is_empty() || !self.in_plain_function() || set.list.iter().any(|one| one.library.is_none()) {
            return None;
        }
        let (element, _) = self.list_element(container)?;
        let TyKind::Class(owner, parts) = self.types.kind(element.id) else { return None };
        if parts != fields || self.is_open(element) || key.id == element.id {
            return None;
        }
        if let [one] = set.list[..] {
            let signature = self.types.signature(one.signature);
            if signature.variadic && signature.params.is_empty() && call.args.len() == self.types.args(parts).len() {
                return self.unfit_components(element, call.args);
            }
        }
        let [entry] = call.args else { return None };
        let takes_entry = set.list.iter().any(|one| {
            let [param] = self.types.signature(one.signature).params[..] else { return false };
            let ty = self.types.referred(param).0;
            ty.id != key.id && matches!(self.types.kind(ty.id), TyKind::Class(class, _) if class == owner)
        });
        if !takes_entry || !set.complete {
            return None;
        }
        let values = match self.types.kind(entry.ty.id) {
            TyKind::Braces(expr) => {
                let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return None };
                self.arguments(items, false)
            }
            TyKind::Class(class, args) if class == owner => {
                self.types.args(args).iter().map(|&ty| self.value_of(ty, Shape::Field)).collect()
            }
            _ => return None,
        };
        if values.len() != self.types.args(parts).len() {
            return None;
        }
        self.unfit_components(element, &values)
    }

    fn unfit_components(&mut self, element: QTy, args: &[Value]) -> Option<Problem> {
        let set = self.constructors(element);
        self.refused_parameters(&set, args, true).then_some(Problem::NoOverload {
            callee: Callee::Type(element),
            member: Symbol::NONE,
            given: args.len() as u16,
        })
    }

    fn refused_parameters(&mut self, set: &Overloads, args: &[Value], components: bool) -> bool {
        if !set.complete {
            return false;
        }
        let mut refused = false;
        for one in set.list.iter() {
            let signature = self.types.signature(one.signature).clone();
            if signature.variadic {
                return false;
            }
            if signature.required as usize > args.len() || signature.params.len() < args.len() {
                continue;
            }
            if one.templates != 0
                || !args.iter().zip(&signature.params).any(|(arg, &to)| {
                    !(components && self.is_zero_literal(arg))
                        && self.never_fits(arg, to)
                        && self.argument_sequence(arg, to, Init::Argument).is_no()
                })
            {
                return false;
            }
            refused = true;
        }
        refused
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

#[cfg(test)]
mod tests {
    use crate::model::typer::call::tests::messages_of_instances as messages;

    #[test]
    fn fixed_construction_in_a_pack_instance() {
        for body in ["auto b = std::make_unique<Box>(1);", "std::vector<Box> v; v.emplace_back(1);"] {
            let text = format!(
                "class Box {{ Box(int32 x) {{ }} public: Box(int32 x, int32 y) {{ }} }};
                 template<class... A> void relay(A... a) {{ {body} }}
                 int64 main() {{ relay(1); return 0; }}"
            );
            assert_eq!(messages(&text), ["the constructor of `Box` for these values is private"], "{body}");
        }
    }

    #[test]
    fn expanded_construction_with_competing_overloads() {
        let head = "class Box { Box(int32 x, int64 y) { } public: Box(int64 x, int32 y) { } };
            template<class... A> void relay(A... a) { auto b = std::make_unique<Box>(1, a...); }";
        assert_eq!(messages(&format!("{head} int64 main() {{ relay(1); return 0; }}")), [""; 0]);
    }

    #[test]
    fn expanded_construction_uses_the_actual_argument_count() {
        let head = "struct Box { Box(int64 n) { } };
            template<class T, class... A> void relay(A&&... a) { auto b = std::make_unique<T>(std::forward<A>(a)...); }";
        let make = |args: &str| messages(&format!("{head} int64 main() {{ relay<Box>({args}); return 0; }}"));
        assert_eq!(make("1"), [""; 0]);
        assert_eq!(make("1, 2"), ["call to `Box` passes 2 argument(s), but it takes 1"]);
        assert_eq!(make(""), ["`Box` needs constructor arguments"]);
    }
}

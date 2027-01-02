mod templates;

use std::cmp::Ordering;
use std::ops::Range;
use std::rc::Rc;

use super::convert::Sequence;
use super::{Answer, Init, Place, Typer, Value};
use crate::base::HashMap;
use crate::model::library::LibraryName;
use crate::model::program::{DeclId, DeclKind, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::types::{Binding, Candidate, Overloads, Owner, QTy, Signature, TyKind};

pub(super) const LINEAR: usize = 8;
pub(super) const MOST: usize = 500;

/// Every other class of the host could be taken as a number, as `vec2` is by some functions.
const NEVER_NUMBERS: &[&str] = &["color", "frame_t", "json_value", "key_state_t", "window_info_t"];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Rank {
    Exact,
    Promotion,
    Standard,
    User,
    Ellipsis,
}

pub enum Choice {
    One { candidate: Candidate, result: QTy },
    Count { least: u16, most: Option<u16> },
    Argument { candidate: Candidate, index: u16, to: QTy },
    Const,
    Nothing,
    Ambiguous,
    Unknown,
}

#[derive(Clone, Copy)]
pub struct Call<'a> {
    pub object: Option<&'a Value>,
    pub explicit: &'a [QTy],
    pub args: &'a [Value],
    pub how: Init,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fit {
    Yes,
    No(Option<(u16, QTy)>),
    Unknown,
}

struct Trial {
    written: Candidate,
    completed: Candidate,
    fit: Fit,
    drops_const: bool,
    is_const: bool,
    is_compared: bool,
    /// The argument that the constraint of the template refuses.
    unsatisfied: Option<QTy>,
    sequences: Range<usize>,
}

impl Typer {
    /// For operators the left operand is `args[0]` and `object` is none, also for candidates with `on_object`.
    pub fn choose(&mut self, set: &Overloads, call: Call) -> Choice {
        self.rank_call(set, call, None).0
    }

    pub(super) fn rank_call(&mut self, set: &Overloads, call: Call, site: Option<ExprId>) -> (Choice, Option<DeclId>) {
        if set.list.len() > MOST {
            return (Choice::Unknown, None);
        }
        let (mut least, mut most) = (u16::MAX, Some(0));
        let mut skipped = false;
        let mut trials: Vec<Trial> = Vec::with_capacity(set.list.len());
        let mut sequences: Vec<Sequence> = Vec::new();
        let twins = self.twins(&set.list);
        for (k, one) in set.list.iter().enumerate() {
            if !call.explicit.is_empty() && one.templates == 0 {
                skipped = true;
                continue;
            }
            let twins = twins.get(k).map(|twins| &twins[..]);
            if self.is_repeated(&set.list, twins, k) {
                continue;
            }
            let shift = usize::from(one.on_object && call.object.is_none());
            // `W::put("a", b)`: a text is no `W`, so only the static `put` is meant.
            let no_object = shift == 1
                && one.decl.is_some()
                && call.args.first().is_some_and(|first| !self.is_open(first.ty) && !self.is_script_class(first.ty));
            if no_object && set.list.iter().any(|other| !other.on_object) {
                skipped = true;
                continue;
            }
            let Some(args) = call.args.get(shift..) else { return (Choice::Unknown, None) };
            let signature = Rc::clone(self.types.signature(one.signature));
            let unlimited = signature.variadic || self.candidate_has_pack(one);
            let given = args.len();
            let required = self.required(&set.list, twins, one);
            if given < required.into() || (given > signature.params.len() && !unlimited) {
                least = least.min(required + shift as u16);
                let own = (!unlimited).then_some((signature.params.len() + shift) as u16);
                most = most.zip(own).map(|(most, own)| most.max(own));
                continue;
            }
            let object = if shift == 1 { call.args.first() } else { call.object };
            let start = sequences.len();
            let (completed, mut fit) = self.try_candidate(one, &signature, args, call, shift, &mut sequences);
            let mut unsatisfied = None;
            if !matches!(fit, Fit::No(_)) && self.is_constrained(one) {
                match self.constraint_refuses(one, args, Call { object, ..call }) {
                    Some(None) => {}
                    Some(ty) => (fit, unsatisfied) = (Fit::No(None), ty),
                    None => fit = Fit::Unknown,
                }
            }
            trials.push(Trial {
                written: *one,
                completed,
                fit,
                drops_const: one.on_object && !signature.constant && object.is_some_and(|value| value.ty.constant),
                is_const: signature.constant,
                is_compared: sequences.len() - start == args.len(),
                unsatisfied,
                sequences: start..sequences.len(),
            });
        }
        if trials.is_empty() {
            let choice = match set.complete && !skipped {
                false => Choice::Unknown,
                true if set.list.is_empty() => Choice::Nothing,
                true => Choice::Count { least, most },
            };
            return (choice, None);
        }
        let checked = site.filter(|_| !skipped && self.instances.element.is_none() && self.asked == 0);
        if let Some(callee) = site.filter(|_| set.complete) {
            if (trials.len() == set.list.len() && self.template_tie(callee, call, &trials, &sequences))
                || checked.is_some() && self.fixed_tie(callee, set, call, &trials, &sequences)
            {
                return (Choice::Ambiguous, None);
            }
        }
        let (choice, unique) = self.decide(set, call, &trials, &sequences);
        let selected = match &choice {
            Choice::One { candidate, .. } if unique && !skipped => candidate.decl.filter(|&id| {
                set.complete || checked.is_some_and(|callee| self.beats_missing_packs(callee, set, id, call))
            }),
            _ => None,
        };
        (choice, selected)
    }

    fn decide(&mut self, set: &Overloads, call: Call, trials: &[Trial], sequences: &[Sequence]) -> (Choice, bool) {
        let possible: Vec<&Trial> =
            trials.iter().filter(|trial| !trial.drops_const && !matches!(trial.fit, Fit::No(_))).collect();
        self.unsatisfied = trials.iter().find_map(|trial| trial.unsatisfied).filter(|_| possible.is_empty());
        let selected = |best: &Trial| {
            best.written.decl.is_some()
                && (possible.len() == 1
                    || sequences[best.sequences.clone()].iter().enumerate().all(|(k, step)| {
                        step.rank <= Rank::Promotion
                            || step.rank == Rank::User
                                && possible.iter().all(|trial| sequences[trial.sequences.clone()].get(k) == Some(step))
                    }))
                && trials.iter().all(|trial| match trial.fit {
                    Fit::No(Some(_)) => true,
                    Fit::Yes => {
                        trial.is_compared && sequences[trial.sequences.clone()].iter().all(Sequence::is_certain)
                    }
                    _ => false,
                })
        };
        match possible[..] {
            [] if !set.complete => return (Choice::Unknown, false),
            [] => return (refusal(trials), false),
            [only] if set.complete && self.is_only_answer(only, trials, call.args) => {
                return (self.chosen(only), selected(only));
            }
            [only] if self.makes_owner(only, call.explicit) => return (self.chosen(only), false),
            _ => {}
        }
        if possible.iter().any(|trial| self.has_follower(&trial.written) || self.is_constrained(&trial.written)) {
            return (Choice::Unknown, false);
        }
        let is_conditional = possible.iter().any(|trial| {
            let decl = trial.written.decl.filter(|_| trial.written.templates > 0);
            decl.is_some_and(|decl| !self.is_head_certain(decl))
        });
        if set.complete && !is_conditional {
            if let Some(exact) = self.exact_beside_hidden(&possible, sequences) {
                return (exact, false);
            }
        }
        let binds_itself = |trial: &&Trial| {
            let params = self.types.signature(trial.written.signature).params.iter();
            trial.written.decl.is_some()
                && params.zip(call.args).any(|(&param, arg)| {
                    let (of, binding) = self.types.referred(param);
                    binding == Some(Binding::Lvalue) && of.id == arg.ty.id
                })
        };
        // `void log(int64& n)` beside `log(int64)` of the host is accepted.
        if possible.iter().any(|trial| trial.written.library.is_some()) && possible.iter().any(binds_itself) {
            return (Choice::Unknown, false);
        }
        let count = call.args.len();
        let open = possible.iter().any(|trial| trial.fit == Fit::Unknown);
        if possible.iter().any(|trial| !trial.is_compared) {
            return (Choice::Unknown, false);
        }
        let mut comparable = true;
        let best = possible.iter().find(|own| {
            possible.iter().filter(|other| !std::ptr::eq(**own, **other)).all(|other| {
                let order = self.better(own, other, sequences, count);
                comparable &= order.is_some();
                order == Some(Ordering::Less)
            })
        });
        let choice = match best {
            Some(best) if open && best.fit == Fit::Unknown => Choice::Unknown,
            best if is_conditional && best.is_none_or(|best| best.written.templates > 0) => Choice::Unknown,
            Some(best) if set.complete => {
                return (self.chosen(best), !is_conditional && selected(best));
            }
            None if open => Choice::Unknown,
            Some(best) if sequences[best.sequences.clone()].iter().all(Sequence::is_exact) => {
                return (self.chosen(best), !is_conditional && selected(best));
            }
            None if set.complete && comparable && possible.iter().all(|trial| self.is_host(&trial.written)) => {
                self.decide_by_exact_arguments(&possible, sequences)
            }
            None if set.complete && comparable => Choice::Ambiguous,
            _ if set.complete => self.agreed(&possible),
            _ => Choice::Unknown,
        };
        (choice, false)
    }

    fn exact_beside_hidden(&self, possible: &[&Trial], sequences: &[Sequence]) -> Option<Choice> {
        let (hidden, known): (Vec<&Trial>, Vec<&Trial>) = possible.iter().copied().partition(|trial| {
            let signature = self.types.signature(trial.written.signature);
            let is_open = signature.variadic && signature.params.is_empty() && signature.result.is_unknown();
            trial.written.library.is_some() && trial.written.templates == 1 && is_open
        });
        let is_exact = |trial: &&Trial| {
            trial.fit == Fit::Yes
                && trial.is_compared
                && sequences[trial.sequences.clone()].iter().all(Sequence::is_exact)
        };
        let exact: Vec<&Trial> = known.into_iter().filter(is_exact).collect();
        let result = |trial: &Trial| self.types.signature(trial.completed.signature).result;
        let first = *exact.first().filter(|_| !hidden.is_empty())?;
        exact
            .iter()
            .all(|trial| trial.completed.templates == 0 && result(trial) == result(first))
            .then(|| self.chosen(first))
    }

    fn agreed(&self, possible: &[&Trial]) -> Choice {
        let result = |trial: &Trial| self.types.signature(trial.completed.signature).result;
        let first = possible[0];
        if !possible.iter().all(|trial| trial.completed.templates == 0 && result(trial) == result(first)) {
            return Choice::Unknown;
        }
        let is_undecided = possible.iter().any(|trial| trial.written.templates > 0);
        let decl = first.completed.decl.filter(|_| !is_undecided);
        let result = self.known_result(first, result(first));
        Choice::One { candidate: Candidate { decl, ..first.completed }, result }
    }

    // The compiler takes `clamp(1, 0.0, 1.0)` but not `max(1, 2.5)`.
    fn decide_by_exact_arguments(&self, possible: &[&Trial], sequences: &[Sequence]) -> Choice {
        let score = |trial: &Trial| sequences[trial.sequences.clone()].iter().filter(|one| one.is_exact()).count();
        let most = possible.iter().map(|trial| score(trial)).max().unwrap_or(0);
        let mut top = possible.iter().filter(|trial| score(trial) == most);
        let result = |trial: &Trial| self.types.signature(trial.completed.signature).result;
        match top.next() {
            Some(first) if top.all(|other| result(other) == result(first)) => self.chosen(first),
            _ => Choice::Ambiguous,
        }
    }

    fn is_host(&self, one: &Candidate) -> bool {
        matches!(one.library, Some(LibraryName::Function(k)) if !self.library.function_name(k).starts_with("std::"))
    }

    // Every overload of these gives the same type, so the unknown ones do not matter.
    fn makes_owner(&self, only: &Trial, explicit: &[QTy]) -> bool {
        let Some(LibraryName::Function(k)) = only.written.library else { return false };
        matches!(self.library.function_name(k), "std::make_unique" | "std::make_shared")
            && matches!(explicit, [ty] if !self.is_open(*ty) && !matches!(self.types.kind(ty.id), TyKind::Array(..)))
    }

    fn is_only_answer(&self, only: &Trial, trials: &[Trial], args: &[Value]) -> bool {
        only.fit == Fit::Yes || trials.len() == 1 || args.iter().any(|arg| self.is_open(arg.ty))
    }

    fn chosen(&self, trial: &Trial) -> Choice {
        let result = self.types.signature(trial.completed.signature).result;
        if trial.completed.templates > 0 && self.types.is_generic(result) {
            return Choice::Unknown;
        }
        Choice::One { candidate: trial.completed, result: self.known_result(trial, result) }
    }

    // A friend of a class template is found without the arguments of its class.
    fn known_result(&self, trial: &Trial, result: QTy) -> QTy {
        let is_friend = trial.written.decl.is_some_and(|decl| self.program.decl(decl).flags.has(Flags::FRIEND));
        if is_friend && self.types.is_generic(result) {
            QTy::UNKNOWN
        } else {
            result
        }
    }

    fn try_candidate(
        &mut self,
        one: &Candidate,
        signature: &Rc<Signature>,
        args: &[Value],
        call: Call,
        shift: usize,
        sequences: &mut Vec<Sequence>,
    ) -> (Candidate, Fit) {
        let special = one.decl.is_some_and(|decl| {
            let decl = self.program.decl(decl);
            decl.flags.has(Flags::LVALUE_ONLY) || decl.flags.has(Flags::RVALUE_ONLY)
        });
        if special || self.candidate_has_pack(one) {
            return (*one, Fit::Unknown);
        }
        if self.wants_iterators(one, signature) && args.iter().any(|arg| self.is_no_iterator(arg)) {
            return (*one, Fit::No(None));
        }
        let (mut completed, mut signature) = (*one, Rc::clone(signature));
        if one.templates > 0 {
            match self.deduce(one, call.explicit, args) {
                Answer::Yes(id) => {
                    completed = Candidate { signature: id, templates: 0, ..*one };
                    signature = Rc::clone(self.types.signature(id));
                }
                Answer::No => return (*one, Fit::No(None)),
                Answer::Unknown => return (*one, Fit::Unknown),
            }
        }
        let mut fit = Fit::Yes;
        for (k, arg) in args.iter().enumerate() {
            let Some(&param) = signature.params.get(k) else {
                sequences.push(Sequence::ellipsis());
                continue;
            };
            if self.is_strict_about(one, arg, param, k) {
                return (completed, Fit::No(Some(((k + shift) as u16, param))));
            }
            match self.argument_sequence(arg, param, call.how) {
                Answer::Yes(sequence) => sequences.push(sequence),
                Answer::No if self.is_loose(one, arg, param) => fit = Fit::Unknown,
                Answer::No => return (completed, Fit::No(Some(((k + shift) as u16, param)))),
                Answer::Unknown => {
                    fit = Fit::Unknown;
                    sequences.extend(self.sequence_at_best(arg, param));
                }
            }
        }
        (completed, fit)
    }

    pub(super) fn rejected_input(&mut self, one: &Candidate, call: Call) -> Option<(u16, QTy)> {
        let sig = Rc::clone(self.types.signature(one.signature));
        if one.on_object || one.templates != 0 || sig.variadic || sig.params.len() != call.args.len() {
            return None;
        }
        let (_, fit) = self.try_candidate(one, &sig, call.args, call, 0, &mut Vec::new());
        match fit {
            Fit::No(input) => input,
            _ => None,
        }
    }

    pub(super) fn deleted_binding(&mut self, callee: ExprId, set: &Overloads, chosen: Candidate, call: Call) -> bool {
        let ([a, b], [arg], Some(id)) = (&set.list[..], call.args, chosen.decl) else { return false };
        let deleted = self.program.decl(id);
        if !deleted.flags.has(Flags::DELETED) || !set.complete || call.object.is_some() || !self.checked_call(callee) {
            return false;
        }
        let (gone, other) = if a.decl == Some(id) { (a, b) } else { (b, a) };
        let Some(next) = other.decl else { return false };
        let second = self.program.decl(next);
        let plain = |one: &Candidate| {
            let sig = self.types.signature(one.signature);
            one.decl.is_some_and(|d| {
                let decl = self.program.decl(d);
                decl.scope == Program::FILE
                    && decl.kind == DeclKind::Function
                    && decl.constraint.is_none()
                    && !decl.flags.has(Flags::SPECIALIZED)
                    && !self.returns_several(d)
                    && !sig.variadic
                    && sig.required <= 1
            })
        };
        if gone.decl != Some(id)
            || gone.templates != 0
            || !plain(gone)
            || !plain(other)
            || second.body.is_none()
            || second.name != deleted.name
            || self.program.scope_of(Program::FILE).named(deleted.name).nth(2).is_some()
            || self.program.may_find_by_argument(deleted.name, None)
            || self.has_library_function(deleted.name)
        {
            return false;
        }
        let [wanted] = self.types.signature(gone.signature).params[..] else { return false };
        let (to, binding) = self.types.referred(wanted);
        if arg.ty.id != to.id || self.is_open(to) || !self.is_script_class(to) {
            return false;
        }
        let Some(expr) = arg.expr else { return false };
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } if arg.place == Place::Object => {
                if !matches!(self.program.found(expr, &self.library), Found::Decl(d) if self.program.decl(d).kind == DeclKind::Variable)
                {
                    return false;
                }
            }
            ExprKind::Construct { .. } if arg.place == Place::Temporary => {}
            ExprKind::Call { callee, .. } if arg.place == Place::Moved => {
                if !matches!(self.program.found(callee, &self.library), Found::Library(LibraryName::Function(k))
                    if self.library.function_name(k) == "std::move")
                {
                    return false;
                }
            }
            _ => return false,
        }
        let signature = self.types.signature(other.signature);
        let Some(&alternative) = signature.params.first() else { return false };
        if other.templates != 0 {
            return other.templates == 1
                && signature.required == 1
                && signature.params.len() == 1
                && binding.is_none()
                && matches!(self.types.kind(alternative.id), TyKind::Parameter(0))
                && !self.candidate_has_pack(other);
        }
        let (to_other, reference) = self.types.referred(alternative);
        if to_other.id != arg.ty.id || reference.is_none() {
            return false;
        }
        let Answer::Yes(best) = self.sequence(arg, wanted, Init::Argument, false) else { return false };
        best.is_exact()
            && match self.sequence(arg, alternative, Init::Argument, false) {
                Answer::No => true,
                Answer::Yes(next) => best.compare(&next) == Some(Ordering::Less),
                Answer::Unknown => false,
            }
    }

    pub(super) fn tied_constructors(&mut self, set: &Overloads, arg: &Value) -> bool {
        let [by_value, by_ref] = set.list[..] else { return false };
        if !set.complete {
            return false;
        }
        let args = &[*arg];
        let call = Call { object: None, explicit: &[], args, how: Init::Argument };
        let mut sequences = Vec::new();
        for (one, reference) in [(by_value, false), (by_ref, true)] {
            let Some(id) = one.decl else { return false };
            let decl = self.program.decl(id);
            let sig = Rc::clone(self.types.signature(one.signature));
            let [param] = sig.params[..] else { return false };
            if one.first != 0
                || one.templates != 1
                || one.explicit
                || sig.variadic
                || sig.required != 1
                || decl.body.is_none()
                || decl.constraint.is_some()
                || self.has_follower(&one)
            {
                return false;
            }
            let Some(template) = self.program.list::<DeclId>(decl.templates).next() else { return false };
            let (of, binding) = self.types.referred(param);
            if self.types.kind(of.id) != TyKind::Parameter(0)
                || of.constant != reference
                || binding != reference.then_some(Binding::Lvalue)
                || self.program.decl(template).constraint.is_some() == reference
            {
                return false;
            }
            if self.try_candidate(&one, &sig, args, call, 0, &mut sequences).1 != Fit::Yes
                || self.constraint_refuses(&one, args, call) != Some(None)
            {
                return false;
            }
        }
        matches!(sequences[..], [a, b] if a.is_exact() && b.is_exact() && a.compare(&b) == Some(Ordering::Equal))
    }

    pub(super) fn refused_by_lambda(&mut self, lambda: DeclId, args: &[Value]) -> Option<QTy> {
        let set = self.candidates(&[lambda], &[]);
        let one = set.list.first().filter(|one| one.templates > 0 && self.is_constrained(one)).copied()?;
        let params = self.types.signature(one.signature).params.len();
        let call = Call { object: None, explicit: &[], args, how: Init::Argument };
        if params != args.len() {
            return None;
        }
        self.constraint_refuses(&one, args, call)?
    }

    /// Some(None): the constraint takes these arguments. None: not certain.
    fn constraint_refuses(&mut self, one: &Candidate, args: &[Value], call: Call) -> Option<Option<QTy>> {
        let decl = *self.program.decl(one.decl?);
        let mut given: Vec<QTy> = Vec::new();
        if self.candidate_has_pack(one) {
            return self.pack_refuses(&decl, args);
        }
        if one.templates > 0 {
            let before = self.first_enabling(&decl).filter(|&k| call.explicit.len() <= k);
            let templates = before.map_or(one.templates, |k| k as u16);
            let deducing = Candidate { templates, ..*one };
            let Answer::Yes(own) = self.deduced_arguments(&deducing, call.explicit, args) else { return None };
            given = own;
        }
        if one.templates == 0 || one.first > 0 {
            let around = self.program.scope_of(decl.scope);
            let class = around.owner.filter(|_| around.kind == ScopeKind::Class);
            let generic = class.filter(|&class| !self.program.decl(class).templates.is_empty());
            if let Some(class) = generic {
                let TyKind::Class(Owner::Script(owner), list) = self.types.kind(call.object?.ty.id) else {
                    return None;
                };
                if owner != class {
                    return None;
                }
                let own = self.types.args(list).clone();
                given.splice(..usize::from(one.first).min(given.len()), own.iter().copied());
            }
        }
        if given.iter().any(|&ty| self.is_open(ty)) {
            return None;
        }
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let mut unknown = false;
        for (&param, arg) in params.iter().zip(args) {
            let Some((path, scope)) = self.auto_constraint(param) else { continue };
            let ty = self.program.decl(param).ty.map_or(QTy::UNKNOWN, |node| self.auto_behind(node, arg));
            match self.auto_holds(path, scope, ty) {
                Some(true) => {}
                Some(false) => return Some(Some(ty)),
                None => unknown = true,
            }
        }
        let list = self.types.arguments(&given);
        match self.satisfied(one, list) {
            Some(true) if !unknown => Some(None),
            Some(false) => Some(Some(given.get(usize::from(one.first)).or(given.first()).copied()?)),
            _ => None,
        }
    }

    fn wants_iterators(&self, one: &Candidate, signature: &Signature) -> bool {
        matches!(one.library, Some(LibraryName::Type(_)))
            && one.templates == 1
            && matches!(signature.params[..], [first, last] if first == last
                && matches!(self.types.kind(first.id), TyKind::Parameter(_)))
    }

    fn is_no_iterator(&self, arg: &Value) -> bool {
        matches!(self.types.kind(arg.ty.id), TyKind::Number(_) | TyKind::Enum(_) | TyKind::Null)
    }

    // Some host functions take scoped enums, functions, delegates and `vec2` as numbers, others refuse them.
    fn is_loose(&self, one: &Candidate, arg: &Value, param: QTy) -> bool {
        let is_element = match self.types.kind(self.types.referred(param).0.id) {
            TyKind::Enum(Owner::Library(k)) => self.library.type_name(k) != "std::errc",
            TyKind::Enum(_) => true,
            _ => false,
        };
        if is_element && matches!(one.library, Some(LibraryName::Type(_))) {
            return false;
        }
        self.is_host(one)
            && match self.types.kind(arg.ty.id) {
                TyKind::Enum(_) => matches!(self.types.kind(param.id), TyKind::Number(_)),
                TyKind::Functions(_) | TyKind::Closure(_) => true,
                TyKind::Delegate(_) => matches!(self.types.kind(param.id), TyKind::Number(_)),
                TyKind::Pointer(to) => matches!(self.types.kind(to.id), TyKind::Function(_)),
                TyKind::Class(Owner::Library(k), _) => {
                    matches!(self.types.kind(param.id), TyKind::Number(_))
                        && !self.library.type_name(k).starts_with("std::")
                        && !NEVER_NUMBERS.contains(&self.library.type_name(k))
                }
                _ => false,
            }
    }

    fn is_strict_about(&self, one: &Candidate, arg: &Value, param: QTy, index: usize) -> bool {
        let Some(LibraryName::Function(k)) = one.library else { return false };
        if !matches!(self.types.kind(param.id), TyKind::Number(_)) {
            return false;
        }
        let kind = match self.types.kind(arg.ty.id) {
            TyKind::Enum(owner) if self.is_scoped(owner) == Some(true) => "enum",
            TyKind::Delegate(_) if self.library.refuses_delegate(k, index) => {
                let Some(expr) = arg.expr else { return false };
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
                let decl = self.program.decl(id);
                return self.context.live == Live::Always
                    && self.context.lambda.is_none()
                    && decl.kind == DeclKind::Parameter
                    && self.context.function.is_some_and(|f| self.program.scope_of(decl.scope).owner == Some(f));
            }
            TyKind::Functions(_) | TyKind::Delegate(_) => "enum",
            TyKind::Class(Owner::Library(k), _) if matches!(self.library.type_name(k), "vec2" | "vec3" | "quat") => {
                "class"
            }
            _ => return false,
        };
        self.library.is_strict(k, kind, index == 0)
    }

    fn candidate_has_pack(&self, one: &Candidate) -> bool {
        let Some(decl) = one.decl.map(|decl| self.program.decl(decl)) else { return false };
        let is_pack = |decl| self.program.decl(decl).flags.has(Flags::PACK);
        self.program.list(decl.params).any(is_pack) || self.program.list(decl.templates).any(is_pack)
    }

    fn is_one_function(&self, one: &Candidate, other: &Candidate) -> bool {
        one.on_object == other.on_object && self.is_same_function(one, other)
    }

    /// Only functions with equal parameters can be one function. Empty for a short list, which is compared as a whole.
    fn twins(&self, list: &[Candidate]) -> Vec<Rc<[usize]>> {
        if list.len() <= LINEAR {
            return Vec::new();
        }
        let params = |one: &Candidate| &self.types.signature(one.signature).params[..];
        let mut groups: HashMap<&[QTy], Vec<usize>> = HashMap::default();
        for (k, one) in list.iter().enumerate() {
            groups.entry(params(one)).or_default().push(k);
        }
        let groups: HashMap<&[QTy], Rc<[usize]>> = groups.into_iter().map(|(key, group)| (key, group.into())).collect();
        list.iter().map(|one| Rc::clone(&groups[params(one)])).collect()
    }

    fn is_repeated(&self, list: &[Candidate], twins: Option<&[usize]>, k: usize) -> bool {
        let weight = |k: usize| {
            let decl = list[k].decl.map(|decl| self.program.decl(decl));
            (decl.map(|decl| decl.body.is_some() || decl.tokens.is_some()), k)
        };
        let same = |other: &Candidate| self.is_one_function(&list[k], other);
        let differs = |other_k: usize| other_k != k && weight(other_k) > weight(k) && same(&list[other_k]);
        match twins {
            Some(twins) => twins.iter().any(|&other_k| differs(other_k)),
            None => (0..list.len()).any(differs),
        }
    }

    // A default argument may stand on the prototype or on the definition.
    fn required(&self, list: &[Candidate], twins: Option<&[usize]>, one: &Candidate) -> u16 {
        let required = |other: &Candidate| {
            let same = other.signature == one.signature || self.is_one_function(one, other);
            same.then(|| self.types.signature(other.signature).required)
        };
        let least = match twins {
            Some(twins) => twins.iter().filter_map(|&k| required(&list[k])).min(),
            None => list.iter().filter_map(required).min(),
        };
        let least = least.unwrap_or(0);
        if least == 0 || one.decl.is_none() {
            return least;
        }
        let same = |other: &&Candidate| self.is_one_function(one, other);
        let decls: Vec<DeclId> = match twins {
            Some(twins) => twins.iter().map(|&k| &list[k]).filter(same).filter_map(|other| other.decl).collect(),
            None => list.iter().filter(same).filter_map(|other| other.decl).collect(),
        };
        if decls.len() < 2 {
            least
        } else {
            least.min(self.required_together(&decls))
        }
    }

    fn better(&mut self, own: &Trial, other: &Trial, sequences: &[Sequence], count: usize) -> Option<Ordering> {
        let (mut less, mut greater) = (false, false);
        for (a, b) in sequences[own.sequences.clone()].iter().zip(&sequences[other.sequences.clone()]) {
            match a.compare(b)? {
                Ordering::Less => less = true,
                Ordering::Greater => greater = true,
                Ordering::Equal => {}
            }
        }
        if own.written.on_object && other.written.on_object && own.is_const != other.is_const {
            *(if other.is_const { &mut less } else { &mut greater }) = true;
        }
        match (less, greater) {
            (true, false) => return Some(Ordering::Less),
            (false, true) => return Some(Ordering::Greater),
            (true, true) => return Some(Ordering::Equal),
            _ => {}
        }
        match (own.written.templates, other.written.templates) {
            (0, 0) if own.written.on_object != other.written.on_object => None,
            (0, 0) => Some(Ordering::Equal),
            (0, _) => Some(Ordering::Less),
            (_, 0) => Some(Ordering::Greater),
            _ => self.more_specialized(&own.written, &other.written, count),
        }
    }
}

fn refusal(trials: &[Trial]) -> Choice {
    if trials.iter().all(|trial| trial.drops_const) {
        return Choice::Const;
    }
    if trials.iter().any(|trial| trial.drops_const && trial.fit == Fit::Unknown) {
        return Choice::Unknown;
    }
    if trials.iter().any(|trial| trial.drops_const && trial.fit == Fit::Yes) {
        return Choice::Const;
    }
    match trials {
        [Trial { completed, fit: Fit::No(Some((index, to))), .. }] => {
            Choice::Argument { candidate: *completed, index: *index, to: *to }
        }
        _ => Choice::Nothing,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::{DeclKind, Program};
    use crate::model::syntax::{Constant, Literal};
    use crate::model::testing::Bench;
    use crate::model::typer::call::tests::messages_of_instances;
    use crate::model::typer::Shape;
    use crate::model::types::Number;

    impl Bench {
        fn overload_set(&mut self, signatures: &[&str]) -> Overloads {
            let decls: Vec<_> = signatures.iter().map(|signature| self.function("f", signature)).collect();
            self.typer.candidates(&decls, &[])
        }

        fn picked(&mut self, set: &Overloads, args: &[Value]) -> String {
            let call = Call { object: None, explicit: &[], args, how: Init::Argument };
            match self.typer.choose(set, call) {
                Choice::One { candidate, .. } => {
                    let place = set.list.iter().position(|one| one.decl == candidate.decl);
                    place.expect("one of the set").to_string()
                }
                Choice::Count { least, most } => format!("count {least} {most:?}"),
                Choice::Argument { index, .. } => format!("argument {index}"),
                Choice::Const => "const".to_string(),
                Choice::Nothing => "nothing".to_string(),
                Choice::Ambiguous => "ambiguous".to_string(),
                Choice::Unknown => "?".to_string(),
            }
        }

        fn call_value_of(&mut self, text: &str) -> Value {
            match text {
                "1" => self.literal(Literal::Number(Number::Int32, Some(Constant::Int(1)))),
                "0" => self.literal(Literal::Number(Number::Int32, Some(Constant::Int(0)))),
                "\"a\"" => self.literal(Literal::Text { wide: false, length: 1 }),
                "nullptr" => self.literal(Literal::Null),
                _ => match text.strip_suffix('&') {
                    Some(object) => self.object(object, Shape::Name),
                    None => self.temporary(text),
                },
            }
        }
    }

    #[test]
    fn ranks_like_the_compiler() {
        let mut bench = Bench::new();
        bench.declare(DeclKind::Enum, "E", Program::FILE);
        bench.class("S");
        for (signatures, args, wanted) in [
            (&["void (int32)", "void (int64)"][..], &["1"][..], "0"),
            (&["void (int32)", "void (int64)"], &["int64"], "1"),
            (&["void (int32)", "void (int64)"], &["char"], "0"),
            (&["void (int32)", "void (int64)"], &["bool"], "0"),
            (&["void (int32)", "void (int64)"], &["E"], "0"),
            (&["void (int32)", "void (int64)"], &["float64"], "ambiguous"),
            (&["void (int32)", "void (int64)"], &["uint32"], "ambiguous"),
            (&["void (int32)", "void (int64)"], &["\"a\""], "nothing"),
            (&["void (int32)", "void (int64)"], &[], "count 1 Some(1)"),
            (&["void (int64)", "void (float64)"], &["1"], "ambiguous"),
            (&["void (int64)", "void (float64)"], &["float32"], "1"),
            (&["void (int32, int64)", "void (int64, int32)"], &["1", "1"], "ambiguous"),
            (&["void (int32&)", "void (const int32&)"], &["int32&"], "0"),
            (&["void (int32&)", "void (const int32&)"], &["const int32&"], "1"),
            (&["void (int32&)", "void (const int32&)"], &["1"], "1"),
            (&["void (int64&&)", "void (const int64&)"], &["int32&"], "0"),
            (&["void (const int32&)", "void (int32&&)"], &["int32"], "1"),
            (&["void (int32)", "void (int32&)"], &["int32&"], "ambiguous"),
            (&["void (const char*)", "void (bool)"], &["\"a\""], "0"),
            (&["void (const char*)", "void (bool)"], &["1"], "1"),
            (&["void (const int32*)", "void (bool)"], &["int32*"], "0"),
            (&["void (void*)", "void (bool)"], &["int32*"], "0"),
            (&["void (int32*)", "void (const int32*)"], &["int32*"], "0"),
            (&["void (E)", "void (int64)"], &["E"], "0"),
            (
                &["void (int64, int64)", "void (int32, int32)", "void (float64, float64)"],
                &["1", "float64"],
                "ambiguous",
            ),
            (&["void (int64, int64)", "void (int32, int32)", "void (float64, float64)"], &["1", "int64"], "ambiguous"),
            (&["void (int64, int64)", "void (int32, int32)", "void (float64, float64)"], &["float32", "float32"], "2"),
            (&["void (int32)"], &["\"a\""], "argument 0"),
            (&["void (int32)"], &["what"], "0"),
            (&["void (int32)", "void (S*)"], &["what"], "?"),
            (&["void (int32, ...)", "void (int32, int32)"], &["1", "float64"], "1"),
        ] {
            let set = bench.overload_set(signatures);
            let args: Vec<Value> = args.iter().map(|arg| bench.call_value_of(arg)).collect();
            assert_eq!(bench.picked(&set, &args), wanted, "{signatures:?} {:?}", args.len());
        }
    }

    #[test]
    fn templates_come_second() {
        let mut bench = Bench::new();
        for (general, special, arg, wanted) in [
            ("void (T)", "void (int64)", "int64", "1"),
            ("void (T)", "void (int64)", "int32", "0"),
            ("void (Box<T>)", "void (Box<T*>)", "Box<S*>", "1"),
            ("void (T&&)", "void (T*)", "S*", "1"),
            ("void (T&)", "void (T&&)", "S&", "0"),
            ("void (T)", "void (T)", "S", "1"),
        ] {
            let first = bench.template_candidate("f", general);
            let second = if special.contains('T') {
                bench.template_candidate("f", special)
            } else {
                let decl = bench.function("f", special);
                bench.typer.candidates(&[decl], &[]).list[0]
            };
            let set = Overloads { list: Rc::from([first, second]), complete: true };
            let arg = bench.call_value_of(arg);
            assert_eq!(bench.picked(&set, &[arg]), wanted, "{general} {special}");
        }
    }

    #[test]
    fn const_objects_need_const_methods() {
        let mut bench = Bench::new();
        let class = bench.class("S");
        let change = bench.method(class, "at", "int32& (int64)", Flags::default());
        let read = bench.method(class, "at", "const int32& (int64)", Flags::CONST);
        let index = [bench.call_value_of("1")];
        let (free, fixed) = (bench.object("S", Shape::Name), bench.object("const S", Shape::Name));
        let mut choose = |decls: &[crate::model::program::DeclId], object: &Value, args: &[Value]| {
            let set = bench.typer.candidates(decls, &[]);
            let object = Some(object);
            match bench.typer.choose(&set, Call { object, explicit: &[], args, how: Init::Argument }) {
                Choice::One { candidate, .. } => candidate.decl,
                Choice::Const => None,
                _ => panic!("neither"),
            }
        };
        assert_eq!(choose(&[change, read], &free, &index), Some(change));
        assert_eq!(choose(&[change, read], &fixed, &index), Some(read));
        assert_eq!(choose(&[change], &fixed, &index), None);
        let set = bench.typer.candidates(&[change, read], &[]);
        assert_eq!(bench.picked(&set, &[free, index[0]]), "0");
    }

    #[test]
    fn incomplete_sets_prove_nothing() {
        let mut bench = Bench::new();
        let set = Overloads { complete: false, ..bench.overload_set(&["void (int32)", "void (int64)"]) };
        for (arg, wanted) in [("\"a\"", "?"), ("float64", "?"), ("int8", "?"), ("int32", "0")] {
            let arg = bench.call_value_of(arg);
            assert_eq!(bench.picked(&set, &[arg]), wanted);
        }
        assert_eq!(bench.picked(&set, &[]), "?");
    }

    #[test]
    fn made_owners_have_a_type() {
        let mut bench = Bench::new();
        let class = bench.class("S");
        let object = bench.typer.types.class(Owner::Script(class), &[]).plain();
        let arg = bench.call_value_of("1");
        for (name, wanted) in
            [("std::make_unique", "std::unique_ptr<S>"), ("std::make_shared", "std::shared_ptr<S>"), ("std::max", "?")]
        {
            let Some(LibraryName::Function(k)) = bench.typer.library.find(name) else { panic!("{name}") };
            let set = bench.typer.library.functions(k, &mut bench.typer.types);
            let call = Call { object: None, explicit: &[object], args: &[arg], how: Init::Argument };
            let found = match bench.typer.choose(&set, call) {
                Choice::One { result, .. } => bench.typer.spell(result),
                _ => "?".to_string(),
            };
            assert_eq!(found, wanted);
        }
    }

    #[test]
    fn prototype_and_definition_are_one_function() {
        let mut bench = Bench::new();
        let set = bench.overload_set(&["void (int32)", "void (int32)"]);
        let body = bench.typer.program.stmt(crate::model::syntax::StmtKind::Quiet, Default::default());
        let first = set.list[0].decl.expect("a script function");
        bench.typer.program.decls[first.0 as usize].body = Some(body);
        let arg = bench.call_value_of("1");
        assert_eq!(bench.picked(&set, &[arg]), "0");
    }

    #[test]
    fn defaults_of_all_declarations_count() {
        let mut bench = Bench::new();
        let set = bench.overload_set(&["void (int32, int32)", "void (int32, int32)"]);
        let old = crate::model::types::Signature::clone(bench.typer.types.signature(set.list[0].signature));
        let relaxed = bench.typer.types.signature_id(Signature { required: 1, ..old });
        let first = Candidate { signature: relaxed, ..set.list[0] };
        let set = Overloads { list: Rc::from([first, set.list[1]]), complete: true };
        let arg = bench.call_value_of("1");
        assert_eq!(bench.picked(&set, &[arg]), "1");
        assert_eq!(bench.picked(&set, &[]), "count 1 Some(2)");
    }

    #[test]
    fn unproven_conversions_do_not_hide_an_exact_one() {
        let mut bench = Bench::new();
        let rows = ["void (const char*)", "void (const std::string&)", "void (std::string_view)"];
        let mut set = bench.overload_set(&rows);
        for (arg, wanted) in [("\"a\"", "0"), ("std::string", "1"), ("std::string_view", "2")] {
            let arg = bench.call_value_of(arg);
            assert_eq!(bench.picked(&set, &[arg]), wanted);
        }
        set = bench.overload_set(&rows[1..]);
        let arg = bench.call_value_of("\"a\"");
        assert!(["?", "ambiguous"].contains(&bench.picked(&set, &[arg]).as_str()));
    }

    #[test]
    fn some_host_functions_take_classes_and_enums() {
        let mut bench = Bench::new();
        bench.class("Zz");
        for (name, arg, wanted) in [
            ("key_down", "vec2", false),
            ("set_dark_theme", "vec2", false),
            ("day", "ui_align", false),
            ("day", "Zz", true),
            ("day", "int32*", true),
        ] {
            let Some(LibraryName::Function(k)) = bench.typer.library.find(name) else { panic!("{name}") };
            let set = bench.typer.library.functions(k, &mut bench.typer.types);
            let set = Overloads { complete: true, ..set };
            let args = [bench.call_value_of(arg)];
            let call = Call { object: None, explicit: &[], args: &args, how: Init::Argument };
            assert_eq!(matches!(bench.typer.choose(&set, call), Choice::Argument { .. }), wanted, "{name} {arg}");
        }
    }

    #[test]
    fn some_host_functions_take_delegates() {
        let head = "delegate int64 Getter(); void taken(int64 n) { }";
        for (call, count) in [
            ("hour(given)", 0),
            ("random_gaussian(1.0, given)", 0),
            ("aligned_alloc(1, given)", 0),
            ("add_days(given(), 1)", 0),
            ("add_days(given, 1)", 1),
            ("log_base(8.0, given)", 1),
            ("approx_eq(1.0, 1.0, given)", 1),
            ("render::capture_backbuffer(given)", 1),
            ("max(given, 2)", 0),
            ("register_routine(given, given)", 0),
            ("key_down(given)", 1),
            ("is_hovered(given, vec2(1.0, 1.0))", 1),
            ("mat4_scale(given)", 1),
            ("std::isalpha(given)", 1),
            ("taken(given)", 1),
        ] {
            let text = format!("{head} void q(Getter given) {{ {call}; }}");
            assert_eq!(messages_of_instances(&text).len(), count, "{call}");
        }
    }

    #[test]
    fn host_functions_count_exact_arguments() {
        let mut bench = Bench::new();
        for (name, args, wanted) in [
            ("clamp", &["1", "float64", "float64"][..], "float64"),
            ("pow", &["float64", "1"], "float64"),
            ("max", &["float32", "float32"], "float64"),
            ("sin", &["uint8"], "float64"),
            ("max", &["1", "float64"], "ambiguous"),
            ("min", &["1", "int64"], "ambiguous"),
            ("max", &["uint64", "uint64"], "ambiguous"),
            ("abs", &["uint64"], "ambiguous"),
        ] {
            let Some(LibraryName::Function(k)) = bench.typer.library.find(name) else { panic!("{name}") };
            let set = bench.typer.library.functions(k, &mut bench.typer.types);
            let set = Overloads { complete: true, ..set };
            let args: Vec<Value> = args.iter().map(|arg| bench.call_value_of(arg)).collect();
            let call = Call { object: None, explicit: &[], args: &args, how: Init::Argument };
            let found = match bench.typer.choose(&set, call) {
                Choice::One { result, .. } => bench.typer.spell(result),
                Choice::Ambiguous => "ambiguous".to_string(),
                _ => "?".to_string(),
            };
            assert_eq!(found, wanted, "{name}");
        }
    }
}

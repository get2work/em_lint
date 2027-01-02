use std::cmp::Ordering;
use std::rc::Rc;

use super::{Answer, Init, Place, Rank, Relation, Shape, Typer, Value};
use crate::model::problem::Problem;
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Init as Written, ScopeKind};
use crate::model::syntax::{CastKind, Constant, ExprId, ExprKind, Literal, TypeNode};
use crate::model::types::{Binding, Number, Overloads, Owner, QTy, SetId, SignatureId, TyKind};
use crate::model::words::Op;
use crate::model::words::Symbol;

const TO_VOID: u8 = 200;
const TO_BOOL: u8 = 250;
const DEEPEST_BASE: u8 = 32;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Sequence {
    pub rank: Rank,
    detail: u8,
    qualified: bool,
    target: QTy,
    binding: Option<Binding>,
    from_object: bool,
    user: Option<(SignatureId, Rank)>,
    sure: bool,
}

impl Sequence {
    fn new(rank: Rank, detail: u8) -> Sequence {
        Sequence {
            rank,
            detail,
            qualified: false,
            target: QTy::UNKNOWN,
            binding: None,
            from_object: false,
            user: None,
            sure: true,
        }
    }

    pub fn ellipsis() -> Sequence {
        Sequence::new(Rank::Ellipsis, 0)
    }

    fn unsure(self) -> Sequence {
        Sequence { sure: false, ..self }
    }

    pub fn is_exact(&self) -> bool {
        self.rank == Rank::Exact && self.sure
    }

    pub fn is_certain(&self) -> bool {
        self.sure && (self.rank != Rank::User || self.user.is_some())
    }

    pub fn compare(&self, other: &Sequence) -> Option<Ordering> {
        if self == other {
            return Some(Ordering::Equal);
        }
        if !self.sure || !other.sure {
            return match (self.rank < Rank::User && self.sure, other.rank < Rank::User && other.sure) {
                (true, _) if other.rank == Rank::User => Some(Ordering::Less),
                (_, true) if self.rank == Rank::User => Some(Ordering::Greater),
                _ => None,
            };
        }
        let rank = self.rank.cmp(&other.rank).then(match (self.user, other.user) {
            (Some((a, after_a)), Some((b, after_b))) if a == b => after_a.cmp(&after_b),
            (None, None) => self.detail.cmp(&other.detail),
            _ => Ordering::Equal,
        });
        Some(rank.then_with(|| self.compare_binding(other)).then(self.qualified.cmp(&other.qualified)))
    }

    fn compare_binding(&self, other: &Sequence) -> Ordering {
        let (Some(a), Some(b)) = (self.binding, other.binding) else { return Ordering::Equal };
        if a != b {
            return match (a, self.from_object && self.rank == Rank::Exact) {
                (_, true) => Ordering::Equal,
                (Binding::Rvalue, _) => Ordering::Less,
                (Binding::Lvalue, _) => Ordering::Greater,
            };
        }
        if self.target.id == other.target.id {
            self.target.constant.cmp(&other.target.constant)
        } else {
            Ordering::Equal
        }
    }
}

fn yes(rank: Rank, detail: u8) -> Answer<Sequence> {
    Answer::Yes(Sequence::new(rank, detail))
}

pub(super) fn promoted_number(number: Number) -> Number {
    if number.is_float() || number.bits() >= 32 {
        number
    } else {
        Number::Int32
    }
}

pub(super) fn common_number(left: Number, right: Number) -> Number {
    let (left, right) = (promoted_number(left), promoted_number(right));
    if left.is_float() || right.is_float() {
        let double = left == Number::Float64 || right == Number::Float64;
        return if double { Number::Float64 } else { Number::Float32 };
    }
    match left.bits().cmp(&right.bits()) {
        Ordering::Less => right,
        Ordering::Greater => left,
        Ordering::Equal if left.is_signed() => right,
        Ordering::Equal => left,
    }
}

fn holds_all(to: Number, from: Number) -> bool {
    let (wide, narrow) = (to.bits(), from.bits());
    to == from
        || match (to.is_float(), from.is_float()) {
            (true, true) => wide > narrow,
            (false, false) if to != Number::Bool => {
                from == Number::Bool
                    || (is_signed(to) == is_signed(from) && wide >= narrow)
                    || (is_signed(to) && wide > narrow)
            }
            _ => false,
        }
}

fn is_signed(number: Number) -> bool {
    number.is_signed() || number == Number::Char
}

fn holds(to: Number, value: i128) -> bool {
    let bits = to.bits();
    if is_signed(to) {
        (-(1i128 << (bits - 1))..1i128 << (bits - 1)).contains(&value)
    } else {
        (0..1i128 << bits).contains(&value)
    }
}

impl Typer {
    pub fn convert(&mut self, from: &Value, to: QTy, how: Init) -> Answer<Rank> {
        match self.sequence(from, to, how, true) {
            Answer::Yes(sequence) => Answer::Yes(sequence.rank),
            Answer::No => Answer::No,
            Answer::Unknown => Answer::Unknown,
        }
    }

    pub(super) fn argument_sequence(&mut self, from: &Value, param: QTy, how: Init) -> Answer<Sequence> {
        let how = if how == Init::Braces && self.is_class_value(from) { Init::Element } else { how };
        self.sequence(from, param, how, true)
    }

    pub(super) fn converts_by_template(&mut self, from: &Value, to: QTy) -> bool {
        let Some(Sequence { sure: true, user: Some((signature, Rank::Exact)), .. }) =
            self.argument_sequence(from, to, Init::Argument).yes()
        else {
            return false;
        };
        let set = self.constructors(to);
        set.complete && set.list.iter().any(|one| {
            one.signature == signature && one.templates > 0 && !one.explicit
                && self.deduce(one, &[], &[*from]).yes().is_some_and(|id| {
                    matches!(self.types.signature(id).params[..], [param] if self.types.referred(param).0.id == from.ty.id)
                })
        })
    }

    /// What a conversion that may not exist is at best.
    pub(super) fn sequence_at_best(&mut self, from: &Value, to: QTy) -> Option<Sequence> {
        let target = self.types.referred(to).0;
        if self.is_open(from.ty) || self.is_open(target) {
            return None;
        }
        let is_class = |typer: &Typer, ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Class(..));
        let by_user = match (is_class(self, from.ty), is_class(self, target)) {
            (true, true) => self.related(from.ty, target).is_no(),
            (false, true) => !matches!(self.types.kind(from.ty.id), TyKind::Braces(_)),
            (from_class, _) => from_class,
        };
        by_user.then(|| Sequence::new(Rank::User, 0).unsure())
    }

    /// `std::optional<P>` for a class without constructors
    fn holds_plain_class(&mut self, optional: QTy) -> bool {
        let TyKind::Class(_, args) = self.types.kind(optional.id) else { return false };
        let Some(&held) = self.types.args(args).first() else { return false };
        if !self.is_script_class(held) || self.is_open(held) || self.lacks_arguments(held) {
            return false;
        }
        let set = self.constructors(held);
        set.complete && set.list.is_empty()
    }

    fn held_number(&self, optional: QTy) -> Option<Number> {
        let TyKind::Class(_, args) = self.types.kind(optional.id) else { return None };
        self.types.args(args).first().and_then(|&of| self.number_of(of))
    }

    fn refuses_container_value(&mut self, from: &Value, to: QTy, how: Init) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(to.id) else { return false };
        let Some(&element) = self.types.args(args).first() else { return false };
        let array = match self.library.type_name(k) {
            "std::array" if self.number_of(element).is_some() => true,
            "std::optional" if self.is_of(element, "std::string") => false,
            _ => return false,
        };
        if self.is_open(from.ty) || self.is_open(to) {
            return false;
        }
        match self.types.kind(from.ty.id) {
            TyKind::Number(Number::Int32) if array => how == Init::Assign,
            TyKind::Number(Number::Int32) => how != Init::Copy && !self.is_zero_literal(from),
            TyKind::Number(Number::Float64) => !array && how == Init::Assign,
            TyKind::Null | TyKind::Array(..) => array && how == Init::Assign && from.shape == Shape::Literal,
            TyKind::Enum(owner) => self.is_scoped(owner) == Some(false),
            TyKind::Pointer(of) => self.is_script_class(of),
            TyKind::Class(Owner::Script(_), _) => how != Init::Copy && self.has_no_bases_or_conversions(from.ty),
            TyKind::Class(Owner::Library(source), _) => match self.library.type_name(source) {
                "vec3" | "json_value" | "std::vector" => true,
                "std::string" => array,
                _ => false,
            },
            _ => false,
        }
    }

    pub(super) fn is_known_refusal(&mut self, from: &Value, to: QTy, binding: Option<Binding>, how: Init) -> bool {
        if binding.is_none()
            && matches!(how, Init::Copy | Init::Assign | Init::Argument)
            && self.context.function.is_some()
            && matches!(from.shape, Shape::Name | Shape::Literal)
            && self.refuses_container_value(from, to, how)
        {
            return true;
        }
        if binding.is_none()
            && matches!(how, Init::Argument | Init::Copy | Init::Return)
            && self.bad_callable_source(from, to, how)
        {
            return true;
        }
        let copied = how == Init::Copy && binding.is_none();
        let is_function = |typer: &Typer, ty: QTy| matches!(typer.types.kind(ty.id), TyKind::Function(_));
        match (self.types.kind(from.ty.id), self.types.kind(to.id)) {
            (TyKind::Array(..), TyKind::Pointer(of)) if from.shape == Shape::Literal => {
                is_function(self, of) && matches!(how, Init::Copy | Init::Argument)
            }
            (TyKind::Pointer(_), TyKind::Class(..)) if self.is_of(to, "std::optional") => {
                self.held_number(to).is_some_and(|number| number != Number::Bool)
            }
            (TyKind::Array(..), TyKind::Class(..))
                if from.shape == Shape::Literal && self.is_of(to, "std::optional") =>
            {
                self.held_number(to).is_some_and(|number| number != Number::Bool)
            }
            (TyKind::Null, TyKind::Class(..)) if self.is_of(to, "std::weak_ptr") => how == Init::Assign,
            (TyKind::Class(..), TyKind::Class(..)) if self.is_of(to, "json_value") => {
                how == Init::Assign && (self.is_of(from.ty, "std::vector") || self.is_of(from.ty, "std::map"))
            }
            (TyKind::Null, TyKind::Class(..)) if self.is_of(to, "std::optional") => {
                matches!(how, Init::Copy | Init::Argument | Init::Return) && self.held_number(to).is_some()
                    || how == Init::Return && self.holds_plain_class(to)
            }
            (TyKind::Pointer(_), TyKind::Class(Owner::Library(k), _)) if binding.is_none() => {
                let holds = [
                    "std::vector",
                    "std::map",
                    "std::unordered_map",
                    "std::set",
                    "std::unordered_set",
                    "std::deque",
                    "std::list",
                ];
                holds.contains(&self.library.type_name(k)) && matches!(how, Init::Copy | Init::Argument | Init::Return)
            }
            (TyKind::Closure(_), TyKind::Class(..)) => {
                let bound = how == Init::Argument && binding == Some(Binding::Lvalue) && to.constant;
                (copied || bound) && self.is_of(to, "std::string") || copied && self.takes_plain_values(to)
            }
            (TyKind::Number(_), TyKind::Delegate(_)) => how == Init::Assign && !self.is_zero_literal(from),
            (TyKind::Closure(lambda), TyKind::Number(number)) if how == Init::Direct => {
                binding.is_none() && self.has_captures(lambda) && matches!(number, Number::Bool | Number::Int32)
            }
            (TyKind::Closure(lambda), TyKind::Number(Number::Bool)) => {
                let taken = binding.is_none() && matches!(how, Init::Copy | Init::Braces | Init::Assign);
                taken && self.has_captures(lambda)
            }
            (TyKind::Closure(_), TyKind::Number(_)) => matches!(how, Init::Braces | Init::Element) && binding.is_none(),
            (TyKind::Number(Number::Int64), TyKind::Pointer(of))
                if how == Init::Return && binding.is_none() && self.number_of(of) == Some(Number::Int64) =>
            {
                matches!(from.shape, Shape::Name | Shape::Cast)
                    && from.expr.is_some_and(|expr| self.constant(expr) == Some(Constant::Int(0)))
            }
            (TyKind::Number(_), TyKind::Pointer(of)) => {
                copied && is_function(self, of) && !self.is_zero_literal(from) && self.is_written_out(from)
            }
            (TyKind::Closure(_), TyKind::Enum(owner)) => copied && self.is_scoped(owner) == Some(true),
            (TyKind::Closure(_), TyKind::Pointer(of)) => copied && !is_function(self, of),
            (TyKind::Functions(_), TyKind::Pointer(of)) => copied && self.is_script_class(of),
            (TyKind::Pointer(own), TyKind::Pointer(of)) => {
                copied
                    && (is_function(self, of) && self.is_script_class(own)
                        || is_function(self, own) && self.is_script_class(of))
            }
            (TyKind::Number(_) | TyKind::Null, TyKind::Class(..)) => {
                let taken = binding.is_none() && matches!(how, Init::Copy | Init::Argument | Init::Return);
                taken && self.is_of(to, "std::array")
            }
            (TyKind::Array(..), TyKind::Class(..)) if from.shape == Shape::Literal => {
                let taken = binding.is_none() && matches!(how, Init::Copy | Init::Argument | Init::Return);
                taken && self.is_of(to, "std::array")
            }
            (TyKind::Class(Owner::Script(_), _), TyKind::Class(..)) => {
                let taken = binding.is_none() && matches!(how, Init::Copy | Init::Argument | Init::Return);
                let number = match self.types.kind(to.id) {
                    TyKind::Class(_, args) => {
                        self.types.args(args).first().is_some_and(|&of| self.number_of(of).is_some())
                    }
                    _ => false,
                };
                let optional =
                    how == Init::Return && from.place != Place::Object && number && self.is_of(to, "std::optional");
                taken && (optional || self.is_of(to, "std::array")) && self.has_no_conversions(from.ty)
            }
            (TyKind::Class(Owner::Library(a), x), TyKind::Class(Owner::Library(b), y)) => {
                let (own, wanted) = (self.library.type_name(a), self.library.type_name(b));
                let taken = binding.is_none()
                    && from.place != Place::Object
                    && matches!(how, Init::Copy | Init::Assign | Init::Return | Init::Argument);
                let given =
                    matches!(how, Init::Copy | Init::Assign | Init::Return | Init::Argument) && binding.is_none();
                match (own, wanted) {
                    ("std::shared_ptr" | "std::weak_ptr", "std::unique_ptr") | ("std::unique_ptr", "std::weak_ptr") => {
                        given
                    }
                    ("std::unique_ptr", "std::shared_ptr") if from.place == Place::Object && how == Init::Assign => {
                        given
                    }
                    (
                        "std::shared_ptr" | "std::unique_ptr" | "std::weak_ptr",
                        "std::shared_ptr" | "std::unique_ptr" | "std::weak_ptr",
                    ) if given && own != wanted || given && how != Init::Copy => {
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        matches!((x.first(), y.first()), (Some(&own), Some(&wanted)) if self.are_other_objects(own, wanted))
                    }
                    ("std::string" | "std::pair" | "std::vector", "std::array") => {
                        binding.is_none() && matches!(how, Init::Copy | Init::Argument | Init::Return)
                    }
                    ("std::array", "std::array") => {
                        let taken = matches!(how, Init::Copy | Init::Argument | Init::Return);
                        binding.is_none() && taken && from.ty.id != to.id
                    }
                    ("std::string", "std::optional") if how == Init::Argument => self.held_number(to).is_some(),
                    ("std::pair" | "std::vector" | "std::shared_ptr", "std::optional") => {
                        let of = self.types.args(y).first().copied();
                        let number = of.is_some_and(|of| self.number_of(of).is_some());
                        number && binding.is_none() && matches!(how, Init::Argument | Init::Return)
                    }
                    ("std::optional", "std::optional") => {
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        let (Some(&own), Some(&wanted)) = (x.first(), y.first()) else { return false };
                        let taken = matches!(how, Init::Copy | Init::Argument | Init::Return);
                        let number = self.number_of(wanted).is_some() && self.is_script_class(own);
                        number && binding.is_none() && taken && self.has_no_conversions(own)
                    }
                    ("std::shared_ptr", "std::shared_ptr")
                        if how == Init::Copy && binding.is_none() && from.shape == Shape::Name =>
                    {
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        matches!((x.first(), y.first()), (Some(&own), Some(&wanted)) if self.are_other_objects(own, wanted))
                    }
                    ("std::pair", "std::pair") => {
                        let mixed = |typer: &Typer, a: &QTy, b: &QTy| {
                            typer.is_of(*a, "std::string") && typer.number_of(*b).is_some()
                                || typer.is_of(*b, "std::string") && typer.number_of(*a).is_some()
                        };
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        matches!(how, Init::Copy | Init::Argument | Init::Return)
                            && binding.is_none()
                            && x.iter().zip(y.iter()).any(|(a, b)| mixed(self, a, b))
                    }
                    ("std::shared_ptr", "std::shared_ptr") if how == Init::Return && binding.is_none() => {
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        matches!((x.first(), y.first()), (Some(&own), Some(&wanted)) if self.are_other_objects(own, wanted))
                    }
                    _ if !taken => false,
                    ("std::unique_ptr", "std::shared_ptr") if how != Init::Copy => false,
                    ("std::shared_ptr" | "std::unique_ptr", "std::shared_ptr" | "std::unique_ptr") => {
                        let (x, y) = (Rc::clone(self.types.args(x)), Rc::clone(self.types.args(y)));
                        matches!((x.first(), y.first()), (Some(&own), Some(&wanted)) if self.are_other_objects(own, wanted))
                    }
                    _ => false,
                }
            }
            _ => false,
        }
    }

    fn are_other_objects(&mut self, own: QTy, wanted: QTy) -> bool {
        let plain = |typer: &Typer, ty: QTy| {
            !ty.constant
                && (typer.number_of(ty).is_some()
                    || typer.is_script_class(ty)
                    || ["std::string", "vec2", "color"].iter().any(|name| typer.is_of(ty, name)))
        };
        let classes = self.is_script_class(own) && self.is_script_class(wanted);
        own.id != wanted.id
            && plain(self, own)
            && plain(self, wanted)
            && (!classes || self.relation(own, wanted).is_no())
    }

    pub(super) fn sequence(&mut self, from: &Value, to: QTy, how: Init, user: bool) -> Answer<Sequence> {
        if self.is_open(from.ty) || self.is_open(to) {
            return Answer::Unknown;
        }
        let (target, binding) = self.types.referred(to);
        if self.is_known_refusal(from, target, binding, how) {
            return Answer::No;
        }
        let to_function = matches!(self.types.kind(target.id), TyKind::Pointer(of) if matches!(self.types.kind(of.id), TyKind::Function(_)));
        if to_function && self.is_of(from.ty, "vec2") {
            return Answer::Unknown;
        }
        let is_array =
            from.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::New { size: Some(_), .. }));
        if is_array && matches!(self.types.kind(target.id), TyKind::Pointer(_)) {
            return Answer::Unknown;
        }
        let is_new = from.expr.is_some_and(|expr| matches!(self.program.expr_kind(expr), ExprKind::New { .. }));
        if is_new
            && how == Init::Argument
            && binding.is_none()
            && matches!(self.types.kind(target.id), TyKind::Class(..))
        {
            // Only `new A()` for exactly this `A` is taken.
            let TyKind::Pointer(made) = self.types.kind(from.ty.id) else { return Answer::Unknown };
            let other = self.is_script_class(target) && self.are_other_objects(made, target.without_const());
            if other || self.is_of(target, "vec2") && self.is_of(made, "color") {
                return Answer::No;
            }
            return Answer::Unknown;
        }
        let answer = match binding {
            None => self.by_value(from, target.without_const(), how, user),
            Some(Binding::Lvalue) if !target.constant => self.bind_writable(from, target),
            Some(binding) => self.bind_readable(from, target, binding, how, user),
        };
        match answer {
            Answer::Yes(found) => {
                Answer::Yes(Sequence { target, binding, from_object: from.place == Place::Object, ..found })
            }
            Answer::No if matches!(how, Init::Cast(_)) && !self.cast_is_decided(from, target, binding, how) => {
                Answer::Unknown
            }
            other => other,
        }
    }

    fn cast_is_decided(&self, from: &Value, target: QTy, binding: Option<Binding>, how: Init) -> bool {
        let is_class = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Class(..));
        matches!(how, Init::Cast(CastKind::Static | CastKind::Plain))
            && binding.is_none()
            && (is_class(from.ty) || is_class(target))
    }

    fn bind_writable(&mut self, from: &Value, target: QTy) -> Answer<Sequence> {
        match (self.types.kind(from.ty.id), self.types.kind(target.id)) {
            (TyKind::Braces(_) | TyKind::Functions(_) | TyKind::Closure(_) | TyKind::Function(_), _) => {
                return Answer::Unknown;
            }
            (TyKind::Array(..), TyKind::Array(..)) if self.is_another_array(from, target) => return Answer::No,
            (TyKind::Array(..), TyKind::Array(..)) if from.ty.id != target.id => return Answer::Unknown,
            (_, TyKind::Function(_)) => return Answer::Unknown,
            _ => {}
        }
        match self.related(from.ty, target) {
            Answer::Yes(_) if from.ty.constant || from.place != Place::Object => Answer::No,
            Answer::Yes(0) => yes(Rank::Exact, 0),
            Answer::Yes(distance) => yes(Rank::Standard, distance),
            Answer::Unknown => Answer::Unknown,
            Answer::No if matches!(self.types.kind(from.ty.id), TyKind::Class(..)) => {
                let set = self.conversions(from.ty);
                let to_object = |typer: &Typer, id| {
                    let result = typer.types.signature(id).result;
                    typer.is_open(result) || typer.types.referred(result).1 == Some(Binding::Lvalue)
                };
                if set.complete && !set.list.iter().any(|one| to_object(self, one.signature)) {
                    Answer::No
                } else {
                    Answer::Unknown
                }
            }
            Answer::No => Answer::No,
        }
    }

    /// `int64 a[4]` for `int64 (&m)[3]`
    fn is_another_array(&self, from: &Value, target: QTy) -> bool {
        from.shape != Shape::Literal && self.differs(from.ty, target)
    }

    fn differs(&self, own: QTy, wanted: QTy) -> bool {
        match (self.types.kind(own.id), self.types.kind(wanted.id)) {
            _ if self.is_open(own) || self.is_open(wanted) => false,
            (TyKind::Array(own, Some(count)), TyKind::Array(wanted, Some(size))) => {
                count != size || self.differs(own, wanted)
            }
            (TyKind::Array(..), _) | (_, TyKind::Array(..)) => false,
            _ => own.id != wanted.id,
        }
    }

    fn bind_readable(
        &mut self,
        from: &Value,
        target: QTy,
        binding: Binding,
        how: Init,
        user: bool,
    ) -> Answer<Sequence> {
        match (self.types.kind(from.ty.id), self.types.kind(target.id)) {
            (_, TyKind::Function(_)) => return Answer::Unknown,
            (TyKind::Array(..), TyKind::Array(..)) if self.is_another_array(from, target) => return Answer::No,
            (_, TyKind::Array(..)) if from.ty.id != target.id => return Answer::Unknown,
            _ => {}
        }
        match self.related(from.ty, target) {
            Answer::Yes(_) if binding == Binding::Rvalue && from.place == Place::Object => Answer::No,
            Answer::Yes(_) if from.ty.constant && !target.constant => Answer::No,
            Answer::Yes(0) => yes(Rank::Exact, 0),
            Answer::Yes(distance) => yes(Rank::Standard, distance),
            Answer::No => self.by_value(from, target.without_const(), how, user),
            Answer::Unknown => Answer::Unknown,
        }
    }

    fn related(&mut self, from: QTy, to: QTy) -> Answer<u8> {
        if from.id == to.id {
            return Answer::Yes(0);
        }
        match (self.types.kind(from.id), self.types.kind(to.id)) {
            (TyKind::Class(..), TyKind::Class(..)) => {}
            _ => return Answer::No,
        }
        match self.relation(from, to) {
            Answer::Yes(Relation::Same) => Answer::Yes(0),
            Answer::Yes(Relation::Base { ambiguous: true, .. }) => Answer::Unknown,
            Answer::Yes(Relation::Base { access, .. }) => {
                if access == Access::Public {
                    Answer::Yes(self.distance(from, to))
                } else if self.is_outside(from) {
                    Answer::No
                } else {
                    Answer::Unknown
                }
            }
            Answer::No => Answer::No,
            Answer::Unknown => Answer::Unknown,
        }
    }

    fn is_outside(&self, class: QTy) -> bool {
        let TyKind::Class(Owner::Script(decl), _) = self.types.kind(class.id) else { return false };
        let Some(scope) = self.program.decl(decl).inner else { return false };
        let friends = self.program.scope_of(scope).decls().any(|one| self.program.decl(one).flags.has(Flags::FRIEND));
        self.context.class.is_none() && !friends
    }

    fn distance(&mut self, from: QTy, to: QTy) -> u8 {
        let mut level = vec![from];
        for distance in 1..DEEPEST_BASE {
            let mut next = Vec::new();
            for class in level {
                if let Answer::Yes(bases) = self.bases(class) {
                    next.extend(bases.into_iter().map(|(base, ..)| base));
                }
            }
            if next.iter().any(|base| base.id == to.id) {
                return distance;
            }
            next.dedup();
            next.truncate(64);
            level = next;
        }
        DEEPEST_BASE
    }

    fn by_value(&mut self, from: &Value, to: QTy, how: Init, user: bool) -> Answer<Sequence> {
        if from.ty.id == to.id {
            return yes(Rank::Exact, 0);
        }
        let (source, target) = (self.types.kind(from.ty.id), self.types.kind(to.id));
        match (source, target) {
            (TyKind::Braces(list), _) => match self.braces_fit(to, list, how) {
                Answer::Yes(rank) => Answer::Yes(Sequence::new(rank, 0).unsure()),
                Answer::No => Answer::No,
                Answer::Unknown => Answer::Unknown,
            },
            (_, TyKind::Void) => Answer::Unknown,
            (TyKind::Void, _) => Answer::No,
            (TyKind::Class(..), TyKind::Class(..)) => match self.related(from.ty, to) {
                Answer::Yes(distance) => yes(Rank::Standard, distance),
                Answer::No => self.class_from(from, to, how, user),
                Answer::Unknown => Answer::Unknown,
            },
            (_, TyKind::Class(..)) => self.class_from(from, to, how, user),
            (TyKind::Class(..), TyKind::Delegate(delegate)) if user => match self.by_user(from, to, how) {
                Answer::No => self.functor_to(from.ty, delegate),
                other => other,
            },
            (TyKind::Class(..), _) if user => self.by_user(from, to, how),
            (TyKind::Class(..), _) => Answer::No,
            (TyKind::Functions(set), _) => self.function_to(set, to),
            (TyKind::Closure(_), TyKind::Number(number))
                if number != Number::Bool && matches!(how, Init::Copy | Init::Argument | Init::Return) =>
            {
                Answer::No
            }
            (TyKind::Closure(lambda), _) => self.closure_to(lambda, to),
            (_, TyKind::Number(number)) => self.number_from(from, number, how),
            (_, TyKind::Enum(owner)) => match source {
                TyKind::Number(_) if how == Init::Braces && self.is_scoped(owner) != Some(false) => Answer::Unknown,
                TyKind::Enum(own)
                    if how == Init::Braces
                        && self.is_scoped(owner) != Some(false)
                        && self.is_scoped(own) != Some(true) =>
                {
                    Answer::Unknown
                }
                TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Array(..) => Answer::No,
                TyKind::Null if !matches!(how, Init::Element | Init::Compound | Init::Cast(_)) => Answer::No,
                _ => Answer::Unknown,
            },
            (TyKind::Number(_), TyKind::Null) if self.is_zero_literal(from) => Answer::Unknown,
            (TyKind::Number(_) | TyKind::Enum(_) | TyKind::Array(..) | TyKind::Pointer(_), TyKind::Null) => Answer::No,
            (TyKind::Number(_), TyKind::Pointer(_)) if how == Init::Assign && !self.is_checked_number(from) => {
                Answer::Unknown
            }
            (_, TyKind::Pointer(pointee)) => self.pointer_from(from, pointee),
            (_, TyKind::Delegate(delegate)) => match source {
                TyKind::Null => yes(Rank::Standard, 0),
                TyKind::Number(_) if self.is_zero_literal(from) => yes(Rank::Standard, 0),
                TyKind::Pointer(pointee) => match (self.types.kind(pointee.id), self.signature(delegate)) {
                    (TyKind::Function(own), Answer::Yes(wanted)) => self.same_function(own, wanted),
                    _ => Answer::Unknown,
                },
                _ => Answer::Unknown,
            },
            (TyKind::Number(_), TyKind::Closure(_)) => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn number_from(&mut self, from: &Value, to: Number, how: Init) -> Answer<Sequence> {
        let in_braces = matches!(how, Init::Braces | Init::Element);
        match self.types.kind(from.ty.id) {
            TyKind::Number(own) => {
                if in_braces {
                    match self.loses(from, own, to) {
                        Answer::Yes(()) => return Answer::No,
                        Answer::Unknown => return Answer::Unknown,
                        Answer::No => {}
                    }
                }
                let promotes = promoted_number(own) == to || (own == Number::Float32 && to == Number::Float64);
                yes(if promotes { Rank::Promotion } else { Rank::Standard }, 0)
            }
            TyKind::Enum(owner) => match (self.is_scoped(owner), self.underlying(owner)) {
                (Some(true), _) => Answer::No,
                (None, _) => Answer::Unknown,
                _ if in_braces && to.bits() < 64 => Answer::Unknown,
                (_, None) => Answer::Yes(Sequence::new(Rank::Standard, 0).unsure()),
                (_, Some(base)) if promoted_number(base) == to => yes(Rank::Promotion, 0),
                _ => yes(Rank::Standard, 0),
            },
            TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Function(_) if to == Number::Bool => {
                let checked = match self.types.kind(from.ty.id) {
                    TyKind::Pointer(to) => !matches!(self.types.kind(to.id), TyKind::Function(_)),
                    TyKind::Array(..) => from.shape == Shape::Literal,
                    _ => false,
                };
                if in_braces && checked {
                    Answer::No
                } else if in_braces {
                    Answer::Unknown
                } else {
                    yes(Rank::Standard, TO_BOOL)
                }
            }
            TyKind::Pointer(_) | TyKind::Array(..) => Answer::No,
            TyKind::Null if to == Number::Bool && matches!(how, Init::Direct | Init::Braces) => Answer::Unknown,
            TyKind::Null if how == Init::Compound || how == Init::Assign && to == Number::Bool => Answer::Unknown,
            TyKind::Null => Answer::No,
            TyKind::Delegate(_) if to != Number::Bool => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn loses(&mut self, from: &Value, own: Number, to: Number) -> Answer<()> {
        if holds_all(to, own) {
            return Answer::No;
        }
        if own.is_float() && !to.is_float() {
            return Answer::Yes(());
        }
        let varies =
            !from.ty.constant && matches!(from.shape, Shape::Name | Shape::Field | Shape::Index | Shape::Pointee);
        match from.expr.filter(|_| !varies).and_then(|expr| self.constant(expr)) {
            Some(Constant::Int(value)) if !to.is_float() && to != Number::Bool => {
                if holds(to, value) {
                    Answer::No
                } else {
                    Answer::Yes(())
                }
            }
            Some(Constant::Float(value)) if to == Number::Float32 => {
                if value.is_finite() && (value as f32).is_infinite() {
                    Answer::Yes(())
                } else {
                    Answer::No
                }
            }
            Some(_) => Answer::Unknown,
            None if varies && own == Number::Float64 && to == Number::Float32 => Answer::Yes(()),
            None if varies && !own.is_float() && to == Number::Float64 && !holds_all(Number::Int32, own) => {
                Answer::Yes(())
            }
            None if varies && !to.is_float() && to != Number::Bool && own.bits() > to.bits() => Answer::Yes(()),
            None => Answer::Unknown,
        }
    }

    pub(super) fn narrowed_integer(&mut self, from: &Value, to: QTy) -> Option<QTy> {
        let target = self.number_of(to)?;
        if target.is_float() || target == Number::Bool {
            return None;
        }
        let expr = from.expr?;
        match self.types.kind(from.ty.id) {
            TyKind::Enum(owner) if self.is_scoped(owner) == Some(false) => {
                let base = self.underlying(owner)?;
                if base.is_float() || base.bits() <= target.bits() {
                    return None;
                }
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                let loses = match self.program.decl(id).kind {
                    DeclKind::Enumerator => matches!(self.constant(expr), Some(Constant::Int(n)) if !holds(target, n)),
                    DeclKind::Variable => !from.ty.constant && from.place == Place::Object,
                    _ => false,
                };
                loses.then_some(QTy::number(base))
            }
            TyKind::Number(base)
                if !base.is_float() && is_signed(base) && !is_signed(target) && base.bits() == target.bits() =>
            {
                let varies = match self.program.expr_kind(expr) {
                    ExprKind::Call { callee, args } if args.is_empty() => {
                        let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
                        let [id] = list[..] else { return None };
                        let decl = self.program.decl(id);
                        decl.kind == DeclKind::Function
                            && decl.templates.is_empty()
                            && decl.params.is_empty()
                            && decl.body.is_some()
                            && self.program.scope_of(decl.scope).kind == ScopeKind::File
                            && !decl.flags.has(Flags::CONSTEXPR)
                            && !decl.flags.has(Flags::CONSTEVAL)
                    }
                    ExprKind::Name { .. } if from.ty.constant => {
                        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                        let decl = self.program.decl(id);
                        let Written::Value(init) = decl.init else { return None };
                        let Found::Decl(source) = self.program.found(init, &self.library) else { return None };
                        decl.kind == DeclKind::Variable
                            && self.program.scope_of(decl.scope).kind == ScopeKind::Block
                            && self.program.decl(source).kind == DeclKind::Variable
                            && !self.program.decl(source).flags.has(Flags::CONSTEXPR)
                            && self.declared(source) == from.ty.without_const()
                    }
                    _ => false,
                };
                varies.then_some(from.ty.without_const())
            }
            _ => None,
        }
    }

    fn underlying(&mut self, owner: Owner) -> Option<Number> {
        let Owner::Script(decl) = owner else { return None };
        let Some(base) = self.program.decl(decl).ty else { return Some(Number::Int32) };
        let base = self.resolve(base);
        match self.types.kind(base.id) {
            TyKind::Number(number) => Some(number),
            _ => None,
        }
    }

    pub(super) fn is_zero_literal(&self, value: &Value) -> bool {
        let kind = value.expr.map(|expr| self.program.expr_kind(expr));
        matches!(kind, Some(ExprKind::Literal(Literal::Number(number, Some(Constant::Int(0)))))
            if number.bits() >= 32)
    }

    /// `'\0'`, `false`, `-0`, `1 - 1`: no null pointer.
    fn is_written_out(&self, value: &Value) -> bool {
        let literal = |expr| matches!(self.program.expr_kind(expr), ExprKind::Literal(_));
        value.expr.is_some_and(|expr| match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus, value, .. } => literal(value),
            ExprKind::Binary { left, right, .. } => literal(left) && literal(right),
            _ => literal(expr),
        })
    }

    /// `pointer = numbers[1];` compiles, and so do many calculations; `pointer = number;` does not.
    fn is_checked_number(&self, value: &Value) -> bool {
        self.is_written_out(value)
            || value.expr.is_some_and(|expr| {
                let returned = value.place == Place::Temporary;
                match self.program.expr_kind(expr) {
                    ExprKind::Name { .. } | ExprKind::Cast { .. } => true,
                    ExprKind::Call { .. } => returned,
                    _ => false,
                }
            })
    }

    fn pointer_from(&mut self, from: &Value, pointee: QTy) -> Answer<Sequence> {
        match self.types.kind(from.ty.id) {
            TyKind::Pointer(own) => self.pointee_to(own, pointee),
            TyKind::Array(own, _) => {
                let own = own.with_const(from.ty.constant);
                if from.shape == Shape::Literal && own.id == pointee.id && !pointee.constant {
                    return Answer::Unknown;
                }
                self.pointee_to(own, pointee)
            }
            TyKind::Null => yes(Rank::Standard, 0),
            TyKind::Number(_) if self.is_zero_literal(from) => yes(Rank::Standard, 0),
            TyKind::Number(_) if self.is_written_out(from) => Answer::No,
            TyKind::Number(_) => match from.expr.and_then(|expr| self.constant(expr)) {
                Some(Constant::Int(0)) => Answer::Unknown,
                None if from.ty.constant && from.expr.is_some() && !self.is_changing_field(from) => Answer::Unknown,
                _ => Answer::No,
            },
            TyKind::Enum(_) => Answer::No,
            TyKind::Function(own) => match self.types.kind(pointee.id) {
                TyKind::Function(wanted) => self.same_function(own, wanted),
                _ => Answer::Unknown,
            },
            _ => Answer::Unknown,
        }
    }

    /// A field is constant in a constant method, but its value is not known.
    fn is_changing_field(&mut self, value: &Value) -> bool {
        let Some(expr) = value.expr else { return false };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        self.program.decl(id).kind == DeclKind::Field && !self.declared(id).constant
    }

    fn pointee_to(&mut self, own: QTy, wanted: QTy) -> Answer<Sequence> {
        let loses_const = own.constant && !wanted.constant;
        if own.id == wanted.id {
            if loses_const {
                return Answer::No;
            }
            let qualified = own.constant != wanted.constant;
            return Answer::Yes(Sequence { qualified, ..Sequence::new(Rank::Exact, 0) });
        }
        match (self.types.kind(own.id), self.types.kind(wanted.id)) {
            (TyKind::Function(_), TyKind::Void) => Answer::Unknown,
            (_, TyKind::Void) if loses_const => Answer::No,
            (_, TyKind::Void) => {
                let qualified = own.constant != wanted.constant;
                Answer::Yes(Sequence { qualified, ..Sequence::new(Rank::Standard, TO_VOID) })
            }
            (TyKind::Void, _) => Answer::No,
            (TyKind::Class(..), TyKind::Class(..)) => match self.related(own, wanted) {
                Answer::Yes(_) if loses_const => Answer::No,
                Answer::Yes(distance) => {
                    let qualified = own.constant != wanted.constant;
                    Answer::Yes(Sequence { qualified, ..Sequence::new(Rank::Standard, distance) })
                }
                Answer::No => Answer::No,
                Answer::Unknown => Answer::Unknown,
            },
            (TyKind::Number(a), TyKind::Number(b)) => {
                if a.bits() == b.bits() && a.is_float() == b.is_float() {
                    Answer::Unknown
                } else {
                    Answer::No
                }
            }
            (TyKind::Function(a), TyKind::Function(b)) => self.same_function(a, b),
            (TyKind::Pointer(a), TyKind::Pointer(b)) if a.id == b.id => {
                if a.constant == b.constant || (b.constant && wanted.constant) {
                    Answer::Yes(Sequence { qualified: true, ..Sequence::new(Rank::Exact, 0) })
                } else {
                    Answer::No
                }
            }
            (TyKind::Array(..), TyKind::Number(_)) => Answer::No,
            (TyKind::Class(..), TyKind::Number(_) | TyKind::Pointer(_))
            | (TyKind::Number(_), TyKind::Class(..) | TyKind::Pointer(_))
            | (TyKind::Pointer(_), TyKind::Class(..) | TyKind::Number(_)) => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn gives_nameless(&self, function: QTy) -> bool {
        let TyKind::Function(signature) = self.types.kind(function.id) else { return false };
        match self.types.kind(self.types.signature(signature).result.id) {
            TyKind::Enum(Owner::Script(decl)) => self.program.decl(decl).name == Symbol::NONE,
            _ => false,
        }
    }

    fn same_function(&mut self, own: SignatureId, wanted: SignatureId) -> Answer<Sequence> {
        self.same_function_but(own, wanted, [true; 2])
    }

    fn same_function_but(&mut self, own: SignatureId, wanted: SignatureId, loose: [bool; 2]) -> Answer<Sequence> {
        let types = (self.types.function_type(own), self.types.function_type(wanted));
        if self.is_open(types.0) || self.is_open(types.1) || self.gives_nameless(types.0) {
            return Answer::Unknown;
        }
        if types.0 == types.1 {
            return yes(Rank::Exact, 0);
        }
        let (own, wanted) = (Rc::clone(self.types.signature(own)), Rc::clone(self.types.signature(wanted)));
        let [result, params] = loose;
        let stands_for = own.params.len() == wanted.params.len()
            && own.variadic == wanted.variadic
            && (own.result == wanted.result || result && self.is_stored_as(own.result, wanted.result))
            && own
                .params
                .iter()
                .zip(wanted.params.iter())
                .all(|(&own, &wanted)| own.id == wanted.id || params && self.is_stored_as(own, wanted));
        if stands_for {
            Answer::Unknown
        } else {
            Answer::No
        }
    }

    fn is_stored_as(&mut self, own: QTy, wanted: QTy) -> bool {
        let ((own, binding), (wanted, other)) = (self.types.referred(own), self.types.referred(wanted));
        binding == other
            && match (self.types.kind(own.id), self.types.kind(wanted.id)) {
                (TyKind::Enum(owner), TyKind::Number(number)) => {
                    own.constant == wanted.constant && self.underlying(owner).is_none_or(|stored| stored == number)
                }
                (TyKind::Null, TyKind::Pointer(to)) => {
                    !to.constant && !matches!(self.types.kind(to.id), TyKind::Pointer(_) | TyKind::Function(_))
                }
                _ => false,
            }
    }

    fn wanted_function(&mut self, to: QTy) -> Option<SignatureId> {
        match self.types.kind(self.types.referred(to).0.id) {
            TyKind::Delegate(delegate) => self.signature(delegate).yes(),
            TyKind::Pointer(pointee) => match self.types.kind(pointee.id) {
                TyKind::Function(id) => Some(id),
                _ => None,
            },
            _ => None,
        }
    }

    pub(in crate::model) fn fixed_signature(&self, id: SignatureId) -> bool {
        let sig = self.types.signature(id);
        !sig.variadic && !self.is_open(sig.result) && !sig.params.iter().any(|&ty| self.is_open(ty))
    }

    pub(in crate::model) fn single_function(&self, expr: ExprId) -> Option<SignatureId> {
        let value = self.values.get(expr.0 as usize)?.as_ref()?;
        let TyKind::Functions(id) = self.types.kind(value.ty.id) else { return None };
        let set = self.types.set(id);
        let [one] = set.list[..] else { return None };
        let decl = one.decl?;
        (set.complete
            && one.templates == 0
            && !one.on_object
            && !self.returns_several(decl)
            && self.program.decl(decl).body.is_some()
            && self.fixed_signature(one.signature))
        .then_some(one.signature)
    }

    fn bad_callable_source(&mut self, from: &Value, to: QTy, how: Init) -> bool {
        let pointer = matches!(self.types.kind(to.id), TyKind::Pointer(of) if self.is_function(of));
        if !pointer && !matches!(self.types.kind(to.id), TyKind::Delegate(_)) {
            return false;
        }
        let Some(expr) = from.expr else { return false };
        let refused = match (self.types.kind(from.ty.id), self.program.expr_kind(expr)) {
            (TyKind::Pointer(of), ExprKind::Unary { op: Op::Amp, .. }) => self.number_of(of).is_some(),
            (TyKind::Array(..), ExprKind::Literal(Literal::Text { .. })) => true,
            (TyKind::Number(_), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(n))))) => {
                how == Init::Return && n != 0
            }
            (TyKind::Number(n), ExprKind::Call { callee, .. }) if n.is_float() => {
                self.single_function(callee).is_some_and(|id| self.types.signature(id).result.id == from.ty.id)
            }
            _ => false,
        };
        refused && self.wanted_function(to).is_some_and(|id| self.fixed_signature(id))
    }

    fn function_to(&mut self, set: SetId, to: QTy) -> Answer<Sequence> {
        if let TyKind::Number(number) = self.types.kind(to.id) {
            return if number == Number::Bool { Answer::Unknown } else { Answer::No };
        }
        let Some(wanted) = self.wanted_function(to) else { return Answer::Unknown };
        let set = self.types.set(set).clone();
        let mut unknown = !set.complete;
        for one in set.list.iter() {
            if one.templates > 0 || one.on_object {
                unknown = true;
                continue;
            }
            match self.same_function(one.signature, wanted) {
                Answer::Yes(found) => return Answer::Yes(found),
                Answer::No => {}
                Answer::Unknown => unknown = true,
            }
        }
        if unknown {
            Answer::Unknown
        } else {
            Answer::No
        }
    }

    fn takes_plain_values(&mut self, class: QTy) -> bool {
        let TyKind::Class(Owner::Script(id), _) = self.types.kind(class.id) else { return false };
        if self.is_open(class) {
            return false;
        }
        let local = self.in_plain_function()
            && self.program.bases_of(id).is_empty()
            && self.program.decl(id).templates.is_empty();
        let set = self.constructors(class);
        set.complete
            && set.list.iter().all(|one| {
                if one.templates != 0 {
                    return false;
                }
                let signature = self.types.signature(one.signature);
                if local && !signature.variadic && !signature.params.iter().any(|&ty| self.is_open(ty)) {
                    if one.explicit || signature.required > 1 {
                        return true;
                    }
                    if let Some(&param) = signature.params.first() {
                        let (target, binding) = self.types.referred(param);
                        if binding.is_some() && target.id == class.id {
                            return true;
                        }
                    }
                }
                signature
                    .params
                    .iter()
                    .all(|&param| matches!(self.types.kind(param.id), TyKind::Number(_) | TyKind::Pointer(_)))
            })
    }

    fn closure_to(&mut self, lambda: DeclId, to: QTy) -> Answer<Sequence> {
        let target = self.types.kind(to.id);
        if matches!(target, TyKind::Closure(_)) {
            return Answer::No;
        }
        let Some(wanted) = self.wanted_function(to) else { return Answer::Unknown };
        if matches!(target, TyKind::Pointer(_)) && self.has_captures(lambda) {
            return Answer::No;
        }
        let Answer::Yes(own) = self.closure(lambda) else { return Answer::Unknown };
        let tokens = &self.program.tokens;
        if matches!(target, TyKind::Pointer(_))
            && tokens.is(tokens.at_offset(self.program.decl(lambda).at), Op::OpenParen)
            && self.fixed_signature(own)
            && self.fixed_signature(wanted)
        {
            return Answer::No;
        }
        let deduced = self.program.decl(lambda).ty.is_none_or(|node| self.program.node(node) == TypeNode::Auto);
        match self.same_function_but(own, wanted, [deduced, false]) {
            Answer::Yes(_) => Answer::Yes(Sequence::new(Rank::User, 0).unsure()),
            other => other,
        }
    }

    fn functor_to(&mut self, class: QTy, delegate: DeclId) -> Answer<Sequence> {
        let set = self.operators(Op::Call, class, None);
        let wanted = self.signature(delegate).yes();
        let fits = set
            .list
            .iter()
            .any(|one| wanted.is_some_and(|wanted| self.same_function(one.signature, wanted).yes().is_some()));
        if fits {
            Answer::Yes(Sequence::new(Rank::User, 0).unsure())
        } else if set.list.is_empty() && set.complete {
            Answer::No
        } else {
            Answer::Unknown
        }
    }

    fn class_from(&mut self, from: &Value, to: QTy, how: Init, user: bool) -> Answer<Sequence> {
        if !user {
            return Answer::No;
        }
        let answer = self.by_user(from, to, how);
        if !answer.is_no() {
            return answer;
        }
        let lists_members = matches!(how, Init::Direct | Init::Braces | Init::Element | Init::Cast(_));
        if lists_members && self.may_be_aggregate(to) {
            return Answer::Unknown;
        }
        if how == Init::Assign {
            self.by_assignment(from, to)
        } else {
            Answer::No
        }
    }

    fn may_be_aggregate(&self, class: QTy) -> bool {
        match self.types.kind(class.id) {
            TyKind::Class(Owner::Script(decl), _) => self.program.decl(decl).inner.is_none_or(|scope| {
                !self.program.scope_of(scope).decls().any(|one| self.program.decl(one).kind == DeclKind::Constructor)
            }),
            TyKind::Class(Owner::Library(k), _) => self.library.type_name(k) == "std::array",
            _ => false,
        }
    }

    fn by_assignment(&mut self, from: &Value, to: QTy) -> Answer<Sequence> {
        let set = self.operators(Op::Assign, to, Some(from.ty));
        let mut unknown = !set.complete;
        for one in set.list.iter() {
            let value = if one.on_object { vec![*from] } else { vec![Value::object(to, Shape::Name), *from] };
            let id = match self.deduce(one, &[], &value) {
                Answer::Yes(id) => id,
                Answer::No => continue,
                Answer::Unknown => {
                    unknown = true;
                    continue;
                }
            };
            let signature = Rc::clone(self.types.signature(id));
            let Some(&param) = signature.params.get(usize::from(!one.on_object)) else { continue };
            match self.sequence(from, param, Init::Argument, true) {
                Answer::Yes(_) => return yes(Rank::User, 0),
                Answer::No => {}
                Answer::Unknown => unknown = true,
            }
        }
        if unknown {
            Answer::Unknown
        } else {
            Answer::No
        }
    }

    fn by_user(&mut self, from: &Value, to: QTy, how: Init) -> Answer<Sequence> {
        let direct = matches!(how, Init::Direct | Init::Braces | Init::Cast(_));
        let is_class = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Class(..));
        let (from_class, to_class) = (is_class(from.ty), is_class(to));
        let none = || Overloads { list: Rc::from([]), complete: true };
        let constructors = if to_class { self.constructors(to) } else { none() };
        let conversions = if from_class { self.conversions(from.ty) } else { none() };
        let mut unknown = !constructors.complete || !conversions.complete;
        let mut found: Vec<(SignatureId, Sequence)> = Vec::new();
        for one in constructors.list.iter().filter(|one| direct || !one.explicit) {
            let signature = Rc::clone(self.types.signature(one.signature));
            if signature.required > 1 {
                continue;
            }
            let Some(&param) = signature.params.first() else {
                if signature.variadic {
                    found.push((one.signature, Sequence::ellipsis()));
                }
                continue;
            };
            if self.types.referred(param).0.id == to.id {
                continue;
            }
            let param = match self.deduce(one, &[], &[*from]) {
                Answer::Yes(id) => self.types.signature(id).params[0],
                Answer::No => continue,
                Answer::Unknown => {
                    unknown = true;
                    continue;
                }
            };
            match self.sequence(from, param, Init::Argument, direct) {
                Answer::Yes(inner) => found.push((one.signature, inner)),
                Answer::No => {}
                Answer::Unknown => unknown = true,
            }
        }
        for one in conversions.list.iter() {
            let signature = Rc::clone(self.types.signature(one.signature));
            if !signature.constant && from.ty.constant || one.explicit && !direct {
                continue;
            }
            if one.templates > 0 {
                unknown = true;
                continue;
            }
            let result = self.value_of(signature.result, Shape::Computed);
            match self.sequence(&result, to, Init::Argument, false) {
                Answer::Yes(after) if one.explicit && after.rank != Rank::Exact => unknown = true,
                Answer::Yes(after) => found.push((one.signature, after)),
                Answer::No => {}
                Answer::Unknown => unknown = true,
            }
        }
        if found.is_empty() {
            return if unknown { Answer::Unknown } else { Answer::No };
        }
        let best = found.iter().find(|(id, own)| {
            found.iter().all(|(other, rival)| other == id || own.compare(rival) == Some(Ordering::Less))
        });
        let user = best.map(|(id, own)| (*id, own.rank));
        Answer::Yes(Sequence { user, sure: !unknown, ..Sequence::new(Rank::User, 0) })
    }

    pub fn conversion_problem(&mut self, from: &Value, to: QTy, how: Init) -> Problem {
        let plain = Problem::Convert { how, from: from.ty, to };
        let (target, binding) = self.types.referred(to);
        let own = match self.types.kind(from.ty.id) {
            TyKind::Void => return Problem::VoidValue,
            TyKind::Functions(set) => match *self.types.set(set).list {
                [one] => Some(one.signature),
                _ => None,
            },
            TyKind::Closure(lambda) => self.closure(lambda).yes(),
            TyKind::Pointer(pointee) => match self.types.kind(pointee.id) {
                TyKind::Function(id) => Some(id),
                _ => None,
            },
            _ => None,
        };
        if let (Some(own), Some(wanted)) = (own, self.wanted_function(to)) {
            if self.types.function_type(own) != self.types.function_type(wanted) {
                return Problem::Signature { from: own, to: wanted };
            }
        }
        match (binding, self.related(from.ty, target)) {
            (Some(_), Answer::Yes(_)) if from.ty.constant && !target.constant => {
                return Problem::ConstLost { from: from.ty, to };
            }
            (Some(Binding::Lvalue), Answer::Yes(_)) if from.place != Place::Object => {
                return Problem::BindTemporary { to };
            }
            (Some(_), _) => return plain,
            _ => {}
        }
        match (self.types.kind(from.ty.id), self.types.kind(target.id)) {
            (TyKind::Number(_), TyKind::Number(_)) if matches!(how, Init::Braces | Init::Element) => {
                Problem::Narrowing { from: from.ty, to }
            }
            (TyKind::Pointer(own) | TyKind::Array(own, _), TyKind::Pointer(wanted)) => {
                let own =
                    own.with_const(from.ty.constant && !matches!(self.types.kind(from.ty.id), TyKind::Pointer(_)));
                let loosened = wanted.with_const(true);
                if own.constant && !wanted.constant && matches!(self.pointee_to(own, loosened), Answer::Yes(_)) {
                    Problem::ConstLost { from: from.ty, to }
                } else {
                    plain
                }
            }
            _ => plain,
        }
    }

    pub fn common(&mut self, left: &Value, right: &Value) -> Answer<QTy> {
        if self.is_open(left.ty) || self.is_open(right.ty) {
            return Answer::Unknown;
        }
        let (a, b) = (self.decayed_type(left.ty), self.decayed_type(right.ty));
        if a.id == b.id {
            return Answer::Yes(a.with_const(b.constant));
        }
        match (self.types.kind(a.id), self.types.kind(b.id)) {
            (TyKind::Number(x), TyKind::Number(y)) => Answer::Yes(QTy::number(common_number(x, y))),
            (TyKind::Number(_), TyKind::Enum(owner)) | (TyKind::Enum(owner), TyKind::Number(_)) => {
                match (self.is_scoped(owner), self.underlying(owner)) {
                    (Some(true), _) => Answer::No,
                    (Some(false), Some(base)) => {
                        let number = if let TyKind::Number(x) = self.types.kind(a.id) { x } else { base };
                        let other = if let TyKind::Number(y) = self.types.kind(b.id) { y } else { base };
                        Answer::Yes(QTy::number(common_number(number, other)))
                    }
                    _ => Answer::Unknown,
                }
            }
            (TyKind::Enum(x), TyKind::Enum(y)) => {
                if self.is_scoped(x) == Some(true) || self.is_scoped(y) == Some(true) {
                    Answer::No
                } else {
                    Answer::Unknown
                }
            }
            (TyKind::Pointer(_) | TyKind::Delegate(_), TyKind::Null) => Answer::Yes(a),
            (TyKind::Null, TyKind::Pointer(_) | TyKind::Delegate(_)) => Answer::Yes(b),
            (TyKind::Pointer(_), TyKind::Number(_)) => self.pointer_or_zero(a, right),
            (TyKind::Number(_), TyKind::Pointer(_)) => self.pointer_or_zero(b, left),
            (TyKind::Pointer(x), TyKind::Pointer(y)) => {
                if matches!(self.pointee_to(x, y.with_const(x.constant)), Answer::Yes(_)) {
                    Answer::Yes(self.types.pointer(y.with_const(x.constant)))
                } else if matches!(self.pointee_to(y, x.with_const(y.constant)), Answer::Yes(_)) {
                    Answer::Yes(self.types.pointer(x.with_const(y.constant)))
                } else {
                    Answer::Unknown
                }
            }
            (TyKind::Class(..), _) | (_, TyKind::Class(..)) => {
                let to_right = self.convert(left, b.without_const(), Init::Copy);
                let to_left = self.convert(right, a.without_const(), Init::Copy);
                let is_class = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Class(..));
                match (to_right, to_left) {
                    (Answer::No, Answer::No) => Answer::No,
                    (Answer::Yes(_), Answer::No) if is_class(b) => Answer::Yes(b.without_const()),
                    (Answer::No, Answer::Yes(_)) if is_class(a) => Answer::Yes(a.without_const()),
                    _ => Answer::Unknown,
                }
            }
            _ => Answer::Unknown,
        }
    }

    fn pointer_or_zero(&mut self, pointer: QTy, number: &Value) -> Answer<QTy> {
        if self.is_zero_literal(number) {
            return Answer::Yes(pointer);
        }
        match number.expr.and_then(|expr| self.constant(expr)) {
            Some(Constant::Int(0)) => Answer::Unknown,
            None if number.ty.constant => Answer::Unknown,
            _ => Answer::No,
        }
    }

    pub(super) fn decayed_type(&mut self, ty: QTy) -> QTy {
        match self.types.kind(ty.id) {
            TyKind::Array(of, _) => self.types.pointer(of.with_const(ty.constant)),
            TyKind::Function(_) => self.types.pointer(ty),
            _ => ty,
        }
    }

    pub(super) fn selected_conversion(&mut self, value: &Value, result: QTy, sequence: Sequence) {
        let Sequence { sure: true, user: Some((signature, Rank::Exact)), .. } = sequence else { return };
        if !self.is_script_class(value.ty) || self.types.signature(signature).result != result {
            return;
        }
        let set = self.conversions(value.ty);
        if matches!(set.list[..], [one] if one.signature == signature) {
            self.implicit_method(value, &set, result);
        }
    }

    pub fn truth(&mut self, value: &Value) -> Answer<()> {
        if self.is_open(value.ty) {
            return Answer::Unknown;
        }
        match self.types.kind(value.ty.id) {
            TyKind::Closure(lambda) if self.has_captures(lambda) => Answer::No,
            TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Null | TyKind::Closure(_) => {
                Answer::Yes(())
            }
            TyKind::Void => Answer::No,
            TyKind::Enum(owner) => match self.is_scoped(owner) {
                Some(true) => Answer::No,
                Some(false) => Answer::Yes(()),
                None => Answer::Unknown,
            },
            TyKind::Class(..) => match self.by_user(value, QTy::BOOL, Init::Direct) {
                Answer::Yes(sequence) => {
                    self.selected_conversion(value, QTy::BOOL, sequence);
                    Answer::Yes(())
                }
                Answer::No => Answer::No,
                Answer::Unknown => Answer::Unknown,
            },
            _ => Answer::Unknown,
        }
    }

    pub fn promoted(&mut self, ty: QTy) -> QTy {
        match self.types.kind(ty.id) {
            TyKind::Number(number) => QTy::number(promoted_number(number)),
            TyKind::Enum(owner) if self.is_scoped(owner) == Some(false) => {
                self.underlying(owner).map_or(QTy::UNKNOWN, |base| QTy::number(promoted_number(base)))
            }
            TyKind::Enum(owner) if self.is_scoped(owner).is_none() => QTy::UNKNOWN,
            _ => ty,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{State, Unit};
    use crate::model::library::Library;
    use crate::model::program::Program;
    use crate::model::testing::Bench;

    fn case() -> Bench {
        let mut bench = Bench::new();
        bench.declare(DeclKind::Enum, "E", Program::FILE);
        let scoped = bench.declare(DeclKind::Enum, "K", Program::FILE);
        bench.typer.program.decls[scoped.0 as usize].flags = Flags::SCOPED;
        bench.callable(DeclKind::Delegate, "dg", Program::FILE, "int32 (int32)", Flags::default());
        bench
    }

    impl Bench {
        fn declared_as(&mut self, text: &str) -> Value {
            let ty = self.ty(text);
            let place = if text.ends_with("&&") || !text.ends_with('&') { Place::Temporary } else { Place::Object };
            Value { place, ..Value::temporary(self.typer.types.referred(ty).0, Shape::Computed) }
        }

        fn conversion(&mut self, from: &Value, to: &str, how: Init) -> &'static str {
            let to = self.ty(to);
            match self.typer.convert(from, to, how) {
                Answer::Yes(_) => "yes",
                Answer::No => "no",
                Answer::Unknown => "?",
            }
        }

        fn numeral(&mut self, number: Number, value: Constant) -> Value {
            self.literal(Literal::Number(number, Some(value)))
        }
    }

    #[test]
    fn readouts_of_the_compiler() {
        let mut bench = case();
        let all = "int32&, const int32&, int32&&, int64&, const int64&, int32*, const int32*, int64*, int32**, \
                   const int32**, E&, int32, int64, uint8, bool, float64, void*, const void*, E, K";
        for (from, yes) in [
            ("int32&", "int32&, const int32&, const int64&, int32, int64, uint8, bool, float64"),
            ("const int32&", "const int32&, const int64&, int32, int64, uint8, bool, float64"),
            ("int32&&", "const int32&, int32&&, const int64&, int32, int64, uint8, bool, float64"),
            ("int64&", "const int32&, int32&&, int64&, const int64&, int32, int64, uint8, bool, float64"),
            ("const int64&", "const int32&, int32&&, const int64&, int32, int64, uint8, bool, float64"),
            ("int32*", "int32*, const int32*, bool, void*, const void*"),
            ("const int32*", "const int32*, bool, const void*"),
            ("int64*", "int64*, bool, void*, const void*"),
            ("int32**", "int32**, bool, void*, const void*"),
            ("const int32**", "const int32**, bool, void*, const void*"),
            ("void*", "bool, void*, const void*"),
            ("const void*", "bool, const void*"),
            ("E&", "const int32&, int32&&, const int64&, E&, int32, int64, uint8, bool, float64, E"),
            ("E", "const int32&, int32&&, const int64&, int32, int64, uint8, bool, float64, E"),
            ("K", "K"),
        ] {
            let value = bench.declared_as(from);
            for to in all.split(", ") {
                let wanted = if yes.split(", ").any(|one| one == to) { "yes" } else { "no" };
                assert_eq!(bench.conversion(&value, to, Init::Argument), wanted, "{from} to {to}");
            }
        }
    }

    #[test]
    fn references_need_objects_of_their_type() {
        let mut bench = case();
        let (temporary, object) = (bench.temporary("int32"), bench.object("int32", Shape::Name));
        let (constant, wide) = (bench.object("const int32", Shape::Name), bench.object("int64", Shape::Name));
        let to = bench.ty("int32&");
        for (value, wanted) in [(temporary, "no"), (object, "yes"), (constant, "no"), (wide, "no")] {
            assert_eq!(bench.conversion(&value, "int32&", Init::Argument), wanted);
        }
        let problem = |bench: &mut Bench, value: &Value| bench.typer.conversion_problem(value, to, Init::Argument);
        assert!(matches!(problem(&mut bench, &temporary), Problem::BindTemporary { .. }));
        assert!(matches!(problem(&mut bench, &constant), Problem::ConstLost { .. }));
        assert!(matches!(problem(&mut bench, &wide), Problem::Convert { .. }));
        let pointer = bench.temporary("const int32*");
        let to = bench.ty("int32*");
        assert!(matches!(bench.typer.conversion_problem(&pointer, to, Init::Argument), Problem::ConstLost { .. }));
        assert!(matches!(bench.typer.conversion_problem(&wide, to, Init::Argument), Problem::Convert { .. }));
        let array = bench.object("int32[3]", Shape::Name);
        assert_eq!(bench.conversion(&array, "int32*", Init::Argument), "yes");
        assert_eq!(bench.conversion(&array, "int64*", Init::Argument), "no");
    }

    #[test]
    fn null_and_zero_are_pointers() {
        let mut bench = case();
        let null = bench.literal(Literal::Null);
        let zero = bench.numeral(Number::Int32, Constant::Int(0));
        let one = bench.numeral(Number::Int32, Constant::Int(1));
        assert_eq!(bench.conversion(&null, "int32*", Init::Copy), "yes");
        assert_eq!(bench.conversion(&null, "int32", Init::Copy), "no");
        assert_eq!(bench.conversion(&null, "bool", Init::Argument), "no");
        assert_eq!(bench.conversion(&zero, "int32*", Init::Copy), "yes");
        assert_eq!(bench.conversion(&one, "int32*", Init::Copy), "no");
        assert_eq!(bench.conversion(&one, "E", Init::Copy), "no");
        assert_eq!(bench.conversion(&one, "E", Init::Braces), "no");
        assert_eq!(bench.conversion(&one, "K", Init::Braces), "?");
    }

    #[test]
    fn braces_refuse_loss() {
        let mut bench = case();
        let small = bench.numeral(Number::Int32, Constant::Int(200));
        let large = bench.numeral(Number::Int32, Constant::Int(300));
        let real = bench.numeral(Number::Float64, Constant::Float(1.5));
        let huge = bench.numeral(Number::Float64, Constant::Float(1e300));
        let wide = bench.object("int64", Shape::Name);
        let fixed = bench.object("const int64", Shape::Name);
        for (value, to, wanted) in [
            (&small, "uint8", "yes"),
            (&large, "uint8", "no"),
            (&small, "int8", "no"),
            (&small, "float64", "?"),
            (&real, "int32", "no"),
            (&real, "float32", "yes"),
            (&huge, "float32", "no"),
            (&wide, "int32", "no"),
            (&wide, "uint64", "?"),
            (&fixed, "int32", "?"),
        ] {
            assert_eq!(bench.conversion(value, to, Init::Braces), wanted, "{to}");
            assert_eq!(bench.conversion(value, to, Init::Copy), "yes", "{to}");
        }
        let to = bench.ty("int32");
        assert!(matches!(bench.typer.conversion_problem(&real, to, Init::Braces), Problem::Narrowing { .. }));
    }

    #[test]
    fn functions_fit_only_their_own_signature() {
        let mut bench = case();
        let captures = bench.callable(DeclKind::Lambda, "held", Program::FILE, "int32 (int32)", Flags::CONST);
        let list = bench.typer.program.add_list([crate::model::syntax::ExprId(0)]);
        bench.typer.program.decls[captures.0 as usize].inits = list;
        for (signature, wanted) in [
            ("int32 (int32)", "yes"),
            ("int32 (int32, int32)", "no"),
            ("int32 (const int32&)", "no"),
            ("int64 (int32)", "no"),
        ] {
            let decl = bench.function(&format!("f{}", signature.len()), signature);
            let set = bench.typer.candidates(&[decl], &[]);
            let ty = bench.typer.types.functions(set).plain();
            let value = Value::temporary(ty, Shape::Name);
            assert_eq!(bench.conversion(&value, "dg", Init::Argument), wanted, "{signature}");
            assert_eq!(bench.conversion(&value, "int32 (*)(int32)", Init::Argument), wanted, "{signature}");
            assert_eq!(bench.conversion(&value, "int32", Init::Argument), "no");
            let to = bench.ty("dg");
            let problem = bench.typer.conversion_problem(&value, to, Init::Argument);
            assert_eq!(matches!(problem, Problem::Signature { .. }), wanted == "no");
        }
        let lambda = bench.typer.types.id(TyKind::Closure(captures)).plain();
        let lambda = Value::temporary(lambda, Shape::Computed);
        assert_eq!(bench.conversion(&lambda, "int32 (*)(int32)", Init::Argument), "no");
        assert_ne!(bench.conversion(&lambda, "dg", Init::Argument), "no");
    }

    #[test]
    fn common_types() {
        let mut bench = case();
        for (left, right, wanted) in [
            ("int8", "uint8", "int32"),
            ("int8", "int8", "int8"),
            ("bool", "uint32", "uint32"),
            ("int32", "uint32", "uint32"),
            ("uint32", "int64", "int64"),
            ("int64", "uint64", "uint64"),
            ("uint64", "float32", "float32"),
            ("float32", "float64", "float64"),
            ("E", "int32", "int32"),
            ("E", "E", "E"),
            ("int32*", "const int32*", "const int32*"),
            ("int32*", "nullptr", "int32*"),
        ] {
            for (left, right) in [(left, right), (right, left)] {
                let (a, b, wanted) = (bench.temporary(left), bench.temporary(right), bench.ty(wanted));
                assert_eq!(bench.typer.common(&a, &b).yes(), Some(wanted), "{left} {right}");
            }
        }
        for (left, right) in [("int32", "int32*"), ("K", "int32"), ("K", "E")] {
            let (a, b) = (bench.temporary(left), bench.temporary(right));
            assert!(bench.typer.common(&a, &b).is_no(), "{left} {right}");
        }
        let (short, long) = (
            bench.literal(Literal::Text { wide: false, length: 1 }),
            bench.literal(Literal::Text { wide: false, length: 2 }),
        );
        let wanted = bench.ty("const char*");
        assert_eq!(bench.typer.common(&short, &long).yes(), Some(wanted));
    }

    #[test]
    fn conditions_and_promotion() {
        let mut bench = case();
        for (ty, wanted) in [("float64", true), ("int32*", true), ("nullptr", true), ("E", true), ("K", false)] {
            let value = bench.temporary(ty);
            let answer = bench.typer.truth(&value);
            assert!(answer.is_no() != wanted, "{ty}");
        }
        for (ty, wanted) in [
            ("char", "int32"),
            ("uint16", "int32"),
            ("uint32", "uint32"),
            ("float32", "float32"),
            ("E", "int32"),
            ("K", "K"),
        ] {
            let (ty, wanted) = (bench.ty(ty), bench.ty(wanted));
            assert_eq!(bench.typer.promoted(ty), wanted);
        }
    }

    #[test]
    fn objects_with_a_call_operator_are_delegates() {
        let source =
            "delegate int32 Op(int32); struct A { int32 k; int32 operator()(int32 x) const { return x + k; } }; \
                      struct B { int32 k; }; void f(A a, B b) { a; b; }";
        let library = Library::load();
        let program = Program::build(&Unit::new(source, "t.em").expect("readable"), &State::default(), &library);
        let mut typer = Typer::new(program, library);
        let [a, b, op] = ["A", "B", "Op"].map(|name| {
            let name = typer.program.tokens.names.find(name).expect("a name");
            typer.program.scope_of(Program::FILE).named(name).next().expect("a declaration")
        });
        let op = typer.types.id(TyKind::Delegate(op)).plain();
        let [functor, plain] =
            [a, b].map(|decl| Value::object(typer.types.class(Owner::Script(decl), &[]).plain(), Shape::Name));
        assert!(matches!(typer.convert(&functor, op, Init::Copy), Answer::Yes(_)));
        assert!(typer.convert(&plain, op, Init::Copy).is_no());
    }

    #[test]
    fn open_types_prove_nothing() {
        let mut bench = case();
        let (open, known) = (bench.temporary("what"), bench.temporary("int32"));
        for to in ["int32", "int32*", "E", "int32&"] {
            assert_eq!(bench.conversion(&open, to, Init::Argument), "?");
        }
        assert_eq!(bench.conversion(&known, "what*", Init::Argument), "?");
        assert_eq!(bench.conversion(&known, "std::vector<what>", Init::Argument), "?");
        assert!(!bench.typer.truth(&open).is_no() && !bench.typer.common(&open, &known).is_no());
    }
}

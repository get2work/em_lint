use super::call::UNKNOWN_FUNCTION;
use super::convert::common_number;
use super::init::FUNCTION_TARGET;
use super::{Answer, Call, Choice, Init, Place, Rank, Relation, Shape, Typer, Use, Value};
use crate::base::HashSet;
use crate::model::library::Chosen;
use crate::model::problem::{Kind, Parts, Problem, Report};
use crate::model::program::{Access, DeclId, DeclKind, Extent, Flags, Found, Init as Written, Live, Program};
use crate::model::syntax::{Arm, Constant, ExprId, ExprKind, Literal, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Number, Overloads, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

static COMPETING_BUILTIN: Kind = Kind {
    rule: "operand",
    text: "`{name}` is ambiguous for {type} and {type2}: a built-in operator also fits",
    live: &[Live::Always],
    silent: None,
};
pub(super) static MATCH_ARMS: Kind = Kind {
    rule: "operand",
    text: "the results {type} and {type2} of `match` have no common type",
    live: &[Live::Always],
    silent: None,
};
static ENUM_KEY_STEP: Kind = Kind {
    rule: "operand",
    text: "to increment or decrement this element of {type}, first store the {type2} key in a variable",
    live: &[Live::Always],
    silent: None,
};
static ENUM_KEY_ADD: Kind = Kind {
    rule: "operand",
    text: "to use `+=` on this element of {type}, first store the {type2} key in a variable",
    live: &[Live::Always],
    silent: None,
};
pub(in crate::model) static NO_ADDRESS: Kind = Kind {
    rule: "operand",
    text: "`&` needs a variable, field, element or function, not a value of type {type}",
    live: &[Live::Always],
    silent: None,
};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Outcome {
    Yes(QTy),
    No,
    LeftIsConst,
    Unknown,
}

pub(super) enum Converted {
    One(Value),
    Nothing,
    Unknown,
}

fn is_comparison(op: Op) -> bool {
    matches!(op, Op::Equal | Op::NotEqual | Op::Less | Op::Greater | Op::LessEqual | Op::GreaterEqual)
}

fn needs_integers(op: Op) -> bool {
    matches!(op, Op::Percent | Op::Amp | Op::Pipe | Op::Caret | Op::ShiftLeft | Op::ShiftRight)
}

fn sure(proven: bool) -> Outcome {
    if proven {
        Outcome::No
    } else {
        Outcome::Unknown
    }
}

pub(super) fn is_plain(value: &Value) -> bool {
    matches!(value.shape, Shape::Name | Shape::Literal)
}

pub(super) fn is_stored(value: &Value) -> bool {
    is_plain(value) || value.shape == Shape::Field
}

pub(super) fn is_stored_or_called(value: &Value) -> bool {
    is_stored(value) || value.shape == Shape::Call
}

fn is_held(value: &Value) -> bool {
    is_stored_or_called(value) || value.shape == Shape::Index
}

fn is_made(value: &Value) -> bool {
    is_held(value) || matches!(value.shape, Shape::Computed | Shape::Cast)
}

impl Typer {
    fn is_operator_owner(&self, value: &Value) -> bool {
        matches!(self.types.kind(value.ty.id), TyKind::Class(..) | TyKind::Enum(_))
    }

    pub(super) fn is_class_value(&self, value: &Value) -> bool {
        matches!(self.types.kind(value.ty.id), TyKind::Class(..))
    }

    fn is_address(&self, value: &Value) -> bool {
        matches!(self.types.kind(value.ty.id), TyKind::Pointer(_) | TyKind::Array(..))
    }

    pub(super) fn number_of(&self, ty: QTy) -> Option<Number> {
        match self.types.kind(ty.id) {
            TyKind::Number(number) => Some(number),
            _ => None,
        }
    }

    fn scoped_operand(&self, value: &Value) -> Option<bool> {
        match self.types.kind(value.ty.id) {
            TyKind::Enum(owner) => self.is_scoped(owner),
            _ => Some(false),
        }
    }

    pub fn operator(&mut self, op: Op, left: &Value, right: Option<&Value>) -> Answer<QTy> {
        let outcome = match right {
            Some(right) => self.binary_outcome(op, left, right),
            None => self.unary_outcome(op, left),
        };
        match outcome {
            Outcome::Yes(ty) => Answer::Yes(ty),
            Outcome::No | Outcome::LeftIsConst => Answer::No,
            Outcome::Unknown => Answer::Unknown,
        }
    }

    pub(super) fn declared_operator(&mut self, op: Op, left: &Value, right: Option<&Value>) -> Outcome {
        let set = self.operators(op, left.ty, right.map(|right| right.ty));
        if set.list.is_empty() {
            return sure(set.complete);
        }
        if set.complete
            && matches!(op, Op::Greater | Op::Less | Op::Equal | Op::Plus | Op::PlusAssign | Op::ShiftLeft)
            && !self.context.behind_return
            && right.is_some_and(|right| self.only_base_friend(op, &set, left, right))
        {
            return Outcome::No;
        }
        let args = [*left, right.copied().unwrap_or(*left)];
        let args = &args[..1 + usize::from(right.is_some())];
        match self.chosen_operator(op, &set, args) {
            Chosen::One(result) => Outcome::Yes(result),
            Chosen::Const if set.complete => Outcome::LeftIsConst,
            Chosen::Nothing => sure(set.complete),
            _ => Outcome::Unknown,
        }
    }

    fn only_base_friend(&mut self, op: Op, set: &Overloads, left: &Value, right: &Value) -> bool {
        let [one] = &set.list[..] else { return false };
        let Some(id) = one.decl else { return false };
        let friend = *self.program.decl(id);
        let fits = if op == Op::ShiftLeft {
            right.ty.id == QTy::INT32.id && self.plain_operator_body()
        } else {
            left.ty.id == right.ty.id
        };
        if !fits
            || !friend.flags.has(Flags::FRIEND)
            || friend.body.is_none()
            || left.expr.is_none()
            || right.expr.is_none()
            || !friend.templates.is_empty()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
            || self.context.class.is_some()
            || self.context.arguments.is_some()
            || !self.is_script_class(left.ty)
            || !self.has_no_conversions(left.ty)
        {
            return false;
        }
        let Answer::Yes(bases) = self.bases(left.ty) else { return false };
        if op == Op::Greater && self.plain_operator_body() && friend.scope == Program::FILE {
            let mut ty = left.ty;
            let mut seen = HashSet::default();
            while seen.insert(ty.id) {
                let Some((class, args)) = self.class_of(ty) else { break };
                let Some(class) = self.definition(class) else { break };
                let decl = self.program.decl(class);
                let Some(inner) = decl.inner.filter(|_| decl.scope == Program::FILE) else { break };
                let scope = self.program.scope_of(inner);
                let owns = scope.named(friend.name).any(|id| self.program.decl(id).at == friend.at);
                if owns && ty.id != left.ty.id && !decl.templates.is_empty() {
                    return true;
                }
                if owns || !args.is_empty() || !decl.templates.is_empty() || decl.flags.has(Flags::SPECIALIZED) {
                    break;
                }
                let Answer::Yes(parents) = self.bases(ty) else { break };
                match parents[..] {
                    [] => return true,
                    [(parent, Access::Public, false)] => ty = parent,
                    _ => break,
                }
            }
        }
        bases.iter().any(|&(base, ..)| {
            let Some((class, _)) = self.class_of(base) else { return false };
            let Some(class) = self.definition(class) else { return false };
            let decl = self.program.decl(class);
            let Some(inner) = decl.inner.filter(|_| !decl.templates.is_empty()) else { return false };
            self.program.scope_of(inner).named(friend.name).any(|mark| self.program.decl(mark).at == friend.at)
        })
    }

    fn chosen_operator(&mut self, op: Op, set: &Overloads, args: &[Value]) -> Chosen {
        let by_type = |value: &Value| matches!(self.types.kind(value.ty.id), TyKind::Class(..) | TyKind::Array(..));
        let one = |value: &Value| (value.ty, value.place as u8, value.shape as u8);
        let cacheable = self.instances.element.is_none() && args.iter().all(by_type);
        let key = cacheable.then(|| (op, one(&args[0]), args.get(1).map(one)));
        let known = key.and_then(|key| self.library.operators_chosen.borrow().get(&key).copied());
        if let Some(known) = known {
            return known;
        }
        let call = Call { object: None, explicit: &[], args, how: Init::Argument };
        let (choice, selected) = self.rank_call(set, call, None);
        let chosen = match choice {
            Choice::One { candidate, result } => {
                let own = matches!(set.list.iter().find(|one| one.decl == candidate.decl), Some(one) if one.on_object);
                // The compiler never makes the reversed `r == s` of a free template.
                if own || !matches!(op, Op::Equal | Op::Spaceship) {
                    let (object, args) = if own { (args.first(), &args[1..]) } else { (None, args) };
                    let call = Call { object, explicit: &[], args, how: Init::Argument };
                    self.need_instance(set, &candidate, call);
                    if self.checks_index_use() && set.complete && (set.list.len() == 1 || candidate.library.is_some()) {
                        self.read_parameters(&candidate, args);
                    }
                } else if op == Op::Equal && selected.is_some() {
                    self.implicit_equality(set, &candidate, args);
                }
                Chosen::One(result)
            }
            Choice::Const => Chosen::Const,
            Choice::Count { .. } | Choice::Argument { .. } | Choice::Nothing => Chosen::Nothing,
            Choice::Ambiguous | Choice::Unknown => Chosen::Unknown,
        };
        if let Some(key) = key {
            self.library.operators_chosen.borrow_mut().insert(key, chosen);
        }
        chosen
    }

    pub(super) fn converted_operand(&mut self, value: &Value) -> Converted {
        if !self.is_class_value(value) {
            return Converted::One(*value);
        }
        let set = self.conversions(value.ty);
        let mut found: Option<QTy> = None;
        for one in set.list.iter() {
            let signature = self.types.signature(one.signature);
            let (result, constant) = (signature.result, signature.constant);
            if one.explicit || (value.ty.constant && !constant) {
                continue;
            }
            let target = self.types.referred(result).0;
            if one.templates > 0 || self.is_open(target) {
                return Converted::Unknown;
            }
            if matches!(self.types.kind(target.id), TyKind::Class(..)) {
                continue;
            }
            if found.is_some_and(|known| self.types.referred(known).0.id != target.id) {
                return Converted::Unknown;
            }
            found = Some(result);
        }
        match found {
            _ if !set.complete => Converted::Unknown,
            Some(result) => Converted::One(self.value_of(result, Shape::Computed)),
            None => Converted::Nothing,
        }
    }

    fn binary_outcome(&mut self, op: Op, left: &Value, right: &Value) -> Outcome {
        let outcome = self.model_outcome(op, left, right);
        let outcome = self.settled(outcome, op, left, Some(right));
        let is_unknown = outcome == Outcome::Unknown || matches!(outcome, Outcome::Yes(ty) if ty.is_unknown());
        if is_unknown && self.gives_number(op, left, right) && !self.may_be_declared(op, left, Some(right)) {
            return Outcome::Yes(QTy::INT32);
        }
        outcome
    }

    /// `vec3 + vec2` is an `int32` for the compiler, and so is `mat4 * vec3`.
    fn gives_number(&self, op: Op, left: &Value, right: &Value) -> bool {
        const VECTORS: [&str; 3] = ["vec2", "vec3", "vec4"];
        let kind = |value: &Value| VECTORS.iter().position(|name| self.is_of(value.ty, name));
        match op {
            Op::Plus | Op::Minus => kind(left).zip(kind(right)).is_some_and(|(a, b)| a != b),
            Op::Star => {
                self.is_of(left.ty, "mat4") && matches!(kind(right), Some(1 | 2))
                    || self.is_of(left.ty, "quat") && kind(right) == Some(1)
            }
            _ => false,
        }
    }

    fn settled(&mut self, outcome: Outcome, op: Op, left: &Value, right: Option<&Value>) -> Outcome {
        let is_unknown = match outcome {
            Outcome::Yes(ty) => ty.is_unknown(),
            _ => outcome == Outcome::Unknown,
        };
        // `operator+(std::string_view, const std::string&)` is listed, but the compiler finds no `+` for a view.
        let hidden = op == Op::Plus && self.is_of(left.ty, "std::string_view");
        if !self.is_vector_by_float32(op, left, right)
            && (!(is_unknown || hidden) || !self.is_refused_form(op, left, right))
        {
            return outcome;
        }
        if self.may_be_declared(op, left, right) {
            Outcome::Unknown
        } else {
            Outcome::No
        }
    }

    fn may_be_declared(&mut self, op: Op, left: &Value, right: Option<&Value>) -> bool {
        let other = right.map(|right| right.ty);
        let by_script = [op, Op::Equal, Op::Spaceship]
            .iter()
            .any(|&op| self.operators(op, left.ty, other).list.iter().any(|one| one.decl.is_some()));
        let converts = [Some(left), right].into_iter().flatten().any(|value| {
            matches!(self.types.kind(value.ty.id), TyKind::Class(Owner::Script(_), _))
                && (!matches!(self.converted_operand(value), Converted::Nothing) || self.converts_to_class(value.ty))
        });
        let can_grow = self.program.extent == Extent::Part;
        can_grow || by_script || converts || self.has_far_operator(op, [Some(left.ty), other])
    }

    fn converts_to_class(&mut self, ty: QTy) -> bool {
        let set = self.conversions(ty);
        set.list.iter().any(|one| {
            let result = self.types.referred(self.types.signature(one.signature).result).0;
            !one.explicit && matches!(self.types.kind(result.id), TyKind::Class(..))
        })
    }

    /// Declared in a namespace for one of these types. Which places see it is not decided here.
    pub(super) fn has_far_operator(&mut self, op: Op, operands: [Option<QTy>; 2]) -> bool {
        self.far_operator_decls(Symbol::operator(op)).iter().any(|&decl| {
            let params: Vec<DeclId> = self.program.list(self.program.decl(decl).params).collect();
            params.into_iter().any(|param| {
                let ty = self.declared(param);
                let ty = self.types.referred(ty).0;
                self.is_open(ty) || operands.iter().flatten().any(|own| own.id == ty.id)
            })
        })
    }

    /// Ambiguous for the compiler; `vec3 * float64` is not.
    fn is_vector_by_float32(&self, op: Op, left: &Value, right: Option<&Value>) -> bool {
        op == Op::Star
            && right.is_some_and(|right| self.number_of(right.ty) == Some(Number::Float32))
            && ["vec2", "vec3", "vec4"].iter().any(|name| self.is_of(left.ty, name))
    }

    fn library_class(&self, value: &Value) -> Option<u16> {
        match self.types.kind(value.ty.id) {
            TyKind::Class(Owner::Library(k), _) => Some(k),
            _ => None,
        }
    }

    /// `frame_t`, `key_state_t` and the like have no operators at all.
    fn has_no_operators(&self, op: Op, left: &Value, right: Option<&Value>) -> bool {
        let is_opaque = |value: &Value| self.library_class(value).is_some_and(|k| self.library.refuses(k, "any"));
        !matches!(op, Op::Comma | Op::And | Op::Or | Op::Assign)
            && !self.is_open(left.ty)
            && !right.is_some_and(|right| self.is_open(right.ty))
            && (is_opaque(left) || right.is_some_and(is_opaque))
    }

    fn is_refused_form(&self, op: Op, left: &Value, right: Option<&Value>) -> bool {
        if self.has_no_operators(op, left, right) {
            return true;
        }
        let Some((k, form)) = self.operator_form(op, left, right) else { return false };
        // Asked with an enum of the script only, `code != std::errc::invalid_argument` compiles.
        let is_library_enum = |value: &Value| matches!(self.types.kind(value.ty.id), TyKind::Enum(Owner::Library(_)));
        if is_library_enum(left) || right.is_some_and(is_library_enum) {
            return false;
        }
        let class = right.filter(|_| self.library_class(left) != Some(k)).unwrap_or(left).ty;
        self.library.refuses(k, &form) && !self.compares_contents(op, class)
    }

    /// `std::optional<A>` compares like its `A`.
    fn uncompared_element(&mut self, op: Op, left: &Value, right: &Value) -> Option<(Op, QTy)> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(left.ty.id) else { return None };
        if left.ty.id != right.ty.id || self.program.extent == Extent::Part {
            return None;
        }
        let used = match (self.library.type_name(k), op) {
            ("std::vector" | "std::pair" | "std::tuple" | "std::optional" | "std::array", Op::Equal | Op::NotEqual) => {
                Op::Equal
            }
            ("std::vector" | "std::pair" | "std::tuple" | "std::optional" | "std::array", Op::Less) => Op::Less,
            ("std::vector" | "std::pair" | "std::tuple" | "std::array", Op::Greater) => Op::Less,
            ("std::vector" | "std::pair" | "std::tuple", Op::LessEqual | Op::GreaterEqual) => Op::Less,
            ("std::optional", Op::Greater) => Op::Greater,
            _ => return None,
        };
        let is_group = self.is_of(left.ty, "std::pair") || self.is_of(left.ty, "std::tuple");
        let mut elements = self.types.args(args).to_vec();
        elements.truncate(if is_group { elements.len() } else { 1 });
        if elements.iter().any(|&element| self.is_open(element)) {
            return None;
        }
        let by_script = [op, Op::Equal, Op::Spaceship]
            .iter()
            .any(|&op| self.operators(op, left.ty, Some(right.ty)).list.iter().any(|one| one.decl.is_some()));
        let by_script = by_script || self.has_far_operator(op, [Some(left.ty), None]);
        elements.into_iter().filter(|_| !by_script).find_map(|element| {
            let one = Value::object(element.with_const(true), Shape::Computed);
            if self.is_script_class(element) {
                return self.operator(used, &one, Some(&one)).is_no().then_some((used, element.without_const()));
            }
            self.uncompared_element(used, &one, &one)
        })
    }

    fn missing_comparison(&mut self, op: Op, left: &Value, right: &Value) -> Option<Problem> {
        if !matches!(op, Op::Equal | Op::NotEqual | Op::Greater | Op::Less)
            || self.library_class(left).is_none() && self.library_class(right).is_none()
            || self.is_open(left.ty)
            || self.is_open(right.ty)
            || !self.plain_operator_body()
        {
            return None;
        }
        for candidate in [op, Op::Equal, Op::Spaceship] {
            if !self.free_operator_decls(Symbol::operator(candidate)).is_empty() {
                return None;
            }
        }
        let args = |ty: QTy| match self.types.kind(ty.id) {
            TyKind::Class(Owner::Library(_), args) => Some(self.types.args(args).clone()),
            _ => None,
        };
        let (a, b) = (left.ty, right.ty);
        let missing = |x: QTy, y: QTy| Problem::Operand { op, left: x, right: Some(y) };
        if a.id == b.id && self.is_of(a, "std::map") && matches!(op, Op::NotEqual | Op::Greater) {
            let parts = args(a)?;
            let [key, item] = parts[..] else { return None };
            return (self.number_of(key).is_some() && self.lacks_comparison(op, item, item)).then_some(missing(a, b));
        }
        if op == Op::Equal && self.is_of(a, "std::optional") {
            let item = *args(a)?.first()?;
            let pointer = matches!(self.types.kind(b.id), TyKind::Pointer(to) if self.is_script_class(to));
            return (self.is_of(item, "std::string") && pointer).then_some(missing(item, b));
        }
        if self.is_of(b, "std::optional") {
            let item = *args(b)?.first()?;
            self.number_of(item)?;
            if op == Op::Equal && a.id == TyId::NULL {
                return Some(missing(item, a));
            }
            if op == Op::Less && self.lacks_comparison(op, a, item) {
                return Some(missing(a, item));
            }
            return None;
        }
        if op != Op::Equal || a.id == b.id {
            return None;
        }
        let elements = args(a)?;
        let element = if self.is_of(a, "std::pair") && self.is_of(b, "std::pair") {
            let other = args(b)?;
            let mut pair = elements.iter().zip(other.iter());
            pair.find_map(|(&x, &y)| (x == y && self.is_script_class(x)).then_some(x))?
        } else if self.is_of(a, "std::variant") && elements.contains(&b) {
            b
        } else {
            return None;
        };
        self.lacks_comparison(op, element, element).then_some(missing(element, element))
    }

    fn lacks_comparison(&mut self, op: Op, object: QTy, other: QTy) -> bool {
        self.is_script_class(object)
            && self.has_no_conversions(object)
            && [op, Op::Spaceship].into_iter().all(|candidate| {
                let set = self.operators(candidate, object, Some(other));
                set.complete && set.list.is_empty()
            })
    }

    fn compares_contents(&self, op: Op, class: QTy) -> bool {
        let TyKind::Class(_, args) = self.types.kind(class.id) else { return false };
        is_comparison(op)
            && self.is_of(class, "std::optional")
            && !self.types.args(args).first().is_some_and(|&of| self.number_of(of).is_some())
    }

    /// The key in the table of refused operators: operator and kind of the other operand, `r` when the class is on the right.
    fn operator_form(&self, op: Op, left: &Value, right: Option<&Value>) -> Option<(u16, String)> {
        if op == Op::PlusAssign && self.is_of(left.ty, "std::string") {
            let named = right.filter(|value| value.shape == Shape::Name);
            if let Some(TyKind::Pointer(to)) = named.map(|right| self.types.kind(right.ty.id)) {
                if matches!(
                    self.types.kind(to.id),
                    TyKind::Void | TyKind::Function(_) | TyKind::Pointer(_) | TyKind::Class(Owner::Library(_), _)
                ) && !self.is_open(to)
                {
                    return Some((self.library_class(left)?, "+=:p".to_string()));
                }
            }
        }
        let op = op.text();
        let Some(right) = right else { return self.library_class(left).map(|k| (k, format!("{op}:1"))) };
        match (self.library_class(left), self.library_class(right)) {
            (Some(k), _) if left.ty.id == right.ty.id => Some((k, format!("{op}:s"))),
            (Some(k), Some(other)) => Some((k, format!("{op}:{}", self.library.type_name(other)))),
            (Some(k), None) => Some((k, format!("{op}:{}", self.kind_beside(k, right)?))),
            (None, Some(k)) => Some((k, format!("r{op}:{}", self.kind_beside(k, left)?))),
            _ => None,
        }
    }

    /// `h`: an iterator of a text, which is a `char*`.
    fn kind_beside(&self, k: u16, value: &Value) -> Option<&'static str> {
        let is_text = |to: QTy| self.types.kind(to.id) == TyKind::Number(Number::Char);
        match self.types.kind(value.ty.id) {
            TyKind::Pointer(to) if is_text(to) && self.library.type_name(k).ends_with("_iterator") => Some("h"),
            _ => self.operand_kind(value),
        }
    }

    pub(super) fn operand_kind(&self, value: &Value) -> Option<&'static str> {
        Some(match self.types.kind(value.ty.id) {
            TyKind::Number(Number::Bool) => "b",
            TyKind::Number(Number::Wchar) => return None,
            TyKind::Number(Number::Char) => "c",
            TyKind::Number(number) if number.is_float() => "f",
            TyKind::Number(_) if self.is_zero_literal(value) => "z",
            TyKind::Number(_) => "i",
            TyKind::Null => "n",
            TyKind::Array(of, _) if self.number_of(of) == Some(Number::Wchar) => return None,
            TyKind::Array(..) if value.shape == Shape::Literal => "t",
            TyKind::Pointer(to) => match self.types.kind(to.id) {
                TyKind::Number(Number::Char | Number::Wchar) => return None,
                TyKind::Number(_) => "p",
                TyKind::Class(Owner::Script(_), _) => "o",
                _ => return None,
            },
            TyKind::Enum(owner) => match self.is_scoped(owner)? {
                true => "e",
                false => "u",
            },
            TyKind::Class(Owner::Script(_), _) => "k",
            _ => return None,
        })
    }

    fn model_outcome(&mut self, op: Op, left: &Value, right: &Value) -> Outcome {
        if self.is_open(left.ty) || self.is_open(right.ty) {
            return Outcome::Unknown;
        }
        if !self.is_operator_owner(left) && !self.is_operator_owner(right) {
            return self.builtin_binary(op, left, right);
        }
        let declared = self.declared_binary(op, left, right);
        let classes = self.is_class_value(left) || self.is_class_value(right);
        match declared {
            Outcome::No if !classes => self.builtin_binary(op, left, right),
            Outcome::Yes(ty) if !classes => match self.builtin_binary(op, left, right) {
                Outcome::Yes(own) if own != ty => Outcome::Unknown,
                _ => declared,
            },
            Outcome::No | Outcome::LeftIsConst => match (self.converted_operand(left), self.converted_operand(right)) {
                (Converted::Unknown, _) | (_, Converted::Unknown) => Outcome::Unknown,
                (Converted::Nothing, _) | (_, Converted::Nothing) => declared,
                (Converted::One(a), Converted::One(b)) => match self.builtin_binary(op, &a, &b) {
                    Outcome::Yes(ty) => Outcome::Yes(ty),
                    _ => Outcome::Unknown,
                },
            },
            _ => declared,
        }
    }

    fn competing_builtin(&mut self, op: Op, left: &Value, right: &Value) -> bool {
        if !matches!(op, Op::Plus | Op::Minus | Op::Star)
            || left.shape != Shape::Name
            || left.place != Place::Object
            || left.ty.constant
            || !is_plain(right)
            || !self.is_script_class(left.ty)
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.class.is_some()
            || self.program.extent != Extent::Whole
            || !self.program.unread.is_empty()
        {
            return false;
        }
        let Some(caller) = self.context.function.map(|id| self.program.decl(id)) else { return false };
        if caller.scope != Program::FILE || !caller.templates.is_empty() || caller.flags.has(Flags::SPECIALIZED) {
            return false;
        }
        if let Some(lambda) = self.context.lambda {
            let Some(expr) = left.expr else { return false };
            let Found::Decl(receiver) = self.program.found(expr, &self.library) else { return false };
            if self.has_captures(lambda)
                || !self.program.decl(lambda).templates.is_empty()
                || self.program.decl(receiver).scope != Program::FILE
            {
                return false;
            }
        }
        let Some((class, args)) = self.class_of(left.ty) else { return false };
        let Some(rhs) = self.number_of(right.ty) else { return false };
        if !args.is_empty()
            || self.program.decl(class).flags.has(Flags::INCOMPLETE)
            || rhs.is_float()
            || self.promoted(right.ty).id != right.ty.id
        {
            return false;
        }
        let operators = self.operators(op, left.ty, Some(right.ty));
        let [member] = operators.list[..] else { return false };
        let signature = self.types.signature(member.signature);
        let product = op == Op::Star;
        let param = match signature.params[..] {
            [param] if !product => param,
            [first, param] if product && !member.on_object && self.plain_operator_body() => {
                let (of, binding) = self.types.referred(first);
                if binding != Some(Binding::Lvalue)
                    || !of.constant
                    || of.id != left.ty.id
                    || signature.result != left.ty
                {
                    return false;
                }
                param
            }
            _ => return false,
        };
        let Some(number) = self.number_of(param) else { return false };
        if !operators.complete
            || number.is_float()
            || number.is_signed() != rhs.is_signed()
            || number.bits() <= rhs.bits()
            || signature.constant
            || product && self.written_operators(op) != 1
        {
            return false;
        }
        let conversions = self.conversions(left.ty);
        let mut implicit = conversions.list.iter().filter(|one| !product || !one.explicit);
        let Some(&conversion) = implicit.next() else { return false };
        let signature = self.types.signature(conversion.signature);
        if !conversions.complete
            || implicit.next().is_some()
            || !signature.params.is_empty()
            || signature.constant != product
        {
            return false;
        }
        for one in [member, conversion] {
            let Some(id) = one.decl else { return false };
            let decl = self.program.decl(id);
            let free = product && one == member;
            if one.on_object == free
                || one.explicit
                || one.templates != 0
                || self.is_constrained(&one)
                || self.types.signature(one.signature).variadic
                || free && (decl.scope != Program::FILE || decl.flags.has(Flags::FRIEND))
                || !free && self.program.scope_of(decl.scope).owner != Some(class)
                || decl.body.is_none()
                || decl.flags.has(Flags::LVALUE_ONLY.with(Flags::RVALUE_ONLY).with(Flags::DELETED))
                || decl.access != Access::Public
            {
                return false;
            }
        }
        let Converted::One(converted) = self.converted_operand(left) else { return false };
        let place = if product { Place::Temporary } else { Place::Object };
        converted.place == place
            && converted.ty == param
            && matches!(self.builtin_binary(op, &converted, right), Outcome::Yes(_))
            && self.convert(left, param, Init::Argument).yes() == Some(Rank::User)
            && self.convert(right, param, Init::Argument).yes() == Some(Rank::Standard)
    }

    fn declared_binary(&mut self, op: Op, left: &Value, right: &Value) -> Outcome {
        let rewritten = match op {
            Op::Equal | Op::NotEqual => Op::Equal,
            Op::Spaceship | Op::Less | Op::Greater | Op::LessEqual | Op::GreaterEqual => Op::Spaceship,
            _ => return self.declared_operator(op, left, Some(right)),
        };
        let written = self.declared_operator(op, left, Some(right));
        if written == Outcome::Unknown || matches!(written, Outcome::Yes(ty) if ty.id == QTy::BOOL.id) {
            return written;
        }
        let forward = if op == rewritten { written } else { self.declared_operator(rewritten, left, Some(right)) };
        if rewritten == Op::Equal && forward == Outcome::No && self.has_defaulted_order(left, right) {
            return Outcome::Unknown;
        }
        let reversed = self.declared_operator(rewritten, right, Some(left));
        match (written, forward, reversed) {
            (Outcome::Yes(_), _, Outcome::No) if forward == written || forward == Outcome::No => written,
            (Outcome::Yes(_), ..) | (_, Outcome::Unknown, _) | (.., Outcome::Unknown) => Outcome::Unknown,
            (_, Outcome::Yes(_), _) | (.., Outcome::Yes(_)) if op == Op::Spaceship => Outcome::Unknown,
            (_, Outcome::Yes(_), _) | (.., Outcome::Yes(_)) => Outcome::Yes(QTy::BOOL),
            (Outcome::LeftIsConst, ..) | (_, Outcome::LeftIsConst, _) => Outcome::LeftIsConst,
            (.., Outcome::LeftIsConst) => Outcome::Unknown,
            _ => Outcome::No,
        }
    }

    // A defaulted `<=>` also declares `==`.
    fn has_defaulted_order(&mut self, left: &Value, right: &Value) -> bool {
        let set = self.operators(Op::Spaceship, left.ty, Some(right.ty));
        let mut decls = set.list.iter().filter_map(|one| one.decl);
        decls.any(|decl| self.program.decl(decl).flags.has(Flags::DEFAULTED))
    }

    fn builtin_binary(&mut self, op: Op, left: &Value, right: &Value) -> Outcome {
        let (a, b) = (self.decayed_type(left.ty), self.decayed_type(right.ty));
        let equality = matches!(op, Op::Equal | Op::NotEqual);
        match (self.types.kind(a.id), self.types.kind(b.id)) {
            (TyKind::Void, _) | (_, TyKind::Void) => Outcome::No,
            (TyKind::Number(_) | TyKind::Enum(_), TyKind::Number(_) | TyKind::Enum(_)) => {
                self.number_pair(op, left, right)
            }
            (TyKind::Pointer(x), TyKind::Pointer(y)) => self.pointer_pair(op, (left, x), (right, y)),
            (TyKind::Pointer(of), TyKind::Number(_) | TyKind::Enum(_)) => {
                self.pointer_offset(op, (a, of), left, right, false)
            }
            (TyKind::Number(_) | TyKind::Enum(_), TyKind::Pointer(of)) => {
                self.pointer_offset(op, (b, of), right, left, true)
            }
            (TyKind::Pointer(_) | TyKind::Delegate(_) | TyKind::Null, TyKind::Null)
            | (TyKind::Null, TyKind::Pointer(_) | TyKind::Delegate(_))
                if equality =>
            {
                Outcome::Yes(QTy::BOOL)
            }
            (TyKind::Delegate(_), TyKind::Closure(_)) if equality => sure(is_stored(left)),
            (TyKind::Delegate(_), TyKind::Closure(_) | TyKind::Delegate(_) | TyKind::Null | TyKind::Number(_))
            | (TyKind::Delegate(_), TyKind::Pointer(_) | TyKind::Functions(_))
                if op == Op::Plus =>
            {
                sure(is_stored(left))
            }
            (TyKind::Pointer(_), TyKind::Null) if is_comparison(op) => sure(is_stored(left)),
            (TyKind::Null, TyKind::Pointer(_)) if is_comparison(op) => sure(is_plain(right)),
            _ => Outcome::Unknown,
        }
    }

    fn number_pair(&mut self, op: Op, left: &Value, right: &Value) -> Outcome {
        let compares = is_comparison(op);
        if left.ty.id == right.ty.id && compares {
            return Outcome::Yes(QTy::BOOL);
        }
        let (Some(a), Some(b)) = (self.scoped_operand(left), self.scoped_operand(right)) else {
            return Outcome::Unknown;
        };
        if a || b {
            if op == Op::Spaceship {
                return sure(a != b && is_plain(left) && is_plain(right));
            }
            return sure((!a || is_held(left)) && (!b || is_held(right)));
        }
        if compares {
            return Outcome::Yes(QTy::BOOL);
        }
        let (a, b) = (self.promoted(left.ty), self.promoted(right.ty));
        let (Some(x), Some(y)) = (self.number_of(a), self.number_of(b)) else { return Outcome::Unknown };
        if op == Op::Spaceship {
            let common = common_number(x, y);
            if self.loses_sign(left, common) || self.loses_sign(right, common) {
                return Outcome::No;
            }
            let name = if x.is_float() || y.is_float() { "std::partial_ordering" } else { "std::strong_ordering" };
            let ty = self.library.read(name, &mut self.types);
            return if ty.is_unknown() { Outcome::Unknown } else { Outcome::Yes(ty) };
        }
        if needs_integers(op) && (x.is_float() || y.is_float()) {
            return sure((x.is_float() && is_made(left)) || (y.is_float() && is_made(right)));
        }
        match op {
            Op::ShiftLeft | Op::ShiftRight => Outcome::Yes(a),
            Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent | Op::Amp | Op::Pipe | Op::Caret => {
                let (a, b) = (Value::temporary(a, Shape::Computed), Value::temporary(b, Shape::Computed));
                self.common(&a, &b).yes().map_or(Outcome::Unknown, Outcome::Yes)
            }
            _ => Outcome::Unknown,
        }
    }

    fn loses_sign(&mut self, value: &Value, common: Number) -> bool {
        let is_variable = value.shape == Shape::Name && !value.ty.constant;
        let is_signed = self.number_of(value.ty).is_some_and(|own| own.is_signed() && !own.is_float());
        is_variable && is_signed && !common.is_signed() && !value.expr.is_some_and(|expr| self.constant(expr).is_some())
    }

    fn pointer_offset(
        &mut self,
        op: Op,
        (pointer, of): (QTy, QTy),
        address: &Value,
        number: &Value,
        number_first: bool,
    ) -> Outcome {
        let plain = is_plain(address) && is_plain(number);
        if is_comparison(op) {
            return match self.scoped_operand(number) {
                Some(false) if self.number_of(number.ty).is_none() => Outcome::No,
                Some(false) => match self.common(&Value { ty: pointer, ..*address }, number) {
                    Answer::Yes(_) if matches!(op, Op::Equal | Op::NotEqual) => Outcome::Yes(QTy::BOOL),
                    Answer::Yes(_) => sure(is_stored(address)),
                    Answer::No => Outcome::No,
                    Answer::Unknown => Outcome::Unknown,
                },
                _ => Outcome::Unknown,
            };
        }
        match op {
            Op::Plus | Op::Minus => {}
            Op::Star | Op::Percent => return sure(is_made(address)),
            Op::Slash => return sure(is_stored(address)),
            Op::Spaceship if plain && self.number_of(number.ty).is_some() => {
                return sure(self.common(&Value { ty: pointer, ..*address }, number).is_no());
            }
            _ => return Outcome::Unknown,
        }
        let float = self.number_of(number.ty).is_some_and(Number::is_float);
        match (self.types.kind(of.id), self.scoped_operand(number)) {
            (_, None | Some(true)) | (TyKind::Function(_), _) => Outcome::Unknown,
            _ if op == Op::Minus && number_first => sure(is_stored(address) && is_stored(number)),
            _ if float => sure(is_held(address) && is_made(number)),
            (TyKind::Void, _) => sure(is_stored(address) && is_plain(number)),
            _ => Outcome::Yes(pointer.without_const()),
        }
    }

    fn pointer_pair(&mut self, op: Op, (left, x): (&Value, QTy), (right, y): (&Value, QTy)) -> Outcome {
        let plain = is_plain(left) && is_plain(right);
        let one_plain = is_plain(left) || is_plain(right);
        let is_void = |ty: QTy| ty.id == TyId::VOID;
        match op {
            Op::Minus if is_void(x) || is_void(y) => sure(plain),
            Op::Minus => match self.comparable_pointees(x, y) {
                Answer::Yes(()) if x.id == y.id => Outcome::Yes(QTy::INT64),
                Answer::No => sure(is_stored(left) && is_stored(right)),
                _ => Outcome::Unknown,
            },
            _ if is_comparison(op) => match self.comparable_pointees(x, y) {
                Answer::Yes(()) => Outcome::Yes(QTy::BOOL),
                Answer::No => {
                    let stored = is_stored(left) && is_stored(right);
                    sure(stored || one_plain && is_stored_or_called(left) && is_stored_or_called(right))
                }
                Answer::Unknown => Outcome::Unknown,
            },
            Op::Plus => sure(is_held(left) && is_held(right)),
            Op::Star | Op::Percent => sure(plain),
            _ => Outcome::Unknown,
        }
    }

    fn comparable_pointees(&mut self, x: QTy, y: QTy) -> Answer<()> {
        if x.id == y.id || x.id == TyId::VOID || y.id == TyId::VOID {
            return Answer::Yes(());
        }
        let (x, y) = (self.types.pointer(x.with_const(true)), self.types.pointer(y.with_const(true)));
        let mut fits = |from: QTy, to: QTy| {
            let from = Value::temporary(from, Shape::Computed);
            self.convert(&from, to, Init::Copy)
        };
        match (fits(x, y), fits(y, x)) {
            (Answer::Yes(_), _) | (_, Answer::Yes(_)) => Answer::Yes(()),
            (Answer::No, Answer::No) => Answer::No,
            _ => Answer::Unknown,
        }
    }

    fn unary_outcome(&mut self, op: Op, value: &Value) -> Outcome {
        let outcome = self.model_unary_outcome(op, value);
        self.settled(outcome, op, value, None)
    }

    fn model_unary_outcome(&mut self, op: Op, value: &Value) -> Outcome {
        if self.is_open(value.ty) {
            return Outcome::Unknown;
        }
        if !self.is_operator_owner(value) {
            return self.builtin_unary(op, value);
        }
        let declared = self.declared_operator(op, value, None);
        if !matches!(declared, Outcome::No | Outcome::LeftIsConst) || matches!(op, Op::Increment | Op::Decrement) {
            return declared;
        }
        if op == Op::Not {
            return match self.truth(value) {
                Answer::Yes(()) => Outcome::Yes(QTy::BOOL),
                Answer::No => declared,
                Answer::Unknown => Outcome::Unknown,
            };
        }
        match self.converted_operand(value) {
            Converted::Unknown => Outcome::Unknown,
            Converted::Nothing => declared,
            Converted::One(_) if !self.is_class_value(value) => self.builtin_unary(op, value),
            Converted::One(inner) => match self.builtin_unary(op, &inner) {
                Outcome::Yes(ty) => Outcome::Yes(ty),
                _ => Outcome::Unknown,
            },
        }
    }

    fn builtin_unary(&mut self, op: Op, value: &Value) -> Outcome {
        let ty = self.decayed_type(value.ty);
        match (op, self.types.kind(ty.id)) {
            (Op::Not, TyKind::Void) => Outcome::Unknown,
            (Op::Minus, TyKind::Void) => Outcome::Yes(QTy::VOID),
            (Op::Not, _) => match self.truth(value) {
                Answer::Yes(()) => Outcome::Yes(QTy::BOOL),
                Answer::No => Outcome::No,
                Answer::Unknown => Outcome::Unknown,
            },
            (Op::Plus | Op::Minus, TyKind::Number(_)) => Outcome::Yes(self.promoted(ty)),
            (Op::Tilde, TyKind::Number(number)) if !number.is_float() => Outcome::Yes(self.promoted(ty)),
            (Op::Plus | Op::Minus | Op::Tilde, TyKind::Enum(owner)) if self.is_scoped(owner) == Some(false) => {
                let ty = self.promoted(ty);
                if ty.is_unknown() {
                    Outcome::Unknown
                } else {
                    Outcome::Yes(ty)
                }
            }
            (Op::Plus, TyKind::Pointer(_)) => Outcome::Yes(ty.without_const()),
            (Op::Plus, TyKind::Closure(id)) if self.has_captures(id) && value.shape == Shape::Computed => {
                sure(self.closure(id).yes().is_some_and(|sig| self.fixed_signature(sig)))
            }
            (Op::Minus, TyKind::Pointer(_)) => sure(is_stored_or_called(value)),
            (Op::Tilde, TyKind::Pointer(_)) => sure(is_stored(value)),
            (Op::Tilde, TyKind::Number(_)) => sure(is_stored_or_called(value)),
            (Op::Plus | Op::Minus | Op::Tilde, TyKind::Enum(owner)) => {
                sure(self.is_scoped(owner) == Some(true) && is_stored(value))
            }
            (Op::Star | Op::Minus, TyKind::Null) => Outcome::No,
            (Op::Star, TyKind::Enum(_)) => sure(is_plain(value)),
            (Op::Star, TyKind::Number(_)) => Outcome::No,
            (Op::Star, TyKind::Pointer(of)) => match self.types.kind(of.id) {
                TyKind::Void => sure(is_plain(value)),
                TyKind::Function(_) => Outcome::Unknown,
                _ => Outcome::Yes(self.types.reference(of, Binding::Lvalue)),
            },
            _ => Outcome::Unknown,
        }
    }

    fn operand_problem(&self, op: Op, left: &Value, right: Option<&Value>) -> (Problem, [Value; 2]) {
        let other = right.copied().unwrap_or(*left);
        let is_void = |value: &Value| value.ty.id == TyId::VOID;
        let written = [*left, other];
        if is_void(left) || is_void(&other) {
            return (Problem::VoidValue, written);
        }
        let of_number = |value: &Value| matches!(self.types.kind(value.ty.id), TyKind::Number(_) | TyKind::Enum(_));
        if is_comparison(op) {
            for (pointer, number) in [(*left, other), (other, *left)] {
                if self.is_address(&pointer) && of_number(&number) {
                    let problem = Problem::Comparison { pointer: pointer.ty, number: number.ty };
                    return (problem, [pointer, number]);
                }
            }
        }
        let problem = match right {
            None if op == Op::Star => Problem::Dereference { ty: left.ty },
            None if op == Op::Not && !self.is_class_value(left) => Problem::Condition { ty: left.ty },
            _ => Problem::Operand { op, left: left.ty, right: right.map(|right| right.ty) },
        };
        (problem, written)
    }

    pub(super) fn is_answered(&self, value: &Value, usage: &str) -> bool {
        match self.types.kind(value.ty.id) {
            TyKind::Class(Owner::Library(k), _) => self.library.is_answered(k, usage),
            _ => true,
        }
    }

    fn refuse_operator(&mut self, outcome: Outcome, op: Op, left: &Value, right: Option<&Value>, at: u32) -> Value {
        if [Some(left), right].into_iter().flatten().any(|value| self.library_class(value).is_some()) {
            let refused = match (outcome, self.operator_form(op, left, right)) {
                _ if self.has_no_operators(op, left, right) => true,
                (_, None) => false,
                (Outcome::LeftIsConst, Some((k, form))) => self.library.refuses(k, &format!("c{form}")),
                (_, Some((k, form))) => self.library.refuses(k, &form),
            };
            if !refused && !self.is_vector_by_float32(op, left, right) {
                return Value::UNKNOWN;
            }
        }
        let (problem, operands) = match outcome {
            Outcome::LeftIsConst => {
                let problem = Problem::ConstCall { base: left.ty, name: Symbol::operator(op) };
                (problem, [*left, right.copied().unwrap_or(*left)])
            }
            _ => self.operand_problem(op, left, right),
        };
        let address = [Some(left), right]
            .into_iter()
            .flatten()
            .any(|value| matches!(self.types.kind(value.ty.id), TyKind::Pointer(_) | TyKind::Array(..)));
        if address && matches!(problem, Problem::VoidValue) {
            return Value::UNKNOWN;
        }
        self.report(at, problem, &operands[..1 + usize::from(right.is_some())]);
        Value::UNKNOWN
    }

    pub(super) fn unary_value(&mut self, expr: ExprId, op: Op, value: ExprId, postfix: bool, usage: Use) -> Value {
        let written = matches!(op, Op::Increment | Op::Decrement);
        let operand = self.value(value, Use { written, address: op == Op::Amp, ..Use::default() });
        let at = self.start(value);
        if op == Op::Amp {
            if self.refuse_arms(value) {
                return Value::UNKNOWN;
            }
            self.need_named_instance(value, &operand);
            if self.number_of(operand.ty).is_some()
                && (operand.shape == Shape::Literal
                    || self.promoted_arms(value, &operand)
                    || self.unaddressable_number(value, &operand))
            {
                let parts = Parts { types: [Some(operand.ty), None], ..Parts::default() };
                self.report(at, Problem::Other { kind: &NO_ADDRESS, parts }, &[operand]);
                return Value::UNKNOWN;
            }
            return self.address_of(value, &operand);
        }
        if written {
            let element =
                self.checks_index_use() && operand.shape == Shape::Index && self.number_of(operand.ty).is_some();
            if !self.context.behind_return
                && (element || operand.ty.is_unknown() && self.unread_indexes.contains_key(&value))
            {
                self.refuse_index(value);
            }
            return self.stepped_value(op, &operand, postfix, at);
        }
        let is_array = matches!(self.types.kind(operand.ty.id), TyKind::Array(..));
        let reads = !is_array || op == Op::Not && self.checks_index_use();
        if reads && self.reads_operands(op, &operand, None) && self.refuse_index(value) {
            return Value::UNKNOWN;
        }
        // The compiler takes `*a = 1` for a number `a`, but not `*a += 1`.
        if op == Op::Star && usage.assigned && self.number_of(operand.ty).is_some() {
            return Value::UNKNOWN;
        }
        if matches!(op, Op::Minus | Op::Tilde) && self.closure_operand(op, &operand) {
            return self.refuse_operator(Outcome::No, op, &operand, None, at);
        }
        let outcome = self.unary_outcome(op, &operand);
        if op == Op::Minus && matches!(outcome, Outcome::Yes(_) | Outcome::Unknown) {
            self.missing_operand_source(expr, op, &operand, None);
        }
        match outcome {
            Outcome::Yes(ty) => self.value_of(ty, if op == Op::Star { Shape::Pointee } else { Shape::Computed }),
            Outcome::Unknown => Value::UNKNOWN,
            wrong => self.refuse_operator(wrong, op, &operand, None, at),
        }
    }

    /// `&f<W>`
    fn need_named_instance(&mut self, expr: ExprId, operand: &Value) {
        let (TyKind::Functions(set), ExprKind::Name { path, .. }) =
            (self.types.kind(operand.ty.id), self.program.expr_kind(expr))
        else {
            return;
        };
        let Some(written) = self.program.path(path).last().and_then(|part| part.args) else { return };
        let set = self.types.set(set).clone();
        let [one] = set.list[..] else { return };
        let nodes: Vec<TypeNodeId> = self.program.list(written).collect();
        let explicit: Vec<QTy> = nodes.into_iter().map(|node| self.resolve(node)).collect();
        if usize::from(one.templates) == explicit.len() {
            let call = Call { object: None, explicit: &explicit, args: &[], how: Init::Argument };
            self.need_instance(&set, &one, call);
        }
    }

    fn address_of(&mut self, expr: ExprId, operand: &Value) -> Value {
        match self.types.kind(operand.ty.id) {
            TyKind::Functions(_) => return Value { shape: Shape::Computed, ..*operand },
            TyKind::Unknown | TyKind::Void => return Value::UNKNOWN,
            TyKind::Class(Owner::Script(_), _) => {
                let set = self.operators(Op::Amp, operand.ty, None);
                if !set.list.is_empty() {
                    return match self.declared_operator(Op::Amp, operand, None) {
                        Outcome::Yes(ty) => {
                            if self.checks_index_use() {
                                self.refuse_index(expr);
                            }
                            self.value_of(ty, Shape::Computed)
                        }
                        Outcome::No => self.address_value(expr, operand),
                        _ => Value::UNKNOWN,
                    };
                }
            }
            _ => {}
        }
        self.address_value(expr, operand)
    }

    fn unaddressable_number(&mut self, expr: ExprId, operand: &Value) -> bool {
        if !self.plain_operator_body() {
            return false;
        }
        let numeric = |id: ExprId| self.values[id.0 as usize].is_some_and(|v| self.number_of(v.ty).is_some());
        match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Increment | Op::Decrement, value, postfix: true }
            | ExprKind::Unary { op: Op::Minus, value, .. } => operand.place == Place::Temporary && numeric(value),
            ExprKind::Binary { op: Op::Comma, left, right } => {
                if operand.place != Place::Temporary || !numeric(left) {
                    return false;
                }
                match self.program.expr_kind(right) {
                    ExprKind::Literal(_) => true,
                    ExprKind::Binary { op: Op::Plus | Op::Minus | Op::Star | Op::Slash, left, right } => {
                        numeric(left) && numeric(right)
                    }
                    _ => false,
                }
            }
            ExprKind::Member { arrow: false, .. } => operand.shape == Shape::Call && operand.place == Place::Temporary,
            ExprKind::Unary { op: Op::Tilde, value, .. } => {
                let Some(object) = self.values[value.0 as usize] else { return false };
                if object.shape != Shape::Name
                    || !self.is_script_class(object.ty)
                    || self.is_open(object.ty)
                    || self.written_operators(Op::Tilde) != 1
                {
                    return false;
                }
                let set = self.operators(Op::Tilde, object.ty, None);
                let [one] = &set.list[..] else { return false };
                set.complete && one.on_object && one.templates == 0 && one.decl.is_some()
            }
            _ => false,
        }
    }

    fn promoted_arms(&self, expr: ExprId, operand: &Value) -> bool {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return false };
        let [Some(a), Some(b)] = [yes, no].map(|id| self.values[id.0 as usize]) else { return false };
        operand.place == Place::Temporary
            && a.ty.id != b.ty.id
            && [a, b]
                .iter()
                .all(|v| v.place == Place::Object && v.shape == Shape::Name && self.number_of(v.ty).is_some())
            && self.plain_operator_body()
    }

    fn address_value(&mut self, expr: ExprId, operand: &Value) -> Value {
        if operand.place != Place::Object || self.names_member(expr) {
            return Value::UNKNOWN;
        }
        Value::temporary(self.types.pointer(operand.ty), Shape::Computed)
    }

    fn names_member(&self, expr: ExprId) -> bool {
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return false };
        let parts: Vec<Symbol> = self.program.path(path).iter().map(|part| part.name).collect();
        if parts.len() < 2 {
            return false;
        }
        match self.program.find(&parts, path.global, scope, self.start(expr), &self.library) {
            Found::Decl(decl) => self.program.decl(decl).kind != DeclKind::Variable,
            _ => true,
        }
    }

    fn step_key(&mut self, operand: &Value, compound: bool) -> Option<(Value, Value)> {
        if operand.shape != Shape::Index || !matches!(self.number_of(operand.ty), Some(Number::Int32 | Number::Int64)) {
            return None;
        }
        let ExprKind::Index { base, args } = self.program.expr_kind(operand.expr?) else { return None };
        let map = self.value(base, Use::default());
        if map.shape != Shape::Name
            || args.len() != 1
            || !(self.is_of(map.ty, "std::map") || self.is_of(map.ty, "std::unordered_map"))
        {
            return None;
        }
        let key = self.key_of(map.ty)?;
        if !matches!(self.types.kind(key.id), TyKind::Enum(Owner::Script(_))) {
            return None;
        }
        let expr = self.program.list::<ExprId>(args).next()?;
        let index = self.value(expr, Use::default());
        let refused = match self.program.expr_kind(expr) {
            ExprKind::Call { callee, .. } => {
                index.place == Place::Temporary
                    && operand.ty.id == QTy::INT64.id
                    && self.is_of(map.ty, "std::map")
                    && self.scoped_operand(&index) == Some(true)
                    && self.plain_operator_body()
                    && matches!(self.program.found(callee, &self.library), Found::Functions(ids)
                        if ids.len() == 1 && self.program.decl(ids[0]).templates.is_empty())
            }
            _ if compound => false,
            ExprKind::Name { .. } => matches!(self.program.found(expr, &self.library),
                Found::Decl(id) if self.program.decl(id).kind == DeclKind::Enumerator),
            ExprKind::Member { arrow: false, .. } => {
                index.shape == Shape::Field
                    && index.ty.constant
                    && (operand.ty.id == QTy::INT64.id
                        || self.is_of(map.ty, "std::map")
                            && self.plain_operator_body()
                            && self.scoped_operand(&index) == Some(false))
            }
            _ => false,
        };
        (key.id == index.ty.id && refused).then_some((map, index))
    }

    fn stepped_value(&mut self, op: Op, operand: &Value, postfix: bool, at: u32) -> Value {
        if self.is_open(operand.ty) {
            return Value::UNKNOWN;
        }
        if let Some((map, index)) = self.step_key(operand, false) {
            let parts = Parts { types: [Some(map.ty), Some(index.ty.without_const())], ..Parts::default() };
            self.report(at, Problem::Other { kind: &ENUM_KEY_STEP, parts }, &[map, index]);
            return Value::UNKNOWN;
        }
        if self.is_operator_owner(operand) {
            let mark = Value::temporary(QTy::INT32, Shape::Literal);
            let is_enum = !self.is_class_value(operand);
            let outcome = self.declared_operator(op, operand, postfix.then_some(&mark));
            return match self.settled(outcome, op, operand, None) {
                Outcome::Yes(ty) => {
                    if let Some(expr) = operand.expr.filter(|_| self.checks_index_use() && !is_enum) {
                        self.refuse_index(expr);
                    }
                    self.value_of(ty, Shape::Computed)
                }
                Outcome::Unknown => Value::UNKNOWN,
                Outcome::No if is_enum && !is_stored(operand) => Value::UNKNOWN,
                wrong => self.refuse_operator(wrong, op, operand, None, at),
            };
        }
        match self.types.kind(operand.ty.id) {
            TyKind::Pointer(of) if of.id == TyId::VOID => {
                return if is_stored(operand) {
                    self.refuse_operator(Outcome::No, op, operand, None, at)
                } else {
                    Value::UNKNOWN
                };
            }
            TyKind::Number(_) | TyKind::Pointer(_) => {}
            TyKind::Functions(_) if operand.shape == Shape::Field => {
                self.report(at, Problem::Other { kind: &FUNCTION_TARGET, parts: Parts::default() }, &[]);
                return Value::UNKNOWN;
            }
            _ => return Value::UNKNOWN,
        }
        let before = self.reports.len();
        if self.is_of_new_object(operand) {
            self.refuse_target(operand, at);
        } else {
            self.check_write(operand, at);
        }
        if self.reports.len() > before {
            return Value::UNKNOWN;
        }
        if postfix {
            Value::temporary(operand.ty.without_const(), Shape::Computed)
        } else {
            Value::object(operand.ty, Shape::Computed)
        }
    }

    fn is_null_order(&self, op: Op, left: &Value, right: &Value) -> bool {
        let null = |value: &Value| value.ty.id == TyId::NULL;
        let unique = |value: &Value| self.is_of(value.ty, "std::unique_ptr");
        match op {
            Op::Less => {
                unique(left) && null(right) || null(left) && (unique(right) || self.is_of(right.ty, "std::optional"))
            }
            Op::LessEqual | Op::Greater | Op::GreaterEqual => unique(left) && null(right),
            _ => false,
        }
    }

    fn is_number_beside_address(&mut self, number: &Value, other: &Value) -> bool {
        if other.ty.id == TyId::NULL || matches!(self.types.kind(other.ty.id), TyKind::Pointer(_)) {
            if self.number_of(number.ty).is_some() && number.expr.is_some_and(|expr| self.is_known_number(expr)) {
                return !self.is_zero_literal(number);
            }
        }
        let zero = number.expr.and_then(|expr| self.constant(expr)) == Some(Constant::Int(0));
        if zero && matches!(self.types.kind(other.ty.id), TyKind::Pointer(_)) {
            return false;
        }
        let literal = number.expr.is_some_and(|expr| {
            matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(Number::Bool, _)))
        });
        let address = match self.types.kind(other.ty.id) {
            TyKind::Array(..) => other.shape == Shape::Literal,
            TyKind::Pointer(to) => !matches!(self.types.kind(to.id), TyKind::Function(_)),
            _ => false,
        };
        let text = matches!(self.types.kind(other.ty.id), TyKind::Array(..));
        let named = text && number.shape == Shape::Name && matches!(self.types.kind(number.ty.id), TyKind::Enum(_));
        address && !literal && (named || self.number_of(number.ty).is_some()) && !self.is_zero_literal(number)
    }

    fn is_known_number(&self, expr: ExprId) -> bool {
        match self.program.expr_kind(expr) {
            ExprKind::Literal(Literal::Number(..)) => true,
            ExprKind::Unary { value, .. } | ExprKind::Cast { value, .. } => self.is_known_number(value),
            ExprKind::Binary { left, right, .. } => self.is_known_number(left) && self.is_known_number(right),
            ExprKind::Construct { args, .. } => {
                let args: Vec<ExprId> = self.program.list(args).collect();
                matches!(args[..], [one] if self.is_known_number(one))
            }
            ExprKind::Name { .. } => match self.program.found(expr, &self.library) {
                Found::Decl(id) => matches!(self.program.decl(id).kind, DeclKind::Enumerator | DeclKind::Variable),
                _ => false,
            },
            _ => false,
        }
    }

    pub(super) fn plain_operator_body(&self) -> bool {
        self.checks_index_use()
            && self.has_main()
            && self.context.arguments.is_none()
            && self.context.lambda.is_none()
            && self.context.class.is_none()
            && self.program.unread.is_empty()
            && self.context.function.is_some_and(|id| {
                let caller = self.program.decl(id);
                caller.scope == Program::FILE
                    && caller.templates.is_empty()
                    && caller.constraint.is_none()
                    && !caller.flags.has(Flags::SPECIALIZED)
            })
    }

    fn closure_operand(&mut self, op: Op, value: &Value) -> bool {
        let TyKind::Closure(function) = self.types.kind(value.ty.id) else { return false };
        let Some(expr) = value.expr else { return false };
        matches!(self.program.expr_kind(expr), ExprKind::Lambda(id) if id == function)
            && self.program.decl(function).templates.is_empty()
            && self.plain_operator_body()
            && self.written_operators(op) == 0
    }

    fn is_function_in_number(&mut self, op: Op, left: &Value, right: &Value) -> bool {
        let kinds = (self.types.kind(left.ty.id), self.types.kind(right.ty.id));
        match kinds {
            (TyKind::Closure(_), TyKind::Number(_)) | (TyKind::Number(_), TyKind::Closure(_)) => {
                let closure = if matches!(kinds.0, TyKind::Closure(_)) { left } else { right };
                matches!(
                    op,
                    Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent | Op::Less | Op::Greater | Op::LessEqual
                ) || matches!(op, Op::Equal | Op::NotEqual) && closure.shape != Shape::Name
            }
            (TyKind::Closure(lambda), TyKind::Null) => {
                op == Op::Equal && self.has_captures(lambda) && self.closure_operand(op, left)
            }
            (TyKind::Class(Owner::Library(_), _), TyKind::Closure(_)) => {
                op == Op::Plus
                    && is_stored(left)
                    && self.is_of(left.ty, "std::string")
                    && self.closure_operand(op, right)
            }
            (TyKind::Functions(_), TyKind::Number(_)) => op == Op::Plus,
            _ => false,
        }
    }

    fn one_free_template(&mut self, op: Op, left: QTy, right: Option<QTy>) -> bool {
        let set = self.operators(op, left, right);
        let [one] = set.list[..] else { return false };
        let Some(id) = one.decl else { return false };
        let decl = self.program.decl(id);
        set.complete
            && !one.on_object
            && self.program.list(decl.templates).any(|param| self.program.decl(param).kind == DeclKind::ValueParameter)
            && decl.body.is_some()
            && !decl.flags.has(Flags::FRIEND.with(Flags::VARIADIC).with(Flags::SPECIALIZED))
            && !self.is_constrained(&one)
            && self.written_operators(op) == 1
    }

    fn scaled_operand(&mut self, value: &Value) -> bool {
        let Some(mut expr) = value.expr else { return false };
        if value.shape == Shape::Name {
            let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
            let decl = self.program.decl(id);
            let Written::Value(init) = decl.init else { return false };
            if decl.kind != DeclKind::Variable || !decl.ty.is_some_and(|ty| self.program.node(ty) == TypeNode::Auto) {
                return false;
            }
            expr = init;
        }
        let (op, base, scalar) = match self.program.expr_kind(expr) {
            ExprKind::Binary { op: Op::Star, left, right } => {
                let Some(other) = self.values[right.0 as usize] else { return false };
                if !self.number_of(other.ty).is_some_and(Number::is_float) {
                    return false;
                }
                (Op::Star, left, Some(other.ty))
            }
            ExprKind::Unary { op: Op::Minus, value, .. } => (Op::Minus, value, None),
            _ => return false,
        };
        let Some(base) = self.values[base.0 as usize] else { return false };
        base.ty.id == value.ty.id && self.one_free_template(op, base.ty, scalar)
    }

    fn loses_template_argument(&mut self, left: &Value, right: &Value, result: QTy) -> bool {
        if left.ty.id != right.ty.id || result.id != left.ty.id {
            return false;
        }
        let Some((class, args)) = self.class_of(result) else { return false };
        self.program.bases_of(class).is_empty()
            && args.iter().any(|arg| matches!(self.types.kind(arg.id), TyKind::Constant(_)))
            && args.iter().all(|arg| matches!(self.types.kind(arg.id), TyKind::Constant(_) | TyKind::Number(_)))
            && self.plain_operator_body()
            && self.one_free_template(Op::Plus, left.ty, Some(right.ty))
            && self.has_no_conversions(result)
            && (self.scaled_operand(left) || self.scaled_operand(right))
    }

    pub(super) fn binary_value(&mut self, expr: ExprId, op: Op, left: ExprId, right: ExprId) -> Value {
        if op == Op::Comma && self.is_noexcept(right) {
            return self.noexcept_value(expr, left);
        }
        let count = self.reports.len();
        let (a, b) = (self.value(left, Use::default()), self.value(right, Use::default()));
        // `a.name == b.name` with texts binds both to references, and the access of a bound field is not checked.
        if is_comparison(op) && self.reports.len() > count {
            let mut bound = vec![left, right];
            bound.retain(|&expr| self.is_hidden_object(expr, count));
            self.drop_private_reads(count, &bound, false);
        }
        if op == Op::Equal
            && self.unread_indexes.contains_key(&left)
            && matches!(self.types.kind(a.ty.id), TyKind::Pointer(of) if of.constant && self.number_of(of) == Some(Number::Char))
            && b.shape == Shape::Index
            && self.is_of(b.ty, "std::string")
            && !self.may_be_declared(op, &a, Some(&b))
            && self.read_array_index(left)
        {
            return Value::UNKNOWN;
        }
        let reads = op != Op::Comma && self.reads_operands(op, &a, Some(&b));
        if reads && (self.refuse_index(left) | self.refuse_index(right)) {
            return Value::UNKNOWN;
        }
        match op {
            Op::And | Op::Or => return self.logical_value(op, (&a, left), (&b, right)),
            Op::Comma => {
                self.refuse_arms(left);
                return self.sequence_value(&a, &b);
            }
            Op::ArrowStar | Op::DotStar => return Value::UNKNOWN,
            _ => {}
        }
        if self.refuse_arms(left) || self.refuse_arms(right) {
            return Value::UNKNOWN;
        }
        if self.is_function_in_number(op, &a, &b) || self.is_null_order(op, &a, &b) {
            self.report(self.start(left), Problem::Operand { op, left: a.ty, right: Some(b.ty) }, &[a, b]);
            return Value::UNKNOWN;
        }
        if let Some(problem) = self.missing_comparison(op, &a, &b) {
            self.report(self.start(left), problem, &[a, b]);
            return Value::UNKNOWN;
        }
        if let Some((op, element)) = self.uncompared_element(op, &a, &b) {
            let problem = Problem::Operand { op, left: element, right: Some(element) };
            self.report(self.start(left), problem, &[a, b]);
            return Value::UNKNOWN;
        }
        let outcome = self.binary_outcome(op, &a, &b);
        if self.reports.len() == count && matches!(outcome, Outcome::Yes(_) | Outcome::Unknown) {
            self.missing_operand_source(expr, op, &a, Some(&b));
        }
        let mixed = op == Op::Star
            && self.is_of(a.ty, "vec3")
            && (self.is_of(b.ty, "vec2") || self.is_of(b.ty, "mat4"))
            && a.shape == Shape::Name
            && b.shape == Shape::Name
            && self.plain_operator_body()
            && self.written_operators(op) == 0
            && !self.may_be_declared(op, &a, Some(&b));
        match outcome {
            Outcome::Yes(ty) if op == Op::Plus && !self.is_open(ty) && self.loses_template_argument(&a, &b, ty) => {
                self.refuse_operator(Outcome::No, op, &a, Some(&b), self.start(left))
            }
            _ if mixed
                || matches!(outcome, Outcome::Yes(ty) if !self.is_open(ty) && self.competing_builtin(op, &a, &b)) =>
            {
                let parts = Parts {
                    names: [Symbol::operator(op), Symbol::NONE],
                    types: [Some(a.ty), Some(b.ty)],
                    ..Parts::default()
                };
                self.report(self.start(left), Problem::Other { kind: &COMPETING_BUILTIN, parts }, &[a, b]);
                Value::UNKNOWN
            }
            Outcome::Yes(ty) => self.value_of(ty, Shape::Computed),
            Outcome::Unknown => Value::UNKNOWN,
            wrong => self.refuse_operator(wrong, op, &a, Some(&b), self.start(left)),
        }
    }

    /// An own `operator==(const int32&, ..)` binds its operands.
    fn reads_operands(&mut self, op: Op, left: &Value, right: Option<&Value>) -> bool {
        if self.unread_indexes.is_empty() {
            return false;
        }
        if matches!(op, Op::Plus | Op::PlusAssign) && self.is_of(left.ty, "std::string") {
            let character = |ty| self.number_of(ty) == Some(Number::Char);
            let text = right.is_some_and(|r| {
                character(r.ty) || matches!(self.types.kind(r.ty.id), TyKind::Pointer(of) if character(of))
            });
            return text && !self.may_be_declared(op, left, right);
        }
        let operands = || [Some(left), right].into_iter().flatten();
        if operands().any(|value| self.is_open(value.ty) || self.is_class_value(value)) {
            return false;
        }
        !operands().any(|value| self.is_operator_owner(value)) || !self.may_be_declared(op, left, right)
    }

    fn is_hidden_object(&mut self, expr: ExprId, count: usize) -> bool {
        let ExprKind::Member { path, .. } = self.program.expr_kind(expr) else { return false };
        let Some(at) = self.program.path(path).last().map(|part| part.at) else { return false };
        let hidden = self.reports[count..].iter().find_map(|report| match report.problem {
            Problem::Private { class, name, .. } if report.at == at => Some((class, name)),
            _ => None,
        });
        let Some((class, name)) = hidden else { return false };
        let Some(inner) = self.program.decl(class).inner else { return false };
        let field = self.program.scope_of(inner).named(name).find(|&id| self.program.decl(id).kind == DeclKind::Field);
        field.is_some_and(|field| {
            let ty = self.declared(field);
            matches!(self.types.kind(ty.id), TyKind::Class(..))
        })
    }

    /// The parser writes `noexcept(x)` as `x, bool` with a `bool` that has no value.
    fn is_noexcept(&self, right: ExprId) -> bool {
        matches!(self.program.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Bool, None)))
    }

    fn noexcept_value(&mut self, expr: ExprId, operand: ExprId) -> Value {
        let count = self.reports.len();
        self.without_instances(|typer| typer.value(operand, Use::default()));
        let new = self.reports.split_off(count);
        self.reports.extend(new.into_iter().filter(|report| match report.problem {
            Problem::Count { .. } | Problem::NoOverload { .. } => true,
            Problem::Argument { from, .. } => matches!(self.types.kind(from.id), TyKind::Class(..)),
            Problem::Other { kind, .. } => *kind == UNKNOWN_FUNCTION,
            _ => false,
        }));
        self.check_noexcept_call(expr, operand, count);
        Value::temporary(QTy::BOOL, Shape::Computed)
    }

    fn sequence_value(&mut self, left: &Value, right: &Value) -> Value {
        if self.is_operator_owner(left) || self.is_operator_owner(right) {
            let set = self.operators(Op::Comma, left.ty, Some(right.ty));
            if !set.list.is_empty() {
                return Value::UNKNOWN;
            }
        }
        Value { shape: Shape::Computed, ..*right }
    }

    fn logical_value(&mut self, op: Op, left: (&Value, ExprId), right: (&Value, ExprId)) -> Value {
        if self.is_operator_owner(left.0) || self.is_operator_owner(right.0) {
            match self.declared_operator(op, left.0, Some(right.0)) {
                Outcome::Yes(ty) => return self.value_of(ty, Shape::Computed),
                Outcome::Unknown | Outcome::LeftIsConst => return Value::UNKNOWN,
                Outcome::No => {}
            }
        }
        for (value, expr) in [left, right] {
            let unasked = op == Op::Or
                && matches!(self.types.kind(value.ty.id), TyKind::Closure(lambda) if !self.has_captures(lambda));
            if !unasked && self.truth(value).is_no() {
                let is_void = value.ty.id == TyId::VOID;
                let problem = if is_void { Problem::VoidValue } else { Problem::Condition { ty: value.ty } };
                self.report(self.start(expr), problem, &[*value]);
                return Value::UNKNOWN;
            }
        }
        if self.program.extent == Extent::Part && (left.0.ty.is_unknown() || right.0.ty.is_unknown()) {
            return Value::UNKNOWN;
        }
        Value::temporary(QTy::BOOL, Shape::Computed)
    }

    pub(super) fn match_value(&mut self, expr: ExprId, usage: Use) -> Value {
        let Some(found) = self.program.matches.get(&expr).cloned() else { return Value::UNKNOWN };
        let tested = self.value(found.test, Use::default());
        if self.checks_index_use() {
            self.refuse_index_for(tested.ty, found.test);
        }
        let wanted = Use { wanted: usage.wanted, ..Use::default() };
        let mut values = Vec::new();
        for &arm in &found.arms {
            match arm {
                Arm::Value(value) => values.push(self.value(value, wanted)),
                Arm::Block(body) => self.statement(body),
            }
        }
        let gives_nothing = |value: &Value| value.ty.id == TyId::VOID;
        let leaves = |arm: &Arm| matches!(*arm, Arm::Block(body) if self.may_leave(body));
        let is_open = values.iter().any(|value| self.is_open(value.ty));
        if is_open || !values.is_empty() && found.arms.iter().any(leaves) {
            return Value::UNKNOWN;
        }
        if values.len() < found.arms.len() || values.iter().any(gives_nothing) {
            return Value::temporary(QTy::VOID, Shape::Call);
        }
        let Some(&first) = values.first() else { return Value::UNKNOWN };
        let is_array = |typer: &Typer, value: &Value| matches!(typer.types.kind(value.ty.id), TyKind::Array(..));
        if values.iter().any(|value| self.is_open(value.ty) || is_array(self, value) && value.shape != Shape::Literal) {
            return Value::UNKNOWN;
        }
        if values.len() > 1 && values.iter().all(|value| is_array(self, value)) {
            let letter = QTy::number(Number::Char).with_const(true);
            let same =
                |value: &Value| matches!(self.types.kind(value.ty.id), TyKind::Array(of, _) if of.id == letter.id);
            return match values.iter().all(same) {
                true => Value::temporary(self.types.pointer(letter), Shape::Computed),
                false => Value::UNKNOWN,
            };
        }
        if !is_array(self, &first) && values.iter().all(|value| value.ty.id == first.ty.id) {
            return Value::temporary(first.ty.without_const(), Shape::Computed);
        }
        for no in &values[1..] {
            if self.arms_type(&first, no, true).is_no() {
                let parts = Parts { types: [Some(first.ty), Some(no.ty)], ..Parts::default() };
                let checked = first.shape == Shape::Literal
                    && no.shape == Shape::Literal
                    && self.number_of(first.ty).is_some()
                    && is_array(self, no)
                    && self.direct_field_value(expr);
                self.report_body(self.start(expr), Problem::Other { kind: &MATCH_ARMS, parts }, &[first, *no], checked);
                break;
            }
        }
        Value::UNKNOWN
    }

    /// `1 => { return 5; }` needs no value.
    fn may_leave(&self, body: StmtId) -> bool {
        let (tokens, span) = (&self.program.tokens, self.program.stmts[body.0 as usize].1);
        let words = [Symbol::RETURN, Symbol::THROW, Symbol::BREAK, Symbol::CONTINUE, Symbol::GOTO];
        (tokens.at_offset(span.start)..tokens.at_offset(span.end))
            .any(|k| tokens.name(k).is_some_and(|word| words.contains(&word)))
    }

    pub(super) fn conditional_value(
        &mut self,
        _expr: ExprId,
        test: ExprId,
        yes: ExprId,
        no: ExprId,
        usage: Use,
    ) -> Value {
        let tested = self.value(test, Use::default());
        let closure = matches!(self.types.kind(tested.ty.id), TyKind::Closure(lambda) if !self.has_captures(lambda));
        if tested.ty.id != TyId::VOID && !closure && self.truth(&tested).is_no() {
            self.report(self.start(test), Problem::Condition { ty: tested.ty }, &[tested]);
        }
        self.refuse_index(test);
        let wanted = Use { wanted: usage.wanted, ..Use::default() };
        let count = self.reports.len();
        let (a, b) = (self.value(yes, wanted), self.value(no, wanted));
        if usage.written && !usage.assigned {
            let new = self.reports.split_off(count);
            let kept = |report: &Report| !matches!(report.problem, Problem::Subscript { .. });
            self.reports.extend(new.into_iter().filter(kept));
        }
        if self.is_open(a.ty) || self.is_open(b.ty) {
            return Value::UNKNOWN;
        }
        if let (Some(_), TyKind::Functions(x), TyKind::Functions(y)) =
            (usage.wanted, self.types.kind(a.ty.id), self.types.kind(b.ty.id))
        {
            let signatures =
                |typer: &Typer, set| typer.types.set(set).list.iter().map(|one| one.signature).collect::<Vec<_>>();
            if signatures(self, x) == signatures(self, y) {
                return Value { place: Place::Temporary, ..a };
            }
        }
        if a.ty.id == b.ty.id {
            let place = if a.place == b.place { a.place } else { Place::Temporary };
            return Value { place, ..Value::temporary(a.ty.with_const(b.ty.constant), Shape::Computed) };
        }
        let are_objects = self.are_object_arms(&a, &b);
        let binds = usage.wanted.is_none_or(|to| self.types.referred(to).1.is_some());
        let is_number = |arm: &Value| matches!(self.types.kind(arm.ty.id), TyKind::Number(_) | TyKind::Enum(_));
        let numbers = is_number(&a) && is_number(&b);
        match self.arms_type(&a, &b, false) {
            Answer::Yes(ty) if are_objects && (self.is_script_class(ty) || self.is_class_pointer(ty)) => {
                let other = if a.ty.id == ty.id { b.ty } else { a.ty };
                let constant = (a.ty.constant || b.ty.constant)
                    && self.is_script_class(ty)
                    && matches!(
                        self.relation(other, ty),
                        Answer::Yes(Relation::Base { access: Access::Public, ambiguous: false, .. })
                    );
                Value::object(ty.with_const(constant), Shape::Computed)
            }
            Answer::Yes(_) if are_objects && binds && !numbers => Value::UNKNOWN,
            Answer::Yes(ty) => Value::temporary(ty, Shape::Computed),
            Answer::No if are_objects && binds => Value::UNKNOWN,
            Answer::No => {
                self.report(self.start(yes), Problem::Arms { yes: a.ty, no: b.ty }, &[a, b]);
                Value::UNKNOWN
            }
            Answer::Unknown => Value::UNKNOWN,
        }
    }

    pub(super) fn refuse_arms(&mut self, expr: ExprId) -> bool {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return false };
        if self.refuse_arms(yes) || self.refuse_arms(no) {
            return true;
        }
        let (a, b) = (self.value(yes, Use::default()), self.value(no, Use::default()));
        let open = self.is_open(a.ty) || self.is_open(b.ty);
        if open || a.ty.id == b.ty.id || !self.are_object_arms(&a, &b) || !self.arms_type(&a, &b, false).is_no() {
            return false;
        }
        self.report(self.start(yes), Problem::Arms { yes: a.ty, no: b.ty }, &[a, b])
    }

    pub(super) fn sibling_arms(&mut self, expr: ExprId) -> Option<(QTy, QTy, QTy)> {
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return None };
        let (a, b) = (self.values[yes.0 as usize]?, self.values[no.0 as usize]?);
        if a.ty.id == b.ty.id || !self.are_object_arms(&a, &b) {
            return None;
        }
        let mut base = |arm: Value| {
            let (id, args) = self.class_of(arm.ty)?;
            let class = self.program.decl(id);
            if arm.shape != Shape::Name || !args.is_empty() || !class.templates.is_empty() || class.arguments.is_some()
            {
                return None;
            }
            let bases = self.bases(arm.ty).yes()?;
            let [(parent, Access::Public, false)] = bases[..] else { return None };
            self.is_script_class(parent).then_some(parent)
        };
        let parent = base(a)?;
        (base(b)? == parent && self.common(&a, &b).is_no()).then_some((a.ty, b.ty, parent))
    }

    fn are_object_arms(&self, yes: &Value, no: &Value) -> bool {
        let [x, y] = [yes, no].map(|arm| self.types.kind(arm.ty.id));
        let bound = |kind| {
            matches!(
                kind,
                TyKind::Class(..) | TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Delegate(_)
            )
        };
        yes.place == Place::Object && no.place == Place::Object && bound(x) && bound(y)
    }

    fn is_class_pointer(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Pointer(to) if matches!(self.types.kind(to.id), TyKind::Class(..)))
    }

    pub(super) fn binds_arms(&self, to: QTy, yes: &Value, no: &Value) -> bool {
        let is_pointer = |arm: &Value| matches!(self.types.kind(arm.ty.id), TyKind::Pointer(_));
        self.types.referred(to).1.is_some()
            && self.is_class_value(yes) == self.is_class_value(no)
            && !(is_pointer(yes) && is_pointer(no))
    }

    /// A variable `T&` takes any two objects, but not `int64*` and `int32*`.
    pub(super) fn refuse_bound_arms(&mut self, to: QTy, expr: ExprId) -> bool {
        let (target, Some(binding)) = self.types.referred(to) else { return false };
        let ExprKind::Conditional { yes, no, .. } = self.program.expr_kind(expr) else { return false };
        let (a, b) = (self.value(yes, Use::default()), self.value(no, Use::default()));
        let to_number =
            |arm: &Value| matches!(self.types.kind(arm.ty.id), TyKind::Pointer(of) if self.number_of(of).is_some());
        let binds = match binding {
            Binding::Rvalue => self.is_class_value(&a) && self.is_class_value(&b),
            Binding::Lvalue if target.constant => self.binds_arms(to, &a, &b),
            Binding::Lvalue => !(to_number(&a) && to_number(&b)),
        };
        !binds && self.refuse_arms(expr)
    }

    /// `auto& r = x ? first : second;` compiles, `r.field` does not.
    pub(super) fn refuse_unnamed_arms(&mut self, expr: ExprId) -> bool {
        let ExprKind::Name { .. } = self.program.expr_kind(expr) else { return false };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        let decl = self.program.decl(id);
        let (Some(node), Written::Value(init), DeclKind::Variable) = (decl.ty, decl.init, decl.kind) else {
            return false;
        };
        let TypeNode::Reference(inner, _) = self.program.node(node) else { return false };
        let inner = match self.program.node(inner) {
            TypeNode::Const(inner) => self.program.node(inner),
            other => other,
        };
        let at = match self.program.expr_kind(init) {
            ExprKind::Conditional { yes, .. } if matches!(inner, TypeNode::Auto) => self.start(yes),
            _ => return false,
        };
        !self.reports.iter().any(|old| old.at == at) && self.refuse_arms(init)
    }

    /// Two arms the compiler is known to refuse, though no rule for conversions says so.
    fn are_strange_arms(&mut self, yes: &Value, no: &Value, matched: bool) -> bool {
        let integer = |ty: QTy| ty.id == QTy::INT32.id || ty.id == QTy::number(Number::Int64).id;
        match (self.types.kind(yes.ty.id), self.types.kind(no.ty.id)) {
            (TyKind::Closure(x), TyKind::Closure(y)) => {
                let signature =
                    |typer: &mut Typer, lambda| typer.closure(lambda).yes().map(|id| typer.types.function_type(id));
                !matched
                    && (self.has_captures(x) || self.has_captures(y) || {
                        let (a, b) = (signature(self, x), signature(self, y));
                        a.is_some() && b.is_some() && a != b
                    })
            }
            (TyKind::Closure(x), TyKind::Number(_)) => self.has_captures(x) && integer(no.ty),
            (TyKind::Functions(x), TyKind::Functions(y)) if !matched => {
                let only = |typer: &mut Typer, set| match typer.types.set(set).list[..] {
                    [one] if one.templates == 0 && !one.on_object => Some(typer.types.function_type(one.signature)),
                    _ => None,
                };
                let (a, b) = (only(self, x), only(self, y));
                a.is_some() && b.is_some() && a != b
            }
            (TyKind::Number(_), TyKind::Array(..)) => matched && integer(yes.ty) && no.shape == Shape::Literal,
            (TyKind::Number(_), TyKind::Null) if matched => integer(yes.ty),
            (TyKind::Null, TyKind::Number(_)) => integer(no.ty) && (matched || !self.is_zero_literal(no)),
            (TyKind::Class(Owner::Library(x), _), TyKind::Class(Owner::Library(y), _)) => {
                let (x, y) = (self.library.type_name(x), self.library.type_name(y));
                let plain = |name| matches!(name, "std::array" | "std::pair" | "std::vector");
                plain(x) && plain(y) || x == "std::optional" && y == "std::vector"
            }
            _ => false,
        }
    }

    fn arms_type(&mut self, yes: &Value, no: &Value, matched: bool) -> Answer<QTy> {
        if self.are_strange_arms(yes, no, matched) {
            return Answer::No;
        }
        let is_void = |value: &Value| value.ty.id == TyId::VOID;
        if is_void(yes) || is_void(no) {
            let other = if is_void(yes) { no } else { yes };
            let known = match self.types.kind(other.ty.id) {
                TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Null => true,
                TyKind::Class(..) => is_plain(other),
                TyKind::Array(..) => other.shape == Shape::Literal,
                TyKind::Enum(owner) => self.is_scoped(owner) == Some(true),
                _ => false,
            };
            return if known { Answer::No } else { Answer::Unknown };
        }
        let is_taken = |value: &Value| {
            value.expr.is_some_and(|expr| {
                matches!(self.program.expr_kind(expr), ExprKind::Unary { op: Op::Amp, value, .. }
                    if matches!(self.program.expr_kind(value), ExprKind::Name { .. }))
            })
        };
        let plain = (is_plain(yes) || is_taken(yes)) && (is_plain(no) || is_taken(no));
        let one_plain = is_plain(yes) || is_plain(no);
        let called = one_plain && is_stored_or_called(yes) && is_stored_or_called(no);
        let counted = !matched && (self.is_number_beside_address(yes, no) || self.is_number_beside_address(no, yes));
        let called = called || counted;
        let (a, b) = (self.decayed_type(yes.ty), self.decayed_type(no.ty));
        let (answer, proven) = match (self.types.kind(a.id), self.types.kind(b.id)) {
            (TyKind::Enum(_), TyKind::Enum(_)) => {
                let scoped = self.scoped_operand(yes) == Some(true) || self.scoped_operand(no) == Some(true);
                (Answer::No, plain || scoped && called)
            }
            (TyKind::Pointer(x), TyKind::Pointer(y)) if self.comparable_pointees(x, y).is_no() => (Answer::No, plain),
            (TyKind::Class(..), _) | (_, TyKind::Class(..)) => (self.common(yes, no), true),
            _ if counted => (Answer::No, true),
            _ => (self.common(yes, no), called),
        };
        match answer {
            Answer::No if !proven => Answer::Unknown,
            answer => answer,
        }
    }

    fn appended_element(&mut self, target: &Value) -> bool {
        let Some(expr) = target.expr else { return false };
        let ExprKind::Index { base, args } = self.program.expr_kind(expr) else { return false };
        let Some(arg) = self.program.list::<ExprId>(args).next() else { return false };
        if args.len() != 1 || !self.plain_operator_body() {
            return false;
        }
        let object = self.value(base, Use::default());
        if matches!(self.types.kind(object.ty.id), TyKind::Array(of, Some(_)) if of == target.ty) {
            return self.read_array_index(base);
        }
        if object.shape != Shape::Name || !self.is_of(object.ty, "std::map") {
            return false;
        }
        let key = self.value(arg, Use::default());
        if self.key_of(object.ty) != Some(key.ty.without_const())
            || self.scoped_operand(&key) != Some(true)
            || !matches!(self.program.found(arg, &self.library), Found::Decl(id) if self.program.decl(id).kind == DeclKind::Enumerator)
        {
            return false;
        }
        let parts = Parts { types: [Some(object.ty), Some(key.ty.without_const())], ..Parts::default() };
        self.report(self.start(expr), Problem::Other { kind: &ENUM_KEY_ADD, parts }, &[object, key])
    }

    pub(super) fn scalar_update(&mut self, target: ExprId) -> Option<Op> {
        if !self.context.in_body_prefix
            || self.context.after_exit
            || !self.plain_operator_body()
            || !self.program.stuck.is_empty()
            || self.instances.querying
            || self.asked != 0
        {
            return None;
        }
        let body = self.program.decl(self.context.function?).body?;
        let StmtKind::Expr(expr) = self.direct_statement(body, self.start(target))? else { return None };
        let ExprKind::Assign { op, target: left, value } = self.program.expr_kind(expr) else { return None };
        if left != target {
            return None;
        }
        match self.program.expr_kind(value) {
            ExprKind::Literal(Literal::Number(..)) => Some(op),
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(value, &self.library) else { return None };
                let decl = self.program.decl(id);
                if !matches!(decl.kind, DeclKind::Parameter | DeclKind::Variable) || decl.at >= self.start(value) {
                    return None;
                }
                let ty = self.declared(id);
                self.number_of(self.types.referred(ty).0).map(|_| op)
            }
            _ => None,
        }
    }

    fn refused_vector_update(&mut self, op: Op, target: &Value, value: &Value) -> bool {
        if op != Op::StarAssign
            || target.shape != Shape::Name
            || target.place != Place::Object
            || target.ty.constant
            || self.number_of(value.ty).is_none()
            || target.expr.and_then(|expr| self.scalar_update(expr)) != Some(op)
        {
            return false;
        }
        let set = self.operators(op, target.ty, Some(value.ty));
        if !set.complete || set.list.is_empty() || self.written_operators(op) != set.list.len() {
            return false;
        }
        for one in set.list.iter() {
            let Some(id) = one.decl else { return false };
            let decl = self.program.decl(id);
            let sig = self.types.signature(one.signature);
            let [left, right] = sig.params[..] else { return false };
            let (receiver, binding) = self.types.referred(left);
            let (rhs, reference) = self.types.referred(right);
            if decl.scope != Program::FILE
                || decl.kind != DeclKind::Operator(op)
                || decl.body.is_none()
                || decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
                || one.templates != 0
                || self.is_constrained(one)
                || !self.fixed_signature(one.signature)
                || sig.required != 2
                || decl.ty.is_some_and(|ty| self.program.several.contains_key(&ty))
                || binding != Some(Binding::Lvalue)
                || receiver.constant
                || !matches!(self.types.kind(receiver.id), TyKind::Class(..))
                || reference.is_some() && !(rhs.constant && reference == Some(Binding::Lvalue))
            {
                return false;
            }
            if receiver.id == target.ty.id && self.number_of(rhs).is_none() && rhs.id != target.ty.id {
                let Some((class, args)) = self.class_of(rhs) else { return false };
                let decl = self.program.decl(class);
                if !args.is_empty() || !decl.templates.is_empty() || !self.program.bases_of(class).is_empty() {
                    return false;
                }
            }
        }
        let call = Call { object: None, explicit: &[], args: &[*target, *value], how: Init::Argument };
        let previous = self.unsatisfied;
        let choice = self.choose(&set, call);
        self.unsatisfied = previous;
        matches!(choice, Choice::Nothing | Choice::Argument { .. })
    }

    pub(super) fn compound(&mut self, op: Op, target: &Value, value: &Value, at: u32) {
        if self.is_open(target.ty) || self.is_open(value.ty) || op.without_assign().is_none() {
            return;
        }
        if op == Op::PlusAssign
            && target.shape == Shape::Index
            && self.is_of(target.ty, "std::string")
            && value.expr.is_some_and(|expr| {
                matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
            })
            && !self.may_be_declared(op, target, Some(value))
            && self.appended_element(target)
        {
            return;
        }
        if op == Op::PlusAssign && self.number_of(value.ty).is_some() {
            if let Some((map, index)) = self.step_key(target, true) {
                let parts = Parts { types: [Some(map.ty), Some(index.ty.without_const())], ..Parts::default() };
                self.report(at, Problem::Other { kind: &ENUM_KEY_ADD, parts }, &[map, index]);
                return;
            }
        }
        if op == Op::PlusAssign
            && is_stored(target)
            && self.number_of(target.ty).is_some()
            && self.closure_operand(op, value)
        {
            self.refuse_operator(Outcome::No, op, target, Some(value), at);
            return;
        }
        if self.is_of(target.ty, "std::string")
            && self.reads_operands(op, target, Some(value))
            && value.expr.is_some_and(|expr| self.refuse_index(expr))
        {
            return;
        }
        let is_vec = ["vec2", "vec3", "vec4"].iter().any(|name| self.is_of(target.ty, name));
        let single = op == Op::StarAssign
            && self.program.extent == Extent::Whole
            && !self.context.behind_return
            && self.number_of(value.ty) == Some(Number::Float32)
            && self.is_of(target.ty, "vec2");
        let number = single || matches!(self.number_of(value.ty), Some(Number::Int32 | Number::Float64));
        if is_vec && (number || op == Op::StarAssign && value.ty.id == target.ty.id) {
            if matches!(op, Op::StarAssign | Op::SlashAssign) {
                let declared = self.may_be_declared(op, target, Some(value));
                if !declared || self.refused_vector_update(op, target, value) {
                    let problem = Problem::Operand { op, left: target.ty, right: Some(value.ty) };
                    if single {
                        self.defer_field_operand(at, problem);
                    }
                    if self.report(at, problem, &[*target, *value]) && declared {
                        self.direct_updates.insert(at);
                    }
                }
                return;
            }
        }
        if self.is_operator_owner(target) || self.is_operator_owner(value) {
            let outcome = self.declared_operator(op, target, Some(value));
            let outcome = self.settled(outcome, op, target, Some(value));
            match outcome {
                Outcome::Yes(_) | Outcome::Unknown => return,
                Outcome::No | Outcome::LeftIsConst if self.is_class_value(target) => {
                    let is_library = self.library_class(target).is_some();
                    if is_library || matches!(self.converted_operand(target), Converted::Nothing) {
                        self.refuse_operator(outcome, op, target, Some(value), at);
                    }
                    return;
                }
                _ => {}
            }
        }
        let takes_value = matches!(self.types.kind(value.ty.id), TyKind::Class(..) | TyKind::Void);
        if takes_value && matches!(self.types.kind(target.ty.id), TyKind::Number(_)) {
            self.expect(value, target.ty.without_const(), Init::Compound, at);
        } else if self.refuses_compound(op, target, value) {
            self.refuse_operator(Outcome::No, op, target, Some(value), at);
        }
    }

    fn refuses_compound(&self, op: Op, target: &Value, value: &Value) -> bool {
        let Some(op) = op.without_assign() else { return false };
        if let TyKind::Delegate(_) = self.types.kind(target.ty.id) {
            let refused = matches!(self.types.kind(value.ty.id), TyKind::Functions(_) | TyKind::Null);
            return refused && is_stored(target) && matches!(op, Op::Plus | Op::Minus);
        }
        if !is_stored(target) || !is_stored(value) {
            return false;
        }
        let is_float = |value: &Value| self.number_of(value.ty).is_some_and(Number::is_float);
        match (self.types.kind(target.ty.id), self.types.kind(value.ty.id)) {
            (TyKind::Enum(_), TyKind::Number(_) | TyKind::Enum(_)) => is_plain(value),
            (TyKind::Number(_), TyKind::Enum(_)) if self.scoped_operand(value) != Some(false) => {
                self.scoped_operand(value) == Some(true)
            }
            (TyKind::Number(_), TyKind::Number(_) | TyKind::Enum(_)) => {
                needs_integers(op) && (is_float(target) || is_float(value))
            }
            (TyKind::Pointer(_), TyKind::Enum(_)) => {
                op == Op::Plus && target.shape == Shape::Name && self.scoped_operand(value) == Some(true)
            }
            (TyKind::Pointer(_), TyKind::Number(_)) => {
                !matches!(op, Op::Plus | Op::Minus) && target.shape == Shape::Name && is_plain(value)
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::{DeclId, Program, ScopeKind};
    use crate::model::syntax::{Constant, Literal};
    use crate::model::testing::Bench;

    fn bench() -> Bench {
        let mut bench = Bench::new();
        bench.declare(DeclKind::Enum, "E", Program::FILE);
        bench.declare(DeclKind::Enum, "U", Program::FILE);
        let scoped = bench.declare(DeclKind::Enum, "K", Program::FILE);
        bench.typer.program.decls[scoped.0 as usize].flags = Flags::SCOPED;
        bench.class("S");
        bench
    }

    impl Bench {
        fn member_operator(&mut self, class: DeclId, op: Op, signature: &str) {
            let scope = self.typer.program.decl(class).inner.expect("a class");
            let name = format!("operator{}", op.text());
            self.callable(DeclKind::Operator(op), &name, scope, signature, Flags::CONST);
        }

        fn add_conversion(&mut self, class: DeclId, to: &str, flags: Flags) {
            let scope = self.typer.program.decl(class).inner.expect("a class");
            assert_eq!(self.typer.program.scope_of(scope).kind, ScopeKind::Class);
            self.callable(DeclKind::Conversion, "<conversion>", scope, &format!("{to} ()"), flags.with(Flags::CONST));
        }

        fn operator_type(&mut self, op: Op, left: (&str, Shape), right: (&str, Shape)) -> String {
            let (left, right) = (self.object(left.0, left.1), self.object(right.0, right.1));
            match self.typer.operator(op, &left, Some(&right)) {
                Answer::Yes(ty) => self.typer.spell(ty),
                Answer::No => "no".to_string(),
                Answer::Unknown => "?".to_string(),
            }
        }

        fn named_operands(&mut self, op: Op, left: &str, right: &str) -> String {
            self.operator_type(op, (left, Shape::Name), (right, Shape::Name))
        }

        fn fixed(&mut self, value: Value) -> ExprId {
            if let Some(expr) = value.expr {
                return expr;
            }
            let expr = self.expr(ExprKind::Opaque);
            self.typer.remember(expr, Value { expr: Some(expr), ..value });
            expr
        }

        fn type_of_kind(&mut self, kind: ExprKind) -> String {
            let expr = self.expr(kind);
            let value = self.typer.value(expr, Use::default());
            self.typer.spell(value.ty)
        }

        fn binary_type(&mut self, op: Op, left: Value, right: Value) -> String {
            let (left, right) = (self.fixed(left), self.fixed(right));
            self.type_of_kind(ExprKind::Binary { op, left, right })
        }
    }

    #[test]
    fn results_of_numbers() {
        let mut bench = bench();
        for (op, left, right, wanted) in [
            (Op::Plus, "int8", "uint8", "int32"),
            (Op::Plus, "char", "char", "int32"),
            (Op::Star, "uint32", "int32", "uint32"),
            (Op::Minus, "int64", "uint64", "uint64"),
            (Op::Slash, "int32", "float32", "float32"),
            (Op::ShiftLeft, "int8", "int64", "int32"),
            (Op::ShiftRight, "uint32", "uint64", "uint32"),
            (Op::Pipe, "E", "E", "int32"),
            (Op::Plus, "E", "int64", "int64"),
            (Op::Less, "int32", "uint64", "bool"),
            (Op::Equal, "E", "U", "bool"),
            (Op::Equal, "K", "K", "bool"),
            (Op::Spaceship, "int32", "int32", "std::strong_ordering"),
            (Op::Spaceship, "int32", "float64", "std::partial_ordering"),
        ] {
            assert_eq!(bench.named_operands(op, left, right), wanted, "{left} {} {right}", op.text());
        }
    }

    #[test]
    fn numbers_without_an_operator() {
        let mut bench = bench();
        assert_eq!(bench.named_operands(Op::Percent, "float64", "int32"), "no");
        assert_eq!(bench.named_operands(Op::ShiftLeft, "float64", "int32"), "no");
        assert_eq!(bench.operator_type(Op::Amp, ("int32", Shape::Index), ("float64", Shape::Literal)), "no");
        for shape in [Shape::Field, Shape::Call, Shape::Index, Shape::Computed, Shape::Cast] {
            assert_eq!(bench.operator_type(Op::Percent, ("float64", shape), ("int32", Shape::Literal)), "no");
        }
        for shape in [Shape::Field, Shape::Call, Shape::Computed] {
            assert_eq!(bench.operator_type(Op::Percent, ("int32", Shape::Name), ("float64", shape)), "no");
        }
        for shape in [Shape::Field, Shape::Call, Shape::Index] {
            assert_eq!(bench.operator_type(Op::Plus, ("K", shape), ("int32", Shape::Literal)), "no");
            assert_eq!(bench.operator_type(Op::Equal, ("K", shape), ("E", Shape::Name)), "no");
        }
        assert_eq!(bench.operator_type(Op::Equal, ("K", Shape::Field), ("int32", Shape::Field)), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "int32", "K"), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "K", "int32"), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "int64", "uint64"), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "int32", "uint32"), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "const int32", "uint32"), "std::strong_ordering");
        assert_eq!(bench.named_operands(Op::Spaceship, "uint32", "int64"), "std::strong_ordering");
        for (op, left, right) in [(Op::Plus, "K", "int32"), (Op::Pipe, "K", "K"), (Op::Equal, "K", "E")] {
            assert_eq!(bench.named_operands(op, left, right), "no", "{left} {right}");
        }
    }

    #[test]
    fn pointers_add_and_compare() {
        let mut bench = bench();
        for (op, left, right, wanted) in [
            (Op::Plus, "int32*", "int64", "int32*"),
            (Op::Plus, "E", "int32*", "int32*"),
            (Op::Minus, "int32*", "uint8", "int32*"),
            (Op::Minus, "int32*", "const int32*", "int64"),
            (Op::Plus, "int32[4]", "int32", "int32*"),
            (Op::Plus, "int32*", "float64", "no"),
            (Op::Plus, "int32*", "K", "?"),
            (Op::Slash, "int32*", "int32", "no"),
            (Op::Slash, "int32", "int32*", "no"),
            (Op::Star, "int32*", "int32*", "no"),
            (Op::Plus, "int32*", "int32*", "no"),
            (Op::Plus, "void*", "int32", "no"),
            (Op::Minus, "int32", "int32*", "no"),
            (Op::Minus, "int32*", "int64*", "no"),
            (Op::Star, "int32", "const char*", "no"),
            (Op::Equal, "int32*", "const int32*", "bool"),
            (Op::Less, "int32*", "void*", "bool"),
            (Op::Equal, "int32*", "int64*", "no"),
            (Op::Equal, "int32*", "nullptr", "bool"),
            (Op::Equal, "int32*", "int32", "no"),
            (Op::Equal, "int32*", "E", "no"),
        ] {
            assert_eq!(bench.named_operands(op, left, right), wanted, "{left} {} {right}", op.text());
        }
        for shape in [Shape::Field, Shape::Call, Shape::Index] {
            assert_eq!(bench.operator_type(Op::Plus, ("int32*", Shape::Name), ("float64", shape)), "no");
            assert_eq!(bench.operator_type(Op::Plus, ("int32*", shape), ("float64", Shape::Literal)), "no");
            assert_eq!(bench.operator_type(Op::Plus, ("int32*", shape), ("int32*", shape)), "no");
            assert_eq!(bench.operator_type(Op::Star, ("int32*", shape), ("int32", Shape::Literal)), "no");
            assert_eq!(bench.operator_type(Op::Pipe, ("int32*", shape), ("int32", Shape::Literal)), "?");
        }
        for (op, left, right, wanted) in [
            (Op::Minus, "int32", "int32*", "no"),
            (Op::Minus, "int32*", "int64*", "no"),
            (Op::Equal, "int32*", "int64*", "no"),
        ] {
            assert_eq!(bench.operator_type(op, (left, Shape::Field), (right, Shape::Field)), wanted);
        }
        assert_eq!(bench.operator_type(Op::Equal, ("int32*", Shape::Call), ("int64*", Shape::Name)), "no");
        assert_eq!(bench.operator_type(Op::Minus, ("int32*", Shape::Field), ("int64*", Shape::Name)), "no");
        assert_eq!(bench.operator_type(Op::Plus, ("void*", Shape::Field), ("int32", Shape::Literal)), "no");
        assert_eq!(bench.operator_type(Op::Less, ("int32*", Shape::Field), ("nullptr", Shape::Literal)), "no");
        assert_eq!(bench.operator_type(Op::Less, ("int32*", Shape::Field), ("int64*", Shape::Name)), "no");
        assert_eq!(bench.named_operands(Op::Less, "nullptr", "int32*"), "no");
        assert_eq!(bench.named_operands(Op::Spaceship, "int32*", "int32"), "no");
        for op in [Op::Pipe, Op::Amp, Op::ShiftLeft] {
            assert_eq!(bench.named_operands(op, "int32*", "int32"), "?");
        }
        let zero = bench.literal(Literal::Number(Number::Int32, Some(Constant::Int(0))));
        let pointer = bench.object("int32*", Shape::Name);
        assert_eq!(bench.binary_type(Op::Equal, pointer, zero), "bool");
        assert!(bench.messages().is_empty());
        bench.binary_type(Op::Less, pointer, zero);
        let text = bench.literal(Literal::Text { wide: false, length: 1 });
        bench.binary_type(Op::Greater, text, zero);
        assert_eq!(
            bench.messages(),
            ["cannot compare `int32*` with `int32`", "cannot compare a string literal with `int32`"]
        );
    }

    #[test]
    fn classes_need_operators() {
        let mut bench = bench();
        let class = bench.class("V");
        bench.member_operator(class, Op::Plus, "V (const V&)");
        bench.member_operator(class, Op::Equal, "bool (const V&)");
        assert_eq!(bench.named_operands(Op::Plus, "V", "V"), "V");
        assert_eq!(bench.named_operands(Op::NotEqual, "V", "V"), "bool");
        for (op, left, right) in [
            (Op::Minus, "V", "V"),
            (Op::Plus, "V", "int32"),
            (Op::Plus, "int32", "V"),
            (Op::Equal, "V", "int32"),
            (Op::Equal, "int32", "V"),
            (Op::Less, "V", "V"),
            (Op::Equal, "S", "S"),
            (Op::Equal, "S", "nullptr"),
        ] {
            assert_eq!(bench.named_operands(op, left, right), "no", "{left} {} {right}", op.text());
        }
        assert_eq!(bench.named_operands(Op::Plus, "S", "what"), "?");
        let ordered = bench.class("W");
        bench.member_operator(ordered, Op::Spaceship, "int32 (const W&)");
        assert_eq!(bench.named_operands(Op::Less, "W", "W"), "bool");
        assert_eq!(bench.named_operands(Op::Equal, "W", "W"), "no");
        let written = bench.typer.program.decls.len() - 1;
        bench.typer.program.decls[written].flags = Flags::CONST.with(Flags::DEFAULTED);
        assert_eq!(bench.named_operands(Op::Equal, "W", "W"), "?");
        let (a, b) = (bench.object("S", Shape::Field), bench.object("int32", Shape::Literal));
        bench.binary_type(Op::Plus, a, b);
        assert_eq!(bench.messages(), ["no `+` for `S` and `int32`"]);
    }

    #[test]
    fn conversions_reach_the_operators_of_numbers() {
        let mut bench = bench();
        let class = bench.class("N");
        bench.add_conversion(class, "int32", Flags::default());
        assert_eq!(bench.named_operands(Op::Star, "N", "N"), "int32");
        assert_eq!(bench.named_operands(Op::Less, "N", "float64"), "bool");
        assert_eq!(bench.named_operands(Op::Plus, "N", "S"), "no");
        assert_eq!(bench.named_operands(Op::Percent, "N", "float64"), "?");
        let value = bench.object("N", Shape::Name);
        assert_eq!(bench.typer.operator(Op::Minus, &value, None).yes(), Some(QTy::INT32));
        assert_eq!(bench.typer.operator(Op::Not, &value, None).yes(), Some(QTy::BOOL));
        let hidden = bench.class("X");
        bench.add_conversion(hidden, "int32", Flags::EXPLICIT);
        assert_eq!(bench.named_operands(Op::Plus, "X", "int32"), "no");
    }

    #[test]
    fn competing_builtin_needs_two_opposite_ranks() {
        use super::super::call::tests::messages_of_instances;
        let check = |conversion: &str, rhs: &str| {
            messages_of_instances(&format!(
                "struct N {{ int64 total = 0; int64 operator+(int64 x) {{ return total + x; }} {conversion} }};
                 N a; int64 main() {{ int64 step = 1; return a + {rhs}; }}"
            ))
        };
        let implicit = "operator int64&() { return total; }";
        assert!(check("", "1").is_empty());
        assert!(check("explicit operator int64&() { return total; }", "1").is_empty());
        assert!(check(implicit, "step").is_empty());
        assert!(check("private: operator int64&() { return total; }", "1").is_empty());
        assert!(check("operator int64&() { return total; } operator bool() { return true; }", "1").is_empty());
        assert_eq!(
            check(implicit, "1"),
            ["`operator+` is ambiguous for `N` and `int32`: a built-in operator also fits"]
        );
    }

    #[test]
    fn unary_operators() {
        let mut bench = bench();
        let mut check = |op, ty: &str, shape, wanted: &str| {
            let value = bench.object(ty, shape);
            let value = bench.fixed(value);
            let found = bench.type_of_kind(ExprKind::Unary { op, value, postfix: false });
            assert_eq!(found, wanted, "{}{ty}", op.text());
        };
        check(Op::Minus, "int8", Shape::Name, "int32");
        check(Op::Minus, "float32", Shape::Name, "float32");
        check(Op::Tilde, "uint32", Shape::Name, "uint32");
        check(Op::Minus, "E", Shape::Name, "int32");
        check(Op::Star, "const int32*", Shape::Name, "const int32");
        check(Op::Star, "S[3]", Shape::Name, "S");
        check(Op::Amp, "const S", Shape::Name, "const S*");
        check(Op::Not, "int32*", Shape::Field, "bool");
        check(Op::Star, "int32", Shape::Call, "?");
        check(Op::Minus, "S", Shape::Index, "?");
        check(Op::Not, "S", Shape::Name, "?");
        check(Op::Not, "K", Shape::Name, "?");
        check(Op::Minus, "const char*", Shape::Name, "?");
        check(Op::Tilde, "float64", Shape::Name, "?");
        check(Op::Star, "void*", Shape::Name, "?");
        check(Op::Star, "E", Shape::Name, "?");
        check(Op::Minus, "K", Shape::Name, "?");
        check(Op::Minus, "nullptr", Shape::Literal, "?");
        check(Op::Minus, "const char*", Shape::Index, "?");
        check(Op::Not, "void", Shape::Call, "?");
        check(Op::Minus, "void", Shape::Call, "void");
        check(Op::Amp, "int32", Shape::Literal, "?");
        assert_eq!(
            bench.messages(),
            [
                "`int32` is not a pointer, so `*` cannot be used on it",
                "no `-` for `S`",
                "no `!` for `S`",
                "`K` cannot be a condition",
                "no `-` for `const char*`",
                "no `~` for `float64`",
                "`void*` is not a pointer, so `*` cannot be used on it",
                "`E` is not a pointer, so `*` cannot be used on it",
                "no `-` for `K`",
                "no `-` for `nullptr`",
                "`&` needs a variable, field, element or function, not a value of type `int32`",
            ]
        );
    }

    #[test]
    fn steps() {
        let mut bench = bench();
        let mut check = |ty: &str, postfix| {
            let value = bench.object(ty, Shape::Name);
            let value = bench.fixed(value);
            let expr = bench.expr(ExprKind::Unary { op: Op::Increment, value, postfix });
            let value = bench.typer.value(expr, Use::default());
            (value.place, bench.typer.reports.len())
        };
        assert_eq!(check("int32", false), (Place::Object, 0));
        assert_eq!(check("int32", true), (Place::Temporary, 0));
        assert_eq!(check("int32*", true).1, 0);
        assert_eq!(check("E", true).1, 1);
        assert_eq!(check("S", false).1, 2);
        assert_eq!(check("const int32", false).1, 3);
        assert_eq!(check("void*", true).1, 4);
    }

    #[test]
    fn comparisons_with_pointers_ask_for_the_shape() {
        let mut bench = bench();
        let text = bench.literal(Literal::Text { wide: false, length: 1 });
        let (name, field) = (bench.object("int64", Shape::Name), bench.object("int64", Shape::Field));
        assert_eq!(bench.binary_type(Op::Equal, field, text), "?");
        assert!(bench.messages().is_empty());
        bench.binary_type(Op::Equal, name, text);
        let nothing = Value::temporary(QTy::VOID, Shape::Call);
        bench.binary_type(Op::Plus, nothing, name);
        assert_eq!(
            bench.messages(),
            ["cannot compare a string literal with `int64`", "a call without a result is used as a value",]
        );
    }

    #[test]
    fn both_sides_of_and_are_conditions() {
        let mut bench = bench();
        let (class, number) = (bench.object("S", Shape::Name), bench.object("int32", Shape::Name));
        let (scoped, pointer) = (bench.object("K", Shape::Name), bench.object("S*", Shape::Name));
        assert_eq!(bench.binary_type(Op::And, number, pointer), "bool");
        bench.binary_type(Op::Or, number, class);
        bench.binary_type(Op::And, scoped, number);
        let nothing = Value::temporary(QTy::VOID, Shape::Call);
        bench.binary_type(Op::And, nothing, number);
        assert_eq!(
            bench.messages(),
            ["`S` cannot be a condition", "`K` cannot be a condition", "a call without a result is used as a value",]
        );
    }

    #[test]
    fn arms_have_a_common_type() {
        let mut bench = bench();
        let mut check = |test: &str, yes: &str, no: &str| {
            let [test, yes, no] = [test, yes, no].map(|ty| {
                let value = bench.object(ty, Shape::Name);
                bench.fixed(value)
            });
            let expr = bench.expr(ExprKind::Conditional { test, yes, no });
            let value = bench.typer.value(expr, Use::default());
            bench.typer.refuse_arms(expr);
            (bench.typer.spell(value.ty), value.place, bench.typer.reports.len())
        };
        assert_eq!(check("bool", "int8", "int8"), ("int8".to_string(), Place::Object, 0));
        assert_eq!(check("bool", "int8", "uint8"), ("int32".to_string(), Place::Temporary, 0));
        assert_eq!(check("bool", "S", "const S"), ("const S".to_string(), Place::Object, 0));
        assert_eq!(check("bool", "int32*", "nullptr").0, "int32*");
        assert_eq!(check("bool", "int32", "int32*").2, 1);
        assert_eq!(check("bool", "int32", "S").2, 2);
        assert_eq!(check("bool", "E", "U").2, 3);
        assert_eq!(check("bool", "K", "int32").2, 4);
        assert_eq!(check("S", "int32", "int32").2, 5);
        assert_eq!(check("what", "what", "int32").2, 5);
        assert_eq!(check("bool", "int32*", "int64*").2, 6);
        assert_eq!(check("bool", "void", "int32").2, 7);
        assert_eq!(check("void", "int32", "int32"), ("int32".to_string(), Place::Object, 7));
    }

    #[test]
    fn references_bind_each_arm() {
        let mut bench = bench();
        bench.class("T");
        let mut check = |to: Option<&str>, yes: &str, no: &str| {
            let wanted = to.map(|to| bench.ty(to));
            let [test, yes, no] = ["bool", yes, no].map(|ty| {
                let value = bench.object(ty, Shape::Name);
                bench.fixed(value)
            });
            let expr = bench.expr(ExprKind::Conditional { test, yes, no });
            bench.typer.value(expr, Use { wanted, ..Use::default() });
            bench.typer.refuse_bound_arms(wanted.unwrap_or(QTy::VOID), expr);
            bench.typer.reports.len()
        };
        assert_eq!(check(None, "S", "T"), 0);
        assert_eq!(check(Some("S&"), "S", "T"), 0);
        assert_eq!(check(Some("const S&"), "S", "std::string"), 0);
        assert_eq!(check(Some("int64&"), "int64", "S"), 0);
        assert_eq!(check(Some("S*&"), "S*", "T*"), 0);
        assert_eq!(check(Some("const int64&"), "int64", "S"), 1);
        assert_eq!(check(Some("int64*&"), "int64*", "int32*"), 2);
        assert_eq!(check(Some("S"), "S", "T"), 3);
    }

    #[test]
    fn compound_assignment() {
        let mut bench = bench();
        let class = bench.class("V");
        bench.member_operator(class, Op::Plus, "V (const V&)");
        let mut check = |op, target: &str, value: &str| {
            let (target, value) = (bench.object(target, Shape::Name), bench.object(value, Shape::Name));
            bench.typer.compound(op, &target, &value, 0);
            bench.typer.reports.len()
        };
        assert_eq!(check(Op::PlusAssign, "int32", "float64"), 0);
        assert_eq!(check(Op::StarAssign, "int32", "const char*"), 0);
        assert_eq!(check(Op::PlusAssign, "int32", "int32*"), 0);
        assert_eq!(check(Op::PlusAssign, "int32", "S"), 1);
        assert_eq!(check(Op::PlusAssign, "V", "V"), 2);
        assert_eq!(check(Op::PlusAssign, "V", "what"), 2);
        assert_eq!(check(Op::PlusAssign, "int32*", "float64"), 2);
        assert_eq!(check(Op::PlusAssign, "int32*", "int64*"), 2);
        assert_eq!(check(Op::StarAssign, "int32*", "int32"), 3);
        assert_eq!(check(Op::PercentAssign, "int32", "float64"), 4);
        assert_eq!(check(Op::AmpAssign, "float64", "int32"), 5);
        assert_eq!(check(Op::PlusAssign, "int32", "K"), 6);
        assert_eq!(check(Op::PlusAssign, "int32", "E"), 6);
        assert_eq!(check(Op::PipeAssign, "E", "E"), 7);
        assert_eq!(check(Op::PipeAssign, "int32*", "int32"), 8);
        assert_eq!(bench.messages()[..2], ["cannot convert `S` to `int32`", "no `+=` for `V` and `V`"]);
    }
}

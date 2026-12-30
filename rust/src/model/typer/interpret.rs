use std::rc::Rc;

use super::constant::{arithmetic, fit, is_true, negated, wrapped, Typed};
use super::convert::common_number;
use super::{Context, Shape, Typer, Value};
use crate::model::library::LibraryName;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode};
use crate::model::types::{ArgsId, Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const STEPS: u32 = 20_000;
const DEPTH: u32 = 60;
const CALLS: usize = 40;
const LONGEST: usize = 4096;
const NESTED: u32 = 12;
/// For the whole program: `constexpr` functions that call each other can multiply the work.
const ALL_STEPS: u32 = 1_000_000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    Overflow(Number),
    Zero,
    Shift(i64, Number),
    Index(i64, i64),
    Range,
    Thrown,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Stop {
    Unknown,
    Fault(Fault),
}

type Outcome<T> = Result<T, Stop>;

#[derive(Clone, Debug)]
pub(super) enum Datum {
    Nothing,
    Unset(Number),
    Number(Constant, Number),
    List(QTy, Vec<Datum>),
    Text(Rc<str>, usize),
}

enum Slot {
    Own(Datum),
    Alias(Place),
}

#[derive(Clone)]
struct Place {
    frame: usize,
    decl: Option<DeclId>,
    path: Vec<usize>,
}

#[derive(Default)]
struct Frame {
    locals: Vec<(DeclId, Slot)>,
    object: Option<Datum>,
    args: Option<ArgsId>,
    has_other_numbers: bool,
}

struct Run {
    frames: Vec<Frame>,
    steps: u32,
    depth: u32,
}

enum Flow {
    Next,
    Break,
    Continue,
    Return(Datum),
}

fn known<T>(value: Option<T>) -> Outcome<T> {
    value.ok_or(Stop::Unknown)
}

fn truth(datum: &Datum) -> Outcome<bool> {
    match datum {
        Datum::Number(value, _) => Ok(is_true(*value)),
        _ => Err(Stop::Unknown),
    }
}

fn whole(datum: &Datum) -> Outcome<i128> {
    match datum {
        Datum::Number(Constant::Int(value), _) => Ok(*value),
        _ => Err(Stop::Unknown),
    }
}

fn of_bool(value: bool) -> Datum {
    Datum::Number(Constant::Int(value.into()), Number::Bool)
}

fn number((value, number): Typed) -> Datum {
    Datum::Number(value, number)
}

fn index(at: i128, count: usize) -> Outcome<usize> {
    match usize::try_from(at) {
        Ok(at) if at < count => Ok(at),
        _ => {
            let shown = at.clamp(i64::MIN.into(), i64::MAX.into()) as i64;
            Err(Stop::Fault(Fault::Index(shown, count as i64)))
        }
    }
}

fn part<'d>(mut datum: &'d mut Datum, path: &[usize]) -> Outcome<&'d mut Datum> {
    for &k in path {
        let Datum::List(_, items) = datum else { return Err(Stop::Unknown) };
        datum = known(items.get_mut(k))?;
    }
    Ok(datum)
}

impl Typer {
    pub(super) fn computed(&mut self, expr: ExprId) -> Option<Typed> {
        match self.compute_alone(expr) {
            Ok(Datum::Number(value, number)) => Some((value, number)),
            _ => None,
        }
    }

    pub fn fault(&mut self, expr: ExprId) -> Option<Fault> {
        match self.compute_alone(expr) {
            Err(Stop::Fault(fault)) => Some(fault),
            _ => None,
        }
    }

    fn compute_alone(&mut self, expr: ExprId) -> Outcome<Datum> {
        if self.computing >= NESTED {
            return Err(Stop::Unknown);
        }
        self.computing += 1;
        let frame = Frame { args: self.context.arguments, ..Frame::default() };
        let result = self.compute(expr, &mut Run { frames: vec![frame], steps: STEPS, depth: DEPTH });
        self.computing -= 1;
        result
    }

    fn step(&mut self, run: &mut Run) -> Outcome<()> {
        self.interpreted += 1;
        run.steps = known(run.steps.checked_sub(1).filter(|_| self.interpreted < ALL_STEPS))?;
        Ok(())
    }

    fn compute(&mut self, expr: ExprId, run: &mut Run) -> Outcome<Datum> {
        self.step(run)?;
        run.depth = known(run.depth.checked_sub(1))?;
        let result = self.compute_kind(expr, run);
        run.depth += 1;
        result
    }

    fn compute_kind(&mut self, expr: ExprId, run: &mut Run) -> Outcome<Datum> {
        match self.program.expr_kind(expr) {
            ExprKind::Literal(Literal::Number(kind, Some(value))) => Ok(Datum::Number(value, kind)),
            ExprKind::Literal(Literal::Text { wide: false, .. }) => {
                let text = known(self.plain_text(expr))?;
                Ok(Datum::Text(text, 0))
            }
            ExprKind::Name { .. } => self.compute_name(expr, run),
            ExprKind::Unary { op: op @ (Op::Increment | Op::Decrement), value, postfix } => {
                let place = self.place(value, run)?;
                let old = self.read(&place, run)?;
                let one = Datum::Number(Constant::Int(1), Number::Int32);
                let op = if op == Op::Increment { Op::Plus } else { Op::Minus };
                let new = match (stepped(op, &old, &one), &old) {
                    (Err(Stop::Fault(Fault::Overflow(_))), &Datum::Number(Constant::Int(value), kind)) => {
                        let by = if op == Op::Plus { 1 } else { -1 };
                        Datum::Number(Constant::Int(wrapped(value + by, kind)), kind)
                    }
                    (new, _) => new?,
                };
                *Self::stored(&place, run)? = new.clone();
                Ok(if postfix { old } else { new })
            }
            ExprKind::Unary { op, value, postfix: false } => match (op, self.compute(value, run)?) {
                (Op::Plus | Op::Minus | Op::Not | Op::Tilde, Datum::Number(value, kind)) => {
                    negated(op, (value, kind)).map(number)
                }
                (Op::Star, Datum::Text(text, at)) => letter(&text, at),
                _ => Err(Stop::Unknown),
            },
            ExprKind::Binary { op: op @ (Op::And | Op::Or), left, right } => {
                let left = truth(&self.compute(left, run)?)?;
                let result = if left == (op == Op::Or) { left } else { truth(&self.compute(right, run)?)? };
                Ok(of_bool(result))
            }
            ExprKind::Binary { op: Op::Comma, left, right } => {
                self.compute(left, run)?;
                self.compute(right, run)
            }
            ExprKind::Binary { op, left, right } => {
                let left = self.compute(left, run)?;
                let right = self.compute(right, run)?;
                combined(op, &left, &right)
            }
            ExprKind::Conditional { test, yes, no } => {
                let test = truth(&self.compute(test, run)?)?;
                let (chosen, other) = if test { (yes, no) } else { (no, yes) };
                match self.compute(chosen, run)? {
                    Datum::Number(value, kind) => {
                        let other = known(self.number_kind(other, run, 0))?;
                        let common = if kind == other { kind } else { common_number(kind, other) };
                        Ok(Datum::Number(known(fit(value, common))?, common))
                    }
                    value => Ok(value),
                }
            }
            ExprKind::Cast { ty, value, .. } => {
                let ty = self.resolve_in(ty, run);
                let value = self.compute(value, run)?;
                self.converted(value, ty)
            }
            ExprKind::Construct { ty, args, braces } => {
                let ty = self.resolve_in(ty, run);
                self.built(ty, args, braces, run)
            }
            ExprKind::Call { callee, args } => self.compute_call(callee, args, run),
            ExprKind::Index { base, args } if args.len() == 1 => {
                let at = known(self.program.list(args).next())?;
                let base = self.compute(base, run)?;
                let at = whole(&self.compute(at, run)?)?;
                match base {
                    Datum::List(ty, mut items) if self.is_sequence(ty) => {
                        let at = index(at, items.len())?;
                        initialized(items.swap_remove(at))
                    }
                    Datum::Text(text, start) => letter(&text, known(usize::try_from(at).ok())?.saturating_add(start)),
                    _ => Err(Stop::Unknown),
                }
            }
            ExprKind::Member { base, path, arrow: false } => {
                let &[name] = self.program.path(path) else { return Err(Stop::Unknown) };
                let Datum::List(ty, mut fields) = self.compute(base, run)? else { return Err(Stop::Unknown) };
                let at = known(self.field_index(ty, name.name))?;
                (at < fields.len()).then(|| fields.swap_remove(at)).map_or(Err(Stop::Unknown), initialized)
            }
            ExprKind::Assign { op, target, value } => {
                let place = self.place(target, run)?;
                let value = self.compute(value, run)?;
                let old = Self::stored(&place, run)?.clone();
                let new = match op.without_assign() {
                    Some(op) => stepped(op, &initialized(old)?, &value)?,
                    None => same_kind(&old, value)?,
                };
                *Self::stored(&place, run)? = new.clone();
                Ok(new)
            }
            ExprKind::SizeOf | ExprKind::Requires { .. } => {
                let args = known(run.frames.last())?.args;
                known(self.in_arguments(args, |typer| typer.known_condition(expr))).map(number)
            }
            _ => Err(Stop::Unknown),
        }
    }

    pub(in crate::model) fn failed_comparison(&mut self, test: ExprId) -> bool {
        let ExprKind::Binary { op: Op::Equal, left, right } = self.program.expr_kind(test) else { return false };
        match self.program.expr_kind(right) {
            ExprKind::Literal(Literal::Text { wide: false, .. }) => {
                let Found::Decl(id) = self.program.found(left, &self.library) else { return false };
                let decl = *self.program.decl(id);
                let Init::Value(init) = decl.init else { return false };
                if decl.kind != DeclKind::Variable
                    || !decl.flags.has(Flags::CONSTEXPR)
                    || !decl.templates.is_empty()
                    || !matches!(self.program.expr_kind(init), ExprKind::Literal(Literal::Text { wide: false, .. }))
                {
                    return false;
                }
                let ty = self.declared(id);
                self.is_of(ty, "std::string_view")
                    && self.plain_text(init).zip(self.plain_text(right)).is_some_and(|(a, b)| a != b)
                    && !self.program.decls.iter().any(|decl| decl.kind == DeclKind::Operator(Op::Equal))
            }
            ExprKind::Literal(Literal::Number(kind, Some(value))) => {
                let Some(result) = self.lambda_number(left) else { return false };
                arithmetic(Op::Equal, result, (value, kind)).is_ok_and(|(value, _)| !is_true(value))
            }
            _ => false,
        }
    }

    fn lambda_number(&mut self, expr: ExprId) -> Option<Typed> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return None };
        let variable = self.program.decl(id);
        let Init::Value(init) = variable.init else { return None };
        let ExprKind::Lambda(id) = self.program.expr_kind(init) else { return None };
        let function = *self.program.decl(id);
        if variable.kind != DeclKind::Variable
            || variable.scope != Program::FILE
            || !variable.flags.has(Flags::CONSTEXPR)
            || !variable.templates.is_empty()
            || self.program.node(variable.ty?) != TypeNode::Auto
            || function.live != Live::Always
            || !function.inits.is_empty()
            || !function.templates.is_empty()
            || function.flags.has(Flags::VARIADIC)
            || function.params.len() != args.len()
        {
            return None;
        }
        let StmtKind::Block(body) = self.program.stmt_kind(function.body?) else { return None };
        let first = self.program.list(body).next().filter(|_| body.len() == 1)?;
        let StmtKind::Return(Some(result)) = self.program.stmt_kind(first) else { return None };
        let ExprKind::Binary { left, right, .. } = self.program.expr_kind(result) else { return None };
        let params: Vec<DeclId> = self.program.list(function.params).collect();
        let items: Vec<ExprId> = self.program.list(args).collect();
        for (&arg, &param) in items.iter().zip(&params) {
            let ExprKind::Literal(Literal::Number(kind, Some(Constant::Int(_)))) = self.program.expr_kind(arg) else {
                return None;
            };
            if self.declared(param) != QTy::number(kind) {
                return None;
            }
        }
        for operand in [left, right] {
            if !matches!(self.program.expr_kind(operand), ExprKind::Literal(Literal::Number(..)))
                && !matches!(self.program.found(operand, &self.library), Found::Decl(id) if params.contains(&id))
            {
                return None;
            }
        }
        let mut run = Run { frames: vec![Frame::default()], steps: STEPS, depth: DEPTH };
        match self.invoke(&function, &items, None, None, &mut run).ok()? {
            Datum::Number(value, kind) => Some((value, kind)),
            _ => None,
        }
    }

    fn plain_text(&self, expr: ExprId) -> Option<Rc<str>> {
        let span = self.program.expr_span(expr);
        let text = self.program.tokens.source.get(span.start as usize..span.end as usize)?;
        let inner = text.strip_prefix('"')?.strip_suffix('"')?;
        (inner.is_ascii() && !inner.contains(['"', '\\'])).then(|| inner.into())
    }

    fn in_arguments<T>(&mut self, args: Option<ArgsId>, read: impl FnOnce(&mut Typer) -> T) -> T {
        self.within(Context { live: Live::Always, arguments: args, ..Context::default() }, read)
    }

    fn resolve_in(&mut self, ty: crate::model::syntax::TypeNodeId, run: &Run) -> QTy {
        let args = run.frames.last().and_then(|frame| frame.args);
        self.in_arguments(args, |typer| typer.resolve(ty))
    }

    fn is_sequence(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Array(..)) || self.is_of(ty, "std::array")
    }

    fn compute_name(&mut self, expr: ExprId, run: &mut Run) -> Outcome<Datum> {
        let ExprKind::Name { path, scope } = self.program.expr_kind(expr) else { return Err(Stop::Unknown) };
        let args = known(run.frames.last())?.args;
        let is_plain = self.program.path(path).iter().all(|part| part.args.is_none());
        if !is_plain {
            return known(self.in_arguments(args, |typer| typer.known_condition(expr))).map(number);
        }
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return Err(Stop::Unknown) };
        if let Some(place) = self.local_place(id, run) {
            return self.read(&place, run);
        }
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Variable | DeclKind::Field if decl.flags.has(Flags::CONSTEXPR) => {
                let generic = self.program.scope_of(decl.scope).owner.is_some_and(|owner| {
                    let owner = self.program.decl(owner);
                    owner.kind == DeclKind::Class && !owner.templates.is_empty()
                });
                if !decl.templates.is_empty() || decl.live == Live::Discarded {
                    return Err(Stop::Unknown);
                }
                let args = args.filter(|_| self.is_of_this_instance(&decl, path, scope));
                let ty = self.declared(id);
                let ty = if self.types.is_generic(ty) {
                    let args = self.types.args(known(args)?).clone();
                    self.types.substitute(ty, &args)
                } else {
                    ty
                };
                let args = args.filter(|_| generic || decl.live == Live::WhenInstantiated);
                run.frames.push(Frame { args, ..Frame::default() });
                let value = self.initial(ty, decl.init, run);
                run.frames.pop();
                value
            }
            DeclKind::Variable | DeclKind::Field | DeclKind::Enumerator | DeclKind::ValueParameter => {
                known(self.in_arguments(args, |typer| typer.number_of_name(expr))).map(number)
            }
            _ => Err(Stop::Unknown),
        }
    }

    fn local_place(&self, id: DeclId, run: &Run) -> Option<Place> {
        let frame = run.frames.len() - 1;
        let own = run.frames.last()?;
        if own.locals.iter().any(|&(decl, _)| decl == id) {
            return Some(Place { frame, decl: Some(id), path: Vec::new() });
        }
        let Datum::List(ty, _) = own.object.as_ref()? else { return None };
        let decl = self.program.decl(id);
        if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
            return None;
        }
        let at = self.field_index(*ty, decl.name)?;
        Some(Place { frame, decl: None, path: vec![at] })
    }

    fn field_index(&self, ty: QTy, name: Symbol) -> Option<usize> {
        self.plain_fields(ty)?.iter().position(|&field| self.program.decl(field).name == name)
    }

    fn plain_fields(&self, ty: QTy) -> Option<Vec<DeclId>> {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return None };
        let decl = self.program.decl(class);
        let hidden = [Flags::INCOMPLETE, Flags::FORWARD, Flags::UNION, Flags::ANONYMOUS, Flags::SPECIALIZED];
        if hidden.into_iter().any(|flag| decl.flags.has(flag))
            || !self.program.bases_of(class).is_empty()
            || self.program.is_specialised(class)
        {
            return None;
        }
        let scope = self.program.scope_of(decl.inner?);
        let is_odd = |id: DeclId| {
            let decl = self.program.decl(id);
            matches!(decl.kind, DeclKind::Unsure | DeclKind::Using) || decl.flags.has(Flags::VIRTUAL)
        };
        if scope.unsure || scope.decls().any(is_odd) {
            return None;
        }
        let is_field = |&id: &DeclId| {
            let decl = self.program.decl(id);
            decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC)
        };
        Some(scope.decls().filter(is_field).collect())
    }

    fn place(&mut self, expr: ExprId, run: &mut Run) -> Outcome<Place> {
        self.step(run)?;
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return Err(Stop::Unknown) };
                known(self.local_place(id, run))
            }
            ExprKind::Index { base, args } if args.len() == 1 => {
                let at = known(self.program.list(args).next())?;
                let mut place = self.place(base, run)?;
                let at = whole(&self.compute(at, run)?)?;
                let Datum::List(ty, items) = Self::stored(&place, run)? else { return Err(Stop::Unknown) };
                let (ty, count) = (*ty, items.len());
                if !self.is_sequence(ty) {
                    return Err(Stop::Unknown);
                }
                place.path.push(index(at, count)?);
                Ok(place)
            }
            ExprKind::Member { base, path, arrow: false } => {
                let &[name] = self.program.path(path) else { return Err(Stop::Unknown) };
                let mut place = self.place(base, run)?;
                let Datum::List(ty, _) = Self::stored(&place, run)? else { return Err(Stop::Unknown) };
                let at = known(self.field_index(*ty, name.name))?;
                place.path.push(at);
                Ok(place)
            }
            _ => Err(Stop::Unknown),
        }
    }

    fn stored<'r>(place: &Place, run: &'r mut Run) -> Outcome<&'r mut Datum> {
        let mut place = place.clone();
        for _ in 0..CALLS {
            let frame = known(run.frames.get(place.frame))?;
            let own = place.decl.and_then(|id| frame.locals.iter().find(|&&(decl, _)| decl == id));
            let Some((_, Slot::Alias(to))) = own else { break };
            place = Place { path: to.path.iter().chain(&place.path).copied().collect(), ..to.clone() };
        }
        let frame = known(run.frames.get_mut(place.frame))?;
        let root = match place.decl {
            None => known(frame.object.as_mut())?,
            Some(id) => match known(frame.locals.iter_mut().find(|&&mut (decl, _)| decl == id))? {
                (_, Slot::Own(datum)) => datum,
                _ => return Err(Stop::Unknown),
            },
        };
        part(root, &place.path)
    }

    fn read(&self, place: &Place, run: &mut Run) -> Outcome<Datum> {
        initialized(Self::stored(place, run)?.clone())
    }

    fn converted(&mut self, value: Datum, to: QTy) -> Outcome<Datum> {
        let (to, _) = self.types.referred(to);
        match (self.types.kind(to.id), value) {
            (_, Datum::Nothing | Datum::Unset(_)) => Err(Stop::Unknown),
            (TyKind::Number(kind), Datum::Number(value, _)) => Ok(Datum::Number(known(fit(value, kind))?, kind)),
            (TyKind::Enum(Owner::Script(owner)), Datum::Number(value, _)) => {
                let base = match self.program.decl(owner).ty {
                    Some(base) => {
                        let base = self.resolve(base);
                        let TyKind::Number(kind) = self.types.kind(base.id) else { return Err(Stop::Unknown) };
                        kind
                    }
                    None => Number::Int32,
                };
                Ok(Datum::Number(known(fit(value, base))?, base))
            }
            (TyKind::Pointer(of), Datum::Text(text, at)) if of.id == QTy::number(Number::Char).id => {
                Ok(Datum::Text(text, at))
            }
            (TyKind::Class(Owner::Library(k), _), Datum::Text(text, at))
                if self.library.type_name(k) == "std::string_view" =>
            {
                Ok(Datum::Text(text, at))
            }
            (_, Datum::List(ty, items)) if ty.id == to.id => Ok(Datum::List(ty, items)),
            _ => Err(Stop::Unknown),
        }
    }

    fn initial(&mut self, ty: QTy, init: Init, run: &mut Run) -> Outcome<Datum> {
        match init {
            Init::Value(value) | Init::Braces(value) => self.filled(ty, value, run),
            Init::Paren(args) => self.built(ty, args, false, run),
            Init::None => self.empty(ty, run),
        }
    }

    fn empty(&mut self, ty: QTy, run: &mut Run) -> Outcome<Datum> {
        match self.types.kind(ty.id) {
            TyKind::Number(kind) => Ok(Datum::Unset(kind)),
            TyKind::Array(element, Some(count)) if count as usize <= LONGEST => match self.types.kind(element.id) {
                TyKind::Number(kind) => Ok(Datum::List(ty.without_const(), vec![Datum::Unset(kind); count as usize])),
                _ => Err(Stop::Unknown),
            },
            _ if self.has_own_constructor(ty) => self.built(ty, List::default(), false, run),
            _ => {
                let fields = known(self.plain_fields(ty))?;
                let mut items = Vec::with_capacity(fields.len());
                for field in fields {
                    items.push(self.field_default(ty, field, run)?);
                }
                Ok(Datum::List(ty.without_const(), items))
            }
        }
    }

    fn field_default(&mut self, class: QTy, field: DeclId, run: &mut Run) -> Outcome<Datum> {
        self.step(run)?;
        run.depth = known(run.depth.checked_sub(1))?;
        let TyKind::Class(_, args) = self.types.kind(class.id) else { return Err(Stop::Unknown) };
        let ty = self.declared(field);
        let list = self.types.args(args).clone();
        let ty = self.types.substitute(ty, &list);
        run.frames.push(Frame { args: (!list.is_empty()).then_some(args), ..Frame::default() });
        let value = self.initial(ty, self.program.decl(field).init, run);
        run.frames.pop();
        run.depth += 1;
        value
    }

    fn filled(&mut self, ty: QTy, value: ExprId, run: &mut Run) -> Outcome<Datum> {
        self.step(run)?;
        let ExprKind::Braces { items, designated } = self.program.expr_kind(value) else {
            let value = self.compute(value, run)?;
            return if self.is_open(ty) { Ok(value) } else { self.converted(value, ty) };
        };
        let items: Vec<ExprId> = self.program.list(items).collect();
        if designated || items.iter().any(|&item| matches!(self.program.expr_kind(item), ExprKind::Expand(_))) {
            return Err(Stop::Unknown);
        }
        let (element, count) = match self.types.kind(ty.id) {
            TyKind::Number(kind) => {
                return match items[..] {
                    [] => Ok(Datum::Number(known(fit(Constant::Int(0), kind))?, kind)),
                    [one] => {
                        let value = self.compute(one, run)?;
                        self.converted(value, ty)
                    }
                    _ => Err(Stop::Unknown),
                }
            }
            TyKind::Array(element, count) => (element, count.map_or(items.len(), |count| count as usize)),
            TyKind::Class(Owner::Library(k), args) if self.library.type_name(k) == "std::array" => {
                let args = self.types.args(args).clone();
                let &[element, count] = &args[..] else { return Err(Stop::Unknown) };
                let TyKind::Constant(count) = self.types.kind(count.id) else { return Err(Stop::Unknown) };
                (element, known(usize::try_from(count).ok())?)
            }
            _ => return self.filled_object(ty, &items, run),
        };
        let is_nested = matches!(items[..], [one] if matches!(self.program.expr_kind(one), ExprKind::Braces { .. }))
            && !matches!(self.types.kind(element.id), TyKind::Array(..) | TyKind::Class(..));
        if count > LONGEST || items.len() > count || is_nested {
            return Err(Stop::Unknown);
        }
        let mut out = Vec::with_capacity(count);
        for item in items {
            out.push(self.filled(element, item, run)?);
        }
        if out.len() < count {
            let rest = match self.types.kind(element.id) {
                TyKind::Number(kind) => Datum::Number(known(fit(Constant::Int(0), kind))?, kind),
                _ => return Err(Stop::Unknown),
            };
            out.resize(count, rest);
        }
        let ty = self.types.id(TyKind::Array(element, Some(count as u64))).plain();
        Ok(Datum::List(ty, out))
    }

    fn filled_object(&mut self, ty: QTy, items: &[ExprId], run: &mut Run) -> Outcome<Datum> {
        if self.has_own_constructor(ty) {
            return self.constructed_by(ty, items, run);
        }
        if let [one] = items {
            if !matches!(self.program.expr_kind(*one), ExprKind::Braces { .. } | ExprKind::Literal(_)) {
                if let Datum::List(own, fields) = self.compute(*one, run)? {
                    return if own.id == ty.id { Ok(Datum::List(own, fields)) } else { Err(Stop::Unknown) };
                }
            }
        }
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return Err(Stop::Unknown) };
        let args = self.types.args(args).clone();
        let fields = known(self.plain_fields(ty))?;
        if items.len() > fields.len() {
            return Err(Stop::Unknown);
        }
        let mut out = Vec::with_capacity(fields.len());
        for (k, field) in fields.into_iter().enumerate() {
            let of = self.declared(field);
            let of = self.types.substitute(of, &args);
            if matches!(self.types.kind(of.id), TyKind::Reference(..)) {
                return Err(Stop::Unknown);
            }
            out.push(match items.get(k) {
                Some(&item) => self.filled(of, item, run)?,
                None => match (self.field_default(ty, field, run)?, self.types.kind(of.id)) {
                    (Datum::Unset(_), TyKind::Number(kind)) => Datum::Number(known(fit(Constant::Int(0), kind))?, kind),
                    (value, _) => value,
                },
            });
        }
        Ok(Datum::List(ty.without_const(), out))
    }

    fn own_constructors(&self, ty: QTy) -> Vec<DeclId> {
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return Vec::new() };
        let Some(inner) = self.program.decl(class).inner else { return Vec::new() };
        let is_one = |&id: &DeclId| self.program.decl(id).kind == DeclKind::Constructor;
        self.program.scope_of(inner).decls().filter(is_one).collect()
    }

    fn has_own_constructor(&self, ty: QTy) -> bool {
        !self.own_constructors(ty).is_empty()
    }

    fn built(&mut self, ty: QTy, args: List, braces: bool, run: &mut Run) -> Outcome<Datum> {
        let items: Vec<ExprId> = self.program.list(args).collect();
        match (self.types.kind(ty.id), &items[..]) {
            (TyKind::Number(_) | TyKind::Enum(_), &[one]) => {
                let value = self.compute(one, run)?;
                self.converted(value, ty)
            }
            (TyKind::Number(kind), []) => Ok(Datum::Number(known(fit(Constant::Int(0), kind))?, kind)),
            (TyKind::Class(Owner::Script(_), _), _) if self.has_own_constructor(ty) => {
                self.constructed_by(ty, &items, run)
            }
            (TyKind::Class(Owner::Script(_), _), _) if braces || items.is_empty() => {
                self.filled_object(ty, &items, run)
            }
            _ => Err(Stop::Unknown),
        }
    }

    fn constructed_by(&mut self, ty: QTy, items: &[ExprId], run: &mut Run) -> Outcome<Datum> {
        let fields = known(self.plain_fields(ty))?;
        let fits = |&id: &DeclId| {
            let decl = self.program.decl(id);
            let params: Vec<DeclId> = self.program.list(decl.params).collect();
            let least = params.iter().take_while(|&&param| self.program.decl(param).init == Init::None).count();
            (least..=params.len()).contains(&items.len())
        };
        let list: Vec<DeclId> = self.own_constructors(ty).into_iter().filter(fits).collect();
        let &[id] = &list[..] else { return Err(Stop::Unknown) };
        let decl = *self.program.decl(id);
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return Err(Stop::Unknown) };
        if !decl.flags.has(Flags::CONSTEXPR) || !decl.templates.is_empty() || decl.flags.has(Flags::DEFAULTED) {
            return Err(Stop::Unknown);
        }
        let mut frame = Frame { args: Some(args), ..Frame::default() };
        self.pass(&decl, items, &mut frame, run)?;
        if run.frames.len() >= CALLS {
            return Err(Stop::Unknown);
        }
        run.frames.push(frame);
        let made = self.made_object(ty, &decl, &fields, run);
        let frame = run.frames.pop();
        made?;
        known(frame.and_then(|frame| frame.object))
    }

    fn made_object(&mut self, ty: QTy, decl: &Decl, fields: &[DeclId], run: &mut Run) -> Outcome<()> {
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return Err(Stop::Unknown) };
        let args = self.types.args(args).clone();
        let inits: Vec<ExprId> = self.program.list(decl.inits).collect();
        let (mut later, mut given) = (vec![true; fields.len()], Vec::with_capacity(inits.len()));
        for init in inits {
            let ExprKind::MemberInit { path, args, braces } = self.program.expr_kind(init) else {
                return Err(Stop::Unknown);
            };
            let name = known(self.program.path(path).last())?.name;
            let at = known(fields.iter().position(|&field| self.program.decl(field).name == name))?;
            later[at] = false;
            given.push((at, args, braces));
        }
        // The compiler follows the written order: `b(v), a(b + 1)` reads the new `b`.
        known(run.frames.last_mut())?.object =
            Some(Datum::List(ty.without_const(), vec![Datum::Nothing; fields.len()]));
        for (at, list, braces) in given {
            let of = self.declared(fields[at]);
            let of = self.types.substitute(of, &args);
            if matches!(self.types.kind(of.id), TyKind::Reference(..)) {
                return Err(Stop::Unknown);
            }
            let value = self.built(of, list, braces, run)?;
            Self::set_field(run, at, value)?;
        }
        for at in (0..fields.len()).filter(|&at| later[at]) {
            let value = self.field_default(ty, fields[at], run)?;
            Self::set_field(run, at, value)?;
        }
        match decl.body.map(|body| self.execute(body, run)) {
            Some(result) => match result? {
                Flow::Next | Flow::Return(Datum::Nothing) => Ok(()),
                _ => Err(Stop::Unknown),
            },
            None => Err(Stop::Unknown),
        }
    }

    fn set_field(run: &mut Run, at: usize, value: Datum) -> Outcome<()> {
        match known(run.frames.last_mut())?.object.as_mut() {
            Some(Datum::List(_, items)) => *known(items.get_mut(at))? = value,
            _ => return Err(Stop::Unknown),
        }
        Ok(())
    }

    fn compute_call(&mut self, callee: ExprId, args: List, run: &mut Run) -> Outcome<Datum> {
        let items: Vec<ExprId> = self.program.list(args).collect();
        if items.iter().any(|&item| matches!(self.program.expr_kind(item), ExprKind::Expand(_))) {
            return Err(Stop::Unknown);
        }
        if let Some(limit) = self.limit(callee, items.len(), run) {
            return Ok(number(limit));
        }
        let (list, object, path) = match self.program.expr_kind(callee) {
            ExprKind::Name { path, scope } => match self.program.found(callee, &self.library) {
                Found::Functions(list) => {
                    let object = known(run.frames.last())?.object.clone();
                    let around = self.program.scope_of(self.program.decl(list[0]).scope);
                    let of_class = around.kind == ScopeKind::Class;
                    let args = known(run.frames.last())?.args;
                    let class = around.owner.filter(|_| of_class);
                    let parts = self.program.path(path).to_vec();
                    if let Some(class) = class.filter(|&class| !self.program.decl(class).templates.is_empty()) {
                        let args = match parts[..] {
                            [_] if self.is_of_this_instance(self.program.decl(list[0]), path, scope) => args,
                            [.., owner, _] if owner.args.is_some() => {
                                if self.program.is_specialised(class) {
                                    return Err(Stop::Unknown);
                                }
                                let ty = self.in_arguments(args, |typer| {
                                    let ty = typer.script_class(class, owner.args, scope, 0);
                                    typer.for_instance(ty)
                                });
                                match self.types.kind(ty.id) {
                                    TyKind::Class(_, args) if !self.is_open(ty) => Some(args),
                                    _ => return Err(Stop::Unknown),
                                }
                            }
                            _ => return Err(Stop::Unknown),
                        };
                        return self.called_method(&list, &items, object, args, run);
                    }
                    (list, object.filter(|_| of_class), Some(path))
                }
                Found::Library(LibraryName::Function(k)) => {
                    return self.compute_library_call(self.library.function_name(k), &items, run);
                }
                _ => return Err(Stop::Unknown),
            },
            ExprKind::Member { base, path, arrow: false } => {
                let &[name] = self.program.path(path) else { return Err(Stop::Unknown) };
                let object = self.compute(base, run)?;
                let ty = match &object {
                    Datum::Text(text, at) if items.is_empty() => {
                        let is_view = self.program.tokens.names.text(name.name) == "size" && *at == 0;
                        let of = self.object_type(base, run);
                        let is_view = is_view && of.is_some_and(|ty| self.is_of(ty, "std::string_view"));
                        let count = Constant::Int(text.len() as i128);
                        return if is_view { Ok(Datum::Number(count, Number::Int64)) } else { Err(Stop::Unknown) };
                    }
                    Datum::List(ty, list) if self.is_sequence(*ty) => {
                        let is_size = items.is_empty() && self.program.tokens.names.text(name.name) == "size";
                        let count = Datum::Number(Constant::Int(list.len() as i128), Number::Uint64);
                        return if is_size { Ok(count) } else { Err(Stop::Unknown) };
                    }
                    Datum::List(ty, _) => *ty,
                    _ => return Err(Stop::Unknown),
                };
                let TyKind::Class(Owner::Script(class), args) = self.types.kind(ty.id) else {
                    return Err(Stop::Unknown);
                };
                let inner = known(self.program.decl(class).inner)?;
                let list: Vec<DeclId> = self.program.scope_of(inner).named(name.name).collect();
                return self.called_method(&list, &items, Some(object), Some(args), run);
            }
            _ => return Err(Stop::Unknown),
        };
        let id = known(self.constant_function(&list, callee, args))?;
        let decl = *self.program.decl(id);
        if decl.templates.is_empty() {
            return self.invoke(&decl, &items, object, None, run);
        }
        let explicit = path.and_then(|path| self.program.path(path).last().and_then(|part| part.args));
        let explicit: Vec<QTy> = explicit.map_or_else(Vec::new, |list| {
            let nodes: Vec<_> = self.program.list(list).collect();
            nodes.into_iter().map(|node| self.resolve_in(node, run)).collect()
        });
        let mut values = Vec::with_capacity(items.len());
        for &item in &items {
            let ty = match self.compute(item, run)? {
                Datum::Number(_, kind) if !self.is_enum_value(item, run) => QTy::number(kind),
                Datum::List(ty, _) => ty,
                _ => return Err(Stop::Unknown),
            };
            values.push(Value { place: super::Place::Temporary, ..Value::temporary(ty, Shape::Computed) });
        }
        if known(run.frames.last())?.has_other_numbers {
            return Err(Stop::Unknown);
        }
        let set = self.candidates(&[id], &[]);
        let one = *known(set.list.first())?;
        if decl.constraint.is_some() || one.first > 0 || explicit.iter().any(|&ty| self.is_open(ty)) {
            return Err(Stop::Unknown);
        }
        let args = known(self.deduced_arguments(&one, &explicit, &values).yes())?;
        if args.iter().any(|&ty| self.is_open(ty)) {
            return Err(Stop::Unknown);
        }
        let args = self.types.arguments(&args);
        self.invoke(&decl, &items, None, Some(args), run)
    }

    fn limit(&mut self, callee: ExprId, count: usize, run: &Run) -> Option<Typed> {
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let &[space, limits, name] = self.program.path(path) else { return None };
        let text = |name| self.program.tokens.names.text(name);
        if space.name != Symbol::STD || text(limits.name) != "numeric_limits" || count > 0 {
            return None;
        }
        let wants_least = match text(name.name) {
            "max" => false,
            "min" | "lowest" => true,
            _ => return None,
        };
        let node = self.program.list(limits.args.filter(|args| args.len() == 1)?).next()?;
        let ty = self.resolve_in(node, run);
        let kind = self.number_of(ty)?;
        let (least, most) = super::constant::whole_range(kind)?;
        Some((Constant::Int(if wants_least { least } else { most }), kind))
    }

    /// The interpreter keeps enumerators as numbers, but a template takes their enum.
    fn is_enum_value(&mut self, expr: ExprId, run: &Run) -> bool {
        self.object_type(expr, run).is_none_or(|ty| matches!(self.types.kind(ty.id), TyKind::Enum(_)))
    }

    fn object_type(&mut self, expr: ExprId, run: &Run) -> Option<QTy> {
        match self.program.expr_kind(expr) {
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                let ty = self.declared(id);
                let args = run.frames.last()?.args;
                let ty = self.in_arguments(args, |typer| typer.for_instance(ty));
                (!self.is_open(ty)).then(|| self.types.referred(ty).0)
            }
            ExprKind::Literal(Literal::Number(kind, _)) => Some(QTy::number(kind)),
            ExprKind::Unary { op: Op::Minus | Op::Plus | Op::Not, .. } | ExprKind::Binary { .. } => {
                self.number_kind(expr, run, 0).map(QTy::number)
            }
            _ => None,
        }
    }

    fn called_method(
        &mut self,
        list: &[DeclId],
        items: &[ExprId],
        object: Option<Datum>,
        args: Option<ArgsId>,
        run: &mut Run,
    ) -> Outcome<Datum> {
        let id = known(self.only_function(list, items.len()))?;
        let decl = *self.program.decl(id);
        let is_static = decl.flags.has(Flags::STATIC);
        if !decl.templates.is_empty()
            || decl.constraint.is_some()
            || !is_static && (object.is_none() || !decl.flags.has(Flags::CONST))
        {
            return Err(Stop::Unknown);
        }
        self.invoke(&decl, items, object.filter(|_| !is_static), args, run)
    }

    fn constant_function(&mut self, list: &[DeclId], callee: ExprId, args: List) -> Option<DeclId> {
        if let Some(id) = self.only_function(list, args.len()) {
            return Some(id);
        }
        if list.len() < 2 || list.len() > super::overload::MOST || args.is_empty() {
            return None;
        }
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        let [part] = self.program.path(path) else { return None };
        if part.args.is_some() || self.program.scope_of(Program::FILE).named(part.name).count() != list.len() {
            return None;
        }
        let mut given = Vec::with_capacity(args.len());
        for arg in self.program.list(args) {
            let ExprKind::Literal(Literal::Number(kind, Some(_))) = self.program.expr_kind(arg) else { return None };
            given.push(QTy::number(kind));
        }
        let mut exact = None;
        for &id in list {
            let decl = self.program.decl(id);
            if decl.scope != Program::FILE
                || decl.at >= self.start(callee)
                || !decl.templates.is_empty()
                || decl.constraint.is_some()
                || self.only_function(&[id], args.len()).is_none()
            {
                return None;
            }
            let signature = self.signature(id).yes()?;
            let params = &self.types.signature(signature).params;
            if params.iter().any(|ty| !matches!(self.types.kind(ty.id), TyKind::Number(_))) {
                return None;
            }
            if params.starts_with(&given) && exact.replace(id).is_some() {
                return None;
            }
        }
        exact
    }

    fn only_function(&self, list: &[DeclId], count: usize) -> Option<DeclId> {
        let fits = |&id: &DeclId| {
            let decl = self.program.decl(id);
            let params: Vec<DeclId> = self.program.list(decl.params).collect();
            let least = params.iter().take_while(|&&param| self.program.decl(param).init == Init::None).count();
            (least..=params.len()).contains(&count) || decl.flags.has(Flags::VARIADIC)
        };
        let list: Vec<DeclId> = list.iter().copied().filter(fits).collect();
        let &[id] = &list[..] else { return None };
        let decl = self.program.decl(id);
        let is_pack = |id| self.program.decl(id).flags.has(Flags::PACK);
        let packed = self.program.list(decl.params).any(is_pack) || self.program.list(decl.templates).any(is_pack);
        let odd = [Flags::VARIADIC, Flags::VIRTUAL, Flags::SPECIALIZED, Flags::DELETED];
        let is_plain = decl.kind == DeclKind::Function && decl.flags.has(Flags::CONSTEXPR) && !packed;
        (is_plain && !odd.into_iter().any(|flag| decl.flags.has(flag)) && decl.body.is_some()).then_some(id)
    }

    fn pass(&mut self, decl: &Decl, items: &[ExprId], frame: &mut Frame, run: &mut Run) -> Outcome<()> {
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        for (k, &param) in params.iter().enumerate() {
            let node = known(self.program.decl(param).ty)?;
            let ty = if self.has_auto(node) {
                QTy::UNKNOWN
            } else {
                self.in_arguments(frame.args, |typer| typer.resolve(node))
            };
            let binding = match self.program.node(node) {
                TypeNode::Reference(of, binding) => Some((of, binding)),
                _ => None,
            };
            let is_changed = binding.is_some_and(|(of, binding)| {
                binding == Binding::Lvalue && !matches!(self.program.node(of), TypeNode::Const(_))
            });
            let slot = match items.get(k) {
                Some(&item) if is_changed => {
                    let place = self.place(item, run)?;
                    let same = match (self.types.kind(self.types.referred(ty).0.id), Self::stored(&place, run)?) {
                        (TyKind::Number(kind), Datum::Number(_, own)) => kind == *own,
                        (_, Datum::List(own, _)) => own.id == self.types.referred(ty).0.id,
                        _ => false,
                    };
                    if !same {
                        return Err(Stop::Unknown);
                    }
                    Slot::Alias(place)
                }
                Some(&item) if binding.is_some() => {
                    let (value, is_other) = self.bound(ty, item, run)?;
                    frame.has_other_numbers |= is_other;
                    Slot::Own(value)
                }
                Some(&item) => Slot::Own(self.filled(ty, item, run)?),
                None => {
                    let init = self.program.decl(param).init;
                    let Init::Value(value) = init else { return Err(Stop::Unknown) };
                    run.frames.push(Frame { args: frame.args, ..Frame::default() });
                    let value = match binding {
                        Some(_) => self.bound(ty, value, run),
                        None => self.filled(ty, value, run).map(|value| (value, false)),
                    };
                    run.frames.pop();
                    let (value, is_other) = value?;
                    frame.has_other_numbers |= is_other;
                    Slot::Own(value)
                }
            };
            frame.locals.push((param, slot));
        }
        Ok(())
    }

    /// A `const int16&` keeps the 70000 and the type of the argument: `v - 2` is -1 for a `const uint32& v` of `1`.
    fn bound(&mut self, ty: QTy, value: ExprId, run: &mut Run) -> Outcome<(Datum, bool)> {
        if matches!(self.program.expr_kind(value), ExprKind::Braces { .. }) || self.is_open(ty) {
            return Ok((self.filled(ty, value, run)?, false));
        }
        let given = self.compute(value, run)?;
        let is_other = self.is_other_number(&given, ty)?;
        Ok((given, is_other))
    }

    fn is_other_number(&mut self, given: &Datum, ty: QTy) -> Outcome<bool> {
        let wanted = self.converted(given.clone(), ty)?;
        Ok(matches!((given, wanted), (Datum::Number(_, own), Datum::Number(_, kind)) if *own != kind))
    }

    fn invoke(
        &mut self,
        decl: &Decl,
        items: &[ExprId],
        object: Option<Datum>,
        args: Option<ArgsId>,
        run: &mut Run,
    ) -> Outcome<Datum> {
        let mut frame = Frame { object, args, ..Frame::default() };
        self.pass(decl, items, &mut frame, run)?;
        let (Some(body), Some(node)) = (decl.body, decl.ty) else { return Err(Stop::Unknown) };
        if run.frames.len() >= CALLS {
            return Err(Stop::Unknown);
        }
        let depth = std::mem::replace(&mut run.depth, DEPTH);
        run.frames.push(frame);
        let flow = self.execute(body, run);
        run.frames.pop();
        run.depth = depth;
        let value = match flow? {
            Flow::Return(value) => value,
            Flow::Next => Datum::Nothing,
            _ => return Err(Stop::Unknown),
        };
        if self.has_auto(node) {
            return Ok(value);
        }
        let result = self.in_arguments(args, |typer| typer.resolve(node));
        if self.types.kind(result.id) == TyKind::Void {
            return Ok(Datum::Nothing);
        }
        self.converted(value, result)
    }

    fn compute_library_call(&mut self, name: &str, items: &[ExprId], run: &mut Run) -> Outcome<Datum> {
        let mut values = Vec::with_capacity(items.len());
        for &item in items {
            match self.compute(item, run)? {
                Datum::Number(value, kind) => values.push((value, kind)),
                _ => return Err(Stop::Unknown),
            }
        }
        let same = values.windows(2).all(|pair| pair[0].1 == pair[1].1);
        let is_less = |a: Typed, b: Typed| arithmetic(Op::Less, a, b).map(|(value, _)| is_true(value));
        match (name, &values[..]) {
            ("std::max", &[a, b]) if same => Ok(number(if is_less(a, b)? { b } else { a })),
            ("std::min", &[a, b]) if same => Ok(number(if is_less(b, a)? { b } else { a })),
            ("std::clamp", &[value, low, high]) if same => Ok(number(if is_less(value, low)? {
                low
            } else if is_less(high, value)? {
                high
            } else {
                value
            })),
            _ => Err(Stop::Unknown),
        }
    }

    fn execute(&mut self, stmt: StmtId, run: &mut Run) -> Outcome<Flow> {
        self.step(run)?;
        run.depth = known(run.depth.checked_sub(1))?;
        let result = self.execute_kind(stmt, run);
        run.depth += 1;
        result
    }

    fn execute_kind(&mut self, stmt: StmtId, run: &mut Run) -> Outcome<Flow> {
        match self.program.stmt_kind(stmt) {
            StmtKind::Local(locals) => {
                for id in self.program.list::<DeclId>(locals).collect::<Vec<_>>() {
                    self.execute_local(id, run)?;
                }
                Ok(Flow::Next)
            }
            StmtKind::Expr(expr) => {
                self.compute(expr, run)?;
                Ok(Flow::Next)
            }
            StmtKind::Return(None) => Ok(Flow::Return(Datum::Nothing)),
            StmtKind::Return(Some(value)) => match self.program.expr_kind(value) {
                ExprKind::Braces { .. } => {
                    let args = known(run.frames.last())?.args;
                    let owner = self.function_around(stmt);
                    let node = known(owner.and_then(|id| self.program.decl(id).ty))?;
                    let ty = self.in_arguments(args, |typer| typer.resolve(node));
                    Ok(Flow::Return(self.filled(ty, value, run)?))
                }
                _ => Ok(Flow::Return(self.compute(value, run)?)),
            },
            StmtKind::Block(list) => {
                for stmt in self.program.list::<StmtId>(list).collect::<Vec<_>>() {
                    match self.execute(stmt, run)? {
                        Flow::Next => {}
                        other => return Ok(other),
                    }
                }
                Ok(Flow::Next)
            }
            StmtKind::If { first, test, yes, no, .. } => {
                if let Some(first) = first {
                    self.execute(first, run)?;
                }
                if truth(&self.compute(known(test)?, run)?)? {
                    self.execute(yes, run)
                } else {
                    no.map_or(Ok(Flow::Next), |no| self.execute(no, run))
                }
            }
            StmtKind::While { first: None, test: Some(test), body } => self.repeat(Some(test), None, body, true, run),
            StmtKind::Do { body, test } => self.repeat(Some(test), None, body, false, run),
            StmtKind::For { first, test, step, body } => {
                if let Some(first) = first {
                    self.execute(first, run)?;
                }
                self.repeat(test, step, body, true, run)
            }
            StmtKind::Each { locals, bindings: false, range, body } => self.each_element(locals, range, body, run),
            StmtKind::Switch { first: None, test: Some(test), body } => self.execute_switch(test, body, run),
            StmtKind::Case(_) | StmtKind::Assert(_) => Ok(Flow::Next),
            StmtKind::Throw(Some(_)) => Err(Stop::Fault(Fault::Thrown)),
            StmtKind::Quiet => {
                let tokens = &self.program.tokens;
                let first = tokens.at_offset(self.program.stmts[stmt.0 as usize].1.start);
                match tokens.name(first) {
                    Some(Symbol::BREAK) => Ok(Flow::Break),
                    Some(Symbol::CONTINUE) => Ok(Flow::Continue),
                    None if tokens.is(first, Op::Semicolon) => Ok(Flow::Next),
                    _ => Err(Stop::Unknown),
                }
            }
            _ => Err(Stop::Unknown),
        }
    }

    fn function_around(&self, stmt: StmtId) -> Option<DeclId> {
        let at = self.program.stmts[stmt.0 as usize].1.start;
        let holds = |decl: &Decl| {
            let span = decl.body.map(|body| self.program.stmts[body.0 as usize].1);
            span.is_some_and(|span| span.start <= at && at < span.end)
        };
        let place = self.program.decls.iter().enumerate().filter(|(_, decl)| holds(decl));
        place.max_by_key(|(_, decl)| decl.at).map(|(k, _)| DeclId(k as u32))
    }

    fn execute_local(&mut self, id: DeclId, run: &mut Run) -> Outcome<()> {
        let decl = *self.program.decl(id);
        let node = known(decl.ty)?;
        if decl.flags.has(Flags::STATIC) || matches!(self.program.node(node), TypeNode::Reference(..)) {
            return Err(Stop::Unknown);
        }
        let value = if self.has_auto(node) {
            let Init::Value(value) = decl.init else { return Err(Stop::Unknown) };
            self.compute(value, run)?
        } else {
            let ty = self.resolve_in(node, run);
            if self.is_open(ty) {
                return Err(Stop::Unknown);
            }
            self.initial(ty, decl.init, run)?
        };
        let locals = &mut known(run.frames.last_mut())?.locals;
        locals.retain(|&(other, _)| other != id);
        locals.push((id, Slot::Own(value)));
        Ok(())
    }

    fn repeat(
        &mut self,
        test: Option<ExprId>,
        step: Option<ExprId>,
        body: StmtId,
        before: bool,
        run: &mut Run,
    ) -> Outcome<Flow> {
        let mut first = true;
        loop {
            self.step(run)?;
            if let Some(test) = test.filter(|_| before || !first) {
                if !truth(&self.compute(test, run)?)? {
                    return Ok(Flow::Next);
                }
            }
            first = false;
            match self.execute(body, run)? {
                Flow::Break => return Ok(Flow::Next),
                Flow::Return(value) => return Ok(Flow::Return(value)),
                Flow::Next | Flow::Continue => {}
            }
            if let Some(step) = step {
                self.compute(step, run)?;
            }
        }
    }

    fn each_element(&mut self, locals: List, range: ExprId, body: StmtId, run: &mut Run) -> Outcome<Flow> {
        let local = known(self.program.list::<DeclId>(locals).next())?;
        let mut node = known(self.program.decl(local).ty)?;
        let is_bound = matches!(self.program.node(node), TypeNode::Reference(..));
        if let TypeNode::Reference(of, _) = self.program.node(node) {
            if !matches!(self.program.node(of), TypeNode::Const(_)) {
                return Err(Stop::Unknown);
            }
            node = of;
        }
        let ty = if self.has_auto(node) { QTy::UNKNOWN } else { self.resolve_in(node, run) };
        let Datum::List(of, items) = self.compute(range, run)? else { return Err(Stop::Unknown) };
        if !self.is_sequence(of) {
            return Err(Stop::Unknown);
        }
        if self.is_std_array(range) {
            return Err(Stop::Fault(Fault::Range));
        }
        for item in items {
            let item = initialized(item)?;
            let item = match ty.is_unknown() {
                true => item,
                false if is_bound => {
                    let is_other = self.is_other_number(&item, ty)?;
                    known(run.frames.last_mut())?.has_other_numbers |= is_other;
                    item
                }
                false => self.converted(item, ty)?,
            };
            let own = &mut known(run.frames.last_mut())?.locals;
            own.retain(|&(other, _)| other != local);
            own.push((local, Slot::Own(item)));
            match self.execute(body, run)? {
                Flow::Break => break,
                Flow::Return(value) => return Ok(Flow::Return(value)),
                Flow::Next | Flow::Continue => {}
            }
        }
        Ok(Flow::Next)
    }

    fn is_std_array(&self, list: ExprId) -> bool {
        let Found::Decl(id) = self.program.found(list, &self.library) else { return false };
        let node = self.program.decl(id).ty.map(|node| self.program.node(node));
        matches!(node, Some(TypeNode::Named { path, .. })
            if matches!(self.program.path(path), [space, name]
                if space.name == Symbol::STD && self.program.tokens.names.text(name.name) == "array"))
    }

    fn execute_switch(&mut self, test: ExprId, body: StmtId, run: &mut Run) -> Outcome<Flow> {
        let value = whole(&self.compute(test, run)?)?;
        let StmtKind::Block(list) = self.program.stmt_kind(body) else { return Err(Stop::Unknown) };
        let all: Vec<StmtId> = self.program.list(list).collect();
        let (mut start, mut usual) = (None, None);
        for (k, &stmt) in all.iter().enumerate() {
            match self.program.stmt_kind(stmt) {
                StmtKind::Case(Some(label)) => {
                    if whole(&self.compute(label, run)?)? == value {
                        start = start.or(Some(k));
                    }
                }
                StmtKind::Case(None) => usual = Some(k),
                _ => {}
            }
        }
        let Some(start) = start.or(usual) else { return Ok(Flow::Next) };
        for &stmt in &all[start..] {
            match self.execute(stmt, run)? {
                Flow::Next => {}
                Flow::Break => return Ok(Flow::Next),
                other => return Ok(other),
            }
        }
        Ok(Flow::Next)
    }

    fn number_kind(&mut self, expr: ExprId, run: &Run, depth: u32) -> Option<Number> {
        if depth > DEPTH {
            return None;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Literal(Literal::Number(kind, _)) => Some(kind),
            ExprKind::Name { .. } => {
                let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
                if let Some((_, Slot::Own(Datum::Number(_, kind)))) =
                    run.frames.last()?.locals.iter().find(|&&(decl, _)| decl == id)
                {
                    return Some(*kind);
                }
                let ty = self.object_type(expr, run)?;
                self.number_of(ty)
            }
            ExprKind::Unary { op: Op::Not, .. } => Some(Number::Bool),
            ExprKind::Unary { op: Op::Plus | Op::Minus | Op::Tilde, value, .. } => {
                self.number_kind(value, run, depth + 1).map(super::convert::promoted_number)
            }
            ExprKind::Binary { op, left, right } => match op {
                Op::And | Op::Or | Op::Equal | Op::NotEqual | Op::Less | Op::Greater | Op::LessEqual => {
                    Some(Number::Bool)
                }
                Op::GreaterEqual => Some(Number::Bool),
                Op::ShiftLeft | Op::ShiftRight => {
                    self.number_kind(left, run, depth + 1).map(super::convert::promoted_number)
                }
                Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent | Op::Amp | Op::Pipe | Op::Caret => {
                    let left = self.number_kind(left, run, depth + 1)?;
                    Some(common_number(left, self.number_kind(right, run, depth + 1)?))
                }
                _ => None,
            },
            ExprKind::Conditional { yes, no, .. } => {
                let yes = self.number_kind(yes, run, depth + 1)?;
                let no = self.number_kind(no, run, depth + 1)?;
                Some(if yes == no { yes } else { common_number(yes, no) })
            }
            ExprKind::Cast { ty, .. } | ExprKind::Construct { ty, .. } => {
                let ty = self.resolve_in(ty, run);
                self.number_of(ty)
            }
            ExprKind::Call { callee, args } => {
                let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
                let id = self.constant_function(&list, callee, args)?;
                let decl = *self.program.decl(id);
                if !decl.templates.is_empty() || self.has_auto(decl.ty?) {
                    return None;
                }
                let ty = self.resolve_in(decl.ty?, run);
                self.number_of(ty)
            }
            _ => None,
        }
    }
}

fn initialized(datum: Datum) -> Outcome<Datum> {
    match datum {
        Datum::Nothing | Datum::Unset(_) => Err(Stop::Unknown),
        datum => Ok(datum),
    }
}

fn letter(text: &str, at: usize) -> Outcome<Datum> {
    match text.as_bytes().get(at) {
        Some(&byte) => Ok(Datum::Number(Constant::Int(byte.into()), Number::Char)),
        None if at == text.len() => Ok(Datum::Number(Constant::Int(0), Number::Char)),
        None => Err(Stop::Unknown),
    }
}

fn same_kind(old: &Datum, new: Datum) -> Outcome<Datum> {
    match (old, new) {
        (Datum::Number(_, kind) | Datum::Unset(kind), Datum::Number(value, _)) => {
            Ok(Datum::Number(known(fit(value, *kind))?, *kind))
        }
        (Datum::List(ty, _), Datum::List(own, items)) if ty.id == own.id => Ok(Datum::List(own, items)),
        (Datum::Text(..), new @ Datum::Text(..)) => Ok(new),
        _ => Err(Stop::Unknown),
    }
}

fn combined(op: Op, left: &Datum, right: &Datum) -> Outcome<Datum> {
    match (left, right) {
        (&Datum::Number(a, x), &Datum::Number(b, y)) => arithmetic(op, (a, x), (b, y)).map(number),
        (Datum::Text(text, at), Datum::Number(Constant::Int(by), _)) if op == Op::Plus => {
            let at = usize::try_from(*at as i128 + by).ok().filter(|&at| at <= text.len());
            Ok(Datum::Text(Rc::clone(text), known(at)?))
        }
        _ => Err(Stop::Unknown),
    }
}

fn stepped(op: Op, old: &Datum, by: &Datum) -> Outcome<Datum> {
    same_kind(old, combined(op, old, by)?)
}

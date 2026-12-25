use std::cmp::Ordering;

use super::convert::{common_number, promoted_number};
use super::{Context, Typer};
use crate::base::HashMap;
use crate::model::program::{DeclId, DeclKind, Flags, Found, Init, Live, ScopeId};
use crate::model::syntax::{Constant, ExprId, ExprKind, Literal, Path, TypeNodeId};
use crate::model::types::{Number, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const STEPS: u32 = 4096;
const DEPTH: u32 = 100;

type Typed = (Constant, Number);

struct Budget {
    steps: u32,
    depth: u32,
}

impl Typer {
    pub fn constant(&mut self, expr: ExprId) -> Option<Constant> {
        self.evaluate(expr, &mut Budget { steps: STEPS, depth: DEPTH }).map(|(value, _)| value)
    }

    fn evaluate(&mut self, expr: ExprId, budget: &mut Budget) -> Option<Typed> {
        budget.steps = budget.steps.checked_sub(1)?;
        budget.depth = budget.depth.checked_sub(1)?;
        let value = self.evaluate_kind(expr, budget);
        budget.depth += 1;
        value
    }

    fn evaluate_kind(&mut self, expr: ExprId, budget: &mut Budget) -> Option<Typed> {
        match self.program.expr_kind(expr) {
            ExprKind::Literal(Literal::Number(number, Some(value))) => Some((value, number)),
            ExprKind::Name { path, scope } => {
                let at = self.start(expr);
                self.named_constant(path, scope, at, budget)
            }
            ExprKind::Unary { op, value, postfix: false } => {
                let value = self.evaluate(value, budget)?;
                unary(op, value)
            }
            ExprKind::Binary { op: op @ (Op::And | Op::Or), left, right } => {
                let left = is_true(self.evaluate(left, budget)?.0);
                let result = if left == (op == Op::Or) { left } else { is_true(self.evaluate(right, budget)?.0) };
                Some((Constant::Int(result.into()), Number::Bool))
            }
            ExprKind::Binary { op, left, right } => {
                let left = self.evaluate(left, budget)?;
                let right = self.evaluate(right, budget)?;
                binary(op, left, right)
            }
            ExprKind::Conditional { test, yes, no } => {
                let test = is_true(self.evaluate(test, budget)?.0);
                let (yes, no) = (self.evaluate(yes, budget)?, self.evaluate(no, budget)?);
                let number = if yes.1 == no.1 { yes.1 } else { common_number(yes.1, no.1) };
                Some((fit(if test { yes.0 } else { no.0 }, number)?, number))
            }
            ExprKind::Cast { ty, value, .. } => self.cast_constant(ty, value, budget),
            ExprKind::Construct { ty, args, .. } if args.len() == 1 => {
                let value = self.program.list(args).next()?;
                self.cast_constant(ty, value, budget)
            }
            _ => None,
        }
    }

    fn cast_constant(&mut self, ty: TypeNodeId, value: ExprId, budget: &mut Budget) -> Option<Typed> {
        let ty = self.resolve(ty);
        let TyKind::Number(number) = self.types.kind(ty.id) else { return None };
        let (value, _) = self.evaluate(value, budget)?;
        Some((fit(value, number)?, number))
    }

    fn named_constant(&mut self, path: Path, scope: ScopeId, at: u32, budget: &mut Budget) -> Option<Typed> {
        let parts = self.program.path(path);
        if parts.iter().any(|part| part.args.is_some()) {
            return None;
        }
        let names: Vec<Symbol> = parts.iter().map(|part| part.name).collect();
        let Found::Decl(id) = self.program.find(&names, path.global, scope, at, &self.library) else { return None };
        let decl = *self.program.decl(id);
        match decl.kind {
            DeclKind::Enumerator => self.enumerator(id, budget),
            DeclKind::Variable | DeclKind::Field => {
                let ty = self.declared(id);
                let TyKind::Number(number) = self.types.kind(ty.id) else { return None };
                let readable = decl.flags.has(Flags::CONSTEXPR) || (ty.constant && !number.is_float());
                let init = match decl.init {
                    Init::Value(value) | Init::Braces(value) => value,
                    Init::Paren(list) if list.len() == 1 => self.program.list(list).next()?,
                    _ => return None,
                };
                let init = match self.program.expr_kind(init) {
                    ExprKind::Braces { items, designated: false } if items.len() == 1 => {
                        self.program.list(items).next()?
                    }
                    _ => init,
                };
                let (value, _) = if readable { self.evaluate(init, budget)? } else { return None };
                Some((fit(value, number)?, number))
            }
            DeclKind::ValueParameter => {
                let args = self.context.arguments?;
                let list = self.types.args(args).clone();
                let param = self.template_parameter_type(id, scope);
                let given = self.types.substitute(param, &list);
                let TyKind::Constant(value) = self.types.kind(given.id) else { return None };
                let ty = self.resolve(decl.ty?);
                let TyKind::Number(number) = self.types.kind(ty.id) else { return None };
                Some((Constant::Int(value.into()), number))
            }
            _ => None,
        }
    }

    pub fn constant_for(&mut self, class: QTy, test: ExprId) -> Option<Constant> {
        let TyKind::Class(_, args) = self.types.kind(class.id) else { return None };
        let context = Context { live: Live::Always, arguments: Some(args), ..self.context };
        self.within(context, |typer| typer.constant(test))
    }

    fn enumerator(&mut self, id: DeclId, budget: &mut Budget) -> Option<Typed> {
        let decl = *self.program.decl(id);
        let owner = self.program.scope_of(decl.scope).owner?;
        let base = match self.program.decl(owner).ty {
            Some(base) => {
                let base = self.resolve(base);
                let TyKind::Number(number) = self.types.kind(base.id) else { return None };
                number
            }
            None => Number::Int32,
        };
        let program = &self.program;
        let counted = self.enumerators.entry(decl.scope).or_insert_with(|| {
            let (mut out, mut start, mut steps) = (HashMap::default(), None, 0);
            for one in program.scope_of(decl.scope).decls() {
                let other = program.decl(one);
                if other.kind != DeclKind::Enumerator {
                    continue;
                }
                match other.init {
                    Init::None => steps += 1,
                    Init::Value(value) => (start, steps) = (Some(value), 0),
                    _ => break,
                }
                out.insert(one, (start, steps));
            }
            out
        });
        let &(start, steps) = counted.get(&id)?;
        let first = match start {
            Some(value) => match self.evaluate(value, budget)?.0 {
                Constant::Int(value) => value,
                Constant::Float(_) => return None,
            },
            None => -1,
        };
        Some((Constant::Int(first + steps), base))
    }
}

pub(super) fn is_true(value: Constant) -> bool {
    match value {
        Constant::Int(value) => value != 0,
        Constant::Float(value) => value != 0.0,
    }
}

fn as_float(value: Constant) -> f64 {
    match value {
        Constant::Int(value) => value as f64,
        Constant::Float(value) => value,
    }
}

fn fit(value: Constant, number: Number) -> Option<Constant> {
    if number == Number::Bool {
        return Some(Constant::Int(is_true(value).into()));
    }
    Some(match (value, number) {
        (_, Number::Float32) => Constant::Float(f64::from(as_float(value) as f32)),
        (_, Number::Float64) => Constant::Float(as_float(value)),
        (Constant::Int(value), _) => Constant::Int(wrapped(value, number)),
        (Constant::Float(value), _) => {
            let whole = value.trunc();
            if !whole.is_finite() || wrapped(whole as i128, number) != whole as i128 {
                return None;
            }
            Constant::Int(whole as i128)
        }
    })
}

fn wrapped(value: i128, number: Number) -> i128 {
    let bits = number.bits();
    let low = value & ((1 << bits) - 1);
    let signed = number.is_signed() || number == Number::Char;
    if signed && low >> (bits - 1) != 0 {
        low - (1 << bits)
    } else {
        low
    }
}

fn unary(op: Op, (value, number): Typed) -> Option<Typed> {
    if op == Op::Not {
        return Some((Constant::Int((!is_true(value)).into()), Number::Bool));
    }
    let number = promoted_number(number);
    let value = match (op, value) {
        (Op::Plus, value) => value,
        (Op::Minus, Constant::Int(value)) => checked(-value, number)?,
        (Op::Minus, Constant::Float(value)) => Constant::Float(-value),
        (Op::Tilde, Constant::Int(value)) => Constant::Int(wrapped(!value, number)),
        _ => return None,
    };
    Some((value, number))
}

fn checked(value: i128, number: Number) -> Option<Constant> {
    let fitting = wrapped(value, number);
    (fitting == value || !number.is_signed()).then_some(Constant::Int(fitting))
}

fn order(left: Constant, right: Constant) -> Option<Ordering> {
    match (left, right) {
        (Constant::Int(a), Constant::Int(b)) => Some(a.cmp(&b)),
        _ => as_float(left).partial_cmp(&as_float(right)),
    }
}

fn binary(op: Op, (left, left_number): Typed, (right, right_number): Typed) -> Option<Typed> {
    if matches!(op, Op::ShiftLeft | Op::ShiftRight) {
        let number = promoted_number(left_number);
        let (Constant::Int(left), Constant::Int(right)) = (left, right) else { return None };
        let by = u32::try_from(right).ok().filter(|by| *by < number.bits())?;
        let value = if op == Op::ShiftLeft { left << by } else { left >> by };
        return Some((Constant::Int(wrapped(value, number)), number));
    }
    let number = common_number(left_number, right_number);
    // `0.1f != 0.1` holds.
    let (left, right) = (fit(left, left_number)?, fit(right, right_number)?);
    let (left, right) = (fit(left, number)?, fit(right, number)?);
    let holds = |value: bool| Some((Constant::Int(value.into()), Number::Bool));
    match op {
        Op::Equal => return holds(left == right),
        Op::NotEqual => return holds(left != right),
        Op::Less => return holds(order(left, right)?.is_lt()),
        Op::LessEqual => return holds(order(left, right)?.is_le()),
        Op::Greater => return holds(order(left, right)?.is_gt()),
        Op::GreaterEqual => return holds(order(left, right)?.is_ge()),
        _ => {}
    }
    let value = match (left, right) {
        (Constant::Int(a), Constant::Int(b)) => {
            let value = match op {
                Op::Plus => a + b,
                Op::Minus => a - b,
                Op::Star => a.checked_mul(b)?,
                Op::Slash => a.checked_div(b)?,
                Op::Percent => a.checked_rem(b)?,
                Op::Amp => a & b,
                Op::Pipe => a | b,
                Op::Caret => a ^ b,
                _ => return None,
            };
            checked(value, number)?
        }
        (Constant::Float(a), Constant::Float(b)) => {
            let value = match op {
                Op::Plus => a + b,
                Op::Minus => a - b,
                Op::Star => a * b,
                Op::Slash if b != 0.0 => a / b,
                _ => return None,
            };
            fit(Constant::Float(value), number)?
        }
        _ => return None,
    };
    Some((value, number))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::testing::Bench;

    impl Bench {
        fn whole(&mut self, value: i128) -> ExprId {
            self.expr(ExprKind::Literal(Literal::Number(Number::Int32, Some(Constant::Int(value)))))
        }

        fn typed_literal(&mut self, number: Number, value: Constant) -> ExprId {
            self.expr(ExprKind::Literal(Literal::Number(number, Some(value))))
        }

        fn joined(&mut self, op: Op, left: ExprId, right: ExprId) -> Option<Constant> {
            let expr = self.expr(ExprKind::Binary { op, left, right });
            self.typer.constant(expr)
        }
    }

    #[test]
    fn wraps_like_the_types() {
        let mut bench = Bench::new();
        let (one, large) = (bench.whole(1), bench.whole(2147483647));
        let unsigned = bench.typed_literal(Number::Uint32, Constant::Int(0));
        assert_eq!(bench.joined(Op::Plus, large, one), None);
        assert_eq!(bench.joined(Op::Minus, unsigned, one), Some(Constant::Int(4294967295)));
        assert_eq!(bench.joined(Op::ShiftLeft, one, one), Some(Constant::Int(2)));
        assert_eq!(bench.joined(Op::ShiftLeft, one, large), None);
        assert_eq!(bench.joined(Op::Slash, one, unsigned), None);
        let minus = bench.expr(ExprKind::Unary { op: Op::Minus, value: one, postfix: false });
        assert_eq!(bench.typer.constant(minus), Some(Constant::Int(-1)));
        assert_eq!(bench.joined(Op::Less, minus, one), Some(Constant::Int(1)));
        assert_eq!(bench.joined(Op::Less, minus, unsigned), Some(Constant::Int(0)));
        let half = bench.typed_literal(Number::Float64, Constant::Float(0.5));
        assert_eq!(bench.joined(Op::Plus, half, one), Some(Constant::Float(1.5)));
        let test = bench.expr(ExprKind::Conditional { test: unsigned, yes: half, no: one });
        assert_eq!(bench.typer.constant(test), Some(Constant::Float(1.0)));
    }

    #[test]
    fn huge_expressions_have_no_value() {
        let mut bench = Bench::new();
        let mut expr = bench.whole(1);
        for _ in 0..60 {
            expr = bench.expr(ExprKind::Binary { op: Op::Pipe, left: expr, right: expr });
        }
        assert_eq!(bench.typer.constant(expr), None);
        let mut deep = bench.whole(1);
        for _ in 0..5000 {
            deep = bench.expr(ExprKind::Unary { op: Op::Plus, value: deep, postfix: false });
        }
        assert_eq!(bench.typer.constant(deep), None);
    }

    #[test]
    fn enumerators_count_on() {
        let mut bench = Bench::new();
        let class = bench.declare(DeclKind::Enum, "E", crate::model::program::Program::FILE);
        let scope = bench.typer.program.scope(
            crate::model::program::ScopeKind::Enum,
            Some(crate::model::program::Program::FILE),
            Some(class),
        );
        let value = bench.whole(5);
        let ids = ["a", "b", "c", "d"].map(|name| bench.declare(DeclKind::Enumerator, name, scope));
        bench.typer.program.decls[ids[2].0 as usize].init = Init::Value(value);
        let values = ids.map(|id| {
            let budget = &mut Budget { steps: STEPS, depth: DEPTH };
            bench.typer.enumerator(id, budget).map(|(value, _)| value)
        });
        assert_eq!(values, [0, 1, 5, 6].map(|value| Some(Constant::Int(value))));
    }
}

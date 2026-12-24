use super::{Place, Shape, Typer, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::Live;
use crate::model::syntax::ExprKind;
use crate::model::types::TyKind;
use crate::model::words::Symbol;

static NO_OBJECT: Kind = Kind {
    rule: "operand",
    text: "the target of the assignment is a value of type {type}, not an object",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub fn check_write(&mut self, target: &Value, at: u32) {
        if self.types.is_open(target.ty) && !target.ty.constant {
            return;
        }
        if target.ty.constant {
            let name = self.written_name(target);
            self.report(at, Problem::ConstWrite { name }, &[*target]);
            return;
        }
        let plain = matches!(
            self.types.kind(target.ty.id),
            TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Enum(_) | TyKind::Null
        );
        let computed = matches!(target.shape, Shape::Call | Shape::Literal | Shape::Computed | Shape::Cast);
        if plain && computed && target.place == Place::Temporary {
            let parts = Parts { types: [Some(target.ty), None], ..Parts::default() };
            self.report(at, Problem::Other { kind: &NO_OBJECT, parts }, &[*target]);
        }
    }

    fn written_name(&self, target: &Value) -> Symbol {
        let path = match target.expr.map(|expr| self.program.expr_kind(expr)) {
            Some(ExprKind::Name { path, .. } | ExprKind::Member { path, .. }) => path,
            _ => return Symbol::NONE,
        };
        self.program.path(path).last().map_or(Symbol::NONE, |part| part.name)
    }
}

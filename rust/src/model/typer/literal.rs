use super::{Place, Shape, Typer, Value};
use crate::model::syntax::Literal;
use crate::model::types::{Number, QTy, TyId, TyKind};

impl Typer {
    pub(in crate::model) fn literal_value(&mut self, literal: Literal) -> Value {
        match literal {
            Literal::Number(number, _) => Value::temporary(QTy::number(number), Shape::Literal),
            Literal::Null => Value::temporary(TyId::NULL.plain(), Shape::Literal),
            Literal::Text { wide, length } => {
                let letter = QTy::number(if wide { Number::Wchar } else { Number::Char }).with_const(true);
                let ty = self.types.id(TyKind::Array(letter, Some(u64::from(length) + 1))).plain();
                Value { place: Place::Object, ..Value::temporary(ty, Shape::Literal) }
            }
        }
    }
}

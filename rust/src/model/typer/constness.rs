use super::{Known, Place, Shape, Typer, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclId, DeclKind, Flags, Found, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::types::{QTy, TyKind};
use crate::model::words::{Op, Symbol};

static NO_OBJECT: Kind = Kind {
    rule: "operand",
    text: "the target of the assignment is a value of type {type}, not an object",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn method_storage(&self, expr: ExprId, kind: DeclKind) -> Option<QTy> {
        let function = self.context.function?;
        if self.context.lambda.is_some() || self.context.class.is_none() {
            return None;
        }
        self.body_storage(expr, function, kind)
    }

    pub(super) fn lambda_storage(&self, expr: ExprId) -> Option<QTy> {
        let lambda = self.context.lambda?;
        let scope = self.program.decl(lambda).scope;
        if self.program.scope_of(scope).kind != ScopeKind::Class || self.instances.querying {
            return None;
        }
        self.body_storage(expr, lambda, DeclKind::Variable)
    }

    fn body_storage(&self, expr: ExprId, function: DeclId, kind: DeclKind) -> Option<QTy> {
        let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return None };
        let [part] = self.program.path(path) else { return None };
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        if path.global
            || part.args.is_some()
            || decl.kind != kind
            || decl.live != Live::Always
            || decl.flags.has(Flags::STATIC)
            || decl.flags.has(Flags::EXTERN)
        {
            return None;
        }
        let scope = self.program.scope_of(decl.scope);
        let owner = match (kind, scope.kind) {
            (DeclKind::Parameter, ScopeKind::Function) => scope,
            (DeclKind::Variable, ScopeKind::Block) if !scope.unsure => self.program.scope_of(scope.parent?),
            _ => return None,
        };
        let Known::Yes(ty) = self.declared[id.0 as usize] else { return None };
        (owner.kind == ScopeKind::Function
            && owner.owner == Some(function)
            && !owner.unsure
            && self.values[expr.0 as usize]?.ty == ty)
            .then_some(ty)
    }

    fn set_element(&self, target: &Value, iterator: ExprId) -> bool {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(iterator) else { return false };
        let ExprKind::Member { base, arrow: false, .. } = self.program.expr_kind(callee) else { return false };
        let Some(result) = self.values[iterator.0 as usize] else { return false };
        target.place == Place::Object
            && target.shape == Shape::Pointee
            && self.number_of(target.ty).is_some()
            && self.is_of(result.ty, "std::set_iterator")
            && self
                .method_storage(base, DeclKind::Variable)
                .or_else(|| self.lambda_storage(base))
                .is_some_and(|ty| self.is_of(ty, "std::set"))
    }

    pub fn check_write(&mut self, target: &Value, at: u32) {
        if self.types.is_open(target.ty) && !target.ty.constant {
            return;
        }
        if target.ty.constant {
            let name = self.written_name(target);
            let checked = target.expr.is_some_and(|expr| {
                let base = match self.program.expr_kind(expr) {
                    ExprKind::Name { .. } => expr,
                    ExprKind::Unary { op: Op::Star, value, .. } => return self.set_element(target, value),
                    ExprKind::Index { base, .. } if matches!(self.program.expr_kind(base), ExprKind::Name { .. }) => {
                        let Some(value) = self.values[base.0 as usize] else { return false };
                        if !matches!(self.types.kind(value.ty.id), TyKind::Array(..)) {
                            return false;
                        }
                        base
                    }
                    _ => return false,
                };
                let Found::Decl(id) = self.program.found(base, &self.library) else { return false };
                let decl = self.program.decl(id);
                decl.kind == DeclKind::Variable
                    && self.program.scope_of(decl.scope).kind == ScopeKind::Block
                    && self.number_of(target.ty).is_some()
            });
            self.report_body(at, Problem::ConstWrite { name }, &[*target], checked);
            return;
        }
        let plain = matches!(
            self.types.kind(target.ty.id),
            TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Enum(_) | TyKind::Null
        );
        let computed = matches!(target.shape, Shape::Call | Shape::Literal | Shape::Computed | Shape::Cast);
        if plain && computed && target.place == Place::Temporary {
            let parts = Parts { types: [Some(target.ty), None], ..Parts::default() };
            let checked = self.number_of(target.ty).is_some() && matches!(target.shape, Shape::Literal | Shape::Call);
            self.report_body(at, Problem::Other { kind: &NO_OBJECT, parts }, &[*target], checked);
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

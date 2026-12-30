use super::{Answer, Shape, Typer, Use, Value};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclId, Init, Live};
use crate::model::syntax::{ExprId, ExprKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, QTy, SignatureId, TyKind};
use crate::model::words::Op;

static ARROW_PARAMETER: Kind = Kind {
    rule: "scope",
    text: "a lambda with `=>` takes no `const` parameter; write `[](const T& a) { return ...; }`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn lambda_value(&mut self, _expr: ExprId, function: DeclId, _usage: Use) -> Value {
        self.check_arrow_parameters(function);
        let captures = self.program.decl(function).inits;
        let count = self.reports.len();
        for k in captures.start..captures.end {
            let capture = ExprId(self.program.lists[k as usize]);
            if let ExprKind::Capture { value: Some(value), by_reference, .. } = self.program.expr_kind(capture) {
                let count = self.reports.len();
                self.value(value, Use::default());
                if by_reference {
                    self.drop_private_reads(count, &[value], false);
                } else {
                    self.refuse_arms(value);
                    self.refuse_index(value);
                }
            }
        }
        if self.context.live != Live::Always {
            self.reports.truncate(count);
        }
        if !self.is_generic_lambda(function) {
            self.walk_function(function);
        } else if self.context.live != Live::Always
            || self.context.arguments.is_some() && self.is_plain_in_instance(function)
        {
            self.walk_function(function);
            self.bodies.insert(function, QTy::UNKNOWN);
        }
        Value::temporary(self.types.id(TyKind::Closure(function)).plain(), Shape::Computed)
    }

    /// `(const S& a) => a.v` is refused, `(S& a) => a.v` is not.
    fn check_arrow_parameters(&mut self, function: DeclId) {
        let decl = *self.program.decl(function);
        let tokens = &self.program.tokens;
        let first = tokens.at_offset(decl.at);
        if !tokens.is(first, Op::OpenParen) || decl.params.is_empty() {
            return;
        }
        let constant = |node: TypeNodeId| matches!(self.program.node(node), TypeNode::Const(_));
        let refused = self.program.list(decl.params).any(|param: DeclId| {
            self.program.decl(param).ty.is_some_and(|node| match self.program.node(node) {
                TypeNode::Reference(inner, Binding::Lvalue) => constant(inner),
                _ => constant(node),
            })
        });
        if refused {
            let checked = self.context.lambda.and_then(|id| self.field_variable(id, decl.at)).is_some_and(|local| {
                matches!(local.init, Init::Value(expr)
                    if self.program.expr_kind(expr) == ExprKind::Lambda(function) && self.start(expr) == decl.at)
            });
            self.report_body(decl.at, Problem::Other { kind: &ARROW_PARAMETER, parts: Parts::default() }, &[], checked);
        }
    }

    fn is_plain_in_instance(&self, function: DeclId) -> bool {
        let decl = self.program.decl(function);
        let auto = |id: DeclId| self.program.decl(id).ty.is_none_or(|node| self.has_auto(node));
        decl.templates.is_empty() && !self.program.list::<DeclId>(decl.params).any(auto)
    }

    fn is_generic_lambda(&self, function: DeclId) -> bool {
        let decl = self.program.decl(function);
        decl.live != Live::Always || !decl.templates.is_empty()
    }

    pub fn closure(&mut self, function: DeclId) -> Answer<SignatureId> {
        if self.is_generic_lambda(function) {
            return Answer::Unknown;
        }
        self.signature(function)
    }

    pub fn has_captures(&self, function: DeclId) -> bool {
        !self.program.decl(function).inits.is_empty()
    }
}

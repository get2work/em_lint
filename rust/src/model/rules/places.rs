use crate::model::program::{Decl, DeclKind, Init};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::typer::Typer;

impl Typer {
    pub(super) fn is_replaced_default(&self, at: u32) -> bool {
        self.program.decls.iter().any(|field| {
            let (Init::Value(value) | Init::Braces(value)) = field.init else { return false };
            let span = self.program.expr_span(value);
            if field.kind != DeclKind::Field || !(span.start..span.end).contains(&at) {
                return false;
            }
            let of_class = |one: &&Decl| one.kind == DeclKind::Constructor && one.scope == field.scope;
            let mut constructors = self.program.decls.iter().filter(of_class).peekable();
            let gives = |one: &Decl| {
                self.program.list::<ExprId>(one.inits).any(|init| {
                    let ExprKind::MemberInit { path, .. } = self.program.expr_kind(init) else { return false };
                    self.program.path(path).last().is_some_and(|part| part.name == field.name)
                })
            };
            constructors.peek().is_some() && constructors.all(gives)
        })
    }
}

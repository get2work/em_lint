use super::Typer;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclId, DeclKind, Found, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Path};

static TYPE_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a type, not an object; write `{name}::{name2}`",
    live: &[Live::Always],
    silent: None,
};
static SPACE_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a namespace; write `{name}::{name2}`",
    live: &[Live::Always],
    silent: None,
};
static FUNCTION_BEFORE_DOT: Kind = Kind {
    rule: "member",
    text: "`{name}` is a function here, not an object, so it has no `{name2}`; call it, or declare the variable without `()`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn refuse_dot(&mut self, base: ExprId, path: Path) -> bool {
        let ExprKind::Name { path: owner, .. } = self.program.expr_kind(base) else { return false };
        let (Some(&own), Some(&part)) = (self.program.path(owner).last(), self.program.path(path).last()) else {
            return false;
        };
        let kind = match self.program.found(base, &self.library) {
            Found::Decl(id) => match self.program.decl(id).kind {
                DeclKind::Class | DeclKind::Enum => &TYPE_BEFORE_DOT,
                DeclKind::Namespace => &SPACE_BEFORE_DOT,
                DeclKind::Alias if self.program.decl(id).templates.is_empty() => &TYPE_BEFORE_DOT,
                _ => return false,
            },
            Found::Library(LibraryName::Type(_)) => &TYPE_BEFORE_DOT,
            Found::Functions(list) if list.iter().all(|&id| self.is_written_in_code(id)) => &FUNCTION_BEFORE_DOT,
            _ => return false,
        };
        let parts = Parts { names: [own.name, part.name], ..Parts::default() };
        self.report(own.at, Problem::Other { kind, parts }, &[])
    }

    fn is_written_in_code(&self, function: DeclId) -> bool {
        let scope = self.program.decl(function).scope;
        matches!(self.program.scope_of(scope).kind, ScopeKind::Function | ScopeKind::Block)
    }
}

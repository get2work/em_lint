use super::{Typer, Value};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Path};
use crate::model::types::TyKind;
use crate::model::words::Op;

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

    pub(super) fn field_on_function(&mut self, object: Value, path: Path) -> bool {
        let TyKind::Functions(index) = self.types.kind(object.ty.id) else { return false };
        let set = self.types.set(index);
        let ([one], true) = (&set.list[..], set.complete) else { return false };
        let Some(id) = one.decl.filter(|_| !one.on_object && one.templates == 0) else { return false };
        let Some(base) = object.expr else { return false };
        let program = &self.program;
        let ExprKind::Name { path: owner, scope } = program.expr_kind(base) else { return false };
        let (&[name], &[field]) = (program.path(owner), program.path(path)) else { return false };
        let decl = program.decl(id);
        let signature = self.types.signature(one.signature);
        let context = self.context;
        let Some(caller) = context.function.map(|id| program.decl(id)) else { return false };
        let Some(body) = caller.body else { return false };
        let span = program.stmts[body.0 as usize].1;
        let after = program.tokens.at_offset(field.at) + 1;
        if program.extent != Extent::Whole
            || context.live != Live::Always
            || context.arguments.is_some()
            || context.lambda.is_some()
            || caller.kind != DeclKind::Function
            || caller.flags.has(Flags::FRIEND)
            || caller.flags.has(Flags::SPECIALIZED)
            || !caller.templates.is_empty()
            || !(span.start..span.end).contains(&name.at)
            || owner.global
            || name.args.is_some()
            || field.args.is_some()
            || program.tokens.is(after, Op::OpenParen)
            || program.tokens.is(after, Op::Less)
            || !matches!(program.found(base, &self.library), Found::Functions(list) if list.as_slice() == [id])
            || decl.kind != DeclKind::Function
            || decl.name != name.name
            || decl.scope != Program::FILE
            || decl.body.is_none()
            || decl.at >= name.at
            || decl.flags.has(Flags::FRIEND)
            || decl.constraint.is_some()
            || self.returns_several(id)
            || self.is_open(signature.result)
            || signature.params.iter().any(|&ty| self.is_open(ty))
        {
            return false;
        }
        let mut next = Some(scope);
        while let Some(at) = next {
            let here = program.scope_of(at);
            if here.unsure || !here.opened.is_empty() {
                return false;
            }
            next = here.parent;
        }
        let parts = Parts { names: [name.name, field.name], ..Parts::default() };
        self.report(name.at, Problem::Other { kind: &FUNCTION_BEFORE_DOT, parts }, &[object])
    }

    fn is_written_in_code(&self, function: DeclId) -> bool {
        let scope = self.program.decl(function).scope;
        matches!(self.program.scope_of(scope).kind, ScopeKind::Function | ScopeKind::Block)
    }
}

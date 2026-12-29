use super::bases::{Lookup, Origin};
use super::name::NOT_IN_SCOPE;
use super::{Answer, Typer, Use};
use crate::model::library::{LibraryMember, LibraryName};
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclKind, Extent, Flags, Found, Live, ScopeId};
use crate::model::syntax::{Path, TypeNodeId};
use crate::model::types::{Overloads, Owner, QTy, TyKind};

static NEEDS_OBJECT: Kind = Kind {
    rule: "class",
    text: "`{name}::{name2}` is no static method; call it on an object with `.{name2}(...)`",
    live: &[Live::Always],
    silent: None,
};

const NESTED: &[&str] = &["npos", "type", "value", "iterator", "pointer", "reference", "element_type", "deleter_type"];

impl Typer {
    pub(super) fn refuse_static_name(&mut self, path: Path, scope: ScopeId, usage: Use) -> bool {
        let [.., owner, part] = *self.program.path(path) else { return false };
        let name = self.program.tokens.names.text(part.name);
        if self.program.extent == Extent::Open
            || name.starts_with("__")
            || name.contains("_type")
            || name.contains("iterator")
            || NESTED.contains(&name)
        {
            return false;
        }
        let parts = Parts { names: [owner.name, part.name], ..Parts::default() };
        if usage.called && self.needs_base_object(path, scope) {
            return self.report(part.at, Problem::Other { kind: &NEEDS_OBJECT, parts }, &[]);
        }
        let Some(class) = self.class_before(path, scope).filter(|&class| !self.is_open(class)) else { return false };
        let is_complete = match self.types.kind(class.id) {
            TyKind::Class(Owner::Library(k), _) => self.library.is_complete(LibraryName::Type(k)),
            TyKind::Class(..) => true,
            _ => false,
        };
        if !is_complete {
            return false;
        }
        let kind = match self.lookup(class, part.name) {
            Lookup::Nothing => &NOT_IN_SCOPE,
            Lookup::Found(_) if usage.called && self.needs_object(class, path) => &NEEDS_OBJECT,
            _ => return false,
        };
        self.report(part.at, Problem::Other { kind, parts }, &[])
    }

    fn needs_base_object(&mut self, path: Path, scope: ScopeId) -> bool {
        let [owner, part] = *self.program.path(path) else { return false };
        let Some(class) = self.context.class else { return false };
        let Some(caller) = self.context.function.map(|id| self.program.decl(id)) else { return false };
        if path.global
            || owner.args.is_some()
            || part.args.is_some()
            || self.context.live != Live::Always
            || self.context.this.is_some()
            || self.context.lambda.is_some()
            || self.context.arguments.is_some()
            || self.program.extent != Extent::Whole
            || caller.kind != DeclKind::Function
            || !caller.flags.has(Flags::STATIC)
            || caller.body.is_none_or(|body| self.program.stmts[body.0 as usize].1.start > owner.at)
            || !self.program.decl(class).templates.is_empty()
            || self.program.reaches(scope, |id| {
                let here = self.program.scope_of(id);
                here.unsure || here.named(owner.name).next().is_some() || !here.opened.is_empty()
            })
        {
            return false;
        }
        let &[edge] = self.program.bases_of(class) else { return false };
        let base = self.resolve(edge.ty);
        let TyKind::Class(Owner::Library(k), _) = self.types.kind(base.id) else { return false };
        if self.library.type_name(k) != self.program.tokens.names.text(owner.name)
            || !self.library.is_complete(LibraryName::Type(k))
        {
            return false;
        }
        let Lookup::Found(found) = self.lookup(base, part.name) else { return false };
        matches!(&found.origin, Origin::Methods(set) if set.complete && !set.list.is_empty() && set.list.iter().all(|one| one.on_object))
    }

    fn class_before(&mut self, path: Path, scope: ScopeId) -> Option<QTy> {
        let front = Path { end: path.end - 1, ..path };
        let Found::Library(LibraryName::Type(k)) = self.program.find_path(front, scope, &self.library) else {
            return self.class_written_before(path, scope);
        };
        let given = self.program.path(front).last()?.args;
        let args: Vec<TypeNodeId> = given.map_or(Vec::new(), |args| self.program.list(args).collect());
        if args.len() < self.library.parameter_count(k).0 {
            return None;
        }
        let args: Vec<QTy> = args.into_iter().map(|arg| self.resolve(arg)).collect();
        Some(self.types.class(Owner::Library(k), &args).plain())
    }

    /// Inside of a class the name can be a method of its base.
    fn needs_object(&mut self, class: QTy, path: Path) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(class.id) else { return false };
        let inside = self.context.this.or_else(|| self.context.class.map(|class| self.class_type(class)));
        if inside.is_some_and(|own| !self.relation(own.without_const(), class).is_no()) {
            return false;
        }
        let args = self.types.args(args).to_vec();
        let Some(part) = self.program.path(path).last() else { return false };
        let name = self.program.tokens.names.text(part.name);
        let on_objects = |set: &Overloads| set.list.iter().all(|one| one.on_object);
        matches!(self.library.member(k, &args, name, &mut self.types),
            Answer::Yes(LibraryMember::Methods(set)) if on_objects(&set))
    }
}

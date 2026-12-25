use super::{kinds, typed, CLASS};
use crate::model::program::{DeclId, DeclKind, Live, ScopeKind};
use crate::model::typer::Typer;

kinds! {
    BY_VALUE CLASS, "`{name}` is {type} by value, but the class is defined below this function; move the definition up or take a reference";
}

pub(super) fn check(typer: &mut Typer) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let free = matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        if decl.kind != DeclKind::Function
            || !free
            || decl.body.is_none()
            || decl.live != Live::Always
            || !decl.templates.is_empty()
            || typer.is_qualified(&decl)
        {
            continue;
        }
        for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
            let (ty, own) = (typer.declared(param), *typer.program.decl(param));
            if typer.is_used_too_early(ty, decl.at) {
                typer.refuse(own.at, &BY_VALUE, typed(ty.without_const(), own.name));
            }
        }
    }
}

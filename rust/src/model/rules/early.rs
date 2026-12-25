use super::{kinds, named};
use crate::base::HashSet;
use crate::model::program::{Decl, DeclKind, Flags, Found, ScopeId, ScopeKind};
use crate::model::syntax::{ExprKind, Path, TypeNode};
use crate::model::typer::Typer;
use crate::model::words::{Op, Symbol};

kinds! {
    USED_EARLY "order", "`{name}` is declared below, and a type is only visible behind its declaration; move the declaration up";
}

/// `T::make()` and `T::ONE` need the type `T` above, also in a body that is read later.
pub(super) fn check(typer: &mut Typer) {
    let program = &typer.program;
    let is_far = |decl: &Decl| {
        let kind = program.scope_of(decl.scope).kind;
        matches!(kind, ScopeKind::File | ScopeKind::Namespace)
            && matches!(decl.kind, DeclKind::Class | DeclKind::Enum | DeclKind::Alias)
            && decl.name != Symbol::NONE
            && !decl.flags.has(Flags::SPECIALIZED)
    };
    let types: HashSet<Symbol> = program.decls.iter().filter(|decl| is_far(decl)).map(|decl| decl.name).collect();
    if types.is_empty() {
        return;
    }
    let exprs = program.exprs.iter().filter_map(|&(kind, _)| match kind {
        ExprKind::Name { path, scope } => Some((path, scope)),
        _ => None,
    });
    let nodes = program.type_nodes.iter().filter_map(|&node| match node {
        TypeNode::Named { path, scope } => Some((path, scope)),
        _ => None,
    });
    let mut found: Vec<(u32, Symbol)> = Vec::new();
    for (path, scope) in exprs.chain(nodes) {
        if let Some(one) = read_early(typer, &types, path, scope) {
            found.push(one);
        }
    }
    if found.is_empty() {
        return;
    }
    let mut names: HashSet<Symbol> = found.iter().map(|one| one.1).collect();
    // `struct T* p` and `friend struct T;` declare `T` too.
    let is_head = |k: u32| {
        let word = program.tokens.name(k);
        word.is_some_and(|word| [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::ENUM].contains(&word))
    };
    for k in 1..program.tokens.len() {
        let Some(name) = program.tokens.name(k).filter(|name| names.contains(name)) else { continue };
        let is_special = program.tokens.is(k + 1, Op::Less) && k > 1 && program.tokens.is(k - 2, Op::Greater);
        let is_defined = is_special || program.tokens.is(k + 1, Op::OpenBrace) || program.tokens.is(k + 1, Op::Colon);
        if is_head(k - 1) && !is_defined {
            names.remove(&name);
        }
    }
    found.retain(|(_, name)| names.contains(name));
    found.sort_unstable_by_key(|&(at, _)| at);
    found.dedup();
    for (at, name) in found {
        typer.refuse(at, &USED_EARLY, named(name));
    }
}

fn read_early(typer: &Typer, types: &HashSet<Symbol>, path: Path, from: ScopeId) -> Option<(u32, Symbol)> {
    let program = &typer.program;
    let &[first, _, ..] = program.path(path) else { return None };
    if path.global || first.args.is_some() || !types.contains(&first.name) {
        return None;
    }
    let mut next = Some(from);
    while let Some(scope) = next {
        let here = program.scope_of(scope);
        let mut own = here.named(first.name).map(|id| program.decl(id)).peekable();
        if own.peek().is_some() {
            let is_type = |decl: &Decl| {
                matches!(decl.kind, DeclKind::Class | DeclKind::Enum | DeclKind::Alias) && decl.at > first.at
            };
            let is_far = matches!(here.kind, ScopeKind::File | ScopeKind::Namespace);
            let is_early = is_far && own.all(is_type);
            let is_of_library = || typer.library.find(program.tokens.names.text(first.name)).is_some();
            // `struct T { ... }; namespace n { int64 f() { return T::make(); } struct T { }; }` finds the outer `T`.
            let is_alone = || match program.find(&[first.name], false, from, first.at, &typer.library) {
                Found::Decl(id) => is_type(program.decl(id)),
                _ => false,
            };
            return (is_early && !is_of_library() && is_alone()).then_some((first.at, first.name));
        }
        let is_class = here.kind == ScopeKind::Class;
        let has_bases = is_class && here.owner.is_some_and(|class| !program.bases_of(class).is_empty());
        if here.unsure || has_bases || !here.opened.is_empty() {
            return None;
        }
        next = here.parent;
    }
    None
}

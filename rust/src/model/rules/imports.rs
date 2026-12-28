use super::{kinds, named, DECLARATION};
use crate::model::library::LibraryName;
use crate::model::program::{Decl, DeclKind, Extent, Flags, Found, Program, ScopeKind};
use crate::model::syntax::TypeNode;
use crate::model::typer::Typer;
use crate::model::words::{Op, Symbol};

kinds! {
    NO_NAMESPACE "undeclared", "no namespace `{name}` is declared above";
    USING_ENUM DECLARATION, "`using enum` needs an enum declared above, but `{name}` is none";
    USING_NAMESPACE DECLARATION, "`{name}` is a namespace; use `using namespace` or name a declaration inside it";
    USING_LATER "order", "`{name}` is declared below this `using` declaration; move it above";
    USING_COLLISION "redeclared", "`using` brings in `{name}`, but a variable with that name is declared in the same scope";
    USING_NOTHING "undeclared", "`{name}` is not declared there, so `using` has nothing to bring in";
}

pub(super) fn check(typer: &mut Typer) {
    if typer.program.decls.iter().any(|decl| decl.kind == DeclKind::Import) {
        return;
    }
    directives(typer);
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let Some(TypeNode::Named { path, scope }) = decl.ty.map(|ty| typer.program.node(ty)) else { continue };
        let parts = typer.program.path(path).to_vec();
        match decl.kind {
            DeclKind::NamespaceAlias => {
                let last = parts[parts.len() - 1];
                let is_later = parts.len() == 1 && is_opened_later(typer, last.name, last.at);
                if is_no_namespace(typer, last.name) || is_later {
                    typer.refuse(last.at, &NO_NAMESPACE, named(last.name));
                }
            }
            DeclKind::Using if parts.len() > 1 && decl.inner.is_none() => {
                let names: Vec<Symbol> = parts[..parts.len() - 1].iter().map(|part| part.name).collect();
                let around = typer.program.find(&names, path.global, scope, decl.at, &typer.library);
                let own = match around {
                    Found::Decl(space) => {
                        let space = typer.program.decl(space);
                        space.kind == DeclKind::Namespace
                            && space.inner.is_some_and(|inner| {
                                let inner = typer.program.scope_of(inner);
                                !inner.unsure && inner.opened.is_empty()
                            })
                    }
                    _ => false,
                };
                let in_class = typer.program.scope_of(decl.scope).kind == ScopeKind::Class;
                let missing = match typer.program.find_path(path, scope, &typer.library) {
                    Found::Nothing => true,
                    Found::Library(LibraryName::Namespace(_))
                        if scope == Program::FILE
                            && typer.program.extent == Extent::Whole
                            && matches!(around, Found::Library(LibraryName::Namespace(_))) =>
                    {
                        typer.refuse_name(decl.at, &USING_NAMESPACE, decl.name);
                        continue;
                    }
                    Found::Decl(found) => {
                        let other = typer.program.decl(found);
                        if own && scope == Program::FILE && parts.len() == 2 && typer.program.extent == Extent::Whole {
                            if other.at > decl.at && typer.is_plain_class(found) {
                                typer.refuse_name(decl.at, &USING_LATER, decl.name);
                                continue;
                            }
                            if other.kind == DeclKind::Variable && other.at < decl.at && collides(typer, &decl) {
                                typer.refuse_name(decl.at, &USING_COLLISION, decl.name);
                                continue;
                            }
                        }
                        other.kind == DeclKind::Variable && other.at > decl.at
                    }
                    _ => false,
                };
                if own && !in_class && missing && !is_in_called_argument(typer, typer.token_of(&decl)) {
                    typer.refuse(decl.at, &USING_NOTHING, named(decl.name));
                }
            }
            _ => {}
        }
    }
}

fn collides(typer: &Typer, decl: &Decl) -> bool {
    let scope = typer.program.scope_of(decl.scope);
    !scope.unsure
        && scope.named(decl.name).any(|id| {
            let other = typer.program.decl(id);
            other.kind == DeclKind::Variable
                && other.at > decl.at
                && other.scope == decl.scope
                && other.templates.is_empty()
                && !other.flags.has(Flags::EXTERN)
                && !typer.is_qualified(other)
        })
}

fn directives(typer: &mut Typer) {
    let count = typer.program.tokens.len();
    for k in 0..count {
        let tokens = &typer.program.tokens;
        if tokens.name(k) == Some(Symbol::USING) && tokens.name(k + 1) == Some(Symbol::ENUM) {
            if let Some(name) = tokens.name(k + 2).filter(|_| tokens.is(k + 3, Op::Semicolon)) {
                let at = tokens.get(k + 2).at;
                let same: Vec<&Decl> = typer.program.decls.iter().filter(|decl| decl.name == name).collect();
                let is_none = same.is_empty()
                    && (matches!(name, Symbol::INT32 | Symbol::INT64)
                        || typer.is_whole() && typer.library.find(tokens.names.text(name)).is_none());
                let is_later = |decl: &Decl| decl.kind == DeclKind::Enum && decl.scope == Program::FILE && decl.at > at;
                let is_other = |decl: &&Decl| decl.kind == DeclKind::Class || is_later(decl);
                let refused = is_none || !same.is_empty() && same.iter().all(is_other);
                if refused && !is_in_called_argument(typer, k) {
                    typer.refuse(at, &USING_ENUM, named(name));
                }
            }
            continue;
        }
        if tokens.name(k) != Some(Symbol::USING) || tokens.name(k + 1) != Some(Symbol::NAMESPACE) {
            continue;
        }
        let inner = tokens.name(k + 4).filter(|_| tokens.is(k + 3, Op::Scope) && tokens.is(k + 5, Op::Semicolon));
        if let (Some(outer), Some(name)) = (tokens.name(k + 2), inner) {
            let is_own = typer
                .program
                .decls
                .iter()
                .any(|decl| decl.name == outer && decl.kind == DeclKind::Namespace && decl.scope == Program::FILE);
            if is_own && is_no_namespace(typer, name) {
                typer.refuse(tokens.get(k + 4).at, &NO_NAMESPACE, named(name));
            }
            continue;
        }
        let Some(name) = tokens.name(k + 2).filter(|_| tokens.is(k + 3, Op::Semicolon)) else { continue };
        let at = tokens.get(k + 2).at;
        if is_no_namespace(typer, name) || is_opened_later(typer, name, at) {
            typer.refuse(at, &NO_NAMESPACE, named(name));
        }
    }
}

fn is_in_called_argument(typer: &Typer, token: u32) -> bool {
    let tokens = &typer.program.tokens;
    (0..token).any(|k| {
        let body = || {
            let close = tokens.partner(k)?;
            let open = (close + 1..token).find(|&k| tokens.is(k, Op::OpenBrace))?;
            tokens.partner(open)
        };
        tokens.is(k, Op::OpenBracket)
            && k > 0
            && (tokens.is(k - 1, Op::OpenParen) || tokens.is(k - 1, Op::Comma))
            && body().is_some_and(|end| end > token && tokens.is(end + 1, Op::OpenParen))
    })
}

fn is_opened_later(typer: &Typer, name: Symbol, at: u32) -> bool {
    let closed = typer.program.scope_of(Program::FILE).opened.is_empty();
    let relevant = |decl: &&Decl| {
        decl.name == name && !(closed && matches!(decl.kind, DeclKind::Parameter | DeclKind::Enumerator))
    };
    let mut same = typer.program.decls.iter().filter(relevant).peekable();
    same.peek().is_some()
        && typer.library.find(typer.program.tokens.names.text(name)).is_none()
        && same.all(|decl| decl.kind == DeclKind::Namespace && decl.scope == Program::FILE && decl.at > at)
}

fn is_no_namespace(typer: &Typer, name: Symbol) -> bool {
    let program: &Program = &typer.program;
    let text = program.tokens.names.text(name);
    let own = program.decls.iter().any(|decl| {
        decl.name == name && matches!(decl.kind, DeclKind::Namespace | DeclKind::NamespaceAlias | DeclKind::Unsure)
    });
    let library = ["", "std::", "std::filesystem::"]
        .iter()
        .any(|before| typer.library.find(&format!("{before}{text}")).is_some());
    !own && !library && !matches!(text, "std" | "chrono" | "literals" | "string_literals" | "ranges" | "views")
}

use super::{kinds, typed, CLASS, DECLARATION};
use crate::base::HashSet;
use crate::model::program::{DeclId, DeclKind, Extent, Found, Live, Program, ScopeKind};
use crate::model::syntax::{TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    TUPLE_TAIL DECLARATION, "the tuple tail in `{name}` needs {type} by value before its definition; write the tuple type locally instead";
    BY_VALUE CLASS, "`{name}` is {type} by value, but the class is defined below this function; move the definition up or take a reference";
}

pub(super) fn check(typer: &mut Typer) {
    file_aliases(typer);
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

fn file_aliases(typer: &mut Typer) {
    let program = &typer.program;
    let file = program.scope_of(Program::FILE);
    let aliases = file.decls().take_while(|&id| program.decl(id).kind == DeclKind::Alias).collect::<Vec<_>>();
    let entry = |id| program.decl(id).kind == DeclKind::Function && program.decl(id).body.is_some();
    if aliases.is_empty()
        || program.extent != Extent::Whole
        || !file.named(Symbol::MAIN).any(entry)
        || !typer.is_whole()
    {
        return;
    }
    let mut known = HashSet::default();
    let mut heads = HashSet::default();
    let mut next = 0;
    for id in aliases {
        let decl = *typer.program.decl(id);
        let Some(node) = decl.ty else { return };
        if decl.live != Live::Always || !decl.templates.is_empty() || decl.scope != Program::FILE {
            return;
        }
        let tokens = &typer.program.tokens;
        let name = typer.token_of(&decl);
        next = match tokens.name(next) {
            Some(Symbol::USING) if name == next + 1 && tokens.is(name + 1, Op::Assign) => {
                let Some(end) = (name + 2..tokens.len()).find(|&k| tokens.is(k, Op::Semicolon)) else { return };
                end + 1
            }
            Some(Symbol::TYPEDEF) if tokens.is(name + 1, Op::Semicolon) => {
                if typer.first_part(node) != Some(tokens.get(next + 1).at) {
                    return;
                }
                name + 2
            }
            _ => return,
        };
        let mut tuples = Vec::new();
        if !read_alias(typer, node, &known, &mut tuples) {
            return;
        }
        known.insert(id);
        for tuple in tuples {
            let TyKind::Class(_, args) = typer.types.kind(tuple.id) else { return };
            let elements = typer.types.args(args);
            // An earlier instantiation can supply the base. Treat all tails with the same library head as possible hits.
            for (i, &element) in elements.iter().enumerate().rev() {
                let TyKind::Class(Owner::Library(k), _) = typer.types.kind(element.id) else { continue };
                if heads.insert(k) && i > 0 && incomplete_at_tuple(typer.library.type_name(k)) {
                    typer.refuse(decl.at, &TUPLE_TAIL, typed(element.without_const(), decl.name));
                    return;
                }
            }
        }
    }
}

fn incomplete_at_tuple(name: &str) -> bool {
    matches!(name, "std::string" | "std::wstring" | "std::string_view" | "std::optional" | "std::shared_ptr")
}

fn read_alias(typer: &mut Typer, node: TypeNodeId, known: &HashSet<DeclId>, tuples: &mut Vec<QTy>) -> bool {
    let (path, scope) = match typer.program.node(node) {
        TypeNode::Const(inner) | TypeNode::Pointer(inner) | TypeNode::Reference(inner, _) => {
            return read_alias(typer, inner, known, tuples);
        }
        TypeNode::Named { path, scope } => (path, scope),
        _ => return false,
    };
    let Some(&last) = typer.program.path(path).last() else { return false };
    if let Found::Decl(id) = typer.program.find_path(path, scope, &typer.library) {
        return last.args.is_none() && known.contains(&id);
    }
    let ty = typer.resolve(node);
    if typer.is_open(ty) {
        return false;
    }
    let (k, args) = match typer.types.kind(ty.id) {
        TyKind::Number(_) => return last.args.is_none(),
        TyKind::Class(Owner::Library(k), args) => (k, args),
        _ => return false,
    };
    let name = typer.library.type_name(k);
    let plain = incomplete_at_tuple(name)
        && typer.types.args(args).iter().all(|a| matches!(typer.types.kind(a.id), TyKind::Number(_)));
    let Some(given) = last.args else { return plain };
    if !plain && !matches!(name, "std::tuple" | "std::vector") {
        return false;
    }
    for arg in typer.program.list::<TypeNodeId>(given).collect::<Vec<_>>() {
        if !read_alias(typer, arg, known, tuples) {
            return false;
        }
    }
    if name == "std::tuple" {
        tuples.push(ty);
    }
    true
}

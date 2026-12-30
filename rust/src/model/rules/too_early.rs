use super::{kinds, typed, Kind, CLASS, DECLARATION};
use crate::base::HashSet;
use crate::model::program::{DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{ExprKind, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::types::{Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

pub(in crate::model) static MISSING_PARAMETER_TYPE: Kind = Kind {
    rule: CLASS,
    text: "`{name}` is incomplete; define the type before taking it by value",
    live: &[Live::Always],
    silent: None,
};

kinds! {
    TUPLE_TAIL DECLARATION, "the tuple tail in `{name}` needs {type} by value before its definition; write the tuple type locally instead";
    BY_VALUE CLASS, "`{name}` is {type} by value, but the class is defined below this function; move the definition up or take a reference";
}

pub(super) fn check(typer: &mut Typer) {
    file_aliases(typer);
    parameter_types(typer);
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

fn parameter_types(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole || !p.stuck.is_empty() || !file.opened.is_empty() || !typer.is_whole() {
        return;
    }
    let mut calls = None;
    let mut refused = Vec::new();
    for id in file.decls() {
        let function = p.decl(id);
        if function.kind != DeclKind::Function
            || function.body.is_none()
            || function.arguments.is_some()
            || function.constraint.is_some()
            || function.flags.has(Flags::FRIEND)
            || typer.is_qualified(function)
        {
            continue;
        }
        let several = function.ty.and_then(|ty| p.results.get(&ty));
        for param in p.list::<DeclId>(function.params) {
            let decl = p.decl(param);
            let Some(node) = decl.ty else { continue };
            let plain = match p.node(node) {
                TypeNode::Const(inner) => inner,
                _ => node,
            };
            let TypeNode::Named { path, .. } = p.node(plain) else { continue };
            let &[part] = p.path(path) else { continue };
            if part.name.is_reserved() || part.args.is_some() {
                continue;
            }
            let text = p.tokens.names.text(part.name);
            if function.templates.is_empty() && function.live == Live::Always {
                let k = p.tokens.at_offset(part.at);
                if k < 2 || !(p.tokens.is(k - 2, Op::OpenParen) || p.tokens.is(k - 2, Op::Comma)) {
                    continue;
                }
                let kind = match p.tokens.name(k - 1) {
                    Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION) => &MISSING_PARAMETER_TYPE,
                    Some(Symbol::CONST | Symbol::VOLATILE | Symbol::ENUM) => &super::templates::UNKNOWN_FIELD,
                    _ if path.global => &super::templates::UNKNOWN_FIELD,
                    _ => continue,
                };
                if !text.starts_with("__")
                    && Number::named(text).is_none()
                    && typer.library.find(text).is_none()
                    && !typer.is_named_outside(part.name)
                    && (p.tokens.is(k + 1, Op::CloseParen) || p.tokens.is(k + 1, Op::Comma))
                {
                    refused.push((part, kind));
                }
            } else if let Some(&results) = several {
                if node == plain
                    && !path.global
                    && function.templates.len() == 1
                    && function.params.len() == 1
                    && file.named(function.name).eq([id])
                    && file.named(part.name).next().is_none()
                    && typer.library.find(text).is_none()
                    && p.list::<DeclId>(function.templates).any(|id| {
                        let param = p.decl(id);
                        param.kind == DeclKind::TypeParameter && param.name == part.name
                    })
                    && p.list(results).any(|ty| {
                        matches!(p.node(ty), TypeNode::Named { path, .. }
                        if matches!(p.path(path), [item] if item.name == part.name && item.args.is_none()))
                    })
                    && calls.get_or_insert_with(|| direct_calls(typer)).contains(&id)
                {
                    refused.push((part, &super::templates::UNKNOWN_FIELD));
                }
            }
        }
    }
    for (part, kind) in refused {
        typer.refuse_name(part.at, kind, part.name);
    }
}

fn direct_calls(typer: &Typer) -> HashSet<DeclId> {
    let p = &typer.program;
    let mut calls = HashSet::default();
    if !p.unread.is_empty() {
        return calls;
    }
    for id in p.scope_of(Program::FILE).decls() {
        let caller = p.decl(id);
        if caller.kind != DeclKind::Function
            || caller.live != Live::Always
            || !caller.templates.is_empty()
            || !caller.params.is_empty()
            || caller.arguments.is_some()
            || caller.constraint.is_some()
            || caller.flags != Flags::default()
            || typer.is_qualified(caller)
        {
            continue;
        }
        let Some(StmtKind::Block(body)) = caller.body.map(|body| p.stmt_kind(body)) else { continue };
        let first = p.list(body).map(|stmt| p.stmt_kind(stmt)).find(|stmt| !matches!(stmt, StmtKind::Local(_)));
        let (value, binding) = match first {
            Some(StmtKind::Expr(value)) => (value, false),
            Some(StmtKind::Bindings { value, .. }) => (value, true),
            _ => continue,
        };
        let ExprKind::Call { callee, args } = p.expr_kind(value) else { continue };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { continue };
        let [part] = p.path(path) else { continue };
        if path.global || args.is_empty() || !binding && part.args.is_none() {
            continue;
        }
        if let Found::Functions(ids) = p.found(callee, &typer.library) {
            if let &[id] = ids.as_slice() {
                calls.insert(id);
            }
        }
    }
    calls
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

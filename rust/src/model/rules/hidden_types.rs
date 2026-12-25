use super::kinds;
use crate::base::HashSet;
use crate::model::program::{Access, DeclId, DeclKind, Flags, Found, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprKind, Path, TypeNode, TypeNodeId};
use crate::model::typer::Typer;
use crate::model::words::{Op, Symbol};

kinds! {
    HIDDEN "access", "`{name}` is private in its class and cannot be used here";
}

fn is_name(kind: DeclKind) -> bool {
    matches!(kind, DeclKind::Class | DeclKind::Enum | DeclKind::Alias | DeclKind::Enumerator | DeclKind::Function)
}

/// `S::In{1}`, `S::In()` and `[](S::In a) { }` compile.
fn add_parts(program: &Program, node: Option<TypeNodeId>, out: &mut HashSet<TypeNodeId>) {
    let Some(node) = node else { return };
    out.insert(node);
    match program.node(node) {
        TypeNode::Const(inner)
        | TypeNode::Pointer(inner)
        | TypeNode::Reference(inner, _)
        | TypeNode::Array(inner, _) => add_parts(program, Some(inner), out),
        TypeNode::Named { path, .. } => {
            for args in program.path(path).iter().filter_map(|part| part.args) {
                for inner in program.list::<TypeNodeId>(args) {
                    add_parts(program, Some(inner), out);
                }
            }
        }
        _ => {}
    }
}

/// `Lexer::State first = Lexer::State::text;` outside of `Lexer`, where `State` is private.
pub(super) fn check(typer: &mut Typer) {
    let program = &typer.program;
    let hides = |id: &DeclId| {
        let decl = program.decl(*id);
        is_name(decl.kind) && decl.access != Access::Public && program.scope_of(decl.scope).kind == ScopeKind::Class
    };
    let hidden: HashSet<Symbol> = typer.all_decls().filter(hides).map(|id| program.decl(id).name).collect();
    if hidden.is_empty() {
        return;
    }
    let names_one = |path: Path| program.path(path).iter().any(|part| hidden.contains(&part.name));
    let types = program.type_nodes.iter().enumerate().filter_map(|(k, node)| match *node {
        TypeNode::Named { path, scope } if names_one(path) => Some((path, scope, Some(TypeNodeId(k as u32)))),
        _ => None,
    });
    let names = program.exprs.iter().filter_map(|(kind, _)| match *kind {
        ExprKind::Name { path, scope } if names_one(path) => Some((path, scope, None)),
        _ => None,
    });
    let mut paths: Vec<(Path, ScopeId, Option<TypeNodeId>)> = types.chain(names).collect();
    if paths.is_empty() {
        return;
    }
    let (mut open, mut called) = (HashSet::default(), HashSet::default());
    for &(kind, _) in &program.exprs {
        match kind {
            ExprKind::Construct { ty, .. } => {
                open.insert(ty);
            }
            ExprKind::Call { callee, .. } => {
                if let ExprKind::Name { path, .. } = program.expr_kind(callee) {
                    if names_one(path) {
                        called.insert(path.start);
                    }
                }
            }
            _ => {}
        }
    }
    for lambda in program.decls.iter().filter(|decl| decl.kind == DeclKind::Lambda) {
        for param in program.list::<DeclId>(lambda.params) {
            add_parts(program, program.decl(param).ty, &mut open);
        }
    }
    let mut fields = HashSet::default();
    for field in program.decls.iter().filter(|decl| decl.kind == DeclKind::Field) {
        add_parts(program, field.ty, &mut fields);
    }
    paths.retain(|(.., node)| node.is_none_or(|node| !open.contains(&node)));
    let mut met = HashSet::default();
    for (path, scope, node) in paths {
        let in_field = node.is_some_and(|node| fields.contains(&node));
        for end in path.start + 1..=path.end {
            let front = Path { end, ..path };
            let Some(&part) = typer.program.path(front).last() else { continue };
            let id = match typer.program.find_path(front, scope, &typer.library) {
                Found::Decl(id) => id,
                Found::Functions(list)
                    if called.contains(&path.start) && list.iter().all(|&id| is_closed(&typer.program, id)) =>
                {
                    list[0]
                }
                _ => continue,
            };
            // `struct U { S::K k; };` compiles for an enumeration.
            if in_field && typer.program.decl(id).kind != DeclKind::Class {
                continue;
            }
            let alone = end == path.start + 1;
            if is_hidden(typer, id, scope, part.at, alone) && met.insert(part.at) {
                typer.refuse_name(part.at, &HIDDEN, part.name);
                break;
            }
        }
    }
}

/// `Q::two(1)` with `static (int64, int64) two(int64 a)` compiles.
fn is_closed(program: &Program, id: DeclId) -> bool {
    let decl = program.decl(id);
    decl.access != Access::Public && !decl.ty.is_some_and(|ty| program.several.contains_key(&ty))
}

/// `alone`: without a class in front only a derived class can find the name.
fn is_hidden(typer: &mut Typer, id: DeclId, from: ScopeId, at: u32, alone: bool) -> bool {
    let mut decl = *typer.program.decl(id);
    let mut around = typer.program.scope_of(decl.scope);
    if let Some(owner) = around.owner.filter(|_| decl.kind == DeclKind::Enumerator && around.kind != ScopeKind::Class) {
        decl = *typer.program.decl(owner);
        around = typer.program.scope_of(decl.scope);
    }
    let is_value = matches!(decl.kind, DeclKind::Function | DeclKind::Enumerator);
    if decl.access == Access::Protected && is_value || alone && decl.access != Access::Private {
        return false;
    }
    let Some(owner) = around.owner.filter(|_| around.kind == ScopeKind::Class) else { return false };
    if decl.access == Access::Public || !is_name(decl.kind) || !typer.is_plain_class(owner) || typer.has_friends(owner)
    {
        return false;
    }
    let mut next = Some(from);
    while let Some(scope) = next {
        let here = typer.program.scope_of(scope);
        next = here.parent;
        let Some(class) = here.owner.filter(|_| here.kind == ScopeKind::Class) else { continue };
        let may_inherit = decl.access == Access::Protected && !typer.program.bases_of(class).is_empty();
        if class == owner || !typer.is_plain_class(class) || may_inherit {
            return false;
        }
    }
    !typer.program.decl(owner).flags.has(Flags::SPECIALIZED)
        && (typer.program.scope_of(from).kind == ScopeKind::Block || !stands_in_member_head(typer, at))
}

/// `Out::In Out::make(Out::In i) { }`, `Out::In Out::first;`: what is defined for a class may use its private types.
fn stands_in_member_head(typer: &Typer, at: u32) -> bool {
    let tokens = &typer.program.tokens;
    let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| tokens.is(k, op));
    let at = tokens.at_offset(at);
    let first = (0..at).rev().find(|&k| ends(k)).map_or(0, |k| k + 1);
    let last = (at..tokens.len()).find(|&k| ends(k)).unwrap_or(tokens.len());
    let words = [Symbol::CONST, Symbol::STATIC, Symbol::INLINE, Symbol::CONSTEXPR];
    let follows_type = |k: u32| {
        let is_word = tokens.name(k).is_some_and(|name| !words.contains(&name));
        is_word || [Op::Greater, Op::Star, Op::Amp].iter().any(|&op| tokens.is(k, op))
    };
    (first..last).filter(|&k| tokens.is(k, Op::Scope)).any(|k| {
        tokens.is(k + 2, Op::OpenParen)
            || tokens.name(k + 1) == Some(Symbol::OPERATOR)
            || k > first + 1 && follows_type(k - 2)
    })
}

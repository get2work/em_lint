#[cfg(all(feature = "names", feature = "decl"))]
mod lookup;

use super::{kinds, named, DECLARATION};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{Constant, ExprKind, Literal, Part, StmtKind, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::Number;
use crate::model::words::{Op, Symbol};

kinds! {
    UNKNOWN_PATH "undeclared", "unknown type `{name}::{name2}`";
    NO_NAMESPACE "undeclared", "no namespace `{name}` is declared above";
    USING_ENUM DECLARATION, "`using enum` needs an enum declared above, but `{name}` is none";
    USING_NAMESPACE DECLARATION, "`{name}` is a namespace; use `using namespace` or name a declaration inside it";
    USING_LATER "order", "`{name}` is declared below this `using` declaration; move it above";
    USING_COLLISION "redeclared", "`using` brings in `{name}`, but a variable with that name is declared in the same scope";
    HIDDEN_FUNCTION "undeclared", "`{name}` is not visible through the namespace directive; qualify the function with its declaring namespace";
    USING_NOTHING "undeclared", "`{name}` is not declared there, so `using` has nothing to bring in";
}

pub(super) fn check(typer: &mut Typer) {
    if typer.program.decls.iter().any(|decl| decl.kind == DeclKind::Import) {
        return;
    }
    directives(typer);
    nested_functions(typer);
    #[cfg(all(feature = "names", feature = "decl"))]
    {
        std_names(typer);
        lookup::check(typer);
    }
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let Some(TypeNode::Named { path, scope }) = decl.ty.map(|ty| typer.program.node(ty)) else { continue };
        let parts = typer.program.path(path).to_vec();
        match decl.kind {
            DeclKind::Variable if !path.global => {
                if imported_alias(typer, &decl, &parts) {
                    match parts.as_slice() {
                        [ty] => typer.refuse_name(ty.at, &super::templates::UNKNOWN_FIELD, ty.name),
                        [alias, ty] => {
                            let parts = Parts { names: [alias.name, ty.name], ..Parts::default() };
                            typer.refuse(alias.at, &UNKNOWN_PATH, parts);
                        }
                        _ => {}
                    }
                }
            }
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
                        if own && !path.global && scope == decl.scope && parts.len() == 2 {
                            if let Some(at) = local_collision(typer, id, found) {
                                typer.refuse_name(at, &USING_COLLISION, decl.name);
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

fn nested_functions(typer: &mut Typer) {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let mut spaces = file.opened.iter().filter(|&&(_, at)| at != ARGUMENT_DEPENDENT);
    let Some(&(opened, at)) = spaces.next() else { return };
    let root = p.scope_of(opened);
    if p.extent != Extent::Whole
        || file.unsure
        || spaces.next().is_some()
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || root.kind != ScopeKind::Namespace
        || root.parent != Some(Program::FILE)
        || p.is_merged(opened)
        || p.has_open_space
        || root.unsure
        || !root.opened.is_empty()
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
    {
        return;
    }
    let mut refused = Vec::new();
    for caller in &p.decls {
        if caller.kind != DeclKind::Function
            || caller.at <= at
            || caller.live != Live::Always
            || !caller.templates.is_empty()
            || !caller.params.is_empty()
            || caller.constraint.is_some()
            || caller.arguments.is_some()
            || caller.flags != Flags::default()
            || typer.is_qualified(caller)
        {
            continue;
        }
        let home = p.scope_of(caller.scope);
        let Some(owner) = home.owner else { continue };
        if p.decl(owner).scope != Program::FILE || home.unsure || !home.opened.is_empty() {
            continue;
        }
        let Some(StmtKind::Block(body)) = caller.body.map(|body| p.stmt_kind(body)) else { continue };
        let Some(StmtKind::Return(Some(value))) = p.list(body).next().map(|s| p.stmt_kind(s)) else { continue };
        let ExprKind::Call { callee, args } = p.expr_kind(value) else { continue };
        let ExprKind::Name { path, .. } = p.expr_kind(callee) else { continue };
        let &[part] = p.path(path) else { continue };
        if path.global
            || file.named(part.name).next().is_some()
            || typer.library.is_known_somewhere(p.tokens.names.text(part.name))
        {
            continue;
        }
        let imports = match home.kind {
            ScopeKind::Namespace
                if caller.scope != opened
                    && !p.is_merged(caller.scope)
                    && args.is_empty()
                    && part.args.is_some()
                    && root.named(part.name).next().is_none() =>
            {
                home
            }
            ScopeKind::Class
                if typer.is_plain_class(owner)
                    && p.bases_of(owner).is_empty()
                    && home.named(part.name).next().is_none()
                    && part.args.is_none()
                    && args.len() == 1
                    && p.list(args).any(|arg| matches!(p.expr_kind(arg), ExprKind::Literal(Literal::Number(..)))) =>
            {
                root
            }
            _ => continue,
        };
        let mut bindings = imports.named(part.name);
        let Some(binding) = bindings.next().map(|id| p.decl(id)) else { continue };
        if bindings.next().is_some() || binding.kind != DeclKind::Using || binding.at >= caller.at {
            continue;
        }
        let Some(TypeNode::Named { path, scope }) = binding.ty.map(|node| p.node(node)) else { continue };
        let [space, name] = p.path(path) else { continue };
        let Some(child) = root.named(space.name).next() else { continue };
        let Some(inner) = p.decl(child).inner else { continue };
        if path.global
            || space.args.is_some()
            || name.args.is_some()
            || name.name != part.name
            || file.named(space.name).next().is_some()
            || !root.named(space.name).eq([child])
            || p.decl(child).kind != DeclKind::Namespace
            || p.is_merged(inner)
            || p.scope_of(inner).unsure
            || !p.scope_of(inner).opened.is_empty()
        {
            continue;
        }
        let Found::Functions(ids) = p.find_path(path, scope, &typer.library) else { continue };
        let [id] = ids[..] else { continue };
        let target = p.decl(id);
        if home.kind == ScopeKind::Class {
            let Some(others) = p.holders.get(&part.name) else { continue };
            let competing = others.iter().any(|&id| {
                let sibling = p.scope_of(id);
                id != inner
                    && sibling.parent == Some(opened)
                    && !p.is_merged(id)
                    && sibling.named(part.name).any(|id| p.decl(id).kind == DeclKind::Function)
            });
            if !competing || binding.at >= at {
                continue;
            }
        } else if binding.at <= at || home.named(space.name).next().is_some() {
            continue;
        }
        if target.scope == inner
            && target.at < binding.at
            && target.body.is_some()
            && p.scope_of(inner).named(part.name).eq([id])
            && p.found(callee, &typer.library) == Found::Functions(ids)
        {
            refused.push(part);
        }
    }
    for part in refused {
        typer.refuse_name(part.at, &HIDDEN_FUNCTION, part.name);
    }
}

fn through_alias(typer: &Typer, decl: &Decl, ty: Part) -> bool {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let Some(id) = file.named(ty.name).next() else { return false };
    let alias = p.decl(id);
    if alias.kind != DeclKind::Alias || !alias.templates.is_empty() || alias.at >= ty.at || ty.args.is_some() {
        return false;
    }
    let Some(TypeNode::Named { path, scope }) = alias.ty.map(|node| p.node(node)) else { return false };
    let [owner, inner, item] = p.path(path) else { return false };
    let local = p.scope_of(decl.scope);
    let Some(function) = local.parent.map(|id| p.scope_of(id)) else { return false };
    let Some(caller) = function.owner.map(|id| p.decl(id)) else { return false };
    let Some(body) = caller.body else { return false };
    let k = p.tokens.at_offset(ty.at);
    if p.extent != Extent::Whole
        || file.unsure
        || file.opened.iter().any(|&(_, site)| site != ARGUMENT_DEPENDENT)
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || local.unsure
        || function.kind != ScopeKind::Function
        || function.unsure
        || caller.kind != DeclKind::Function
        || caller.scope != Program::FILE
        || !caller.templates.is_empty()
        || caller.flags.has(Flags::SPECIALIZED)
        || caller.flags.has(Flags::FRIEND)
        || decl.live != Live::Always
        || ty.at != p.stmts[body.0 as usize].1.start
        || k == 0
        || !p.tokens.is(k - 1, Op::OpenBrace)
        || p.tokens.get(k + 1).at != decl.at
        || !p.tokens.is(k + 2, Op::Semicolon)
        || path.global
        || scope != Program::FILE
        || p.path(path).iter().any(|part| part.args.is_some() || part.name.is_reserved())
        || !p.tokens.is(typer.token_of(alias) + 1, Op::Assign)
        || !file.named(ty.name).eq([id])
        || p.find(&[ty.name], false, decl.scope, ty.at, &typer.library) != Found::Decl(id)
    {
        return false;
    }
    let Some(space) = file.named(owner.name).next() else { return false };
    let outer = p.decl(space);
    let Some(home) = outer.inner.map(|id| p.scope_of(id)) else { return false };
    let Some(binding) = home.named(inner.name).next() else { return false };
    let Found::Decl(target) = p.find_path(path, scope, &typer.library) else { return false };
    outer.kind == DeclKind::Namespace
        && !outer.flags.has(Flags::INLINE)
        && file.named(owner.name).eq([space])
        && !home.unsure
        && home.opened.is_empty()
        && home.named(inner.name).eq([binding])
        && p.decl(binding).kind == DeclKind::NamespaceAlias
        && p.decl(binding).at < alias.at
        && p.decl(target).at < alias.at
        && p.decl(target).name == item.name
        && typer.is_plain_class(target)
}

fn imported_alias(typer: &Typer, decl: &Decl, parts: &[Part]) -> bool {
    let local = typer.program.scope_of(decl.scope);
    if local.opened.is_empty() {
        return matches!(parts, [ty] if local.kind == ScopeKind::Block && through_alias(typer, decl, *ty));
    }
    decl.live == Live::Always && opened_alias(typer, decl.scope, parts, None)
}

fn opened_alias(typer: &Typer, from: ScopeId, parts: &[Part], called: Option<DeclId>) -> bool {
    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    let local = p.scope_of(from);
    let &[(opened, at)] = local.opened.as_slice() else { return false };
    let Some(function) = local.parent.map(|scope| p.scope_of(scope)) else { return false };
    if p.extent != Extent::Whole
        || file.unsure
        || file.opened.iter().any(|&(_, site)| site != ARGUMENT_DEPENDENT)
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || local.kind != ScopeKind::Block
        || local.unsure
        || function.kind != ScopeKind::Function
        || !function.owner.is_some_and(|id| p.decl(id).scope == Program::FILE && p.decl(id).templates.is_empty())
        || parts.iter().any(|part| part.args.is_some() || part.at <= at || part.name.is_reserved())
    {
        return false;
    }
    let tokens = &p.tokens;
    let k = tokens.at_offset(at);
    let (Some(root), Some(first)) = (tokens.name(k + 2), parts.first()) else { return false };
    if tokens.name(k) != Some(Symbol::USING)
        || tokens.name(k + 1) != Some(Symbol::NAMESPACE)
        || file.named(first.name).next().is_some()
        || local.named(first.name).next().is_some()
        || typer.library.is_known_somewhere(tokens.names.text(first.name))
    {
        return false;
    }
    let (alias, ty) = match parts {
        [ty] if tokens.is(k + 3, Op::Scope) && tokens.is(k + 5, Op::Semicolon) => {
            let Some(name) = tokens.name(k + 4) else { return false };
            (name, ty)
        }
        [alias, ty] if tokens.is(k + 3, Op::Semicolon) => (alias.name, ty),
        _ => return false,
    };
    let after = if parts.len() == 1 { k + 6 } else { k + 4 };
    if tokens.get(after).at != first.at {
        return false;
    }
    let Found::Decl(owner) = p.find(&[root], false, from, at, &typer.library) else { return false };
    let space = p.decl(owner);
    let Some(inner) = space.inner else { return false };
    if space.kind != DeclKind::Namespace
        || space.scope != Program::FILE
        || space.flags.has(Flags::INLINE)
        || !file.named(root).eq([owner])
        || p.scope_of(inner).unsure
        || !p.scope_of(inner).opened.is_empty()
        || space.at >= at
    {
        return false;
    }
    let mut aliases = p.scope_of(inner).named(alias);
    let Some(id) = aliases.next() else { return false };
    let binding = p.decl(id);
    if aliases.next().is_some() || binding.kind != DeclKind::NamespaceAlias || binding.at >= at {
        return false;
    }
    let Some(TypeNode::Named { path, scope }) = binding.ty.map(|node| p.node(node)) else { return false };
    let Found::Decl(target) = p.find_path(path, scope, &typer.library) else { return false };
    let Some(target) = p.decl(target).inner else { return false };
    if opened != (if parts.len() == 1 { target } else { inner }) {
        return false;
    }
    let found = p.find(&[root, alias, ty.name], false, from, ty.at, &typer.library);
    if let Some(id) = called {
        let decl = p.decl(id);
        let ns = p.scope_of(target);
        return found == Found::Functions(vec![id])
            && ns.kind == ScopeKind::Namespace
            && !ns.unsure
            && ns.opened.is_empty()
            && !p.is_merged(target)
            && ns.named(ty.name).eq([id])
            && decl.scope == target
            && decl.at < binding.at
            && decl.kind == DeclKind::Function
            && decl.flags == Flags::default()
            && decl.live == Live::Always
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && decl.params.is_empty()
            && decl.constraint.is_none()
            && decl.body.is_some();
    }
    matches!(found, Found::Decl(id) if p.decl(id).scope == target && p.decl(id).at < at && typer.is_plain_class(id))
}

#[cfg(all(feature = "names", feature = "decl"))]
fn std_names(typer: &mut Typer) {
    use crate::model::types::Number;
    use crate::names::absent_from_std;

    let p = &typer.program;
    let file = p.scope_of(Program::FILE);
    if p.extent != Extent::Whole
        || file.unsure
        || !p.stuck.is_empty()
        || file.named(Symbol::STD).next().is_some()
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
    {
        return;
    }
    let directive = match file.opened.as_slice() {
        &[(space, at)] if p.scope_of(space).owner.is_some_and(|id| p.decl(id).name == Symbol::STD) => Some(at),
        _ => None,
    };
    let mut refused = Vec::new();
    for decl in &p.decls {
        if decl.live != Live::Always || !decl.templates.is_empty() {
            continue;
        }
        let Some(node) = decl.ty else { continue };
        if decl.kind == DeclKind::Using {
            let TypeNode::Named { path, scope } = p.node(node) else { continue };
            let [root, item] = p.path(path) else { continue };
            if root.name == Symbol::STD
                && root.args.is_none()
                && item.args.is_none()
                && p.scope_of(scope).kind == ScopeKind::Block
                && matches!(
                    p.find(&[root.name], false, scope, decl.at, &typer.library),
                    Found::Library(LibraryName::Namespace(_))
                )
                && absent_from_std(p.tokens.names.text(item.name))
                && !is_in_called_argument(typer, typer.token_of(decl))
            {
                refused.push((*item, &USING_NOTHING));
            }
            continue;
        }
        let Some(at) = directive else { continue };
        let home = p.scope_of(decl.scope);
        let plain = match decl.kind {
            DeclKind::Variable if home.kind == ScopeKind::Block => {
                let Some(scope) = home.parent.map(|id| p.scope_of(id)) else { continue };
                if scope.kind != ScopeKind::Function || !scope.owner.is_some_and(|id| p.decl(id).scope == Program::FILE)
                {
                    continue;
                }
                node
            }
            DeclKind::Parameter if home.owner.is_some_and(|id| p.decl(id).scope == Program::FILE) => {
                let TypeNode::Reference(inner, _) = p.node(node) else { continue };
                let TypeNode::Const(plain) = p.node(inner) else { continue };
                plain
            }
            DeclKind::Field
                if home.owner.is_some_and(|id| {
                    typer.is_plain_class(id) && p.decl(id).scope == Program::FILE && p.bases_of(id).is_empty()
                }) =>
            {
                node
            }
            _ => continue,
        };
        let TypeNode::Named { path, scope } = p.node(plain) else { continue };
        let &[part] = p.path(path) else { continue };
        let text = p.tokens.names.text(part.name);
        if part.at > at
            && !part.name.is_reserved()
            && !path.global
            && Number::named(text).is_none()
            && absent_from_std(text)
            && !typer.is_named_outside(part.name)
            && p.find_path(path, scope, &typer.library) == Found::Nothing
        {
            refused.push((part, &super::templates::UNKNOWN_FIELD));
        }
    }
    for (part, kind) in refused {
        typer.refuse_name(part.at, kind, part.name);
    }
}

fn local_collision(typer: &Typer, using: DeclId, found: DeclId) -> Option<u32> {
    let p = &typer.program;
    let import = p.decl(using);
    let block = p.scope_of(import.scope);
    let parent = p.scope_of(block.parent?);
    let function = p.decl(parent.owner?);
    let body = function.body?;
    let source = p.decl(found);
    let space = p.scope_of(source.scope);
    let file = p.scope_of(Program::FILE);
    let at = typer.token_of(import);
    if block.kind != ScopeKind::Block
        || parent.kind != ScopeKind::Function
        || function.scope != Program::FILE
        || function.kind != DeclKind::Function
        || function.live != Live::Always
        || !function.templates.is_empty()
        || function.arguments.is_some()
        || function.constraint.is_some()
        || !function.params.is_empty()
        || function.flags != Flags::default()
        || p.extent != Extent::Whole
        || !p.stuck.is_empty()
        || !p.unread.is_empty()
        || !file.named(Symbol::MAIN).any(|id| p.decl(id).body.is_some())
        || [block, parent, file].iter().any(|s| s.unsure || !s.opened.is_empty())
        || space.kind != ScopeKind::Namespace
        || space.parent != Some(Program::FILE)
        || p.is_merged(source.scope)
        || !space.named(import.name).eq([found])
        || import.live != Live::Always
        || source.at >= import.at
        || p.tokens.name(at.checked_sub(3)?) != Some(Symbol::USING)
        || !p.tokens.is(at + 1, Op::Semicolon)
        || typer.direct_statement(body, import.at)? != StmtKind::Quiet
    {
        return None;
    }
    let mut names = block.named(import.name);
    if names.next()? != using {
        return None;
    }
    let local = names.next()?;
    let variable = p.decl(local);
    let StmtKind::Local(list) = typer.direct_statement(body, variable.at)? else { return None };
    let number = |decl: &Decl| {
        let Init::Value(expr) = decl.init else { return None };
        let TypeNode::Named { path, .. } = p.node(decl.ty?) else { return None };
        let [part] = p.path(path) else { return None };
        let ty = Number::named(p.tokens.names.text(part.name))?;
        (decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && decl.flags == Flags::default()
            && decl.templates.is_empty()
            && !typer.is_qualified(decl)
            && !path.global
            && part.args.is_none()
            && ty.is_signed()
            && !ty.is_float()
            && p.tokens.names.text(part.name) == ty.text()
            && matches!(p.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_))))))
        .then_some(ty)
    };
    (names.next().is_none()
        && variable.at > import.at
        && variable.scope == import.scope
        && p.list::<DeclId>(list).eq([local])
        && number(source)? == number(variable)?)
    .then_some(variable.at)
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

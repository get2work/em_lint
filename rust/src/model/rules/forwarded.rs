use super::kinds;
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Live, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNode};
use crate::model::typer::Typer;
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::Symbol;

kinds! {
    BELOW "convert", "`{name}` is declared below this method, so a `T&&` parameter cannot take it here; declare it above or write `this->{name}`";
    OTHER_SPACE "convert", "`{name}` comes from another namespace, so a `T&&` parameter cannot take it here; write `{name2}`";
}

const FUNCTIONS: &[&str] = &["std::format", "std::make_pair", "std::make_tuple", "std::move"];
const MAKERS: &[&str] = &["std::make_shared", "std::make_unique"];
const METHODS: &[(&str, &str)] = &[("std::map", "emplace"), ("std::vector", "emplace_back")];

/// The type of `T&&` depends on what a bare name means, and the compiler asks before it has read all declarations.
pub(super) fn check(typer: &mut Typer, callee: ExprId, args: List) {
    for (k, arg) in typer.program.list::<ExprId>(args).collect::<Vec<_>>().into_iter().enumerate() {
        let Some((kind, parts)) = unknown_name(typer, arg).filter(|_| forwards(typer, callee, k)) else { continue };
        let span = typer.program.expr_span(arg);
        if !typer.reported_in(span.start, span.end) {
            typer.refuse(span.start, kind, parts);
            return;
        }
    }
}

fn unknown_name(typer: &mut Typer, arg: ExprId) -> Option<(&'static Kind, Parts)> {
    let ExprKind::Name { path, scope } = typer.program.expr_kind(arg) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    let Found::Decl(id) = typer.program.found(arg, &typer.library) else { return None };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    if path.global || part.args.is_some() || !is_asked(typer, ty) {
        return None;
    }
    let around = typer.program.scope_of(decl.scope);
    match decl.kind {
        DeclKind::Field if is_below(typer, &decl, scope, part.at) && !typer.is_enumerator_or_outside(decl.name) => {
            Some((&BELOW, super::named(decl.name)))
        }
        DeclKind::Variable if around.kind == ScopeKind::Namespace => {
            let is_named = around.owner.is_some_and(|owner| typer.program.decl(owner).name != Symbol::NONE);
            let is_part = typer.program.extent == Extent::Part;
            if is_part || !is_named || is_near(typer, decl.scope, scope) || !is_read_once(typer, scope) {
                return None;
            }
            if typer.library.has_enumerator(typer.program.tokens.names.text(decl.name)) {
                return None;
            }
            let full = typer.program.full_name(id);
            let names = [decl.name, typer.program.tokens.names.add(&full)];
            Some((&OTHER_SPACE, Parts { names, ..Parts::default() }))
        }
        _ => None,
    }
}

fn is_asked(typer: &Typer, ty: QTy) -> bool {
    match typer.types.kind(typer.types.referred(ty).0.id) {
        TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) | TyKind::Parameter(_) => true,
        TyKind::Array(element, _) => element.id == QTy::number(Number::Char).id,
        TyKind::Class(Owner::Library(k), _) => typer.library.type_name(k) == "std::string",
        _ => false,
    }
}

fn forwards(typer: &mut Typer, callee: ExprId, k: usize) -> bool {
    match typer.program.expr_kind(callee) {
        ExprKind::Member { base, path, arrow: false } => {
            let ty = typer.quiet(base).ty;
            let TyKind::Class(Owner::Library(class), _) = typer.types.kind(ty.id) else { return false };
            let &[part] = typer.program.path(path) else { return false };
            METHODS.contains(&(typer.library.type_name(class), typer.program.tokens.names.text(part.name)))
        }
        ExprKind::Name { path, .. } => {
            let explicit = typer.program.path(path).last().is_some_and(|part| part.args.is_some());
            match typer.program.found(callee, &typer.library) {
                Found::Library(LibraryName::Function(k)) => {
                    let names = if explicit { MAKERS } else { FUNCTIONS };
                    names.contains(&typer.library.function_name(k))
                }
                Found::Functions(list) if list.len() == 1 && !explicit => {
                    let function = typer.program.decl(list[0]);
                    let param = typer.program.list::<DeclId>(function.params).nth(k);
                    param.is_some_and(|param| is_deduced(typer, function, typer.program.decl(param)))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

fn is_deduced(typer: &Typer, function: &Decl, param: &Decl) -> bool {
    let Some(TypeNode::Reference(inner, Binding::Rvalue)) = param.ty.map(|ty| typer.program.node(ty)) else {
        return false;
    };
    match typer.program.node(inner) {
        TypeNode::Auto => true,
        TypeNode::Named { path, .. } => {
            let &[part] = typer.program.path(path) else { return false };
            let mut own = typer.program.list::<DeclId>(function.templates).map(|id| typer.program.decl(id));
            part.args.is_none() && own.any(|own| own.kind == DeclKind::TypeParameter && own.name == part.name)
        }
        _ => false,
    }
}

fn above(typer: &Typer, scope: ScopeId, kind: ScopeKind) -> impl Iterator<Item = Decl> + '_ {
    let scopes = std::iter::successors(Some(scope), |&scope| typer.program.scope_of(scope).parent);
    let of_kind = scopes.map(|scope| typer.program.scope_of(scope)).filter(move |scope| scope.kind == kind);
    of_kind.filter_map(|scope| scope.owner).map(|owner| *typer.program.decl(owner))
}

fn is_near(typer: &Typer, space: ScopeId, from: ScopeId) -> bool {
    let first = |scope| above(typer, scope, ScopeKind::Namespace).last().map(|space| space.name);
    first(space) == first(from)
}

fn is_read_once(typer: &Typer, scope: ScopeId) -> bool {
    above(typer, scope, ScopeKind::Function).all(|decl| decl.live == Live::Always && decl.templates.is_empty())
}

/// A body outside of the class counts from the place of its declaration inside.
fn is_below(typer: &Typer, field: &Decl, scope: ScopeId, at: u32) -> bool {
    let mut lambdas = Vec::new();
    let method = above(typer, scope, ScopeKind::Function).find(|decl| {
        let is_lambda = decl.kind == DeclKind::Lambda;
        lambdas.extend(is_lambda.then_some(decl.live));
        !is_lambda
    });
    let Some(method) = method else { return false };
    let in_body = method.body.is_some_and(|body| typer.program.stmts[body.0 as usize].1.start <= at);
    if !in_body || !method.templates.is_empty() || lambdas.iter().any(|&live| live != method.live) {
        return false;
    }
    if !typer.is_qualified(&method) {
        return method.scope == field.scope && field.at > at;
    }
    let inside = typer.program.scope_of(field.scope).named(method.name).map(|id| typer.program.decl(id));
    let mut declared = inside.filter(|decl| decl.flags.has(Flags::FORWARD)).peekable();
    declared.peek().is_some() && declared.all(|decl| decl.at < field.at)
}

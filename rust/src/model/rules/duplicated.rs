use super::copies::{How, COPIED};
use super::typed;
use crate::model::library::LibraryName;
use crate::model::program::{DeclId, DeclKind, Flags, Found, Init};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNodeId};
use crate::model::typer::{Answer, Typer};
use crate::model::types::{Binding, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const LISTS: &[&str] = &["std::array", "std::deque", "std::list", "std::vector"];
const MAPS: &[&str] = &["std::map", "std::unordered_map"];
/// Container, method and number of arguments.
const FILLING: &[(&str, &str, usize)] = &[
    ("std::deque", "push_back", 1),
    ("std::deque", "push_front", 1),
    ("std::list", "push_back", 1),
    ("std::list", "push_front", 1),
    ("std::map", "emplace", 2),
    ("std::queue", "push", 1),
    ("std::stack", "push", 1),
    ("std::unordered_map", "emplace", 2),
    ("std::vector", "emplace_back", 1),
    ("std::vector", "insert", 2),
];

impl Typer {
    fn is_uncopied(&mut self, ty: QTy) -> bool {
        !self.is_open(ty) && matches!(self.no_copy(ty, How::Copy), Answer::Yes(_))
    }

    fn refuse_copy(&mut self, at: u32, ty: QTy) {
        if !self.reported_in(at, at) {
            self.refuse(at, &COPIED, typed(ty.without_const(), Symbol::NONE));
        }
    }

    fn library_parts(&self, ty: QTy) -> Option<(&'static str, Vec<QTy>)> {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(ty.id) else { return None };
        let args = self.types.args(args).to_vec();
        (!args.is_empty()).then(|| (self.library.type_name(k), args))
    }

    fn copy_into_optional(&mut self, to: QTy, value: ExprId) {
        if let Some(("std::optional", args)) = self.library_parts(to) {
            self.check_copy(value, args[0]);
        }
    }
}

pub(super) fn looped(typer: &mut Typer, locals: List, bindings: bool, range: ExprId) {
    let Some(first) = typer.program.list::<DeclId>(locals).next() else { return };
    let decl = *typer.program.decl(first);
    let list = typer.quiet(range).ty;
    let list = typer.types.referred(list).0;
    let Some((name, args)) = typer.library_parts(list) else { return };
    if typer.is_open(list) {
        return;
    }
    let declared = typer.declared(first);
    let is_value = if bindings {
        let tokens = &typer.program.tokens;
        let k = tokens.at_offset(decl.at);
        k > 1 && tokens.is(k - 1, Op::OpenBracket) && tokens.name(k - 2) == Some(Symbol::AUTO)
    } else {
        matches!(typer.types.kind(declared.id), TyKind::Class(..))
    };
    if !is_value {
        return;
    }
    if LISTS.contains(&name) {
        let element = args[0];
        if !bindings && element.id == declared.id && typer.is_uncopied(element) {
            typer.refuse_copy(decl.at, element);
        }
    } else if MAPS.contains(&name)
        && (bindings || typer.library_parts(declared).is_some_and(|one| one.0 == "std::pair"))
    {
        if let Some(part) = args.into_iter().take(2).find(|&part| typer.is_uncopied(part)) {
            typer.refuse_copy(decl.at, part);
        }
    }
}

pub(super) fn variable(typer: &mut Typer, id: DeclId) {
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    match decl.init {
        Init::Value(value) => typer.copy_into_optional(ty, value),
        Init::Paren(args) => constructed(typer, ty, args, decl.at),
        _ => {}
    }
}

pub(super) fn constructed(typer: &mut Typer, ty: QTy, args: List, at: u32) {
    let values: Vec<ExprId> = typer.program.list(args).collect();
    let Some((name, given)) = typer.library_parts(ty) else { return };
    match (name, &values[..]) {
        ("std::vector", &[count]) => {
            let is_count = matches!(typer.quiet(count).ty.id, id if matches!(typer.types.kind(id), TyKind::Number(_)));
            if is_count && typer.is_immovable(given[0]) {
                typer.refuse_copy(at, given[0]);
            }
        }
        ("std::vector", &[_, value]) => typer.check_copy(value, given[0]),
        ("std::pair", &[first, second]) => {
            typer.check_copy(first, given[0]);
            typer.check_copy(second, given[1]);
        }
        ("std::optional", &[value]) => typer.check_copy(value, given[0]),
        _ => {}
    }
}

pub(super) fn filled(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Member { base, path, .. } = typer.program.expr_kind(callee) else { return };
    let Some(part) = typer.program.path(path).last().copied() else { return };
    let method = typer.program.tokens.names.text(part.name).to_string();
    let is_insert = method == "insert" && args.len() == 1;
    if !is_insert && !FILLING.iter().any(|one| one.1 == method && one.2 == args.len()) {
        return;
    }
    let list = typer.quiet(base).ty;
    let list = typer.types.referred(list).0;
    let Some((name, given)) = typer.library_parts(list) else { return };
    let mut values: Vec<ExprId> = typer.program.list(args).collect();
    if is_insert {
        let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(values[0]) else { return };
        if !MAPS.contains(&name) || items.len() != 2 {
            return;
        }
        values = typer.program.list(items).collect();
    } else if !FILLING.contains(&(name, &method, args.len())) {
        return;
    }
    if MAPS.contains(&name) {
        for (value, ty) in values.into_iter().zip(given) {
            typer.check_copy(value, ty);
        }
    } else if let Some(&value) = values.last() {
        typer.check_copy(value, given[0]);
    }
}

pub(super) fn made(typer: &mut Typer, name: LibraryName, callee: ExprId, args: List) {
    let LibraryName::Function(k) = name else { return };
    let values: Vec<ExprId> = typer.program.list(args).collect();
    match (typer.library.function_name(k), &values[..]) {
        ("std::make_shared" | "std::make_unique", &[value]) => {
            let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
            let written = typer.program.path(path).last().and_then(|part| part.args).filter(|args| args.len() == 1);
            let Some(node) = written.and_then(|args| typer.program.list::<TypeNodeId>(args).next()) else { return };
            let ty = typer.resolve(node);
            typer.check_copy(value, ty);
        }
        ("std::make_pair", &[_, _]) => {
            for value in values {
                let ty = typer.quiet(value).ty;
                typer.check_copy(value, ty.without_const());
            }
        }
        _ => {}
    }
}

pub(super) fn handed(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    let values: Vec<ExprId> = typer.program.list(args).collect();
    let is_class = |typer: &mut Typer, value: ExprId| {
        let ty = typer.quiet(value).ty;
        matches!(typer.types.kind(ty.id), TyKind::Class(..))
    };
    if typer.program.path(path).last().is_none_or(|part| part.args.is_some())
        || !values.iter().any(|&value| is_class(typer, value))
    {
        return;
    }
    let params: Vec<QTy> = match typer.program.found(callee, &typer.library) {
        Found::Functions(list) => {
            let [only] = list[..] else { return };
            let decl = *typer.program.decl(only);
            let params: Vec<DeclId> = typer.program.list(decl.params).collect();
            if decl.templates.is_empty() || params.iter().any(|&id| typer.program.decl(id).flags.has(Flags::PACK)) {
                return;
            }
            params.into_iter().map(|id| typer.declared(id)).collect()
        }
        Found::Decl(id) if matches!(typer.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter) => {
            let object = typer.quiet(callee);
            let Answer::Yes(own) = typer.callable(&object) else { return };
            let ([one], true) = (&own.list[..], own.complete) else { return };
            typer.types.signature(one.signature).params.to_vec()
        }
        _ => return,
    };
    if params.len() != values.len() {
        return;
    }
    for (param, value) in params.into_iter().zip(values) {
        match typer.types.kind(param.id) {
            TyKind::Parameter(_) => {
                let ty = typer.quiet(value).ty;
                typer.check_copy(value, ty.without_const());
            }
            TyKind::Class(..) => typer.check_copy(value, param),
            _ => {}
        }
    }
}

pub(super) fn assigned(typer: &mut Typer, target: ExprId, value: ExprId) {
    let ty = typer.quiet(target).ty;
    typer.copy_into_optional(ty, value);
}

/// `return scenes[0];` where the function gives a `Scene`.
pub(super) fn returned(typer: &mut Typer, function: DeclId, value: ExprId) {
    if typer.program.decl(function).kind != DeclKind::Function {
        return;
    }
    let ty = typer.declared(function);
    if !matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Script(_), _)) {
        return;
    }
    let lives_on = match typer.program.expr_kind(value) {
        ExprKind::Member { .. } | ExprKind::Index { .. } | ExprKind::Call { .. } => true,
        ExprKind::Unary { op: Op::Star, .. } => true,
        ExprKind::Name { .. } => {
            let Found::Decl(id) = typer.program.found(value, &typer.library) else { return };
            let decl = *typer.program.decl(id);
            let own = typer.declared(id);
            match decl.kind {
                DeclKind::Parameter => typer.types.referred(own).1 == Some(Binding::Lvalue),
                DeclKind::Field => !typer.plain_class(ty).is_some_and(|class| typer.moves_itself(class)),
                _ => false,
            }
        }
        _ => false,
    };
    if lives_on {
        typer.check_copy(value, ty);
    }
}

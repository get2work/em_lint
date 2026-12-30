use super::copies::{How, ASSIGNED, COPIED};
use super::typed;
use crate::model::library::LibraryName;
use crate::model::program::{DeclId, DeclKind, Flags, Found, Init, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNodeId};
use crate::model::typer::{Answer, Call, Choice, Init as HowGiven, Place, Typer};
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
    let is_value =
        if bindings { binds_value(typer, first) } else { matches!(typer.types.kind(declared.id), TyKind::Class(..)) };
    if !is_value {
        return;
    }
    if LISTS.contains(&name) {
        let element = args[0];
        if (bindings || element.id == declared.id) && typer.is_uncopied(element) {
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

fn binds_value(typer: &Typer, first: DeclId) -> bool {
    let tokens = &typer.program.tokens;
    let k = tokens.at_offset(typer.program.decl(first).at);
    k > 1 && tokens.is(k - 1, Op::OpenBracket) && tokens.name(k - 2) == Some(Symbol::AUTO)
}

pub(super) fn binding(typer: &mut Typer, locals: List, value: ExprId) {
    let Some(first) = typer.program.list::<DeclId>(locals).next() else { return };
    if binds_value(typer, first) && matches!(typer.program.expr_kind(value), ExprKind::Name { .. }) {
        let ty = typer.quiet(value).ty;
        typer.check_copy(value, ty);
    }
}

pub(super) fn variable(typer: &mut Typer, id: DeclId) {
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    match decl.init {
        Init::Value(value) | Init::Braces(value) => {
            if let ExprKind::Braces { items, designated } = typer.program.expr_kind(value) {
                if designated {
                    script_init(typer, ty, items, true, true);
                } else {
                    constructed(typer, ty, items, decl.at, true);
                }
            } else {
                if let TyKind::Closure(lambda) = typer.types.kind(ty.id) {
                    if matches!(typer.program.expr_kind(value), ExprKind::Name { .. })
                        && typer.quiet(value).ty.id == ty.id
                    {
                        let captures = typer.program.decl(lambda).inits;
                        for capture in typer.program.list::<ExprId>(captures).collect::<Vec<_>>() {
                            if let ExprKind::Capture { by_reference: false, value: Some(source), .. } =
                                typer.program.expr_kind(capture)
                            {
                                let held = typer.quiet(source).ty;
                                if typer.is_immovable(held) {
                                    typer.refuse_copy(typer.start(value), held);
                                    break;
                                }
                            }
                        }
                    }
                }
                typer.copy_into_optional(ty, value);
            }
        }
        Init::Paren(args) => constructed(typer, ty, args, decl.at, false),
        _ => {}
    }
}

fn constructed(typer: &mut Typer, ty: QTy, args: List, at: u32, braces: bool) {
    let Some((name, given)) = typer.library_parts(ty) else {
        return script_init(typer, ty, args, braces, false);
    };
    let values: Vec<ExprId> = typer.program.list(args).collect();
    match (name, &values[..]) {
        ("std::vector", &[count]) if !braces => {
            let is_count = matches!(typer.quiet(count).ty.id, id if matches!(typer.types.kind(id), TyKind::Number(_)));
            if is_count && typer.is_immovable(given[0]) {
                typer.refuse_copy(at, given[0]);
            }
        }
        ("std::vector", &[_, value]) if !braces => typer.check_copy(value, given[0]),
        ("std::pair", &[first, second]) if given.len() == 2 => {
            typer.check_copy(first, given[0]);
            typer.check_copy(second, given[1]);
        }
        ("std::optional", &[value]) => typer.check_copy(value, given[0]),
        _ => {}
    }
}

pub(super) fn script_init(typer: &mut Typer, ty: QTy, args: List, braces: bool, designated: bool) {
    let Some(class) = typer.plain_class(ty).filter(|&id| typer.is_plain_class(id)) else { return };
    if args.is_empty() || !typer.program.bases_of(class).is_empty() || typer.program.decl(class).flags.has(Flags::UNION)
    {
        return;
    }
    let mut fields = Vec::new();
    let mut constructor = None;
    for member in typer.members_of(class) {
        let decl = *typer.program.decl(member);
        match decl.kind {
            DeclKind::Using | DeclKind::Unsure => return,
            DeclKind::Constructor => {
                if constructor.is_some()
                    || !decl.templates.is_empty()
                    || decl.constraint.is_some()
                    || decl.flags.has(Flags::VARIADIC)
                    || decl.body.is_none()
                    || args.len() != decl.params.len()
                {
                    return;
                }
                constructor = Some(decl.params);
            }
            DeclKind::Field if !decl.flags.has(Flags::STATIC) => fields.push(member),
            _ => {}
        }
    }
    if let Some(params) = constructor {
        if designated {
            return;
        }
        fields = typer.program.list(params).collect();
    } else if !braces {
        return;
    }
    for (k, arg) in typer.program.list::<ExprId>(args).collect::<Vec<_>>().into_iter().enumerate() {
        let (field, value) = if let ExprKind::Designated { name, value } = typer.program.expr_kind(arg) {
            let &[id] = &typer.members_named(class, name)[..] else { return };
            if !fields.contains(&id) {
                return;
            }
            (id, value)
        } else {
            let Some(&id) = fields.get(k).filter(|_| !designated) else { return };
            (id, arg)
        };
        let wanted = typer.declared(field);
        if wanted.id != ty.id {
            typer.check_copy(value, wanted);
        }
    }
}

pub(super) fn filled(typer: &mut Typer, callee: ExprId, args: List) {
    let ExprKind::Member { base, path, arrow } = typer.program.expr_kind(callee) else { return };
    let Some(part) = typer.program.path(path).last().copied() else { return };
    let method = typer.program.tokens.names.text(part.name).to_string();
    if matches!((method.as_str(), args.len()), ("insert", 3) | ("try_emplace" | "insert_or_assign", 2)) {
        if !arrow && part.args.is_none() && typer.program.path(path).len() == 1 && typer.local_object(base) {
            inserted(typer, base, &method, args);
        }
        return;
    }
    let is_insert = method == "insert" && args.len() == 1;
    let erase = method == "erase" && args.len() == 1;
    if !is_insert && !erase && !FILLING.iter().any(|one| one.1 == method && one.2 == args.len()) {
        return;
    }
    let list = typer.quiet(base).ty;
    let list = typer.types.referred(list).0;
    let Some((name, given)) = typer.library_parts(list) else { return };
    let mut values: Vec<ExprId> = typer.program.list(args).collect();
    if name == "std::vector" && (erase || method == "insert" && values.len() == 2) && !list.constant {
        let position = typer.quiet(values[0]);
        let shifts = erase || {
            let value = typer.quiet(values[1]);
            value.place == Place::Temporary && value.ty == given[0]
        };
        if shifts && matches!(typer.library_parts(position.ty), Some(("std::vector_iterator", parts)) if parts == given)
        {
            typer.check_relocation(given[0], typer.start(callee), false);
        }
    }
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

fn inserted(typer: &mut Typer, base: ExprId, method: &str, args: List) {
    let list = typer.quiet(base).ty;
    if list.constant || typer.is_open(list) {
        return;
    }
    let Some((name, given)) = typer.library_parts(list) else { return };
    let values: Vec<ExprId> = typer.program.list(args).collect();
    match (name, method, &given[..], &values[..]) {
        ("std::vector", "insert", &[element], &[position, first, last]) => {
            if typer.implicit_copy_field(element, "std::unique_ptr").is_none() {
                return;
            }
            let iter = typer.quiet(first).ty;
            if matches!(typer.library_parts(iter), Some(("std::vector_iterator", parts)) if parts == given)
                && typer.quiet(position).ty == iter
                && typer.quiet(last).ty == iter
            {
                typer.refuse_copy(typer.start(first), element);
            }
        }
        ("std::map", "try_emplace" | "insert_or_assign", &[key, element], &[k, value]) => {
            if !typer.local_object(value) || typer.quiet(k).ty.id != key.id {
                return;
            }
            let source = typer.quiet(value);
            if source.ty.id != element.id || source.place != Place::Object {
                return;
            }
            let Some(field) = typer.implicit_copy_field(element, "std::unique_ptr") else { return };
            let at = typer.start(value);
            if method == "try_emplace" {
                typer.refuse_copy(at, element);
            } else if matches!(typer.no_copy(element, How::Assign), Answer::Yes(name) if name == field)
                && !typer.reported_in(at, at)
            {
                typer.refuse(at, &ASSIGNED, typed(element, field));
            }
        }
        _ => {}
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
            script_init(typer, ty, args, false, false);
        }
        (operation @ ("std::swap" | "std::sort"), &[first, last, ref rest @ ..]) => {
            let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
            let [_, part] = typer.program.path(path) else { return };
            if part.args.is_some() || rest.len() > 1 {
                return;
            }
            let (a, b) = (typer.quiet(first), typer.quiet(last));
            if a.ty != b.ty || a.ty.constant {
                return;
            }
            let ty = if operation == "std::swap" {
                if !rest.is_empty() || a.place != Place::Object || b.place != Place::Object {
                    return;
                }
                a.ty
            } else {
                let Some(("std::vector_iterator", parts)) = typer.library_parts(a.ty) else { return };
                parts[0]
            };
            typer.check_relocation(ty, typer.start(callee), true);
        }
        ("std::make_tuple", _) => {
            let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
            if matches!(typer.program.path(path), [space, part] if space.name == Symbol::STD && part.args.is_none()) {
                for value in values {
                    if typer.local_object(value) {
                        let ty = typer.quiet(value).ty;
                        if typer.implicit_copy_field(ty, "std::unique_ptr").is_some() {
                            typer.check_copy(value, ty);
                        }
                    }
                }
            }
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
    if let ExprKind::Member { base, path, arrow: false } = typer.program.expr_kind(callee) {
        let &[part] = typer.program.path(path) else { return };
        if part.args.is_some() || args.len() != 1 {
            return;
        }
        let object = typer.quiet(base);
        let Some(class) = typer.plain_class(object.ty).filter(|&id| typer.is_plain_class(id)) else { return };
        if !typer.program.bases_of(class).is_empty() {
            return;
        }
        let members = typer.members_named(class, part.name);
        if members.len() < 2
            || members.iter().any(|&id| {
                let decl = typer.program.decl(id);
                decl.kind != DeclKind::Function
                    || !decl.templates.is_empty()
                    || decl.constraint.is_some()
                    || decl.flags.has(Flags::VARIADIC)
                    || decl.params.len() != 1
                    || typer.returns_several(id)
            })
        {
            return;
        }
        let value = ExprId(typer.program.lists[args.start as usize]);
        let argument = typer.quiet(value);
        if argument.place != Place::Object || !typer.is_uncopied(argument.ty) {
            return;
        }
        let set = typer.candidates(&members, &[]);
        if !set.complete {
            return;
        }
        let call = Call { object: Some(&object), explicit: &[], args: &[argument], how: HowGiven::Argument };
        if let Choice::One { candidate, .. } = typer.choose(&set, call) {
            if let [param] = typer.types.signature(candidate.signature).params[..] {
                typer.check_copy(value, param);
            }
        }
        return;
    }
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
            typer.deduced_copy(only, &values);
            params.into_iter().map(|id| typer.declared(id)).collect()
        }
        Found::Decl(id) if typer.is_plain_class(id) => {
            let ty = typer.type_of_class(id);
            return script_init(typer, ty, args, false, false);
        }
        Found::Decl(id) if matches!(typer.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter) => {
            let object = typer.quiet(callee);
            if let TyKind::Closure(id) = typer.types.kind(object.ty.id) {
                typer.deduced_copy(id, &values);
            }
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
    let decl = *typer.program.decl(function);
    let ty = match decl.kind {
        DeclKind::Function => typer.declared(function),
        DeclKind::Lambda => {
            let Some(node) = decl.ty else { return };
            typer.resolve(node)
        }
        _ => return,
    };
    if !matches!(typer.types.kind(ty.id), TyKind::Class(Owner::Script(_), _)) {
        if matches!(typer.program.expr_kind(value), ExprKind::Name { .. }) {
            if let Found::Decl(id) = typer.program.found(value, &typer.library) {
                let own = typer.declared(id);
                if typer.types.referred(own).1 == Some(Binding::Lvalue) {
                    typer.copy_into_optional(ty, value);
                }
            }
        }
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
                DeclKind::Variable => {
                    decl.flags.has(Flags::STATIC)
                        || matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace)
                        || typer.types.referred(own).1 == Some(Binding::Lvalue)
                }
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

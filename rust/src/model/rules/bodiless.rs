use super::kinds;
use crate::base::{in_span, merge_spans, span_index, HashMap, HashSet, SpanIndex};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, StmtKind};
use crate::model::typer::{Call, Choice, Init as How, Place, Typer, Value};
use crate::model::types::{Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const RULE: &str = "undeclared";

kinds! {
    CONSTRUCTOR RULE, "the constructor of {type} for this object is declared but never defined";
    DESTRUCTOR RULE, "the destructor of {type} is declared but never defined";
    OPERATOR RULE, "`{name}` for {type} is declared but never defined";
    CONVERSION RULE, "the conversion of {type} to another type is declared but never defined";
    VIRTUAL RULE, "the virtual method `{name}` of {type} is declared but never defined";
    CALL RULE, "`{name}` is declared but never defined for these argument types";
    ADDRESS RULE, "`{name}` has no address, because it is declared but never defined";
}

struct Function {
    start: u32,
    end: u32,
    is_free: bool,
    instantiated: bool,
    outer: Option<usize>,
}

struct Bodies {
    open: HashSet<DeclId>,
    functions: Vec<Function>,
    templates: SpanIndex,
}

impl Bodies {
    fn new(open: HashSet<DeclId>, mut functions: Vec<Function>, templates: &[(u32, u32)]) -> Bodies {
        functions.sort_by_key(|one| (one.start, std::cmp::Reverse(one.end)));
        let mut around: Vec<usize> = Vec::new();
        for k in 0..functions.len() {
            while around.last().is_some_and(|&last| functions[last].end <= functions[k].start) {
                around.pop();
            }
            functions[k].outer = around.last().copied();
            around.push(k);
        }
        let templates = merge_spans(templates.iter().map(|&(start, end)| (start as usize, end as usize)));
        Bodies { open, functions, templates: span_index(templates) }
    }

    fn is_live(&self, at: u32) -> bool {
        self.around(at).is_some_and(|body| body.instantiated || !self.is_in_template(at))
    }

    fn is_in_template(&self, at: u32) -> bool {
        in_span(&self.templates, at as usize)
    }

    fn around(&self, at: u32) -> Option<&Function> {
        let last = self.functions.partition_point(|one| one.start <= at).checked_sub(1);
        let mut all = std::iter::successors(last, |&k| self.functions[k].outer).map(|k| &self.functions[k]);
        all.find(|one| at < one.end)
    }
}

/// In a complete program the compiler looks for the body of everything it calls, except from unused class templates.
pub(super) fn check(typer: &mut Typer) {
    let main = typer.program.tokens.names.find("main");
    let has_main = main.is_some_and(|name| typer.program.scope_of(Program::FILE).named(name).next().is_some());
    if !has_main || typer.program.extent != Extent::Whole || !typer.is_whole() || !typer.program.unread.is_empty() {
        return;
    }
    let open = without_body(typer);
    if open.is_empty() {
        return;
    }
    let instances = typer.instantiated();
    let functions = typer.all_decls().filter_map(|id| {
        let decl = typer.program.decl(id);
        let body = decl.body?;
        let instantiated = instances.binary_search(&id).is_ok() && plain_template(typer, decl, body);
        if decl.kind == DeclKind::Lambda || decl.live != Live::Always && !instantiated {
            return None;
        }
        let span = typer.program.stmts[body.0 as usize].1;
        let scope = typer.program.scope_of(decl.scope);
        let is_free = scope.kind != ScopeKind::Class;
        let is_special = |class: DeclId| typer.program.decl(class).arguments.is_some();
        (is_free || !scope.owner.is_some_and(is_special)).then_some(Function {
            start: decl.at,
            end: span.end,
            is_free,
            instantiated,
            outer: None,
        })
    });
    let bodies = Bodies::new(open, functions.collect(), &typer.template_spans());
    objects(typer, &bodies);
    parts_of_classes(typer, &bodies);
    for k in 0..typer.program.exprs.len() as u32 {
        let expr = ExprId(k);
        if bodies.is_live(typer.start(expr)) {
            expression(typer, &bodies, expr);
        }
    }
    addresses(typer, &bodies);
}

fn plain_template(typer: &Typer, decl: &Decl, body: crate::model::syntax::StmtId) -> bool {
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return false };
    decl.scope == Program::FILE
        && decl.kind == DeclKind::Function
        && !decl.templates.is_empty()
        && decl.constraint.is_none()
        && typer.program.scope_of(Program::FILE).named(decl.name).count() == 1
        && typer.program.list(list).all(|stmt| matches!(typer.program.stmt_kind(stmt), StmtKind::Local(_)))
}

fn without_body(typer: &mut Typer) -> HashSet<DeclId> {
    let mut defined: HashMap<(ScopeId, Symbol, usize), Vec<DeclId>> = HashMap::default();
    let mut forward = Vec::new();
    for id in typer.all_decls() {
        let decl = typer.program.decl(id);
        let is_special = matches!(
            decl.kind,
            DeclKind::Constructor | DeclKind::Destructor | DeclKind::Conversion | DeclKind::Operator(_)
        );
        if !is_special && decl.kind != DeclKind::Function {
            continue;
        }
        if decl.flags.has(Flags::FORWARD) && !typer.is_qualified(decl) {
            forward.push(id);
        } else {
            defined.entry((decl.scope, decl.name, decl.params.len())).or_default().push(id);
        }
    }
    forward.retain(|&id| may_be_called(typer, id));
    let mut open = HashSet::default();
    for id in forward {
        let decl = *typer.program.decl(id);
        let others = defined.get(&(decl.scope, decl.name, decl.params.len())).cloned().unwrap_or_default();
        if others.into_iter().all(|other| typer.same_parameters(id, other) == Some(false)) {
            open.insert(id);
        }
    }
    open
}

fn may_be_called(typer: &Typer, id: DeclId) -> bool {
    let decl = typer.program.decl(id);
    let without = [Flags::DELETED, Flags::DEFAULTED, Flags::PURE, Flags::FRIEND, Flags::EXTERN, Flags::SPECIALIZED];
    if decl.live != Live::Always
        || !decl.templates.is_empty()
        || decl.constraint.is_some()
        || without.iter().any(|&flag| decl.flags.has(flag))
        || has_attribute(typer, decl)
    {
        return false;
    }
    let scope = typer.program.scope_of(decl.scope);
    match scope.kind {
        ScopeKind::Class => scope.owner.is_some_and(|class| typer.is_plain_class(class)),
        ScopeKind::File | ScopeKind::Namespace => {
            let name = typer.program.tokens.names.text(decl.name);
            matches!(decl.kind, DeclKind::Operator(_)) || !typer.library.has_function(name)
        }
        _ => false,
    }
}

fn has_attribute(typer: &Typer, decl: &Decl) -> bool {
    let tokens = &typer.program.tokens;
    let head = typer.head_of(decl);
    let before = head.checked_sub(1).map_or(0, |k| tokens.get(k).end);
    let end = tokens.get(typer.token_of(decl)).at;
    tokens.source.get(before as usize..end as usize).is_none_or(|text| text.contains("[["))
}

fn class_of(typer: &Typer, mut ty: QTy) -> Option<(DeclId, QTy)> {
    while let TyKind::Array(of, _) = typer.types.kind(ty.id) {
        ty = of;
    }
    Some((typer.plain_class(ty)?, ty.without_const()))
}

fn refuse(typer: &mut Typer, at: u32, kind: &'static Kind, name: Symbol, ty: QTy) {
    typer.refuse(at, kind, Parts { names: [name; 2], types: [Some(ty), None], ..Parts::default() });
}

fn without_destructor(typer: &Typer, bodies: &Bodies, class: DeclId) -> bool {
    typer.members_named(class, Symbol::DESTRUCTOR).iter().any(|id| bodies.open.contains(id))
}

fn chosen(typer: &mut Typer, set: &Overloads, args: &[Value], bodies: &Bodies) -> Option<DeclId> {
    if !set.list.iter().any(|one| one.decl.is_some_and(|id| bodies.open.contains(&id))) {
        return None;
    }
    match typer.choose(set, Call { object: None, explicit: &[], args, how: How::Argument }) {
        Choice::One { candidate, .. } => candidate.decl.filter(|id| bodies.open.contains(id)),
        _ => None,
    }
}

/// `S b = a;` of a class without a copy constructor of its own uses no other constructor.
fn builds(typer: &mut Typer, bodies: &Bodies, ty: QTy, args: &[Value]) -> bool {
    let set = typer.constructors(ty);
    let Some(id) = chosen(typer, &set, args, bodies) else { return false };
    let [one] = args else { return true };
    if !matches!(typer.types.kind(one.ty.id), TyKind::Class(..) | TyKind::Unknown | TyKind::Braces(_)) {
        return true;
    }
    let params: Vec<DeclId> = typer.program.list(typer.program.decl(id).params).collect();
    let param = params.first().map_or(QTy::UNKNOWN, |&param| typer.declared(param));
    one.place == Place::Object && typer.types.referred(param).0.id == one.ty.id
}

fn plain_values(typer: &mut Typer, args: List) -> Option<Vec<Value>> {
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let is_plain = |&arg: &ExprId| {
        !matches!(
            typer.program.expr_kind(arg),
            ExprKind::Braces { .. } | ExprKind::Expand(_) | ExprKind::Designated { .. }
        )
    };
    if !args.iter().all(is_plain) {
        return None;
    }
    Some(args.into_iter().map(|arg| typer.quiet(arg)).collect())
}

fn initial_values(typer: &mut Typer, init: Init) -> Option<Vec<Value>> {
    match init {
        Init::None => Some(Vec::new()),
        Init::Paren(args) => plain_values(typer, args),
        Init::Braces(value) => match typer.program.expr_kind(value) {
            ExprKind::Braces { items, designated: false } => plain_values(typer, items),
            _ => None,
        },
        Init::Value(value) => {
            let value = typer.quiet(value);
            let is_plain = matches!(
                typer.types.kind(value.ty.id),
                TyKind::Number(_) | TyKind::Pointer(_) | TyKind::Array(..) | TyKind::Enum(_)
            );
            Some(vec![value]).filter(|_| is_plain || value.place == Place::Object)
        }
    }
}

fn objects(typer: &mut Typer, bodies: &Bodies) {
    let mut locals: Vec<DeclId> = Vec::new();
    for (stmt, _) in &typer.program.stmts {
        if let StmtKind::Local(list) = *stmt {
            locals.extend(typer.program.list::<DeclId>(list));
        }
    }
    let functions = typer.program.decls.iter().filter(|decl| decl.live == Live::Always && decl.body.is_some());
    let params: Vec<DeclId> = functions.flat_map(|decl| typer.program.list::<DeclId>(decl.params)).collect();
    for (id, is_param) in locals.into_iter().map(|id| (id, false)).chain(params.into_iter().map(|id| (id, true))) {
        let decl = *typer.program.decl(id);
        let is_kind = decl.kind == if is_param { DeclKind::Parameter } else { DeclKind::Variable };
        if !is_kind || decl.flags.has(Flags::EXTERN) || !bodies.is_live(decl.at) {
            continue;
        }
        let ty = typer.declared(id);
        let Some((class, ty)) = class_of(typer, ty) else {
            holder(typer, bodies, &decl, ty);
            continue;
        };
        if !is_param {
            let built = initial_values(typer, decl.init).is_some_and(|args| builds(typer, bodies, ty, &args));
            if built {
                refuse(typer, decl.at, &CONSTRUCTOR, decl.name, ty);
                continue;
            }
        }
        object(typer, bodies, decl.at, class, ty);
    }
}

fn object(typer: &mut Typer, bodies: &Bodies, at: u32, class: DeclId, ty: QTy) {
    if without_destructor(typer, bodies, class) {
        refuse(typer, at, &DESTRUCTOR, Symbol::NONE, ty);
    } else if bodies.around(at).is_some_and(|function| function.is_free) {
        if let Some(name) = without_method(typer, bodies, class) {
            refuse(typer, at, &VIRTUAL, name, ty);
        }
    }
}

fn holder(typer: &mut Typer, bodies: &Bodies, decl: &Decl, ty: QTy) {
    if let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) {
        if matches!(typer.library.type_name(k), "std::vector" | "std::optional") {
            let Some(&of) = typer.types.args(args).first() else { return };
            let Some((class, of)) = class_of(typer, of) else { return };
            if without_destructor(typer, bodies, class) {
                refuse(typer, decl.at, &DESTRUCTOR, Symbol::NONE, of);
            }
        }
        return;
    }
    if let (TyKind::Number(_), Init::Value(value)) = (typer.types.kind(ty.id), decl.init) {
        converted(typer, bodies, value);
    }
}

fn converted(typer: &mut Typer, bodies: &Bodies, expr: ExprId) {
    let value = typer.quiet(expr);
    let Some((_, ty)) = class_of(typer, value.ty) else { return };
    let set = typer.conversions(ty);
    if let ([one], true) = (&set.list[..], set.complete) {
        if one.decl.is_some_and(|id| bodies.open.contains(&id)) {
            refuse(typer, typer.start(expr), &CONVERSION, Symbol::NONE, ty);
        }
    }
}

/// The methods of a base count unless the class has one of the same name.
fn without_method(typer: &mut Typer, bodies: &Bodies, class: DeclId) -> Option<Symbol> {
    let is_open = |typer: &Typer, id: DeclId| {
        let decl = typer.program.decl(id);
        let is_virtual = decl.flags.has(Flags::VIRTUAL) || decl.flags.has(Flags::OVERRIDE);
        decl.kind == DeclKind::Function && is_virtual && bodies.open.contains(&id)
    };
    let name = |id: DeclId| typer.program.decl(id).name;
    if let Some(id) = typer.members_of(class).into_iter().find(|&id| is_open(typer, id)) {
        return Some(name(id));
    }
    let &[base] = typer.program.bases_of(class) else { return None };
    let base = typer.resolve(base.ty);
    let base = typer.plain_class(base).filter(|&base| typer.is_plain_class(base))?;
    let hidden = |id: DeclId| !typer.members_named(class, typer.program.decl(id).name).is_empty();
    let open = typer.members_of(base).into_iter().find(|&id| is_open(typer, id) && !hidden(id))?;
    Some(typer.program.decl(open).name)
}

/// A class with a base or field that cannot be made is refused even if nothing makes an object of it.
fn parts_of_classes(typer: &mut Typer, bodies: &Bodies) {
    let classes: Vec<DeclId> = typer.all_decls().filter(|&id| typer.is_plain_class(id)).collect();
    let mut constructors: HashMap<ScopeId, Vec<Decl>> = HashMap::default();
    for decl in typer.program.decls.iter().filter(|decl| decl.kind == DeclKind::Constructor) {
        constructors.entry(decl.scope).or_default().push(*decl);
    }
    for class in classes {
        let scope = typer.program.decl(class).inner;
        let own = scope.and_then(|scope| constructors.get(&scope).cloned()).unwrap_or_default();
        let at = typer.program.decl(class).at;
        let is_outside = !bodies.is_in_template(at);
        let name = typer.program.decl(class).name;
        let mut inits: Vec<Vec<(Symbol, List)>> = Vec::new();
        for decl in own.iter().filter(|decl| decl.body.is_some()) {
            let all = typer.program.list::<ExprId>(decl.inits).filter_map(|init| match typer.program.expr_kind(init) {
                ExprKind::MemberInit { path, args, .. } => Some((typer.program.path(path).last()?.name, args)),
                _ => None,
            });
            inits.push(all.collect());
        }
        let delegates = inits.iter().flatten().any(|&(own, _)| own == name);
        let is_made = own.is_empty() || !inits.is_empty();
        if !is_made || delegates || !is_outside || typer.program.decl(class).flags.has(Flags::UNION) {
            continue;
        }
        let mut parts = Vec::new();
        for base in typer.program.bases_of(class).to_vec() {
            let ty = typer.resolve(base.ty);
            let name = typer.plain_class(ty).map_or(Symbol::NONE, |base| typer.program.decl(base).name);
            parts.push((name, at, ty, Init::None));
        }
        for id in typer.members_of(class) {
            let decl = *typer.program.decl(id);
            if decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC) && decl.live == Live::Always {
                parts.push((decl.name, decl.at, typer.declared(id), decl.init));
            }
        }
        for (name, at, ty, init) in parts {
            let Some((part, ty)) = class_of(typer, ty) else { continue };
            let given = |inits: &Vec<(Symbol, List)>| inits.iter().find(|one| one.0 == name).map(|one| one.1);
            let mut lists: Vec<Option<List>> = inits.iter().map(given).collect();
            if own.is_empty() {
                lists.push(None);
            }
            let is_built = lists.into_iter().any(|list| match list {
                Some(args) => plain_values(typer, args).is_some_and(|args| builds(typer, bodies, ty, &args)),
                None => init == Init::None && builds(typer, bodies, ty, &[]),
            });
            if is_built {
                refuse(typer, at, &CONSTRUCTOR, Symbol::NONE, ty);
            } else if without_destructor(typer, bodies, part) {
                refuse(typer, at, &DESTRUCTOR, Symbol::NONE, ty);
            }
        }
    }
}

fn expression(typer: &mut Typer, bodies: &Bodies, expr: ExprId) {
    let at = typer.start(expr);
    if let ExprKind::Delete { value, .. } = typer.program.expr_kind(expr) {
        let ty = typer.quiet(value).ty;
        let TyKind::Pointer(to) = typer.types.kind(ty.id) else { return };
        if let Some((_, to)) = class_of(typer, to).filter(|&(class, _)| without_destructor(typer, bodies, class)) {
            refuse(typer, at, &DESTRUCTOR, Symbol::NONE, to);
        }
        return;
    }
    if let ExprKind::Cast { ty, value, .. } = typer.program.expr_kind(expr) {
        let to = typer.resolve(ty);
        if matches!(typer.types.kind(to.id), TyKind::Number(_)) {
            converted(typer, bodies, value);
        }
        return;
    }
    let is_new = matches!(typer.program.expr_kind(expr), ExprKind::New { .. });
    let made = match typer.program.expr_kind(expr) {
        ExprKind::Construct { ty, args, .. } | ExprKind::New { ty, args: Some(args), size: None, .. } => {
            Some((typer.resolve(ty), args))
        }
        ExprKind::Call { callee, args } => match typer.program.found(callee, &typer.library) {
            Found::Decl(id) if matches!(typer.program.expr_kind(callee), ExprKind::Name { .. }) => {
                let decl = typer.program.decl(id);
                let is_class = decl.kind == DeclKind::Class && typer.is_plain_class(id);
                is_class.then(|| (typer.type_of_class(id), args))
            }
            Found::Library(LibraryName::Function(k))
                if matches!(typer.library.function_name(k), "std::make_unique" | "std::make_shared") =>
            {
                let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
                let explicit = typer.program.path(path).last().and_then(|part| part.args);
                let node = explicit.and_then(|list| typer.program.list(list).next());
                node.map(|node| (typer.resolve(node), args))
            }
            _ => None,
        },
        _ => None,
    };
    if let Some((ty, args)) = made {
        let Some((class, ty)) = class_of(typer, ty) else { return };
        if plain_values(typer, args).is_some_and(|args| builds(typer, bodies, ty, &args)) {
            refuse(typer, at, &CONSTRUCTOR, Symbol::NONE, ty);
        } else if !is_new {
            object(typer, bodies, at, class, ty);
        } else if bodies.around(at).is_some_and(|function| function.is_free) {
            if let Some(name) = without_method(typer, bodies, class) {
                refuse(typer, at, &VIRTUAL, name, ty);
            }
        }
        return;
    }
    if let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) {
        let ExprKind::Name { .. } = typer.program.expr_kind(callee) else { return };
        if let Found::Functions(list) = typer.program.found(callee, &typer.library) {
            overload(typer, bodies, callee, args, &list);
            return;
        }
        let called = typer.quiet(callee);
        let Some((_, ty)) = class_of(typer, called.ty) else { return };
        let Some(args) = plain_values(typer, args) else { return };
        let set = typer.operators(Op::Call, ty, None);
        let args: Vec<Value> = [called].into_iter().chain(args).collect();
        if let Some(id) = chosen(typer, &set, &args, bodies) {
            refuse(typer, at, &OPERATOR, typer.program.decl(id).name, ty);
        }
        return;
    }
    let (op, left, right) = match typer.program.expr_kind(expr) {
        ExprKind::Binary { op, left, right } => (op, left, Some(right)),
        ExprKind::Assign { op, target, value } => (op, target, Some(value)),
        ExprKind::Unary { op, value, postfix: false } => (op, value, None),
        ExprKind::Index { base, args } if args.len() == 1 => (Op::Index, base, typer.program.list(args).next()),
        _ => return,
    };
    if matches!(op, Op::And | Op::Or | Op::Comma) {
        return;
    }
    let left = typer.quiet(left);
    let right = right.map(|right| typer.quiet(right));
    let is_own = |value: &Value| matches!(typer.types.kind(value.ty.id), TyKind::Class(Owner::Script(_), _));
    if !is_own(&left) && !right.as_ref().is_some_and(is_own) {
        return;
    }
    let args: Vec<Value> = [Some(left), right].into_iter().flatten().collect();
    let asked = |typer: &mut Typer, op: Op| {
        let set = typer.operators(op, left.ty, right.map(|right| right.ty));
        (chosen(typer, &set, &args, bodies), set.list.is_empty())
    };
    let (mut found, is_empty) = asked(typer, op);
    if op == Op::NotEqual && is_empty {
        found = asked(typer, Op::Equal).0;
    }
    if let Some(id) = found {
        let name = typer.program.decl(id).name;
        refuse(typer, at, &OPERATOR, name, left.ty.without_const());
    }
}

fn overload(typer: &mut Typer, bodies: &Bodies, callee: ExprId, args: List, list: &[DeclId]) {
    let Some(&first) = list.iter().find(|id| bodies.open.contains(id)) else { return };
    let decl = *typer.program.decl(first);
    let at = typer.start(callee);
    if decl.scope != Program::FILE || decl.at >= at || decl.kind != DeclKind::Function || args.len() != 1 {
        return;
    }
    let Some(arg) = typer.program.list(args).next() else { return };
    if !matches!(typer.program.expr_kind(arg), ExprKind::Literal(_) | ExprKind::Unary { op: Op::Amp, .. }) {
        return;
    }
    let other = {
        let mut others = typer.program.scope_of(decl.scope).named(decl.name).filter(|&id| id != first);
        let (Some(other), None) = (others.next(), others.next()) else { return };
        typer.program.decl(other)
    };
    if other.kind != DeclKind::Function
        || other.body.is_none()
        || other.params.len() != 1
        || !other.templates.is_empty()
        || other.constraint.is_some()
        || typer.program.may_find_by_argument(decl.name, None)
    {
        return;
    }
    let called = typer.quiet(callee);
    let Some(set) = typer.callable(&called).yes() else { return };
    let value = typer.quiet(arg);
    if set.complete && chosen(typer, &set, &[value], bodies) == Some(first) {
        typer.refuse_name(at, &CALL, decl.name);
    }
}

/// `if (ticks)` and `sizeof(&ticks)` need no body.
fn addresses(typer: &mut Typer, bodies: &Bodies) {
    let mut asked: Vec<ExprId> = Vec::new();
    for (k, &(kind, _)) in typer.program.exprs.iter().enumerate() {
        if !bodies.is_live(typer.start(ExprId(k as u32))) {
            continue;
        }
        match kind {
            ExprKind::Unary { op: Op::Amp, value, .. } => asked.push(value),
            ExprKind::Binary { op: Op::Equal | Op::NotEqual, left, right } => asked.extend([left, right]),
            ExprKind::Call { args, .. } => asked.extend(typer.program.list::<ExprId>(args)),
            _ => {}
        }
    }
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let Init::Value(value) = decl.init else { continue };
        if decl.kind != DeclKind::Variable || !bodies.is_live(decl.at) {
            continue;
        }
        let ty = typer.declared(id);
        if matches!(typer.types.kind(ty.id), TyKind::Pointer(_) | TyKind::Delegate(_)) {
            asked.push(value);
        }
    }
    asked.sort_unstable();
    asked.dedup();
    for expr in asked {
        let ExprKind::Name { .. } = typer.program.expr_kind(expr) else { continue };
        let id = match typer.program.found(expr, &typer.library) {
            Found::Functions(list) if list.len() == 1 => list[0],
            Found::Decl(id) => id,
            _ => continue,
        };
        if bodies.open.contains(&id) && typer.program.decl(id).kind == DeclKind::Function {
            let name = typer.program.decl(id).name;
            typer.refuse(typer.start(expr), &ADDRESS, Parts { names: [name; 2], ..Parts::default() });
        }
    }
}

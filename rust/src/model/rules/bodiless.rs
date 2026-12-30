mod demand;

use super::kinds;
use crate::base::{in_span, merge_spans, span_index, HashMap, HashSet, SpanIndex};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts};
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, List, StmtId, StmtKind};
use crate::model::typer::{Call, Init as How, Place, Shape, Typer, Value};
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
    let before = typer.reports.len();
    objects(typer, &bodies);
    parts_of_classes(typer, &bodies);
    evaluated(typer, &bodies);
    for k in 0..typer.program.exprs.len() as u32 {
        let expr = ExprId(k);
        if bodies.is_live(typer.start(expr)) {
            expression(typer, &bodies, expr);
        }
    }
    addresses(typer, &bodies);
    demand::mark(typer, &bodies, before);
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
    template_constructors(typer, &forward);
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

fn template_constructors(typer: &mut Typer, forward: &[DeclId]) {
    let mut open = HashSet::default();
    for &id in forward {
        let decl = typer.program.decl(id);
        if decl.kind != DeclKind::Constructor
            || decl.live != Live::WhenInstantiated
            || decl.access != Access::Public
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags != Flags::FORWARD
            || has_attribute(typer, decl)
        {
            continue;
        }
        let scope = typer.program.scope_of(decl.scope);
        let Some(class) = scope.owner else { continue };
        let owner = typer.program.decl(class);
        if owner.kind == DeclKind::Class
            && owner.scope == Program::FILE
            && !owner.templates.is_empty()
            && owner.arguments.is_none()
            && owner.constraint.is_none()
            && owner.flags == Flags::default()
            && typer.program.list(owner.templates).all(|param| {
                let param = typer.program.decl(param);
                param.kind == DeclKind::TypeParameter && param.constraint.is_none() && !param.flags.has(Flags::PACK)
            })
            && !scope.unsure
            && typer.program.bases_of(class).is_empty()
            && scope.named(Symbol::CONSTRUCTOR).eq([id])
            && typer.program.scope_of(Program::FILE).named(owner.name).eq([class])
        {
            open.insert(id);
        }
    }
    if open.is_empty()
        || !typer.program.stuck.is_empty()
        || typer.program.decls.iter().any(|decl| decl.kind == DeclKind::Constructor && typer.is_qualified(decl))
    {
        return;
    }
    for id in typer.all_decls() {
        let function = typer.program.decl(id);
        let Some(body) = function.body else { continue };
        if function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || function.live != Live::Always
            || !function.templates.is_empty()
            || function.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || function.constraint.is_some()
            || function.inner.is_none_or(|scope| typer.program.scope_of(scope).unsure)
            || !typer.bodies.contains_key(&id)
        {
            continue;
        }
        let StmtKind::Block(stmts) = typer.program.stmt_kind(body) else { continue };
        for k in stmts.start..stmts.end {
            let stmt = StmtId(typer.program.lists[k as usize]);
            let StmtKind::Local(locals) = typer.program.stmt_kind(stmt) else { continue };
            for index in locals.start..locals.end {
                let local = DeclId(typer.program.lists[index as usize]);
                let decl = *typer.program.decl(local);
                let Init::Paren(args) = decl.init else { continue };
                if decl.kind != DeclKind::Variable
                    || args.is_empty()
                    || decl.live != Live::Always
                    || decl.flags.has(Flags::EXTERN)
                    || typer.inactive_locals.contains(&local)
                    || typer.program.scope_of(decl.scope).unsure
                {
                    continue;
                }
                if let Some(ty) = typer.selected_constructor(local, args, &open) {
                    refuse(typer, decl.at, &CONSTRUCTOR, Symbol::NONE, ty);
                }
            }
        }
    }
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
    let call = Call { object: None, explicit: &[], args, how: How::Argument };
    typer.body_candidate(set, call)?.decl.filter(|id| bodies.open.contains(id))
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

fn numeric_literals(typer: &Typer, args: &[Value]) -> bool {
    let literal = |arg: &Value| arg.shape == Shape::Literal && matches!(typer.types.kind(arg.ty.id), TyKind::Number(_));
    !args.is_empty() && args.iter().all(literal)
}

fn numeric_body(typer: &mut Typer, bodies: &Bodies, set: &Overloads, args: &[Value]) -> Option<DeclId> {
    let [one] = &set.list[..] else { return None };
    let sig = typer.types.signature(one.signature);
    if !set.complete
        || one.templates != 0
        || sig.variadic
        || sig.params.len() != args.len()
        || !sig.params.iter().all(|param| matches!(typer.types.kind(param.id), TyKind::Number(_)))
    {
        return None;
    }
    chosen(typer, set, args, bodies)
}

fn inherited(typer: &mut Typer, bodies: &Bodies, ty: QTy, args: &[Value]) {
    if !numeric_literals(typer, args) {
        return;
    }
    let Some((base, at)) = typer.constructor_base(ty) else { return };
    let set = typer.constructors(base);
    let Some(id) = numeric_body(typer, bodies, &set, args) else { return };
    if typer.program.decl(id).access == Access::Public {
        refuse(typer, at, &CONSTRUCTOR, Symbol::NONE, base);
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
            holder(typer, bodies, id, ty);
            continue;
        };
        if !is_param {
            if let Some(args) = initial_values(typer, decl.init) {
                if builds(typer, bodies, ty, &args) {
                    refuse(typer, decl.at, &CONSTRUCTOR, Symbol::NONE, ty);
                    continue;
                }
                if matches!(decl.init, Init::Paren(_))
                    && decl.live == Live::Always
                    && !typer.inactive_locals.contains(&id)
                    && bodies.around(decl.at).is_some_and(|function| function.is_free && !function.instantiated)
                    && typer.program.scope_of(decl.scope).parent.is_some_and(|scope| {
                        let scope = typer.program.scope_of(scope);
                        scope.kind == ScopeKind::Function
                            && scope.owner.is_some_and(|id| typer.program.decl(id).kind == DeclKind::Function)
                    })
                {
                    inherited(typer, bodies, ty, &args);
                }
            }
            if decl.init == Init::None
                && decl.live == Live::Always
                && typer.is_plain_class(class)
                && !typer.program.decl(class).flags.has(Flags::UNION)
                && !typer.program.decl(class).flags.has(Flags::INTERFACE)
                && !typer.inactive_locals.contains(&id)
                && bodies.around(decl.at).is_some_and(|function| function.is_free)
            {
                for field in typer.members_of(class) {
                    let part = *typer.program.decl(field);
                    if part.kind != DeclKind::Field || part.flags.has(Flags::STATIC) || part.live != Live::Always {
                        continue;
                    }
                    let member = typer.declared(field);
                    if let Some(inner) = typer
                        .plain_class(member)
                        .filter(|&id| typer.is_plain_class(id) && !typer.program.decl(id).flags.has(Flags::INTERFACE))
                    {
                        if let Some(name) = without_method(typer, bodies, inner) {
                            refuse(typer, decl.at, &VIRTUAL, name, member);
                            break;
                        }
                    }
                }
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

fn holder(typer: &mut Typer, bodies: &Bodies, id: DeclId, ty: QTy) {
    let decl = *typer.program.decl(id);
    if let TyKind::Class(Owner::Library(k), args) = typer.types.kind(ty.id) {
        if matches!(typer.library.type_name(k), "std::vector" | "std::optional") {
            let Some(&of) = typer.types.args(args).first() else { return };
            let Some((class, of)) = class_of(typer, of) else { return };
            if without_destructor(typer, bodies, class) {
                refuse(typer, decl.at, &DESTRUCTOR, Symbol::NONE, of);
            } else if typer.library.type_name(k) == "std::optional"
                && decl.kind == DeclKind::Variable
                && decl.live == Live::Always
                && decl.init == Init::None
                && typer.is_plain_class(class)
                && !typer.inactive_locals.contains(&id)
                && bodies.around(decl.at).is_some_and(|function| function.is_free)
            {
                if let Some(name) = without_method(typer, bodies, class) {
                    refuse(typer, decl.at, &VIRTUAL, name, of);
                }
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
            if decl.kind != DeclKind::Field || decl.live != Live::Always {
                continue;
            }
            if !decl.flags.has(Flags::STATIC) {
                parts.push((decl.name, decl.at, typer.declared(id), decl.init));
            } else if decl.init == Init::None
                && own.is_empty()
                && !decl.flags.has(Flags::INLINE.with(Flags::EXTERN))
                && typer.program.decl(class).scope == Program::FILE
            {
                let ty = typer.declared(id);
                let Some(part) = typer.plain_class(ty) else { continue };
                if !typer.is_plain_class(part) || typer.defined_outside(decl.name) {
                    continue;
                }
                if builds(typer, bodies, ty, &[]) {
                    refuse(typer, decl.at, &CONSTRUCTOR, Symbol::NONE, ty);
                } else if without_destructor(typer, bodies, part) {
                    refuse(typer, decl.at, &DESTRUCTOR, Symbol::NONE, ty);
                } else if let Some(name) = without_method(typer, bodies, part) {
                    refuse(typer, decl.at, &VIRTUAL, name, ty);
                }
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
                None => match init {
                    Init::None => builds(typer, bodies, ty, &[]),
                    Init::Value(value) => {
                        let ExprKind::Construct { ty: made, args, braces: false } = typer.program.expr_kind(value)
                        else {
                            return false;
                        };
                        typer.resolve(made).id == ty.id
                            && plain_values(typer, args).is_some_and(|args| builds(typer, bodies, ty, &args))
                    }
                    _ => false,
                },
            });
            if is_built {
                refuse(typer, at, &CONSTRUCTOR, Symbol::NONE, ty);
            } else if without_destructor(typer, bodies, part) {
                refuse(typer, at, &DESTRUCTOR, Symbol::NONE, ty);
            }
        }
    }
}

fn evaluated(typer: &mut Typer, bodies: &Bodies) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        let Some(body) = decl.body else { continue };
        if decl.kind != DeclKind::Function
            || decl.live != Live::Always
            || !decl.templates.is_empty()
            || decl.flags.has(Flags::SPECIALIZED)
            || !bodies.is_live(decl.at)
            || !matches!(typer.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace)
        {
            continue;
        }
        let StmtKind::Block(stmts) = typer.program.stmt_kind(body) else { continue };
        defaults(typer, bodies, body);
        for stmt in typer.program.list(stmts).collect::<Vec<_>>() {
            match typer.program.stmt_kind(stmt) {
                StmtKind::Expr(expr) => evaluated_call(typer, bodies, expr),
                StmtKind::Return(Some(expr)) => {
                    if let (Some(node), ExprKind::Literal(_)) = (decl.ty, typer.program.expr_kind(expr)) {
                        let ty = typer.resolve(node);
                        let value = typer.quiet(expr);
                        passed(typer, bodies, ty, value);
                    }
                    break;
                }
                StmtKind::If { test: Some(test), constant: false, .. } => {
                    if matches!(typer.program.expr_kind(test), ExprKind::Name { .. }) {
                        let value = typer.quiet(test);
                        let set = typer.conversions(value.ty);
                        if let [one] = &set.list[..] {
                            if typer.types.signature(one.signature).result == QTy::BOOL {
                                converted(typer, bodies, test);
                            }
                        }
                    }
                    break;
                }
                StmtKind::Throw(_) => break,
                StmtKind::Local(_) => {}
                _ => break,
            }
        }
    }
}

fn defaults(typer: &mut Typer, bodies: &Bodies, body: StmtId) {
    let mut todo = vec![(body, false)];
    while let Some((stmt, lambda)) = todo.pop() {
        match typer.program.stmt_kind(stmt) {
            StmtKind::Block(list) => todo.extend(typer.program.list(list).map(|stmt| (stmt, lambda))),
            StmtKind::If { yes, no, constant: false, .. } => {
                todo.push((yes, lambda));
                todo.extend(no.map(|stmt| (stmt, lambda)));
            }
            StmtKind::Local(list) => {
                for id in typer.program.list::<DeclId>(list).collect::<Vec<_>>() {
                    let Init::Value(expr) = typer.program.decl(id).init else { continue };
                    if let ExprKind::Lambda(id) = typer.program.expr_kind(expr) {
                        if let Some(inner) = typer.program.decl(id).body {
                            todo.push((inner, true));
                        }
                    } else {
                        omitted(typer, bodies, expr, lambda);
                    }
                }
            }
            StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => omitted(typer, bodies, expr, lambda),
            _ => {}
        }
    }
}

fn nullary(typer: &mut Typer, expr: ExprId) -> Option<(DeclId, u32)> {
    let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) else { return None };
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return None };
    let &[part] = typer.program.path(path) else { return None };
    if !args.is_empty() || part.args.is_some() || typer.program.may_find_by_argument(part.name, None) {
        return None;
    }
    let Found::Functions(list) = typer.program.found(callee, &typer.library) else { return None };
    if typer.program.scope_of(Program::FILE).named(part.name).count() != list.len()
        || typer.library.has_function(typer.program.tokens.names.text(part.name))
        || list.iter().any(|&id| {
            let decl = typer.program.decl(id);
            decl.scope != Program::FILE
                || decl.at >= part.at
                || decl.constraint.is_some()
                || decl.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
                || decl.body.is_none()
                    && typer.program.list(decl.params).any(|param| typer.program.decl(param).init != Init::None)
        })
    {
        return None;
    }
    let set = typer.functions(&list);
    let mut possible = set.list.iter().filter(|one| typer.types.signature(one.signature).required == 0);
    let one = possible.next()?;
    if !set.complete || possible.next().is_some() || one.templates > 0 || one.on_object {
        return None;
    }
    let id = one.decl?;
    let decl = typer.program.decl(id);
    if decl.body.is_some() || decl.params.is_empty() {
        return Some((id, part.at));
    }
    let body = list.into_iter().find(|&other| {
        let other_decl = typer.program.decl(other);
        other_decl.body.is_some() && other_decl.templates.is_empty() && typer.same_parameters(id, other) == Some(true)
    })?;
    Some((body, part.at))
}

fn omitted(typer: &mut Typer, bodies: &Bodies, expr: ExprId, lambda: bool) {
    let expr = match typer.program.expr_kind(expr) {
        ExprKind::Binary { op: Op::And | Op::Or, right, .. } if lambda => right,
        _ => expr,
    };
    let Some((id, at)) = nullary(typer, expr) else { return };
    let decl = *typer.program.decl(id);
    if lambda && decl.params.is_empty() && bodies.open.contains(&id) {
        typer.required_calls.insert(at);
        return;
    }
    if decl.body.is_none() || decl.live != Live::Always {
        return;
    }
    for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
        let Init::Value(value) = typer.program.decl(param).init else { continue };
        let value = match typer.program.expr_kind(value) {
            ExprKind::Binary { op: Op::Comma, left, .. } => left,
            _ => value,
        };
        if let Some((called, site)) = nullary(typer, value) {
            if bodies.open.contains(&called) {
                typer.required_calls.insert(site);
            }
        }
    }
}

fn passed(typer: &mut Typer, bodies: &Bodies, ty: QTy, value: Value) {
    let Some(expr) = value.expr else { return };
    if typer.plain_class(ty).is_some_and(|id| typer.is_plain_class(id))
        && (matches!(typer.types.kind(value.ty.id), TyKind::Number(_))
            || value.ty.id == ty.id && value.place == Place::Object)
        && builds(typer, bodies, ty, &[value])
    {
        refuse(typer, typer.start(expr), &CONSTRUCTOR, Symbol::NONE, ty);
    }
}

fn evaluated_call(typer: &mut Typer, bodies: &Bodies, expr: ExprId) {
    if let ExprKind::Assign { target, .. } = typer.program.expr_kind(expr) {
        if let ExprKind::Member { base, arrow: true, .. } = typer.program.expr_kind(target) {
            let value = typer.quiet(base);
            let Some(class) = typer.plain_class(value.ty) else { return };
            if !typer.is_plain_class(class) {
                return;
            }
            let set = typer.operators(Op::Arrow, value.ty, None);
            if set.complete && set.list.len() == 1 {
                if let Some(id) = chosen(typer, &set, &[value], bodies) {
                    refuse(typer, typer.start(base), &OPERATOR, typer.program.decl(id).name, value.ty);
                }
            }
        }
        return;
    }
    let ExprKind::Call { callee, args } = typer.program.expr_kind(expr) else { return };
    let (object, at) = match typer.program.expr_kind(callee) {
        ExprKind::Member { base, path, arrow } => {
            let &[part] = typer.program.path(path) else { return };
            if part.args.is_some() || !matches!(typer.program.expr_kind(base), ExprKind::Name { .. }) {
                return;
            }
            let receiver = typer.quiet(base);
            let ty = match typer.types.kind(receiver.ty.id) {
                TyKind::Pointer(to) if arrow => to,
                TyKind::Class(..) if !arrow => receiver.ty,
                _ => return,
            };
            if let TyKind::Class(Owner::Library(k), types) = typer.types.kind(ty.id) {
                if typer.library.type_name(k) == "std::vector"
                    && typer.program.tokens.names.text(part.name) == "emplace_back"
                    && !ty.constant
                {
                    let Some(&element) = typer.types.args(types).first() else { return };
                    let Some(class) = typer.plain_class(element) else { return };
                    if !typer.is_plain_class(class) {
                        return;
                    }
                    let set = typer.constructors(element);
                    if set.complete && set.list.len() == 1 {
                        let Some(args) = plain_values(typer, args) else { return };
                        if args.iter().all(|value| value.shape == Shape::Literal)
                            && builds(typer, bodies, element, &args)
                        {
                            refuse(typer, part.at, &CONSTRUCTOR, Symbol::NONE, element);
                        }
                    }
                }
                return;
            }
            let Some(class) = typer.plain_class(ty).filter(|&id| typer.is_plain_class(id)) else { return };
            if typer.program.decl(class).flags.has(Flags::INTERFACE)
                || !typer.members_named(class, part.name).iter().any(|id| bodies.open.contains(id))
            {
                return;
            }
            (Some(Value::object(ty, Shape::Name)), part.at)
        }
        ExprKind::Name { path, .. } => {
            let &[part] = typer.program.path(path) else { return };
            if part.args.is_some() || typer.program.may_find_by_argument(part.name, None) {
                return;
            }
            (None, part.at)
        }
        _ => return,
    };
    let called = typer.quiet(callee);
    let TyKind::Functions(index) = typer.types.kind(called.ty.id) else { return };
    let set = typer.types.set(index).clone();
    if !set.complete
        || set.list.iter().any(|one| one.decl.is_none() || one.templates > 0 || one.on_object != object.is_some())
    {
        return;
    }
    let Some(args) = plain_values(typer, args) else { return };
    if args.iter().any(|arg| typer.is_open(arg.ty)) {
        return;
    }
    let call = Call { object: object.as_ref(), explicit: &[], args: &args, how: How::Argument };
    let Some(candidate) = typer.body_candidate(&set, call) else { return };
    let Some(id) = candidate.decl else { return };
    let decl = *typer.program.decl(id);
    if decl.at >= at || decl.constraint.is_some() || typer.returns_several(id) {
        return;
    }
    if bodies.open.contains(&id) {
        if object.is_some() || typer.program.scope_of(decl.scope).kind == ScopeKind::Namespace {
            typer.refuse_name(at, &CALL, decl.name);
        }
    } else if decl.body.is_some() && set.list.len() == 1 {
        let signature = typer.types.signature(candidate.signature).clone();
        for (&param, &value) in signature.params.iter().zip(&args) {
            passed(typer, bodies, param, value);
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

fn imported(typer: &mut Typer, bodies: &Bodies, at: u32, args: List, list: &[DeclId]) {
    let &[a, b] = list else { return };
    let (id, other) = if bodies.open.contains(&a) { (a, b) } else { (b, a) };
    let decl = *typer.program.decl(id);
    let friend = *typer.program.decl(other);
    let scope = typer.program.scope_of(decl.scope);
    let file = typer.program.scope_of(Program::FILE);
    if scope.kind != ScopeKind::Namespace
        || scope.owner.is_none()
        || scope.unsure
        || scope.named(decl.name).count() != 1
        || !file.opened.iter().any(|&(space, pos)| space == decl.scope && pos < at)
        || file.named(decl.name).count() != 1
        || friend.scope != Program::FILE
        || !friend.flags.has(Flags::FRIEND)
        || !friend.templates.is_empty()
        || friend.constraint.is_some()
        || friend.live != Live::WhenInstantiated
        || friend.tokens.is_none()
        || decl.at >= at
        || typer.same_parameters(id, other) != Some(true)
    {
        return;
    }
    let Some(values) = plain_values(typer, args) else { return };
    if numeric_literals(typer, &values) {
        let set = typer.functions(&[id]);
        if numeric_body(typer, bodies, &set, &values) == Some(id) {
            typer.refuse_name(at, &CALL, decl.name);
        }
    }
}

fn overload(typer: &mut Typer, bodies: &Bodies, callee: ExprId, args: List, list: &[DeclId]) {
    let ExprKind::Name { path, .. } = typer.program.expr_kind(callee) else { return };
    let &[part] = typer.program.path(path) else { return };
    if part.args.is_some() || !list.iter().any(|id| bodies.open.contains(id)) {
        return;
    }
    let file = |&id: &DeclId| {
        let decl = typer.program.decl(id);
        decl.scope == Program::FILE && decl.name == part.name
    };
    if !list.iter().all(file) {
        imported(typer, bodies, part.at, args, list);
        return;
    }
    if typer.program.may_find_by_argument(part.name, None) {
        return;
    }
    let plain = |arg| match typer.program.expr_kind(arg) {
        ExprKind::Literal(_) | ExprKind::Unary { op: Op::Amp, .. } => true,
        ExprKind::Name { .. } => matches!(typer.program.found(arg, &typer.library), Found::Decl(id)
            if matches!(typer.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter)),
        _ => false,
    };
    if !typer.program.list(args).all(plain) {
        return;
    }
    let all: Vec<_> = typer.program.scope_of(Program::FILE).named(part.name).collect();
    if !all.iter().any(|&id| typer.program.decl(id).body.is_some()) {
        return;
    }
    for &id in &all {
        let decl = typer.program.decl(id);
        if decl.kind != DeclKind::Function
            || decl.live != Live::Always
            || !decl.templates.is_empty()
            || decl.constraint.is_some()
            || decl.flags.has(Flags::SPECIALIZED.with(Flags::FRIEND))
            || typer.returns_several(id)
        {
            return;
        }
    }
    let Some(args) = plain_values(typer, args) else { return };
    if args.iter().any(|arg| typer.is_open(arg.ty)) {
        return;
    }
    let Some(id) = typer.selected_function(callee, &args) else { return };
    if !bodies.open.contains(&id) || !list.contains(&id) || typer.program.decl(id).at >= part.at {
        return;
    }
    let mut competes = false;
    for other in all {
        let Some(signature) = typer.signature(other).yes() else { return };
        let sig = typer.types.signature(signature);
        let decl = typer.program.decl(other);
        let omitted = usize::from(sig.required) <= args.len() && args.len() < sig.params.len();
        if sig.variadic || sig.params.iter().any(|&ty| typer.is_open(ty)) || omitted && decl.at >= part.at {
            return;
        }
        competes |= decl.body.is_some()
            && (omitted || sig.params.len() == args.len() || sig.params.len() == typer.program.decl(id).params.len());
    }
    if competes {
        typer.refuse_name(part.at, &CALL, part.name);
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

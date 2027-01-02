use super::{
    Answers, Block, Finding, HashMap, Op, Places, Range, Symbol, ACCESSOR_TYPE, BEHIND_RETURN, CLASS_BODY, CLASS_HEAD,
    CLASS_METHOD_UNUSED, CLASS_USED, CONSTRUCTOR, DEAD_ARM, DEAD_ARM_IN_TEMPLATE, DEFER_BEHIND_RETURN, DEPTH,
    DESTRUCTOR, FIELD_LAMBDA, FREE, FULL_FUNCTION, FULL_METHOD_UNUSED, FULL_METHOD_USED, FULL_USED, FUNCTION_HEAD,
    GENERIC_LAMBDA_UNUSED, GENERIC_LAMBDA_USED, GETTER, IN_DEFER, LAMBDA, LOCAL_MEMBER, LOCAL_METHOD, MATCH_ARM,
    METHOD, METHOD_UNUSED, NESTED, OPEN_ARM, PARTIAL_METHOD_UNUSED, SETTER, STATIC_METHOD, TEMPLATE_USED, UNEVALUATED,
    WRITTEN_INSIDE,
};
use crate::base::{has_entry_point, HashSet, LocalCheck, LocalPart};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprKind, Literal, StmtKind, TypeNode};
use crate::model::typer::demand::{self, Operation, Trigger};
use crate::model::typer::Typer;
use crate::model::types::Number;
use crate::model::Analysis;

#[derive(Default)]
pub(super) struct Checks {
    constants: HashSet<u32>,
    classes: HashMap<usize, bool>,
    invoked: HashMap<usize, usize>,
    initializers: HashMap<u32, demand::Site>,
    specialized_fields: HashMap<usize, usize>,
    field_queries: HashSet<(usize, usize)>,
    field_results: HashSet<(usize, usize)>,
    setter_types: HashMap<u32, u32>,
    properties: HashMap<(usize, bool), Vec<usize>>,
    accessor_syntax: HashMap<u32, LocalCheck>,
    field_classes: HashMap<usize, usize>,
    missing: HashSet<usize>,
    formed_fields: HashMap<usize, LocalCheck>,
    specialized: HashSet<(u32, usize)>,
}

fn captureless(program: &Program, lambda: &Decl) -> bool {
    lambda.inits.is_empty() && program.tokens.is(program.tokens.at_offset(lambda.at), Op::OpenBracket)
}

fn independent(program: &Program, id: DeclId) -> Option<(usize, bool)> {
    let class = program.decl(id);
    let tokens = &program.tokens;
    if program.scope_of(class.scope).kind != ScopeKind::Block
        || class.flags.has(Flags::UNION)
        || class.flags.has(Flags::ANONYMOUS)
        || class.flags.has(Flags::INCOMPLETE)
        || class.flags.has(Flags::FRIEND)
        || !class.templates.is_empty()
        || class.arguments.is_some()
        || program.scope_of(class.inner?).unsure
    {
        return None;
    }
    let start = tokens.at_offset(class.at);
    let open = (start..tokens.len()).find(|&k| tokens.is(k, Op::OpenBrace) || tokens.is(k, Op::Semicolon))?;
    if !tokens.is(open, Op::OpenBrace) {
        return None;
    }
    let end = tokens.partner(open)?;
    let mut lambda = false;
    let mut scopes = Vec::new();
    let mut scope = class.scope;
    loop {
        let here = program.scope_of(scope);
        if here.unsure || !here.opened.is_empty() {
            return None;
        }
        scopes.push(here);
        if let Some(owner) = here.owner {
            let owner = program.decl(owner);
            match owner.kind {
                DeclKind::Function
                    if owner.templates.is_empty()
                        && owner.arguments.is_none()
                        && matches!(program.scope_of(owner.scope).kind, ScopeKind::File | ScopeKind::Namespace) =>
                {
                    break
                }
                DeclKind::Lambda if !lambda && captureless(program, owner) => lambda = true,
                _ => return None,
            }
        }
        scope = here.parent?;
    }
    let mut names = (start + 1..end).filter_map(|k| tokens.name(k));
    if names.any(|name| scopes.iter().any(|scope| scope.named(name).any(|other| other != id))) {
        return None;
    }
    Some((tokens.get(open).at as usize, lambda))
}

fn field_call(program: &Program, field: &Decl) -> Option<(DeclId, usize)> {
    if field.flags.has(Flags::STATIC) {
        return None;
    }
    let Init::Value(value) = field.init else { return None };
    let ExprKind::Call { callee, args } = program.expr_kind(value) else { return None };
    let ExprKind::Lambda(id) = program.expr_kind(callee) else { return None };
    let lambda = program.decl(id);
    if args.len() != lambda.params.len()
        || program
            .list::<DeclId>(lambda.params)
            .any(|id| program.decl(id).ty.is_none_or(|ty| !matches!(program.node(ty), TypeNode::Named { .. })))
        || !lambda.templates.is_empty()
        || !captureless(program, lambda)
        || lambda.flags.has(Flags::VARIADIC)
        || lambda.constraint.is_some()
    {
        return None;
    }
    Some((id, program.stmts[lambda.body?.0 as usize].1.start as usize))
}

fn field_class(program: &Program, class: &Decl) -> Option<usize> {
    let block = program.scope_of(class.scope);
    if block.kind != ScopeKind::Block
        || block.unsure
        || !block.opened.is_empty()
        || class.live != Live::Always
        || class.bases.0 != class.bases.1
        || !class.templates.is_empty()
        || class.arguments.is_some()
        || class.flags.has(Flags::UNION)
        || class.flags.has(Flags::INTERFACE)
        || class.flags.has(Flags::INCOMPLETE)
        || program.scope_of(class.inner?).unsure
    {
        return None;
    }
    let function = program.scope_of(block.parent?);
    let lambda = program.decl(function.owner?);
    if function.kind != ScopeKind::Function || function.unsure || lambda.kind != DeclKind::Lambda {
        return None;
    }
    let scope = program.scope_of(lambda.scope);
    let outer = program.decl(scope.owner?);
    if scope.kind != ScopeKind::Class
        || scope.unsure
        || !scope.opened.is_empty()
        || outer.scope != Program::FILE
        || outer.kind != DeclKind::Class
        || !outer.templates.is_empty()
        || outer.arguments.is_some()
        || outer.flags.has(Flags::SPECIALIZED)
        || outer.flags.has(Flags::UNION)
    {
        return None;
    }
    Some(program.stmts[lambda.body?.0 as usize].1.start as usize)
}

fn absent_type(typer: &Typer, decl: &Decl, checks: &Checks) -> Option<usize> {
    let program = &typer.program;
    let TypeNode::Named { path, scope } = program.node(decl.ty?) else { return None };
    let [part] = program.path(path) else { return None };
    let home = program.scope_of(decl.scope);
    if path.global
        || part.args.is_some()
        || home.unsure
        || !home.opened.is_empty()
        || !decl.templates.is_empty()
        || decl.live != Live::Always
        || decl.flags.has(Flags::FRIEND)
    {
        return None;
    }
    let here = match (decl.kind, home.kind) {
        (DeclKind::Function, ScopeKind::Class) => {
            checks.field_classes.contains_key(&(program.decl(home.owner?).at as usize))
        }
        (DeclKind::Variable, ScopeKind::Block) => {
            let lambda = program.decl(program.scope_of(home.parent?).owner?);
            lambda.kind == DeclKind::Lambda
                && checks.invoked.contains_key(&(program.stmts[lambda.body?.0 as usize].1.start as usize))
        }
        _ => false,
    };
    (here && program.find_path(path, scope, &typer.library) == Found::Nothing).then_some(part.at as usize)
}

fn constant_sites(program: &Program) -> HashSet<u32> {
    let mut sites = HashSet::default();
    for decl in &program.decls {
        if decl.flags.has(Flags::CONSTEXPR) {
            if let Init::Value(value) | Init::Braces(value) = decl.init {
                sites.insert(program.expr_span(value).start);
            }
        }
    }
    for node in &program.type_nodes {
        if let TypeNode::Array(_, Some(value)) | TypeNode::Value(value) = *node {
            sites.insert(program.expr_span(value).start);
        }
    }
    for &(stmt, _) in &program.stmts {
        if let StmtKind::Assert(test) | StmtKind::If { test: Some(test), constant: true, .. } = stmt {
            sites.insert(program.expr_span(test).start);
        }
    }
    sites
}

fn local_owner(program: &Program, id: DeclId) -> Option<&Decl> {
    let class = program.decl(id);
    let mut outer = program.scope_of(class.scope);
    if outer.kind != ScopeKind::Block
        || !program.unread.is_empty()
        || !class.templates.is_empty()
        || class.arguments.is_some()
        || !program.bases_of(id).is_empty()
        || class.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::INCOMPLETE).with(Flags::ANONYMOUS))
    {
        return None;
    }
    let inner = program.scope_of(class.inner?);
    if inner.unsure || !inner.opened.is_empty() || inner.owner != Some(id) {
        return None;
    }
    while outer.kind == ScopeKind::Block {
        if outer.unsure || !outer.opened.is_empty() {
            return None;
        }
        outer = program.scope_of(outer.parent?);
    }
    let owner = program.decl(outer.owner?);
    (outer.kind == ScopeKind::Function && !outer.unsure && owner.constraint.is_none()).then_some(owner)
}

fn formed_field(typer: &Typer, owner: &Decl, field: &Decl) -> Option<(usize, LocalCheck)> {
    if field.kind != DeclKind::Field
        || field.flags.has(Flags::STATIC.with(Flags::EXTERN).with(Flags::FRIEND))
        || !field.templates.is_empty()
        || field.init != Init::None
    {
        return None;
    }
    let p = &typer.program;
    let tokens = &p.tokens;
    let k = tokens.at_offset(field.at);
    let node = p.node(field.ty?);
    let ty = if let TypeNode::Array(inner, _) = node { p.node(inner) } else { node };
    let TypeNode::Named { path, scope } = ty else { return None };
    let [part] = p.path(path) else { return None };
    if path.global || part.args.is_some() || k == 0 || tokens.get(k - 1).at != part.at {
        return None;
    }
    let numeric = Number::named(tokens.names.text(part.name)).is_some();
    let generic = owner.kind == DeclKind::Lambda
        && owner.live == Live::WhenInstantiated
        && owner.templates.is_empty()
        && field.live == Live::Always;
    if owner.kind == DeclKind::Function && owner.scope == Program::FILE
        || generic && !numeric && captureless(p, owner) && p.scope_of(Program::FILE).named(part.name).next().is_none()
    {
        return (!numeric
            && matches!(node, TypeNode::Named { .. })
            && tokens.is(k + 1, Op::Semicolon)
            && p.find_path(path, scope, &typer.library) == Found::Nothing)
            .then_some((part.at as usize, LocalCheck::MissingType));
    }
    if !numeric || !generic {
        return None;
    }
    let at = match node {
        TypeNode::Array(_, None) => field.at,
        TypeNode::Array(_, Some(expr)) => {
            let value = match p.expr_kind(expr) {
                ExprKind::Unary { op: Op::Minus, value, postfix: false } => value,
                _ => expr,
            };
            if !matches!(p.expr_kind(value), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(_))))) {
                return None;
            }
            p.expr_span(expr).start
        }
        _ if field.flags == Flags::BIT_FIELD
            && tokens.is(k + 1, Op::Colon)
            && tokens.name(k + 2).is_some()
            && tokens.is(k + 3, Op::Semicolon) =>
        {
            return Some((field.at as usize, LocalCheck::Declaration { part: LocalPart::Member, made: None }));
        }
        _ => return None,
    };
    Some((at as usize, LocalCheck::Constant))
}

fn specialized_return(typer: &Typer, id: DeclId) -> Option<(u32, usize)> {
    let p = &typer.program;
    let method = p.decl(id);
    if method.kind != DeclKind::Function
        || method.flags != Flags::STATIC
        || method.live != Live::Always
        || !method.params.is_empty()
        || !method.templates.is_empty()
        || method.arguments.is_some()
        || method.constraint.is_some()
        || !typer.bodies.contains_key(&id)
    {
        return None;
    }
    let TypeNode::Named { path, .. } = p.node(method.ty?) else { return None };
    let [part] = p.path(path) else { return None };
    if path.global || part.args.is_some() || Number::named(p.tokens.names.text(part.name)).is_none() {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(method.body?) else { return None };
    let first = p.list(list).next()?;
    let body = p.tokens.get(p.tokens.partner(method.tokens?.1)?).at;
    (p.stmt_kind(first) == StmtKind::Return(None)).then_some((body, p.stmts[first.0 as usize].1.start as usize))
}

fn specialized_operation(typer: &Typer, id: DeclId) -> Option<(u32, usize)> {
    let p = &typer.program;
    let method = p.decl(id);
    if method.kind != DeclKind::Function
        || !method.params.is_empty()
        || method.flags.has(Flags::STATIC.with(Flags::FRIEND))
        || !typer.bodies.contains_key(&id)
    {
        return None;
    }
    let StmtKind::Block(list) = p.stmt_kind(method.body?) else { return None };
    let mut stmts = p.list(list);
    let first = stmts.next()?;
    let constant = method.flags.has(Flags::CONSTEXPR.with(Flags::CONSTEVAL));
    let at = match p.stmt_kind(first) {
        StmtKind::Quiet if constant => {
            let at = p.stmts[first.0 as usize].1.start;
            (p.tokens.name(p.tokens.at_offset(at)) == Some(Symbol::GOTO)).then_some(at)?
        }
        StmtKind::Return(Some(expr)) if matches!(p.expr_kind(expr), ExprKind::Literal(_)) => {
            let name = p.tokens.at_offset(method.at);
            if name == 0 || !p.tokens.is(name - 1, Op::CloseParen) {
                return None;
            }
            p.expr_span(expr).start
        }
        StmtKind::Local(locals) if locals.len() == 1 => {
            let local = p.decl(p.list(locals).next()?);
            if local.kind != DeclKind::Variable {
                return None;
            }
            if constant && local.flags.has(Flags::STATIC) {
                local.at
            } else {
                let StmtKind::Return(Some(expr)) = p.stmt_kind(stmts.next()?) else { return None };
                let ExprKind::Lambda(lambda) = p.expr_kind(expr) else { return None };
                let capture = p.list(p.decl(lambda).inits).next()?;
                let ExprKind::Capture { name: Some(name), by_reference: true, value: None } = p.expr_kind(capture)
                else {
                    return None;
                };
                (name == local.name).then_some(p.expr_span(capture).start)?
            }
        }
        _ => return None,
    };
    let body = p.tokens.get(p.tokens.partner(method.tokens?.1)?).at;
    Some((body, at as usize))
}

impl Checks {
    fn read(typer: &mut Typer) -> Checks {
        let mut checks = Checks::default();
        let program = &typer.program;
        if !program.stuck.is_empty() {
            return checks;
        }
        checks.constants = constant_sites(program);
        checks.setter_types = typer.setter_types();
        checks.accessor_syntax.clone_from(&typer.accessor_syntax);
        for &(property, at, assigned) in &typer.property_uses {
            checks.properties.entry((property as usize, assigned)).or_default().push(at as usize);
        }
        let mut calls = HashSet::default();
        let mut fields = Vec::new();
        for (index, class) in program.decls.iter().enumerate() {
            if class.kind == DeclKind::Field && class.live == Live::Always {
                if let Some((lambda, start)) = field_call(program, class) {
                    calls.insert(start);
                    fields.push((DeclId(index as u32), lambda));
                    let scope = program.scope_of(class.scope);
                    if let (Some(owner), Some(object)) = (scope.owner, scope.local_object) {
                        let owner = program.decl(owner);
                        if owner.kind == DeclKind::Class
                            && owner.scope == Program::FILE
                            && owner.flags.has(Flags::SPECIALIZED)
                            && owner.arguments.is_some()
                            && owner.templates.is_empty()
                            && program.decl(lambda).params.is_empty()
                        {
                            checks.specialized_fields.insert(start, object as usize);
                        }
                    }
                }
            }
            if class.kind != DeclKind::Class {
                continue;
            }
            if let Some(start) = field_class(program, class) {
                checks.field_classes.insert(class.at as usize, start);
            }
            let id = DeclId(index as u32);
            let Some(inner) = class.inner else { continue };
            let owner = local_owner(program, id);
            if let Some(owner) = owner {
                let fields =
                    program.scope_of(inner).decls().filter_map(|id| formed_field(typer, owner, program.decl(id)));
                checks.formed_fields.extend(fields);
            }
            let Some((open, lambda)) = independent(program, id) else { continue };
            checks.classes.insert(open, lambda);
            if lambda {
                continue;
            }
            if owner.is_some_and(|decl| decl.flags.has(Flags::SPECIALIZED)) {
                let methods = program
                    .scope_of(inner)
                    .decls()
                    .filter_map(|id| specialized_operation(typer, id).or_else(|| specialized_return(typer, id)));
                checks.specialized.extend(methods);
            }
            let Some(object) = program.scope_of(inner).local_object else { continue };
            let members = || program.scope_of(inner).decls().map(|id| program.decl(id));
            if members().any(|member| member.kind == DeclKind::Constructor) {
                continue;
            }
            for field in members().filter(|field| field.kind == DeclKind::Field) {
                let Some((id, body)) = field_call(program, field) else { continue };
                let lambda = program.decl(id);
                if !lambda.params.is_empty() {
                    continue;
                }
                checks.invoked.insert(body, object as usize);
                let Some(block) = lambda.body else { continue };
                let StmtKind::Block(list) = program.stmt_kind(block) else { continue };
                for stmt in program.list(list) {
                    if let Some(at) = typer.field_result(id, stmt) {
                        checks.field_results.insert((body, at as usize));
                    }
                    if let Some(at) = typer.field_query(id, stmt) {
                        checks.field_queries.insert((body, at as usize));
                    }
                    if matches!(
                        program.stmt_kind(stmt),
                        StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque | StmtKind::Quiet
                    ) {
                        break;
                    }
                }
            }
        }
        checks.initializers = demand::read(typer, &fields);
        checks.field_classes.retain(|_, start| calls.contains(start));
        if !checks.field_classes.is_empty() || !checks.invoked.is_empty() {
            checks.missing = program.decls.iter().filter_map(|decl| absent_type(typer, decl, &checks)).collect();
        }
        checks
    }
}

impl Places<'_> {
    pub(super) fn has_initializer(&self, at: usize) -> bool {
        let Ok(at) = u32::try_from(at) else { return false };
        self.known.locals.get().is_some_and(|checks| checks.initializers.contains_key(&at))
    }
}

impl Answers {
    pub(super) fn proves_initializer(
        &self,
        scopes: &Places,
        finding: &Finding,
        mask: u64,
        key: &str,
        at: usize,
    ) -> bool {
        let local = FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA;
        let full = CLASS_BODY | FULL_USED | FIELD_LAMBDA | LAMBDA;
        let immediate = CLASS_BODY | FIELD_LAMBDA | LAMBDA;
        let accessor = mask == CLASS_BODY | GETTER || mask == CLASS_BODY | SETTER;
        let instantiated = mask == FULL_METHOD_UNUSED | METHOD_UNUSED && finding.rule == "return";
        let called = mask == FULL_METHOD_USED | METHOD && matches!(finding.rule, "return" | "operand");
        let nested =
            mask == CLASS_BODY | super::FULL_UNUSED && matches!(finding.local, Some(LocalCheck::NestedDefault { .. }));
        if !(mask == local
            || mask == full
            || mask == immediate
            || mask == local | IN_DEFER
            || accessor
            || instantiated
            || called
            || nested)
            || mask & self.accepted != 0
            || self.parsed != 0
            || finding.in_instance
            || !self.prove(FREE)
            || !has_entry_point(scopes.unit)
        {
            return false;
        }
        let Ok(offset) = u32::try_from(at) else { return false };
        let tokens = scopes.tokens;
        let token = scopes.token(at);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at));
        if **file != finding.file || line != finding.line || tokens.at(token) != at {
            return false;
        }
        if let Some(LocalCheck::NestedDefault { class, object, at: call }) = finding.local {
            let Some(open) = tokens.parent(token) else { return false };
            let used = scopes.token(object as usize);
            let name = scopes.token(class as usize);
            return nested
                && finding.rule == "arity"
                && finding.offsets.as_slice() == [call as usize]
                && key == "call to _ passes # argument(s), but it takes #"
                && self.prove(FULL_USED)
                && name < open
                && tokens.at(name) == class as usize
                && tokens.parent(open).is_none()
                && scopes.block(open) == Some(Block::Type)
                && tokens.is(token + 1, Op::OpenParen)
                && tokens.at(used) == object as usize
                && tokens.partner(open).is_some_and(|end| end < used)
                && matches!(scopes.of(used, DEPTH), super::FILE | FREE);
        }
        let Some(site) = scopes.checks().initializers.get(&offset) else { return false };
        let body = scopes.token(site.body as usize);
        if tokens.at(body) != site.body as usize || token <= body || tokens.partner(body).is_none_or(|end| token >= end)
        {
            return false;
        }
        let before_use = |used| {
            tokens.parent(body).is_some_and(|up| {
                scopes.block(up) == Some(Block::Type)
                    && tokens.parent(up).is_none()
                    && tokens.partner(up).is_some_and(|end| end < used)
            })
        };
        let active = match site.trigger {
            Trigger::Immediate => {
                mask == immediate
                    && scopes.block(body) == Some(Block::Lambda)
                    && tokens
                        .parent(body)
                        .is_some_and(|class| scopes.block(class) == Some(Block::Type) && tokens.parent(class).is_none())
                    && (matches!(site.operation, Operation::List | Operation::ArrayBound)
                        || matches!(site.operation, Operation::Assertion) && tokens.is_name(token))
            }
            Trigger::Instantiation { at: request } => {
                let used = scopes.token(request as usize);
                instantiated
                    && tokens.at(used) == request as usize
                    && tokens.parent(used).is_none()
                    && tokens.is_word(used, Symbol::TEMPLATE)
                    && tokens.parent(token) == Some(body)
                    && scopes.block(body) == Some(Block::Function)
                    && before_use(used)
            }
            Trigger::Called { at: call } => {
                let used = scopes.token(call as usize);
                called
                    && tokens.at(used) == call as usize
                    && scopes.direct_object(used)
                    && tokens.is(used.wrapping_sub(1), Op::Dot)
                    && tokens.is(used + 1, Op::OpenParen)
                    && tokens.parent(token) == Some(body)
                    && scopes.block(body) == Some(Block::Function)
                    && before_use(used)
            }
            Trigger::Object { object } => {
                let used = scopes.token(object as usize);
                mask == immediate
                    && tokens.at(used) == object as usize
                    && scopes.direct_object(used)
                    && scopes.block(body) == Some(Block::Lambda)
                    && before_use(used)
                    && matches!(site.operation, Operation::Choice | Operation::Assertion)
            }
            Trigger::Accessor { setter } => {
                let Some(name) = tokens.parent(body).and_then(|k| k.checked_sub(1)) else { return false };
                accessor
                    && setter == (mask & SETTER != 0)
                    && scopes.is_accessor(body)
                    && matches!(site.operation, Operation::List)
                    && scopes.checks().properties.get(&(tokens.at(name), setter)).is_some_and(|uses| {
                        uses.iter().any(|&at| {
                            scopes.direct_property_use(at, setter)
                                && scopes.property_statement(scopes.token(at), setter)
                        })
                    })
            }
            Trigger::Field { object, specialized } => {
                let Some(class) = tokens.parent(body) else { return false };
                let used = scopes.token(object as usize);
                scopes.block(body) == Some(Block::Lambda)
                    && scopes.block(class) == Some(Block::Type)
                    && tokens.at(used) == object as usize
                    && tokens.partner(class).is_some_and(|end| end < used)
                    && if specialized {
                        mask == full
                            && scopes.direct_object(used)
                            && matches!(
                                site.operation,
                                Operation::List
                                    | Operation::EnumCase
                                    | Operation::BoundList
                                    | Operation::Move
                                    | Operation::Capture
                            )
                    } else {
                        mask & !IN_DEFER == local && scopes.invoked_field(class, body).is_some()
                    }
            }
        };
        if !active {
            return false;
        }
        let method = self.refused.contains(&FULL_METHOD_USED) && self.prove(FULL_METHOD_USED);
        let field = self.refused.contains(&FIELD_LAMBDA);
        let deferred = mask & IN_DEFER != 0;
        match (&site.operation, finding.rule, key) {
            (Operation::DeferredReturn, "stmt", "_ cannot leave a _ block") => {
                deferred && self.refused.contains(&(FIELD_LAMBDA | IN_DEFER)) && tokens.is_word(token, Symbol::RETURN)
            }
            (Operation::DeferredCall, "call-type", "no overload of _ takes arguments of these types") => {
                deferred && field && method
            }
            _ if deferred => false,
            (Operation::TextReturn, "return", "returns a string literal, but the result is _") => method,
            (Operation::Capture, "scope", "_ is captured twice") => {
                mask == full && method && field && tokens.parent(token).is_some_and(|up| tokens.is(up, Op::OpenBracket))
            }
            (
                Operation::NestedReturn { block },
                "return",
                "returns a list in braces, but the result is _"
                | "this returns _, but an earlier _ gives _"
                | "this lambda keeps a reference to _, which ends with this function",
            ) => {
                let inner = scopes.token(*block as usize);
                mask == local
                    && method
                    && tokens.at(inner) == *block as usize
                    && tokens.parent(inner) == Some(body)
                    && (scopes.block(inner) == Some(Block::Lambda)
                        || scopes.block(inner) == Some(Block::Control)
                            && tokens.is(inner.wrapping_sub(1), Op::FatArrow))
                    && inner < token
                    && tokens.partner(inner).is_some_and(|end| token < end)
            }
            (Operation::Closure, "return", "returns a lambda, but the result is _") => {
                mask == local && method && tokens.is(token, Op::OpenBracket)
            }
            (
                Operation::Assertion,
                "constant",
                "this _ is false" | "_ needs a constant, but _ is known only at run time",
            ) => {
                mask == immediate
                    && method
                    && tokens
                        .parent(token)
                        .is_some_and(|open| tokens.is_word(open.wrapping_sub(1), Symbol::STATIC_ASSERT))
            }
            (Operation::Choice, "operand", "the results _ and _ of _ have no common type") => {
                (mask == immediate || called)
                    && finding.local == Some(LocalCheck::Expression)
                    && tokens.parent(token) == Some(body)
                    && tokens.is(token.wrapping_sub(1), Op::Question)
            }
            (Operation::LocalAddress, "return", "_ ends with this function, so its address cannot be returned") => {
                called && tokens.is_word(token.wrapping_sub(1), Symbol::RETURN) && tokens.is(token, Op::Amp)
            }
            (Operation::Method { name, declaration }, "undeclared", "method _ is declared at _ but never defined") => {
                let (file, line) = scopes.unit.at(scopes.unit.line_of(*declaration as usize));
                field && finding.message == format!("method '{name}' is declared at {file}:{line} but never defined")
            }
            (
                Operation::Move,
                "class",
                "_ can be neither copied nor moved: its copy constructor is deleted and it has no other one",
            ) => mask == full && method && field,
            (Operation::ArrayBound, "constant", "the size of an array must be a whole number") => {
                mask == immediate && tokens.is_number(token)
            }
            (Operation::List, "call-type", "argument # (_) of _ is a list in braces, but _ is wanted")
            | (Operation::Function, "call-type", "argument # (_) of _ is a function, but _ is wanted")
            | (Operation::EnumCase, "operand", "a _ for _ cannot be _") => method,
            (Operation::BoundList, "convert", _) => {
                method && key.starts_with("_ has no type in this list, because it comes from a function of a namespace")
            }
            (Operation::BoundCall, "call-type", _) => {
                field && key.starts_with("_ finds no type for _, which comes from a function with several results")
            }
            (Operation::Member, "member", "no method _ on type _")
            | (Operation::Qualified, "undeclared", "_ declares no member _")
            | (Operation::Continue, "stmt", "_ outside of a loop")
            | (Operation::Duplicate, "switch", "duplicate _ label")
            | (Operation::TypeArguments, "separator", "template _ takes # to # template argument(s), got #") => field,
            _ => false,
        }
    }

    pub(super) fn proves_selected_operation(&self, scopes: &Places, finding: &Finding, mask: u64) -> bool {
        let site = mask & (GETTER | SETTER);
        if !matches!(site, GETTER | SETTER)
            || mask != CLASS_BODY | site
            || mask & self.accepted != 0
            || self.parsed != 0
            || !self.refused.contains(&FULL_METHOD_USED)
            || !self.prove(FULL_METHOD_USED)
            || !self.prove(FREE)
            || finding.in_instance
            || !has_entry_point(scopes.unit)
        {
            return false;
        }
        let &[offset] = finding.offsets.as_slice() else { return false };
        let tokens = scopes.tokens;
        let token = scopes.token(offset);
        let check = match finding.local {
            Some(LocalCheck::LambdaResult) if site == GETTER && tokens.is(token, Op::OpenBracket) => {
                u32::try_from(offset).ok().and_then(|at| scopes.checks().accessor_syntax.get(&at).copied())
            }
            other => other,
        };
        let Some(LocalCheck::SelectedOperation { body, property, setter, at }) = check else { return false };
        let (file, line) = scopes.unit.at(scopes.unit.line_of(offset));
        let open = scopes.token(body as usize);
        let Some(parent) = tokens.parent(token) else { return false };
        let Some(name) = tokens.parent(open).and_then(|brace| brace.checked_sub(1)) else { return false };
        setter == (site == SETTER)
            && at as usize == offset
            && tokens.at(token) == offset
            && line == finding.line
            && **file == finding.file
            && tokens.at(open) == body as usize
            && scopes.is_accessor(open)
            && tokens.at(name) == property as usize
            && (parent == open
                || matches!(tokens.op(parent), Some(Op::OpenParen | Op::OpenBrace))
                    && tokens.parent(parent) == Some(open))
            && scopes.checks().properties.get(&(property as usize, setter)).is_some_and(|uses| {
                uses.iter().any(|&at| {
                    let rhs = scopes.token(at) + 2;
                    scopes.direct_property_use(at, setter)
                        && scopes.property_statement(scopes.token(at), setter)
                        && (!setter
                            || tokens.is(rhs + 1, Op::Semicolon)
                                && (tokens.is_number(rhs) || tokens.is_any_word(rhs, &[Symbol::TRUE, Symbol::FALSE])))
                })
            })
    }

    pub(super) fn proves_forward_method(&self, scopes: &Places, finding: &Finding, mask: u64) -> bool {
        let Some(LocalCheck::ForwardMethod { body, at }) = finding.local else { return false };
        if mask != FULL_METHOD_UNUSED | METHOD_UNUSED
            || mask & self.accepted != 0
            || self.parsed != 0
            || !self.refused.contains(&FULL_METHOD_USED)
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || !has_entry_point(scopes.unit)
        {
            return false;
        }
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let tokens = scopes.tokens;
        let token = scopes.token(at as usize);
        let open = scopes.token(body as usize);
        let Some(parent) = tokens.parent(token) else { return false };
        line == finding.line
            && **file == finding.file
            && tokens.at(token) == at as usize
            && tokens.at(open) == body as usize
            && scopes.block(open) == Some(Block::Function)
            && tokens.parent(open).is_some_and(|class| scopes.block(class) == Some(Block::Type))
            && (parent == open
                || matches!(tokens.op(parent), Some(Op::OpenParen | Op::OpenBracket))
                    && tokens.parent(parent) == Some(open))
    }

    pub(super) fn proves_formation(&self, scopes: &Places, finding: &Finding, mask: u64, key: &str) -> bool {
        if let Some(LocalCheck::TemplateField { class, at }) = finding.local {
            let tokens = scopes.tokens;
            let name = scopes.token(class as usize);
            let token = scopes.token(at as usize);
            let Some(open) = tokens.parent(token) else { return false };
            let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
            let template = mask & !CLASS_BODY;
            return !finding.in_instance
                && mask & self.accepted == 0
                && self.prove(FREE)
                && matches!(finding.rule, "class" | "undeclared")
                && has_entry_point(scopes.unit)
                && mask & CLASS_BODY != 0
                && matches!(
                    template,
                    super::CLASS_UNUSED
                        | CLASS_USED
                        | super::PARTIAL_UNUSED
                        | super::PARTIAL_USED
                        | super::FULL_UNUSED
                        | FULL_USED
                )
                && finding.offsets.as_slice() == [at as usize]
                && **file == finding.file
                && line == finding.line
                && name > 0
                && name < open
                && tokens.at(name) == class as usize
                && tokens.at(token) == at as usize
                && matches!(tokens.word(name - 1), Some(Symbol::CLASS | Symbol::STRUCT))
                && scopes.block(open) == Some(Block::Type)
                && tokens.parent(open).is_none()
                && tokens.is_name(token)
                && tokens.partner(open).is_some_and(|end| token < end);
        }
        let Some(LocalCheck::Declaration { part, made }) = finding.local else { return false };
        let &[at] = finding.offsets.as_slice() else { return false };
        if finding.in_instance
            || self.parsed != 0
            || self.refused.is_empty()
            || mask & self.accepted != 0
            || !has_entry_point(scopes.unit)
        {
            return false;
        }
        let token = scopes.token(at);
        let tokens = scopes.tokens;
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at));
        if line != finding.line
            || **file != finding.file
            || !tokens.parent(token).is_some_and(|up| scopes.block(up) == Some(Block::Type))
        {
            return false;
        }
        if let Some(object) = made {
            if part == LocalPart::Member && finding.rule == "class" && key == "_ is a field and cannot be _" {
                let site = scopes.token(object as usize);
                return mask & CLASS_BODY != 0
                    && matches!(mask & !CLASS_BODY, CLASS_USED | FULL_USED)
                    && self.refused.contains(&LOCAL_MEMBER)
                    && tokens.at(token) == at
                    && tokens.is_word(token.wrapping_sub(1), Symbol::AUTO)
                    && tokens.is(token + 1, Op::Assign)
                    && tokens.is(token + 2, Op::OpenBracket)
                    && tokens.is(token + 3, Op::CloseBracket)
                    && tokens.is(token + 4, Op::OpenParen)
                    && tokens.at(site) == object as usize
                    && tokens.is(site + 1, Op::Semicolon)
                    && scopes.direct_object(site);
            }
            if mask != CLASS_BODY | FULL_USED
                || part != LocalPart::FieldAttribute
                || !scopes.direct_object(scopes.token(object as usize))
            {
                return false;
            }
        }
        let direct_member = |offset| {
            let Some(class) = tokens.parent(token) else { return false };
            let Some(body) = tokens.parent(class) else { return false };
            let lambda =
                mask == FREE | LOCAL_MEMBER | GENERIC_LAMBDA_UNUSED && scopes.block(body) == Some(Block::Lambda);
            let after = mask == FREE | LOCAL_MEMBER | BEHIND_RETURN
                && scopes.block(body) == Some(Block::Function)
                && class >= 4
                && tokens.is_word(class - 4, Symbol::RETURN)
                && tokens.is(class - 3, Op::Semicolon);
            (lambda || after)
                && class >= 2
                && matches!(tokens.word(class - 2), Some(Symbol::STRUCT | Symbol::CLASS))
                && tokens.has_class(class + 1, crate::base::tokens::WordClass::BUILTIN)
                && tokens.is_name(class + 2)
                && token == class + offset
        };
        let nullary = |offset| {
            let name = token + (2 - offset);
            mask == FREE | LOCAL_MEMBER | GENERIC_LAMBDA_UNUSED
                && direct_member(offset)
                && tokens.is(name + 1, Op::OpenParen)
                && tokens.is(name + 2, Op::CloseParen)
        };
        let ordinary = |site: u64| {
            let own = FREE | LOCAL_MEMBER | site;
            mask & own == own && matches!(mask & !own, 0 | OPEN_ARM | DEAD_ARM | FULL_FUNCTION)
        };
        match (finding.rule, key) {
            ("declaration", "_ needs an alignment of at least #, but _ asks for #") => {
                made.is_some()
                    && tokens.at(token) == at
                    && token >= 5
                    && tokens.is_word(token - 5, Symbol::ALIGNAS)
                    && tokens.is(token - 4, Op::OpenParen)
                    && tokens.is(token - 2, Op::CloseParen)
                    && tokens.has_class(token - 1, crate::base::tokens::WordClass::BUILTIN)
            }
            ("declaration", "_ is no attribute of a field" | "_ is no attribute of a function") => {
                let gap = scopes.unit.source_text.get(at.saturating_sub(2)..tokens.at(token));
                let attribute = gap.and_then(|gap| gap.trim_end().strip_prefix("[[")?.strip_suffix("]]"));
                let reported = finding.message.strip_prefix("`[[").and_then(|s| s.split_once("]]`"));
                attribute.zip(reported).is_some_and(|(name, (found, _))| found == name.trim())
                    && (made.is_some()
                        || key == "_ is no attribute of a function" && part == LocalPart::Member && nullary(1)
                        || ordinary(0)
                        || mask == FREE | LOCAL_MEMBER | BEHIND_RETURN
                        || mask == FREE | LOCAL_MEMBER | DEFER_BEHIND_RETURN
                        || mask == FREE | LOCAL_MEMBER | GENERIC_LAMBDA_UNUSED
                            && scopes.checked_declaration(mask, part, None, token).is_some())
            }
            ("class", "_ is _ but not _") => {
                part == LocalPart::PureMethod
                    && self.refused.contains(&LOCAL_MEMBER)
                    && tokens.at(token) == at
                    && nullary(2)
            }
            ("class", "_ needs at least # bit") => {
                part == LocalPart::Member
                    && self.refused.contains(&LOCAL_MEMBER)
                    && tokens.at(token) == at
                    && direct_member(2)
                    && tokens.is(token + 1, Op::Colon)
                    && tokens.is(token + 2, Op::Minus)
                    && tokens.is(token + 4, Op::Semicolon)
            }
            ("declaration", "the concept _ cannot be declared inside a class") => {
                let lambda = mask == FREE | LOCAL_MEMBER | FUNCTION_HEAD | GENERIC_LAMBDA_UNUSED
                    && tokens.parent(token).is_some_and(|class| {
                        scopes.checks().classes.get(&tokens.at(class)) == Some(&true)
                            && tokens.parent(class).is_some_and(|body| scopes.block(body) == Some(Block::Lambda))
                    });
                (ordinary(FUNCTION_HEAD) || lambda)
                    && part == LocalPart::Member
                    && self.refused.contains(&FUNCTION_HEAD)
                    && tokens.at(token) == at
                    && tokens.is_word(token.wrapping_sub(1), Symbol::CONCEPT)
            }
            (
                "class",
                "_ declares no constructor, so none can be defined here"
                | "_ is not declared in _"
                | "_ is declared in _, but with other parameters or another _"
                | "_ returns _ here, but _ in its class"
                | "_ is declared _ in its class and must repeat it here"
                | "_ is declared without _ in its class",
            ) => {
                part == LocalPart::Member
                    && self.refused.iter().any(|site| site & WRITTEN_INSIDE != 0)
                    && tokens.at(token) == at
                    && tokens.is(token.wrapping_sub(1), Op::Scope)
                    && tokens.is(token + 1, Op::OpenParen)
                    && (mask == CLASS_BODY | WRITTEN_INSIDE
                        || ordinary(WRITTEN_INSIDE)
                        || mask == FREE | LOCAL_MEMBER | WRITTEN_INSIDE | IN_DEFER
                            && tokens.parent(token).and_then(|class| tokens.parent(class)).is_some_and(|body| {
                                scopes.block(body) == Some(Block::Control)
                                    && tokens.is_word(body.wrapping_sub(1), Symbol::DEFER)
                                    && tokens.parent(body).is_some_and(|up| scopes.block(up) == Some(Block::Function))
                            })
                        || mask == FREE | LOCAL_MEMBER | WRITTEN_INSIDE | GENERIC_LAMBDA_UNUSED
                            && tokens
                                .parent(token)
                                .is_some_and(|up| scopes.checks().classes.get(&tokens.at(up)) == Some(&true)))
            }
            _ => false,
        }
    }
}

impl Places<'_> {
    fn checks(&self) -> &Checks {
        self.known.locals.get_or_init(|| {
            Analysis::wait(self.unit).ok().flatten().and_then(|analysis| analysis.ask(Checks::read)).unwrap_or_default()
        })
    }

    fn direct_object(&self, token: usize) -> bool {
        let Ok(mut objects) = self.known.objects.lock() else { return false };
        *objects.entry(token).or_insert_with(|| self.of(token, DEPTH) == FREE)
    }

    fn checked_declaration(&self, mask: u64, part: LocalPart, made: Option<u32>, token: usize) -> Option<u64> {
        let site = if part == LocalPart::ClassHead { CLASS_HEAD } else { LOCAL_MEMBER };
        if mask & LOCAL_MEMBER == 0 || mask & site == 0 {
            return None;
        }
        let outer = mask & !(LOCAL_MEMBER | site);
        let checked = if let Some(at) = made {
            outer & FULL_METHOD_USED != 0
                && matches!(outer & !FULL_METHOD_USED, METHOD | METHOD_UNUSED)
                && self.direct_object(self.token(at as usize))
        } else if outer & FREE == 0 {
            part == LocalPart::ClassHead && matches!(outer, METHOD | METHOD_UNUSED)
        } else {
            let outer = outer & !FREE;
            match outer {
                GENERIC_LAMBDA_UNUSED => {
                    let class = std::iter::successors(self.tokens.parent(token), |&up| self.tokens.parent(up))
                        .find(|&up| self.block(up) == Some(Block::Type))?;
                    self.checks().classes.get(&self.tokens.at(class)) == Some(&true)
                }
                BEHIND_RETURN => matches!(part, LocalPart::FieldAttribute | LocalPart::Initializer),
                DEFER_BEHIND_RETURN => part == LocalPart::FieldAttribute,
                0 | DEAD_ARM | OPEN_ARM | FULL_FUNCTION => true,
                _ => outer & LOCAL_METHOD != 0 && matches!(outer & !LOCAL_METHOD, METHOD | METHOD_UNUSED),
            }
        };
        checked.then_some(site)
    }

    fn property_statement(&self, token: usize, writes: bool) -> bool {
        let tokens = self.tokens;
        let Some(body) = tokens.parent(token) else { return false };
        if token < 3 || self.block(body) != Some(Block::Function) {
            return false;
        }
        let mut first = token - 2;
        if !writes {
            if tokens.is_word(first - 1, Symbol::RETURN) {
                first -= 1;
            } else if first >= 3 && tokens.is(first - 1, Op::Assign) && tokens.is_name(first - 2) {
                first -= 2;
                if tokens.is_word(first - 1, Symbol::AUTO)
                    || tokens.has_class(first - 1, crate::base::tokens::WordClass::BUILTIN)
                {
                    first -= 1;
                }
            } else {
                return false;
            }
        }
        first > body
            && (first == body + 1 || tokens.is(first - 1, Op::Semicolon) && tokens.parent(first - 1) == Some(body))
    }

    fn direct_property_use(&self, at: usize, writes: bool) -> bool {
        let tokens = self.tokens;
        let k = self.token(at);
        if tokens.at(k) != at || k < 3 || !tokens.is(k - 1, Op::Dot) || !tokens.is_name(k - 2) {
            return false;
        }
        let direct = if writes {
            tokens.is(k + 1, Op::Assign)
        } else {
            tokens.is(k + 1, Op::Semicolon)
                && (tokens.is(k - 3, Op::Assign) || tokens.is_word(k - 3, crate::model::words::Symbol::RETURN))
        };
        direct && self.direct_object(k)
    }

    fn checked_accessor(&self, token: usize, mask: u64, check: LocalCheck, arms: &Range<usize>) -> Option<u64> {
        let tokens = self.tokens;
        let site = mask & (GETTER | SETTER);
        if !matches!(site, GETTER | SETTER) {
            return None;
        }
        let outer = mask & !(site | LOCAL_MEMBER);
        let parent = tokens.parent(token)?;
        if let LocalCheck::SelectedQuery { body, property, setter } = check {
            let open = tokens.parent(parent)?;
            let name = tokens.parent(open)?.checked_sub(1)?;
            if mask != CLASS_BODY | site | UNEVALUATED
                || setter != (site == SETTER)
                || !self.is_accessor(open)
                || tokens.at(open) != body as usize
                || tokens.at(name) != property as usize
                || !tokens.is(parent, Op::OpenParen)
                || tokens.partner(parent)? != token + 1
            {
                return None;
            }
            let uses = self.checks().properties.get(&(tokens.at(name), setter))?;
            return uses.iter().any(|&at| self.direct_property_use(at, setter)).then_some(UNEVALUATED);
        }
        if check == LocalCheck::AccessorMember {
            if outer != ACCESSOR_TYPE | CLASS_BODY || self.block(parent) != Some(Block::Type) {
                return None;
            }
            let body = tokens.parent(parent)?;
            if !self.is_accessor(body) {
                return None;
            }
            let property = tokens.parent(body)?.checked_sub(1)?;
            let writes = site == SETTER;
            let uses = self.checks().properties.get(&(tokens.at(property), writes))?;
            return uses.iter().any(|&at| self.direct_property_use(at, writes)).then_some(LOCAL_MEMBER);
        }
        let read = matches!(outer, STATIC_METHOD | CONSTRUCTOR | DESTRUCTOR | FREE)
            || outer == FREE | MATCH_ARM
            || outer == FREE | DEFER_BEHIND_RETURN;
        let literal = site == SETTER && outer & FREE != 0 && matches!(outer & !FREE, 0 | DEAD_ARM | OPEN_ARM);
        let body = match check {
            LocalCheck::NestedAccessor(body) if mask == site | CLASS_BODY | NESTED => body,
            LocalCheck::LocalAccessor(body)
                if outer == FREE
                    || outer == FREE | DEAD_ARM && site == SETTER && token > 0 && tokens.is(token - 1, Op::Amp) =>
            {
                body
            }
            LocalCheck::StoredAccessor { body, call: None } if outer == FREE | GENERIC_LAMBDA_UNUSED => body,
            LocalCheck::StoredAccessor { body, call: Some(at) } if outer == FREE | GENERIC_LAMBDA_USED => {
                let call = self.token(at as usize);
                if tokens.at(call) != at as usize || !self.direct_object(call) {
                    return None;
                }
                body
            }
            LocalCheck::AccessorRead(body) if read => body,
            LocalCheck::AccessorBody { body, nested: true } if outer == CLASS_BODY | NESTED => body,
            LocalCheck::AccessorBody { body, nested: false } if outer == FREE => body,
            LocalCheck::AccessorCount if outer == FREE && site == SETTER => {
                *self.checks().setter_types.get(&(tokens.at(token) as u32))?
            }
            LocalCheck::AccessorLiteral(body) if literal => body,
            _ => return None,
        };
        let parent = if matches!(check, LocalCheck::AccessorBody { .. }) {
            std::iter::successors(Some(parent), |&up| tokens.parent(up)).find(|&up| tokens.at(up) == body as usize)?
        } else if matches!(
            check,
            LocalCheck::LocalAccessor(_) | LocalCheck::NestedAccessor(_) | LocalCheck::StoredAccessor { .. }
        ) && matches!(tokens.op(parent), Some(Op::OpenParen | Op::OpenBracket))
        {
            tokens.parent(parent)?
        } else {
            parent
        };
        if tokens.at(parent) != body as usize || !self.is_accessor(parent) {
            return None;
        }
        let class = tokens.parent(tokens.parent(parent)?)?;
        (self.block(class) == Some(Block::Type)
            && arms.start < tokens.at(class)
            && tokens.at(tokens.partner(class)?) < arms.end)
            .then_some(site)
    }

    fn member_scope(&self, token: usize) -> Option<usize> {
        let parent = self.tokens.parent(token)?;
        if self.block(parent) == Some(Block::Enum) {
            self.tokens.parent(parent)
        } else {
            Some(parent)
        }
    }

    fn field_declaration(&self, mask: u64, check: LocalCheck, at: usize) -> Option<u64> {
        let member = mask == CLASS_BODY | FIELD_LAMBDA | LAMBDA | LOCAL_MEMBER;
        if !member && mask != FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA {
            return None;
        }
        let tokens = self.tokens;
        let token = self.token(at);
        let attribute = matches!(check, LocalCheck::Declaration { part: LocalPart::FieldAttribute, .. });
        if (!attribute && tokens.at(token) != at) || self.of(token, DEPTH) != mask {
            return None;
        }
        let checks = self.checks();
        if check == LocalCheck::MissingType && !checks.missing.contains(&at) {
            return None;
        }
        let parent = tokens.parent(token)?;
        if member {
            if check == LocalCheck::FieldLocal {
                return None;
            }
            let class = self.member_scope(token)?;
            let body = tokens.parent(class)?;
            return (self.block(class) == Some(Block::Type)
                && self.block(body) == Some(Block::Lambda)
                && checks.field_classes.get(&tokens.at(class.checked_sub(1)?)) == Some(&tokens.at(body)))
            .then_some(LOCAL_MEMBER);
        }
        if !matches!(check, LocalCheck::MissingType | LocalCheck::FieldLocal)
            || self.block(parent) != Some(Block::Lambda)
        {
            return None;
        }
        self.invoked_field(tokens.parent(parent)?, parent)
    }

    pub(super) fn field_object(&self, class: usize, body: usize) -> Option<usize> {
        let tokens = self.tokens;
        let at = *self.checks().invoked.get(&tokens.at(body))?;
        let object = self.token(at);
        (object > tokens.partner(class)? && tokens.parent(object) == tokens.parent(class) && self.direct_object(object))
            .then_some(at)
    }

    fn invoked_field(&self, class: usize, body: usize) -> Option<u64> {
        self.field_object(class, body).map(|_| FIELD_LAMBDA)
    }

    fn follows_return(&self, class: usize) -> bool {
        class >= 4
            && self.tokens.is_word(class - 4, Symbol::RETURN)
            && self.tokens.is(class - 3, Op::Semicolon)
            && matches!(self.tokens.word(class - 2), Some(Symbol::CLASS | Symbol::STRUCT))
            && self.tokens.parent(class).is_some_and(|up| self.block(up) == Some(Block::Function))
    }

    fn formed_member(&self, token: usize, mask: u64, check: LocalCheck, arms: &Range<usize>) -> bool {
        if mask & LOCAL_MEMBER == 0 {
            return false;
        }
        let tokens = self.tokens;
        let Some(parent) = tokens.parent(token) else { return false };
        let class = if tokens.is(parent, Op::OpenBracket) { tokens.parent(parent) } else { Some(parent) };
        let Some(class) = class.filter(|&up| self.block(up) == Some(Block::Type)) else { return false };
        if arms.start >= tokens.at(class) || tokens.partner(class).is_none_or(|end| tokens.at(end) >= arms.end) {
            return false;
        }
        match check {
            LocalCheck::ConversionHead => {
                return mask == FREE | LOCAL_MEMBER | OPEN_ARM
                    && parent == class
                    && tokens.is_word(token, Symbol::OPERATOR)
                    && tokens.is(token + 2, Op::OpenParen)
                    && self.checks().classes.get(&tokens.at(class)) == Some(&false)
            }
            LocalCheck::MissingType
                if mask == FREE | LOCAL_MEMBER | BEHIND_RETURN && self.follows_return(class)
                    || mask == FREE | LOCAL_MEMBER | TEMPLATE_USED | DEAD_ARM_IN_TEMPLATE => {}
            LocalCheck::MissingType
            | LocalCheck::Constant
            | LocalCheck::Declaration { part: LocalPart::Member, made: None }
                if mask == FREE | LOCAL_MEMBER | GENERIC_LAMBDA_UNUSED
                    && tokens.parent(class).is_some_and(|up| self.block(up) == Some(Block::Lambda)) => {}
            _ => return false,
        }
        self.checks().formed_fields.get(&tokens.at(token)) == Some(&check)
    }

    pub(super) fn checked_place(&self, finding: &Finding, mask: u64, arms: &Range<usize>) -> Option<u64> {
        let check = finding.local?;
        let at = match (check, finding.offsets.as_slice()) {
            (LocalCheck::RepeatedMember { first, second }, []) => {
                if self.tokens.name(first)? != self.tokens.name(second)?
                    || self.member_scope(first)? != self.member_scope(second)?
                {
                    return None;
                }
                self.tokens.at(second)
            }
            (LocalCheck::MissingType, &[at, ..]) => at,
            (_, &[at]) => at,
            _ => return None,
        };
        if !has_entry_point(self.unit) {
            return None;
        }
        let tokens = self.tokens;
        let token = self.token(at);
        let (file, line) = self.unit.at(self.unit.line_of(at));
        if line != finding.line || **file != finding.file {
            return None;
        }
        let check = match check {
            LocalCheck::FieldChoice { body, at: first } => {
                let lambda = tokens.parent(token)?;
                let class = tokens.parent(lambda)?;
                if finding.rule != "operand"
                    || first as usize != at
                    || tokens.at(token) != at
                    || tokens.at(lambda) != body as usize
                    || self.block(lambda) != Some(Block::Lambda)
                    || self.block(class) != Some(Block::Type)
                {
                    return None;
                }
                if mask == FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA {
                    return self.invoked_field(class, lambda);
                }
                if mask != CLASS_BODY | FULL_USED | FIELD_LAMBDA | LAMBDA {
                    return None;
                }
                let demand = *self.checks().specialized_fields.get(&tokens.at(lambda))?;
                let object = self.token(demand);
                return (tokens.at(object) == demand
                    && object > tokens.partner(class)?
                    && self.block(tokens.parent(object)?) == Some(Block::Function)
                    && self.direct_object(object))
                .then_some(FULL_USED);
            }
            LocalCheck::LambdaResult => {
                let lambda = tokens.parent(token)?;
                if mask != FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA
                    || tokens.at(token) != at
                    || !tokens.is(token, Op::OpenBracket)
                    || self.block(lambda) != Some(Block::Lambda)
                    || !self.checks().field_results.contains(&(tokens.at(lambda), at))
                {
                    return None;
                }
                return self.invoked_field(tokens.parent(lambda)?, lambda);
            }
            LocalCheck::DeferredField { body, block } | LocalCheck::NestedField { body, block } => {
                let deferred = matches!(check, LocalCheck::DeferredField { .. });
                let extra = if deferred { IN_DEFER } else { 0 };
                if mask != FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA | extra || tokens.at(token) != at {
                    return None;
                }
                let mut parent = tokens.parent(token)?;
                if matches!(tokens.op(parent), Some(Op::OpenParen | Op::OpenBracket))
                    || self.block(parent) == Some(Block::Init)
                {
                    parent = tokens.parent(parent)?;
                }
                let lambda = tokens.parent(parent)?;
                let expected = if deferred {
                    self.block(parent) == Some(Block::Control) && tokens.is_word(parent.checked_sub(1)?, Symbol::DEFER)
                } else {
                    self.block(parent) == Some(Block::Lambda)
                };
                if !expected
                    || tokens.at(parent) != block as usize
                    || tokens.at(lambda) != body as usize
                    || self.block(lambda) != Some(Block::Lambda)
                {
                    return None;
                }
                return self.invoked_field(tokens.parent(lambda)?, lambda);
            }
            LocalCheck::FieldQuery(query) => {
                let word = self.token(query);
                if tokens.at(token) != at
                    || tokens.at(word) != query
                    || !tokens.is_any_word(word, &[Symbol::SIZEOF, Symbol::ALIGNOF])
                {
                    return None;
                }
                let mut lambda = tokens.parent(word)?;
                if at == query && tokens.is(lambda, Op::OpenParen) {
                    lambda = tokens.parent(lambda)?;
                }
                if self.block(lambda) != Some(Block::Lambda)
                    || !self.checks().field_queries.contains(&(tokens.at(lambda), at))
                {
                    return None;
                }
                let site = self.invoked_field(tokens.parent(lambda)?, lambda)?;
                if at == query {
                    return (mask == FREE | FIELD_LAMBDA | LOCAL_MEMBER | LAMBDA).then_some(site);
                }
                return (mask == FREE | FIELD_LAMBDA | LOCAL_MEMBER | LAMBDA | UNEVALUATED
                    && tokens.parent(token) == Some(word + 1))
                .then_some(UNEVALUATED);
            }
            LocalCheck::AccessorQuery(query) => {
                if tokens.at(token) != at || !tokens.is_any_word(self.token(query), &[Symbol::SIZEOF, Symbol::ALIGNOF])
                {
                    return None;
                }
                let site = *self.checks().accessor_syntax.get(&u32::try_from(at).ok()?)?;
                match site {
                    LocalCheck::SelectedQuery { .. } if tokens.at(tokens.parent(token)?.checked_sub(1)?) == query => {
                        return self.checked_accessor(token, mask, site, arms);
                    }
                    LocalCheck::NestedAccessor(_) if query == at && mask & GETTER != 0 => site,
                    _ => return None,
                }
            }
            LocalCheck::GetterReturn(body) => {
                if mask & GETTER == 0
                    || tokens.at(tokens.parent(token)?) != body
                    || !tokens.is_word(token, Symbol::RETURN)
                    || !tokens.is(token + 1, Op::Semicolon)
                {
                    return None;
                }
                *self.checks().accessor_syntax.get(&u32::try_from(at).ok()?)?
            }
            LocalCheck::ConversionHead if mask & (GETTER | SETTER) != 0 => LocalCheck::AccessorMember,
            other => other,
        };
        if matches!(
            check,
            LocalCheck::AccessorMember
                | LocalCheck::AccessorRead(_)
                | LocalCheck::AccessorLiteral(_)
                | LocalCheck::AccessorCount
                | LocalCheck::AccessorBody { .. }
                | LocalCheck::NestedAccessor(_)
                | LocalCheck::LocalAccessor(_)
                | LocalCheck::StoredAccessor { .. }
        ) {
            let nested = matches!(check, LocalCheck::AccessorBody { nested: true, .. } | LocalCheck::NestedAccessor(_));
            if tokens.at(token) != at || nested != (mask & LOCAL_MEMBER == 0) {
                return None;
            }
            return self.checked_accessor(token, mask, check, arms);
        }
        if finding.offsets.len() == 1 && tokens.at(token) == at && self.formed_member(token, mask, check, arms) {
            return Some(LOCAL_MEMBER);
        }
        match check {
            LocalCheck::RepeatedMember { first, second }
                if mask == FREE | LOCAL_MEMBER | OPEN_ARM || mask == FREE | LOCAL_MEMBER | FULL_FUNCTION =>
            {
                let class = self.member_scope(second)?;
                return (finding.offsets.is_empty()
                    && self.block(class) == Some(Block::Type)
                    && tokens.parent(first) == Some(class)
                    && matches!(tokens.op(first + 1), Some(Op::Semicolon | Op::Comma | Op::Assign))
                    && first < second
                    && self.of(first, DEPTH) == mask
                    && self.of(second, DEPTH) == mask)
                    .then_some(LOCAL_MEMBER);
            }
            LocalCheck::RepeatedMember { .. } if mask != CLASS_BODY | FIELD_LAMBDA | LAMBDA | LOCAL_MEMBER => {
                return None
            }
            LocalCheck::FieldLocal | LocalCheck::RepeatedMember { .. } | LocalCheck::ConversionHead => {
                return self.field_declaration(mask, check, at)
            }
            LocalCheck::MissingType => {
                let site = self.field_declaration(mask, check, at)?;
                return finding.offsets[1..]
                    .iter()
                    .all(|&other| self.field_declaration(mask, check, other) == Some(site))
                    .then_some(site);
            }
            LocalCheck::Declaration { part: LocalPart::FieldAttribute | LocalPart::PureMethod, made: None }
                if mask & FIELD_LAMBDA != 0 =>
            {
                return self.field_declaration(mask, check, at)
            }
            _ => {}
        }
        if let LocalCheck::Declaration { part, made } = check {
            return self.checked_declaration(mask, part, made, token);
        }
        if let LocalCheck::MethodField(class) = check {
            if mask != METHOD | LOCAL_MEMBER | OPEN_ARM || tokens.at(token) != at {
                return None;
            }
            let open = self.token(class as usize);
            return (tokens.at(open) == class as usize
                && self.block(open) == Some(Block::Type)
                && arms.start < class as usize
                && tokens.at(tokens.partner(open)?) < arms.end
                && (tokens.parent(token) == Some(open)
                    || tokens
                        .parent(token)
                        .is_some_and(|up| self.block(up) == Some(Block::Init) && tokens.parent(up) == Some(open))))
            .then_some(LOCAL_MEMBER);
        }
        if let LocalCheck::IndependentCall { class, body } = check {
            if tokens.at(token) != at || !tokens.is(token + 1, Op::OpenParen) {
                return None;
            }
            let mut parent = tokens.parent(token)?;
            let site = if let Some(start) = body {
                if tokens.at(parent) != start as usize || self.block(parent) != Some(Block::Function) {
                    return None;
                }
                parent = tokens.parent(parent)?;
                LOCAL_METHOD
            } else {
                LOCAL_MEMBER
            };
            if tokens.at(parent) != class as usize
                || self.block(parent) != Some(Block::Type)
                || arms.start >= class as usize
                || arms.end <= tokens.at(tokens.partner(parent)?)
            {
                return None;
            }
            let own = if body.is_some() { site | METHOD_UNUSED } else { site };
            let outer = mask & !own;
            let ordinary = outer == FREE | DEAD_ARM
                || outer == FREE | GENERIC_LAMBDA_UNUSED
                || outer == FREE | BEHIND_RETURN && (body.is_none() || self.follows_return(parent));
            let template = matches!(outer, PARTIAL_METHOD_UNUSED | CLASS_METHOD_UNUSED)
                || outer == FREE | TEMPLATE_USED | DEAD_ARM_IN_TEMPLATE;
            return (mask & own == own && (ordinary || body.is_some() && template)).then_some(site);
        }
        if let LocalCheck::BareReturn(start) = check {
            if mask != FREE | FULL_FUNCTION | LOCAL_METHOD | STATIC_METHOD || finding.rule != "return" {
                return None;
            }
            let body = tokens.parent(token)?;
            let class = tokens.parent(body)?;
            return (tokens.at(token) == at
                && tokens.at(body) == start
                && tokens.is_word(token, Symbol::RETURN)
                && tokens.is(token + 1, Op::Semicolon)
                && self.block(body) == Some(Block::Function)
                && self.block(class) == Some(Block::Type)
                && self.block(tokens.parent(class)?) == Some(Block::Function)
                && self.checks().specialized.contains(&(u32::try_from(start).ok()?, at)))
            .then_some(LOCAL_METHOD);
        }
        if let LocalCheck::Body(start) = check {
            let deduced = mask == FREE | LOCAL_METHOD | METHOD_UNUSED | BEHIND_RETURN;
            let matched = mask == FREE | LOCAL_METHOD | CONSTRUCTOR | MATCH_ARM;
            if finding.rule == "return" && (deduced || matched) {
                let body = tokens.parent(token)?;
                let class = tokens.parent(body)?;
                let outer = tokens.parent(class)?;
                return (tokens.at(token) == at
                    && tokens.at(body) == start as usize
                    && tokens.is_word(token.checked_sub(1)?, Symbol::RETURN)
                    && tokens.is_number(token)
                    && tokens.is(token + 1, Op::Semicolon)
                    && self.block(body) == Some(Block::Function)
                    && self.block(class) == Some(Block::Type)
                    && self.checks().classes.get(&tokens.at(class)) == Some(&false)
                    && (deduced
                        && self.block(outer) == Some(Block::Function)
                        && !self.is_behind(outer, class)
                        && self.is_behind(body, token)
                        || matched
                            && self.block(outer) == Some(Block::Control)
                            && tokens.is(outer.checked_sub(1)?, Op::FatArrow)))
                .then_some(LOCAL_METHOD);
            }
        }
        if mask == FREE | FULL_FUNCTION | LOCAL_METHOD | METHOD_UNUSED {
            let LocalCheck::Body(start) = check else { return None };
            let body = self.token(start as usize);
            let class = tokens.parent(body)?;
            return (tokens.at(token) == at
                && tokens.at(body) == start as usize
                && self.block(body) == Some(Block::Function)
                && self.block(class) == Some(Block::Type)
                && self.block(tokens.parent(class)?) == Some(Block::Function)
                && self.checks().specialized.contains(&(start, at)))
            .then_some(LOCAL_METHOD);
        }
        if tokens.at(token) != at
            || mask & FREE == 0
            || mask & (DEAD_ARM | OPEN_ARM | GENERIC_LAMBDA_UNUSED | FIELD_LAMBDA) == 0
        {
            return None;
        }
        let checks = self.checks();
        if check == LocalCheck::Constant && !checks.constants.contains(&(at as u32)) {
            return None;
        }
        let mut parents = std::iter::successors(tokens.parent(token), |&up| tokens.parent(up));
        let mut lambda = None;
        let class = loop {
            let up = parents.next()?;
            match self.block(up) {
                Some(Block::Lambda) if lambda.is_none() => lambda = Some(up),
                Some(Block::Lambda) => return None,
                Some(Block::Control) if tokens.is(up.wrapping_sub(1), Op::FatArrow) => return None,
                Some(Block::Type) => break up,
                _ => {}
            }
        };
        if let LocalCheck::Body(start) = check {
            let body = self.token(start as usize);
            if tokens.at(body) != start as usize
                || !tokens.is(body, Op::OpenBrace)
                || tokens.parent(body) != Some(class)
                || !(body < token && token < tokens.partner(body)?)
                || lambda.is_some_and(|up| up != body)
                || lambda.is_none() && mask & LOCAL_METHOD == 0
            {
                return None;
            }
        }
        let outer_lambda = *checks.classes.get(&tokens.at(class))?;
        if let Some(body) = lambda {
            if tokens.parent(body) != Some(class) || mask != FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA {
                return None;
            }
            return self.invoked_field(class, body);
        }
        if outer_lambda != (mask & GENERIC_LAMBDA_UNUSED != 0)
            || arms.start >= tokens.at(class)
            || arms.end <= tokens.at(tokens.partner(class)?)
        {
            return None;
        }
        let own = mask & !(FREE | DEAD_ARM | OPEN_ARM | GENERIC_LAMBDA_UNUSED);
        if own == LOCAL_MEMBER {
            return Some(LOCAL_MEMBER);
        }
        (own & LOCAL_METHOD != 0
            && matches!(own & !LOCAL_METHOD, METHOD | METHOD_UNUSED | STATIC_METHOD | CONSTRUCTOR | DESTRUCTOR))
        .then_some(LOCAL_METHOD)
    }
}

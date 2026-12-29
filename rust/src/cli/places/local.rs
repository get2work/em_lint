use super::{
    Answers, Block, Finding, HashMap, Op, Places, Range, Symbol, ACCESSOR_TYPE, BEHIND_RETURN, CLASS_BODY, CLASS_HEAD,
    CLASS_METHOD_UNUSED, CONSTRUCTOR, DEAD_ARM, DEAD_ARM_IN_TEMPLATE, DEFER_BEHIND_RETURN, DEPTH, DESTRUCTOR,
    FIELD_LAMBDA, FREE, FULL_FUNCTION, FULL_METHOD_USED, FULL_USED, FUNCTION_HEAD, GENERIC_LAMBDA_UNUSED, GETTER,
    LAMBDA, LOCAL_MEMBER, LOCAL_METHOD, MATCH_ARM, METHOD, METHOD_UNUSED, NESTED, OPEN_ARM, PARTIAL_METHOD_UNUSED,
    SETTER, STATIC_METHOD, TEMPLATE_USED, WRITTEN_INSIDE,
};
use crate::base::{has_entry_point, HashSet, LocalCheck, LocalPart};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprKind, StmtKind, TypeNode};
use crate::model::typer::Typer;
use crate::model::Analysis;

#[derive(Default)]
pub(super) struct Checks {
    constants: HashSet<u32>,
    classes: HashMap<usize, bool>,
    invoked: HashMap<usize, usize>,
    setter_types: HashMap<u32, u32>,
    properties: HashMap<(usize, bool), Vec<usize>>,
    field_classes: HashMap<usize, usize>,
    missing: HashSet<usize>,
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

fn field_call<'a>(program: &'a Program, field: &Decl) -> Option<(&'a Decl, usize)> {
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
    Some((lambda, program.stmts[lambda.body?.0 as usize].1.start as usize))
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

impl Checks {
    fn read(typer: &mut Typer) -> Checks {
        let mut checks = Checks::default();
        let program = &typer.program;
        if !program.stuck.is_empty() {
            return checks;
        }
        checks.constants = constant_sites(program);
        checks.setter_types = typer.setter_types();
        for &(property, at, assigned) in &typer.property_uses {
            checks.properties.entry((property as usize, assigned)).or_default().push(at as usize);
        }
        let mut calls = HashSet::default();
        for (index, class) in program.decls.iter().enumerate() {
            if class.kind == DeclKind::Field && class.live == Live::Always {
                if let Some((_, start)) = field_call(program, class) {
                    calls.insert(start);
                }
            }
            if class.kind != DeclKind::Class {
                continue;
            }
            if let Some(start) = field_class(program, class) {
                checks.field_classes.insert(class.at as usize, start);
            }
            let Some((open, lambda)) = independent(program, DeclId(index as u32)) else { continue };
            checks.classes.insert(open, lambda);
            if lambda {
                continue;
            }
            let Some(inner) = class.inner else { continue };
            let Some(object) = program.scope_of(inner).local_object else { continue };
            let members = || program.scope_of(inner).decls().map(|id| program.decl(id));
            if members().any(|member| member.kind == DeclKind::Constructor) {
                continue;
            }
            for field in members().filter(|field| field.kind == DeclKind::Field) {
                if let Some((_, body)) = field_call(program, field).filter(|(lambda, _)| lambda.params.is_empty()) {
                    checks.invoked.insert(body, object as usize);
                }
            }
        }
        checks.field_classes.retain(|_, start| calls.contains(start));
        if !checks.field_classes.is_empty() || !checks.invoked.is_empty() {
            checks.missing = program.decls.iter().filter_map(|decl| absent_type(typer, decl, &checks)).collect();
        }
        checks
    }
}

impl Answers {
    pub(super) fn proves_formation(&self, scopes: &Places, finding: &Finding, mask: u64, key: &str) -> bool {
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
            if mask != CLASS_BODY | FULL_USED
                || part != LocalPart::FieldAttribute
                || !scopes.direct_object(scopes.token(object as usize))
            {
                return false;
            }
        }
        let ordinary = |site: u64| {
            let own = FREE | LOCAL_MEMBER | site;
            mask & own == own && matches!(mask & !own, 0 | OPEN_ARM | DEAD_ARM | FULL_FUNCTION)
        };
        match (finding.rule, key) {
            ("declaration", "_ is no attribute of a field" | "_ is no attribute of a function") => {
                let gap = scopes.unit.source_text.get(at.saturating_sub(2)..tokens.at(token));
                let attribute = gap.and_then(|gap| gap.trim_end().strip_prefix("[[")?.strip_suffix("]]"));
                let reported = finding.message.strip_prefix("`[[").and_then(|s| s.split_once("]]`"));
                attribute.zip(reported).is_some_and(|(name, (found, _))| found == name.trim())
                    && (made.is_some()
                        || ordinary(0)
                        || mask == FREE | LOCAL_MEMBER | BEHIND_RETURN
                        || mask == FREE | LOCAL_MEMBER | DEFER_BEHIND_RETURN
                        || mask == FREE | LOCAL_MEMBER | GENERIC_LAMBDA_UNUSED
                            && scopes.checked_declaration(mask, part, None, token).is_some())
            }
            ("declaration", "the concept _ cannot be declared inside a class") => {
                ordinary(FUNCTION_HEAD)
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

    fn invoked_field(&self, class: usize, body: usize) -> Option<u64> {
        let tokens = self.tokens;
        let object = self.token(*self.checks().invoked.get(&tokens.at(body))?);
        (object > tokens.partner(class)? && tokens.parent(object) == tokens.parent(class) && self.direct_object(object))
            .then_some(FIELD_LAMBDA)
    }

    pub(super) fn checked_place(&self, finding: &Finding, mask: u64, arms: &Range<usize>) -> Option<u64> {
        let check = finding.local?;
        let at = match (check, finding.offsets.as_slice()) {
            (LocalCheck::RepeatedMember { first, second }, []) => {
                if mask != CLASS_BODY | FIELD_LAMBDA | LAMBDA | LOCAL_MEMBER
                    || self.tokens.name(first)? != self.tokens.name(second)?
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
        ) {
            let nested = matches!(check, LocalCheck::AccessorBody { nested: true, .. });
            if tokens.at(token) != at || nested != (mask & LOCAL_MEMBER == 0) {
                return None;
            }
            return self.checked_accessor(token, mask, check, arms);
        }
        match check {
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
            let ordinary = outer == FREE | DEAD_ARM || outer == FREE | GENERIC_LAMBDA_UNUSED;
            let template = matches!(outer, PARTIAL_METHOD_UNUSED | CLASS_METHOD_UNUSED)
                || outer == FREE | TEMPLATE_USED | DEAD_ARM_IN_TEMPLATE;
            return (mask & own == own && (ordinary || body.is_some() && template)).then_some(site);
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

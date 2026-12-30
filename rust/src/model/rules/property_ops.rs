mod selected;

use std::cell::OnceCell;

use super::{classes, code, constants, jumps, lambdas, method, templates};
use super::{Decl, DeclId, DeclKind, ExprId, ExprKind, Extent, Flags, Found, Init, Kind, Live, Problem, Program};
use super::{ScopeKind, Symbol, TypeNode, Typer};
use crate::base::{HashMap, HashSet, LocalCheck};
use crate::model::program::Access;
use crate::model::syntax::{List, Literal, StmtId, StmtKind};
use crate::model::typer::{CONST_OBJECT, NO_ADDRESS, NO_COPY};
use crate::model::words::Op;

struct Body {
    setter: bool,
    statements: List,
    proof: LocalCheck,
}

fn numeric(p: &Program, value: ExprId) -> bool {
    matches!(p.expr_kind(value), ExprKind::Literal(Literal::Number(_, Some(_))))
}

fn generic(p: &Program, lambda: &Decl) -> bool {
    if !lambda.templates.is_empty() || lambda.constraint.is_some() || lambda.flags.has(Flags::VARIADIC) {
        return false;
    }
    let mut inferred = false;
    for id in p.list(lambda.params) {
        let param = p.decl(id);
        let Some(ty) = param.ty else { return false };
        if param.flags.has(Flags::PACK) {
            return false;
        }
        if p.node(ty) == TypeNode::Auto {
            inferred = true;
        } else if method::number(p, ty).is_none() {
            return false;
        }
    }
    inferred
}

fn stored(typer: &Typer) -> HashMap<DeclId, Option<u32>> {
    let p = &typer.program;
    let mut closures = HashMap::default();
    for &id in typer.bodies.keys() {
        let f = p.decl(id);
        if f.kind != DeclKind::Function
            || f.scope != Program::FILE
            || f.live != Live::Always
            || !f.templates.is_empty()
            || f.arguments.is_some()
            || f.constraint.is_some()
        {
            continue;
        }
        let Some(body) = f.body else { continue };
        let StmtKind::Block(list) = p.stmt_kind(body) else { continue };
        for stmt in p.list(list) {
            match p.stmt_kind(stmt) {
                StmtKind::Local(vars) if vars.len() == 1 => {
                    let Some(var) = p.list(vars).next() else { continue };
                    let decl = p.decl(var);
                    let Init::Value(value) = decl.init else { continue };
                    let ExprKind::Lambda(lambda) = p.expr_kind(value) else { continue };
                    let scope = p.scope_of(decl.scope);
                    if decl.kind == DeclKind::Variable
                        && decl.live == Live::Always
                        && decl.ty.is_some_and(|ty| p.node(ty) == TypeNode::Auto)
                        && !scope.unsure
                        && scope.opened.is_empty()
                        && scope.named(decl.name).eq([var])
                        && generic(p, p.decl(lambda))
                    {
                        closures.insert(lambda, None);
                    }
                }
                StmtKind::Expr(value) if !closures.is_empty() => {
                    let ExprKind::Call { callee, args } = p.expr_kind(value) else { continue };
                    let ExprKind::Name { path, scope } = p.expr_kind(callee) else { continue };
                    if path.global || !matches!(p.path(path), [part] if part.args.is_none()) {
                        continue;
                    }
                    let Found::Decl(var) = p.found(callee, &typer.library) else { continue };
                    let decl = p.decl(var);
                    let Init::Value(init) = decl.init else { continue };
                    let ExprKind::Lambda(lambda) = p.expr_kind(init) else { continue };
                    if decl.scope == scope
                        && decl.at < typer.start(callee)
                        && p.decl(lambda).params.len() == args.len()
                        && p.list(args).all(|arg| numeric(p, arg))
                    {
                        if let Some(call) = closures.get_mut(&lambda) {
                            *call = Some(typer.start(callee));
                        }
                    }
                }
                StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque | StmtKind::Quiet => break,
                _ => {}
            }
        }
    }
    closures
}

impl Typer {
    pub(in crate::model) fn direct_property_uses(&self) -> HashSet<(u32, bool)> {
        let mut selected = HashSet::default();
        if self.property_uses.is_empty() {
            return selected;
        }
        let p = &self.program;
        let uses: HashMap<_, _> = self.property_uses.iter().map(|&(at, site, write)| ((site, write), at)).collect();
        for &id in self.bodies.keys() {
            let f = p.decl(id);
            if f.scope != Program::FILE
                || f.kind != DeclKind::Function
                || f.live != Live::Always
                || !f.templates.is_empty()
                || f.arguments.is_some()
                || f.constraint.is_some()
            {
                continue;
            }
            let Some(block) = f.body else { continue };
            let StmtKind::Block(list) = p.stmt_kind(block) else { continue };
            for stmt in p.list(list) {
                let (member, write) = match p.stmt_kind(stmt) {
                    StmtKind::Local(_) => continue,
                    StmtKind::Expr(expr) => match p.expr_kind(expr) {
                        ExprKind::Assign { op: Op::Assign, target, value } if numeric(p, value) => (target, true),
                        _ => continue,
                    },
                    StmtKind::Return(Some(value)) => (value, false),
                    _ => break,
                };
                if let ExprKind::Member { path, arrow: false, .. } = p.expr_kind(member) {
                    if let [part] = p.path(path) {
                        if let Some(&property) = uses.get(&(part.at, write)) {
                            selected.insert((property, write));
                        }
                    }
                }
                if !write {
                    break;
                }
            }
        }
        selected
    }

    pub(in crate::model) fn selected_accessor(&self, id: DeclId, selected: &HashSet<(u32, bool)>) -> bool {
        let Some(accessor) = body(self, id, &OnceCell::new()) else { return false };
        let LocalCheck::SelectedQuery { property, setter, .. } = accessor.proof else { return false };
        selected.contains(&(property, setter))
    }
}

fn body(typer: &Typer, id: DeclId, closures: &OnceCell<HashMap<DeclId, Option<u32>>>) -> Option<Body> {
    let p = &typer.program;
    let function = p.decl(id);
    if function.kind != DeclKind::Function || function.live != Live::Always || function.access != Access::Public {
        return None;
    }
    let tokens = &p.tokens;
    let setter = match tokens.names.text(function.name) {
        "get" => false,
        "set" => true,
        _ => return None,
    };
    let scope = p.scope_of(function.scope);
    let class = scope.owner?;
    let owner = p.decl(class);
    if scope.kind != ScopeKind::Class
        || !typer.is_plain_class(class)
        || owner.inner != Some(function.scope)
        || owner.flags.has(Flags::UNION.with(Flags::INTERFACE))
        || !p.bases_of(class).is_empty()
    {
        return None;
    }
    let open = tokens.at_offset(function.at) + 1;
    let end = tokens.partner(open)?;
    if !tokens.is(open, Op::OpenBrace) || function.tokens != Some((open + 1, end)) {
        return None;
    }
    let mut property = open.checked_sub(2)?;
    if setter && tokens.is(property, Op::CloseBrace) {
        property = tokens.partner(property)?.checked_sub(2)?;
    }
    if !tokens.is(property, Op::OpenBrace)
        || tokens.name(property + 1).is_none_or(|word| tokens.names.text(word) != "get")
        || !tokens.is(property + 2, Op::OpenBrace)
    {
        return None;
    }
    let after_get = tokens.partner(property + 2)? + 1;
    let close = tokens.partner(property)?;
    if after_get != close
        && (tokens.name(after_get).is_none_or(|word| tokens.names.text(word) != "set")
            || !tokens.is(after_get + 1, Op::OpenBrace)
            || tokens.partner(after_get + 1)? + 1 != close)
    {
        return None;
    }
    let name = property.checked_sub(1)?;
    let mut named = scope.named(tokens.name(name)?);
    let field = p.decl(named.next()?);
    if close <= end
        || named.next().is_some()
        || field.kind != DeclKind::Property
        || field.at != tokens.get(name).at
        || field.access != Access::Public
        || !field.flags.has(Flags::PLAIN_GETTER)
        || setter && field.flags.has(Flags::READ_ONLY)
        || method::number(p, field.ty?).is_none()
    {
        return None;
    }
    let start = tokens.get(open).at;
    let home = p.scope_of(owner.scope);
    let proof = match home.kind {
        ScopeKind::Block => {
            let mut parent = home;
            while parent.kind == ScopeKind::Block {
                if parent.unsure || !parent.opened.is_empty() {
                    return None;
                }
                parent = p.scope_of(parent.parent?);
            }
            let enclosing = parent.owner?;
            let f = p.decl(enclosing);
            if parent.kind != ScopeKind::Function || parent.unsure {
                return None;
            }
            match f.kind {
                DeclKind::Lambda => LocalCheck::StoredAccessor {
                    body: start,
                    call: *closures.get_or_init(|| stored(typer)).get(&enclosing)?,
                },
                DeclKind::Function
                    if f.scope == Program::FILE
                        && f.templates.is_empty()
                        && f.arguments.is_none()
                        && f.constraint.is_none()
                        && f.live == Live::Always
                        && typer.bodies.contains_key(&enclosing) =>
                {
                    LocalCheck::LocalAccessor(start)
                }
                _ => return None,
            }
        }
        ScopeKind::File if owner.scope == Program::FILE && !typer.property_uses.is_empty() => {
            LocalCheck::SelectedQuery { body: start, property: field.at, setter }
        }
        ScopeKind::Class if typer.is_plain_class(home.owner?) && p.decl(home.owner?).scope == Program::FILE => {
            LocalCheck::NestedAccessor(start)
        }
        _ => return None,
    };
    let StmtKind::Block(statements) = p.stmt_kind(function.body?) else { return None };
    Some(Body { setter, statements, proof })
}

impl Body {
    fn called(&self) -> bool {
        matches!(self.proof, LocalCheck::StoredAccessor { call: Some(_), .. })
    }

    fn nested(&self) -> bool {
        matches!(self.proof, LocalCheck::NestedAccessor(_))
    }

    fn capture(&self, typer: &Typer, lambda: &Decl) -> Option<(u32, &'static Kind)> {
        let p = &typer.program;
        if !lambda.templates.is_empty() || lambda.constraint.is_some() || lambda.flags.has(Flags::VARIADIC) {
            return None;
        }
        for (i, item) in p.list(lambda.inits).enumerate() {
            match p.expr_kind(item) {
                ExprKind::Capture { name: None, .. }
                    if i > 0
                        && self.setter
                        && (self.called() || matches!(self.proof, LocalCheck::LocalAccessor(_))) =>
                {
                    return Some((typer.start(item), &lambdas::ALL_LATER));
                }
                ExprKind::Capture { by_reference: true, value: Some(value), .. }
                    if self.nested() && !self.setter && numeric(p, value) =>
                {
                    return Some((typer.start(item), &lambdas::VALUE_BY_REFERENCE));
                }
                ExprKind::Capture { name: Some(name), value: None, .. }
                    if self.nested() && self.setter && lambda.inits.len() == 1 =>
                {
                    let param = p.list::<DeclId>(lambda.params).map(|id| p.decl(id)).find(|arg| arg.name == name)?;
                    return Some((param.at, &lambdas::PARAMETER));
                }
                _ => {}
            }
        }
        None
    }

    fn variable(&self, typer: &Typer, decl: &Decl) -> Option<(u32, &'static Kind)> {
        let p = &typer.program;
        if decl.kind != DeclKind::Variable
            || decl.live != Live::Always
            || p.scope_of(decl.scope).unsure
            || decl.flags.has(Flags::STATIC.with(Flags::EXTERN))
        {
            return None;
        }
        let ty = p.node(decl.ty?);
        let stored = matches!(self.proof, LocalCheck::StoredAccessor { .. });
        if decl.init == Init::None && stored {
            if let TypeNode::Array(element, size) = ty {
                method::number(p, element)?;
                return match size {
                    None if self.setter => Some((decl.at, &constants::UNSIZED)),
                    Some(size) if self.setter && self.called() && method::direct_call(typer, size) => {
                        Some((typer.start(size), &constants::SIZE_FUNCTION))
                    }
                    Some(size) if !self.setter => {
                        let Found::Decl(id) = p.found(size, &typer.library) else { return None };
                        let local = p.decl(id);
                        method::number(p, local.ty?)?;
                        (local.kind == DeclKind::Variable
                            && local.scope == decl.scope
                            && local.at < decl.at
                            && local.init == Init::None
                            && local.flags == Flags::default())
                        .then_some((typer.start(size), &constants::SIZE_VARIABLE))
                    }
                    _ => None,
                };
            }
            if self.called() && self.setter {
                let (at, matches) = method::argument(typer, ty)?;
                return matches(&templates::TYPE_FOR_VALUE).then_some((at, &templates::TYPE_FOR_VALUE));
            }
            if self.called() && !self.setter {
                let TypeNode::Named { path, scope } = ty else { return None };
                let Found::Decl(id) = p.find_path(path, scope, &typer.library) else { return None };
                return (typer.is_plain_class(id)
                    && p.decl(id).scope == Program::FILE
                    && p.decl(id).at < decl.at
                    && p.bases_of(id).is_empty())
                .then_some((decl.at, &classes::NO_DEFAULT));
            }
        }
        let Init::Value(value) = decl.init else { return None };
        match p.expr_kind(value) {
            ExprKind::Lambda(id) if ty == TypeNode::Auto => self.capture(typer, p.decl(id)),
            ExprKind::Unary { op: Op::Amp, value: operand, postfix: false }
                if self.setter && !stored && matches!(ty, TypeNode::Pointer(_)) && numeric(p, operand) =>
            {
                Some((typer.start(operand), &NO_ADDRESS))
            }
            ExprKind::Binary { op: Op::Star, left, right }
                if self.setter
                    && stored
                    && decl.flags.has(Flags::CONSTEXPR)
                    && numeric(p, left)
                    && numeric(p, right) =>
            {
                Some((typer.start(value), &constants::OVERFLOW))
            }
            ExprKind::Member { base, path, arrow: false } if !self.setter && self.called() => {
                let [part] = p.path(path) else { return None };
                let Found::Decl(id) = p.found(base, &typer.library) else { return None };
                let source = p.decl(id);
                (source.kind == DeclKind::Variable
                    && source.scope == decl.scope
                    && source.at < decl.at
                    && matches!(p.node(source.ty?), TypeNode::Const(_)))
                .then_some((part.at, &CONST_OBJECT))
            }
            ExprKind::Name { .. } if self.setter && self.nested() => {
                let Found::Decl(id) = p.found(value, &typer.library) else { return None };
                let source = p.decl(id);
                (source.kind == DeclKind::Variable && source.scope == decl.scope && source.at < decl.at)
                    .then_some((typer.start(value), &NO_COPY))
            }
            _ => None,
        }
    }

    fn query(&self, typer: &Typer, stmt: StmtId) -> Option<u32> {
        let p = &typer.program;
        let expr = match p.stmt_kind(stmt) {
            StmtKind::Return(Some(value)) if !self.setter => value,
            StmtKind::Local(list) if self.setter && list.len() == 1 => {
                let decl = p.decl(p.list(list).next()?);
                let Init::Value(value) = decl.init else { return None };
                if decl.kind != DeclKind::Variable || decl.live != Live::Always || p.node(decl.ty?) != TypeNode::Auto {
                    return None;
                }
                value
            }
            _ => return None,
        };
        if p.expr_kind(expr) != ExprKind::SizeOf {
            return None;
        }
        let tokens = &p.tokens;
        let word = tokens.at_offset(typer.start(expr));
        if self.nested() {
            return (!self.setter
                && tokens.name(word) == Some(Symbol::SIZEOF)
                && tokens.is(word + 1, Op::OpenParen)
                && tokens.partner(word + 1)? == word + 2)
                .then_some(typer.start(expr));
        }
        if !matches!(self.proof, LocalCheck::SelectedQuery { .. })
            || self.setter && tokens.name(word) != Some(Symbol::ALIGNOF)
        {
            return None;
        }
        typer.named_query(expr)
    }
}

impl Typer {
    pub(crate) fn field_query(&self, id: DeclId, stmt: StmtId) -> Option<u32> {
        let p = &self.program;
        let kind = p.stmt_kind(stmt);
        let expr = match kind {
            StmtKind::Return(Some(expr)) => expr,
            StmtKind::Defer(inner) => {
                let StmtKind::Expr(expr) = p.stmt_kind(inner) else { return None };
                expr
            }
            _ => return None,
        };
        if self.field_statement(id, self.start(expr))? != kind {
            return None;
        }
        if let ExprKind::Cast { ty, value, .. } = p.expr_kind(expr) {
            let TypeNode::Named { path, .. } = p.node(ty) else { return None };
            if !matches!(p.path(path), [part] if part.name == Symbol::VOID) || p.expr_kind(value) != ExprKind::SizeOf {
                return None;
            }
            let tokens = &p.tokens;
            let word = tokens.at_offset(self.start(value));
            return (tokens.name(word) == Some(Symbol::SIZEOF)
                && tokens.is(word + 1, Op::OpenParen)
                && tokens.partner(word + 1)? == word + 2)
                .then_some(self.start(value));
        }
        if !matches!(kind, StmtKind::Return(_)) || p.expr_kind(expr) != ExprKind::SizeOf {
            return None;
        }
        self.named_query(expr)
    }

    fn named_query(&self, expr: ExprId) -> Option<u32> {
        let p = &self.program;
        let tokens = &p.tokens;
        let word = tokens.at_offset(self.start(expr));
        let alignment = match tokens.name(word)? {
            Symbol::ALIGNOF => true,
            Symbol::SIZEOF => false,
            _ => return None,
        };
        if !tokens.is(word + 1, Op::OpenParen) || tokens.partner(word + 1)? != word + 3 {
            return None;
        }
        let scope = *p.homes.get(&expr)?;
        let locals = p.scope_of(scope);
        if locals.unsure || !locals.opened.is_empty() {
            return None;
        }
        let at = tokens.get(word + 2).at;
        let name = tokens.name(word + 2)?;
        match p.find(&[name], false, scope, at, &self.library) {
            Found::Decl(id) if alignment && locals.named(name).eq([id]) => {
                let local = p.decl(id);
                method::number(p, local.ty?)?;
                (local.kind == DeclKind::Variable
                    && local.scope == scope
                    && local.at < at
                    && local.live == Live::Always)
                    .then_some(at)
            }
            Found::Functions(set) if !alignment && set.len() == 1 => {
                let f = p.decl(set[0]);
                (f.scope == Program::FILE
                    && f.kind == DeclKind::Function
                    && f.at < at
                    && f.body.is_some()
                    && f.templates.is_empty()
                    && f.arguments.is_none()
                    && f.constraint.is_none()
                    && p.scope_of(Program::FILE).named(name).eq([set[0]])
                    && !self.library.has_function_somewhere(tokens.names.text(name)))
                .then_some(at)
            }
            _ => None,
        }
    }
}

impl Body {
    fn operation(&self, typer: &Typer, stmt: StmtId) -> Option<(u32, &'static Kind)> {
        let p = &typer.program;
        let kind = p.stmt_kind(stmt);
        let at = p.stmts[stmt.0 as usize].1.start;
        match kind {
            StmtKind::Local(locals) if locals.len() == 1 => self.variable(typer, p.decl(p.list(locals).next()?)),
            StmtKind::Throw(Some(value)) if self.setter && self.called() && method::direct_call(typer, value) => {
                Some((at, &code::THROW_VOID))
            }
            StmtKind::Try { .. } if self.setter && self.nested() => {
                let (at, matches) = method::operation(typer, kind, at)?;
                matches(&jumps::CATCH_ALL_FIRST).then_some((at, &jumps::CATCH_ALL_FIRST))
            }
            StmtKind::Quiet if self.nested() => {
                let start = p.tokens.at_offset(at);
                if self.setter && p.tokens.name(start) == Some(Symbol::GOTO) {
                    Some((at, &jumps::GOTO_SKIPS))
                } else if !self.setter && p.tokens.is(start + 1, Op::Colon) {
                    Some((at, &jumps::LABEL_TWICE))
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    if p.extent != Extent::Whole
        || !p.stuck.is_empty()
        || p.scope_of(Program::FILE).unsure
        || !p.decls.iter().any(|d| d.kind == DeclKind::Property)
    {
        return;
    }
    let closures = OnceCell::new();
    let mut sites = HashMap::default();
    let mut operations = HashMap::default();
    for &id in typer.bodies.keys() {
        let Some(body) = body(typer, id, &closures) else { continue };
        for stmt in p.list::<StmtId>(body.statements) {
            if p.stmt_kind(stmt) == StmtKind::Return(None)
                && !body.setter
                && (matches!(body.proof, LocalCheck::LocalAccessor(_)) || body.called())
            {
                typer.accessor_syntax.insert(p.stmts[stmt.0 as usize].1.start, body.proof);
            }
            if let Some(at) = body.query(typer, stmt) {
                typer.accessor_syntax.insert(at, body.proof);
            }
            if let LocalCheck::SelectedQuery { body, property, setter } = body.proof {
                if p.unread.is_empty() {
                    if let Some((at, expected)) = selected::operation(typer, p.stmt_kind(stmt), setter) {
                        let proof = LocalCheck::SelectedOperation { body, property, setter, at };
                        if matches!(expected, selected::Expected::LambdaReturn) {
                            typer.accessor_syntax.insert(at, proof);
                        } else {
                            operations.insert(at, (proof, expected));
                        }
                    }
                }
            } else if let Some((at, expected)) = body.operation(typer, stmt) {
                sites.insert(at, (body.proof, expected));
            }
            if matches!(typer.program.stmt_kind(stmt), StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque) {
                break;
            }
        }
    }
    if sites.is_empty() && operations.is_empty() {
        return;
    }
    for report in &mut typer.reports {
        if let Some((proof, expected)) = operations.get(&report.at) {
            if report.local.is_none()
                && !report.in_instance
                && report.live == Live::Always
                && expected.matches(report.problem)
            {
                report.local = Some(*proof);
            }
            continue;
        }
        let Some(&(proof, expected)) = sites.get(&report.at) else { continue };
        let Problem::Other { kind, .. } = report.problem else { continue };
        if kind != expected || report.live != Live::Always || report.in_instance {
            continue;
        }
        let same_body = match (report.local, proof) {
            (Some(LocalCheck::AccessorRead(read)), LocalCheck::StoredAccessor { body, .. }) => {
                kind == &CONST_OBJECT && read == body
            }
            (
                Some(LocalCheck::Body(start) | LocalCheck::AccessorLiteral(start)),
                LocalCheck::StoredAccessor { body, .. },
            ) => kind != &CONST_OBJECT && start == body,
            (None, _) => kind != &CONST_OBJECT,
            _ => false,
        };
        if same_body {
            report.local = Some(proof);
        }
    }
}

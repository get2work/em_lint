use super::{classes, code, constants, declarations, format, templates};
use crate::base::{HashMap, LocalCheck};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{CastKind, ExprId, ExprKind, List, Literal, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::{self, Typer};
use crate::model::types::{Number, TyKind};
use crate::model::words::{Op, Symbol};

struct Body {
    start: u32,
    statements: List,
    nested: bool,
    setter: bool,
}

impl Typer {
    fn property_body(&self, id: DeclId) -> Option<Body> {
        let program = &self.program;
        let function = program.decl(id);
        if function.kind != DeclKind::Function || function.live != Live::Always || function.access != Access::Public {
            return None;
        }
        let tokens = &program.tokens;
        let setter = match tokens.names.text(function.name) {
            "get" => false,
            "set" => true,
            _ => return None,
        };
        let scope = program.scope_of(function.scope);
        let class = scope.owner?;
        let owner = program.decl(class);
        if scope.kind != ScopeKind::Class || !self.is_plain_class(class) || owner.inner != Some(function.scope) {
            return None;
        }
        let home = program.scope_of(owner.scope);
        let nested = match home.kind {
            ScopeKind::Block => false,
            ScopeKind::Class
                if self.is_plain_class(home.owner?) && program.decl(home.owner?).scope == Program::FILE =>
            {
                true
            }
            _ => return None,
        };
        let word = tokens.at_offset(function.at);
        let open = word + 1;
        if !tokens.is(open, Op::OpenBrace) || function.tokens != Some((open + 1, tokens.partner(open)?)) {
            return None;
        }
        let mut before = word.checked_sub(1)?;
        if setter && tokens.is(before, Op::CloseBrace) {
            before = tokens.partner(before)?.checked_sub(2)?;
        }
        if !tokens.is(before, Op::OpenBrace) {
            return None;
        }
        let name = before.checked_sub(1)?;
        let mut named = scope.named(tokens.name(name)?);
        let property = program.decl(named.next()?);
        if named.next().is_some()
            || property.kind != DeclKind::Property
            || property.at != tokens.get(name).at
            || !property.flags.has(Flags::PLAIN_GETTER)
            || setter && property.flags.has(Flags::READ_ONLY)
            || tokens.partner(before)? <= tokens.partner(open)?
        {
            return None;
        }
        let StmtKind::Block(statements) = program.stmt_kind(function.body?) else { return None };
        Some(Body { start: tokens.get(open).at, statements, nested, setter })
    }

    pub(in crate::model) fn local_getter_statements(&self, id: DeclId) -> Option<List> {
        let body = self.property_body(id)?;
        (!body.nested && !body.setter).then_some(body.statements)
    }

    fn direct_variables(&self, statements: List) -> impl Iterator<Item = &Decl> {
        let program = &self.program;
        program.list(statements).filter_map(|stmt| {
            let StmtKind::Local(locals) = program.stmt_kind(stmt) else { return None };
            let decl = program.decl(program.list(locals).next()?);
            (locals.len() == 1
                && decl.kind == DeclKind::Variable
                && decl.live == Live::Always
                && !program.scope_of(decl.scope).unsure)
                .then_some(decl)
        })
    }

    fn fixed_class(&self, id: DeclId) -> bool {
        let class = self.program.decl(id);
        class.kind == DeclKind::Class
            && class.scope == Program::FILE
            && !class.templates.is_empty()
            && class.arguments.is_none()
            && !class.flags.has(Flags::INCOMPLETE.with(Flags::FRIEND))
            && class.inner.is_some_and(|inner| !self.program.scope_of(inner).unsure)
            && class.constraint.is_none()
            && self.program.scope_of(class.scope).named(class.name).count() == 1
            && self.program.list::<DeclId>(class.templates).all(|id| {
                let param = self.program.decl(id);
                !param.flags.has(Flags::PACK)
                    && !(param.kind == DeclKind::TypeParameter && param.ty.is_some())
                    && param.init == Init::None
                    && param.tokens.is_none()
            })
    }

    fn setter_count(&self, decl: &Decl) -> Option<u32> {
        let program = &self.program;
        let TypeNode::Named { path, scope } = program.node(decl.ty?) else { return None };
        if decl.init != Init::None || path.global || scope != decl.scope {
            return None;
        }
        let parts = program.path(path);
        let last = parts.last()?;
        let given = last.args.map_or(0, List::len);
        let wrong = match program.find_path(path, scope, &self.library) {
            Found::Decl(id) if parts.len() == 1 && self.fixed_class(id) => {
                let class = program.decl(id);
                let bare = last.args.is_none()
                    && program.bases_of(id).is_empty()
                    && class.inner.is_some_and(|scope| {
                        program.scope_of(scope).decls().all(|member| program.decl(member).kind != DeclKind::Constructor)
                    });
                class.at < last.at && (bare || given > class.templates.len())
            }
            Found::Library(LibraryName::Type(k)) if matches!(parts, [space, _] if space.name == Symbol::STD) => {
                let (least, most) = self.library.parameter_count(k);
                most == Some(least) && given != 0 && given < least
            }
            _ => false,
        };
        if !wrong {
            return None;
        }
        let Some(args) = last.args else { return Some(last.at) };
        for arg in program.list::<TypeNodeId>(args) {
            let TypeNode::Named { path, scope } = program.node(arg) else { return None };
            let plain = program.path(path).iter().all(|p| p.args.is_none());
            if !plain
                || !(self.written_number(arg)
                    || matches!(program.find_path(path, scope, &self.library), Found::Library(LibraryName::Type(_))))
            {
                return None;
            }
        }
        let open = program.tokens.at_offset(last.at) + 1;
        program.tokens.is(open, Op::Less).then(|| program.tokens.get(open).at)
    }

    pub(crate) fn setter_types(&self) -> HashMap<u32, u32> {
        let mut types = HashMap::default();
        if self.program.extent == Extent::Whole {
            for body in self.bodies.keys().filter_map(|&id| self.property_body(id)).filter(|b| b.setter && !b.nested) {
                for decl in self.direct_variables(body.statements) {
                    if let Some(at) = self.setter_count(decl) {
                        types.insert(at, body.start);
                    }
                }
            }
        }
        types
    }

    fn written_number(&self, node: TypeNodeId) -> bool {
        let TypeNode::Named { path, .. } = self.program.node(node) else { return false };
        let &[part] = self.program.path(path) else { return false };
        part.args.is_none() && Number::named(self.program.tokens.names.text(part.name)).is_some()
    }

    fn unique_function(&self, expr: ExprId) -> Option<&Decl> {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        if !matches!(self.program.path(path), [part] if part.args.is_none()) {
            return None;
        }
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return None };
        let &[id] = list.as_slice() else { return None };
        let function = self.program.decl(id);
        (function.scope == Program::FILE
            && function.kind == DeclKind::Function
            && function.templates.is_empty()
            && function.arguments.is_none()
            && function.constraint.is_none()
            && function.params.len() == args.len()
            && !function.flags.has(Flags::VARIADIC)
            && function.at < self.start(expr)
            && self.program.scope_of(Program::FILE).named(function.name).count() == 1
            && !self.library.has_function_somewhere(self.program.tokens.names.text(function.name)))
        .then_some(function)
    }
}

struct Operations<'a> {
    typer: &'a Typer,
    reports: HashMap<u32, usize>,
    checked: Vec<(usize, LocalCheck)>,
}

impl Operations<'_> {
    fn confirm(&mut self, body: &Body, at: u32, verified: impl FnOnce(Problem) -> bool) {
        let Some(&index) = self.reports.get(&at) else { return };
        let report = &self.typer.reports[index];
        let compatible = match report.local {
            None => true,
            Some(LocalCheck::Body(start)) => body.setter && !body.nested && start == body.start,
            Some(LocalCheck::FieldLocal) if body.setter && body.nested => {
                matches!(report.problem, Problem::Other { kind, .. } if kind == &declarations::ALIGNED_LESS)
            }
            _ => false,
        };
        if compatible && verified(report.problem) {
            self.checked.push((index, LocalCheck::AccessorBody { body: body.start, nested: body.nested }));
        }
    }

    fn kind(&mut self, body: &Body, at: u32, expected: &Kind) {
        self.confirm(body, at, |problem| matches!(problem, Problem::Other { kind, .. } if kind == expected));
    }

    fn called_number(&mut self, body: &Body, at: u32) {
        let types = &self.typer.types;
        self.confirm(body, at, |problem| {
            let Problem::NotCallable { ty, .. } = problem else { return false };
            matches!(types.kind(ty.id), TyKind::Number(_))
        });
    }

    fn argument(&mut self, body: &Body, node: TypeNodeId) {
        let typer = self.typer;
        let program = &typer.program;
        let TypeNode::Named { path, scope } = program.node(node) else { return };
        let &[part] = program.path(path) else { return };
        let Some(args) = part.args else { return };
        let Found::Decl(id) = program.find_path(path, scope, &typer.library) else { return };
        let class = program.decl(id);
        if !typer.fixed_class(id) || class.at >= part.at || args.len() != 1 || class.templates.len() != 1 {
            return;
        }
        let Some(param) = program.list(class.templates).next().map(|id| program.decl(id)) else { return };
        if param.kind != DeclKind::ValueParameter || !param.ty.is_some_and(|ty| typer.written_number(ty)) {
            return;
        }
        let Some(arg) = program.list(args).next() else { return };
        match program.node(arg) {
            TypeNode::Named { path, .. } if typer.written_number(arg) => {
                self.kind(body, program.path(path)[0].at, &templates::TYPE_FOR_VALUE);
            }
            TypeNode::Value(value) if body.nested => {
                if floating(program, value) {
                    self.kind(body, typer.start(value), &templates::VALUE_WHOLE);
                } else if typer.unique_function(value).is_some() {
                    self.kind(body, typer.start(value), &constants::TEMPLATE_FUNCTION);
                }
            }
            _ => {}
        }
    }

    fn variable(&mut self, body: &Body, decl: &Decl) {
        let typer = self.typer;
        let program = &typer.program;
        let Some(node) = decl.ty else { return };
        if body.setter {
            if decl.init == Init::None {
                self.argument(body, node);
                if let TypeNode::Array(_, Some(size)) = program.node(node) {
                    if !body.nested && floating(program, size) {
                        self.kind(body, typer.start(size), &constants::SIZE_WHOLE);
                    } else if body.nested && typer.unique_function(size).is_some() {
                        self.kind(body, typer.start(size), &constants::SIZE_FUNCTION);
                    }
                }
            }
            if let Init::Value(value) = decl.init {
                self.setter_value(body, decl, node, value);
            }
        } else if body.nested {
            self.getter_variable(body, decl, node);
        }
    }

    fn setter_value(&mut self, body: &Body, decl: &Decl, node: TypeNodeId, value: ExprId) {
        let typer = self.typer;
        let program = &typer.program;
        if let ExprKind::Braces { items, designated: false } = program.expr_kind(value) {
            if !body.nested && items.len() == 1 && program.list(items).all(|one| number(program, one)) {
                self.confirm(body, typer.start(value), |problem| {
                    let Problem::Other { kind, parts } = problem else { return false };
                    kind == &typer::EXPLICIT && parts.types[0].and_then(|ty| typer.plain_class(ty)).is_some()
                });
            }
        }
        if decl.flags.has(Flags::CONSTEXPR) {
            if let ExprKind::Binary { op, left, right } = program.expr_kind(value) {
                if number(program, left) && number(program, right) {
                    if op == Op::Star {
                        self.kind(body, typer.start(value), &constants::OVERFLOW);
                    } else if body.nested && op == Op::ShiftLeft {
                        self.kind(body, typer.start(value), &constants::SHIFT);
                    }
                }
            } else if body.nested && floating(program, value) {
                self.kind(body, typer.start(value), &constants::FLOAT_RANGE);
            }
        } else if body.nested {
            if typer.written_number(node) {
                self.kind(body, decl.at, &declarations::ALIGNED_LESS);
            }
            if let ExprKind::Braces { items, designated: true } = program.expr_kind(value) {
                for item in program.list(items) {
                    self.confirm(body, typer.start(item), |problem| {
                        let Problem::NoField { class, .. } = problem else { return false };
                        typer.is_plain_class(class)
                            && program.decl(class).scope == Program::FILE
                            && program.bases_of(class).is_empty()
                    });
                }
            }
            if let ExprKind::Call { callee, args } = program.expr_kind(value) {
                let Found::Library(LibraryName::Function(_)) = program.found(callee, &typer.library) else {
                    return;
                };
                let Some(first) = program.list(args).next() else { return };
                match program.expr_kind(first) {
                    ExprKind::Literal(Literal::Text { .. }) => self.kind(body, typer.start(first), &format::MALFORMED),
                    ExprKind::Conditional { yes, no, .. }
                        if [yes, no].iter().all(|&expr| {
                            matches!(program.expr_kind(expr), ExprKind::Literal(Literal::Text { .. }))
                        }) =>
                    {
                        self.kind(body, typer.start(first), &format::CHOICE);
                        self.kind(body, typer.start(first), &format::LATE);
                    }
                    _ => {}
                }
            }
        }
    }

    fn getter_variable(&mut self, body: &Body, decl: &Decl, node: TypeNodeId) {
        let typer = self.typer;
        let program = &typer.program;
        match decl.init {
            Init::None => match program.node(node) {
                TypeNode::Named { path, .. } if matches!(program.path(path), [part] if part.name == Symbol::VOID) => {
                    self.kind(body, decl.at, &typer::VOID_VARIABLE)
                }
                TypeNode::Const(inner) if typer.written_number(inner) => self.kind(body, decl.at, &typer::CONSTANT),
                TypeNode::Named { path, scope } => {
                    let Found::Decl(id) = program.find_path(path, scope, &typer.library) else { return };
                    if typer.is_plain_class(id) && program.decl(id).scope == Program::FILE {
                        self.kind(body, decl.at, &classes::NO_DEFAULT);
                    }
                }
                _ => {}
            },
            Init::Value(expr) => match program.expr_kind(expr) {
                ExprKind::Call { callee, .. } if typer.unique_function(callee).is_some() => {
                    self.called_number(body, typer.start(expr));
                }
                ExprKind::Braces { items, designated: false } if typer.written_number(node) && items.len() == 1 => {
                    if let Some(inner) = program.list(items).next() {
                        self.kind(body, typer.start(inner), &typer::NESTED);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    fn statement(&mut self, body: &Body, stmt: StmtId) {
        let typer = self.typer;
        let program = &typer.program;
        let (kind, span) = program.stmts[stmt.0 as usize];
        match kind {
            StmtKind::Throw(Some(value)) if !body.nested && body.setter && typer.unique_function(value).is_some() => {
                self.kind(body, span.start, &code::THROW_VOID);
            }
            StmtKind::Assert(test) => {
                let ExprKind::Binary { left, right, .. } = program.expr_kind(test) else { return };
                if !body.nested && body.setter && number(program, left) && number(program, right) {
                    self.kind(body, typer.start(test), &constants::ASSERT_FALSE);
                } else if body.nested && !body.setter && floating(program, right) {
                    let Found::Decl(id) = program.found(left, &typer.library) else { return };
                    if program.decl(id).scope == Program::FILE {
                        self.kind(body, typer.start(test), &constants::ASSERT_FRACTION);
                    }
                }
            }
            StmtKind::Expr(expr) if !body.nested && body.setter => {
                if let ExprKind::Assign { op: Op::Assign, target, value } = program.expr_kind(expr) {
                    if matches!(program.expr_kind(target), ExprKind::Index { .. })
                        && typer.unique_function(value).is_some()
                    {
                        self.confirm(body, typer.start(value), |p| p == Problem::VoidValue);
                    }
                }
            }
            StmtKind::Expr(expr) if body.nested => match program.expr_kind(expr) {
                ExprKind::Call { callee, .. } if body.setter => {
                    let Some(function) = typer.unique_function(expr) else { return };
                    if function.flags.has(Flags::DELETED) {
                        self.kind(body, typer.start(callee), &code::DELETED_CALLED);
                    } else if function.flags.has(Flags::CONSTEVAL) {
                        self.kind(body, typer.start(callee), &constants::CONSTEVAL);
                    }
                }
                ExprKind::Call { callee, .. } if local(typer, callee, body) => {
                    self.called_number(body, typer.start(callee));
                }
                ExprKind::Delete { value, .. } if local(typer, value, body) => {
                    if body.setter {
                        self.kind(body, typer.start(expr), &code::DELETE_VOID);
                    } else {
                        self.confirm(body, typer.start(expr), |problem| {
                            let Problem::Other { kind, parts } = problem else { return false };
                            kind == &typer::DELETE
                                && parts.types[0].is_some_and(|ty| matches!(typer.types.kind(ty.id), TyKind::Array(..)))
                        });
                    }
                }
                _ => {}
            },
            StmtKind::Return(Some(expr)) if body.nested && !body.setter => {
                if let ExprKind::Cast { kind: CastKind::Reinterpret, value, .. } = program.expr_kind(expr) {
                    if local(typer, value, body) {
                        self.confirm(body, typer.start(expr), |problem| {
                            let Problem::Other { kind, parts } = problem else { return false };
                            let Some(from) = parts.types[0] else { return false };
                            kind == &typer::ONLY_VALUE
                                && matches!(typer.types.kind(from.id), TyKind::Number(n) if n.is_float())
                        });
                    }
                }
            }
            StmtKind::Bindings { locals, value } if body.nested && !body.setter && number(program, value) => {
                if let Some(first) = program.list(locals).next() {
                    self.kind(body, program.decl(first).at, &typer::NO_PARTS);
                }
            }
            StmtKind::Switch { test: Some(test), body: cases, .. } if body.nested => {
                if body.setter && floating(program, test) {
                    self.kind(body, typer.start(test), &typer::SWITCH);
                }
                let StmtKind::Block(labels) = program.stmt_kind(cases) else { return };
                for label in program.list(labels) {
                    let StmtKind::Case(Some(value)) = program.stmt_kind(label) else { continue };
                    if body.setter && floating(program, value) {
                        self.kind(body, typer.start(value), &constants::LABEL_FLOAT);
                    } else if body.setter && typer.unique_function(value).is_some() {
                        self.kind(body, typer.start(value), &constants::LABEL_FUNCTION);
                    } else if !body.setter && number(program, value) {
                        self.kind(body, typer.start(value), &constants::TWO_LABELS);
                    }
                }
            }
            _ => {}
        }
    }
}

fn local(typer: &Typer, expr: ExprId, body: &Body) -> bool {
    let program = &typer.program;
    let Found::Decl(id) = program.found(expr, &typer.library) else { return false };
    let decl = program.decl(id);
    decl.kind == DeclKind::Variable && body.start < decl.at && decl.at < typer.start(expr)
}

fn number(program: &Program, expr: ExprId) -> bool {
    matches!(program.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(_))))
}

fn floating(program: &Program, expr: ExprId) -> bool {
    matches!(program.expr_kind(expr), ExprKind::Literal(Literal::Number(n, Some(_))) if n.is_float())
}

pub(super) fn check(typer: &mut Typer) {
    let program = &typer.program;
    if typer.reports.is_empty()
        || program.extent != Extent::Whole
        || !program.stuck.is_empty()
        || !program.decls.iter().any(|decl| decl.kind == DeclKind::Property)
    {
        return;
    }
    let reports = typer
        .reports
        .iter()
        .enumerate()
        .filter(|(_, r)| {
            r.live == Live::Always
                && !r.in_instance
                && matches!(r.local, None | Some(LocalCheck::Body(_) | LocalCheck::FieldLocal))
        })
        .map(|(i, r)| (r.at, i))
        .collect::<HashMap<_, _>>();
    if reports.is_empty() {
        return;
    }
    let mut ops = Operations { typer, reports, checked: Vec::new() };
    for body in typer.bodies.keys().filter_map(|&id| typer.property_body(id)) {
        for decl in typer.direct_variables(body.statements) {
            ops.variable(&body, decl);
        }
        for stmt in program.list(body.statements) {
            ops.statement(&body, stmt);
        }
    }
    for (index, proof) in ops.checked {
        typer.reports[index].local = Some(proof);
    }
}

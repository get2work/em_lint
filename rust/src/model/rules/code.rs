use super::classes::Classes;
use super::{
    ambiguous, classes, constants, copies, duplicated, format, forwarded, kinds, lambdas, lifetime, named, operators,
    qualified, storage, templates, undecided, CLASS, DECLARATION,
};
use crate::model::library::{LibraryName, TypeForm};
use crate::model::problem::{Parts, Problem};
use crate::model::program::{
    Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind,
};
use crate::model::syntax::{ExprId, ExprKind, List, Path, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::typer::{is_true, Typer};
use crate::model::types::{Binding, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    CASE_ALONE "stmt", "`case` and `default` stand only inside a `switch`";
    DELETED_CALLED CLASS, "`{name}` is deleted and cannot be called";
    CONSTEXPR_STATIC DECLARATION, "a `constexpr` function cannot have the static local `{name}`";
    CONSTEXPR_GOTO DECLARATION, "a `constexpr` function cannot use `goto`";
    NEW_INCOMPLETE CLASS, "`new` cannot allocate `{name}` before its definition";
    CATCH_INCOMPLETE CLASS, "a handler cannot catch `{name}` by value before its definition";
    THROW_INCOMPLETE CLASS, "cannot throw an object of `{name}` before its definition";
    THROW_VOID "operand", "`throw` needs a value, but this gives none";
    PRIVATE_DESTRUCTOR "access", "the destructor of {type} is private";
    DELETE_VOID "operand", "a `void*` cannot be deleted, because its type is not known";
    OWN_VALUE "convert", "`{name}` is `auto` and cannot be used in its own initializer";
    TYPE_AS_VALUE "undeclared", "`{name}` is a type, not a value";
    NEEDS_OBJECT CLASS, "`{name}` is a field and needs an object here";
    OUTER_FIELD CLASS, "`{name}` belongs to the class around this one and needs an object here";
    LOCAL_CLASS CLASS, "a class inside a function cannot use `{name}`, a local of that function";
    MAIN_CALLED DECLARATION, "`main` cannot be called; only the host starts it";
}

struct Code<'c> {
    typer: &'c mut Typer,
    classes: &'c mut Classes,
    in_switch: bool,
    compile_time: bool,
    within: Option<DeclId>,
    deduced: Option<DeclId>,
    whole: Option<bool>,
}

pub(super) fn check(typer: &mut Typer, classes: &mut Classes) {
    let mut code =
        Code { typer, classes, in_switch: false, compile_time: false, within: None, deduced: None, whole: None };
    for id in code.typer.all_decls() {
        let decl = *code.typer.program.decl(id);
        if decl.live != Live::Always {
            continue;
        }
        match decl.kind {
            DeclKind::Variable | DeclKind::Field => {
                let scope = code.typer.program.scope_of(decl.scope).kind;
                if matches!(scope, ScopeKind::File | ScopeKind::Namespace | ScopeKind::Class) {
                    code.variable(id);
                }
            }
            DeclKind::Enumerator => code.init(decl.init),
            DeclKind::Lambda => {}
            _ if decl.body.is_some() => code.function(id, &decl),
            _ => {}
        }
    }
    code.typer.confirm_query_methods();
}

pub(super) fn check_instances(typer: &mut Typer, classes: &mut Classes) {
    let mut code =
        Code { typer, classes, in_switch: false, compile_time: false, within: None, deduced: None, whole: None };
    for id in code.typer.instantiated() {
        let decl = *code.typer.program.decl(id);
        if decl.live == Live::WhenInstantiated {
            code.function(id, &decl);
        }
    }
}

impl Typer {
    pub(in crate::model) fn refuse_deleted_call(&mut self, at: u32, name: Symbol) {
        self.refuse_name(at, &DELETED_CALLED, name);
    }
}

impl Code<'_> {
    fn incomplete(&mut self, ty: QTy, at: u32, kind: &'static super::Kind) {
        let Some(id) = self.typer.plain_class(ty) else { return };
        let class = self.typer.program.decl(id);
        if class.scope == Program::FILE
            && class.at < at
            && class.flags.has(Flags::INCOMPLETE)
            && !class.flags.has(Flags::FRIEND)
            && self.typer.is_only_declared(id)
            && *self.whole.get_or_insert_with(|| self.typer.is_whole())
            && self.typer.library.find(self.typer.program.tokens.names.text(class.name)).is_none()
        {
            self.typer.refuse_name(at, kind, class.name);
        }
    }

    fn function(&mut self, id: DeclId, decl: &Decl) {
        let in_switch = std::mem::take(&mut self.in_switch);
        let constexpr = decl.flags.has(Flags::CONSTEXPR) || decl.flags.has(Flags::CONSTEVAL);
        let checked = matches!(decl.kind, DeclKind::Function | DeclKind::Lambda | DeclKind::Operator(_));
        let compile_time = std::mem::replace(&mut self.compile_time, constexpr && checked);
        let within = self.within.replace(id);
        let deduced = self.deduced.take();
        for init in self.typer.program.list::<ExprId>(decl.inits).collect::<Vec<_>>() {
            if let ExprKind::MemberInit { path, args, .. } = self.typer.program.expr_kind(init) {
                copies::member(self.typer, decl, path, args);
                self.expressions(args);
            }
        }
        if let Some(body) = decl.body {
            lifetime::function(self.typer, id, body);
            storage::returned(self.typer, id, body);
            constants::always_calls(self.typer, id, body);
            self.statement(body);
        }
        (self.in_switch, self.compile_time, self.within, self.deduced) = (in_switch, compile_time, within, deduced);
    }

    fn constant_method(&self) -> bool {
        self.within.is_some_and(|id| {
            let function = self.typer.program.decl(id);
            function.kind == DeclKind::Function && self.typer.program.scope_of(function.scope).kind == ScopeKind::Class
        })
    }

    fn local_destructor(&mut self, decl: &Decl, ty: QTy) {
        let Some(class) = self.typer.plain_class(ty) else { return };
        let Some(function) = self.within.map(|id| self.typer.program.decl(id)) else { return };
        let owner = self.typer.program.decl(class);
        if self.typer.program.extent != Extent::Whole
            || decl.kind != DeclKind::Variable
            || decl.live != Live::Always
            || decl.flags.has(Flags::EXTERN.with(Flags::STATIC))
            || function.scope != Program::FILE
            || function.kind != DeclKind::Function
            || function.live != Live::Always
            || !function.templates.is_empty()
            || function.flags.has(Flags::FRIEND.with(Flags::SPECIALIZED))
            || owner.scope != Program::FILE
            || owner.at >= decl.at
            || owner.flags.has(Flags::UNION)
            || !self.typer.is_plain_class(class)
            || !self.typer.program.bases_of(class).is_empty()
        {
            return;
        }
        let [id] = self.typer.members_named(class, Symbol::DESTRUCTOR)[..] else { return };
        let destructor = self.typer.program.decl(id);
        if destructor.kind == DeclKind::Destructor
            && destructor.access == Access::Private
            && destructor.body.is_some()
            && destructor.params.is_empty()
            && destructor.live == Live::Always
            && !self.typer.has_friends(class)
        {
            let parts = Parts { types: [Some(ty), None], ..Parts::default() };
            self.typer.refuse(decl.at, &PRIVATE_DESTRUCTOR, parts);
        }
    }

    fn variable(&mut self, id: DeclId) {
        self.classes.variable(self.typer, id);
        constants::variable(self.typer, id);
        copies::variable(self.typer, id);
        duplicated::variable(self.typer, id);
        let decl = *self.typer.program.decl(id);
        let local = self.typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
        if let (true, Init::Value(value)) = (decl.scope == Program::FILE, decl.init) {
            self.type_as_value(value);
        }
        if local {
            let ty = self.typer.declared(id);
            if ty.is_unknown() {
                operators::auto_reference(self.typer, &decl);
                if decl.init == Init::None && !self.typer.inactive_locals.contains(&id) {
                    templates::derived_local(self.typer, &decl, self.within);
                }
            } else if decl.init == Init::None {
                self.local_destructor(&decl, ty);
            } else if let Init::Value(expr) = decl.init {
                let p = &self.typer.program;
                if matches!(self.typer.types.kind(ty.id), TyKind::Reference(of, Binding::Lvalue) if of.constant)
                    && decl.live == Live::Always
                    && !self.typer.inactive_locals.contains(&id)
                    && matches!(decl.ty.map(|node| p.node(node)), Some(TypeNode::Reference(inner, _))
                        if p.node(inner) == TypeNode::Auto)
                    && operators::key_alternatives(self.typer, expr)
                {
                    let before = self.typer.reports.len();
                    operators::writable_argument(self.typer, expr);
                    self.typer.mark_statement(before, decl.at);
                }
            }
            operators::initialized(self.typer, decl.init, ty);
            ambiguous::initialized(self.typer, ty, decl.init);
            if let Init::Paren(args) = decl.init {
                operators::locked(self.typer, ty, None, args);
                if decl.live == Live::Always && !self.typer.inactive_locals.contains(&id) {
                    forwarded::constructor(self.typer, ty, args);
                }
            }
            templates::bound_result(self.typer, &decl);
            if let Init::Value(value) = decl.init {
                storage::moved_element(self.typer, self.within, value, Some(ty));
            }
        }
        if let (true, Init::Value(value)) = (local, decl.init) {
            undecided::initialized(self.typer, self.within, &decl, value);
            self.library_initializer(&decl, value);
            self.type_as_value(value);
        }
        if self.compile_time && decl.flags.has(Flags::STATIC) {
            if self.constant_method() {
                self.typer.refuse_local(&decl, decl.at, &CONSTEXPR_STATIC, named(decl.name));
            } else {
                self.typer.refuse_name(decl.at, &CONSTEXPR_STATIC, decl.name);
            }
        }
        let is_auto = decl.ty.is_some_and(|ty| self.typer.program.node(ty) == TypeNode::Auto)
            && local
            && !self.is_known_outside(&decl);
        if is_auto {
            lambdas::own_name(self.typer, id);
            forwarded::deduced_from_element(self.typer, decl.init);
        }
        let deduced = std::mem::replace(&mut self.deduced, is_auto.then_some(id));
        self.init(decl.init);
        self.deduced = deduced;
    }

    /// Then the initializer may mean the other one.
    fn is_known_outside(&self, decl: &Decl) -> bool {
        let program = &self.typer.program;
        let mut next = program.scope_of(decl.scope).parent;
        while let Some(scope) = next {
            if program.scope_of(scope).named(decl.name).next().is_some() {
                return true;
            }
            next = program.scope_of(scope).parent;
        }
        self.typer.library.find(program.tokens.names.text(decl.name)).is_some()
    }

    fn init(&mut self, init: Init) {
        match init {
            Init::None => {}
            Init::Value(value) | Init::Braces(value) => self.expression(value),
            Init::Paren(list) => self.expressions(list),
        }
    }

    fn statements(&mut self, list: List) {
        for k in list.start..list.end {
            self.statement(StmtId(self.typer.program.lists[k as usize]));
        }
    }

    fn within(&mut self, in_switch: bool, body: StmtId) {
        let old = std::mem::replace(&mut self.in_switch, in_switch);
        self.statement(body);
        self.in_switch = old;
    }

    fn optional(&mut self, first: Option<StmtId>, test: Option<ExprId>) {
        if let Some(first) = first {
            self.statement(first);
        }
        if let Some(test) = test {
            self.expression(test);
        }
    }

    fn statement(&mut self, stmt: StmtId) {
        let span = self.typer.program.stmts[stmt.0 as usize].1;
        match self.typer.program.stmt_kind(stmt) {
            StmtKind::Local(locals) => {
                for k in locals.start..locals.end {
                    self.variable(DeclId(self.typer.program.lists[k as usize]));
                }
            }
            StmtKind::Bindings { locals, value } => {
                duplicated::binding(self.typer, locals, value);
                self.expression(value);
            }
            StmtKind::Expr(value) if matches!(self.typer.program.expr_kind(value), ExprKind::Opaque) => {
                constants::match_blocks(self.typer, value);
            }
            StmtKind::Expr(value) => {
                self.expression(value);
                constants::immediate_statement(self.typer, value, self.within);
            }
            StmtKind::Return(value) => {
                if let Some(value) = value {
                    self.type_as_value(value);
                    if let Some(within) = self.within {
                        undecided::returned(self.typer, within, value);
                        ambiguous::returned(self.typer, within, value);
                        copies::returned(self.typer, within, value);
                        duplicated::returned(self.typer, within, value);
                        storage::moved_element(self.typer, self.within, value, None);
                    }
                    self.expression(value);
                }
            }
            StmtKind::Throw(Some(value)) => {
                let call = matches!(self.typer.program.expr_kind(value), ExprKind::Call { .. });
                if call && self.typer.quiet(value).ty.id == QTy::VOID.id {
                    let before = self.typer.reports.len();
                    self.typer.refuse(span.start, &THROW_VOID, Default::default());
                    self.typer.mark_body(before, self.within, span.start);
                }
                if matches!(self.typer.program.expr_kind(value), ExprKind::Name { .. }) {
                    let ty = self.typer.quiet(value).ty;
                    self.incomplete(ty, span.start, &THROW_INCOMPLETE);
                }
                copies::thrown(self.typer, value);
                self.expression(value);
            }
            StmtKind::Block(list) => self.statements(list),
            StmtKind::If { first, test, yes, no, constant } => {
                if let Some(test) = test {
                    self.type_as_value(test);
                }
                self.optional(first, test);
                let mut chosen = None;
                if let (true, Some(test)) = (constant, test) {
                    constants::condition(self.typer, test);
                    chosen = self.typer.constant(test).map(is_true);
                    if chosen.is_none() {
                        return;
                    }
                }
                if chosen != Some(false) {
                    self.statement(yes);
                }
                if let Some(no) = no.filter(|_| chosen != Some(true)) {
                    self.statement(no);
                }
            }
            StmtKind::While { first, test, body } => {
                if let Some(test) = test {
                    self.type_as_value(test);
                }
                self.optional(first, test);
                self.statement(body);
            }
            StmtKind::Do { body, test } => {
                self.statement(body);
                self.expression(test);
            }
            StmtKind::For { first, test, step, body } => {
                self.optional(first, test);
                self.optional(None, step);
                self.statement(body);
            }
            StmtKind::Each { range, body, locals, bindings } => {
                if let Some(&first) = self.typer.program.lists.get(locals.start as usize).filter(|_| !bindings) {
                    copies::looped(self.typer, DeclId(first), range);
                }
                duplicated::looped(self.typer, locals, bindings, range);
                self.expression(range);
                self.statement(body);
            }
            StmtKind::Switch { first, test, body } => {
                self.optional(first, test);
                constants::labels(self.typer, body);
                self.within(true, body);
            }
            StmtKind::Case(value) => {
                if !self.in_switch {
                    let before = self.typer.reports.len();
                    self.typer.refuse(span.start, &CASE_ALONE, Default::default());
                    if value.is_some_and(|id| matches!(self.typer.program.expr_kind(id), ExprKind::Literal(_))) {
                        self.mark_lambda(before, span.start);
                    }
                } else if let Some(value) = value {
                    constants::label(self.typer, value);
                }
            }
            StmtKind::Try { body, handlers } => {
                self.statement(body);
                for handler in self.typer.program.list::<StmtId>(handlers).collect::<Vec<_>>() {
                    self.handler(handler);
                }
            }
            StmtKind::Defer(inner) => self.within(false, inner),
            StmtKind::Assert(test) => constants::body_assertion(self.typer, self.within, test),
            StmtKind::Quiet => {
                let tokens = &self.typer.program.tokens;
                if self.compile_time && tokens.name(tokens.at_offset(span.start)) == Some(Symbol::GOTO) {
                    let before = self.typer.reports.len();
                    self.typer.refuse(span.start, &CONSTEXPR_GOTO, Default::default());
                    if self.constant_method() {
                        self.typer.mark_body(before, self.within, span.start);
                    }
                }
            }
            StmtKind::Throw(None) | StmtKind::Opaque => {}
        }
    }

    fn library_initializer(&mut self, decl: &Decl, value: ExprId) {
        let program = &self.typer.program;
        let ExprKind::Name { path, .. } = program.expr_kind(value) else { return };
        let &[space, part] = program.path(path) else { return };
        let Some(args) = part.args.filter(|args| args.len() == 1) else { return };
        let Some(TypeNode::Named { path: ty, .. }) = decl.ty.map(|node| program.node(node)) else { return };
        let arg = TypeNodeId(program.lists[args.start as usize]);
        if path.global
            || space.name != Symbol::STD
            || space.args.is_some()
            || !matches!(program.path(ty), [one] if one.name == Symbol::BOOL)
            || super::method::number(program, arg).is_none()
            || program.extent != Extent::Whole
            || !program.stuck.is_empty()
            || !program.unread.is_empty()
        {
            return;
        }
        let Some(function) = self.within.map(|id| program.decl(id)) else { return };
        let Found::Library(name @ LibraryName::Type(k)) = program.found(value, &self.typer.library) else { return };
        if function.kind == DeclKind::Function
            && function.scope == Program::FILE
            && function.live == Live::Always
            && function.templates.is_empty()
            && function.arguments.is_none()
            && !self.compile_time
            && !self.typer.is_qualified(function)
            && self.typer.library.form(k) == TypeForm::Class
            && self.typer.library.is_complete(name)
            && program.scope_of(Program::FILE).named(Symbol::STD).next().is_none()
            && *self.whole.get_or_insert_with(|| self.typer.is_whole())
            && !self.typer.reported_in(space.at, part.at)
        {
            self.typer.refuse_name(space.at, &TYPE_AS_VALUE, part.name);
        }
    }

    /// Only for places where the compiler refuses a type.
    fn type_as_value(&mut self, value: ExprId) {
        let ExprKind::Name { .. } = self.typer.program.expr_kind(value) else { return };
        let Found::Decl(id) = self.typer.program.found(value, &self.typer.library) else { return };
        let decl = *self.typer.program.decl(id);
        let at = self.typer.start(value);
        if matches!(decl.kind, DeclKind::Class | DeclKind::Enum)
            && decl.templates.is_empty()
            && !self.typer.reported_in(at, at)
        {
            self.typer.refuse_name(at, &TYPE_AS_VALUE, decl.name);
        }
    }

    /// What a handler catches is a parameter, so the rules for variables do not hold for it.
    fn handler(&mut self, handler: StmtId) {
        let StmtKind::Block(list) = self.typer.program.stmt_kind(handler) else { return self.statement(handler) };
        let stmts: Vec<StmtId> = self.typer.program.list(list).collect();
        let mut caught = false;
        if let (true, StmtKind::Local(locals)) = (stmts.len() > 1, self.typer.program.stmt_kind(stmts[0])) {
            caught = true;
            for id in self.typer.program.list::<DeclId>(locals).collect::<Vec<_>>() {
                let (ty, at) = (self.typer.declared(id), self.typer.program.decl(id).at);
                self.incomplete(ty, at, &CATCH_INCOMPLETE);
                self.classes.created(self.typer, ty, at);
            }
        }
        for &stmt in &stmts[usize::from(caught)..] {
            self.statement(stmt);
        }
    }

    fn expressions(&mut self, list: List) {
        for k in list.start..list.end {
            self.expression(ExprId(self.typer.program.lists[k as usize]));
        }
    }

    fn expression(&mut self, expr: ExprId) {
        match self.typer.program.expr_kind(expr) {
            ExprKind::Unary { op, value, .. } => {
                if op == Op::Amp {
                    let before = self.typer.reports.len();
                    operators::address(self.typer, expr, value);
                    if matches!(self.typer.program.expr_kind(value), ExprKind::Call { .. } | ExprKind::Binary { .. }) {
                        self.typer.mark_body(before, self.within, self.typer.start(expr));
                    }
                    match self.typer.program.expr_kind(value) {
                        ExprKind::Index { base, args } => {
                            constants::index(self.typer, base, args, true);
                            self.expression(base);
                            return self.expressions(args);
                        }
                        ExprKind::Name { .. } => return,
                        _ => {}
                    }
                }
                self.expression(value);
            }
            ExprKind::Binary { op, left, right } => {
                if matches!(op, Op::Plus | Op::Minus | Op::Star | Op::Equal | Op::NotEqual) {
                    self.type_as_value(left);
                    self.type_as_value(right);
                }
                let before = self.typer.reports.len();
                self.expression(left);
                if op == Op::Comma
                    && self.typer.reports.len() == before + 1
                    && matches!(self.typer.reports[before].problem, Problem::Other { kind, .. } if *kind == templates::VALUE_RANGE)
                {
                    self.typer.mark_query_template(self.within, expr, before);
                }
                self.expression(right);
            }
            ExprKind::Assign { op, target, value } => {
                if op == Op::Assign {
                    copies::assigned(self.typer, target, value);
                    duplicated::assigned(self.typer, target, value);
                    storage::assigned(self.typer, target, value);
                }
                operators::key_written(self.typer, target);
                self.expression(target);
                self.expression(value);
            }
            ExprKind::Conditional { test, yes, no } => {
                self.expression(test);
                self.expression(yes);
                self.expression(no);
            }
            ExprKind::Call { callee, args } => {
                self.called(expr, callee, args);
                copies::appended(self.typer, callee, args);
                duplicated::filled(self.typer, callee, args);
                duplicated::handed(self.typer, callee, args);
                forwarded::check(self.typer, callee, args);
                ambiguous::call(self.typer, callee, args);
                undecided::call(self.typer, callee, args);
                if let ExprKind::Member { base, path, arrow: false } = self.typer.program.expr_kind(callee) {
                    let name = self.typer.program.path(path).last().map(|part| part.name);
                    if name.is_some_and(|name| self.typer.program.tokens.names.text(name) == "wait") {
                        let of = self.typer.quiet(base).ty;
                        operators::locked(self.typer, of, Some("wait"), args);
                    }
                }
                lambdas::handed_over(self.typer, callee, args);
                lambdas::handed_to_template(self.typer, callee, args);
                if !matches!(self.typer.program.expr_kind(callee), ExprKind::Name { .. }) {
                    self.expression(callee);
                }
                self.expressions(args);
            }
            ExprKind::Index { base, args } => {
                let before = self.typer.reports.len();
                constants::index(self.typer, base, args, false);
                if self.typer.reports.len() != before
                    && args.len() == 1
                    && matches!(self.typer.program.expr_kind(base), ExprKind::Name { .. })
                {
                    let arg = ExprId(self.typer.program.lists[args.start as usize]);
                    self.typer.mark_body(before, self.within, self.typer.start(arg));
                }
                self.expression(base);
                self.expressions(args);
            }
            ExprKind::Member { base, path, .. } => {
                qualified::field(self.typer, self.within, expr, path);
                self.expression(base);
            }
            ExprKind::Construct { ty, args, braces } => {
                templates::made(self.typer, ty);
                templates::array_count(self.typer, ty);
                if args.is_empty() && !braces {
                    let made = self.typer.resolve(ty);
                    self.classes.created(self.typer, made, self.typer.start(expr));
                }
                let made = self.typer.resolve(ty);
                ambiguous::constructed(self.typer, made, args);
                duplicated::script_init(self.typer, made, args, braces, false);
                self.expressions(args);
            }
            ExprKind::New { ty, args, size, braces } => {
                templates::made(self.typer, ty);
                if size.is_none() {
                    let (made, at) = (self.typer.resolve(ty), self.typer.start(expr));
                    self.incomplete(made, at, &NEW_INCOMPLETE);
                    self.classes.created(self.typer, made, at);
                    if let (Some([value]), false) =
                        (args.map(|args| self.typer.program.list(args).collect::<Vec<_>>()).as_deref(), braces)
                    {
                        self.typer.check_copy(*value, made);
                    }
                    if args.is_some_and(|args| args.is_empty()) && !braces {
                        let before = self.typer.reports.len();
                        classes::lacks_value(self.typer, made, at);
                        self.typer.mark_body(before, self.within, at);
                    }
                    ambiguous::constructed(self.typer, made, args.unwrap_or_default());
                }
                self.expressions(args.unwrap_or_default());
                self.optional(None, size);
            }
            ExprKind::Delete { value, .. } => {
                let ty = self.typer.quiet(value).ty;
                if matches!(self.typer.types.kind(ty.id), TyKind::Pointer(to) if to.id == QTy::VOID.id) {
                    let at = self.typer.start(expr);
                    let before = self.typer.reports.len();
                    self.typer.refuse(at, &DELETE_VOID, Default::default());
                    self.typer.mark_body(before, self.within, at);
                }
                self.expression(value);
            }
            ExprKind::Name { path, scope } => {
                qualified::field(self.typer, self.within, expr, path);
                self.name(expr, path, scope);
            }
            ExprKind::Cast { ty, value, .. } => {
                templates::made(self.typer, ty);
                self.expression(value);
            }
            ExprKind::Designated { value, .. } | ExprKind::Expand(value) => self.expression(value),
            ExprKind::Braces { items, .. } => self.expressions(items),
            ExprKind::Lambda(id) => {
                let decl = *self.typer.program.decl(id);
                if decl.live == Live::Always {
                    ambiguous::captured(self.typer, &decl);
                    copies::captures(self.typer, &decl);
                    self.function(id, &decl);
                }
            }
            ExprKind::Literal(_)
            | ExprKind::This
            | ExprKind::MemberInit { .. }
            | ExprKind::Capture { .. }
            | ExprKind::SizeOf
            | ExprKind::Requires { .. }
            | ExprKind::Opaque => {}
        }
    }

    fn name(&mut self, expr: ExprId, path: Path, scope: ScopeId) {
        if matches!(self.typer.program.path(path), [owner, field] if owner.args.is_some() && field.args.is_none()) {
            templates::only_declared(self.typer, path, scope);
        }
        let Found::Decl(id) = self.typer.program.found(expr, &self.typer.library) else { return };
        let decl = *self.typer.program.decl(id);
        let at = self.typer.start(expr);
        let program = &self.typer.program;
        let kind = match decl.kind {
            DeclKind::Variable if self.deduced == Some(id) => &OWN_VALUE,
            DeclKind::Variable | DeclKind::Parameter => {
                let constant =
                    [Flags::STATIC, Flags::EXTERN, Flags::CONSTEXPR].iter().any(|&flag| decl.flags.has(flag));
                let around = program.scope_of(decl.scope).kind;
                let local = around == ScopeKind::Block || decl.kind == DeclKind::Parameter;
                let ty = self.typer.declared(id);
                let inside = self.typer.crosses(scope, decl.scope, |kind| kind == ScopeKind::Class);
                if constant || !local || !inside || ty.constant || self.typer.is_open(ty) {
                    return;
                }
                &LOCAL_CLASS
            }
            DeclKind::Field if !decl.flags.has(Flags::STATIC) && !decl.flags.has(Flags::BIT_FIELD) => {
                let count = path.end - path.start;
                let in_class = self.typer.crosses(scope, Program::FILE, |kind| kind == ScopeKind::Class);
                if count > 1 && !in_class {
                    &NEEDS_OBJECT
                } else if count == 1 && self.typer.crosses(scope, decl.scope, |kind| kind == ScopeKind::Class) {
                    let owner = program.scope_of(decl.scope).owner;
                    if !owner.is_some_and(|owner| self.is_surely_around(scope, owner)) {
                        return;
                    }
                    &OUTER_FIELD
                } else {
                    return;
                }
            }
            _ => return,
        };
        self.typer.refuse(at, kind, named(decl.name));
    }

    fn is_surely_around(&self, scope: ScopeId, owner: DeclId) -> bool {
        let mut next = Some(scope);
        while let Some(scope) = next {
            let here = self.typer.program.scope_of(scope);
            if here.kind == ScopeKind::Class {
                let Some(class) = here.owner else { return false };
                if class == owner {
                    return true;
                }
                let plain = self.typer.is_plain_class(class) && self.typer.program.bases_of(class).is_empty();
                if !plain {
                    return false;
                }
            }
            next = here.parent;
        }
        false
    }

    fn mark_lambda(&mut self, before: usize, at: u32) {
        let lambda = self.within.filter(|&id| self.typer.program.decl(id).kind == DeclKind::Lambda);
        self.typer.mark_body(before, lambda, at);
    }

    fn called(&mut self, call: ExprId, callee: ExprId, args: List) {
        if let Some(method) = self.only_method(callee) {
            self.type_arguments(args);
            self.deleted(method, callee);
            copies::method_arguments(self.typer, method, args);
            constants::consteval(self.typer, method, (call, callee, args), self.within);
            return;
        }
        if let Some(method) = self.pointed_method(callee) {
            return self.deleted(method, callee);
        }
        let ExprKind::Name { path, scope } = self.typer.program.expr_kind(callee) else { return };
        templates::only_declared(self.typer, path, scope);
        match self.typer.program.found(callee, &self.typer.library) {
            Found::Functions(list) => {
                let is_main = |&id: &DeclId| {
                    let decl = self.typer.program.decl(id);
                    decl.name == Symbol::MAIN && decl.scope == Program::FILE && !decl.flags.has(Flags::FRIEND)
                };
                if list.iter().all(is_main) {
                    let before = self.typer.reports.len();
                    let at = self.typer.start(callee);
                    self.typer.refuse(at, &MAIN_CALLED, Default::default());
                    if matches!(list[..], [id] if self.typer.program.decl(id).body.is_some()) && args.is_empty() {
                        self.mark_lambda(before, at);
                    }
                }
                self.type_arguments(args);
                if let [only] = list[..] {
                    self.deleted(only, callee);
                    copies::arguments(self.typer, only, args);
                    constants::consteval(self.typer, only, (call, callee, args), self.within);
                    templates::called(self.typer, only, callee);
                }
            }
            Found::Library(name) => {
                self.type_arguments(args);
                self.owned(callee, name);
                templates::given(self.typer, callee);
                copies::library_arguments(self.typer, name, args);
                duplicated::made(self.typer, name, callee, args);
                let before = self.typer.reports.len();
                format::call(self.typer, name, args);
                if self.typer.reports.len() != before && self.typer.program.path(path).len() == 2 {
                    if let Some(at) = format::checked_input(self.typer, args) {
                        self.typer.mark_body(before, self.within, at);
                    }
                }
            }
            Found::Decl(id)
                if args.is_empty()
                    && self.typer.program.decl(id).kind == DeclKind::Class
                    && self.typer.program.decl(id).templates.is_empty() =>
            {
                let made = self.typer.type_of_class(id);
                self.classes.created(self.typer, made, self.typer.start(callee));
            }
            _ => {}
        }
    }

    fn owned(&mut self, callee: ExprId, name: LibraryName) {
        let LibraryName::Function(k) = name else { return };
        let ExprKind::Name { path, .. } = self.typer.program.expr_kind(callee) else { return };
        let given = self.typer.program.path(path).last().and_then(|part| part.args);
        let makes = matches!(self.typer.library.function_name(k), "std::make_unique" | "std::make_shared");
        let Some(given) = given.filter(|given| makes && given.len() == 1) else { return };
        let node = crate::model::syntax::TypeNodeId(self.typer.program.lists[given.start as usize]);
        let made = self.typer.resolve(node);
        self.classes.created(self.typer, made, self.typer.start(callee));
    }

    fn type_arguments(&mut self, args: List) {
        for arg in self.typer.program.list::<ExprId>(args).collect::<Vec<_>>() {
            self.type_as_value(arg);
        }
    }

    fn deleted(&mut self, function: DeclId, callee: ExprId) {
        let decl = *self.typer.program.decl(function);
        let at = self.typer.start(callee);
        if decl.kind == DeclKind::Function && decl.flags.has(Flags::DELETED) && !self.typer.reported_in(at, at) {
            let before = self.typer.reports.len();
            self.typer.refuse_deleted_call(at, decl.name);
            if decl.scope == Program::FILE && decl.templates.is_empty() && decl.params.is_empty() {
                self.typer.mark_body(before, self.within, at);
            }
        }
    }

    /// The only method of this name, when no base can have another one.
    fn only_method(&mut self, callee: ExprId) -> Option<DeclId> {
        let ExprKind::Member { base, path, arrow: false } = self.typer.program.expr_kind(callee) else { return None };
        let object = self.typer.quiet(base).ty;
        self.method_of(self.typer.types.referred(object).0, path)
    }

    fn pointed_method(&mut self, callee: ExprId) -> Option<DeclId> {
        let ExprKind::Member { base, path, arrow: true } = self.typer.program.expr_kind(callee) else { return None };
        let object = self.typer.quiet(base).ty;
        let TyKind::Pointer(to) = self.typer.types.kind(object.id) else { return None };
        self.method_of(to, path)
    }

    fn method_of(&mut self, object: QTy, path: Path) -> Option<DeclId> {
        let &[part] = self.typer.program.path(path) else { return None };
        let class = self.typer.plain_class(object)?;
        let plain = self.typer.is_plain_class(class) && self.typer.program.bases_of(class).is_empty();
        let named = self.typer.members_named(class, part.name);
        let &[method] = &named[..] else { return None };
        (plain && self.typer.program.decl(method).kind == DeclKind::Function).then_some(method)
    }
}

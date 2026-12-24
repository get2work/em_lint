use std::rc::Rc;

use super::{Answer, Call, Context, Known, Typer};
use crate::base::{HashMap, HashSet};
use crate::model::problem::Problem;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::tokens::Tokens;
use crate::model::types::{ArgsId, Binding, Candidate, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

const MOST: usize = 5000;

#[derive(Default)]
pub(super) struct Instances {
    known: HashSet<(DeclId, ArgsId)>,
    waiting: Vec<(DeclId, ArgsId)>,
    known_defaults: HashSet<(DeclId, ArgsId)>,
    waiting_defaults: Vec<(DeclId, DeclId, ArgsId)>,
    parts: HashMap<DeclId, Rc<Parts>>,
    special: Option<HashSet<Symbol>>,
    places: Parts,
    pub(super) range: (u32, u32),
}

#[derive(Default)]
struct Parts {
    exprs: Vec<ExprId>,
    decls: Vec<DeclId>,
}

fn opens_list(tokens: &Tokens, from: u32, to: u32) -> bool {
    (from..to).any(|k| tokens.is(k, Op::Less))
}

impl Typer {
    /// The compiler reads the body of a template once more for every call, with the types of that call.
    /// `template<> int32 Box<int32>::size() { ... }` replaces the body, and the class does not list it.
    fn has_special_body(&mut self, method: DeclId) -> bool {
        let name = self.program.decl(method).name;
        if self.instances.special.is_none() {
            self.instances.special = Some(self.special_methods());
        }
        self.instances.special.as_ref().is_some_and(|names| names.contains(&name))
    }

    fn special_methods(&self) -> HashSet<Symbol> {
        let tokens = &self.program.tokens;
        let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::OpenParen].iter().any(|&op| tokens.is(k, op));
        let mut found = HashSet::default();
        for first in (0..tokens.len()).filter(|&k| tokens.name(k) == Some(Symbol::TEMPLATE)) {
            if tokens.is(first + 1, Op::Less) && tokens.is(first + 2, Op::Greater) {
                let end = (first + 3..tokens.len()).find(|&k| ends(k)).unwrap_or(first);
                found.extend(tokens.name(end - 1).filter(|_| tokens.is(end - 2, Op::Scope)));
            }
        }
        found
    }

    /// `noexcept(f(1))` never reads the body of a template `f`.
    pub(super) fn without_instances<T>(&mut self, read: impl FnOnce(&mut Typer) -> T) -> T {
        let (bodies, defaults) = (self.instances.waiting.len(), self.instances.waiting_defaults.len());
        let result = read(self);
        for one in self.instances.waiting.split_off(bodies) {
            self.instances.known.remove(&one);
        }
        for (_, param, args) in self.instances.waiting_defaults.split_off(defaults) {
            self.instances.known_defaults.remove(&(param, args));
        }
        result
    }

    pub(super) fn need_instance(&mut self, set: &Overloads, candidate: &Candidate, call: Call) {
        let in_field = self.context.class.is_some() && self.context.function.is_none() && self.context.lambda.is_none();
        let Some(id) = candidate.decl.filter(|_| self.context.live == Live::Always && !in_field) else { return };
        let Some(&one) = set.list.iter().find(|one| one.decl == Some(id)) else { return };
        if set.list.len() > 1 && self.is_open(self.types.signature(candidate.signature).result) {
            return;
        }
        let in_class = self.program.scope_of(self.program.decl(id).scope).kind == ScopeKind::Class;
        if in_class && self.has_special_body(id) {
            return;
        }
        let decl = *self.program.decl(id);
        let scope = self.program.scope_of(decl.scope);
        let scope_kind = scope.kind;
        let class = scope.owner.filter(|_| scope.kind == ScopeKind::Class);
        let generic = class.filter(|&class| !self.program.decl(class).templates.is_empty());
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let auto = |typer: &Typer, param: DeclId| typer.program.decl(param).ty.filter(|&node| typer.has_auto(node));
        let short = decl.templates.is_empty() && params.iter().any(|&param| auto(self, param).is_some());
        if decl.body.is_none() || decl.templates.is_empty() && generic.is_none() && !short {
            return;
        }
        if short && (generic.is_some() || params.len() != call.args.len()) {
            return;
        }
        if self.types.signature(candidate.signature).params.len() != call.args.len() && decl.kind == DeclKind::Lambda {
            return;
        }
        let special = |id: &DeclId| self.program.decl(*id).flags.has(Flags::SPECIALIZED);
        if class.is_some_and(|class| special(&class)) || self.instances.known.len() >= MOST {
            return;
        }
        let others: Vec<DeclId> = scope.named(decl.name).filter(special).collect();
        let is_open = self.types.signature(candidate.signature).params.iter().any(|&param| self.is_open(param));
        for other in others {
            let Answer::Yes(own) = self.signature(other) else { return };
            if is_open || self.types.signature(own).params == self.types.signature(candidate.signature).params {
                return;
            }
        }
        let mut args: Vec<QTy> = Vec::new();
        if let Some(class) = generic {
            let Some(object) = call.object else { return };
            match self.types.kind(object.ty.id) {
                TyKind::Class(Owner::Script(owner), list) if owner == class => {
                    args.extend(self.types.args(list).iter())
                }
                _ => return,
            }
        }
        if short {
            for (&param, arg) in params.iter().zip(call.args) {
                let ty = match auto(self, param) {
                    Some(node) => self.deduce_auto(node, arg),
                    None => self.declared(param),
                };
                args.push(ty);
            }
        } else if !decl.templates.is_empty() {
            let mut values = call.args.to_vec();
            for value in &mut values {
                let TyKind::Functions(own) = self.types.kind(value.ty.id) else { continue };
                if let [Candidate { signature, templates: 0, on_object: false, .. }] = self.types.set(own).list[..] {
                    let function = self.types.id(TyKind::Function(signature)).plain();
                    value.ty = self.types.pointer(function);
                }
            }
            let Answer::Yes(own) = self.deduced_arguments(&one, call.explicit, &values) else { return };
            args.extend(&own[usize::from(one.first)..]);
        }
        if args.iter().any(|&arg| self.is_open(arg)) {
            return;
        }
        // The only candidate: if its head does not fit, the call itself is an error.
        let is_only =
            set.complete && set.list.len() == 1 && self.program.scope_of(decl.scope).named(decl.name).count() == 1;
        if !is_only && !self.is_head_certain(id) {
            return;
        }
        let args = self.types.arguments(&args);
        if self.instances.known.insert((id, args)) {
            self.instances.waiting.push((id, args));
        }
        if !decl.templates.is_empty() && matches!(scope_kind, ScopeKind::File | ScopeKind::Namespace) {
            for &param in params.iter().skip(call.args.len()) {
                let has_value = matches!(self.program.decl(param).init, Init::Value(_));
                if has_value && self.instances.known_defaults.insert((param, args)) {
                    self.instances.waiting_defaults.push((id, param, args));
                }
            }
        }
    }

    /// `template<typename... T> void f(W x, T... y)`: only what does not depend on `T` has a type.
    pub(super) fn need_open_instance(&mut self, callee: ExprId, given: usize) {
        let Found::Functions(list) = self.program.found(callee, &self.library) else { return };
        let &[id] = &list[..] else { return };
        let decl = *self.program.decl(id);
        let is_pack = |id: DeclId| self.program.decl(id).flags.has(Flags::PACK);
        let fixed = self.program.list(decl.params).filter(|&param| !is_pack(param)).count();
        let file = matches!(self.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        let asked = file && decl.body.is_some() && decl.constraint.is_none() && given >= fixed;
        let packed = self.program.list(decl.templates).any(is_pack);
        if !asked || !packed || self.context.live != Live::Always || self.instances.known.len() >= MOST {
            return;
        }
        let open: Vec<QTy> =
            (0..decl.templates.len()).map(|k| self.types.id(TyKind::Parameter(k as u16)).plain()).collect();
        let args = self.types.arguments(&open);
        if self.instances.known.insert((id, args)) {
            self.instances.waiting.push((id, args));
        }
    }

    /// The compiler reads the destructor and every virtual method for each object of a class template.
    pub(super) fn need_methods(&mut self, object: QTy) {
        let TyKind::Class(Owner::Script(class), args) = self.types.kind(object.id) else { return };
        let decl = self.program.decl(class);
        let own =
            self.context.live == Live::Always && !decl.templates.is_empty() && !decl.flags.has(Flags::SPECIALIZED);
        let Some(scope) = decl.inner.filter(|_| own && !self.is_open(object)) else { return };
        if self.instances.known.len() >= MOST {
            return;
        }
        for id in self.program.scope_of(scope).decls() {
            let decl = self.program.decl(id);
            let read =
                decl.kind == DeclKind::Destructor || decl.kind == DeclKind::Function && decl.flags.has(Flags::VIRTUAL);
            if read && decl.body.is_some() && decl.templates.is_empty() && self.instances.known.insert((id, args)) {
                self.instances.waiting.push((id, args));
            }
        }
    }

    pub fn instantiated(&self) -> Vec<DeclId> {
        let mut all: Vec<DeclId> = self.instances.known.iter().map(|&(id, _)| id).collect();
        all.sort_unstable();
        all.dedup();
        all
    }

    pub fn walk_instances(&mut self) {
        while !(self.instances.waiting.is_empty() && self.instances.waiting_defaults.is_empty()) {
            self.walk_waiting();
            while let Some((function, param, args)) = self.instances.waiting_defaults.pop() {
                self.walk_default(function, param, args);
            }
        }
    }

    /// Read only for a call that leaves it out, and even then without a look at the type of the parameter.
    fn walk_default(&mut self, function: DeclId, param: DeclId, args: ArgsId) {
        let decl = *self.program.decl(function);
        let Some(body) = decl.body else { return };
        let (start, end) = (self.program.decl(param).at, self.program.stmts[body.0 as usize].1.start);
        let parts = self.parts_of(function, (decl.at, self.program.stmts[body.0 as usize].1.end));
        self.forget(&parts);
        let context =
            Context { live: Live::Always, function: None, arguments: Some(args), ..self.context_of(function) };
        let init = self.program.decl(param).init;
        let count = self.reports.len();
        self.within(context, |typer| {
            typer.visit_init(init);
            typer.check_default_reference(param, init);
        });
        self.forget(&parts);
        for report in self.reports.split_off(count) {
            let inside = report.at >= start && report.at < end;
            if inside && !self.reports.iter().any(|old| old.at == report.at) {
                self.reports.push(report);
            }
        }
    }

    fn check_default_reference(&mut self, param: DeclId, init: Init) {
        let Init::Value(value) = init else { return };
        let to = self.declared(param);
        let written = matches!(self.types.referred(to), (of, Some(Binding::Lvalue)) if !of.constant);
        if written && matches!(self.program.expr_kind(value), ExprKind::Literal(_)) {
            self.report(self.start(value), Problem::BindTemporary { to }, &[]);
        }
    }

    fn walk_waiting(&mut self) {
        while let Some((function, args)) = self.instances.waiting.pop() {
            let decl = *self.program.decl(function);
            let Some(body) = decl.body else { continue };
            let span = self.program.stmts[body.0 as usize].1;
            let parts = self.parts_of(function, (decl.at, span.end));
            self.forget(&parts);
            let around = self.context_of(function);
            let list = Rc::clone(self.types.args(args));
            let this = around.this.map(|this| self.types.substitute(this, &list));
            let context =
                Context { live: Live::Always, function: Some(function), this, arguments: Some(args), ..around };
            let context = if decl.kind == DeclKind::Lambda {
                Context { function: None, lambda: Some(function), ..context }
            } else {
                context
            };
            let params: Vec<DeclId> = self.program.list(decl.params).collect();
            if decl.templates.is_empty()
                && params.iter().any(|&param| self.program.decl(param).ty.is_some_and(|node| self.has_auto(node)))
            {
                for (&param, &ty) in params.iter().zip(list.iter()) {
                    self.set_declared(param, ty);
                }
            }
            let count = self.reports.len();
            let returned = std::mem::take(&mut self.returned);
            self.instances.range = (decl.at, span.end);
            self.within(context, |typer| typer.statement(body));
            self.instances.range = (0, 0);
            self.returned = returned;
            self.forget(&parts);
            for report in self.reports.split_off(count) {
                let inside = report.at >= span.start && report.at < span.end;
                if inside && !self.reports.iter().any(|old| old.at == report.at) {
                    self.reports.push(report);
                }
            }
        }
    }

    /// A template can be left out of the choice if its head cannot be formed for a type. Its body is then never read.
    fn is_head_certain(&self, id: DeclId) -> bool {
        let tokens = &self.program.tokens;
        let decl = self.program.decl(id);
        let at = tokens.at_offset(decl.at);
        let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| tokens.is(k, op));
        let first = (0..at).rev().find(|&k| ends(k)).map_or(0, |k| k + 1);
        let last = (at..tokens.len()).find(|&k| ends(k)).unwrap_or(at);
        let own: Vec<Symbol> =
            self.program.list::<DeclId>(decl.templates).map(|param| self.program.decl(param).name).collect();
        let is_condition = |k: u32| {
            let Some(name) = tokens.name(k) else {
                return tokens.is(k, Op::Assign) && k < at && opens_list(tokens, k, at);
            };
            if matches!(name, Symbol::DECLTYPE | Symbol::REQUIRES | Symbol::SIZEOF)
                || own.contains(&name) && tokens.is(k + 1, Op::Scope)
            {
                return true;
            }
            let is_concept = |decl: &Decl| decl.kind == DeclKind::Concept && decl.name == name;
            if k < at && self.program.decls.iter().any(is_concept) {
                return true;
            }
            let text = tokens.names.text(name);
            let is_trait = text.starts_with("enable_if") || text.ends_with("_v") || text.ends_with("_t");
            tokens.is(k + 1, Op::Less) && (is_trait || self.is_alias_template(name))
        };
        !(first..last).any(is_condition)
    }

    fn is_alias_template(&self, name: Symbol) -> bool {
        self.program.decls.iter().any(|decl| {
            decl.name == name
                && matches!(decl.kind, DeclKind::Alias | DeclKind::Variable)
                && (!decl.templates.is_empty() || decl.live == Live::WhenInstantiated)
        })
    }

    fn parts_of(&mut self, function: DeclId, range: (u32, u32)) -> Rc<Parts> {
        if let Some(known) = self.instances.parts.get(&function) {
            return Rc::clone(known);
        }
        if self.instances.places.exprs.is_empty() {
            let mut all = Parts {
                exprs: (0..self.program.exprs.len() as u32).map(ExprId).collect(),
                decls: (0..self.program.decls.len() as u32).map(DeclId).collect(),
            };
            all.exprs.sort_by_key(|&id| self.start(id));
            all.decls.sort_by_key(|&id| self.program.decl(id).at);
            self.instances.places = all;
        }
        let all = &self.instances.places;
        let from = all.exprs.partition_point(|&id| self.start(id) < range.0);
        let to = all.exprs.partition_point(|&id| self.start(id) < range.1);
        let exprs = all.exprs[from..to].to_vec();
        let from = all.decls.partition_point(|&id| self.program.decl(id).at < range.0);
        let to = all.decls.partition_point(|&id| self.program.decl(id).at < range.1);
        let decls = all.decls[from..to].iter().copied().filter(|&id| id != function).collect();
        let parts = Rc::new(Parts { exprs, decls });
        self.instances.parts.insert(function, Rc::clone(&parts));
        parts
    }

    fn forget(&mut self, parts: &Parts) {
        for expr in &parts.exprs {
            self.values[expr.0 as usize] = None;
            self.objects.remove(expr);
        }
        for decl in &parts.decls {
            self.declared[decl.0 as usize] = Known::Not;
            self.signatures[decl.0 as usize] = Known::Not;
            self.bodies.remove(decl);
        }
    }

    pub(super) fn is_in_instance(&self, decl: DeclId) -> bool {
        let at = self.program.decl(decl).at;
        at >= self.instances.range.0 && at < self.instances.range.1
    }
}

#[cfg(test)]
mod tests {
    use crate::model::typer::call::tests::messages_of_instances as messages;

    const HEAD: &str = "struct W { int64 ok; }; struct M { void put(uint64 a, uint32 v) { } };";

    fn check(rest: &str, wanted: &[&str]) {
        assert_eq!(messages(&format!("{HEAD} {rest}")), wanted, "{rest}");
    }

    #[test]
    fn bodies_with_the_types_of_the_call() {
        let around = |body: &str| {
            format!("template<typename T> bool g(T& m, W& w, uint64 a) {{ {body} return true; }} void q() {{ M m; W w; g(m, w, 5); }}")
        };
        check(&around("m.put(a, 1);"), &[]);
        check(&around("m.put(a, 1, 1);"), &["call to `M::put` passes 3 argument(s), but it takes 2"]);
        check(&around("m.put(a, w);"), &["argument 2 (`v`) of `M::put` is `W`, but `uint32` is wanted"]);
        check(&around("if (w) { }"), &["`W` cannot be a condition"]);
        check(&around("m.put(a[0], 1);"), &["`uint64` has no `[]`"]);
    }

    #[test]
    fn lambdas_with_auto() {
        check("void q() { auto g = [](auto a) { return a.ok; }; g(W{1}); }", &[]);
        check("void q() { auto g = [](auto a) { return a.none; }; }", &[]);
        check("void q() { auto g = [](auto a) { return a.none; }; g(W{1}); }", &["no field `none` on type `W`"]);
        check(
            "void q() { int64 n = 1; auto g = [n](auto a) { return a.ok + n; }; g(W{1}); g(M()); }",
            &["no field `ok` on type `M`"],
        );
    }

    #[test]
    fn overloads_constraints_and_members_of_templates() {
        let wrong = "no method `none` on type `W`";
        for refused in [
            "template<typename T> void g(T x) { x.none(); } void g(int64 x) { } void q(W w) { g(w); }",
            "template<typename T> requires (sizeof(T) == 8) void g(T x) { x.none(); } void q(W w) { g(w); }",
            "template<typename T> void g(T x) { x.none(); } template<> void g<int64>(int64 x) { } void q(W w) { g(w); }",
            "template<typename T> struct S { S(T x) { x.none(); } }; void q(W w) { S<W> s(w); }",
            "struct S { template<typename T> S(T x) { x.none(); } }; void q(W w) { S s(w); }",
            "template<typename T> struct S { T x; ~S() { x.none(); } }; void q() { S<W> s; }",
            "template<typename T> struct S { virtual void m(T x) { x.none(); } }; void q() { S<W> s; }",
            "template<typename T> void g(T x) { auto l = [&]() { x.none(); }; } void q(W w) { g(w); }",
            "template<typename T> struct S { static void m(T x) { x.none(); } }; void q(W w) { S<W>::m(w); }",
            "template<typename T> struct S { void operator+(T x) { x.none(); } }; void q(W w) { S<W> s; s + w; }",
            "template<typename T> void operator+(T x, int32 y) { x.none(); } void q(W w) { w + 1; }",
            "template<typename T> struct S { T x; operator int32() { x.none(); return 1; } }; void q() { S<W> s; int32 k = s; }",
            "template<typename T> void g(T x) { x.none(); } void q() { auto p = &g<W>; }",
            "template<typename... T> void g(W x, T... y) { x.none(); } void q(W w) { g(w, 1, 2); }",
        ] {
            check(refused, &[wrong]);
        }
        for accepted in [
            "template<typename T> void g(T x) { x.none(); } void g(W x) { } void q(W w) { g(w); }",
            "template<typename T> void g(T x) { x.none(); } template<> void g<W>(W x) { } void q(W w) { g(w); }",
            "template<typename T> struct S { S() { } S(T x) { x.none(); } void m(T x) { x.none(); } }; void q() { S<W> s; }",
            "W w; template<typename T> int32 g(T x) { x.none(); return 1; } struct S { int32 k = g(w); };",
            "struct K { using type = int64; int64 v; }; template<typename T> typename T::type u(T v) { return v.v; } \
             int64 u(int64 v) { return v; } void q(K k) { u(k); u(2); }",
        ] {
            check(accepted, &[]);
        }
    }

    #[test]
    fn results_with_the_types_of_the_call() {
        check(
            "template<typename T> T g(T a) { return \"a\"; } void q() { throw g<int64>(1); }",
            &["returns a string literal, but the result is `int64`"],
        );
        check("template<typename T> T g(T a) { return a; } void q(W w) { g(1); g(w); g<std::string>(\"a\"); }", &[]);
        check("template<typename T> T g(T a) { return \"a\"; } void q() { g(std::string(\"b\")); }", &[]);
        check("template<typename T> std::vector<T> g(T a) { return {a, a}; } void q(W w) { g(1); g(w); }", &[]);
    }

    #[test]
    fn only_called_templates_have_types() {
        check(
            "template<typename T> void g(T m) { if constexpr (sizeof(T) == 1) { m.none(); } } void q() { g(W{1}); }",
            &[],
        );
        check("template<typename T> void g(T m) { m.none(); }", &[]);
        check(
            "template<typename T> void g(T m) { m.none(); } void q() { g(W{1}); }",
            &["no method `none` on type `W`"],
        );
        check("template<typename T> void g(T m) { m.ok; } void q() { g(W{1}); g(W{2}); }", &[]);
        check(
            "template<typename T> struct B { T v; void m() { v.none(); } void n() { v.none(); } }; void q() { B<W> b; b.m(); }",
            &["no method `none` on type `W`"],
        );
        check(
            "template<typename T> struct A { T v; }; template<typename T> struct B : A<T> { }; \
             template<typename U, typename T> void g(U a, B<T> b) { b.v = 1; } void q() { B<int64> b; g(W{1}, b); }",
            &[],
        );
        check(
            "void none() { } void one(int64 a) { } template<typename F> void g(F f) { f(1); } void q() { g(none); g(one); g(&one); }",
            &["call to `f` passes 1 argument(s), but it takes 0"],
        );
        check("template<typename T> int64 h(T a) { return a; } template<typename T> void g(T m) { h(m.ok); } void q() { g(W{1}); }", &[]);
    }
}

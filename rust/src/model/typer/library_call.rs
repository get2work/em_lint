use std::rc::Rc;

use super::{Answer, Call, Place, Shape, Typer, Use, Value};
use crate::base::{HashMap, HashSet};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::{DeclKind, Extent, Flags, Found, Live, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::types::{Number, Overloads, Owner, QTy, TyId, TyKind};

static JOINED_LIST: Kind = Kind {
    rule: "call-type",
    text: "`std::join` takes no list in braces; write `std::vector<std::string>{...}`",
    live: &[Live::Always],
    silent: None,
};
static SHARED_TEXT: Kind = Kind {
    rule: "call-type",
    text: "`std::make_shared` cannot pass on an array of characters; write `std::string(...)`",
    live: &[Live::Always],
    silent: None,
};

#[derive(Default)]
pub(super) struct Conversions {
    seen: HashMap<(TyId, TyId), HashSet<Option<ExprId>>>,
    shared_by_text: HashSet<TyId>,
    refused: HashSet<Option<ExprId>>,
    waiting: Vec<(u32, Needed)>,
}

enum Needed {
    Pairs(Vec<(TyId, TyId)>),
    Text(TyId),
}

impl Typer {
    pub(super) fn note_conversion(&mut self, from: &Value, to: QTy) {
        let TyKind::Class(Owner::Library(_), _) = self.types.kind(to.id) else { return };
        if from.ty.id != to.id && self.needs_template(from, to) {
            self.conversions.seen.entry((from.ty.id, to.id)).or_default().insert(from.expr);
        }
    }

    fn wait_for_conversions(
        &mut self,
        at: u32,
        pairs: Vec<(TyId, TyId)>,
        values: impl Iterator<Item = Option<ExprId>>,
    ) {
        self.conversions.refused.extend(values);
        self.conversions.waiting.push((at, Needed::Pairs(pairs)));
    }

    /// The compiler takes such a value as soon as the same conversion stands anywhere else in the program, also below.
    pub fn drop_conversions_made_elsewhere(&mut self) {
        let Conversions { seen, shared_by_text, refused, waiting } = std::mem::take(&mut self.conversions);
        let is_part = self.program.extent == Extent::Part;
        let is_made = |needed: &Needed| match needed {
            Needed::Text(made) => shared_by_text.contains(made),
            Needed::Pairs(pairs) => {
                pairs.iter().all(|pair| seen.get(pair).is_some_and(|all| all.iter().any(|one| !refused.contains(one))))
            }
        };
        let taken: HashSet<u32> =
            waiting.iter().filter(|(_, needed)| is_part || is_made(needed)).map(|&(at, _)| at).collect();
        self.reports.retain(|report| {
            let is_asked = match report.problem {
                Problem::Other { kind, .. } => std::ptr::eq(kind, &SHARED_TEXT),
                Problem::NoOverload { .. } | Problem::Argument { .. } => true,
                _ => false,
            };
            !is_asked || !taken.contains(&report.at)
        });
    }

    pub(super) fn refuses_library_call(&mut self, set: &Overloads, call: Call) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        if let (&[made], "std::make_shared") = (call.explicit, self.library.function_name(k)) {
            let is_text = |value: &Value| {
                value.ty.constant && value.place == Place::Object && self.is_of(value.ty, "std::string")
            };
            if call.args.iter().any(is_text) {
                self.conversions.shared_by_text.insert(made.id);
            }
        }
        if self.context.function.is_none() && self.context.lambda.is_none() {
            return false;
        }
        match self.library.function_name(k) {
            "std::join" => self.joins_list(call.args),
            "std::make_shared" => self.shares_text(call),
            _ => false,
        }
    }

    fn joins_list(&mut self, args: &[Value]) -> bool {
        let &[list, separator] = args else { return false };
        let Some(expr) = list.expr else { return false };
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return false };
        let items: Vec<ExprId> = self.program.list(items).collect();
        let narrow =
            |typer: &Typer, ty: QTy| typer.is_of(ty, "std::string") || typer.letter_of(ty) == Some(Number::Char);
        let fits = narrow(self, separator.ty)
            && items.iter().all(|&item| {
                let ty = self.value(item, Use::default()).ty;
                self.number_of(ty).is_some() || narrow(self, ty)
            });
        fits && self.report(self.start(expr), Problem::Other { kind: &JOINED_LIST, parts: Parts::default() }, &[])
    }

    fn letter_of(&self, ty: QTy) -> Option<Number> {
        match self.types.kind(ty.id) {
            TyKind::Array(of, _) | TyKind::Pointer(of) => {
                self.number_of(of).filter(|number| matches!(number, Number::Char | Number::Wchar))
            }
            _ => None,
        }
    }

    /// A class with the base `std::enable_shared_from_this` takes the text.
    fn has_library_base(&mut self, class: QTy) -> bool {
        match self.bases(class) {
            Answer::Yes(bases) => {
                bases.iter().any(|&(base, ..)| !self.is_script_class(base) || self.has_library_base(base))
            }
            _ => true,
        }
    }

    fn shares_text(&mut self, call: Call) -> bool {
        let &[made] = call.explicit else { return false };
        if !self.is_of(made, "std::string") && self.has_library_base(made) {
            return false;
        }
        let is_text = |value: &&Value| {
            let kept = matches!(value.shape, Shape::Literal | Shape::Name);
            let constant =
                matches!(self.types.kind(value.ty.id), TyKind::Array(of, _) if of.constant || value.ty.constant);
            kept && constant && self.letter_of(value.ty).is_some()
        };
        let Some(expr) = call.args.iter().find(is_text).and_then(|value| value.expr) else { return false };
        self.conversions.waiting.push((self.start(expr), Needed::Text(made.id)));
        self.report(self.start(expr), Problem::Other { kind: &SHARED_TEXT, parts: Parts::default() }, &[])
    }

    fn needs_template(&mut self, from: &Value, to: QTy) -> bool {
        if self.is_open(from.ty) || self.is_open(to) {
            return false;
        }
        if self.is_of(to, "std::variant") {
            let plain = self.number_of(from.ty).is_some() || self.is_of(from.ty, "std::string");
            let text = from.shape == Shape::Literal && self.letter_of(from.ty) == Some(Number::Char);
            return plain || text || self.is_script_class(from.ty) && self.has_no_conversions(from.ty);
        }
        let owned = |typer: &Typer, ty: QTy, name: &str| match typer.types.kind(ty.id) {
            TyKind::Class(_, of) if typer.is_of(ty, name) => match typer.types.args(of)[..] {
                [of] if !of.constant && typer.is_script_class(of) => Some(of),
                _ => None,
            },
            _ => None,
        };
        let (shared, unique) = (owned(self, from.ty, "std::shared_ptr"), owned(self, from.ty, "std::unique_ptr"));
        let (own, wanted) = match (owned(self, to, "std::shared_ptr"), owned(self, to, "std::unique_ptr")) {
            (Some(wanted), _) => (shared.or(unique), wanted),
            (_, Some(wanted)) => (unique, wanted),
            _ => return false,
        };
        let Some(own) = own else { return false };
        from.ty.id != to.id && self.relation(own, wanted).yes().is_some()
    }

    /// A function takes `std::unique_ptr<Derived>` for `std::unique_ptr<Base>`, a lambda, a delegate and an own `operator()` do not.
    pub(super) fn wrong_by_value(
        &mut self,
        callee: ExprId,
        set: &Overloads,
        args: &[Value],
    ) -> Option<(usize, Value, QTy)> {
        let called = match self.program.expr_kind(callee) {
            ExprKind::Lambda(_) => true,
            ExprKind::Name { .. } => matches!(self.program.found(callee, &self.library), Found::Decl(id) if {
                let decl = self.program.decl(id);
                let inside = self.program.scope_of(decl.scope).kind == ScopeKind::Block;
                inside && decl.kind == DeclKind::Variable && !decl.flags.has(Flags::STATIC)
            }),
            _ => false,
        };
        let [one] = set.list[..] else { return None };
        if !called || one.templates > 0 || one.library.is_some() {
            return None;
        }
        let signature = Rc::clone(self.types.signature(one.signature));
        let found = args.iter().zip(signature.params.iter()).enumerate().find_map(|(index, (value, &to))| {
            let moved = value.expr.and_then(|expr| self.moved_value(expr));
            let value = moved.map_or(*value, |ty| Value { ty, ..*value });
            self.needs_template(&value, self.types.referred(to).0).then_some((index, value, to))
        });
        if let Some((_, value, to)) = found {
            let (at, to) = (value.expr.map_or(0, |expr| self.start(expr)), self.types.referred(to).0);
            self.wait_for_conversions(at, vec![(value.ty.id, to.id)], [value.expr].into_iter());
        }
        found
    }

    pub(super) fn lists_misfit(&mut self, to: QTy, items: &[ExprId], at: u32) -> bool {
        let TyKind::Class(_, args) = self.types.kind(to.id) else { return false };
        let holds = ["std::vector", "std::list", "std::deque"].iter().any(|name| self.is_of(to, name));
        let element = self.types.args(args).first().copied().filter(|_| holds);
        let asked =
            |ty: &QTy| ["std::variant", "std::shared_ptr", "std::unique_ptr"].iter().any(|name| self.is_of(*ty, name));
        let Some(element) = element.filter(asked) else { return false };
        let (mut misfits, mut pairs) = (Vec::new(), Vec::new());
        for &item in items {
            match self.program.expr_kind(item) {
                ExprKind::Expand(_) | ExprKind::Designated { .. } => return false,
                ExprKind::Braces { .. } => misfits.push(false),
                _ => {
                    let value = self.value(item, Use { wanted: Some(element), ..Use::default() });
                    let misfit = self.needs_template(&value, element);
                    misfits.push(misfit);
                    pairs.extend(misfit.then_some((value.ty.id, element.id)));
                }
            }
        }
        let Some(&first) = items.first() else { return false };
        let is_count = self.value(first, Use::default());
        let is_count = self.number_of(is_count.ty).is_some();
        // `std::vector<V> v{3, x};` holds three times `x`.
        let is_wrong = !pairs.is_empty() && !(is_count && (items.len() == 1 || misfits[1..] == [false]));
        if is_wrong {
            self.wait_for_conversions(at, pairs, items.iter().copied().map(Some));
        }
        is_wrong
    }
}

#[cfg(test)]
mod tests {
    use crate::model::typer::call::tests::messages_of_instances as messages;

    fn accepted(head: &str, bodies: &[&str]) {
        for body in bodies {
            assert_eq!(messages(&format!("{head} void q() {{ {body} }}")), [""; 0], "{body}");
        }
    }

    fn refused(head: &str, message: &str, bodies: &[&str]) {
        for body in bodies {
            assert_eq!(messages(&format!("{head} void q() {{ {body} }}")), [message], "{body}");
        }
    }

    #[test]
    fn lists_to_join() {
        let head = "std::string join(const std::vector<std::string>& v, const std::string& s) { return s; }";
        accepted(
            head,
            &[
                "auto j = std::join({L\"x\", L\"y\"}, L\"/\");",
                "std::string j = std::join(std::vector<std::string>{\"x\", \"y\"}, \"/\");",
                "std::string j = join({\"x\", \"y\"}, \"/\");",
            ],
        );
        refused(
            head,
            "`std::join` takes no list in braces; write `std::vector<std::string>{...}`",
            &[
                "std::string j = std::join({\"x\", \"y\"}, \"/\");",
                "std::string j = std::join({\"x\"}, \"/\");",
                "std::string j = std::join({}, \"/\");",
                "std::string j = std::join({1, 2}, \"/\");",
                "std::string s; std::string j = std::join({s, \"y\"}, s);",
                "const char* p = \"a\"; std::join({p, p}, \"/\");",
            ],
        );
    }

    #[test]
    fn texts_for_shared_objects() {
        let head = "struct T { std::string n; T(const std::string& s, int32 k = 0) : n(s) { } };
            struct P { std::shared_ptr<T> t = std::make_shared<T>(\"a\"); };
            struct O : std::enable_shared_from_this<O> { std::string n; O(const std::string& s) : n(s) { } };";
        accepted(
            head,
            &[
                "auto p = std::make_shared<T>(std::string(\"a\"));",
                "auto p = std::make_shared<O>(\"a\");",
                "const char* s = \"a\"; auto p = std::make_shared<T>(s);",
                "char s[4] = \"abc\"; auto p = std::make_shared<T>(s);",
                "bool b = true; auto p = std::make_shared<T>(b ? \"a\" : \"bc\");",
                "auto p = std::make_unique<T>(\"a\");",
                "std::shared_ptr<T> p(new T(\"a\"));",
            ],
        );
        refused(
            head,
            "`std::make_shared` cannot pass on an array of characters; write `std::string(...)`",
            &[
                "auto p = std::make_shared<T>(\"a\");",
                "auto p = std::make_shared<T>(\"a\", 1);",
                "const char s[] = \"a\"; auto p = std::make_shared<T>(s);",
                "auto p = std::make_shared<std::string>(\"a\");",
                "auto l = []() { auto p = std::make_shared<T>(\"a\"); }; l();",
            ],
        );
    }

    #[test]
    fn lists_of_alternatives() {
        let head = "struct A { int32 v; }; struct B { int32 v; }; using V = std::variant<A, B>;";
        accepted(
            head,
            &[
                "std::vector<V> l = {V(A{1}), V(B{2})};",
                "V a = A{1}; std::vector<V> l = {a, a};",
                "std::vector<V> l; l.push_back(A{1}); l.push_back({A{1}});",
                "V l[2] = {A{1}, B{2}};",
                "std::vector<V> l{3}; std::vector<V> m{3, V(A{1})};",
                "std::vector<std::optional<int32>> l = {1, std::nullopt};",
            ],
        );
        refused(
            head,
            "no overload of `std::vector<std::variant<A, B>>` takes arguments of these types",
            &[
                "std::vector<V> l = {A{1}, B{2}};",
                "std::vector<V> l{A{1}};",
                "std::vector<V> l = {V(A{1}), B{2}};",
                "A a; std::vector<V> l; l = {a, a};",
            ],
        );
        refused(
            head,
            "no overload of `std::vector<std::variant<int32, std::string>>` takes arguments of these types",
            &["std::vector<std::variant<int32, std::string>> l = {1, \"a\"};"],
        );
    }

    #[test]
    fn lists_of_owners() {
        let head = "struct P { virtual ~P() { } }; struct D : P { }; struct E : P { };";
        accepted(
            head,
            &[
                "std::vector<std::shared_ptr<P>> l = {std::make_shared<P>(), nullptr};",
                "std::vector<std::shared_ptr<P>> l = {std::shared_ptr<P>(new D()), std::shared_ptr<P>(new E())};",
                "std::vector<std::shared_ptr<P>> l; l.push_back(std::make_shared<D>());",
                "std::shared_ptr<P> l[2] = {std::make_shared<D>(), std::make_shared<E>()};",
                "D d; E e; std::vector<P*> l = {&d, &e};",
            ],
        );
        refused(
            head,
            "no overload of `std::vector<std::shared_ptr<P>>` takes arguments of these types",
            &[
                "std::vector<std::shared_ptr<P>> l = {std::make_shared<D>(), std::make_shared<E>()};",
                "std::vector<std::shared_ptr<P>> l{std::make_shared<D>()};",
                "auto a = std::make_shared<D>(); std::vector<std::shared_ptr<P>> l = {std::make_shared<P>(), a};",
            ],
        );
    }

    #[test]
    fn owners_for_called_values() {
        let head = "struct A { virtual ~A() { } }; struct B : A { }; delegate void take_t(std::unique_ptr<A> p);
            void take(std::unique_ptr<A> p) { } struct M { void operator()(std::unique_ptr<A> p) { } };
            template<typename F> void run(F l) { l(std::make_unique<B>()); }";
        accepted(
            head,
            &[
                "take(std::make_unique<B>());",
                "run([](std::unique_ptr<A> p) { });",
                "auto l = [](std::unique_ptr<A> p) { }; l(std::make_unique<A>()); l(nullptr);",
                "auto l = [](auto p) { }; l(std::make_unique<B>());",
                "auto l = [](A* p) { }; B b; l(&b);",
                "auto l = [](std::optional<int32> p) { }; l(1);",
            ],
        );
        let wrong = |callee: &str, param: &str| {
            format!("argument 1 (`{param}`) of `{callee}` is `std::unique_ptr<B>`, but `std::unique_ptr<A>` is wanted")
        };
        for (callee, body) in [
            ("l", "auto l = [](std::unique_ptr<A> p) { }; l(std::make_unique<B>());"),
            ("l", "auto l = [](std::unique_ptr<A> p) { }; auto b = std::make_unique<B>(); l(std::move(b));"),
            ("lambda", "[](std::unique_ptr<A> p) { }(std::make_unique<B>());"),
            ("M::operator()", "M l; l(std::make_unique<B>());"),
            ("l", "take_t l = take; l(std::make_unique<B>());"),
        ] {
            refused(head, &wrong(callee, "p"), &[body]);
        }
        refused(
            head,
            "argument 1 (`p`) of `l` is `std::shared_ptr<B>`, but `const std::shared_ptr<A>&` is wanted",
            &["auto l = [](const std::shared_ptr<A>& p) { }; l(std::make_shared<B>());"],
        );
        refused(
            head,
            "argument 1 (`p`) of `l` is `int32`, but `std::variant<int32, std::string>` is wanted",
            &["auto l = [](std::variant<int32, std::string> p) { }; l(1);"],
        );
    }
}

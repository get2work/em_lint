use super::{Call, Typer, Use, Value};
use crate::model::library::LibraryName;
use crate::model::problem::{Kind, Parts, Problem};
use crate::model::program::Live;
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::types::{Number, Overloads, QTy, TyKind};

static JOINED_LIST: Kind = Kind {
    rule: "call-type",
    text: "`std::join` takes no list in braces; write `std::vector<std::string>{...}`",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn refuses_library_call(&mut self, set: &Overloads, call: Call) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        if self.context.function.is_none() && self.context.lambda.is_none() {
            return false;
        }
        self.library.function_name(k) == "std::join" && self.joins_list(call.args)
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
    fn values_another_conversion_brings() {
        let head = "struct A { virtual ~A() { } }; struct B : A { }; delegate void take_t(std::unique_ptr<A> p);
            struct T { std::string n; T(const std::string& s) : n(s) { } }; using V = std::variant<A, B>;
            void take(std::unique_ptr<A> p) { } struct M { void operator()(std::unique_ptr<A> p) { } };";
        accepted(
            head,
            &[
                "auto l = [](std::unique_ptr<A> p) { }; auto b = std::make_unique<B>(); l(std::move(b));",
                "take_t l = take; l(std::make_unique<B>()); M m; m(std::make_unique<B>());",
                "auto l = [](const std::shared_ptr<A>& p) { }; l(std::make_shared<B>());",
                "std::vector<std::shared_ptr<A>> l = {std::make_shared<B>(), std::make_shared<A>()};",
                "auto p = std::make_shared<T>(\"a\"); auto q = std::make_shared<std::string>(\"a\");",
                "std::vector<V> l = {A{}, B{}}; auto k = [](V p) { }; k(A{});",
            ],
        );
    }

    #[test]
    fn owners_of_unrelated_classes() {
        let head = "struct A { virtual ~A() { } }; struct C { };";
        refused(
            head,
            "cannot convert `std::unique_ptr<C>` to `std::unique_ptr<A>`",
            &["std::unique_ptr<A> p = std::make_unique<C>();"],
        );
        refused(
            head,
            "argument 1 (`p`) of `l` is `std::shared_ptr<C>`, but `std::shared_ptr<A>` is wanted",
            &["auto l = [](std::shared_ptr<A> p) { }; l(std::make_shared<C>());"],
        );
    }
}

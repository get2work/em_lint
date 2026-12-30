use super::{Call, Shape, Typer, Use, Value};
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Kind, Parts, Problem};
use crate::model::program::{DeclKind, Found, Live, Program};
use crate::model::syntax::{ExprId, ExprKind, List};
use crate::model::types::{Candidate, Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::Symbol;

static JOINED_LIST: Kind = Kind {
    rule: "call-type",
    text: "`std::join` takes no list in braces; write `std::vector<std::string>{...}`",
    live: &[Live::Always],
    silent: None,
};
static SWAPPED_CONST: Kind = Kind {
    rule: "const",
    text: "`std::swap` cannot write to {type}; the object that holds it is constant",
    live: &[Live::Always],
    silent: None,
};
static LISTED_FOR_SEVERAL: Kind = Kind {
    rule: "call-type",
    text: "`{name}` returns several values, so the compiler takes no list in braces for its argument; write its type before the list",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn refuses_library_call(&mut self, set: &Overloads, call: Call) -> bool {
        let Some(LibraryName::Function(k)) = set.list.first().and_then(|one| one.library) else { return false };
        if self.context.function.is_none() && self.context.lambda.is_none() {
            return false;
        }
        let known = || set.complete && set.list.iter().all(|one| one.library == Some(LibraryName::Function(k)));
        match (self.library.function_name(k), call.explicit, call.args) {
            ("std::join", _, _) => self.joins_list(call.args),
            ("std::swap", _, _) => self.swaps_constant(call.args),
            ("render::draw_rect", [], [_, size, _, _, _, _]) if known() && set.list.len() == 1 => {
                let sig = self.types.signature(set.list[0].signature);
                sig.params.get(1).is_some_and(|&ty| self.is_of(ty, "vec2")) && self.narrows_float_list(size, true)
            }
            ("std::max", &[ty], [list]) if known() && ty == QTy::number(Number::Float64) => {
                self.narrows_float_list(list, false)
            }
            _ => false,
        }
    }

    pub(super) fn library_mismatch(&self, expr: ExprId, set: &Overloads, call: Call) -> Option<Problem> {
        let target @ LibraryName::Function(k) = set.list.first()?.library? else { return None };
        if !set.complete || !call.explicit.is_empty() || call.object.is_some() || set.list.len() < 2 {
            return None;
        }
        let name = self.library.function_name(k);
        let is_enum = |arg: &Value| {
            matches!(self.types.kind(arg.ty.id), TyKind::Enum(owner @ Owner::Script(id))
                if self.is_scoped(owner) == Some(false) && self.program.decl(id).ty.is_none())
        };
        let integer = |arg: &Value| {
            matches!(
                self.number_of(arg.ty),
                Some(Number::Int32 | Number::Int64 | Number::Uint32 | Number::Uint64 | Number::Char | Number::Bool)
            )
        };
        let pair = |a: &Value, b: &Value, c: &Value| {
            a.ty.id == b.ty.id
                && matches!(self.number_of(a.ty), Some(Number::Uint32 | Number::Uint64))
                && self.number_of(c.ty).is_some_and(Number::is_float)
        };
        let callee = Callee::Library(target);
        let member = Symbol::NONE;
        let problem = match (name, call.args) {
            ("println" | "std::to_string" | "std::stoi", [arg]) if self.function_argument(arg) => {
                Problem::NoOverload { callee, member, given: 1 }
            }
            ("sin" | "sqrt" | "abs", [arg]) if self.function_argument(arg) => Problem::Ambiguous { callee, member },
            ("pow", [base, exponent])
                if self.number_of(base.ty) == Some(Number::Float64) && self.function_argument(exponent) =>
            {
                Problem::Ambiguous { callee, member }
            }
            ("pow" | "atan2", [a, b]) if is_enum(a) && (integer(b) || is_enum(b)) || is_enum(b) && integer(a) => {
                Problem::Ambiguous { callee, member }
            }
            ("clamp", [a, b, c]) if pair(a, b, c) || pair(c, b, a) => Problem::Ambiguous { callee, member },
            (_, [arg]) if is_enum(arg) && self.integer_to_float(set) => Problem::Ambiguous { callee, member },
            _ => return None,
        };
        let ExprKind::Name { path, .. } = self.program.expr_kind(expr) else { return None };
        let part = self.program.path(path).last()?;
        if self.context.behind_return
            || !self.checked_call(expr)
            || self.program.scope_of(Program::FILE).named(part.name).next().is_some()
            || self.program.may_find_by_argument(part.name, None)
            || self.program.found(expr, &self.library) != Found::Library(target)
            || !set.list.iter().all(|one| one.library == Some(target) && one.templates == 0)
            || call.args.iter().any(|arg| {
                self.is_open(arg.ty)
                    || !matches!(arg.shape, Shape::Name | Shape::Literal) && !self.function_argument(arg)
            })
        {
            return None;
        }
        Some(problem)
    }

    pub(super) fn misplaced_callable(&self, expr: ExprId, set: &Overloads, call: Call) -> Option<(u32, Problem)> {
        let target = set.list.first()?.library?;
        if !set.complete || !call.explicit.is_empty() || self.context.behind_return {
            return None;
        }
        let index = call.args.iter().position(|arg| self.function_argument(arg))?;
        let arg = call.args[index];
        let source = arg.expr?;
        if !matches!(self.program.expr_kind(source), ExprKind::Name { .. } | ExprKind::Lambda { .. })
            || call.args.iter().any(|arg| self.is_open(arg.ty))
            || !set.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                one.library == Some(target)
                    && one.templates == 0
                    && !sig.variadic
                    && !self.is_open(sig.result)
                    && sig.params.iter().all(|&param| !self.is_open(param))
            })
        {
            return None;
        }
        let callee = Callee::Library(target);
        match (target, self.program.expr_kind(expr), call.object) {
            (LibraryName::Function(k), ExprKind::Name { path, scope }, None) => {
                let [one] = set.list[..] else { return None };
                let sig = self.types.signature(one.signature);
                let parts = self.program.path(path);
                let name = parts.last()?.name;
                if sig.params.len() != call.args.len()
                    || path.global
                    || parts.iter().any(|part| {
                        part.args.is_some() || self.program.scope_of(Program::FILE).named(part.name).next().is_some()
                    })
                    || self.program.may_find_by_argument(name, None)
                    || self.program.found(expr, &self.library) != Found::Library(target)
                    || !self.checked_caller(scope, self.start(expr))
                {
                    return None;
                }
                let to = sig.params[index];
                if !self.refuses_callable(k, index, &sig.params) {
                    return None;
                }
                let problem = Problem::Argument {
                    callee,
                    member: Symbol::NONE,
                    index: index as u16,
                    param: Symbol::NONE,
                    from: arg.ty,
                    to,
                };
                Some((self.start(source), problem))
            }
            (LibraryName::Type(k), ExprKind::Member { base, path, arrow: false }, Some(object)) => {
                let [part] = self.program.path(path) else { return None };
                if self.library.type_name(k) != "std::string"
                    || !self.is_of(object.ty, "std::string")
                    || call.args.len() != 1
                    || part.args.is_some()
                    || !self.checked_call(base)
                {
                    return None;
                }
                let mut text = false;
                let mut character = false;
                for one in set.list.iter() {
                    let sig = self.types.signature(one.signature);
                    if sig.required > 1 {
                        continue;
                    }
                    if !one.on_object || !sig.constant || sig.result != QTy::number(Number::Int64) {
                        return None;
                    }
                    let to = self.types.referred(*sig.params.first()?).0;
                    if self.is_of(to, "std::string") {
                        text = true;
                    } else if self.number_of(to) == Some(Number::Char) {
                        character = true;
                    } else if !self.is_of(to, "std::string_view") && self.letter_of(to) != Some(Number::Char) {
                        return None;
                    }
                }
                (text && character).then_some((part.at, Problem::NoOverload { callee, member: part.name, given: 1 }))
            }
            _ => None,
        }
    }

    fn refuses_callable(&self, function: u16, index: usize, params: &[QTy]) -> bool {
        let to = params[index];
        if let TyKind::Number(n) = self.types.kind(to.id) {
            return n != Number::Bool
                && (self.library.refuses_delegate(function, index)
                    || self.library.is_strict(function, "enum", index == 0));
        }
        if index != 0 || !params.iter().all(|&param| param == to) {
            return false;
        }
        let (value, binding) = self.types.referred(to);
        if binding.is_some() && !value.constant {
            return false;
        }
        match self.types.kind(value.id) {
            TyKind::Enum(owner @ Owner::Library(_)) => self.is_scoped(owner) == Some(true),
            TyKind::Class(Owner::Library(class), args) if self.library.is_answered(class, "convert") => {
                self.is_value_of_host(value)
                    || self.is_of(value, "std::string")
                    || self.is_of(value, "std::vector")
                        && matches!(self.types.args(args)[..], [element] if self.number_of(element).is_some())
            }
            _ => false,
        }
    }

    fn integer_to_float(&self, set: &Overloads) -> bool {
        let result = |number| {
            set.list.iter().find_map(|one| {
                let sig = self.types.signature(one.signature);
                (sig.params[..] == [QTy::number(number)]).then_some(sig.result)
            })
        };
        result(Number::Float32) == Some(QTy::number(Number::Float32))
            && result(Number::Float64) == Some(QTy::number(Number::Float64))
            && result(Number::Int32) == Some(QTy::number(Number::Float64))
            && result(Number::Uint64) == Some(QTy::number(Number::Float64))
    }

    fn function_argument(&self, arg: &Value) -> bool {
        match self.types.kind(arg.ty.id) {
            TyKind::Closure(id) => {
                let decl = self.program.decl(id);
                decl.templates.is_empty() && decl.params.is_empty()
            }
            TyKind::Delegate(_) => arg.expr.is_some_and(|expr| {
                matches!(self.program.found(expr, &self.library), Found::Decl(id)
                    if self.program.decl(id).kind == DeclKind::Parameter)
            }),
            TyKind::Pointer(to) => arg.shape == Shape::Name && self.is_function(to),
            TyKind::Functions(id) => {
                let set = self.types.set(id);
                let [one] = set.list[..] else { return false };
                set.complete
                    && one.templates == 0
                    && one.decl.is_some_and(|id| {
                        let decl = self.program.decl(id);
                        decl.kind == DeclKind::Function && decl.scope == Program::FILE && decl.body.is_some()
                    })
            }
            _ => false,
        }
    }

    fn literal_list(&self, item: ExprId) -> bool {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(item) else { return false };
        items.len() > 1
            && self.in_plain_function()
            && !self.context.behind_return
            && self.program.list(items).all(|id| matches!(self.program.expr_kind(id), ExprKind::Literal(_)))
    }

    fn joins_list(&mut self, args: &[Value]) -> bool {
        let &[list, separator] = args else { return false };
        let Some(expr) = list.expr else { return false };
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return false };
        let items: Vec<ExprId> = self.program.list(items).collect();
        let narrow =
            |typer: &Typer, ty: QTy| typer.is_of(ty, "std::string") || typer.letter_of(ty) == Some(Number::Char);
        if !narrow(self, separator.ty) {
            return false;
        }
        let several = items.len() > 1
            && self.in_plain_function()
            && !items.iter().any(|&item| matches!(self.program.expr_kind(item), ExprKind::Expand(_)));
        let simple = items.iter().all(|&item| {
            let ty = self.value(item, Use::default()).ty;
            self.number_of(ty).is_some() || narrow(self, ty)
        });
        (simple || several || matches!(items[..], [item] if self.literal_list(item)))
            && self.report(self.start(expr), Problem::Other { kind: &JOINED_LIST, parts: Parts::default() }, &[])
    }

    fn swaps_constant(&mut self, args: &[Value]) -> bool {
        let is_part = |typer: &Typer, value: &Value| {
            value.ty.constant
                && value.expr.is_some_and(|expr| {
                    matches!(typer.program.expr_kind(expr), ExprKind::Index { .. } | ExprKind::Member { .. })
                })
        };
        let Some(value) = args.iter().find(|value| is_part(self, value)).copied() else { return false };
        let Some(expr) = value.expr.filter(|_| args.len() == 2 && !self.is_open(value.ty)) else { return false };
        let parts = Parts { types: [Some(value.ty), None], ..Parts::default() };
        self.report(self.start(expr), Problem::Other { kind: &SWAPPED_CONST, parts }, &[value])
    }

    /// `auto (a, b) = ends({1, 2});`: one value in the list compiles.
    pub(super) fn refuses_list(&mut self, set: &Overloads, args: List, name: Symbol) -> bool {
        let returns_several = |one: &Candidate| one.decl.is_some_and(|id| self.returns_several(id));
        if !set.list.iter().any(returns_several) || set.list.iter().any(|one| one.templates != 0) {
            return false;
        }
        let is_long =
            |&arg: &ExprId| matches!(self.program.expr_kind(arg), ExprKind::Braces { items, .. } if items.len() > 1);
        let list = self.program.list::<ExprId>(args).find(is_long);
        let list = if set.list.iter().all(returns_several) {
            let nested = |&arg: &ExprId| {
                matches!(self.program.expr_kind(arg), ExprKind::Braces { items, designated: false }
                    if items.len() == 1 && self.program.list(items).any(|item| self.literal_list(item)))
            };
            let Some(list) = list.or_else(|| self.program.list(args).find(nested)) else { return false };
            list
        } else {
            let Some(list) = list else { return false };
            let scalar = |one: &Candidate| {
                let sig = self.types.signature(one.signature);
                !sig.variadic && matches!(sig.params[..], [ty] if self.number_of(ty).is_some())
            };
            if args.len() != 1
                || !set.complete
                || !self.literal_list(list)
                || !set.list.iter().all(|one| {
                    one.decl.is_some_and(|id| self.program.decl(id).scope == Program::FILE)
                        && (returns_several(one) || scalar(one))
                })
            {
                return false;
            }
            list
        };
        let parts = Parts { names: [name; 2], ..Parts::default() };
        self.report(self.start(list), Problem::Other { kind: &LISTED_FOR_SEVERAL, parts }, &[])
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

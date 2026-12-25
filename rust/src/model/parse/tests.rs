use super::{bodies, Parser};
use crate::base::{literal_ranges, mask_literals};
use crate::model::library::Library;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Init, Live, Program};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, Path, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::tokens::Tokens;
use crate::model::words::Symbol;

struct Show<'p>(&'p Program);

impl Show<'_> {
    fn symbol(&self, name: Symbol) -> String {
        self.0.tokens.names.text(name).to_string()
    }

    fn path(&self, path: Path) -> String {
        let part = |part: &crate::model::syntax::Part| {
            let args = part.args.map(|args| format!("<{}>", self.types(args))).unwrap_or_default();
            format!("{}{args}", self.symbol(part.name))
        };
        let parts: Vec<String> = self.0.path(path).iter().map(part).collect();
        format!("{}{}", if path.global { "::" } else { "" }, parts.join("::"))
    }

    fn types(&self, list: List) -> String {
        self.0.list::<TypeNodeId>(list).map(|ty| self.ty(ty)).collect::<Vec<_>>().join(", ")
    }

    fn ty(&self, ty: TypeNodeId) -> String {
        match self.0.node(ty) {
            TypeNode::Auto => "auto".into(),
            TypeNode::Named { path, .. } => self.path(path),
            TypeNode::Const(of) => format!("const({})", self.ty(of)),
            TypeNode::Pointer(of) => format!("ptr({})", self.ty(of)),
            TypeNode::Reference(of, how) => format!("{how:?}({})", self.ty(of)),
            TypeNode::Array(of, size) => {
                format!("array({}, {})", self.ty(of), size.map(|size| self.expr(size)).unwrap_or_default())
            }
            TypeNode::Function { result, params, variadic } => {
                format!("fn({}{}) -> {}", self.types(params), if variadic { ", ..." } else { "" }, self.ty(result))
            }
            TypeNode::Decltype(of) => format!("decltype({})", self.expr(of)),
            TypeNode::Value(of) => format!("={}", self.expr(of)),
            TypeNode::Opaque => "?".into(),
        }
    }

    fn exprs(&self, list: List) -> String {
        self.0.list::<ExprId>(list).map(|expr| self.expr(expr)).collect::<Vec<_>>().join(", ")
    }

    fn expr(&self, expr: ExprId) -> String {
        match self.0.expr_kind(expr) {
            ExprKind::Name { path, .. } => self.path(path),
            ExprKind::Literal(Literal::Number(number, _)) => number.text().into(),
            ExprKind::Literal(Literal::Text { length, .. }) => format!("text{length}"),
            ExprKind::Literal(Literal::Null) => "null".into(),
            ExprKind::This => "this".into(),
            ExprKind::Unary { op, value, postfix: false } => format!("({}{})", op.text(), self.expr(value)),
            ExprKind::Unary { op, value, .. } => format!("({}{})", self.expr(value), op.text()),
            ExprKind::Binary { op, left, right } => format!("({} {} {})", self.expr(left), op.text(), self.expr(right)),
            ExprKind::Assign { op, target, value } => {
                format!("({} {} {})", self.expr(target), op.text(), self.expr(value))
            }
            ExprKind::Conditional { test, yes, no } => {
                format!("({} ? {} : {})", self.expr(test), self.expr(yes), self.expr(no))
            }
            ExprKind::Call { callee, args } => format!("{}({})", self.expr(callee), self.exprs(args)),
            ExprKind::Index { base, args } => format!("{}[{}]", self.expr(base), self.exprs(args)),
            ExprKind::Member { base, path, arrow } => {
                format!("{}{}{}", self.expr(base), if arrow { "->" } else { "." }, self.path(path))
            }
            ExprKind::Construct { ty, args, braces } => {
                format!("new-{}{}({})", self.ty(ty), if braces { "{}" } else { "" }, self.exprs(args))
            }
            ExprKind::Cast { kind, ty, value } => format!("{kind:?}<{}>({})", self.ty(ty), self.expr(value)),
            ExprKind::Braces { items, .. } => format!("{{{}}}", self.exprs(items)),
            ExprKind::Designated { name, value } => format!(".{} = {}", self.symbol(name), self.expr(value)),
            ExprKind::MemberInit { path, args, .. } => format!("{}({})", self.path(path), self.exprs(args)),
            ExprKind::Lambda(function) => {
                let decl = self.0.decl(function);
                let live = if decl.live == Live::Always { "" } else { "generic " };
                let ty = decl.ty.map(|ty| self.ty(ty)).unwrap_or_default();
                let body = decl.body.map(|body| self.stmt(body)).unwrap_or_default();
                format!("{live}[{}]({}) -> {ty} {body}", self.exprs(decl.inits), self.decls(decl.params))
            }
            ExprKind::Capture { name, by_reference, value } => format!(
                "{}{}{}",
                if by_reference { "&" } else { "" },
                name.map(|name| self.symbol(name)).unwrap_or("=".into()),
                value.map(|value| format!(" = {}", self.expr(value))).unwrap_or_default()
            ),
            ExprKind::New { ty, args, size, .. } => format!(
                "new {}{}{}",
                self.ty(ty),
                size.map(|size| format!("[{}]", self.expr(size))).unwrap_or_default(),
                args.map(|args| format!("({})", self.exprs(args))).unwrap_or_default()
            ),
            ExprKind::Delete { value, array } => {
                format!("delete{} {}", if array { "[]" } else { "" }, self.expr(value))
            }
            ExprKind::SizeOf => "sizeof".into(),
            ExprKind::Requires { items, .. } => format!("requires({})", self.exprs(items)),
            ExprKind::Expand(value) => format!("{}...", self.expr(value)),
            ExprKind::Opaque => "?".into(),
        }
    }

    fn decls(&self, list: List) -> String {
        self.0.list::<DeclId>(list).map(|decl| self.decl(decl)).collect::<Vec<_>>().join(", ")
    }

    fn decl(&self, id: DeclId) -> String {
        let decl = self.0.decl(id);
        let init = match decl.init {
            Init::None => String::new(),
            Init::Value(value) => format!(" = {}", self.expr(value)),
            Init::Paren(args) => format!("({})", self.exprs(args)),
            Init::Braces(value) => self.expr(value),
        };
        format!("{} {}{init}", decl.ty.map(|ty| self.ty(ty)).unwrap_or_default(), self.symbol(decl.name))
    }

    fn some(&self, stmt: Option<StmtId>) -> String {
        stmt.map(|stmt| self.stmt(stmt)).unwrap_or_default()
    }

    fn maybe(&self, expr: Option<ExprId>) -> String {
        expr.map(|expr| self.expr(expr)).unwrap_or_default()
    }

    fn stmt(&self, stmt: StmtId) -> String {
        match self.0.stmt_kind(stmt) {
            StmtKind::Local(list) => format!("{};", self.decls(list)),
            StmtKind::Bindings { locals, value } => format!("[{}] = {};", self.decls(locals), self.expr(value)),
            StmtKind::Expr(value) => format!("{};", self.expr(value)),
            StmtKind::Return(value) => format!("return {};", self.maybe(value)),
            StmtKind::Block(list) => {
                format!("{{{}}}", self.0.list::<StmtId>(list).map(|one| self.stmt(one)).collect::<Vec<_>>().join(" "))
            }
            StmtKind::If { first, test, yes, no, .. } => {
                format!("if({}{}) {} else {}", self.some(first), self.maybe(test), self.stmt(yes), self.some(no))
            }
            StmtKind::While { first, test, body } => {
                format!("while({}{}) {}", self.some(first), self.maybe(test), self.stmt(body))
            }
            StmtKind::Do { body, test } => format!("do {} while {}", self.stmt(body), self.expr(test)),
            StmtKind::For { first, test, step, body } => {
                format!("for({}{}; {}) {}", self.some(first), self.maybe(test), self.maybe(step), self.stmt(body))
            }
            StmtKind::Each { locals, range, body, .. } => {
                format!("each({} : {}) {}", self.decls(locals), self.expr(range), self.stmt(body))
            }
            StmtKind::Switch { test, body, .. } => format!("switch({}) {}", self.maybe(test), self.stmt(body)),
            StmtKind::Case(value) => format!("case {}:", self.maybe(value)),
            StmtKind::Try { body, handlers } => {
                let handlers: Vec<_> = self.0.list::<StmtId>(handlers).map(|one| self.stmt(one)).collect();
                format!("try {} {}", self.stmt(body), handlers.join(" "))
            }
            StmtKind::Throw(value) => format!("throw {};", self.maybe(value)),
            StmtKind::Defer(body) => format!("defer {}", self.stmt(body)),
            StmtKind::Assert(test) => format!("assert {};", self.expr(test)),
            StmtKind::Quiet => ";".into(),
            StmtKind::Opaque => "?;".into(),
        }
    }
}

fn program(text: &str) -> Program {
    let ranges = literal_ranges(text).unwrap();
    let literals: Vec<_> = ranges.iter().map(|&(a, b)| (a as u32, b as u32)).collect();
    Program::new(Tokens::read(&mask_literals(text, &ranges), text, &literals))
}

fn read<T>(text: &str, run: impl FnOnce(&mut Parser) -> T, show: impl FnOnce(&Show, T) -> String) -> String {
    let (mut program, library) = (program(text), Library::load());
    let end = program.tokens.len();
    let mut parser = Parser::new(&mut program, &library, (0, end), Program::FILE);
    let result = run(&mut parser);
    let complete = parser.at == end;
    let shown = show(&Show(&program), result);
    if complete {
        shown
    } else {
        format!("{shown} ...")
    }
}

fn expr(text: &str) -> String {
    read(text, |parser| parser.expression(), |show, value| show.expr(value))
}

fn stmt(text: &str) -> String {
    let (mut program, library) = (program(text), Library::load());
    let end = program.tokens.len();
    let name = program.tokens.names.add("main");
    let decl = Decl { tokens: Some((0, end)), ..Decl::new(DeclKind::Function, name, 0, Program::FILE) };
    let main = program.declare(decl);
    bodies(&mut program, &library);
    let text = Show(&program).stmt(program.decl(main).body.unwrap());
    text[1..text.len() - 1].to_string()
}

fn declared(text: &str) -> String {
    read(
        text,
        |parser| {
            let plain = parser.plain_type()?;
            parser.declarator(plain)
        },
        |show, found| {
            let Some(found) = found else { return "none".into() };
            let params = found.params.map(|params| format!("({})", show.decls(params))).unwrap_or_default();
            format!("{} {}{params}", show.ty(found.ty), found.path.map(|path| show.path(path)).unwrap_or_default())
        },
    )
}

#[test]
fn operators_bind_as_in_the_language() {
    assert_eq!(expr("a + b * c - d"), "((a + (b * c)) - d)");
    assert_eq!(expr("a = b = c ? d : e, f"), "((a = (b = (c ? d : e))) , f)");
    assert_eq!(
        expr("a << b <=> c < d == e & f ^ g | h && i || j"),
        "(((((((((a << b) <=> c) < d) == e) & f) ^ g) | h) && i) || j)"
    );
    assert_eq!(expr("-s.*pm * 2"), "(((-s) .* pm) * int32)");
    assert_eq!(expr("a >> b >= c"), "((a >> b) >= c)");
    assert_eq!(expr("a >>= b"), "(a >>= b)");
    assert_eq!(expr("a and not b or c"), "((a && (!b)) || c)");
    assert_eq!(stmt("if (a and b) not c;"), "if((a && b)) (!c); else ");
    assert_eq!(expr("!*p++ && --q->x"), "((!(*(p++))) && (--q->x))");
    assert_eq!(expr("k ? x = 1, y = 2 : x"), "(k ? ((x = int32) , (y = int32)) : x)");
}

#[test]
fn calls_members_and_lists() {
    assert_eq!(expr("a.b->c(d, e[1, 2])(f)"), "a.b->c(d, e[int32, int32])(f)");
    assert_eq!(expr("f({1, 2}, {.x = 1, .y{2}}, xs...)"), "f({int32, int32}, {.x = int32, .y = {int32}}, xs...)");
    assert_eq!(expr("p->S::f(\"a\" \"bc\")"), "p->S::f(text3)");
    assert_eq!(expr("a.operator+(b)"), "a.operator+(b)");
    assert_eq!(expr("f(,b)"), "f(?, b)");
    assert_eq!(expr("S{.a = 1, 2}"), "new-S{}(.a = int32, int32)");
    assert_eq!(expr("f(a b, c)"), "f(?, c)");
}

#[test]
fn angles_or_comparison() {
    assert_eq!(expr("std::vector<std::vector<int32>>{1}"), "new-std::vector<std::vector<int32>>{}(int32)");
    assert_eq!(expr("f<int32, S*>(a)"), "f<int32, ptr(S)>(a)");
    assert_eq!(expr("a < b && c > d"), "((a < b) && (c > d))");
    assert_eq!(expr("x.get<const S&>()"), "x.get<Lvalue(const(S))>()");
    assert_eq!(expr("a.x < b.y || c > (d)"), "((a.x < b.y) || (c > d))");
    assert_eq!(expr("i < n"), "(i < n)");
    for (text, wanted) in [
        ("p->S<int32>::f(1) + a.S<int32*, 4>::x", "(p->S<int32>::f(int32) + a.S<ptr(int32), =int32>::x)"),
        ("f(a.x < b, c > ::d)", "f((a.x < b), (c > ::d))"),
        ("f(a.x < n, n > ::d)", "f((a.x < n), (n > ::d))"),
        ("f(a->x < 3, 'a' > ::d)", "f((a->x < int32), (char > ::d))"),
        ("f(a.x < sizeof(int32), true > ::d)", "f((a.x < sizeof), (bool > ::d))"),
        ("f(!a.S < 3, 4 > ::d, b)", "f((!?)..., b)"),
        ("f(b, g(a.S<4>::d(1)), c)", "f(b, g(?...), c)"),
        ("f(a.x<int32>::d, b)", "f(?..., b)"),
    ] {
        let text = stmt(&format!("struct S {{ }}; int32 a, b, c; const int32 n = 1; {text};"));
        assert!(text.ends_with(&format!(" {wanted};")), "{text}");
    }
    assert_eq!(expr("same<decltype(&S::a), bool(S::*)() const>"), "same<decltype((&S::a)), ?>");
    let text = stmt("int32 a, b, c, d; if (a < b && c > d && !a) c = d - 1;");
    assert!(text.ends_with("if((((a < b) && (c > d)) && (!a))) (c = (d - int32)); else "), "{text}");
    assert_eq!(expr("std::array<int32, 3>{}"), "new-std::array<int32, =int32>{}()");
}

#[test]
fn casts_and_types_in_expressions() {
    assert_eq!(expr("(int64)a + b"), "(Plain<int64>(a) + b)");
    assert_eq!(expr("(S*)p->q"), "Plain<ptr(S)>(p->q)");
    assert_eq!(expr("(a + b) * c"), "((a + b) * c)");
    assert_eq!(expr("(T)x"), "Plain<T>(x)");
    assert_eq!(expr("static_cast<const S*>(p)->m"), "Static<ptr(const(S))>(p)->m");
    assert_eq!(expr("int32(x) + float64{1}"), "(new-int32(x) + new-float64{}(int32))");
    assert_eq!(expr("(int32 (*)(int64))p"), "Plain<ptr(fn(int64) -> int32)>(p)");
    assert_eq!(expr("sizeof(int32) + sizeof x + alignof(S)"), "((sizeof + sizeof) + sizeof)");
    assert_eq!(expr("new S(1)"), "new S(int32)");
    assert_eq!(expr("new int32*[n][3]"), "new array(ptr(int32), int32)[n]");
    assert_eq!(expr("delete[] p"), "delete[] p");
}

#[test]
fn lambdas() {
    assert_eq!(expr("[](int32 a) { return a; }(1)"), "[]( int32 a) -> auto {return a;}(int32)".replace("( ", "("));
    assert_eq!(expr("[=, &x, y = z, this, *this]() mutable -> int64 { }"), "[=, &x, y = z, &this, this]() -> int64 {}");
    assert_eq!(expr("[&](const auto& v) { }"), "generic [&=](Lvalue(const(auto)) v) -> auto {}");
    assert_eq!(expr("[]<class T>(T a) { }"), "generic [](T a) -> auto {}");
    assert_eq!(expr("[n] { }"), "[n]() -> auto {}");
    assert_eq!(expr("(int32 x) => x * 2, () => { }"), "([](int32 x) -> auto {return (x * int32);} , []() -> auto {})");
    assert_eq!(
        stmt("int32 k; auto f = (int32 x) => x + k;"),
        "int32 k; auto f = [=](int32 x) -> auto {return (x + k);};"
    );
}

#[test]
fn declarators() {
    assert_eq!(declared("const std::vector<S>& rows"), "Lvalue(const(std::vector<S>)) rows");
    assert_eq!(declared("int32 (*cb[2])(int32, ...)"), "array(ptr(fn(int32, ...) -> int32), int32) cb");
    assert_eq!(declared("int64 (&r)[3]"), "Lvalue(array(int64, int32)) r");
    assert_eq!(declared("int32 a[2][N]"), "array(array(int32, N), int32) a");
    assert_eq!(declared("char* const p"), "const(ptr(char)) p");
    assert_eq!(
        declared("void S::set(int32 a, out S* b, const char* = 0)"),
        "void S::set(int32 a, ptr(S) b, ptr(const(char)) <none>)"
    );
    assert_eq!(declared("bool operator==(const S& o)"), "bool operator==(Lvalue(const(S)) o)");
    assert_eq!(declared("int64 S::* pm"), "? pm");
    assert_eq!(declared("int32 f(void)"), "int32 f()");
    assert_eq!(declared("S s(1)"), "S s ...");
}

#[test]
fn template_parameters() {
    let read = |text: &str| {
        read(
            text,
            |parser| parser.template_parameters(),
            |show, list| {
                let kinds = |id| format!("{:?} {}", show.0.decl(id).kind, show.decl(id));
                list.map_or("none".into(), |list| show.0.list(list).map(kinds).collect::<Vec<_>>().join(", "))
            },
        )
    };
    assert_eq!(
        read("<typename T, int32 N = 3, class U = std::vector<T>>"),
        "TypeParameter  T, ValueParameter int32 N, TypeParameter std::vector<T> U"
    );
    assert_eq!(read("<typename... Ts, template<class> class C>"), "TypeParameter  Ts, TypeParameter  C");
}

#[test]
fn statements() {
    assert_eq!(
        stmt("int32 a = 1, *b = &a, c[2] = {1, 2}; S s{1};"),
        "int32 a = int32, ptr(int32) b = (&a), array(int32, int32) c = {int32, int32}; S s{int32};"
    );
    assert_eq!(stmt("a.b = c; f(a); ++i; ;"), "(a.b = c); f(a); (++i); ;");
    assert_eq!(
        stmt("if (int32 v = f(); v > 0) return v; else if (a) { } else b();"),
        "if(int32 v = f();(v > int32)) return v; else if(a) {} else b();"
    );
    assert_eq!(
        stmt("while (S* p = next()) use(p);"),
        "while(ptr(S) p = next();) use(p); else ".trim_end_matches(" else ")
    );
    assert_eq!(stmt("for (int32 i = 0; i < n; ++i) a += i;"), "for(int32 i = int32;(i < n); (++i)) (a += i);");
    assert_eq!(stmt("for (;;) { break; }"), "for(; ) {;}");
    assert_eq!(stmt("for (const auto& [k, v] : m) { }"), "each(Lvalue(const(auto)) k, Lvalue(const(auto)) v : m) {}");
    assert_eq!(stmt("for (int64 k = 10; int64 x : a) { }"), "{int64 k = int32; each(int64 x : a) {}}");
    assert_eq!(stmt("auto [a, b] = f(); auto (x, y) = g();"), "[auto a, auto b] = f(); [auto x, auto y] = g();");
    assert_eq!(
        stmt("switch (x) { case 1: case E::b: f(); break; default: g(); }"),
        "switch(x) {case int32: case E::b: f(); ; case : g();}"
    );
    assert_eq!(stmt("switch (x) case 1: return 2;"), "switch(x) {case int32: return int32;}");
    assert_eq!(
        stmt("try { f(); } catch (const E& e) { } catch (...) { throw; }"),
        "try {f();} {Lvalue(const(E)) e; {}} {{throw ;}}"
    );
    assert_eq!(stmt("do { } while (a); defer { f(); } defer g();"), "do {} while a defer {f();} defer g();");
    assert_eq!(stmt("static_assert(a, \"b\"); goto x; x: return;"), "assert a; ; ; return ;");
    assert_eq!(stmt("std::map<int32, S> m; m[1] = S{};"), "std::map<int32, S> m; (m[int32] = new-S{}());");
    assert_eq!(stmt("return {1, 2};"), "return {int32, int32};");
    assert_eq!(stmt("int64 static n = 0;"), "int64 n = int32;");
    assert_eq!(stmt("int64(w); decltype(k)(v);"), "int64 w; decltype(k) v;");
    assert_eq!(stmt("int32 f(int32 a); S s(a, 1);"), "; S s(a, int32);");
}

#[test]
fn what_cannot_be_told_stays_open() {
    assert_eq!(stmt("a * b; f();"), "?; f();");
    assert_eq!(stmt("a b c; f();"), "?; f();");
    assert_eq!(expr("(a)(b)"), "?");
    assert_eq!(expr("(a) - b"), "?");
    let text = "[".repeat(5000);
    assert_eq!(expr(&text), "?");
    assert_eq!(expr("static_cast>(1)"), "?");
}

#[test]
fn constructors_and_initializers() {
    let (mut program, library) = (program("= f<a, b>(1), : a(x), B<T>{y} { return; }"), Library::load());
    let name = program.tokens.names.add("n");
    let end = program.tokens.len();
    let colon = (0..end).find(|&k| program.tokens.is(k, crate::model::words::Op::Colon)).unwrap();
    let field = Decl { tokens: Some((0, colon - 1)), ..Decl::new(DeclKind::Field, name, 0, Program::FILE) };
    let field = program.declare(field);
    let maker = Decl { tokens: Some((colon, end - 1)), ..Decl::new(DeclKind::Constructor, name, 0, Program::FILE) };
    let maker = program.declare(maker);
    bodies(&mut program, &library);
    let show = Show(&program);
    assert_eq!(show.decl(field), " n = f<a, b>(int32)");
    let maker = program.decl(maker);
    assert_eq!(
        (show.exprs(maker.inits), show.stmt(maker.body.unwrap())),
        ("a(x), B<T>(y)".into(), "{return ;}".into())
    );
}

#[test]
fn heads_of_functions() {
    let tail = |text: &str| {
        read(
            text,
            |parser| parser.tail(),
            |show, tail| {
                let flags =
                    [Flags::CONST, Flags::OVERRIDE, Flags::PURE, Flags::DELETED].map(|flag| tail.flags.has(flag));
                format!("{flags:?} {}", tail.result.map(|ty| show.ty(ty)).unwrap_or_default())
            },
        )
    };
    assert_eq!(tail("const noexcept(true) override -> S*"), "[true, true, false, false] ptr(S)");
    assert_eq!(tail("= 0"), "[false, false, true, false] ");
    assert_eq!(tail("&& = delete"), "[false, false, false, true] ");
}

#[test]
fn known_names_decide() {
    let body = |text: &str| {
        let (mut program, library) = (program(text), Library::load());
        crate::model::index::declare_file(&mut program, &library);
        bodies(&mut program, &library);
        let last = program.decls.iter().filter_map(|decl| decl.body).max().unwrap();
        let shown = Show(&program).stmt(last);
        shown
    };
    let file = "struct S { }; int32 a, b; int32 g(int32 k); void f() ";
    assert_eq!(body(&format!("{file}{{ S * p; a * b; }}")), "{ptr(S) p; (a * b);}");
    assert_eq!(
        body(&format!("{file}{{ (S)-a; (a) - b; (S)(a); (g)(a); }}")),
        "{Plain<S>((-a)); (a - b); Plain<S>(a); g(a);}"
    );
    assert_eq!(body(&format!("{file}{{ S s(a); S t(S); S(a, b); g(a); }}")), "{S s(a); ; new-S(a, b); g(a);}");
    assert_eq!(
        body(&format!("{file}{{ {{ int32 S = 1; S * a; }} S * a; }}")),
        "{{int32 S = int32; (S * a);} ptr(S) a;}"
    );
    assert_eq!(body(&format!("{file}{{ struct T {{ }}; T * a; using U = T; (U)b; }}")), "{; ptr(T) a; ; Plain<U>(b);}");
    assert_eq!(body(&format!("{file}{{ b = a < b; g(a < b, b > (a)); }}")), "{(b = (a < b)); g((a < b), (b > a));}");
}

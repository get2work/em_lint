use super::*;

const FREE: &str = "template<class Item> int32 cost(Item count) { return 0; }\n";
const CLASS: &str = concat!(
    "template<class Item> struct Price { static int64 total() { return 1; } };\n",
    "template<class Value> struct Price<Value*> { static int64 total() { 7; } };\n"
);

fn returns(mode: &[&str]) {
    let cli = Cli::new();
    let check = |program: &str, line: usize, name: &str| {
        let result = cli.lint(mode, program, error("return"));
        let item = &result["diagnostics"][0];
        assert_eq!(item["severity"], "error");
        assert_eq!(item["line"], line);
        assert_eq!(
            item["message"],
            format!("control reaches the end of `{name}` without a `return`, and it returns a value")
        );
    };
    for arguments in ["<int32>", "", "<>"] {
        for use_site in ["", "void run() { cost(true); }"] {
            let source =
                format!("{FREE}template < > int32 cost{arguments}(int32 n) {{ if (n > 2) return n; }}\n{use_site}");
            check(&source, 2, "cost<int32>");
            cli.lint(mode, &source.replace("return n;", "return n; else return 0;"), Expect::default());
        }
    }
    check("template<class T> int64 count() { return 2; }\ntemplate<> int64 count<bool>() {}", 2, "count<bool>");
    check("template<class T> T twice(T v) { return v; }\ntemplate<> int32 twice(int32 v) { v; }", 2, "twice<int32>");
}

fn bare(mode: &[&str]) {
    let cli = Cli::new();
    let source = format!("{FREE}template<> int32 cost<int64>(int64 n) {{\n return;\n}}");
    let result = cli.lint(mode, &source, error("return"));
    assert_eq!(result["diagnostics"][0]["line"], 3);
    assert_eq!(result["diagnostics"][0]["message"], "non-void function `cost<int64>` must return a value");
    cli.lint(mode, &source.replace("return;", "return 5;"), Expect::default());
}

fn selected(mode: &[&str]) {
    let cli = Cli::new();
    for (head, caller) in [
        (CLASS.to_string(), "void run() { Price<uint32*>::total(); }"),
        (CLASS.to_string(), "int64 main() { return Price<uint32*>::total(); }"),
        (CLASS.replace("static ", ""), "void run() { Price<uint32*> p; p.total(); }"),
        (CLASS.replace("static ", ""), "void run() { Price<uint32*> p; auto n = p.total(); }"),
    ] {
        let source = format!("{head}{caller}");
        let result = cli.lint(mode, &source, error("return"));
        let item = &result["diagnostics"][0];
        assert_eq!(item["line"], 2);
        assert_eq!(
            item["message"],
            "control reaches the end of `Price<uint32*>::total` without a `return`, and it returns a value"
        );
        cli.lint(mode, &source.replace("7;", "return 7;"), Expect::default());
        cli.lint(mode, &source.replace("uint32*", "uint32"), Expect::default());
    }
    let calls = "void run() { Price<int32*>::total(); Price<int32*>::total(); }";
    let empty = format!("{}{calls}", CLASS.replace("7;", ""));
    cli.lint(mode, &empty, error("return"));
    let bare = format!("{}{calls}", CLASS.replace("7;", "return;"));
    let result = cli.lint(mode, &bare, error("return"));
    assert_eq!(result["diagnostics"][0]["message"], "non-void function `Price<int32*>::total` must return a value");
    cli.lint(&[mode, &["--skip", "return"]].concat(), &bare, Expect::default());
    let strings = concat!(
        "template<class T> struct Label { static const char* text() { return \"value\"; } };\n",
        "template<> struct Label<std::string> { static const char* text() { return \"str\"; } };\n",
        "template<class U> struct Label<U*> { static const char* text() { \"pointer\"; } };\n",
        "void main() { println(Label<std::string>::text()); println(Label<float64*>::text()); }"
    );
    let result = cli.lint(mode, strings, error("return"));
    assert_eq!(result["diagnostics"][0]["line"], 3);
    cli.lint(mode, &strings.replace("float64*", "float64"), Expect::default());
}

#[test]
fn free_return_default() {
    returns(&[]);
}

#[test]
fn free_return_deep() {
    returns(&["--deep"]);
}

#[test]
fn bare_return_default() {
    bare(&[]);
}

#[test]
fn bare_return_deep() {
    bare(&["--deep"]);
}

#[test]
fn partial_return_default() {
    selected(&[]);
}

#[test]
fn partial_return_deep() {
    selected(&["--deep"]);
}

#[test]
fn same_line_return_sites() {
    let cli = Cli::new();
    for mode in MODES {
        let source = format!("{FREE}template<> int32 cost(int32 n) {{ 1; }} void other() {{ absent(); }}\n{MAIN}");
        let both = cli.diagnostics(mode, &source, 1);
        assert_eq!(both.len(), 2, "{mode:?} {both:?}");
        assert!(both.iter().all(|item| item["line"] == 2 && item["severity"] == "error"));
        assert!(both.iter().any(|item| item["rule"] == "return"));
        assert!(both.iter().any(|item| item["rule"] == "undeclared"));
        for args in [["--rules", "return"], ["--skip", "undeclared"], ["--allow", "absent"]] {
            cli.lint(&[mode, &args].concat(), &source, error("return"));
        }
        cli.lint(&[mode, &["--skip", "return"]].concat(), &source, error("undeclared"));
        cli.lint(&[mode, &["--rules", "undeclared"]].concat(), &source, error("undeclared"));
        cli.lint(&[mode, &["--allow", "cost"]].concat(), &source.replace("absent();", ""), error("return"));
        let other = source.replace("absent();", "int64 m = \"bad\";");
        let both = cli.diagnostics(mode, &other, 1);
        assert_eq!(both.len(), 2, "{mode:?} {both:?}");
        assert!(both.iter().any(|item| item["rule"] == "convert"));
        assert!(both.iter().any(|item| item["rule"] == "return"));
    }
}

#[test]
fn requires_exact_function() {
    let cli = Cli::new();
    for mode in MODES {
        let only = [mode, &["--rules", "return"]].concat();
        let body = "template<> int32 cost<int32>(int32 n) { 1; }";
        for source in [
            body.to_string(),
            format!("{FREE}{}", body.replace("int32 n", "bool n")),
            format!("{FREE}{}", body.replace("int32 cost", "int64 cost")),
            format!("{FREE}{}", body.replace("int32 n", "int32 n, bool b")),
            format!("{FREE}{}", body.replace("template<>", "")),
            format!("{FREE}template<> int32 cost<uint32>(uint32 value) {{ if (value >= 0) return 1; }}"),
            format!("{}{}", FREE.replace("int32 cost", "requires (sizeof(Item) == 8) int32 cost"), body),
            format!("{FREE}template<class T> int32 cost(T* n) {{ return 1; }}\n{body}"),
            "template<class T> int32 cost() { return 1; } template<> int32 cost() { 1; }".into(),
            "template<class T> int32 cost(T n) { return 1; } template<> void cost<bool>(bool n) { }".into(),
        ] {
            cli.lint(&only, &source, Expect::default());
        }
        assert!(cli.diagnostics(&only, &format!("{FREE}{body}"), 0).is_empty());
    }
}

#[test]
fn requires_selected_partial() {
    let cli = Cli::new();
    let run = "void run() { Price<int32*>::total(); }";
    for mode in MODES {
        let only = [mode, &["--rules", "return"]].concat();
        for source in [
            CLASS.to_string(),
            CLASS.replace("template<class Value> struct Price<Value*>", "template<> struct Price<int32*>"),
            format!("{}void run() {{ Price<int32*> p; }}", CLASS.replace("static ", "")),
            format!("{CLASS}void run() {{ Price<int64>::total(); }}"),
            format!("{CLASS}template<> struct Price<int32*> {{ static int64 total() {{ return 2; }} }}; {run}"),
            format!(
                "{CLASS}template<class U> struct Price<const U*> {{ static int64 total() {{ return 2; }} }}; {run}"
            ),
            format!(
                "{}{}",
                CLASS.replace("struct Price<Value*>", "requires (sizeof(Value) == 8) struct Price<Value*>"),
                run
            ),
            format!("{}{}", CLASS.replace("total() { 7;", "total() requires (sizeof(Value) > 8) { 7;"), run),
            format!("{}{}", CLASS.replace("total() { 7;", "total(int64 n) { 7;"), run),
            format!("{}{}", CLASS.replace("7;", "7; } static int64 total(int64 n) { return n;"), run),
            format!("{}{}", CLASS.replace("static ", ""), run),
            format!("{}{}", CLASS.replace("7;", "7; } static int64 tax() { return 2;"), run.replace("total", "tax")),
            format!("{CLASS}template<class U> {run}"),
            format!("{CLASS}template<> int64 Price<int32*>::total() {{ return 5; }} {run}"),
            format!("{CLASS}struct Other {{ static int64 total() {{ return 2; }} }}; void run() {{ Price<int32*> p; Other::total(); }}"),
            format!("{CLASS}void run() {{ auto b = sizeof(Price<int32*>::total()); }}"),
            format!("{CLASS}[[noreturn]] void leave() {{ throw 0; }} void run() {{ leave(); Price<int32*>::total(); }}"),
            format!("{CLASS}void run() {{ if constexpr (false) Price<int32*>::total(); }}"),
            format!("{CLASS}void run() {{ bool b = noexcept(Price<int32*>::total()); }}"),
            format!("{CLASS}void run() {{ auto f = []() {{ Price<int32*>::total(); }}; }}"),
        ] {
            cli.lint(&only, &source, Expect::default());
        }
        for prefix in [
            "return;",
            "{ return; }",
            "if constexpr (2 + 1 == 3) return;",
            "if (b) return; else return;",
            "while (true) {}",
        ] {
            let source = format!("{CLASS}void run(bool b) {{ {prefix} Price<int32*>::total(); }}");
            cli.lint(&only, &source, Expect::default());
        }
    }
}

#[test]
fn computed_exits() {
    let cli = Cli::new();
    for body in [
        "if constexpr (2 * 3 == 6) return 3;",
        "if constexpr (false) return; return 0;",
        "if (n) return 1; else throw 2;",
        "return 2; return;",
        "while (1 + 1 == 2) {}",
        "for (;;) { }",
        "throw 0;",
        "auto callback = []() { return; }; return 2;",
        "if (sizeof(int32) == 4) return 2;",
        "if (n > 0) return 2; if (n <= 0) return 1;",
        "if (n != n) throw 3; if (n == n) return 1;",
    ] {
        let source = format!("{FREE}template<> int32 cost<int32>(int32 n) {{ {body} }}");
        for mode in MODES {
            cli.lint(&[mode, &["--rules", "return"]].concat(), &source, Expect::default());
        }
    }
    cli.accepted(&[
        "template<class T> void notify(T v) {} template<> void notify<int32>(int32 v) { return; }",
        "template<class T> int64 unused(T n) { 1; }",
        "template<class T> struct Mode { static int32 code() { 5; } }; template<class T> struct Mode<T*> { static int32 code() { return 3; } }; int32 main() { return Mode<int32*>::code(); }",
    ]);
}

#[test]
fn partial_demand_after_flow() {
    let cli = Cli::new();
    let live = "void second() { Price<uint32*>::total(); Price<uint32*>::total(); }";
    for mode in MODES {
        for (stop, call) in [("void exit() {}", "exit();"), ("[[noreturn]] void halt() { throw 1; }", "halt();")] {
            let dead = format!("void first() {{ {call} Price<int32*>::total(); }}");
            let only = [mode, &["--rules", "return"]].concat();
            cli.lint(&only, &format!("{CLASS}{stop} {dead}"), Expect::default());
            for callers in [format!("{dead} {live}"), format!("{live} {dead}")] {
                let source = format!("{CLASS}{stop} {callers}");
                let result = cli.lint(&only, &source, error("return"));
                assert!(result["diagnostics"][0]["message"].as_str().unwrap().contains("Price<uint32*>::total"));
                if call == "halt();" {
                    cli.lint(mode, &source, error("return"));
                    cli.lint(&[mode, &["--skip", "return"]].concat(), &source, Expect::default());
                }
            }
        }
    }
}

#[test]
fn partial_demand_beside_override() {
    let cli = Cli::new();
    let header = format!("{CLASS}template<> int64 Price<int32*>::total() {{ return 5; }}");
    for mode in MODES {
        let only = [mode, &["--rules", "return"]].concat();
        let source = format!("{header} void main() {{ Price<int32*>::total(); Price<uint32*>::total(); }}");
        let result = cli.lint(&only, &source, error("return"));
        assert!(result["diagnostics"][0]["message"].as_str().unwrap().contains("Price<uint32*>::total"));
        cli.lint(&only, &source.replace("uint32", "int32"), Expect::default());
    }
}

#[test]
fn formation_late_head() {
    let cli = Cli::new();
    let primary = "template<class A, class B> struct Key {};";
    let partial = "template<class X> struct Key<X, typename Traits<X>::type> {};";
    let traits = "template<class Y> struct Traits { using type = Y; };";
    let ready = "template<class Y> concept Ready = true;";
    for (before, after) in [
        (format!("{primary} {partial}"), traits),
        ("template<class X> requires Ready<X> X fetch(X item) { return item; }".into(), ready),
        ("template<class X> concept Useful = Ready<X>;".into(), ready),
    ] {
        let bad = format!("{before}\n{after}");
        cli.check_pair(&bad, &format!("{after}\n{before}"), "order", 1);
        for mode in MODES {
            cli.diagnostics(mode, &bad, 0);
            cli.lint(&[mode, &["--skip", "order"]].concat(), &bad, Expect::default());
        }
    }
    cli.accepted(&[
        &format!("template<class Y> struct Traits; {primary} {partial} {traits}"),
        &format!("{primary} template<class X> struct Key<X, typename X::type> {{}}; {traits}"),
    ]);
}

#[test]
fn formation_missing_head() {
    let cli = Cli::new();
    let primary = "template<class A> struct Node {};";
    for (decl, name, replacement) in [
        ("template<class U> using Items = std::absent_box<U>;", "absent_box", "vector"),
        ("template<class U> struct Node<std::absent_box<U>> {};", "absent_box", "vector"),
        ("template<> struct Node<std::absent_type> {};", "absent_type", "string"),
        ("template<class U> using Items = absent_box<U>;", "absent_box", "Node"),
    ] {
        let bad = format!("{primary}\n{decl}");
        cli.check_pair(&bad, &bad.replace(name, replacement), "undeclared", 2);
        for mode in MODES {
            cli.diagnostics(mode, &bad, 0);
            cli.lint(&[mode, &["--allow", name]].concat(), &bad, Expect::default());
            for other in ["Node", "std", "Items"] {
                cli.lint(&[mode, &["--allow", other]].concat(), &bad, error("undeclared"));
            }
        }
    }
    cli.accepted(&[
        "template<class U> using Items = typename U::container;",
        "template<class U> using Items = External<U>;",
        "template<class U> using Items = _internal<U>;",
        "template<class U> using Items = std::less<U>;",
        "template<class U> struct Items { using Stored = std::absent_type; };",
        "namespace std { template<class T> struct Extra {}; } template<class U> using Items = std::Extra<U>;",
        "template<class T> struct Extra {}; template<class U> using Items = Extra<U>;",
    ]);
}

const PACK: &str = "template<class... Items> int32 count(Items values) { return 1; }";

#[test]
fn formation_parameter_pack() {
    let cli = Cli::new();
    for caller in ["void test() { count(3); }", "int64 main() { return (int64)count(3); }"] {
        let source = format!("{PACK}\n{caller}");
        cli.check_pair(&source, &source.replace("Items values", "Items... values"), "declaration", 1);
        for mode in MODES {
            cli.lint(mode, &source.replace("class...", "class"), Expect::default());
            cli.lint(&[mode, &["--allow", "Items"]].concat(), &source, error("declaration"));
            cli.lint(&[mode, &["--skip", "declaration"]].concat(), &source, Expect::default());
            let selected = cli.lint(&[mode, &["--rules", "declaration"]].concat(), &source, error("declaration"));
            assert_eq!(selected["findings"][0]["line"], 1);
            cli.diagnostics(mode, &source.replace("main", "test"), 0);
        }
    }
    cli.accepted(&[
        "template<class... Items> void collect(const Items&... values) {}",
        "template<class T, class... Rest> void collect(T first, Rest... tail) {}",
        "template<class... Items> void collect(std::tuple<Items...> values) {}",
    ]);
}

#[test]
fn dormant_parameter_pack() {
    let cli = Cli::new();
    for mode in MODES {
        for other in [
            "",
            "template<class T> void later(T item) { count(3); }",
            "void test() { bool possible = noexcept(count(3)); }",
            "void test() { if constexpr(false) { count(3); } }",
            "void test() { return; count(3); }",
            "void test() { { return; } count(3); }",
            "void test() { auto count = [](int32 n) { return n; }; count(3); }",
            "int32 count(int32 n) { return n; } void test() { count(3); }",
        ] {
            let source = format!("{PACK}\n{other}");
            cli.lint(mode, &source, Expect::default());
            cli.lint(&[mode, &["--rules", "declaration"]].concat(), &source, Expect::default());
        }
    }
}

#[test]
fn same_line_parameter_pack() {
    let cli = Cli::new();
    let other = "template<typename... Args> int64 score(Args value) { return 2; }";
    for mode in MODES {
        for (first, second) in [(PACK, other), (other, PACK)] {
            let source = format!("{first} {second} void main() {{ score(4); }}");
            let one = cli.lint(mode, &source, error("declaration"));
            assert!(one["findings"][0]["message"].as_str().unwrap().contains("`Args`"));
            let both = source.replace("score(4);", "count(3); score(4);");
            assert_eq!(cli.diagnostics(mode, &both, 1).len(), 2);
            cli.lint(mode, &source.replace("score(4);", ""), Expect::default());
        }
    }
}

const ENCODER: &str = concat!(
    "template<class T> struct Encoder;\n",
    "template<> struct Encoder<int64> { static int64 encode(int64 x) { return x; } };\n",
    "template<class E> struct Encoder<std::vector<E>> { static int64 encode(const std::vector<E>& v) { return 1; } };\n",
);

#[test]
fn formation_qualified_call() {
    let cli = Cli::new();
    for (alias, bad, good, name) in [
        ("", "Encoder<int64>::missing(2)", "Encoder<int64>::encode(2)", "missing"),
        ("using Code = Encoder<bool>;", "Code::encode(true)", "Encoder<int64>::encode(2)", "encode"),
    ] {
        let source = format!("{ENCODER}{alias} void write() {{ int64 code = {bad}; }}");
        cli.check_pair(&source, &source.replace(bad, good), "undeclared", 4);
        for mode in MODES {
            cli.lint(&[mode, &["--allow", name]].concat(), &source, Expect::default());
            cli.lint(&[mode, &["--allow", "Encoder"]].concat(), &source, error("undeclared"));
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), &source, Expect::default());
            cli.diagnostics(mode, &source, 0);
            for prefix in ["return;", "{ return; }", "if constexpr (false)"] {
                cli.diagnostics(mode, &entry(&source.replace("int64 code", &format!("{prefix} int64 code"))), 0);
            }
        }
    }
}

#[test]
fn formation_selected_head() {
    let cli = Cli::new();
    let wrapper = "template<class X> int64 save(const X& x) { return Encoder<X>::encode(x); }";
    let call = "int64 code = save(true);";
    let body = |code: &str| format!("{ENCODER}{wrapper}\nvoid write() {{ {code} }}");
    let bad = body(call);
    cli.check_pair(&bad, &body("int64 code = save((int64)1);"), "undeclared", 4);
    for mode in MODES {
        let issue = cli.lint(mode, &bad, error("undeclared"));
        assert!(issue["findings"][0]["message"].as_str().unwrap().contains("Encoder<bool>"));
        cli.lint(&[mode, &["--allow", "encode"]].concat(), &bad, Expect::default());
        cli.lint(&[mode, &["--allow", "save"]].concat(), &bad, error("undeclared"));
        cli.diagnostics(mode, &bad, 0);
        for quiet in [
            body(""),
            body("Encoder<bool>* ptr = nullptr;"),
            body("if constexpr (false) { save(true); }"),
            body("bool ok = noexcept(save(true));"),
            body("{ return; } save(true);"),
            body("auto fn = []() { save(true); };"),
            body("int64 code = save((int64)1); bool ok = noexcept(save(true));"),
            body("std::vector<bool> v; int64 code = save(v);"),
            bad.replace("void write", "int64 save(bool x) { return 1; } void write"),
            bad.replace("void write", "template<> int64 save<bool>(const bool& x) { return 1; } void write"),
            bad.replace("struct Encoder;", "struct Encoder { static int64 encode(T x) { return 1; } };"),
            bad.replace(
                wrapper,
                &format!(
                    "template<> struct Encoder<bool> {{ static int64 encode(bool b) {{ return 0; }} }}; {wrapper}"
                ),
            ),
        ] {
            cli.diagnostics(&[mode, &["--rules", "undeclared"]].concat(), &entry(&quiet), 0);
        }
    }
}

#[test]
fn same_line_formation_heads() {
    let cli = Cli::new();
    for mode in MODES {
        for (first, second) in
            [("Encoder<int64>::missing(2);", "unbound();"), ("unbound();", "Encoder<int64>::missing(2);")]
        {
            let text = format!("{ENCODER}void main() {{ {first} {second} }}");
            let both = cli.diagnostics(mode, &text, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            for name in ["unbound", "missing"] {
                let result = cli.lint(&[mode, &["--allow", name]].concat(), &text, error("undeclared"));
                assert!(!result["findings"][0]["message"].as_str().unwrap().contains(name));
            }
        }
    }
}

const ITEM: &str = "struct Item { int64 tag; void read() {} };\n";

fn implicit_member(operation: &str, use_site: &str) {
    let cli = Cli::new();
    let source = |body: &str| {
        format!("{ITEM}template<class T> struct View {{ {operation} }};\nvoid show() {{ View<Item> v; {body} }}")
    };
    let bad = source(use_site);
    let constant = operation.replace("() { T", "() const { T").replace("missing()", "read()");
    cli.check_pair(&bad, &bad.replace("missing()", "read()"), "member", 2);
    for mode in MODES {
        let args = [mode, &["--rules", "member"]].concat();
        let issue = cli.lint(&args, &bad, error("member"));
        assert_eq!(issue["findings"][0]["message"], "no method `missing` on type `Item`");
        cli.lint(&[mode, &["--skip", "member"]].concat(), &bad, Expect::default());
        cli.lint(&[mode, &["--allow", "missing"]].concat(), &bad, error("member"));
        for quiet in [
            source(""),
            source(&format!("if constexpr(false) {{ {use_site} }}")),
            source(&format!("return; {use_site}")),
            source(&format!("{{ return; }} {use_site}")),
            bad.replace("void show", "template<class U> void show"),
            bad.replace("View<Item> v;", "const View<Item> v;"),
            bad.replace(operation, &format!("{operation} {constant}")),
            bad.replace(
                "void show",
                &format!("template<> struct View<Item> {{ {} }}; void show", constant.replace("T x", "Item x")),
            ),
        ] {
            cli.diagnostics(&args, &entry(&quiet), 0);
        }
    }
}

#[test]
fn implicit_head_arrow() {
    implicit_member("Item* operator->() { T x; x.missing(); return nullptr; }", "v->tag;");
}

#[test]
fn implicit_head_condition() {
    implicit_member("explicit operator bool() { T x; x.missing(); return true; }", "if (v) {}");
}

#[test]
fn implicit_head_copy() {
    implicit_member("operator std::string() { T x; x.missing(); return \"text\"; }", "std::string text = v;");
}

#[test]
fn implicit_head_equality() {
    let cli = Cli::new();
    let op = "template<class T> bool operator==(T item, int32 key) { item.missing(); return true; }";
    let source = |body: &str| format!("{ITEM}{op}\nvoid show() {{ Item x; {body} }}");
    let bad = source("x == 2;");
    cli.check_pair(&bad, &bad.replace("missing()", "read()"), "member", 2);
    for mode in MODES {
        let only = [mode, &["--rules", "member"]].concat();
        for quiet in [
            source(""),
            source("2 == x;"),
            source("x != 2;"),
            source("x == (int64)2;"),
            bad.replace("void show", "namespace alt { bool operator==(Item a, int32 b) { return true; } } void show"),
            source("if constexpr(false) { x == 2; }"),
            source("bool quiet = noexcept(x == 2);"),
            source("{ return; } x == 2;"),
            bad.replace("void show", "bool operator==(Item item, int32 key) { return true; } void show"),
            bad.replace("void show", "template<class U> void show"),
        ] {
            cli.diagnostics(&only, &entry(&quiet), 0);
        }
        cli.lint(&only, &source("bool quiet = noexcept(x == 2); x == 2;"), error("member"));
    }
}

#[test]
fn formation_library_head() {
    let cli = Cli::new();
    for (bad, valid, name) in [
        ("std::is_const* test = nullptr;", "std::is_const<int64>* test = nullptr;", "is_const"),
        ("std::numeric_limits* p = nullptr;", "std::numeric_limits<int64>* p = nullptr;", "numeric_limits"),
        ("std::is_const(2);", "std::is_const<int64>::value;", "is_const"),
        ("std::numeric_limits(2);", "std::numeric_limits<int64>::digits;", "numeric_limits"),
        ("std::integral(2);", "bool valid = std::integral<int32>;", "integral"),
    ] {
        let source = |body: &str| format!("void show() {{\n{body}\n}}");
        cli.check_pair(&source(bad), &source(valid), "undeclared", 2);
        for mode in MODES {
            cli.lint(&[mode, &["--allow", name]].concat(), &source(bad), Expect::default());
            cli.lint(&[mode, &["--allow", "std"]].concat(), &source(bad), error("undeclared"));
            for prefix in ["return;", "{ return; }", "if constexpr(false)"] {
                cli.diagnostics(mode, &entry(&source(&format!("{prefix} {bad}"))), 0);
            }
        }
    }
    cli.accepted(&[
        "namespace std { void is_const(int32 x) {} } void show() { std::is_const(2); }",
        "void show() { std::string* p = nullptr; std::abs(-1); }",
    ]);
}

#[test]
fn formation_omitted_limits() {
    let cli = Cli::new();
    for method in ["max", "infinity"] {
        let head = format!("void fill(float64 x = std::numeric_limits<float64>::{method}()) {{}}");
        let source = |body: &str| format!("{head}\nvoid run() {{ {body} }}");
        cli.check_pair(&source("fill();"), &source("fill(2.0);"), "undeclared", 1);
        for mode in MODES {
            cli.lint(&[mode, &["--allow", method]].concat(), &source("fill();"), Expect::default());
            cli.lint(&[mode, &["--allow", "fill"]].concat(), &source("fill();"), error("undeclared"));
            for quiet in ["", "return; fill();", "if constexpr(false) fill();", "bool b = noexcept(fill());"] {
                cli.diagnostics(mode, &entry(&source(quiet)), 0);
            }
        }
    }
    cli.accepted(&["void fill(int64 n = std::numeric_limits<int64>::max()) {} void run() { fill(); }"]);
}

#[test]
fn formation_query_result_type() {
    let cli = Cli::new();
    let head = "template<class T> T echo_value(T x) { return x; }";
    for query in ["int64 total = sizeof", "auto& meta = typeid"] {
        let local = format!("{query}(1 + echo_value<lost_type>(2));");
        let source = |stmt: &str| format!("{head}\nvoid run() {{ {stmt} }}");
        let bad = source(&local);
        cli.check_pair(&bad, &bad.replace("lost_type", "int32"), "undeclared", 2);
        for mode in MODES {
            cli.lint(&[mode, &["--allow", "lost_type"]].concat(), &bad, Expect::default());
            cli.lint(&[mode, &["--allow", "echo_value"]].concat(), &bad, error("undeclared"));
            for quiet in [
                source(&format!("return; {local}")),
                source(&format!("if constexpr(false) {{ {local} }}")),
                bad.replace("T echo_value", "int32 echo_value"),
                bad.replace("void run", "int32 echo_value(int32 x) { return x; } void run"),
                format!("using lost_type = int64; {bad}"),
            ] {
                cli.diagnostics(&[mode, &["--rules", "undeclared"]].concat(), &entry(&quiet), 0);
            }
        }
    }
}

fn operator_override(head: &str, replacement: &str, result: &str, use_site: &str) {
    let cli = Cli::new();
    let primary = format!("template<class T> struct View {{ {head} {{ T x; x.missing(); return {result}; }} }};\n");
    let special = format!("template<> {replacement} {{ return {result}; }}\n");
    let caller = format!("void main() {{ View<Item> v; {use_site} }}");
    let source = format!("{ITEM}{primary}{special}{caller}");
    cli.accepted(&[
        &source,
        &format!("{ITEM}{primary}{special}using Row = View<Item>; {}", caller.replace("View<Item>", "Row")),
        &format!("{ITEM}{primary}using Row = Item; {}{caller}", special.replace("<Item>", "<Row>")),
        &format!("{ITEM}{primary}using Row = View<Item>; {}{caller}", special.replace("View<Item>", "Row")),
        &format!("{ITEM}{primary}template<class U> using Row = View<U>; {}{caller}", special.replace("View", "Row")),
    ]);
    let other = caller.replace("main", "show").replace("<Item>", "<Other>");
    let prefix = format!("{ITEM}struct Other {{}}; {primary}{special}");
    let panel = primary.replace("View", "Panel");
    let direct = source
        .replace("struct View {", "struct View { void read() { T x; x.direct(); }")
        .replace(" v;", " v; v.read();");
    cli.rejected(
        "member",
        &[
            (&format!("{prefix}{other} {caller}"), 2, "no method `missing` on type `Other`"),
            (&format!("{prefix}{caller} {other}"), 2, "no method `missing` on type `Other`"),
            (&format!("{prefix}{panel}{}", caller.replace("View", "Panel")), 4, "no method `missing` on type `Item`"),
            (&direct, 2, "no method `direct` on type `Item`"),
        ],
    );
}

#[test]
fn operator_override_conversion() {
    operator_override("explicit operator bool()", "View<Item>::operator bool()", "true", "if (v) {}");
}

#[test]
fn operator_override_string() {
    operator_override("operator std::string()", "View<Item>::operator std::string()", "\"text\"", "std::string s = v;");
}

#[test]
fn operator_override_arrow() {
    operator_override("Item* operator->()", "Item* View<Item>::operator->()", "nullptr", "v->tag;");
}

#[test]
fn operator_instance_reach() {
    let cli = Cli::new();
    let halt = "[[noreturn]] void halt() { throw 1; }";
    let nested = "template<class T> void visit(T x) { x.nested(); }";
    for (head, value, use_site) in [
        ("bool operator==(T x, int32 key)", "true", "Item v; v == 2;"),
        ("explicit operator bool()", "true", "View<Item> v; if (v) {}"),
        ("operator std::string()", "\"ok\"", "View<Item> v; std::string s = v;"),
        ("Item* operator->()", "nullptr", "View<Item> v; v->tag;"),
    ] {
        let source = |prefix: &str| {
            let body = format!("{prefix} x.missing(); return {value};");
            let op = if head.starts_with("bool ") {
                format!("{head} {{ {body} }}")
            } else {
                format!("struct View {{ {head} {{ T x; {body} }} }};")
            };
            format!("{ITEM}{halt} {nested}\ntemplate<class T> {op}\nvoid main() {{ {use_site} }}")
        };
        let exit = format!("return {value};");
        let block = format!("{{ {exit} }}");
        cli.accepted(&[
            &source(&block),
            &source(&exit),
            &source("halt();"),
            &source(&format!("if constexpr (true) {block}")),
            &source(&format!("{block} visit(x);")),
        ]);
        cli.check_pair(&source(&format!("if (false) {block}")), &source(&format!("if (true) {block}")), "member", 3);
        let live = source(&format!("x.first(); {block}"));
        cli.rejected("member", &[(&live, 3, "no method `first` on type `Item`")]);
        for mode in MODES {
            cli.lint(&[mode, &["--skip", "member"]].concat(), &live, Expect::default());
        }
    }
}

#[test]
fn operator_override_peers() {
    let cli = Cli::new();
    let head = "template<class T> struct View { explicit operator bool() { T x; x.missing(); return true; } };";
    let special = "template<> View<Item>::operator bool() { return true; }";
    let source = |body: &str| {
        format!("{ITEM}struct Other {{}}; {head}\n{special}\nvoid main() {{ View<Item> a; View<Other> b; {body} }}")
    };
    for calls in ["if (a) {} if (b) {}", "if (b) {} if (a) {}"] {
        cli.rejected("member", &[(&source(calls), 2, "no method `missing` on type `Other`")]);
    }
    cli.accepted(&[
        &source("if (a) {} return; if (b) {}"),
        &source("if (a) {} if constexpr (false) { if (b) {} }"),
        &source("if (a) {} { return; } if (b) {}"),
    ]);
}

#[test]
fn operator_override_arrow_overload() {
    let cli = Cli::new();
    let one = "Item* operator->() { T x; x.missing(); return nullptr; }";
    let two = "Item* operator->() const { T x; x.live(); return nullptr; }";
    let head = format!("{ITEM}template<class T> struct View {{ {one}\n{two} }};\n");
    let special = "template<> Item* View<Item>::operator->() { return nullptr; }";
    let source = |body: &str| format!("{head}{special}\nvoid main() {{ View<Item> a; const View<Item> b; {body} }}");
    for calls in ["a.operator->(); b.operator->();", "b.operator->(); a.operator->();"] {
        cli.rejected("member", &[(&source(calls), 3, "no method `live` on type `Item`")]);
    }
    cli.accepted(&[&source("a.operator->();"), &source("")]);
}

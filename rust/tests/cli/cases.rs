use super::*;

#[test]
fn base_diagnostics() {
    let cli = Cli::new();
    for (label, source, expected) in [
        ("1-cast-product", "void f(int32 n,int32 m){ int32 x=(int32)\n n * m; }", None),
        ("1-cast-equality", "void f(int32 n,int32 m){ bool x=(int32)\n n == 1; }", None),
        ("3-nested-switch", "void f(int32 n){switch(n){case 1: switch(n) case 1: break; break;}}", None),
        ("4-no-call", "void fn(int32 n){} struct S{\n void fn(){}\n}; namespace N{void fn(){}}", None),
        (
            "5-member",
            "void f(int32 n,std::vector<int32>& v){\n int32 x=(n)\n v.push_back(x); }",
            Some(("stmt", 3, "expected ; got identifier")),
        ),
        (
            "5-call",
            "void f(int32 n){\n int32 x=(n * n)\n println(\"x\"); }",
            Some(("stmt", 3, "expected ; got identifier")),
        ),
        ("5-shift", "void f(int32 n){\n int32 x=(n)\n n <<= 1; }", Some(("stmt", 3, "expected ; got identifier"))),
        (
            "6-call-type",
            "struct S{void f(int32 n){}}; void f(int32 x){} void g(){f(\"a\");}",
            Some(("call-type", 1, "f() parameter 'x': no conversion from `std::string` to `int32`")),
        ),
        (
            "7-member",
            "struct A{void f(int32 n){}}; struct B : A {}; void g(B b){b.n();}",
            Some(("member", 1, "no method `n()` on type `B`")),
        ),
        (
            "2-method-case",
            concat!(
                "struct S{void f(int32 n){}}; struct T{void f(){}}; void g(S s, int32 ",
                "n){switch(n){case true ? 1 : 2: T s; s.f();}}"
            ),
            None,
        ),
        (
            "2-field-case",
            concat!(
                "struct S{int32 x;}; struct T{void x(){}}; void g(S s, int32 ",
                "n){switch(n){case true ? 1 : 2: T s; s.x();}}"
            ),
            None,
        ),
        (
            "2-auto-case",
            concat!(
                "struct T{void size(int32 n){}}; void g(int32 n){auto ",
                "s=std::vector<int32>(); switch(n){case true ? 1 : 2: T s; s.size(1);}}"
            ),
            None,
        ),
        (
            "2-method-goto",
            concat!(
                "struct S{void f(int32 n){}}; struct T{void f(){}}; void g(S s, int32 ",
                "n){{label: T s; s.f();}}"
            ),
            None,
        ),
        ("2-field-goto", "struct S{int32 x;}; struct T{void x(){}}; void g(S s, int32 n){{label: T s; s.x();}}", None),
        (
            "2-auto-goto",
            concat!(
                "struct T{void size(int32 n){}}; void g(int32 n){auto ",
                "s=std::vector<int32>(); {label: T s; s.size(1);}}"
            ),
            None,
        ),
    ] {
        for mode in MODES {
            let report = cli.lint(mode, source, expected.map_or_else(Expect::default, |(rule, _, _)| error(rule)));
            if let Some((_, line, message)) = expected {
                let found = &report["findings"][0];
                assert_eq!(found["line"], line, "{label}");
                assert_eq!(found["message"], message, "{label}");
            }
        }
    }
}

#[test]
fn base_shapes() {
    let cli = Cli::new();
    let headers = [
        "void f(int32 n);",
        "struct S;",
        "using Count = int32;",
        "namespace util {\n  int32 clamp(int32 v);\n  struct P;\n}",
    ];
    for mode in MODES {
        for (label, source, expected) in [
            ("2-casts", "void f(float64 v){ int32 x=(int32)(float32)\n v; }", None),
            ("2-decltype", "void f(int32 n){ int32 x=(decltype(n))\n n; }", None),
            ("2-new", "struct T{}; void f(){auto t=new (std::nothrow)\n T;}", None),
            ("2-and", "void f(){auto x=true\n and false;}", None),
            ("3-override", "struct S{int32 n;} override{1};", None),
            ("3-defer", "struct S{} defer;", None),
            ("4-external", "struct S{void f(int32 x);}; void S::f(int32 x=0){} void g(S s){s.f();}", None),
            ("4-comma", "struct S{void f(int32 x),f();}; void S::f(int32 x){} void S::f(){} void g(S s){s.f();}", None),
            ("5-namespace", "void f(void){} namespace n{void f(int32 x){} void g(){f(1);}}", None),
            ("5-method", "void f(void){} struct S{void f(int32 x){} void g(){f(1);}};", None),
            ("5-lambda", "void f(void){} namespace n{auto f=[](int32 x){}; void g(){f(1);}}", None),
            ("6-api", "class R {public: void register_routine(){} void run(){register_routine();}};", None),
            ("7-delegate", "delegate void string(); struct S{string cb;}; void g(S s){s.cb();}", None),
            ("7-struct", "struct string{void operator()(){}}; struct S{string cb;}; void g(S s){s.cb();}", None),
            (
                "8-shadow",
                concat!(
                    "struct S{void f(int32 n){}}; struct T{void f(){} operator bool(){return ",
                    "true;}}; T t; void g(bool S){ S && t; t.f(); }"
                ),
                None,
            ),
            (
                "9-discard",
                concat!(
                    "void g(auto x){if constexpr(false){switch(x){case 1:break;case 1:break;}}} ",
                    "void h(){g(1);}"
                ),
                None,
            ),
            ("10-dot", "struct S{int32 x,y;}; void f(){ S s={\n.x=1\n.y=2\n}; }", Some(("stmt", 3))),
            ("11-local", "struct A{void f(){}}; struct B:A{}; void g(){struct B{}; B b; b.f();}", Some(("member", 1))),
            ("11-alias", "struct A{using tag=int32;}; struct B:A{}; void g(){B b; b.tag=1;}", Some(("member", 1))),
            ("12-access", "struct S{public: void go(){}};\nvoid g(){go();}", Some(("undeclared", 2))),
            ("13-class-base", "class A{void f(){}}; struct B:A{}; void g(B b){b.f();}", Some(("access", 1))),
            ("13-class-derived", "struct A{void f(){}}; class B:A{}; void g(B b){b.f();}", Some(("access", 1))),
            ("14-extern-namespace", "namespace N{extern void go();}\nvoid g(){go();}", Some(("undeclared", 2))),
            ("14-extern-local", "void h(){extern void go();}\nvoid g(){go();}", Some(("undeclared", 2))),
            ("15-wide", "void f(){std::wstring x=L\"a\"\n L\"b\";}", None),
            ("15-wide-char", "void f(){auto c=L'a';}", None),
            ("15-utf32", "void f(){auto s=U\"a\";}", Some(("stmt", 1))),
            ("15-wide-raw", "void f(){std::wstring s=LR\"(a)\";}", None),
            ("15-prefix-name", "void f(){int32 y=LVAL;}", Some(("undeclared", 1))),
            ("15-utf32-stmt", "void f(){\n    std::string a = \"x\"\n    U\"y\";\n}", Some(("stmt", 3))),
            ("15-utf8-stmt", "void f(){ std::string a = \"x\"\n    u8\"y\"; }", Some(("stmt", 2))),
        ] {
            let found = cli.diagnostics(mode, &entry(source), i32::from(expected.is_some()));
            assert_eq!(found.len(), usize::from(expected.is_some()), "{label}: {found:?}");
            if let Some((rule, line)) = expected {
                assert_eq!(found[0]["rule"], rule, "{label}");
                assert_eq!(found[0]["line"], line, "{label}");
                assert_eq!(found[0]["severity"], "error", "{label}");
            }
        }
        cli.write("main.em", &"#include \"part.em\"\n".repeat(2));
        for header in headers {
            cli.write("part.em", &format!("{header}\n"));
            cli.main_file(mode, Expect::default());
        }
    }
    for file in ["a.em", "b.em"] {
        cli.write(file, "#include \"part.em\"\n");
    }
    cli.write("main.em", "#include \"a.em\"\n#include \"b.em\"\n");
    for mode in MODES {
        let output = cli.cli(&[&["--json"][..], mode, &["main.em"]].concat(), "", 0);
        assert_eq!(output.json()["findings"], json!([]));
    }
}

#[test]
fn statement_and_literal_lookalikes() {
    let cli = Cli::new();
    cli.check_pair(
        concat!(
            "void demo() {\n    int32 n = 42\n    println(std::format(\"{}\", n));\n",
            "    println(\"café: missing(,) { ]\"); // missing(,);\n}\n"
        ),
        concat!(
            "void demo() {\n    int32 n = 42;\n    println(std::format(\"{}\", n));\n",
            "    println(\"café: missing(,) { ]\"); // missing(,);\n}\n"
        ),
        "stmt",
        3,
    );
}

#[test]
fn statement_after_opening_brace() {
    let cli = Cli::new();
    cli.check_pair(
        "void f(){ int32 n = 1\n println(std::format(\"{}\", n)); }",
        "void f(){ int32 n = 1;\n println(std::format(\"{}\", n)); }",
        "stmt",
        2,
    );
    cli.accepted(&[concat!(
        "#define PLUS_TWO + 2\nvoid f(){ int32 n = 1\n + 2;\n auto s = std::string(\"a\")\n",
        " .append(\"b\");\n println(\n     std::format(\"{}\", n));\n",
        " int32 values[] = { 1,\n     2 };\n int32 x = true\n     ? 1\n     : 2;\n",
        " int32 y = 1\n     PLUS_TWO;\n}\n"
    )]);
}

#[test]
fn statement_wrapped_operands() {
    let cli = Cli::new();
    cli.accepted(&["void f(int32 n){ int32 x = (int32)\n n; }", "void f(int32 n){ int32 x = sizeof\n n; }"]);
}

#[test]
fn statement_after_parentheses() {
    let cli = Cli::new();
    cli.check_pair(
        "void g(int32 n){\n int32 x=(n)\n int32 y=2;\n}",
        "void g(int32 n){\n int32 x=(n);\n int32 y=2;\n}",
        "stmt",
        3,
    );
    cli.check_pair(
        "void g(int32 n){\n int32 x=static_cast<int32>(n)\n int32 y=2;\n}",
        "void g(int32 n){\n int32 x=static_cast<int32>(n);\n int32 y=2;\n}",
        "stmt",
        3,
    );
    cli.check_pair(
        "void g(int32 n){\n int32 x=(n)\n return;\n}",
        "void g(int32 n){\n int32 x=(n);\n return;\n}",
        "stmt",
        3,
    );
    cli.check_pair(
        "void g(int32 n){\n int32 x=(n)\n n = 3;\n}",
        "void g(int32 n){\n int32 x=(n);\n n = 3;\n}",
        "stmt",
        3,
    );
    cli.check_pair(
        "void g(int32 n){\n int32 x=(n)\n g(1);\n}",
        "void g(int32 n){\n int32 x=(n);\n g(1);\n}",
        "stmt",
        3,
    );
    cli.check_pair("void g(int32 n){\n int32 x=(n)\n n++;\n}", "void g(int32 n){\n int32 x=(n);\n n++;\n}", "stmt", 3);
    cli.check_pair(
        "void g(int32 n){\n int32 x=(n)\n int32 y\n = 2;\n}",
        "void g(int32 n){\n int32 x=(n);\n int32 y\n = 2;\n}",
        "stmt",
        3,
    );
    cli.accepted(&["void g(){\n int32 x = (int32)\n true;\n}"]);
}

#[test]
fn statement_before_literal() {
    let cli = Cli::new();
    cli.check_pair("void f(int32 n){\n int32 x=(n)\n true; }", "void f(int32 n){\n int32 x=(n);\n true; }", "stmt", 3);
}

#[test]
fn statement_before_string_literal() {
    let cli = Cli::new();
    for (literal, got) in [("'y'", "char"), ("\"y\"", "string"), ("L\"y\"", "wstring")] {
        for end in ["1", "n", "g(n)"] {
            let source =
                format!("int32 g(int32 n){{ return n; }}\nvoid f(int32 n){{\n    int32 a = {end}\n    {literal};\n}}");
            cli.check_pair(&source, &source.replace(&format!("{end}\n"), &format!("{end};\n")), "stmt", 4);
            let report = cli.lint(&[], &source, error("stmt"));
            assert_eq!(report["findings"][0]["message"], format!("expected ; got {got}"));
        }
    }
    cli.accepted(&[
        "void f(){\n    std::string a = \"x\"\n    \"y\";\n}",
        "void f(){\n    std::wstring a = L\"x\"\n    L\"y\";\n}",
        "void f(){\n    std::string a = R\"(x\n\"y\")\";\n}",
        "void f(){\n    int32 a = (int32)\n    'y';\n}",
    ]);
    cli.write(
        "main.em",
        concat!(
            "std::vector<std::string> a = {\n#include \"rows.em\"\n};\n",
            "std::vector<std::string> b = {\n#include \"rows.em\"\n};\n"
        ),
    );
    cli.write("rows.em", "\"alpha\", std::to_string(2)\n");
    for mode in MODES {
        cli.main_file(mode, Expect::default());
    }
}

#[test]
fn statement_member_chain() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [concat!("struct S{ S(){ } S(int32 v){ } S& a(){return *this;}};\nS n(){ return S(); }\n", "void f(){\n"), rest]
            .concat()
    };
    cli.accepted(&[
        concat!("struct S{S& a(){return *this;}};\nvoid f(S s){\n    s.a()\n        .a()\n", "        .a();\n}"),
        concat!(
            "struct S{S& a(){return *this;}};\nS n(){ S s; return s; }\nvoid f(){\n",
            "    S s = n()\n    .a();\n}"
        ),
        "struct S{S& a(){return *this;}};\nvoid f(std::vector<S> v){\n    v[0]\n      .a();\n}",
    ]);
    cli.check_pair(&program("    S t\n    .a();\n}"), &program("    S t;\n    t.a();\n}"), "stmt", 5);
    cli.check_pair(&program("    S t(1)\n    .a();\n}"), &program("    S t(1);\n    t.a();\n}"), "stmt", 5);
    cli.check_pair(&program("    S t[2]\n    .a();\n}"), &program("    S t[2];\n    t[0].a();\n}"), "stmt", 5);
    cli.check_pair(
        &program("    S t1 = n(), t2(1)\n    .a();\n}"),
        &program("    S t1 = n(), t2(1);\n    t2.a();\n}"),
        "stmt",
        5,
    );
    cli.check_pair("void f(){\n    int32 k(1)\n    .a();\n}", "void f(){\n    int32 k(1);\n    k++;\n}", "stmt", 3);
    cli.check_pair(
        "struct S{int32 x,y;}; void f(){ S s={\n.x=1\n.y=2\n}; }",
        "struct S{int32 x,y;}; void f(){ S s={\n.x=1,\n.y=2\n}; }",
        "stmt",
        3,
    );
    let report = cli.lint(&[], "struct S{int32 x,y;}; void f(){ S s={\n.x=1\n.y=2\n}; }", error("stmt"));
    assert_eq!(report["findings"][0]["message"], "expected , got .");
}

#[test]
fn type_definition_continuations() {
    let cli = Cli::new();
    cli.check_pair("struct S { int32 x; } [[maybe_unused]] s;", "struct S { int32 x; } s;", "stmt", 1);
    cli.accepted(&[
        "struct S { int32 x; } const s = {1};",
        "struct S { int32 x; } volatile s;",
        "struct S { int32 x; } (*p);",
        "struct S { int32 x; } *p;",
        "struct S { int32 x; } s;",
        "struct S { int32 x; } s, &r = s;",
    ]);
}

#[test]
fn type_definition_before_declaration() {
    let cli = Cli::new();
    cli.check_pair("struct S{}\nconst int32 k=1;", "struct S{};\nconst int32 k=1;", "stmt", 1);
    cli.check_pair("struct S{}\nstd::vector<int32> v;", "struct S{};\nstd::vector<int32> v;", "stmt", 1);
}

#[test]
fn type_definition_nested_scope() {
    let cli = Cli::new();
    cli.check_pair("namespace N { struct S { int32 x; } }", "namespace N { struct S { int32 x; }; }", "stmt", 1);
    cli.check_pair("void f() { struct S { int32 x; } }", "void f() { struct S { int32 x; }; }", "stmt", 1);
}

#[test]
fn type_definition_semicolon() {
    let cli = Cli::new();
    cli.check_pair("struct S {\n    int32 a;\n}", "struct S {\n    int32 a;\n};", "stmt", 3);
    cli.check_pair("struct S {\n    int32 a;\n}\nvoid f() {}", "struct S {\n    int32 a;\n};\nvoid f() {}", "stmt", 3);
    cli.check_pair("struct S {\n    int32 a;\n} int32 b;", "struct S {\n    int32 a;\n}; int32 b;", "stmt", 3);
    cli.check_pair("class C {\n    int32 a;\n}", "class C {\n    int32 a;\n};", "stmt", 3);
    cli.check_pair("class C {\n    int32 a;\n}\nvoid f() {}", "class C {\n    int32 a;\n};\nvoid f() {}", "stmt", 3);
    cli.check_pair("class C {\n    int32 a;\n} int32 b;", "class C {\n    int32 a;\n}; int32 b;", "stmt", 3);
    cli.accepted(&[
        "struct S { int32 a; } instance; void f() {}",
        "struct S { int32 a; }\n#line 2 \"test.em\"\n; void f(){}",
    ]);
}

#[test]
fn duplicate_switch_labels() {
    let cli = Cli::new();
    cli.check_pair(
        "void f(int32 n){ const int32 key=2; switch(n){ case 1: break;\ncase 1: break; } }",
        "void f(int32 n){ const int32 key=2; switch(n){ case 3: break;\ncase 1: break; } }",
        "switch",
        2,
    );
    cli.check_pair(
        "void f(int32 n){ const int32 key=2; switch(n){ default: break;\ndefault: break; } }",
        "void f(int32 n){ const int32 key=2; switch(n){ case 3: break;\ndefault: break; } }",
        "switch",
        2,
    );
    cli.check_pair(
        "void f(int32 n){ const int32 key=2; switch(n){ case 'a': break;\ncase 'a': break; } }",
        "void f(int32 n){ const int32 key=2; switch(n){ case 3: break;\ncase 'a': break; } }",
        "switch",
        2,
    );
    cli.check_pair(
        "void f(int32 n){ const int32 key=2; switch(n){ case key: break;\ncase key: break; } }",
        "void f(int32 n){ const int32 key=2; switch(n){ case 3: break;\ncase key: break; } }",
        "switch",
        2,
    );
    cli.accepted(&[concat!(
        "void f(int32 n){ switch(n){\n",
        "    case 1: switch(n){ case 1: break; default: break; } break;\n",
        "    case 'a': case 'b': break;\n    default: break;\n} }\n"
    )]);
}

#[test]
fn switch_labels_in_blocks() {
    let cli = Cli::new();
    cli.check_pair(
        "void f(int32 n){switch(n){case 1:break;\n{case 1:break;} } }",
        "void f(int32 n){switch(n){case 2:break;\n{case 1:break;} } }",
        "switch",
        2,
    );
    cli.check_pair(
        "void f(int32 n){switch(n){default:break;\n{default:break;} } }",
        "void f(int32 n){switch(n){case 2:break;\n{default:break;} } }",
        "switch",
        2,
    );
}

#[test]
fn switch_unrelated_constant() {
    let cli = Cli::new();
    cli.check_pair(
        "void f(int32 n){const int32 k=1;switch(n){case k:{const int32 x=2;break;}case k:break;}}",
        "void f(int32 n){const int32 k=1;switch(n){case 3:{const int32 x=2;break;}case k:break;}}",
        "switch",
        1,
    );
    cli.check_pair(
        "void f(int32 n){const int32 k=1;switch(n){case k:{const int32 x=k;break;}case k:break;}}",
        "void f(int32 n){const int32 k=1;switch(n){case 3:{const int32 x=k;break;}case k:break;}}",
        "switch",
        1,
    );
}

#[test]
fn empty_pack_but_required_fixed_parameter() {
    let cli = Cli::new();
    cli.check_pair(
        concat!(
            "template<typename... Ts> void group(int32 key, Ts... items) {}\n",
            "void demo() { group(); group(1, 2); }\n"
        ),
        concat!(
            "template<typename... Ts> void group(int32 key, Ts... items) {}\n",
            "void demo() { group(1); group(1, 2); }\n"
        ),
        "arity",
        2,
    );
    cli.accepted(&[concat!(
        "template<typename... Ts> void group(Ts... items) {}\n",
        "void demo() { group(); group(1, 2); }\n"
    )]);
}

#[test]
fn empty_variadic_macro_is_not_an_empty_argument() {
    let cli = Cli::new();
    cli.check_pair(
        concat!(
            "#define ROW(...) std::make_tuple(__VA_ARGS__)\n",
            "void demo() { auto a = ROW(); auto b = ROW(1,,3); }\n"
        ),
        concat!(
            "#define ROW(...) std::make_tuple(__VA_ARGS__)\n",
            "void demo() { auto a = ROW(); auto b = ROW(1,2,3); }\n"
        ),
        "separator",
        2,
    );
}

#[test]
fn numbers_are_not_names() {
    let cli = Cli::new();
    cli.accepted(&[concat!(
        "void demo(){\n    { int32 e=1, E=2, f=3, u=4, xFF=5, FF=6; }\n",
        "    float64 a=1e-9, b=1E+3;\n    float32 c=1.0f;\n",
        "    uint32 d=1u, h=0xFF, k=0xFF'FF, j=0XABC;\n}\n",
        "template<typename T> void scale(T t){ float64 n=1e-9; }\n",
        "const float64 small=1e-9;\nconst int32 e=1;\n"
    )]);
    cli.check_pair(
        "void f(){ { int32 e=1; } println(std::format(\"{}\", 1e-9 + e)); }",
        "void f(){ { int32 e=1; } println(std::format(\"{}\", 1e-9)); }",
        "scope",
        1,
    );
}

#[test]
fn lambda_parameter_scope() {
    let cli = Cli::new();
    cli.check_pair(
        concat!(
            "void demo() {\n    int32 bias = 2;\n",
            "    auto inc = [bias](int32 value) { return value + bias; };\n",
            "    int32 next = value;\n}\n"
        ),
        concat!(
            "void demo() {\n    int32 bias = 2;\n",
            "    auto inc = [bias](int32 value) { return value + bias; };\n",
            "    int32 next = inc(3);\n}\n"
        ),
        "scope",
        4,
    );
}

#[test]
fn receiver_type_shadows() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "struct S { int32 x; void f(int32 n){} }; struct T { void x(){} void f(){} ",
            "}; template<typename S> void g(S& s){s.x(); s.f();} void demo(){T t; g(t);}"
        ),
        concat!(
            "struct S { int32 x; void f(int32 n){} }; struct T { void x(){} void f(){} ",
            "}; void g(){ using S = T; S s; s.x(); s.f(); }"
        ),
    ]);
}

#[test]
fn receiver_local_shadows() {
    let cli = Cli::new();
    cli.accepted(&[
        "struct S { int32 x; }; struct T { void x(){} }; void f(S& s,T& t){ { T &s=t; s.x(); }}",
        "struct S { int32 x; }; struct T { void x(){} }; void f(S& s,T& t){ { T u, s; s.x(); }}",
    ]);
}

#[test]
fn receiver_imports_and_nested_types() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} void ",
            "g(){using N::S; S s; s.f();}"
        ),
        concat!(
            "struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} void ",
            "g(){using namespace N; N::S s; s.f();}"
        ),
        concat!("struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} namespace ", "N{void g(S s){s.f();}}"),
        "struct S{void f(int32 n){}}; void g(S s){{struct T{void f(){}} s; s.f();}}",
        "struct S{int32 x;}; struct T{void x(){}}; void g(S s){struct A{void h(T s){s.x();}};}",
    ]);
}

#[test]
fn receiver_missing_members() {
    let cli = Cli::new();
    cli.check_pair(
        "struct S{}; void g(std::vector<S>& v){for(S s:v){s.bad();}}",
        "struct S{void bad(){}}; void g(std::vector<S>& v){for(S s:v){s.bad();}}",
        "member",
        1,
    );
    cli.check_pair(
        "struct S{}; void g(S s){auto a=[&s](){s.bad();};}",
        "struct S{void bad(){}}; void g(S s){auto a=[&s](){s.bad();};}",
        "member",
        1,
    );
    cli.check_pair(
        "struct S{}; void g(){auto a=[](S s){s.bad();};}",
        "struct S{void bad(){}}; void g(){auto a=[](S s){s.bad();};}",
        "member",
        1,
    );
    cli.check_pair(
        "struct S{}; void g(S s){ {struct S{};} s.bad();}",
        "struct S{void bad(){}}; void g(S s){ {struct S{};} s.bad();}",
        "member",
        1,
    );
}

#[test]
fn receiver_loop_and_lambda_shadows() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "struct S {void f(int32 n){}}; struct T{void f() const{}}; void g(S s, ",
            "std::vector<T>& ts){ for(T s:ts) s.f(); }"
        ),
        concat!("struct S {void f(int32 n){}}; struct T{void f() const{}}; void g(S s){ auto ", "a=[](T s){s.f();}; }"),
        concat!(
            "struct S {void f(int32 n){}}; struct T{void f() const{}}; void g(S s,T t){ ",
            "auto a=[s=t](){s.f();}; }"
        ),
    ]);
}

#[test]
fn receiver_inherited_members() {
    let cli = Cli::new();
    cli.check_pair(
        "struct A{void f(){}}; struct S : A {}; void g(S s){s.bad();}",
        "struct A{void f(){}}; struct S : A {}; void g(S s){s.f();}",
        "member",
        1,
    );
    cli.check_pair(
        "struct A{void f(){}}; struct B:A{}; struct C:B{}; void g(C c){c.bad();}",
        "struct A{void f(){}}; struct B:A{}; struct C:B{}; void g(C c){c.f();}",
        "member",
        1,
    );
    cli.check_pair(
        "struct A{void f(){}}; class B:public A{}; struct C:B{}; void g(C c){c.bad();}",
        "struct A{void f(){}}; class B:public A{}; struct C:B{}; void g(C c){c.f();}",
        "member",
        1,
    );
    cli.check_pair(
        "struct A{int32 f;}; struct B:A{}; struct C:B{}; void g(C c){c.bad();}",
        "struct A{int32 f;}; struct B:A{}; struct C:B{}; void g(C c){int32 x=c.f;}",
        "member",
        1,
    );
    cli.check_pair(
        "struct A{void f(){}}; struct D{void k(){}}; struct C:A,D{}; void g(C c){c.bad();}",
        "struct A{void f(){}}; struct D{void k(){}}; struct C:A,D{}; void g(C c){c.f();}",
        "member",
        1,
    );
    cli.check_pair(
        concat!(
            "struct D{void k(){}}; struct A{void f(){}}; struct B:A{}; struct C:D,public ",
            "B{}; void g(C c){c.bad();}"
        ),
        concat!(
            "struct D{void k(){}}; struct A{void f(){}}; struct B:A{}; struct C:D,public ",
            "B{}; void g(C c){c.f();}"
        ),
        "member",
        1,
    );
    for mode in MODES {
        cli.lint(
            mode,
            "struct A{void f(){}}; struct B:private A{}; struct C:B{}; void g(C c){c.f();}",
            error("access"),
        );
        cli.lint(
            mode,
            "struct A{private: void f(){}}; struct B:A{}; struct C:B{}; void g(C c){c.f();}",
            error("access"),
        );
        cli.lint(mode, "struct A{void f(){}}; class B:A{}; struct C:B{}; void g(C c){c.f();}", error("access"));
        cli.lint(
            mode,
            concat!(
                "template<typename T> struct A{void f(){}}; struct B:private A<int32>{}; ",
                "struct C:B{}; void g(C c){c.f();}"
            ),
            error("access"),
        );
        cli.lint(
            mode,
            concat!(
                "template<typename T> struct A{private: void f(){}}; struct B:A<int32>{}; ",
                "struct C:B{}; void g(C c){c.f();}"
            ),
            error("access"),
        );
    }
    cli.check_pair(
        concat!(
            "template<typename T> struct A{void f(){} int32 n;}; struct B:A<int32>{}; ",
            "struct C:B{}; void g(C c){c.bad();}"
        ),
        concat!(
            "template<typename T> struct A{void f(){} int32 n;}; struct B:A<int32>{}; ",
            "struct C:B{}; void g(C c){c.f();}"
        ),
        "member",
        1,
    );
    cli.check_pair(
        concat!("template<typename T> struct A{void f(){} int32 n;}; struct C:A<int32>{}; ", "void g(C c){c.bad();}"),
        concat!("template<typename T> struct A{void f(){} int32 n;}; struct C:A<int32>{}; ", "void g(C c){c.f();}"),
        "member",
        1,
    );
    cli.check_pair(
        concat!("template<typename T> struct A{void f(){} int32 n;}; struct C:A<int32>{}; ", "void g(C c){c.bad();}"),
        concat!(
            "template<typename T> struct A{void f(){} int32 n;}; struct C:A<int32>{}; ",
            "void g(C c){int32 x=c.n;}"
        ),
        "member",
        1,
    );
    cli.check_pair(
        concat!(
            "template<typename T> struct A{void f(){} int32 n;}; struct ",
            "B:A<std::vector<int32>>{}; struct C:B{}; void g(C c){c.bad();}"
        ),
        concat!(
            "template<typename T> struct A{void f(){} int32 n;}; struct ",
            "B:A<std::vector<int32>>{}; struct C:B{}; void g(C c){c.f();}"
        ),
        "member",
        1,
    );
    cli.check_pair(
        "struct A {void f(int32 n){}}; struct B : A {}; void g(B b){b.f();}",
        "struct A {void f(){}}; struct B : A {}; void g(B b){b.f();}",
        "member",
        1,
    );
    cli.check_pair(
        "struct A {int32 f;}; struct B : A {}; void g(B b){b.f();}",
        "struct A {void f(){}}; struct B : A {}; void g(B b){b.f();}",
        "member",
        1,
    );
    cli.check_pair(
        "class A{void f(){}}; struct B:A{}; void g(B b){b.f();}",
        "class A{public: void f(){}}; struct B:A{}; void g(B b){b.f();}",
        "access",
        1,
    );
    cli.check_pair(
        "struct A{void f(){}}; class B:A{}; void g(B b){b.f();}",
        "struct A{void f(){}}; class B:public A{}; void g(B b){b.f();}",
        "access",
        1,
    );
    cli.check_pair(
        "struct A{private: void f(){}}; struct B:private A{}; void g(B b){b.f();}",
        "struct A{public: void f(){}}; struct B:public A{}; void g(B b){b.f();}",
        "access",
        1,
    );
    cli.check_pair(
        "class A{int32 n;}; struct B:A{}; void g(B b){int32 x=b.n;}",
        "class A{public: int32 n;}; struct B:A{}; void g(B b){int32 x=b.n;}",
        "access",
        1,
    );
}

#[test]
fn receiver_case_shadows() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "struct S {void size(){}}; struct T {void size(int32 n){}}; void g(int32 ",
            "n){auto v=std::vector<int32>(); switch(n){case 1: T v; v.size(1);}}"
        ),
        concat!(
            "struct S {void size(){}}; struct T {void size(int32 n){}}; void g(int32 ",
            "n){S v; switch(n){case 1: T v; v.size(1);}}"
        ),
    ]);
}

#[test]
fn void_parameter_list() {
    let cli = Cli::new();
    cli.accepted(&["struct S { void f(void) {} }; void g(S& s){s.f();}"]);
    for mode in MODES {
        cli.lint(mode, "struct S { void f(void) {} }; void g(S& s){s.f(1);}", error("arity"));
    }
    cli.accepted(&["void f(void) {} void g(){f();}"]);
    for mode in MODES {
        cli.lint(mode, "void f(void) {} void g(){f(1);}", error("arity"));
    }
}

#[test]
fn free_arity_with_same_named_method() {
    let cli = Cli::new();
    cli.check_pair(
        "struct S{void f(int32 n){}}; void f(int32 n){} void g(){f();}",
        "struct S{void f(int32 n){}}; void f(int32 n){} void g(){f(1);}",
        "arity",
        1,
    );
    cli.check_pair(
        "void f(int32 x){} struct S{void f(int32 n){}}; struct T{void h(){f();}};",
        "void f(int32 x){} struct S{void f(int32 n){}}; struct T{void h(){f(1);}};",
        "arity",
        1,
    );
    cli.accepted(&[
        "struct S{ void f(){} void g(){f();} }; void f(int32 n){}",
        "struct S{void f(int32 n){}}; namespace N{struct S{void f(){}};} void f(int32 n){}",
    ]);
}

#[test]
fn user_method_extra_declarator() {
    let cli = Cli::new();
    cli.check_pair(
        "struct S{void f(int32 n){}}; void g(){S a,b; b.f();}",
        "struct S{void f(int32 n){}}; void g(){S a,b; b.f(1);}",
        "arity",
        1,
    );
}

#[test]
fn user_method_arity() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "class S { public:\n    void add() {} void add(int32 x, int32 y, int32 z=0) {}\n",
                "    template<typename... Ts> void log(int32 key, Ts... xs) {}\n};\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.check_pair(
        "struct S { void add(int32 x) {} };\nvoid f(){ S s; s.add(); }",
        "struct S { void add(int32 x) {} };\nvoid f(){ S s; s.add(1); }",
        "arity",
        2,
    );
    cli.check_pair(
        "struct S { void add(int32 x) {} };\nvoid f(){ S s; s.add(1,2); }",
        "struct S { void add(int32 x) {} };\nvoid f(){ S s; s.add(1); }",
        "arity",
        2,
    );
    cli.check_pair(
        &program("void f(S& s){ s.add(1); s.add(1,2); s.add(1,2,3); s.log(1); s.log(1,2,3); }\n"),
        &program("void f(S& s){ s.add(); s.add(1,2); s.add(1,2,3); s.log(1); s.log(1,2,3); }\n"),
        "arity",
        5,
    );
    cli.check_pair(
        &program("void f(S& s){ s.add(); s.add(1,2); s.add(1,2,3); s.log(); s.log(1,2,3); }\n"),
        &program("void f(S& s){ s.add(); s.add(1,2); s.add(1,2,3); s.log(1); s.log(1,2,3); }\n"),
        "arity",
        5,
    );
}

#[test]
fn field_and_method_parameters() {
    let cli = Cli::new();
    cli.check_pair(
        "struct S { int32 x; };\nvoid f(){ S s; s.x(); }",
        "struct S { int32 x; };\nvoid f(){ S s; s.x=1; }",
        "member",
        2,
    );
    cli.check_pair(
        "struct S { void g(int32 hidden){} };\nvoid f(){ S s; s.hidden(); }",
        "struct S { void g(int32 hidden){} };\nvoid f(){ S s; s.g(1); }",
        "member",
        2,
    );
    cli.accepted(&[concat!(
        "delegate void Callback();\n",
        "class S { public: void g(int32 x){} Callback cb; int32 x; };\n",
        "void f(S& s){ s.cb(); s.g(s.x); }\nstruct Child : S { void put(int32 x){} };\n",
        "void use(Child& c){ c.x=1; }\n"
    )]);
}

#[test]
fn auto_constructor_receiver() {
    let cli = Cli::new();
    cli.check_pair(
        "void f(){ auto v=std::vector<int32>(); v.size(1); }",
        "void f(){ auto v=std::vector<int32>(); v.size(); }",
        "api-arity",
        1,
    );
    cli.accepted(&[
        concat!(
            "struct Buffer { void size(int32 n){} };\n",
            "void f(){ auto v=std::vector<int32>(); { Buffer v; v.size(1); } v.size(); }\n"
        ),
        "void g(){auto v=std::vector<int32>(); {struct T{void size(int32 n){}} v; v.size(1);}}",
    ]);
}

#[test]
fn known_member_arity() {
    let cli = Cli::new();
    cli.check_pair(
        "void put(std::vector<int32>& out) { out.push_back(); }\n",
        "void put(std::vector<int32>& out) { out.push_back(1); }\n",
        "api-arity",
        1,
    );
    cli.accepted(&["struct Buffer { void push_back() {} };\nvoid put(Buffer& out) { out.push_back(); }\n"]);
}

#[test]
fn numeric_for_needs_a_function_body() {
    let cli = Cli::new();
    let loop_body = "for (int32 count = 4; count > 0; count--) { }";
    cli.rejected("stmt", &[(&entry(loop_body), 1, "`for` can stand only inside a function")]);
    cli.accepted(&[&entry(&format!("void run() {{ {loop_body} }}"))]);
}

#[test]
fn alias_forwards_a_type_to_a_value_parameter() {
    let cli = Cli::new();
    let class = "template<int32 Size, typename Element> struct Buffer { };";
    let alias = |args: &str| format!("{class}\ntemplate<typename Item> using Row = Buffer<{args}>;");
    let used = |args: &str| entry(&format!("{}\nvoid run() {{ Row<uint16> row; }}", alias(args)));
    cli.rejected(
        "declaration",
        &[(&used("Item, 4"), 3, "the template parameter `Size` needs a value, not the type `uint16`")],
    );
    cli.accepted(&[&entry(&alias("Item, 4")), &used("4, Item")]);
}

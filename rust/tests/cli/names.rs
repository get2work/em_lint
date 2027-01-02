use super::*;

#[test]
fn attributed_extern() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!("[[dll(\"kernel32.dll\", \"GetTickCount\")]] extern uint32 ticks();\n", "void f(){ ticks(); }\n"),
        "uint32 ticks() { return 0; }\nvoid f(){ ticks(); }\n",
    ]);
    cli.undeclared(
        "extern uint32 ticks();\nvoid f(){ ticks(); }\n",
        &[(2, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared(
        "[[nodiscard]] extern uint32 ticks();\nvoid f(){ uint32 a = ticks(); }\n",
        &[(2, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared(
        "[[deprecated(\"use dll(x)\")]] extern uint32 ticks();\nvoid f(){ ticks(); }\n",
        &[(2, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
}

#[test]
fn prototype_without_definition() {
    let cli = Cli::new();
    let message = "function 'ticks' is declared at <stdin>:1 but never defined";
    cli.undeclared("uint32 ticks();\nvoid f(){ ticks(); }\n", &[(2, message)]);
    assert!(cli.diagnostics(&[], "uint32 ticks();\nvoid f(){ ticks(); }\n", 0).is_empty());
    let found = cli.diagnostics(&[], "extern uint32 ticks();\nvoid f(){ ticks(); }\n", 0);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["rule"], "undeclared");
    assert_eq!(found[0]["line"], 2);
    assert_eq!(found[0]["message"], message);
    assert_eq!(found[0]["severity"], "warning");
    cli.lint(&["--deep"], "uint32 ticks();\nvoid f(){ ticks(); }\n", error("undeclared"));
    cli.lint(&["--rules", "undeclared"], "uint32 ticks();\nvoid f(){ ticks(); }\n", error("undeclared"));
    cli.lint(&["--deep", "--rules", "undeclared"], "uint32 ticks();\nvoid f(){ ticks(); }\n", error("undeclared"));
    cli.lint(
        &["--deep"],
        "import timing;\nuint32 ticks();\nvoid f(){ ticks(); }\n",
        Expect { warning: Some("declared at <stdin>:2 but never defined"), ..Expect::default() },
    );
    cli.undeclared("uint32 ticks();\nvoid f(){ if (true) ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ uint32 x = 2 * ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ bool b = true && ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ bool b = 1 > ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ uint32 x = (uint32)ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ for (int32 i = 0; i < 2; i++) ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ bool b = !ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nstruct S { uint32 x = ticks(); };\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nuint32 v = ticks();\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\ntemplate<typename T> void f(T t){ ticks(); }\nvoid g(){ f(1); }", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(auto t){ ticks(); }\nvoid g(){ f(1); }", &[(2, message)]);
    cli.undeclared("uint32* ticks();\nvoid f(){ uint32 x = *ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks(int32, std::string);\nvoid f(){ ticks(1, \"a\"); }\n", &[(2, message)]);
    cli.undeclared("extern uint32 ticks();\nvoid f(){ ticks(); }\n", &[(2, message)]);
    cli.undeclared("extern uint32 ticks();\nvoid f(){ if (true) ticks(); }\n", &[(2, message)]);
    cli.undeclared("extern uint32 ticks();\nvoid f(){ auto p = &ticks; }\n", &[(2, message)]);
    cli.undeclared("extern uint32 ticks();\nvoid f(){ ::ticks(); }\n", &[(2, message)]);
    cli.undeclared("extern uint32 ticks();\nvoid f(){ run(ticks); }\nvoid run(auto cb){ }\n", &[(2, message)]);
    cli.undeclared(
        concat!("extern uint32 ticks();\nstruct S { void m(auto x){ ticks(); } };\n", "void g(S s){ s.m(1); }\n"),
        &[(2, message)],
    );
    cli.undeclared("extern uint32 ticks();\nvoid f(){ uint32 x(ticks()); }\n", &[(2, message)]);
    cli.undeclared(
        concat!("extern uint32 ticks();\nstruct S { S(uint32 v){ } int32 n; };\n", "void f(){ S s(ticks()); }\n"),
        &[(3, message)],
    );
    cli.undeclared(
        concat!(
            "extern uint32 ticks();\nstruct S { S(uint32 v){ } int32 n; };\nS s(ticks());\n",
            "void f(){ ticks(); }\n"
        ),
        &[(3, message), (4, message)],
    );
    cli.undeclared(
        "extern uint32 ticks();\nstruct Q { uint32 a; Q() : a(ticks()) { } };\nvoid f(){ Q q; }\n",
        &[(2, message)],
    );
    cli.undeclared(
        concat!("extern uint32 ticks();\n", "void f(uint32 i, uint32 n, uint32 m){ if (m>ticks() && i<n) { } }\n"),
        &[(2, message)],
    );
    cli.accepted(&[
        "extern uint32 ticks();\nvoid f(){ }\n",
        "extern int32 counter;\nvoid f(){ }\n",
        "extern uint32 ticks();\nvoid f(){ ticks(); }\nuint32 ticks() { return 1; }\n",
    ]);
    cli.undeclared("extern uint32 ticks() noexcept;\nvoid f(){ ticks(); }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid f(){ auto l = [](auto x){ return ticks(); }; }\n", &[(2, message)]);
    cli.undeclared("uint32 ticks();\nvoid g(uint32 a = ticks()){ }\nvoid f(){ g(); }\n", &[(2, message)]);
    cli.undeclared(
        concat!("uint32 ticks();\nvoid g(uint32 a = ticks()){ }\nvoid f(){ g(1); }\n", "int64 main() { return 0; }\n"),
        &[],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\nvoid g(uint32 a = ticks()){ }\n",
            "void f(){ if constexpr (false) { g(); } }\nint64 main() { return 0; }\n"
        ),
        &[],
    );
    cli.undeclared(
        "uint32 ticks();\nvoid f(uint32 i, uint32 n, uint32 m){ if (i<n && m>ticks()) { } }\n",
        &[(2, message)],
    );
    cli.undeclared("extern uint32 ticks();\nvoid g(uint32 a = ticks()){ }\nvoid f(){ g(); }\n", &[(2, message)]);
    cli.undeclared(
        concat!(
            "extern uint32 ticks();\nvoid g(uint32 a = ticks()){ }\nvoid f(){ g(1); }\n",
            "int64 main() { return 0; }\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "extern uint32 ticks();\nvoid g(uint32 a = ticks()){ }\n",
            "void f(){ if constexpr (false) { g(); } }\nint64 main() { return 0; }\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!("extern uint32 ticks();\n", "void f(uint32 i, uint32 n, uint32 m){ if (i<n && m>ticks()) { } }\n"),
        &[(2, message)],
    );
    for source in [
        "uint32 ticks();\nvoid f(){ auto p = &ticks; }\n",
        "uint32 ticks();\nvoid f(){ ::ticks(); }\n",
        "uint32 ticks();\nvoid f(){ run(ticks); }\nvoid run(auto cb){ }\n",
        "uint32 ticks();\nvoid f(){ ticks(); auto p = &ticks; }\n",
        "uint32 ticks();\nnamespace N { uint32 ticks() { return 1; } }\nvoid f(){ ticks(); }\n",
    ] {
        assert!(cli.diagnostics(&["--deep"], source, 0).is_empty(), "{source}");
    }
    cli.lint(
        &["--deep", "--rules", "undeclared"],
        concat!(
            "uint32 ticks();\nnamespace N { struct S { }; uint32 ticks(S s){ return 1; } }\n",
            "void f(){ N::S s; ticks(s); }\n"
        ),
        Expect::default(),
    );
    cli.undeclared("extern uint32 ticks();\nvoid f(){ uint8** ticks; }\n", &[]);
    cli.accepted(&[
        "uint32 ticks();\nvoid f(){ ticks(); }\nuint32 ticks() { return 0; }\n",
        "extern void println(std::string s);\nvoid f(){ println(\"a\"); }\n",
        "uint32 ticks();\n",
        "uint32 ticks();\ntemplate<typename T> void f(T t){ ticks(); }\n",
        concat!(
            "uint32 ticks();\ntemplate<typename T> void f(T t){ ticks(); }\n",
            "template<typename T> void g(T t){ f(t); }\n"
        ),
        "uint32 ticks();\ntemplate<typename T> struct A { void f(){ ticks(); } };\n",
        concat!(
            "uint32 ticks();\ntemplate<typename T> struct A { void f(){ ticks(); } };\n",
            "void g(){ A<int32> a; }\n"
        ),
        "uint32 ticks();\nstruct S { uint32 ticks() { return 1; } void g(){ ticks(); } };\n",
        "uint32 ticks();\nvoid f(){ decltype(ticks()) x = 0; }\n",
        "uint32 ticks();\nvoid f(){ uint64 n = sizeof(ticks()); }\n",
        "uint32 ticks();\nvoid f(){ if constexpr (false) { ticks(); } }\n",
        "uint32 ticks();\nvoid f(){ if constexpr (false) ticks(); }\n",
        "uint32 ticks();\nvoid f(){ if constexpr (true) { } else { ticks(); } }\n",
        "cpu_t cpu_create();\nvoid f(){ cpu_t cpu = cpu_create(); }\n",
        "uint32 ticks();\nvoid f(uint32 a = ticks()){ }\n",
        "uint32 ticks();\nvoid g(){ }\nvoid f(uint32 a = ticks()){ }\n",
        "uint32 ticks();\nstruct S { void m(){ } };\nvoid f(uint32 a = ticks()){ }\n",
        "uint32 ticks();\nnamespace N { void f(uint32 a = ticks()){ } }\n",
        "uint32 ticks();\nuint32 id(uint32 v){ return v; }\nvoid f(uint32 a = id(ticks())){ }\n",
        concat!("uint32 ticks();\n", "void f(std::vector<int32> v){ for (int32 ticks : v) { int32 b = ticks; } }\n"),
        concat!(
            "uint32 ticks();\n(int32, int32) pair(){ return (1, 2); }\n",
            "void f(){ auto (ticks, b) = pair(); }\n"
        ),
        concat!(
            "uint32 ticks();\nstruct S { void helper(int32 x){ } };\n",
            "template<typename T> void helper(T t){ ticks(); }\nvoid f(S s){ s.helper(1); }\n"
        ),
        "uint32 ticks();\nstruct S { void m(auto x){ ticks(); } };\n",
        "uint32 ticks();\nnamespace N { void f(auto t){ ticks(); } }\n",
        "uint32 ticks();\nvoid f(uint32 ticks){ uint32 y = ticks; }\n",
        "uint32 ticks();\nnamespace N { uint32 ticks() { return 1; } void g(){ ticks(); } }\n",
        "uint32 ticks();\nuint32 tock() { return 0; }\n#define ticks tock\nvoid f(){ ticks(); }\n",
        concat!(
            "uint32 ticks();\nvoid fill(std::vector<std::vector<int32>> v){ }\n",
            "void f(){ std::vector<std::vector<int32>> ticks; fill(ticks); }\n"
        ),
        "uint32 ticks();\nvoid f(){ std::array<uint8, 16> ticks; }\n",
        concat!("uint32 ticks();\nvoid set(int32** p){ }\n", "void f(){ int32 *a, *ticks; set(&a); set(&ticks); }\n"),
        "uint32 ticks();\nvoid f(){ std::vector<int32>* ticks; }\n",
        "uint32 ticks();\nvoid f(){ std::map<std::string, std::vector<int32>> ticks; }\n",
        "uint32 ticks();\nvoid f(){ for (uint32 a = 0, ticks; a < 2; a++) { } }\n",
        concat!(
            "uint32 ticks();\nnamespace N { uint32 ticks(){ return 1; } void g(); }\n",
            "void N::g(){ ticks(); }\n"
        ),
        concat!(
            "uint32 ticks();\n",
            "namespace N { namespace K { uint32 ticks(){ return 1; } void g(); } }\n",
            "void N::K::g(){ ticks(); }\n"
        ),
        concat!(
            "uint32 ticks();\ntemplate<typename T> uint32 h(T t){ return ticks(); }\n",
            "void f(){ decltype(h(1)) x = 0; }\n"
        ),
    ]);
    cli.write("main.em", "extern uint32 ticks();\n#include \"part.em\"\nvoid f(){ ticks(); }\n");
    cli.write("part.em", "#pragma once\nuint32 ticks() { return 0; }\n");
    for mode in MODES {
        cli.main_file(mode, Expect::default());
    }
}

#[test]
fn routine_arity() {
    let cli = Cli::new();
    cli.check_pair("void f(){ register_routine(1); }", "void f(){ register_routine(1, 0); }", "api-arity", 1);
    cli.check_pair("void f(){ unregister_routine(); }", "void f(){ unregister_routine(1); }", "api-arity", 1);
}

#[test]
fn documented_host_names() {
    let cli = Cli::new();
    let source = concat!(
        "void f(){\n    zydis_req_t r;\n    zydis_builder_t b;\n",
        "    std::vector<uint8> nops = zydis_nop_fill(4);\n",
        "    std::vector<uint8> abs_bytes = zydis_encode_absolute(r, 0x1000);\n",
        "    zydis_req_t back = zydis_decoded_to_request(nops, 0);\n",
        "    std::vector<std::string> text = zydis_disasm(nops, 0);\n",
        "    std::string mn = zydis_mnemonic_to_string(1);\n",
        "    std::string rg = zydis_register_to_string(1);\n    push_bytes(b, nops);\n",
        "    frame_t fr = create_frame(\"f\", vec2(0.0, 0.0), vec2(1.0, 1.0), layer_t());\n",
        "}\n"
    );
    cli.accepted(&[source]);
    cli.undeclared(&source.replace("zydis_nop_fill(", "zydis_nop_fil("), &[(4, "undefined function 'zydis_nop_fil'")]);
    cli.undeclared(&source.replace("layer_t()", "layer_x()"), &[(11, "undefined function 'layer_x'")]);
}

#[test]
fn multiline_attribute_list() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "[[nodiscard,\n  dll(\"kernel32.dll\", \"GetTickCount\")]] extern uint32 ticks();\n",
            "void f(){ ticks(); }\n"
        ),
        concat!("[[dll(\"kernel32.dll\",\n  \"GetTickCount\")]] extern uint32 ticks();\n", "void f(){ ticks(); }\n"),
        concat!(
            "[[\n  nodiscard,\n  dll(\"kernel32.dll\", \"GetTickCount\")\n",
            "]] extern uint32 ticks();\nvoid f(){ ticks(); }\n"
        ),
    ]);
    cli.undeclared(
        "[[nodiscard,\n  deprecated(\"x\")]] extern uint32 ticks();\nvoid f(){ ticks(); }\n",
        &[(3, "function 'ticks' is declared at <stdin>:2 but never defined")],
    );
    cli.undeclared(
        "[[deprecated(\n  \"use dll(x)\")]] extern uint32 ticks();\nvoid f(){ ticks(); }\n",
        &[(3, "function 'ticks' is declared at <stdin>:2 but never defined")],
    );
}

#[test]
fn scalar_member_access() {
    let cli = Cli::new();
    let message = "`int32` has no members, so there is no `a`";
    cli.rejected(
        "member",
        &[
            ("void f(){\n    int32 k = 1;\n    k.a();\n}\n", 3, message),
            ("int32 g(int32 x) {\n    return x;\n}\nvoid f(){\n    g(1).a();\n}\n", 5, message),
            (
                concat!(
                    "int32 g(int32 x) {\n    return x;\n}\nvoid f(){\n    int32 k = 0;\n    k = g(1)\n",
                    "        .a();\n}\n"
                ),
                7,
                message,
            ),
            ("void f(){\n    if constexpr (false) {\n        int32 k = 1;\n        k.a();\n    }\n}\n", 4, message),
            (
                concat!(
                    "void f(){\n    if constexpr (true) {\n    } else {\n        int32 k = 1;\n",
                    "        k.a();\n    }\n}\n"
                ),
                5,
                message,
            ),
        ],
    );
    cli.accepted(&[
        concat!(
            "struct S {\n    int32 v;\n    int32 a() { return v; }\n};\nS h(int32 x) {\n",
            "    S s;\n    s.v = x;\n    return s;\n}\nvoid f(){\n    int32 k = 0;\n",
            "    k = h(1)\n        .a();\n}\n"
        ),
        concat!(
            "struct S {\n    int32 v;\n    int32 a() { return v; }\n};\nS h(int32 x) {\n",
            "    S s;\n    s.v = x;\n    return s;\n}\nvoid f(){\n    if constexpr (false) {\n",
            "        int32 k = h(1)\n            .a();\n    }\n}\n"
        ),
        concat!(
            "template<typename T>\nint32 h2(T v) {\n    if constexpr (sizeof(T) == 8) {\n",
            "        return v.nope();\n    }\n    return 0;\n}\nvoid f(){ int32 r = h2(1); }\n"
        ),
    ]);
}

#[test]
fn member_chain_in_argument_list() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct S {\n    int32 v;\n    S a() { return *this; }\n",
                "    int32 w() { return v; }\n};\nint32 g2(int32 a, int32 b) {\n    return a + b;\n",
                "}\nvoid f(S s){\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("    int32 k = 0;\n    k = g2(\n        k, s.a()\n        .w());\n}\n"),
        &program("    int32 k = g2(1, g2(\n        2, s.a()\n        .w()));\n}\n"),
        &program("    int32 k = g2(1, s.a()\n        .w());\n}\n"),
    ]);
    cli.check_pair(
        &program("    int32 k = g2(1, 2)\n    s.a();\n}\n"),
        &program("    int32 k = g2(1, 2);\n    s.a();\n}\n"),
        "stmt",
        11,
    );
    cli.check_pair(
        &program(concat!(
            "    int32 k = g2([](S s) {\n        S t\n        .a();\n        return 1;\n",
            "    }(s), 1);\n}\n"
        )),
        &program(concat!(
            "    int32 k = g2([](S s) {\n        S t;\n        t.a();\n        return 1;\n",
            "    }(s), 1);\n}\n"
        )),
        "stmt",
        12,
    );
}

#[test]
fn never_defined_shapes() {
    let cli = Cli::new();
    cli.undeclared("uint32 ticks();\n\nvoid f(){\n    int32 o = 2;\n    std::array<int32, 2> ticks(o);\n}\n", &[]);
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\ntemplate<typename T>\nuint32 tt(T v) {\n    return ticks();\n",
            "}\n\nvoid f() {\n    auto l = [](auto x) { return tt(x); };\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        "uint32 ticks();\n\nvoid f() {\n    auto l = [](auto x) { return ticks(); };\n}\n",
        &[(4, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\ntemplate<typename T>\nuint32 tt(T v) {\n    return ticks();\n",
            "}\n\nvoid f() {\n    auto l = [](auto x) { return tt(x); };\n",
            "    uint32 r = tt(1);\n}\n"
        ),
        &[(5, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared(
        concat!("uint32 ticks();\nint32 a = 1;\nint32 b = 2;\nvoid f(){\n", "    bool c = (a < b, 2 > ticks());\n}\n"),
        &[(5, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
}

#[test]
fn reopened_namespace() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!("namespace A { int32 x; }\nnamespace A { int32 y; }\n\n", "void f(){ int32 s = A::x + A::y; }\n"),
        concat!(
            "namespace A { namespace B { int32 x; } }\n",
            "namespace A { namespace B { int32 y; } }\n\n",
            "void f(){ int32 s = A::B::x + A::B::y; }\n"
        ),
        concat!(
            "namespace A { int32 f(int32 a) { return a; } }\n",
            "namespace A { int32 f() { return 2; } }\n\n",
            "void g(){ int32 s = A::f() + A::f(1); }\n"
        ),
        "namespace A { int32 x; }\nnamespace B { int32 x; }\n",
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                "namespace A { int32 x; }\nnamespace A { int32 x; }\n\nvoid f(){ int32 s = A::x; }\n",
                2,
                "redefinition of x (first declared at <stdin>:1)",
            ),
            (
                concat!(
                    "namespace A { int32 f() { return 1; } }\nnamespace A { int32 f() { return 2; } }\n",
                    "\nvoid g(){ int32 s = A::f(); }\n"
                ),
                2,
                concat!(
                    "`f` is already declared at <stdin>:1 with the same parameter types, so this ",
                    "declaration redeclares it"
                ),
            ),
            (
                "namespace A { struct S { int32 a; }; }\nnamespace A { struct S { int32 b; }; }\n",
                2,
                "redefinition of struct/class 'S' (first declared at <stdin>:1)",
            ),
            (
                "namespace A { int32 x; int32 x; }\n\nvoid f(){ int32 s = A::x; }\n",
                1,
                "redefinition of x (first declared at <stdin>:1)",
            ),
        ],
    );
}

#[test]
fn repeated_library_namespace() {
    let cli = Cli::new();
    for open in
        ["using namespace render;", "namespace render {} using namespace render;", "using render::get_text_size;"]
    {
        let call = |args: &str| format!("{open}\nnamespace render {{ vec2 f() {{ return get_text_size({args}); }} }}");
        let good = call("0, \"a\"");
        cli.check_pair(&call("0"), &good, "api-arity", 2);
        cli.check_pair(&call("\"a\", 0"), &good, "call-type", 2);
    }
}

#[test]
fn repeated_library_type_and_enumerator() {
    let cli = Cli::new();
    let vector =
        |method: &str| format!("using namespace std;\nnamespace std {{ void f() {{ vector<int64> a; a.{method}; }} }}");
    cli.check_pair(&vector("nope()"), &vector("size()"), "member", 2);
    cli.check_pair(&vector("push_back(\"a\")"), &vector("push_back(1)"), "call-type", 2);
    let key = |expr: &str| format!("using namespace vk;\nnamespace vk {{ int64 f() {{ return {expr}; }} }}");
    cli.check_pair(&key("lbutton()"), &key("lbutton"), "operand", 2);
    cli.check_pair(&key("lbutton.nope()"), &key("lbutton"), "member", 2);
}

#[test]
fn outer_function_beside_library_value() {
    let cli = Cli::new();
    for name in ["lbutton", "left"] {
        let source = |expr: &str| {
            let outer = format!("int64 {name}(int64 x) {{ return x; }}");
            format!("{outer}\nnamespace vk {{ int64 f() {{ return {expr}; }} }}\nint64 main() {{ return vk::f(); }}")
        };
        let good = source(&format!("{name}(1)"));
        for (args, rule) in [("", "arity"), ("1, 2", "arity"), ("\"bad\"", "call-type")] {
            cli.check_pair(&source(&format!("{name}({args})")), &good, rule, 2);
            cli.check_pair(&source(&format!("::{name}({args})")), &source(&format!("::{name}(1)")), rule, 2);
        }
        cli.accepted(&[&source(name), &source(&format!("{name}({name})"))]);
    }
    let pi = |args: &str| {
        format!("int64 pi(int64 x) {{ return x; }}\nnamespace std::numbers {{ int64 f() {{ return pi({args}); }} }}")
    };
    cli.check_pair(&pi(""), &pi("1"), "arity", 2);
    cli.accepted(&[
        "int64 left(int64 x) { return x; } int64 left() { return 1; } namespace vk { int64 f() { return left(); } }",
        "int64 get_text_size(int64 x) { return x; } namespace render { vec2 f() { return get_text_size(0, \"a\"); } }",
        "int64 vector(int64 x) { return x; } namespace std { void f() { vector<int64> v; v.push_back(1); } }",
    ]);
}

#[test]
fn unchecked_code_counts_and_types() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\nvoid g(){\n    if constexpr (false) {\n",
            "        f(1, 2);\n    }\n}\n"
        ),
        "void g(){\n    if constexpr (false) {\n        int32 x = \"s\";\n    }\n}\n",
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\nvoid g(){\n    if constexpr (true) {\n",
            "    } else {\n        f(1, 2);\n    }\n}\n"
        ),
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\ntemplate<typename T>\nint32 h(T v) {\n",
            "    if constexpr (false) {\n        f(1, 2);\n    }\n    return 0;\n}\n",
            "void g(){ int32 r = h(1); }\n"
        ),
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\ntemplate<typename T>\nint32 h(T v) {\n",
            "    f(1, 2);\n    return 0;\n}\n"
        ),
    ]);
    for (source, rule, line) in [
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g(){\n    if constexpr (true) {\n",
                "        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            7,
        ),
        ("void g(){\n    if constexpr (true) {\n        int32 x1 = \"s\";\n    }\n}\n", "type-literal", 3),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nconstexpr bool K = true;\nvoid g(){\n",
                "    if constexpr (K) {\n        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            8,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\ntemplate<typename T>\nint32 h(T v) {\n",
                "    f(1, 2);\n    return 0;\n}\nvoid g(){ int32 r = h(1); }\n"
            ),
            "arity",
            7,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g(){\n    if constexpr (false) {\n",
                "        f(1);\n    }\n    f(1, 2);\n}\n"
            ),
            "arity",
            9,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g(){\n    if constexpr (false) {\n",
                "    } else if constexpr (true) {\n        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            8,
        ),
    ] {
        for mode in MODES {
            assert_eq!(cli.lint(mode, source, error(rule))["findings"][0]["line"], line, "{source}");
        }
    }
    cli.undeclared(
        "void g(){\n    if constexpr (false) {\n        undefined_call();\n    }\n}\n",
        &[(3, "undefined function 'undefined_call'")],
    );
    cli.undeclared(
        "template<typename T>\nint32 h(T v) {\n    undefined_call();\n    return 0;\n}\n",
        &[(3, "undefined function 'undefined_call'")],
    );
}

#[test]
fn live_constexpr_arm_prototype() {
    let cli = Cli::new();
    let message = "function 'ticks' is declared at <stdin>:1 but never defined";
    cli.undeclared(
        "uint32 ticks();\n\nvoid f(){\n    if constexpr (true) {\n        ticks();\n    }\n}\n",
        &[(5, message)],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid f(){\n    if constexpr (false) {\n    } else {\n",
            "        ticks();\n    }\n}\n"
        ),
        &[(6, message)],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nconstexpr bool K = true;\nvoid f(){\n    if constexpr (K) {\n",
            "        ticks();\n    }\n}\n"
        ),
        &[(6, message)],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid f(){\n    if constexpr (sizeof(int32) == 4) {\n",
            "        ticks();\n    }\n}\n"
        ),
        &[(5, message)],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid f(){\n    if constexpr (sizeof(int32) == 8) {\n",
            "    } else {\n        ticks();\n    }\n}\n"
        ),
        &[(6, message)],
    );
    cli.undeclared("uint32 ticks();\n\nvoid f(){\n    if constexpr (false) {\n        ticks();\n    }\n}\n", &[]);
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid f(){\n    if constexpr (true) {\n    } else {\n",
            "        ticks();\n    }\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid f(){\n    if constexpr (false) {\n",
            "        if constexpr (true) {\n            ticks();\n        }\n    }\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\ntemplate<typename T>\nvoid f(T t){\n    if constexpr (true) {\n",
            "        ticks();\n    }\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\ntemplate<typename T>\nvoid f(T t){\n",
            "    if constexpr (sizeof(T) == 4) {\n        ticks();\n    }\n}\n",
            "void g(){ f(1); }\n"
        ),
        &[(6, message)],
    );
    cli.rejected(
        "arity",
        &[(
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid a(){\n    constexpr bool K = false;\n",
                "}\ntemplate<bool K>\nvoid g(){\n    if constexpr (K) {\n        f(1, 2);\n    }\n",
                "}\nvoid h(){\n    g<true>();\n}\nint64 main() { return 0; }\n"
            ),
            11,
            "call to `f` passes 2 argument(s), but it takes 1",
        )],
    );
    cli.accepted(&[concat!(
        "int32 f(int32 a) {\n    return a;\n}\n\nconstexpr bool K = false;\nvoid g(){\n",
        "    if constexpr (K) {\n        f(1, 2);\n    }\n}\n"
    )]);
    cli.undeclared(
        concat!("extern uint32 ticks();\n\nvoid f(){\n    if constexpr (false) {\n", "        ticks();\n    }\n}\n"),
        &[],
    );
    cli.undeclared("extern uint32 ticks();\n\ntemplate<typename T>\nvoid f(T t){\n    ticks();\n}\n", &[]);
    cli.undeclared("extern uint32 ticks();\n\nvoid f(){\n    uint64 n = sizeof(ticks());\n}\n", &[]);
    cli.undeclared(
        concat!(
            "extern uint32 ticks();\n\ntemplate<typename T>\nvoid f(T t){\n    ticks();\n}\n",
            "void g(){ f(1); }\n"
        ),
        &[(5, message)],
    );
}

#[test]
fn method_prototype_never_defined() {
    let cli = Cli::new();
    let message = "method 'S::m' is declared at <stdin>:2 but never defined";
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nint64 main() {\n    S s;\n    int32 v = s.m();\n",
            "    return 0;\n}\n"
        ),
        &[(7, message)],
    );
    cli.undeclared("struct S {\n    int32 m();\n    int32 n() { return m(); }\n};\n", &[(3, message)]);
    cli.undeclared("struct S {\n    int32 m() const;\n    int32 n() { return this->m(); }\n};\n", &[(3, message)]);
    cli.undeclared("struct S {\n    int32 m();\n};\n\nvoid f(S s) {\n    s.m();\n}\n", &[(6, message)]);
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nstruct D : S {\n    int32 m() { return 2; }\n",
            "};\nvoid f(S s) {\n    s.m();\n}\n"
        ),
        &[(9, message)],
    );
    cli.undeclared("struct S {\n    static int32 m();\n};\nvoid f() {\n    S::m();\n}\n", &[(5, message)]);
    cli.undeclared(
        concat!(
            "struct B {\n    int32 m() { return 1; }\n};\nstruct S : B {\n    int32 m();\n};\n",
            "void f(S s) {\n    s.m();\n}\n"
        ),
        &[(8, "method 'S::m' is declared at <stdin>:5 but never defined")],
    );
    cli.undeclared(
        concat!("template<typename T>\nstruct S {\n    int32 m();\n};\nvoid f(S<int32> s) {\n", "    s.m();\n}\n"),
        &[(6, "method 'S<int32>::m' is declared at <stdin>:3 but never defined")],
    );
    cli.undeclared("struct S {\n    int32 m();\n};\n\n", &[]);
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nint32 S::m() {\n    return 1;\n}\n",
            "void f(S s) {\n    s.m();\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nvoid f(S s) {\n    s.m();\n}\nint32 S::m() {\n",
            "    return 1;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct S {\n    static int32 m();\n};\nint32 S::m() {\n    return 1;\n}\n",
            "void f() {\n    S::m();\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "template<typename T>\nstruct S {\n    int32 m();\n};\ntemplate<typename T>\n",
            "int32 S<T>::m() {\n    return 1;\n}\nvoid f(S<int32> s) {\n    s.m();\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nstruct D : S {\n    int32 m() { return 2; }\n",
            "};\nvoid f(D d) {\n    d.m();\n}\n"
        ),
        &[],
    );
    cli.undeclared("struct S {\n    int32 m();\n};\n\nvoid f(S s) {\n    decltype(s.m()) v = 0;\n}\n", &[]);
    cli.undeclared("struct S {\n    int32 m();\n};\n\nvoid f(S s) {\n    uint64 n = sizeof(s.m());\n}\n", &[]);
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n    int32 m(int32 a) { return a; }\n};\n",
            "void f(S s) {\n    s.m(1);\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct B {\n    int32 m(int32 a) { return a; }\n};\nstruct S : B {\n",
            "    using B::m;\n    int32 m();\n};\nvoid f(S s) {\n    s.m(1);\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!("struct S {\n    int32 m();\n", "    int32 n() { auto m = []() { return 1; }; return m(); }\n};\n"),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct S {\n    int32 m();\n};\n\nstruct T {\n    int32 m() { return 1; }\n};\n",
            "void f(T t) {\n    t.m();\n}\n"
        ),
        &[],
    );
}

#[test]
fn loop_and_switch_fallthrough() {
    let cli = Cli::new();
    let message = "control reaches the end of `f` without a `return`, and it returns a value";
    cli.rejected(
        "return",
        &[
            ("int32 f(int32 x) {\n    while (x) {\n        return 1;\n    }\n}\n", 1, message),
            ("int32 f(int32 x) {\n    while (true) {\n        break;\n    }\n}\n", 1, message),
            (
                concat!(
                    "int32 f(int32 x) {\n    while (true) {\n        if (x) break;\n        return 1;\n",
                    "    }\n}\n"
                ),
                1,
                message,
            ),
            (
                concat!(
                    "int32 f(int32 x) {\n    switch (x) {\n    case 0: return 1;\n",
                    "    case 1: return 2;\n    }\n}\n"
                ),
                1,
                message,
            ),
            (
                concat!(
                    "int32 f(int32 x) {\n    switch (x) {\n    case 0: return 1;\n    default: break;\n",
                    "    }\n}\n"
                ),
                1,
                message,
            ),
            ("int32 f(int32 x) {\n    for (int32 i = 0; i < x; i++) {\n        return 1;\n    }\n}\n", 1, message),
            ("int32 f(int32 x) {\n    for (int32 i = 0; i < x; ++i) {\n        return i;\n    }\n}\n", 1, message),
            ("int32 f(int32 x) {\n    while (!false) {\n        return 1;\n    }\n}\n", 1, message),
            ("int32 f(int32 x) {\n    while (1 == 1) {\n        return 1;\n    }\n}\n", 1, message),
            (
                concat!(
                    "enum class E { a, b };\n\nint32 f(E e) {\n    switch (e) {\n",
                    "    case E::a: return 1;\n    case E::b: return 2;\n    }\n}\n"
                ),
                3,
                message,
            ),
            ("constexpr bool K = true;\n\nint32 f() {\n    while (K) {\n        return 1;\n    }\n}\n", 3, message),
        ],
    );
    cli.accepted(&[
        "int32 f(int32 x) {\n    while (true) {\n        return 1;\n    }\n}\n",
        "int32 f(int32 x) {\n    while (1) {\n        return 1;\n    }\n}\n",
        "int32 f(int32 x) {\n    for (;;) {\n    }\n}\n",
        "int32 f(int32 x) {\n    for (; true;) {\n    }\n}\n",
        "int32 f(int32 x) {\n    do {\n    } while (true);\n}\n",
        "int32 f(int32 x) {\n    do {\n        return 1;\n    } while (x);\n}\n",
        concat!(
            "int32 f(int32 x) {\n    while (true) {\n        for (;;) {\n            break;\n",
            "        }\n    }\n}\n"
        ),
        concat!(
            "int32 f(int32 x) {\n    while (true) {\n        switch (x) {\n",
            "        case 1: break;\n        }\n    }\n}\n"
        ),
        concat!("int32 f(int32 x) {\n    switch (x) {\n    case 0: return 1;\n", "    default: return 2;\n    }\n}\n"),
        concat!("int32 f(int32 x) {\n    switch (x) {\n    default: return 0;\n", "    case 1: return 1;\n    }\n}\n"),
        concat!("int32 f(int32 x) {\n    switch (x) {\n    case 0: x++;\n    default: return 2;\n", "    }\n}\n"),
        "int32 f(int32 x) {\n    throw std::runtime_error(\"x\");\n}\n",
        concat!(
            "int32 f(int32 x) {\n    try {\n        return 1;\n    } catch (...) {\n",
            "        return 2;\n    }\n}\n"
        ),
        "int32 f(int32 x) {\n    if constexpr (true) {\n        return 1;\n    }\n}\n",
        "int32 f(int32 x) {\n    while (x) {\n        x--;\n    }\n    return 1;\n}\n",
        "int32 f(int32 x) {\n    for (int32 i = 0; i < x; i++) {\n    }\n    return 1;\n}\n",
    ]);
}

#[test]
fn discarded_arm_member_shapes() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct S {\n    int32 v;\n};\nint32 f(int32 x) {\n    return x;\n}\n\n",
                "void g(S s) {\n    if constexpr (false) {\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("        f(1).a();\n    }\n}\n"),
        &program("        s.v.a();\n    }\n}\n"),
        &program("        auto k = f(1);\n        k.a();\n    }\n}\n"),
        &program("        int32 k = 1;\n        auto j = k;\n        j.a();\n    }\n}\n"),
        &program("        int32 z = f(1).fld;\n    }\n}\n"),
        concat!(
            "struct S {\n    int32 v;\n};\nint32 f(int32 x) {\n    return x;\n}\n\n",
            "void g(S s) {\n    if constexpr (true) {\n    } else {\n        f(1).a();\n    }\n",
            "}\n"
        ),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program("        int32 k = 1;\n        k.a();\n    }\n}\n"),
                11,
                "`int32` has no members, so there is no `a`",
            ),
            (
                &program("        auto k = 1;\n        k.a();\n    }\n}\n"),
                11,
                "`int32` has no members, so there is no `a`",
            ),
            (
                concat!(
                    "struct S {\n    int32 v;\n};\nint32 f(int32 x) {\n    return x;\n}\n\nvoid g() {\n",
                    "    f(1).a();\n}\n"
                ),
                9,
                "`int32` has no members, so there is no `a`",
            ),
        ],
    );
}

#[test]
fn unchecked_code_stays_narrow() {
    let cli = Cli::new();
    for (source, rule, line) in [
        (
            concat!(
                "int32 f(int32 a) { return a; }\ntemplate<typename T>\nint32 h(T v) {\n",
                "    f(1, 2);\n    return 0;\n}\nvoid g(){\n",
                "    auto l = [](auto x) { return h(x); };\n    int32 r = l(1);\n}\n"
            ),
            "arity",
            4,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n",
                "    if constexpr (sizeof(int32) == 4) {\n        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            7,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n    if constexpr (!false) {\n",
                "        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            7,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n    if constexpr ((true)) {\n",
                "        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            7,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nconstexpr int32 N = 1;\nvoid g() {\n",
                "    if constexpr (N == 1) {\n        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            8,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nconstexpr bool K = !false;\nvoid g() {\n",
                "    if constexpr (K) {\n        f(1, 2);\n    }\n}\n"
            ),
            "arity",
            8,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n",
                "    if constexpr (true) { f(1, 2); } else { }\n}\n"
            ),
            "arity",
            6,
        ),
        (
            concat!(
                "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n",
                "    if constexpr (false) { } f(1, 2);\n}\n"
            ),
            "arity",
            6,
        ),
    ] {
        for mode in MODES {
            assert_eq!(cli.lint(mode, source, error(rule))["findings"][0]["line"], line, "{source}");
        }
    }
    cli.accepted(&[
        concat!(
            "int32 f(int32 a) { return a; }\ntemplate<typename T>\nint32 h(T v) {\n",
            "    f(1, 2);\n    return 0;\n}\nvoid g(){\n",
            "    auto l = [](auto x) { return h(x); };\n}\n"
        ),
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\nvoid g() {\n    if constexpr ((false)) {\n",
            "        f(1, 2);\n    }\n}\n"
        ),
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\nconstexpr bool K = false;\nvoid g() {\n",
            "    if constexpr (K) {\n        f(1, 2);\n    }\n}\n"
        ),
    ]);
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\ntemplate<typename T>\nuint32 tt(T v) {\n    return ticks();\n",
            "}\n\nvoid f() {\n    auto l = [](auto x) { return tt(x); };\n",
            "    uint32 r = l(1);\n}\n"
        ),
        &[(5, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared(
        concat!(
            "uint32 ticks();\n\nvoid a(){\n    int32 o = 2;\n",
            "    std::array<int32, 2> ticks(o);\n}\nvoid b(){\n    ticks();\n}\n"
        ),
        &[(8, "function 'ticks' is declared at <stdin>:1 but never defined")],
    );
    cli.undeclared("uint32 ticks();\n\nvoid a(){\n    int32 o = 2;\n    std::array<int32, 2> ticks(o);\n}\n", &[]);
}

#[test]
fn inheritance_lookup() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct B {\n    int32 v;\n    int32 get() { return v; }\n};\nstruct L : B {};\n",
                "struct R : B {};\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.rejected(
        "member",
        &[
            (
                &program("struct D : L, R {};\n\nvoid f() {\n    D d;\n    d.v = 1;\n}\n"),
                11,
                "`d.v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                &program("struct D : L, R {};\n\nvoid f() {\n    D d;\n    int32 x = d.get();\n}\n"),
                11,
                "`D.get()` is ambiguous - `get` is declared by both `L` and `R`",
            ),
            (
                concat!(
                    "struct L { int32 v; };\nstruct R { int32 v; };\nstruct D : L, R {};\n\n",
                    "void f() {\n    D d;\n    d.v = 1;\n}\n"
                ),
                7,
                "`d.v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                &program("struct D : L, R {\n    int32 m() { return v; }\n};\n"),
                8,
                "`this->v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                concat!(
                    "template<typename T>\nstruct A {\n    int32 x;\n};\n\ntemplate<>\n",
                    "struct A<int32> {\n    int32 y;\n};\n\nstruct D : A<int32> {};\n\nvoid f() {\n",
                    "    D d;\n    d.x = 1;\n}\n"
                ),
                15,
                "no field `x` on type `D`",
            ),
        ],
    );
    for (source, rule, line) in [(
        concat!(
            "template<typename T>\nstruct A {\n    int32 x;\n};\n\ntemplate<>\n",
            "struct A<int32> {\n    int32 y;\n};\n\nvoid f() {\n    A<int32> a;\n    a.x = 1;\n",
            "}\n"
        ),
        "member",
        13,
    )] {
        for mode in MODES {
            assert_eq!(cli.lint(mode, source, error(rule))["findings"][0]["line"], line, "{source}");
        }
    }
    cli.accepted(&[
        &program("struct D : L, R {};\n\nvoid f() {\n    D d;\n}\n"),
        &program("struct D : L, R {};\n\nvoid f() {\n    D d;\n    d.L::v = 1;\n}\n"),
        &program("struct D : L, R {};\n\nvoid f() {\n    D d;\n    int32 x = d.L::get();\n}\n"),
        &program("struct D : L, R {\n    int32 v;\n};\n\nvoid f() {\n    D d;\n    d.v = 1;\n}\n"),
        &program("struct D : L, R {\n    int32 m(int32 v) { return v; }\n};\n"),
        concat!(
            "struct B {\n    int32 v;\n    int32 get() { return v; }\n};\n",
            "struct L : virtual B {};\nstruct R : virtual B {};\nstruct D : L, R {};\n\n",
            "void f() {\n    D d;\n    d.v = 1;\n}\n"
        ),
        concat!(
            "struct B {\n    int32 v;\n    int32 get() { return v; }\n};\n",
            "struct L : virtual B {};\nstruct R : virtual B {};\nstruct D : L, R {};\n\n",
            "void f() {\n    D d;\n    int32 x = d.get();\n}\n"
        ),
        concat!(
            "template<typename T>\nstruct A {\n    int32 x;\n};\n\ntemplate<>\n",
            "struct A<int32> {\n    int32 y;\n};\n\nstruct D : A<int32> {};\n\nvoid f() {\n",
            "    D d;\n    d.y = 1;\n}\n"
        ),
        concat!(
            "template<typename T>\nstruct A {\n    int32 x;\n};\n\ntemplate<>\n",
            "struct A<int32> {\n    int32 y;\n};\n\nstruct D : A<int64> {};\n\nvoid f() {\n",
            "    D d;\n    d.x = 1;\n}\n"
        ),
        concat!(
            "struct A1 { int32 a; };\nstruct C1 { int32 c; };\nstruct D : A1, C1 {};\n\n",
            "void f() {\n    D d;\n    d.a = 1;\n    d.c = 2;\n}\n"
        ),
        concat!("struct B { std::string s; };\nstruct D : B {};\n\nvoid f() {\n    D d;\n", "    d.s = \"a\";\n}\n"),
        concat!(
            "struct B { int32 m(int32 a) { return a; } };\nstruct D : B {};\n\nvoid f() {\n",
            "    D d;\n    int32 r = d.m(1);\n}\n"
        ),
        "struct B { int32 a, b; };\nstruct D : B {};\n\nvoid f() {\n    D d;\n    d.b = 1;\n}\n",
        concat!(
            "struct A { int32 size; };\nstruct C { int32 size() { return 1; } };\n",
            "struct D : A, C {};\nvoid f() {\n    D d;\n    d.size = 1;\n}\n"
        ),
    ]);
}

#[test]
fn local_used_before_declaration() {
    let cli = Cli::new();
    cli.rejected(
        "scope",
        &[
            (
                "int64 main() {\n    zq_local = 1;\n    int32 zq_local = 0;\n    return 0;\n}\n",
                2,
                "undefined symbol 'zq_local' - it is declared later in this block, at <stdin>:3",
            ),
            (
                "int64 main() {\n    int32 zq_a = zq_b;\n    int32 zq_b = 1;\n    return 0;\n}\n",
                2,
                "undefined symbol 'zq_b' - it is declared later in this block, at <stdin>:3",
            ),
            (
                concat!(
                    "int64 main() {\n    {\n        zq_c = 2;\n        int32 zq_c = 1;\n    }\n",
                    "    return 0;\n}\n"
                ),
                3,
                "undefined symbol 'zq_c' - it is declared later in this block, at <stdin>:4",
            ),
        ],
    );
    cli.accepted(&[
        concat!("int32 zq_g = 1;\n\nint64 main() {\n    zq_g = 2;\n    int32 zq_g = 0;\n", "    return 0;\n}\n"),
        "int32 f() {\n    return gx;\n}\n\nint32 gx = 1;\n",
        "int32 a = b;\nint32 b = 1;\n",
        concat!("int64 main() {\n    int32 r = later();\n    return 0;\n}\nint32 later() {\n", "    return 1;\n}\n"),
        concat!(
            "struct S {\n    int32 m() { return later_field + n(); }\n",
            "    int32 n() { return 1; }\n    int32 later_field;\n};\n"
        ),
        concat!(
            "int64 main() {\n    int32 zq = 1;\n    {\n        zq = 2;\n        int32 zq = 3;\n",
            "    }\n    return 0;\n}\n"
        ),
        concat!(
            "namespace N {\n    int32 zq_n = 1;\n    void f() {\n        zq_n = 2;\n",
            "        int32 zq_n = 0;\n    }\n}\n"
        ),
        concat!(
            "int64 main() {\n    auto l = [](int32 zq_x) { return zq_x; };\n",
            "    int32 zq_x = 1;\n    return 0;\n}\n"
        ),
        concat!(
            "int64 main() {\n    for (int32 zq_i = 0; zq_i < 2; zq_i++) { }\n",
            "    int32 zq_i = 0;\n    return 0;\n}\n"
        ),
        concat!(
            "int32 g(int32 a) {\n    return a;\n}\n\nvoid f() {\n",
            "    if (int32 v = g(1); v > 0) {\n        v = 2;\n    }\n    int32 v = 3;\n}\n"
        ),
        concat!(
            "int32 g(int32 a) {\n    return a;\n}\n\nvoid f() {\n    if (int32 w = g(2)) {\n",
            "    } else {\n        w = 3;\n    }\n    int32 w = 1;\n}\n"
        ),
        concat!(
            "int32 g(int32 a) {\n    return a;\n}\n\nvoid f() {\n",
            "    switch (int32 k = g(1); k) {\n    case 1: k = 2; break;\n    }\n",
            "    int32 k = 2;\n}\n"
        ),
        concat!(
            "int32 g(int32 a) {\n    return a;\n}\n\nvoid f() {\n    while (int32 n = g(0)) {\n",
            "        n = 1;\n    }\n    int32 n = 2;\n}\n"
        ),
        "enum Mode { idle, busy };\nvoid f() {\n    Mode md = idle;\n    int32 idle = 3;\n}\n",
    ]);
}

#[test]
fn unknown_lowercase_value() {
    let cli = Cli::new();
    cli.undeclared(
        concat!(
            "int32 f(int32 a) {\n    return a;\n}\n\nint64 main() {\n",
            "    int32 y = f(missing_unique);\n    return 0;\n}\n"
        ),
        &[(6, "undefined symbol 'missing_unique'")],
    );
    cli.undeclared(
        "int32 y = missing_unique;\n\nint64 main() {\n    return 0;\n}\n",
        &[(1, "undefined symbol 'missing_unique'")],
    );
    cli.undeclared(
        "int64 main() {\n    missing_unique;\n    return 0;\n}\n",
        &[(2, "undefined symbol 'missing_unique'")],
    );
    cli.undeclared(
        "int64 main() {\n    int32 y = missing_unique.size();\n    return 0;\n}\n",
        &[(2, "undefined symbol 'missing_unique'")],
    );
    cli.undeclared("int64 main() {\n    int64 k = x;\n    return 0;\n}\n", &[(2, "undefined symbol 'x'")]);
    cli.undeclared(
        "int64 main() {\n    int32 y = missing_unique + missing_unique();\n    return 0;\n}\n",
        &[(2, "undefined function 'missing_unique'")],
    );
    cli.rejected(
        "undeclared",
        &[("int32 h() {\n    return missing;\n}\nint64 main() {\n    return 0;\n}\n", 2, "`missing` is not declared")],
    );
    cli.undeclared("enum class Mode { fast, slow };\nint64 main() {\n    return 0;\n}\n", &[]);
    cli.undeclared("enum class Mode : uint8 { fast, slow };\nint64 main() {\n    return 0;\n}\n", &[]);
    cli.undeclared("enum class Mode { fast = 1, slow };\nint64 main() {\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!("int64 main() {\n    int32 a = 1;\n    decltype(a) b = a;\n    int32 c = b;\n", "    return 0;\n}\n"),
        &[],
    );
    cli.undeclared(
        concat!(
            "int32 g(int32 a) {\n    return a;\n}\nint64 main() {\n    decltype(g(1)) v = 0;\n",
            "    int32 c = v;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!("int32 (*handler)(int32) = nullptr;\nint64 main() {\n    auto h = handler;\n", "    return 0;\n}\n"),
        &[],
    );
    cli.undeclared(
        concat!("int32 call(int32 (*cb)(int32)) {\n    return cb(1);\n}\nint64 main() {\n", "    return 0;\n}\n"),
        &[],
    );
    cli.undeclared(
        concat!(
            "int64 main() {\n    std::map<std::string,int32> mp;\n",
            "    std::map<std::string,int32>::iterator it = mp.begin();\n    auto x = it;\n",
            "    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "template<typename T>\nstruct Outer { struct Inner { int32 v; }; };\n",
            "int64 main() {\n    Outer<int32>::Inner cell;\n    auto c = cell;\n    return 0;\n",
            "}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!("int64 main() {\n    std::array<int32, sizeof(int32)> buf;\n    auto b = buf;\n", "    return 0;\n}\n"),
        &[],
    );
    cli.undeclared(
        concat!(
            "template<typename T>\nvoid f(T t) {\n",
            "    typename T::value_type slot = t.front();\n    auto s = slot;\n}\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "template<typename... Ts>\nvoid f(Ts... rest) {\n    auto n = sizeof...(rest);\n}\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "void g2() {}\ntemplate<typename... Ts>\nvoid f(Ts&&... args) {\n    g2(args...);\n",
            "}\nint64 main() {\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared("int64 main() {\n    auto s = [](auto... xs) { return (xs + ...); };\n    return 0;\n}\n", &[]);
    cli.undeclared("struct { int32 x; } origin;\nint64 main() {\n    int32 v = origin.x;\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!(
            "struct Cfg { int32 a; } settings, *settings_ptr;\nint64 main() {\n",
            "    int32 v = settings.a;\n    auto p = settings_ptr;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "enum Mode { idle, busy } current_mode;\nint64 main() {\n",
            "    auto md = current_mode;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "enum class Mode { idle, busy };\nint64 main() {\n    using enum Mode;\n",
            "    Mode md = idle;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared("int64 main() {\n    int64 k = normal;\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!(
            "struct B {\n    int32 fld;\n};\nstruct D : B {\n    int32 m() { return fld; }\n",
            "};\nint64 main() {\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared("enum E { red, green };\nint64 main() {\n    int32 v = red;\n    return 0;\n}\n", &[]);
    cli.undeclared("int64 main() {\n    auto l = [cap = 1]() { return cap; };\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!(
            "int64 main() {\n    auto [first_b, second_b] = std::make_pair(1, 2);\n",
            "    int32 s = first_b;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared("int64 main() {\n    if (int32 cv = 1) { int32 w = cv; }\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!("template<int32 n_param>\nint32 g() {\n    return n_param;\n}\nint64 main() {\n", "    return 0;\n}\n"),
        &[],
    );
    cli.undeclared("#define my_value 3\nint64 main() {\n    int32 v = my_value;\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!(
            "namespace N {\n    int32 nv = 1;\n    int32 g() { return nv; }\n}\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared(
        concat!(
            "struct P { int32 px; int32 py; };\nint64 main() {\n    P p = {.px = 1, .py = 2};\n",
            "    return 0;\n}\n"
        ),
        &[],
    );
    cli.undeclared("int64 main() {\n    int64 p = 0;\n    void* h = null;\n    return 0;\n}\n", &[]);
    cli.undeclared("int64 main() {\n    goto done;\ndone:\n    return 0;\n}\n", &[]);
    cli.undeclared(
        concat!(
            "namespace N { int32 hidden_v = 1; }\nusing namespace N;\nint64 main() {\n",
            "    int32 v = hidden_v;\n    return 0;\n}\n"
        ),
        &[],
    );
    cli.rejected(
        "undeclared",
        &[("int32 g() {\n    return g_from_elsewhere + 1;\n}\n", 2, "undefined symbol 'g_from_elsewhere'")],
    );
    let found = cli.diagnostics(&[], "int32 g() {\n    return g_from_elsewhere + 1;\n}\n", 0);
    assert_eq!(found.len(), 1);
    assert_eq!(found[0]["rule"], "undeclared");
    assert_eq!(found[0]["line"], 2);
    assert_eq!(found[0]["message"], "`g_from_elsewhere` is not declared");
    assert_eq!(found[0]["severity"], "warning");
}

#[test]
fn old_false_positives() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "int32 f(int32 x) {\nagain:\n    if (x > 0) {\n        return x;\n    }\n    x++;\n",
            "    goto again;\n}\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "template<typename T>\nconcept Addable = requires(T a, T b) {\n    a + b;\n};\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        "void f() {\n    alignas(8) int32 x = 1;\n}\nint64 main() {\n    return 0;\n}\n",
        concat!(
            "namespace util {\n    int32 depth = 1;\n}\nusing util::depth;\nint32 f() {\n",
            "    return depth;\n}\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "namespace util {\n    int32 depth(int32 a) { return a; }\n}\nusing util::depth;\n",
            "int32 f() {\n    return depth(1);\n}\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "struct A {\n    int32 v;\n};\nusing Base = A;\nstruct D : Base {};\nvoid f() {\n",
            "    D d;\n    d.v = 1;\n}\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "struct A {\n    int32 v;\n};\ntypedef A Base;\nstruct D : Base {};\nvoid f() {\n",
            "    D d;\n    d.v = 1;\n}\nint64 main() {\n    return 0;\n}\n"
        ),
    ]);
    cli.rejected(
        "member",
        &[(
            concat!(
                "struct A {\n    int32 v;\n};\nusing Base = A;\nstruct D : Base {};\nvoid f() {\n",
                "    D d;\n    d.w = 1;\n}\nint64 main() {\n    return 0;\n}\n"
            ),
            8,
            "no field `w` on type `D`",
        )],
    );
}

#[test]
fn missing_body_of_selected_overload() {
    let cli = Cli::new();
    let message = "`level` is declared but never defined for these argument types";
    let choices = "int64 level(int32 key);\nint64 level(float64 key) { return 2; }\n";
    let pair = "int64 level(int32 key, int32 tag) { return tag; }\n";
    let call = "int64 main() { level(7); return 0; }";
    cli.undeclared(&format!("{choices}{pair}{call}"), &[(4, message)]);
    cli.undeclared(
        concat!(
            "int32 level(uint8 key, int32 tag = 2);\nint32 use(uint8 key) { return level(key); }\n",
            "int32 level(uint8 key, uint32 tag) { return 1; }\nint64 main() { return use(2); }",
        ),
        &[(2, message)],
    );
    cli.undeclared(&format!("{pair}{choices}{call}"), &[(4, message)]);
    cli.undeclared(&format!("{choices}{call}"), &[(3, message)]);
    cli.undeclared(
        "void level(int64 n);\nvoid use() { level(7); }\nvoid level(int32 n) { }\nint64 main() { return 0; }",
        &[(2, message)],
    );
    cli.undeclared(
        concat!(
            "void level(std::string s);\nvoid use() { level(\"a\"); }\n",
            "void level(const std::string& s) { }\nint64 main() { return 0; }",
        ),
        &[(2, message)],
    );
    cli.undeclared(
        concat!(
            "int64 level() { return 0; }\nint64 level(float64 x, int32 y, int32 z) { return y; }\n",
            "int64 level(int32 x, int32 y, int32 z);\nint64 level(int32 x) { return x; }\n",
            "int64 main() { level(3, 4, 5); return 0; }",
        ),
        &[(5, message)],
    );
    cli.accepted(&[
        &format!("{choices}{pair}int64 main() {{ level(2.5); level(7, 4); return 0; }}"),
        &format!("{choices}{pair}{call}\nusing Key = int32;\nint64 level(Key key) {{ return key; }}"),
        &format!("{choices}{pair}int64 main() {{ auto level = [](int32 k) {{ return k; }}; return level(7); }}"),
        &format!(
            "{choices}{pair}struct Row {{ int64 level(int32 k) {{ return k; }} }};\n\
             int64 main() {{ Row r; r.level(7); return 0; }}"
        ),
        &format!("{choices}{pair}int64 main() {{ sizeof(level(7)); return 0; }}"),
        &format!("{choices}{call}\nint64 level(int32 key, int32 tag = 1) {{ return tag; }}"),
        &format!("{choices}{pair}template<class T> int64 level(T key) {{ return 0; }}\n{call}"),
        &format!("{choices}{pair}int64 use(int64 value = level(7)) {{ return value; }}"),
        concat!(
            "int64 level(float64 key);\nint64 level(int32 key, int32 tag = 1) { return tag; }\n",
            "int64 main() { level(7); return 0; }",
        ),
    ]);
}

#[test]
fn assignment_after_parenthesized_declarator() {
    let cli = Cli::new();
    cli.undeclared(
        "int64 main() { float32 input = 2; int32 a(int32(input));\na = 3;\nreturn a; }",
        &[(2, "`a` names an enumerator, not a variable; it cannot be assigned to")],
    );
    cli.undeclared(
        "int64 main() { float32 input = 2; int32 count(int32(input));\ncount = 3; return 0; }",
        &[(2, "`count` is not declared")],
    );
    cli.undeclared(
        "int64 main() { float32 input = 2; int32 a(int32(input)); return 0;\na = 3; }",
        &[(2, "`a` is not declared")],
    );
    cli.accepted(&["int64 main() { float32 input = 2; int32 a(int32(input + 1)); a = 3; return a; }"]);
}

#[test]
fn a_shared_return_type_does_not_select_a_method_body() {
    let cli = Cli::new();
    let program = |methods: &str| {
        format!(
            "delegate int32 Fn(int32 x); struct Sink {{ {methods} }};\n\
             int64 main() {{ Sink s; s.send([](int32 x) -> int32 {{ return x; }}, 1); return 0; }}"
        )
    };
    let prototype = "void send(Fn f, int64 n);";
    let defined = "void send(int32 (*f)(int32), int32 n) {}";
    cli.accepted(&[
        &program(&format!("{prototype} {defined}")),
        &program(&format!("{defined} {prototype}")),
        &program(&format!("int32 send(Fn f, int64 n); {defined}")),
    ]);
    let methods = "struct Sink { void send(int32 n); void send(float64 n) {} };";
    for mode in MODES {
        cli.lint(mode, &program(prototype), error("undeclared"));
        cli.lint(mode, &format!("{methods} void f(Sink s) {{ s.send(1.0); }}"), Expect::default());
        let report = cli.lint(mode, &format!("{methods} void f(Sink s) {{ s.send(1); }}"), error("undeclared"));
        assert_eq!(report["findings"][0]["message"], "`send` is declared but never defined for these argument types");
    }
}

#[test]
fn field_lambda_unknown_types_keep_their_own_sites() {
    let cli = Cli::new();
    let method = "struct Frame { int64 value = []() -> int64 {
        struct Row { absent_t amount() { } };
        return 1;
    }(); };\n";
    let local = "struct View { int64 value = []() -> int64 {
        absent_t a;
        absent_t b = std::move(a);
        return 1;
    }(); };\n";
    let active = format!("int64 main() {{\n{local}View row; return 0; }}\n");
    let inactive = active.replace("View row;", "");
    let both = format!("{method}{active}");
    let result = "unknown type `absent_t`";
    let variables = "unknown type `absent_t` (1 more use in this file)";
    cli.undeclared(&both, &[(2, result), (7, variables)]);
    cli.undeclared(&both.replace('\n', " "), &[(1, result)]);
    cli.undeclared(&format!("{active}{method}"), &[(3, variables), (9, result)]);
    cli.undeclared(&format!("{method}{inactive}"), &[(2, result)]);
    cli.undeclared(&format!("{inactive}{method}"), &[(9, result)]);
    cli.undeclared(&inactive, &[]);
    cli.undeclared(&active, &[(3, variables)]);
    let unused = local.replace("View", "Unused");
    let mixed = format!("int64 main() {{\n{unused}{local}View row; return 0; }}");
    cli.undeclared(&mixed, &[(8, variables)]);
    cli.undeclared(&mixed.replace("View row;", ""), &[]);
    let together = "unknown type `absent_t` (3 more uses in this file)";
    cli.undeclared(&mixed.replace("View row;", "Unused data; View row;"), &[(3, together)]);
    cli.undeclared(&format!("absent_t x;\n{both}"), &[(1, together)]);
    cli.undeclared(&format!("using absent_t = int64;\n{both}"), &[]);
    cli.undeclared(&both.replace("b = std::move(a)", "b[2]"), &[(2, result)]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "absent_t"]].concat(), &both, Expect::default());
    }
}

#[test]
fn independent_link_demands() {
    let cli = Cli::new();
    let prototype = "int32 read_value();\n";
    let destructor = "struct Item { int32 value; ~Item(); };\n";
    let dispatch = "struct View { virtual int32 read(); int32 value; };\n";
    let address = "`read_value` has no address, because it is declared but never defined";
    for (body, free) in [
        ("void work() { return; @ }", true),
        ("void work() { auto f = [](auto x) { @ }; }", true),
        ("void work() { struct Inner { void run() { @ } }; }", false),
        ("struct Panel { property int32 size { get { @ return 1; } } };", false),
    ] {
        let program = |head: &str, local: &str| format!("{head}{}\n", body.replace('@', local));
        cli.rejected(
            "undeclared",
            &[
                (&program(prototype, "auto p = &read_value;"), 2, address),
                (&program(prototype, "int32 (*p)() = read_value;"), 2, address),
                (&program(destructor, "Item item;"), 2, "the destructor of `Item` is declared but never defined"),
            ],
        );
        let object = program(dispatch, "View v;");
        if free {
            let message = "the virtual method `read` of `View` is declared but never defined";
            cli.rejected("undeclared", &[(&object, 2, message)]);
        } else {
            cli.accepted(&[&object]);
        }
        cli.accepted(&[
            &program(prototype, "int64 n = sizeof(&read_value);"),
            &(program(prototype, "auto p = &read_value;") + "int32 read_value() { return 1; }\n"),
            &program(
                "int32 read_value(); int32 read_value(int32 x) { return x; }\n",
                "int32 (*p)(int32) = read_value;",
            ),
            &(program(destructor, "Item item;") + "Item::~Item() { }\n"),
            &(object.clone() + "int32 View::read() { return 1; }\n"),
            &program(destructor, "Item* p = nullptr;"),
            &program(dispatch, "View* p = nullptr;"),
        ]);
    }
    cli.accepted(&[
        &format!("{prototype}template<typename T> struct Shelf {{ void f() {{ auto p = &read_value; }} }};"),
        &format!("{destructor}void f() {{ if constexpr (false) {{ Item item; }} }}"),
        &format!("{dispatch}void f(View& view) {{ }}"),
    ]);
    for mode in MODES {
        cli.diagnostics(mode, &format!("{prototype}void work() {{ return; auto p = &read_value; }}"), 0);
    }
}

#[test]
fn lookup_constraint_names() {
    let cli = Cli::new();
    for condition in ["(std::readable<T>)", "(!std::readable<T>)", "(std::integral<T> && std::readable<T>)"] {
        let code = format!("template<class T>\nrequires {condition} void scan(T arg) {{ }}");
        cli.check_pair(&code, &code.replace("readable", "floating_point"), "undeclared", 2);
    }
    cli.accepted(&[
        "template<class T> requires std::readable<T> int64 scan(T arg);",
        "template<std::readable T> void scan(T arg) { }",
        "template<class T> requires (std::is_same_v<T, int32>) void scan(T arg) { }",
        "template<class T> requires requires(T arg) { arg.read(); } void scan(T arg) { }",
        "template<class T> requires (T::template check<T>) void scan(T arg) { }",
    ]);
}

#[test]
fn lookup_method_constraint() {
    let cli = Cli::new();
    for (method, use_it) in [
        ("void scan(T arg) requires std::readable<T> { }", "void run() { Reader<int32> item; }"),
        ("template<class U> requires std::readable<U> void scan(U arg) { }", ""),
    ] {
        let code = format!("template<class T> struct Reader {{\n{method}\n}}; {use_it}");
        cli.check_pair(&code, &code.replace("readable", "integral"), "undeclared", 2);
    }
}

#[test]
fn lookup_template_namespace_alias() {
    let cli = Cli::new();
    let head = "namespace layout { namespace data { struct Cell { int32 row; }; } }\nnamespace view { namespace grid = layout::data; }\n";
    let idle = format!("{head}template<class T> void draw(T t) {{\nview::grid::Cell c;\n}}");
    let code = format!("{idle} void run() {{ draw(3); }}");
    cli.check_pair(&code, &code.replace("view::grid", "layout::data"), "undeclared", 4);
    cli.accepted(&[
        &idle,
        &format!("{idle} void run() {{ if constexpr (false) {{ draw(3); }} }}"),
        &format!("{head}using Item = view::grid::Cell;"),
        &format!("{head}namespace cells = layout::data; template<class T> void draw(T t) {{ cells::Cell c; }}"),
        "namespace view { namespace grid { struct Cell { }; } } template<class T> void f() { view::grid::Cell c; }",
    ]);
}

#[test]
fn lookup_library_roles() {
    let cli = Cli::new();
    for (bad, good) in [("std::integral* p", "std::string* p"), ("std::integral<int32>* p", "std::is_const<int32>* p")]
    {
        let body = |decl: &str| format!("void scan() {{\n{decl} = nullptr;\n}}");
        cli.check_pair(&body(bad), &body(good), "undeclared", 2);
    }
    for (bad, good) in [
        ("std::abs<int32>::value", "std::abs(-3)"),
        ("std::max<int32>::value", "std::max<int32>(1, 2)"),
        ("std::integral<int32>::value", "std::integral<int32>"),
        ("std::is_same_v", "std::is_same_v<int32, int32>"),
        ("std::is_const<int32>", "std::is_const<int32>::value"),
        ("std::numeric_limits<int32>", "std::numeric_limits<int32>::is_signed"),
    ] {
        let body = |expr: &str| format!("void scan() {{\nbool ok = {expr};\n}}");
        cli.check_pair(&body(bad), &body(good), "undeclared", 2);
    }
    cli.accepted(&[
        "void scan() { std::numeric_limits<int32>* p = nullptr; }",
        "void scan() { auto m = std::numeric_limits<int32>::min(); }",
        "void scan() { if constexpr (false) { auto m = std::abs<int32>::value; } }",
        "void scan() { int32 x = 1; auto m = std::max(x, x); }",
    ]);
}

#[test]
fn lookup_local_type_role() {
    let cli = Cli::new();
    cli.check_pair(
        "namespace palette { enum Shade { dark }; } using namespace palette;\nvoid paint() { dark x = 1; }",
        "namespace palette { enum Shade { dark }; } using namespace palette;\nvoid paint() { Shade x = dark; }",
        "undeclared",
        2,
    );
    cli.check_pair(
        "struct Level { int32 n; };\nvoid read_level() { int32 Level = 2; Level item; }",
        "struct Level { int32 n; };\nvoid read_level() { int32 Level = 2; struct Level item; }",
        "undeclared",
        2,
    );
    cli.accepted(&["struct Level { }; void read_level() { Level item; int32 Level = 2; }"]);
}

#[test]
fn lookup_call_outside_argument_namespace() {
    let cli = Cli::new();
    let head = concat!(
        "namespace items { struct Row { int32 id; };\n",
        "template<class T> int32 inspect(T a) { return 0; } }\n",
        "struct Local { items::Row value; };\n",
    );
    for statement in [
        "items::Row a; (inspect)(a);",
        "Local a; inspect(a);",
        "items::Row a; auto wrap = [a]() { return 3; }; inspect(wrap);",
        "inspect(&items::Row::id);",
    ] {
        let code = format!("{head}void scan() {{ {statement} }}");
        let fixed = format!("{head}void scan() {{ {} }}", statement.replace("inspect", "items::inspect"));
        cli.check_pair(&code, &fixed, "undeclared", 4);
    }
    cli.accepted(&[
        &format!("{head}void scan() {{ items::Row a; inspect(a); }}"),
        &format!("{head}void scan() {{ using items::inspect; Local a; inspect(a); }}"),
        &format!("{head}void scan() {{ Local a; inspect(a); }} void inspect(Local a) {{ }}"),
        &format!("{head}void scan() {{ Local a; if constexpr (false) {{ inspect(a); }} }}"),
        &format!("{head}template<class T> void scan(T a) {{ inspect(a); }}"),
        &format!("{head}struct Child : items::Row {{ }}; void scan() {{ Child a; inspect(a); }}"),
    ]);
}

#[test]
fn lookup_global_call_collision() {
    let cli = Cli::new();
    let record = "struct Op { int32 operator()(int32 a, int32 b, int32 c, int32 d) const { return a; } }";
    for name in ["min", "lerp", "print", "sleep_ms"] {
        let code = format!("{record} {name};\nint32 scan() {{ return {name}(1, 2, 3, 4); }}");
        cli.check_pair(&code, &code.replace(name, "custom_op"), "undeclared", 2);
    }
    cli.accepted(&[
        &format!("{record}; int32 scan() {{ Op min; return min(1, 2, 3, 4); }}"),
        &format!("{record}; int32 scan() {{ std::pair<int32, Op> t; auto [k, min] = t; return min(1, 2, 3, 4); }}"),
        &format!("{record} min; void scan() {{ }}"),
    ]);
}

#[test]
fn lookup_rules_and_peers() {
    let cli = Cli::new();
    let bad = "void scan() { bool m = std::is_const<int32>; }";
    for mode in MODES {
        cli.lint(&[mode, &["--rules", "undeclared"]].concat(), bad, error("undeclared"));
        cli.lint(&[mode, &["--skip", "undeclared"]].concat(), bad, Expect::default());
        cli.lint(&[mode, &["--allow", "is_const"]].concat(), bad, Expect::default());
        cli.diagnostics(mode, bad, 0);
        for body in [
            "bool m = std::is_const<int32>; int32 n = missing_number;",
            "int32 n = missing_number; bool m = std::is_const<int32>;",
        ] {
            let source = entry(&format!("void scan() {{ {body} }}"));
            let findings = cli.diagnostics(mode, &source, 1);
            assert!(findings.iter().any(|d| d["message"].as_str().unwrap().contains("missing_number")));
        }
    }
}

#[test]
fn lookup_global_declarator() {
    let cli = Cli::new();
    for (before, after) in [("", ""), ("namespace rows {", "}"), ("namespace rows { namespace grid {", "} }")] {
        let code = format!("{before} struct Cell {{ }};\nstruct Sheet(Cell) {{ }}; {after}");
        cli.check_pair(&code, &code.replace("(Cell)", ": Cell"), "undeclared", 2);
    }
    cli.accepted(&[
        "struct Sheet; struct Cell { }; struct Sheet : Cell { };",
        "struct Sheet { }; struct Sheet cell { };",
    ]);
}

#[test]
fn lookup_global_type_roles() {
    let cli = Cli::new();
    for (bad, good) in [
        ("std::vector<vector<int32>> rows;", "std::vector<std::vector<int32>> rows;"),
        ("namespace items { ::string label; }", "namespace items { std::string label; }"),
        ("struct Value { }; max* item = new Value();", "struct Value { }; Value* item = new Value();"),
    ] {
        cli.check_pair(bad, good, "undeclared", 1);
    }
    cli.accepted(&[
        "using namespace std; std::vector<vector<int32>> rows;",
        "template<class T> void scan() { ::string s; }",
        "template<class T> struct Row { T value; }; std::vector<Row<int32>> rows;",
    ]);
}

#[test]
fn lookup_alias_type_demand() {
    let cli = Cli::new();
    let code = "using Lock = std::mutex;\nvoid enter() { Lock m; m.lock(); }";
    cli.check_pair(code, &code.replace("std::mutex", "mutex"), "undeclared", 2);
    cli.accepted(&[
        "using Lock = std::mutex;",
        "using Lock = std::mutex; void enter() { if constexpr (false) { Lock m; } }",
        "using Lock = std::mutex; void enter() { using Lock = int32; Lock m; }",
    ]);
}

#[test]
fn lookup_before_namespace_directive() {
    let cli = Cli::new();
    let head = "namespace values { int32 score_total = 1; }\n";
    let body = "template<class T> void scan(T a) { int32 n = score_total; }";
    let directive = "using namespace values;";
    cli.check_pair(&format!("{head}{body}\n{directive}"), &format!("{head}{directive}\n{body}"), "undeclared", 2);
    cli.accepted(&[
        &format!("{head}int32 score_total = 3; {body}\n{directive}"),
        &format!("{head}template<class T> void scan(T score_total) {{ int32 n = score_total; }}\n{directive}"),
    ]);
}

#[test]
fn lookup_braced_argument() {
    let cli = Cli::new();
    let code = concat!(
        "namespace chart { struct Pt { vec2 pos; }; int32 draw_point(const Pt& pt) { return 1; } }\n",
        "void scan() { int32 n = draw_point({vec2(0.0, 1.0)}); }",
    );
    cli.check_pair(code, &code.replace("= draw_point", "= chart::draw_point"), "undeclared", 2);
    cli.accepted(&[&code.replace("= draw_point({", "= draw_point(chart::Pt{")]);
}

#[test]
fn lookup_demanded_local_type() {
    let cli = Cli::new();
    let implicit = "template<class T> void walk(T a) { x row; }";
    let explicit = "template<class T> void show() { ::string label; }";
    let first = format!("{implicit}\nvoid run() {{ walk(1); }}");
    let second = format!("{explicit}\nvoid run() {{ show<int64>(); }}");
    cli.check_pair(&first, &first.replace("x row", "T row"), "undeclared", 1);
    cli.check_pair(&second, &second.replace("::string", "std::string"), "undeclared", 1);
    cli.accepted(&[
        implicit,
        explicit,
        &format!("{implicit} void run() {{ if constexpr (false) {{ walk(1); }} }}"),
        &format!("{explicit} void run() {{ bool ok = noexcept(show<int64>()); }}"),
        &first.replace("x row;", "if constexpr (false) { x row; }"),
        &format!("struct x {{ }}; {first}"),
        &format!("void walk(int32 n) {{ }} {first}"),
    ]);
}

#[test]
fn lookup_directive_after_function() {
    let cli = Cli::new();
    let body = "void line() { draw_line(vec2(), vec2(), color(), 1.0); }";
    let using = "using namespace render;";
    cli.check_pair(&format!("{body}\n{using}"), &format!("{using}\n{body}"), "undeclared", 1);
    cli.accepted(&[
        &format!("{}\n{using}", body.replace("draw_line", "render::draw_line")),
        &format!("void draw_line(vec2 a, vec2 b, color c, float64 d) {{ }}\n{body}\n{using}"),
    ]);
}

#[test]
fn lookup_same_line_declaration_and_assertion() {
    let cli = Cli::new();
    let global = "std::vector<vector<int32>> rows;";
    let peer = "void main() { static_assert(false); }";
    let message = "`vector` is not visible here - it is declared in namespace `std`";
    for mode in MODES {
        let selected = [mode, &["--rules", "undeclared,inference"]].concat();
        for (a, b) in [(global, peer), (peer, global)] {
            let joined = format!("{a} {b}");
            for flags in [selected.clone(), [mode, &["--rules", "inference,undeclared", "--allow", "std"]].concat()] {
                let results = cli.diagnostics(&flags, &joined, 1);
                assert_eq!(results.len(), 2, "{joined}: {results:?}");
                assert!(results.iter().all(|d| d["line"] == 1 && d["severity"] == "error"));
                assert!(results.iter().any(|d| d["rule"] == "undeclared" && d["message"] == message));
                assert!(results.iter().any(|d| d["rule"] == "inference" && d["message"] == "static assertion failed"));
                let split = cli.diagnostics(&flags, &format!("{a}\n{b}"), 1);
                assert_eq!(split.len(), 2);
                for (line, part) in [(1, a), (2, b)] {
                    let rule = if part == peer { "inference" } else { "undeclared" };
                    assert!(split.iter().any(|d| d["rule"] == rule && d["line"] == line));
                }
            }
            cli.lint(&[&selected[..], &["--allow", "vector"]].concat(), &joined, error("inference"));
            cli.lint(&[mode, &["--rules", "undeclared"]].concat(), &joined, error("undeclared"));
            cli.lint(&[mode, &["--rules", "inference"]].concat(), &joined, error("inference"));
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), &joined, error("constant"));
            let results = cli.diagnostics(mode, &joined, 1);
            assert_eq!(results.len(), 2);
            assert!(results.iter().any(|d| d["rule"] == "constant"));
            assert!(results.iter().any(|d| d["rule"] == "undeclared"));
        }
    }
}

#[test]
fn lookup_same_line_separate_scopes() {
    let cli = Cli::new();
    let global = "namespace rows { std::vector<vector<int32>> data; }";
    let local = "void read() { bool flag = std::is_const<int32>; }";
    for mode in MODES {
        let flags = [mode, &["--rules", "undeclared,inference"]].concat();
        for lookup in [global, local] {
            for peer in ["void main() { static_assert(false); }", "static_assert(false); void main() { }"] {
                for source in [format!("{lookup} {peer}"), format!("{peer} {lookup}")] {
                    let results = cli.diagnostics(&flags, &source, 1);
                    assert_eq!(results.len(), 2, "{source}: {results:?}");
                    assert!(results.iter().any(|d| d["rule"] == "undeclared"));
                    assert!(results.iter().any(|d| d["rule"] == "inference"));
                }
            }
        }
        let body = "void main() { bool ok = std::is_const<int32>; static_assert(false); }";
        let mixed = format!("{global} {body}");
        let results = cli.diagnostics(&flags, &mixed, 1);
        assert_eq!(results.iter().filter(|d| d["rule"] == "undeclared").count(), 2);
        assert_eq!(results.iter().filter(|d| d["rule"] == "inference").count(), 1);
    }
}

#[test]
fn lookup_allow_only_the_missing_name() {
    let cli = Cli::new();
    let data = "namespace data { struct Row { }; template<class T> void send(T n) { } }";
    let call = "struct A { }; void main() { A a; send(a); }";
    let alias = concat!(
        "namespace layout { namespace data { struct Cell { int32 row; }; } } ",
        "namespace view { namespace grid = layout::data; } ",
        "template<class T> void draw(T t) { view::grid::Cell c; } void main() { draw(3); }",
    );
    for (source, name, context) in [
        ("std::vector<vector<int32>> rows; void main() { }", "vector", "std"),
        (&format!("{data} {call}"), "send", "data"),
        (&format!("{data} {}", call.replace("send(a)", "(send)(a)")), "send", "data"),
        ("void main() { bool flag = std::max<int32>::value; }", "max", "value"),
        (alias, "grid", "view"),
        ("void main() { draw_line(vec2(), vec2(), color(), 1.0); } using namespace render;", "draw_line", "render"),
        (&format!("namespace data {{ void send(int32 n) {{ }} }} {call}"), "send", "data"),
    ] {
        for mode in MODES {
            let expected = cli.diagnostics(mode, source, 1);
            assert_eq!(expected.len(), 1);
            assert!(expected[0]["message"].as_str().unwrap().contains(name));
            for flags in [mode.to_vec(), [mode, &["--rules", "undeclared"]].concat()] {
                let context_only = [&flags[..], &["--allow", context]].concat();
                assert_eq!(cli.diagnostics(&context_only, source, 1), expected);
                cli.lint(&[&flags[..], &["--allow", name]].concat(), source, Expect::default());
                cli.lint(&[&context_only[..], &["--allow", name]].concat(), source, Expect::default());
            }
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), source, Expect::default());
        }
    }
}

#[test]
fn lookup_allow_same_spelling_in_another_role() {
    let cli = Cli::new();
    let first = "bool a = std::integral<int32>::value;";
    let second = "bool b = std::max<int32>::integral;";
    for mode in MODES {
        for body in [format!("{first} {second}"), format!("{second} {first}")] {
            let source = format!("void main() {{ {body} }}");
            let flags = [mode, &["--allow", "integral"]].concat();
            let report = cli.lint(&flags, &source, error("undeclared"));
            assert_eq!(report["findings"][0]["message"], "`std::max` does not name a scope for `integral`");
            cli.lint(&[&flags[..], &["--allow", "max"]].concat(), &source, Expect::default());
        }
    }
}

#[test]
fn visibility_global_call_excludes_argument_lookup() {
    let cli = Cli::new();
    let head = "namespace ink { struct Pen { }; void mark(Pen p) { } }\n";
    let call = "void draw() { ink::Pen p; ::mark(p); }";
    let bad = format!("{head}{call}");
    cli.check_pair(&bad, &bad.replace("::mark", "ink::mark"), "undeclared", 2);
    cli.accepted(&[
        &bad.replace("::mark", "mark"),
        &format!("{bad} void mark(ink::Pen p) {{ }}"),
        &format!("{head}using ink::mark; {call}"),
        &format!("{head}using namespace ink; {call}"),
        &format!("{head}namespace library = ink; void draw() {{ ink::Pen p; library::mark(p); }}"),
        &bad.replace("::mark(p);", "return; ::mark(p);"),
    ]);
    for mode in MODES {
        cli.diagnostics(mode, &bad, 0);
        cli.lint(&[mode, &["--allow", "ink"]].concat(), &bad, error("undeclared"));
        cli.lint(&[mode, &["--allow", "mark"]].concat(), &bad, Expect::default());
    }
}

#[test]
fn visibility_hidden_friend() {
    let cli = Cli::new();
    let head = "struct Note { friend int32 read_level(int32 n) { return n; } };\n";
    let call = "void read() { read_level(3); }";
    cli.check_pair(
        &format!("{head}{call}"),
        &format!("int32 read_level(int32 n) {{ return n; }}\n{call}"),
        "undeclared",
        2,
    );
    cli.accepted(&[
        "struct Note { friend void read_level(Note n) { } }; void run() { Note n; read_level(n); }",
        &format!("{head}void read_level(float64 x) {{ }} {call}"),
        &format!("{head}template<class T> void run(T n) {{ read_level(n); }}"),
    ]);
}

#[test]
fn visibility_library_call_roles() {
    let cli = Cli::new();
    for (name, repaired) in [
        ("integral", "bool ok = std::integral<int64>;"),
        ("is_const", "bool ok = std::is_const<int64>::value;"),
        ("numeric_limits", "int32 k = std::numeric_limits<int32>::max();"),
        ("nullopt", "std::optional<int32> n = std::nullopt;"),
    ] {
        let bad = format!("void run() {{\nstd::{name}(3); }}");
        cli.check_pair(&bad, &format!("void run() {{\n{repaired} }}"), "undeclared", 2);
        for mode in MODES {
            cli.lint(&[mode, &["--allow", "std"]].concat(), &bad, error("undeclared"));
            cli.lint(&[mode, &["--allow", name]].concat(), &bad, Expect::default());
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), &bad, Expect::default());
            cli.diagnostics(mode, &bad, 0);
        }
    }
    cli.accepted(&[
        "void run() { std::abs(3); std::string(\"name\"); }",
        "void run() { if constexpr (false) { std::is_const(3); } }",
        "[[noreturn]] void stop() { throw 1; } void main() { stop(); std::integral(1); }",
        "void run() { { return; } std::numeric_limits(1); }",
        "template<class T> void run(T n) { std::integral(3); }",
    ]);
}

#[test]
fn visibility_nested_library_call() {
    let cli = Cli::new();
    let bad = "template<class T> int64 probe(T n) { return 0; }\nvoid run() { std::vector<int64> xs;\nint64 n = probe(*std::min_element(xs.begin(), xs.end())); }";
    cli.check_pair(bad, &bad.replace("std::min_element(xs.begin(), xs.end())", "xs.begin()"), "undeclared", 3);
    cli.accepted(&[
        &bad.replace("int64 n = probe", "return; int64 n = probe"),
        &bad.replace("void run()", "template<class U> void run()"),
    ]);
}

#[test]
fn visibility_demanded_capture_names() {
    let cli = Cli::new();
    let run = "void run() { make_reader<int32>(); }";
    for (capture, repair) in [
        ("[id, id]()", "[id]()"),
        ("[id, &]()", "[&, id]()"),
        ("[&, &id]()", "[&]()"),
        ("[=, id]()", "[=]()"),
        ("[&id](int32 id)", "[&id](int32 other)"),
        ("[&id = 7]()", "[id = 7]()"),
        ("[&counter]()", "[]()"),
    ] {
        let decl = format!("int32 counter = 0; template<class T> void make_reader() {{ int32 id = 1;\nauto read = {capture} {{ return 1; }}; }}");
        let bad = format!("{decl}\n{run}");
        cli.check_pair(&bad, &bad.replace(capture, repair), "scope", 2);
        cli.accepted(&[
            &decl,
            &bad.replace("make_reader<int32>();", "return; make_reader<int32>();"),
            &bad.replace("make_reader<int32>();", "if constexpr (false) { make_reader<int32>(); }"),
            &bad.replace("make_reader<int32>();", "bool unused = noexcept(make_reader<int32>());"),
            &bad.replace("auto read", "return; auto read"),
        ]);
    }
    cli.accepted(&["template<class T> void fill(T n) { int32 x = 1; auto read = [x, x]() { }; } void fill(int32 n) { } void run() { fill(1); }"]);
}

#[test]
fn visibility_global_capture() {
    let cli = Cli::new();
    cli.check_pair("auto f = [this]() { };", "auto f = []() { };", "scope", 1);
    cli.accepted(&["struct View { void draw() { auto f = [this]() { }; } };"]);
}

#[test]
fn visibility_selected_default_limit() {
    let cli = Cli::new();
    let header = "void adjust(\nfloat64 bound = std::numeric_limits<float64>::max()) { }";
    let bad = format!("{header}\nvoid run() {{ adjust(); }}");
    cli.check_pair(&bad, &bad.replace("limits<float64>", "limits<int64>"), "undeclared", 2);
    cli.accepted(&[
        header,
        &bad.replace("adjust();", "adjust(1.0);"),
        &bad.replace("adjust();", "{ return; } adjust();"),
        &bad.replace("adjust();", "if constexpr (false) { adjust(); }"),
        &bad.replace("adjust();", "bool ok = noexcept(adjust());"),
        &bad.replace("void run()", "template<class T> void run()"),
        &bad.replace("void run() { adjust(); }", "void adjust(int32 n) { } void run() { adjust(3); }"),
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "numeric_limits"]].concat(), &bad, error("undeclared"));
        cli.lint(&[mode, &["--allow", "max"]].concat(), &bad, Expect::default());
    }
}

#[test]
fn visibility_receiver_in_default() {
    let cli = Cli::new();
    let header = "void save(int32 x) { } int64 height(int64 n = (x.size(), 2)) { return n; }";
    let bad = format!("{header}\nint64 run() {{ return height(); }}");
    cli.check_pair(&bad, &bad.replace("x.size()", "std::string().size()"), "undeclared", 1);
    cli.accepted(&[
        header,
        &bad.replace("height();", "height(3);"),
        &format!("std::string x; {bad}"),
        &format!("{bad} std::string x;"),
        &format!("namespace rows {{ std::string x; }} using namespace rows; {bad}"),
        &bad.replace("return height();", "return 1; return height();"),
    ]);
    for mode in MODES {
        let plain = bad.replace("void save(int32 x) { } ", "");
        cli.lint(mode, &plain, error("undeclared"));
        cli.lint(&[mode, &["--allow", "x"]].concat(), &bad, Expect::default());
        cli.lint(&[mode, &["--allow", "size"]].concat(), &bad, error("undeclared"));
    }
}

#[test]
fn visibility_called_template_namespace() {
    let cli = Cli::new();
    let decl = "template<class T> void record(T value) {\nlog::info(\"saved\"); }";
    let bad = format!("{decl}\nvoid run() {{ record(1); }}");
    cli.check_pair(&bad, &bad.replace("log::info", "println"), "undeclared", 2);
    cli.accepted(&[
        decl,
        &format!("struct log {{ static void info(std::string text) {{ }} }}; {bad}"),
        &bad.replace("record(1);", "if constexpr (false) { record(1); }"),
        &bad.replace("record(1);", "return; record(1);"),
        &bad.replace("record(1);", "bool skip = noexcept(record(1));"),
        &bad.replace("log::info", "return; log::info"),
    ]);
}

#[test]
fn visibility_same_line_and_mapping() {
    let cli = Cli::new();
    let first = "std::is_const(1);";
    let second = "std::integral(2);";
    for mode in MODES {
        let capture = concat!(
            "template<class T> void make_reader() { int32 x = 3; auto f = [x, x]() { }; } ",
            "void main() { make_reader<int32>(); static_assert(false); }",
        );
        let selected = [mode, &["--rules", "inference,scope"]].concat();
        let reports = cli.diagnostics(&selected, capture, 1);
        assert_eq!(reports.iter().filter(|d| d["rule"] == "scope").count(), 1);
        assert_eq!(reports.iter().filter(|d| d["rule"] == "inference").count(), 1);
        let flags = [mode, &["--rules", "undeclared"]].concat();
        for (a, b) in [(first, second), (second, first)] {
            let body = format!("void run() {{ {a} {b} }}");
            let findings = cli.diagnostics(&flags, &entry(&body), 1);
            assert_eq!(findings.len(), 2);
            let mixed = format!("void main() {{ {a} static_assert(false); {b} }}");
            let selected = [mode, &["--rules", "inference,undeclared"]].concat();
            let reports = cli.diagnostics(&selected, &mixed, 1);
            assert_eq!(reports.iter().filter(|d| d["rule"] == "undeclared").count(), 2);
            assert_eq!(reports.iter().filter(|d| d["rule"] == "inference").count(), 1);
            cli.write("roles.em", &format!("\n{body}\n"));
            cli.write("main.em", &format!("#include \"roles.em\"\n{MAIN}"));
            let allow = [&flags[..], &["--allow", "is_const"]].concat();
            let report = cli.main_file(&allow, error("undeclared"));
            let found = &report["findings"][0];
            assert_eq!(found["line"], 2);
            assert!(found["file"].as_str().unwrap().ends_with("roles.em"));
            assert!(found["message"].as_str().unwrap().contains("integral"));
        }
    }
}

#[test]
fn visibility_directive_alias_call() {
    let cli = Cli::new();
    let source = "namespace tools { namespace jobs { void start() { } } }\n";
    let alias = "namespace tasks { namespace worklist = tools::jobs; }\n";
    let head = format!("{source}{alias}");
    let body = "void run() { using namespace tasks; worklist::start(); }";
    let bad = format!("{head}{body}");
    cli.check_pair(&bad, &bad.replace("worklist::start", "tools::jobs::start"), "undeclared", 3);
    cli.accepted(&[
        &format!("{source}namespace worklist = tools::jobs; void run() {{ worklist::start(); }}"),
        &format!("{head}namespace tasks {{ void run() {{ worklist::start(); }} }}"),
        &format!("{head}void run() {{ using namespace tools::jobs; start(); }}"),
        &format!("{head}void run() {{ using namespace tasks; }}"),
        &bad.replace("void run()", "template<class T> void run()"),
        &bad.replace("using namespace tasks;", "return; using namespace tasks;"),
        &bad.replace("namespace worklist = tools::jobs;", "namespace worklist { void start() { } }"),
        &bad.replace("worklist", "queue"),
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "start"]].concat(), &bad, error("undeclared"));
        cli.lint(&[mode, &["--allow", "worklist"]].concat(), &bad, Expect::default());
    }
}

#[test]
fn visibility_returned_library_overload() {
    let cli = Cli::new();
    let bad = "void adjust() {\nreturn std::abs; }";
    cli.check_pair(bad, "void adjust() { std::abs(1); return; }", "undeclared", 2);
    cli.accepted(&[
        "int32 adjust() { return std::abs(1); }",
        "template<class T> void adjust() { return std::abs; }",
        "void adjust() { if constexpr (false) { return std::abs; } }",
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "std"]].concat(), bad, error("undeclared"));
        cli.lint(&[mode, &["--allow", "abs"]].concat(), bad, Expect::default());
    }
}

#[test]
fn lookup_instance_reach() {
    let cli = Cli::new();
    let first = "[[noreturn]] void halt() { throw 1; }";
    let body = "template<class T> void run(T t) { halt(); log::info(\"saved\"); }";
    let quiet = format!("{first}\n{body}\nvoid main() {{ run(1); }}");
    cli.accepted(&[&quiet, &quiet.replace("halt();", "{ halt(); }"), &quiet.replace("halt();", "return;")]);
    cli.check_pair(&quiet.replace("[[noreturn]]", ""), &quiet, "undeclared", 2);
    let first = "[[noreturn]] void halt(int32 n) { throw n; } void halt(bool b) {}";
    let body = body.replace("halt();", "halt(t);");
    let source = |calls: &str| format!("{first}\n{body}\nvoid main() {{ {calls} }}");
    cli.accepted(&[
        &source("run(1);"),
        &source("run(1); return; run(true);"),
        &source("bool b = noexcept(run(true)); run(1);"),
        &source("run(1); if constexpr (false) { run(true); }"),
    ]);
    for live in [
        source("run(true);"),
        source("run(1); run(true);"),
        source("run(true); run(1);"),
        source("run(1);").replace("halt(t); log::info(\"saved\");", "log::info(\"saved\"); halt(t);"),
    ] {
        cli.rejected("undeclared", &[(&live, 2, "`log` is a function, not a namespace")]);
        for mode in MODES {
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), &live, Expect::default());
        }
    }
}

#[test]
fn called_value_hides_free_functions() {
    let cli = Cli::new();
    let head = "void f(int32 a = 1) { }\ndelegate void Done();";
    for body in [
        "struct U { Done f; void b() { f(); } };",
        "struct U { void b() { f(); } Done f; };",
        "struct B { Done f; }; struct U : B { void b() { f(); } };",
        "struct U { Done f; void b() { auto g = [this]() { f(); }; g(); } };",
        "void g(Done f) { f(); }",
        "namespace M { Done f; void g() { f(); } }",
    ] {
        let good = format!("{head}\n{body}");
        cli.check_pair(&good.replace(" f(); }", " f(1); }"), &good, "arity", 3);
    }
    let space = "namespace M { struct A { int32 v; }; void f(A a, int32 b = 1) { } }";
    let pointer = format!("{space}\nstruct U {{ void (*f)(M::A); void b(M::A a) {{ f(a); }} }};");
    cli.check_pair(&pointer.replace("f(a);", "f(a, 2);"), &pointer, "arity", 2);
    let twice = "void f(int32 a, int32 b = 1) { } void f(int32 a, float32 b = 1.0f) { }\nvoid g() { f(1); }";
    cli.check_pair(twice, &twice.replace("f(1);", "f(1, 2);"), "call-type", 2);
}

#[test]
fn names_added_to_an_opened_library_namespace() {
    let cli = Cli::new();
    let source = |members: &str, body: &str| {
        format!("using namespace std;\nnamespace std {{ {members} }}\nvoid g() {{ {body} }}")
    };
    let function = "int64 zork(int64 a) { return a; }";
    cli.accepted(&[
        &source(function, "zork(1); std::zork(1);"),
        &source(&format!("namespace part {{ {function} }}"), "part::zork(1);"),
        &source("const int64 zork = 3;", "int64 a = zork;"),
        &source("template<class T> T zork(T a) { return a; }", "zork(1);"),
        &source("enum zork { za, zb };", "zork z = za;"),
        &source("struct zork { int64 v; }; int64 max(zork a, zork b) { return 1; }", "zork z; max(z, z); max(1, 2);"),
        &format!("using namespace std;\n{}", source(function, "zork(1);")),
        &format!("using namespace std;\nvoid g() {{ zork(1); }}\nnamespace std {{ {function} }}"),
    ]);
    cli.check_pair(&source(function, "zork();"), &source(function, "zork(1);"), "arity", 3);
    cli.check_pair(&source(function, "zerk(1);"), &source(function, "zork(1);"), "undeclared", 3);
    let class = source("struct zork { int64 a; };", "zork z; z.b = 1;");
    cli.check_pair(&class, &class.replace("z.b", "z.a"), "member", 3);
    let local = format!("void h() {{ using namespace std; }}\nnamespace std {{ {function} }}\nvoid g() {{ zork(1); }}");
    cli.check_pair(&local, &local.replace("{ zork", "{ std::zork"), "undeclared", 3);
}

const UNUSED_CONSTRUCTOR: &str = "struct box { box(int32 a = nope()) { } };\n";
const UNUSED_CLASS: &str = "template<typename T> struct box { int64 v = []() -> int64 { return next_slot(2); }(); };\n";
const UNUSED_FUNCTION: &str = "template<typename T> int64 box(const T& x) { struct mark_t { int64 first = next_slot(2); }; mark_t m; return 1; }\n";
const UNUSED_ATTRIBUTE: &str = "template<typename T> void box() { [[packd]] struct S {}; }\n";
const UNUSED_USING: &str = "namespace real_n { } template<typename T> void box(T x) { using real_n::thing; }\n";

#[test]
fn a_namesake_does_not_use_dead_code() {
    let cli = Cli::new();
    for dead in [UNUSED_CONSTRUCTOR, UNUSED_CLASS, UNUSED_FUNCTION, UNUSED_ATTRIBUTE, UNUSED_USING] {
        for near in [
            "",
            "struct U { void box() { } };\n",
            "struct U { void box() { } };\nvoid g(U u) { u.box(); }\n",
            "struct U { void box() { } void bump() { box(); } };\n",
            "struct U { static void box() { } };\nvoid g() { U::box(); }\n",
            "struct U { void box() { } };\nstruct V : U { void bump() { box(); } };\n",
            "namespace N { void box() { } void h() { box(); } }\n",
            "namespace N { void box() { } }\nvoid g() { N::box(); }\n",
            "namespace N { void box() { } }\nvoid g() { using N::box; box(); }\n",
            "namespace N { using box = int32; void h() { box a = box(1); } }\n",
            "void g(int32 (*box)()) { box(); }\n",
            "void g() { for (int32 box = 0; box < 3; box++) { } }\n",
            "bool g(int32 box) { return box < 3; }\n",
            "void g() { auto box = [](int32 q) { return q; }; box(1); }\n",
            "void g(int32 box) { auto f = [box]() { return box < 3; }; f(); }\n",
            "struct U { int32 box; U() : box(1) { } };\nvoid g() { U u; }\n",
            "struct U { struct box { int32 k = 0; }; box f; void bump() { box b; box(); } };\n",
            "void g() { struct box { int32 k = 0; }; box b; box(); }\n",
        ] {
            cli.accepted(&[&format!("{dead}{near}")]);
        }
    }
}

#[test]
fn a_library_method_is_no_use_of_a_namesake() {
    let cli = Cli::new();
    let row = "template<typename T> struct Row { T x; void clear() { struct mark_t { int64 first = next_slot(2); }; mark_t m; } };\n";
    let message = "undefined function 'next_slot'";
    cli.accepted(&[&format!("{row}void g() {{ Row<int32> r; std::vector<int32> v; v.clear(); }}\n")]);
    for use_ in ["r.clear();", "std::vector<int32> v; v.clear(); r.clear();", "auto p = &r; p->clear();"] {
        cli.rejected("undeclared", &[(&format!("{row}void g() {{ Row<int32> r; {use_} }}\n"), 1, message)]);
    }
}

#[test]
fn a_use_beside_a_namesake_still_counts() {
    let cli = Cli::new();
    let near = "struct U { void box() { } void bump() { box(); } };\nbool g(int32 box) { return box < 3; }\n";
    let (nope, slot) = ("undefined function 'nope'", "undefined function 'next_slot'");
    let using = "`thing` is not declared there, so `using` has nothing to bring in";
    for (rule, dead, message, uses) in [
        (
            "undeclared",
            UNUSED_CONSTRUCTOR,
            nope,
            &[
                "void h() { box b; }",
                "void h() { box b{}; }",
                "void h() { box(); }",
                "void h() { ::box(); }",
                "void h() { auto b = new box(); }",
                "struct W { using box = ::box; };\nvoid h() { W::box(); }",
                "struct D : box { D() : box() { } };\nvoid h() { D d; }",
            ][..],
        ),
        (
            "undeclared",
            UNUSED_CLASS,
            slot,
            &[
                "void h() { box<int32> b; }",
                "void h() { auto b = new box<int32>(); }",
                "template<typename T> using A = box<T>;\nvoid h() { A<int32> a; }",
                "struct D : box<int32> { };\nvoid h() { D d; }",
            ],
        ),
        (
            "undeclared",
            UNUSED_FUNCTION,
            slot,
            &[
                "void h() { box(1); }",
                "void h() { box<int32>(1); }",
                "void h() { ::box(1); }",
                "template<typename T> void each(T x) { box(x); }\nvoid h() { each(1); }",
            ],
        ),
        ("undeclared", UNUSED_USING, using, &["void h() { box(1); }", "void h() { ::box(1); }"]),
    ] {
        for use_ in uses {
            cli.rejected(rule, &[(&format!("{dead}{near}{use_}\n"), 1, message)]);
        }
    }
    for (dead, call, message) in [(UNUSED_CONSTRUCTOR, "box()", nope), (UNUSED_FUNCTION, "box(1)", slot)] {
        let dead = format!("namespace K {{ {} }}\n{near}", dead.trim_end());
        for use_ in [
            format!("void h() {{ K::{call}; }}\n"),
            format!("void h() {{ using K::box; {call}; }}\n"),
            format!("using namespace K;\nvoid h() {{ {call}; }}\n"),
        ] {
            cli.rejected("undeclared", &[(&format!("{dead}{use_}"), 1, message)]);
        }
    }
}

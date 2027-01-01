use super::*;

#[test]
fn unreachable_break() {
    let cli = Cli::new();
    let message = "control reaches the end of `f` without a `return`, and it returns a value";
    cli.accepted(&[
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n    case 0: return 2; break;\n",
            "    default: return 3;\n    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n    case 0: { return 1; } break;\n",
            "    default: return 3; break;\n    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n",
            "    case 0: if (n) return 1; else return 2; break;\n    default: return 3;\n",
            "    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n    case 0: return 1;\n",
            "    default: throw \"x\"; break;\n    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n    case 0:\n",
            "        switch (n) { case 1: return 1; default: return 2; }\n        break;\n",
            "    default: return 3;\n    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    switch (n) {\n    case 0: while (true) { n++; } break;\n",
            "    default: return 3;\n    }\n}\n"
        ),
        "int64 f(int64 n) {\n    while (true) { return n; break; }\n}\n",
        concat!(
            "int64 f(int64 n) {\n    while (true) {\n",
            "        if (n > 3) { n = 0; continue; break; }\n        n++;\n    }\n}\n"
        ),
        concat!(
            "int64 f(int64 n) {\n    for (;;)\n",
            "        switch (n) { case 0: return 1; default: n--; break; }\n}\n"
        ),
        "int64 f(int64 n) {\n    for (;;) while (n > 0) { if (n == 1) break; n--; }\n}\n",
        concat!("int64 f(int64 n) {\n", "    while (true) for (int64 i = 0; i < n; i++) if (i > 2) break;\n}\n"),
        concat!(
            "int64 f(int64 n) {\n    if (n > 0)\n",
            "        for (;;) switch (n) { default: n--; break; }\n    else\n",
            "        return 2;\n}\n"
        ),
    ]);
    cli.rejected(
        "return",
        &[
            (
                concat!(
                    "int64 f(int64 n) {\n    switch (n) {\n    case 0: n++; break;\n",
                    "    default: return 3;\n    }\n}\n"
                ),
                1,
                message,
            ),
            (
                concat!(
                    "int64 f(int64 n) {\n    switch (n) {\n    case 0: if (n) return 1; break;\n",
                    "    default: return 3;\n    }\n}\n"
                ),
                1,
                message,
            ),
            (
                concat!(
                    "int64 f(int64 n) {\n    switch (n) {\n    case 0:\n",
                    "        switch (n) { case 1: return 1; default: break; }\n        break;\n",
                    "    default: return 3;\n    }\n}\n"
                ),
                1,
                message,
            ),
            ("int64 f(int64 n) {\n    while (true) { if (n > 3) break; n++; }\n}\n", 1, message),
            ("int64 f(int64 n) {\n    for (;;)\n        if (n > 3) break;\n        else n++;\n}\n", 1, message),
        ],
    );
}

#[test]
fn main_may_end_without_return() {
    let cli = Cli::new();
    cli.accepted(&[
        "int64 main() {\n    for (int64 k = 0; k < 2; k++)\n        println(\"x\");\n}\n",
        "std::string main() {\n    for (int64 k = 0; k < 2; k++)\n        println(\"x\");\n}\n",
        "int64 main() {\n    println(\"x\");\n}\n",
        concat!(
            "struct S { int64 v; };\nint64 main() {\n    int64 n = 1;\n    if (n == 2)\n",
            "        return 1;\n}\n"
        ),
        concat!(
            "int64 main() {\n    int64 n = 1;\n    switch (n) {\n    case 0: return 1;\n",
            "    default: break;\n    }\n}\n"
        ),
    ]);
    cli.rejected(
        "return",
        &[
            (
                concat!(
                    "int64 other() {\n    for (int64 k = 0; k < 2; k++)\n        println(\"x\");\n}\n\n",
                    "int64 main() {\n    return 0;\n}\n"
                ),
                1,
                "control reaches the end of `other` without a `return`, and it returns a value",
            ),
            (
                concat!(
                    "namespace n {\nint64 main() {\n    for (int64 k = 0; k < 2; k++)\n",
                    "        println(\"x\");\n}\n}\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                "control reaches the end of `main` without a `return`, and it returns a value",
            ),
            (
                concat!(
                    "struct S {\nint64 main() {\n    for (int64 k = 0; k < 2; k++)\n",
                    "        println(\"x\");\n}\n};\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                "control reaches the end of `main` without a `return`, and it returns a value",
            ),
            ("int64 main() {\n    return;\n}\n", 2, "non-void function `main` must return a value"),
        ],
    );
}

#[test]
fn binding_is_not_a_use() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "void f(std::map<int32, int32>& table) {\n    for (auto& [key, val] : table) {\n",
            "        val = key;\n    }\n    int32 key = 0;\n}\n"
        ),
        concat!(
            "void f(std::map<int32, int32>& table) {\n    int32 sum = 0;\n",
            "    for (auto& [key, val] : table)\n        sum += key;\n    int32 key = sum;\n}\n"
        ),
        concat!(
            "(int32, bool) parse(int32 a) {\n    return (a, true);\n}\nvoid f() {\n",
            "    if (auto [val, ok] = parse(1); ok) {\n        val = 2;\n    }\n",
            "    bool ok = false;\n}\n"
        ),
        concat!(
            "int32 helper(int32 depth) {\n    return depth;\n}\nvoid f() {\n",
            "    int32 helper(int32 depth);\n    int32 depth = 1;\n}\n"
        ),
        "void f() {\n    int32 (*cb)(int32 depth) = nullptr;\n    int32 depth = 1;\n}\n",
        concat!(
            "void f() {\n    auto l = [](int32 h) mutable noexcept -> int32 { return h; };\n",
            "    int32 h = l(1);\n}\n"
        ),
        concat!("void f() {\n    auto l = [](int32 h) -> decltype(h) { return h; };\n", "    int32 h = l(1);\n}\n"),
        concat!(
            "int64 f(int64 n) {\n    if (n > 0) goto done;\n    n++;\ndone:\n",
            "    int64 done = n;\n    return done;\n}\n"
        ),
    ]);
    cli.rejected(
        "scope",
        &[
            (
                concat!(
                    "void f(std::map<int32, int32>& table) {\n    int32 sum = key;\n",
                    "    int32 key = 0;\n    for (auto& [k2, val] : table) {\n        val = k2;\n",
                    "    }\n}\n"
                ),
                2,
                "undefined symbol 'key' - it is declared later in this block, at <stdin>:3",
            ),
            (
                concat!(
                    "int64 f(int64 n) {\n    if (n > 0) goto out;\n    n = done;\nout:\n",
                    "    int64 done = n;\n    return done;\n}\n"
                ),
                3,
                "undefined symbol 'done' - it is declared later in this block, at <stdin>:5",
            ),
            (
                concat!(
                    "void f() {\n    auto l = [](int32 h) mutable noexcept -> int32 { return h; };\n",
                    "    int32 k = l(w);\n    int32 w = 1;\n}\n"
                ),
                3,
                "undefined symbol 'w' - it is declared later in this block, at <stdin>:4",
            ),
        ],
    );
}

#[test]
fn scoped_enum_names() {
    let cli = Cli::new();
    cli.accepted(&[
        "enum class A { x1, x2 };\nenum class B : uint8 { y1 };\n",
        "namespace n {\n    enum class A { x1, x2 };\n    enum class B : uint8 { y1 };\n}\n",
        concat!(
            "namespace n {\n    enum class A { x1, x2 };\n}\nnamespace n {\n",
            "    enum class B : uint8 { y1 };\n}\n"
        ),
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                "enum class A { x1, x2 };\nenum class A : uint8 { y1 };\n",
                2,
                "redefinition of struct/class 'A' (first declared at <stdin>:1)",
            ),
            (
                concat!(
                    "namespace n {\n    enum class A { x1, x2 };\n}\nnamespace n {\n",
                    "    enum class A : uint8 { y1 };\n}\n"
                ),
                5,
                "redefinition of struct/class 'A' (first declared at <stdin>:2)",
            ),
        ],
    );
    cli.accepted(&[
        "enum struct A { x1, x2 };\nenum struct B : uint8 { y1 };\n",
        "namespace n {\n    enum struct A { x1, x2 };\n    enum struct B : uint8 { y1 };\n}\n",
        concat!(
            "namespace n {\n    enum struct A { x1, x2 };\n}\nnamespace n {\n",
            "    enum struct B : uint8 { y1 };\n}\n"
        ),
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                "enum struct A { x1, x2 };\nenum struct A : uint8 { y1 };\n",
                2,
                "redefinition of struct/class 'A' (first declared at <stdin>:1)",
            ),
            (
                concat!(
                    "namespace n {\n    enum struct A { x1, x2 };\n}\nnamespace n {\n",
                    "    enum struct A : uint8 { y1 };\n}\n"
                ),
                5,
                "redefinition of struct/class 'A' (first declared at <stdin>:2)",
            ),
        ],
    );
}

#[test]
fn repeated_declarations() {
    let cli = Cli::new();
    cli.accepted(&[
        "int32 g(int32 a);\nint32 g(int32 b);\nint32 g(int32 a) { return a; }\n",
        concat!(
            "namespace n {\n    int32 g(int32 a);\n    int32 g(int32 a);\n",
            "    int32 g(int32 a) { return a; }\n}\n"
        ),
        "struct Node;\nstruct Node;\nstruct Node { int32 v; };\n",
        "class Node;\nclass Node { public: int32 v; };\n",
        "namespace n {\n    struct Node;\n    struct Node { int32 v; };\n}\n",
        "using t = int32;\nusing t = int32;\n",
        "using a = int32;\nusing t = int32;\nusing t = a;\n",
        "namespace n {\n    using t = int32;\n}\nnamespace m {\n    using t = float32;\n}\n",
        concat!(
            "struct C {\n    int32 v;\n    C(int32 a) { v = a; }\n};\nnamespace n {\n",
            "    C c(1);\n}\nnamespace m {\n    C c(2);\n}\n"
        ),
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                "struct Node;\nstruct Node { int32 v; };\nstruct Node { int32 v; };\n",
                3,
                "redefinition of struct/class 'Node' (first declared at <stdin>:2)",
            ),
            (
                "int32 g(int32 a);\nfloat32 g(int32 a);\nint32 g(int32 a) { return a; }\n",
                2,
                concat!(
                    "`g` is already declared at <stdin>:1 with the same parameter types, so this ",
                    "declaration redeclares it"
                ),
            ),
            (
                "using t = int32;\nusing t = float32;\n",
                2,
                "redefinition of struct/class 't' (first declared at <stdin>:1)",
            ),
            (
                "namespace n {\n    using t = int32;\n}\nnamespace n {\n    using t = float32;\n}\n",
                5,
                "redefinition of struct/class 't' (first declared at <stdin>:2)",
            ),
            (
                concat!(
                    "struct C {\n    int32 v;\n    C(int32 a) { v = a; }\n};\nnamespace n {\n",
                    "    C c(1);\n}\nnamespace n {\n    C c(2);\n}\n"
                ),
                9,
                "redefinition of c (first declared at <stdin>:6)",
            ),
        ],
    );
    cli.write("a.em", "#pragma once\nint32 g(int32 a);\nstruct Node;\n");
    cli.write("b.em", "#pragma once\nint32 g(int32 a);\nstruct Node;\n");
    cli.write(
        "main.em",
        concat!(
            "#include \"a.em\"\n#include \"b.em\"\nstruct Node { int32 v; };\n",
            "int32 g(int32 a) { return a; }\n"
        ),
    );
    for mode in MODES {
        cli.main_file(mode, Expect::default());
    }
}

#[test]
fn local_hides_ambiguous_member() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct L { int32 v; };\nstruct R { int32 v; };\nstruct D : L, R {\n",
                "    int32 m(std::vector<int32> xs, L* u) {\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("        auto v = 5; return v;\n    }\n};\n"),
        &program("        int32 a = 1, v = 2; return v;\n    }\n};\n"),
        &program("        int32 s = 0; for (auto v : xs) s += v; return s;\n    }\n};\n"),
        &program("        int32 k = 1; const auto &v = k; return v;\n    }\n};\n"),
        &program("        auto [v, w] = std::make_pair(1, 2); return v;\n    }\n};\n"),
        &program("        L *v = u; return v->v;\n    }\n};\n"),
        &program("        int32 k = 1; auto l = [v = k]() { return v; }; return l();\n    }\n};\n"),
        &program("        auto l = [](auto v) { return v; }; return l(1);\n    }\n};\n"),
        &program("        auto v = [](int32 n) { return n; }; return v(1);\n    }\n};\n"),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program("        return v;\n    }\n};\n"),
                5,
                "`this->v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                &program("        auto w = v; return w;\n    }\n};\n"),
                5,
                "`this->v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                &program("        return this->v;\n    }\n};\n"),
                5,
                "`this->v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
        ],
    );
}

#[test]
fn inherited_member_lookup() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct B {\n    int32 n;\n    int32 (*cb)(int32);\n",
                "    int32 step(int32 k) { return k; }\n    int32 opt(int32 k = 1) { return k; }\n",
                "    int32 two(int32 a) { return a; }\n",
                "    int32 two(int32 a, int32 b) { return a + b; }\n",
                "    int32 flag(bool k) { return 1; }\n",
                "    int32 text(std::string k) { return 1; }\n};\nstruct D : B {};\nvoid f(D d) {\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("    d.step(1);\n}\n"),
        &program("    d.opt(); d.opt(2);\n}\n"),
        &program("    d.two(1); d.two(1, 2);\n}\n"),
        &program("    d.cb(1);\n}\n"),
        &program("    d.flag(\"a\");\n}\n"),
        &program("    d.text(\"a\");\n}\n"),
        &program("    d.step(d.n);\n}\n"),
        concat!(
            "namespace ns {\n    struct W { int32 id; int32 go(int32 k = 0) { return k; } };\n",
            "}\nstruct D : ns::W {};\nvoid f(D d) {\n    d.id = 1;\n}\n"
        ),
        concat!(
            "namespace ns {\n    struct W { int32 id; int32 go(int32 k = 0) { return k; } };\n",
            "}\nusing NW = ns::W;\nstruct D : NW {};\nvoid f(D d) {\n    d.id = 1;\n}\n"
        ),
        concat!(
            "template<typename T>\nstruct A { T id; };\nusing AI = A<int32>;\n",
            "struct D : AI {};\nvoid f(D d) {\n    d.id = 1;\n}\n"
        ),
        concat!(
            "struct W { int32 id; int32 go(int32 k = 0) { return k; } };\nusing W1 = W;\n",
            "using W2 = W1;\nstruct D : W2 {};\nvoid f(D d) {\n    d.id = 1;\n}\n"
        ),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program("    d.step(1, 2, 3);\n}\n"),
                13,
                "D.step() expects 1 argument(s), got 3 (declared at <stdin>:4)",
            ),
            (&program("    d.step();\n}\n"), 13, "D.step() expects 1 argument(s), got 0 (declared at <stdin>:4)"),
            (
                &program("    d.opt(1, 2);\n}\n"),
                13,
                "D.opt() expects 0 to 1 argument(s), got 2 (declared at <stdin>:5)",
            ),
            (
                &program("    d.step(\"s\");\n}\n"),
                13,
                concat!(
                    "D.step() arg 1: cannot pass a string literal where `int32` is expected ",
                    "(declared at <stdin>:4)"
                ),
            ),
            (
                &program("    d.text(5);\n}\n"),
                13,
                concat!(
                    "D.text() arg 1: cannot pass a number where `std::string` is expected ",
                    "(declared at <stdin>:9)"
                ),
            ),
            (&program("    d.nope();\n}\n"), 13, "no method `nope()` on type `D`"),
            (
                concat!(
                    "struct W { int32 id; int32 go(int32 k = 0) { return k; } };\nusing W1 = W;\n",
                    "using W2 = W1;\nstruct D : W2 {};\nvoid f(D d) {\n    d.ix = 1;\n}\n"
                ),
                6,
                "no field `ix` on type `D`",
            ),
        ],
    );
}

#[test]
fn wrapped_receiver() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct S {\n    int32 x;\n    int32 y;\n    S() {}\n    int32 go() { return 1; }\n",
                "};\nint32 g(int32 a, int32 b) {\n    return a + b;\n}\n",
                "void f(S b, std::vector<S> v, std::vector<std::string> w) {\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("    int64 r = b\n        .x;\n}\n"),
        &program("    b\n        .go();\n}\n"),
        &program("    int64 n = w[0]\n        .size();\n}\n"),
        &program("    v[0]\n        .go();\n}\n"),
        &program("    int32 r = g(\n        b\n        .x,\n        b\n        .y);\n}\n"),
        &program(concat!(
            "    if (b.x > 1)\n        b\n            .go();\n    else\n        b\n",
            "            .go();\n}\n"
        )),
        &program("    int32 r = b.x > 1 ? b\n        .x : b\n        .y;\n}\n"),
    ]);
    cli.rejected(
        "stmt",
        &[
            (&program("    S t\n        .go();\n}\n"), 12, "expected ; got ."),
            (&program("    static S t\n        .go();\n}\n"), 12, "expected ; got ."),
            (&program("    int32 a = 1, t\n        .go();\n}\n"), 12, "expected ; got ."),
            (&program("    std::vector<int32> k\n        .size();\n}\n"), 12, "expected ; got ."),
        ],
    );
}

#[test]
fn east_const_declarators() {
    let cli = Cli::new();
    cli.accepted(&[
        "int64 main() {\n    int64 const a = 4, b = a;\n    int64 c = b;\n    return 0;\n}\n",
        "int64 const a = 4, b = a;\nint64 main() {\n    int64 c = b;\n    return 0;\n}\n",
        concat!("int64 main() {\n    static int64 const a = 4, b = a;\n    int64 c = b;\n", "    return 0;\n}\n"),
    ]);
    cli.undeclared(
        concat!("int64 main() {\n    int64 const a = 4, b = missing_one;\n    int64 c = b;\n", "    return 0;\n}\n"),
        &[(2, "undefined symbol 'missing_one'")],
    );
}

#[test]
fn unknown_value_once_per_file() {
    let cli = Cli::new();
    cli.undeclared(
        concat!(
            "int64 main() {\n    int32 a = missing_one;\n    a = missing_one + 1;\n",
            "    a = missing_one + 1;\n    a = missing_one + 1;\n    a = missing_two;\n",
            "    return 0;\n}\n"
        ),
        &[(2, "undefined symbol 'missing_one' (3 more uses in this file)"), (6, "undefined symbol 'missing_two'")],
    );
    cli.undeclared(
        concat!(
            "int64 main() {\n    int32 a = MISSING_ONE;\n    a = MISSING_ONE;\n",
            "    missing_fn();\n    missing_fn();\n    return 0;\n}\n"
        ),
        &[
            (2, "undefined symbol 'MISSING_ONE'"),
            (3, "undefined symbol 'MISSING_ONE'"),
            (4, "undefined function 'missing_fn'"),
            (5, "undefined function 'missing_fn'"),
        ],
    );
}

#[test]
fn host_optional_arguments() {
    let cli = Cli::new();
    let body = |calls: &str| {
        [
            concat!(
                "void f() {\n    std::string s;\n    std::wstring ws;\n    std::string_view sv;\n",
                "    std::vector<int32> v;\n    std::list<int32> li;\n",
                "    std::map<int32, int32> m;\n    std::shared_ptr<int32> sp;\n"
            ),
            calls,
            "}\n",
        ]
        .concat()
    };
    cli.accepted(&[
        &body(concat!(
            "    s.assign(\"a\");\n    s.substr();\n    s.find(\"ab\", 0, 1);\n",
            "    s.rfind(\"ab\", 0, 1);\n    s.find_first_not_of(\"ab\", 0, 1);\n",
            "    s.find_last_of(\"ab\", 0, 1);\n    s.find_last_not_of(\"ab\", 0, 1);\n"
        )),
        &body("    ws.append(ws, 0, 1);\n    ws.substr();\n    ws.insert(0, ws, 0, 1);\n"),
        &body("    sv.find(\"ab\", 0, 1);\n    sv.rfind(\"ab\", 0, 1);\n    sv.compare(0, 1, sv, 0);\n"),
        &body(concat!(
            "    v.insert(v.begin(), 2, 5);\n    li.erase(li.begin(), li.end());\n",
            "    m.erase(m.begin(), m.end());\n    sp.reset();\n"
        )),
        &body(concat!(
            "    std::reverse(v.begin(), v.end());\n",
            "    std::find_if(v.begin(), v.end(), [](int32 a) { return a > 1; });\n",
            "    std::accumulate(v.begin(), v.end(), 1, [](int32 a, int32 b) { return a + b; });\n",
            "    std::binary_search(v.begin(), v.end(), 1, [](int32 a, int32 b) { return ",
            "a < b; });\n"
        )),
        concat!(
            "void f() {\n    std::string s = std::to_string(1).substr();\n",
            "    int64 n = std::to_string(1).find(\"a\", 0, 1);\n}\n"
        ),
    ]);
    cli.rejected(
        "api-arity",
        &[
            (&body("    s.substr(0, 1, 2);\n"), 9, "std::string.substr() expects 0 to 2 argument(s), got 3"),
            (&body("    s.find(\"a\", 0, 1, 2);\n"), 9, "std::string.find() expects 1 to 3 argument(s), got 4"),
            (
                &body("    sv.compare(0, 1);\n"),
                9,
                concat!(
                    "std::string_view.compare() has no API overload matching 2 argument(s); ",
                    "expected 1, 3 to 5"
                ),
            ),
            (&body("    v.insert(v.begin());\n"), 9, "std::vector.insert() expects 2 to 3 argument(s), got 1"),
            (&body("    m.erase();\n"), 9, "std::map.erase() expects 1 to 2 argument(s), got 0"),
        ],
    );
    let report = cli.cli(&["--list-api", "--json"], "", 0).json();
    let listed = |name: &str| report["free"].get(name).is_some() || report["members"].get(name).is_some();
    assert!(listed("std::error_code.default_error_condition"));
    assert!(!listed("render::color_from_rgba32"));
    assert!(!listed("std::error_condition.default_error_condition"));
}

#[test]
fn literal_for_bool_and_second_type() {
    let cli = Cli::new();
    cli.accepted(&[
        "int32 g(bool b) {\n    return 1;\n}\nvoid f() {\n    g(\"a\");\n}\n",
        concat!(
            "namespace x {\n    struct id_t { int32 v; };\n    void h(id_t a) {}\n}\n",
            "struct id_t { float32 w; };\nvoid f(id_t a) {}\n"
        ),
    ]);
    cli.rejected(
        "call-type",
        &[(
            concat!("int32 g(bool b) {\n    return 1;\n}\nvoid f() {\n    std::string s = \"a\";\n", "    g(s);\n}\n"),
            6,
            "g() parameter 'b': no conversion from `std::string` to `bool`",
        )],
    );
    cli.rejected(
        "type-order",
        &[(
            "void f(id_t a) {}\nstruct id_t { float32 w; };\n",
            1,
            concat!(
                "`id_t` is used before its declaration - a type is visible only below where ",
                "it is declared, so declare it above this use (declared at <stdin>:2)"
            ),
        )],
    );
}

#[test]
fn forwarded_literals_need_a_whole_entry() {
    let cli = Cli::new();
    for (source, rule) in [
        ("struct Label { std::string text; };\nvoid f() { auto item = std::make_unique<Label>(1.5); }\n", "convert"),
        (
            concat!(
                "struct Entry { template<typename T> Entry(T value) { } };\n",
                "void f() { auto item = std::make_unique<Entry>(\"name\"); }\n"
            ),
            "call-type",
        ),
        (
            concat!(
                "struct Entry { template<typename T> Entry(T value, int64 id) { } };\n",
                "void f() { std::vector<Entry> items; items.emplace_back(\"name\", 3); }\n"
            ),
            "call-type",
        ),
    ] {
        for mode in MODES {
            assert!(cli.diagnostics(mode, source, 0).is_empty(), "{source}");
            cli.lint(mode, source, error(rule));
        }
    }
}

#[test]
fn literal_zero_for_string() {
    let cli = Cli::new();
    let message =
        concat!("D.text() arg 1: cannot pass a number where `std::string` is expected ", "(declared at <stdin>:1)");
    let program = |rest: &str| {
        [
            concat!("struct A { void text(const std::string& s) { } };\nstruct D : A { };\nvoid g() {\n", "    D d;\n"),
            rest,
        ]
        .concat()
    };
    let variant = |rest: &str| {
        ["struct A { void text(std::string s) { } };\nstruct D : A { };\nvoid g() {\n    D d;\n", rest].concat()
    };
    cli.accepted(&[
        &variant("    d.text(0);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        &variant("    d.text(0x0);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        &variant("    d.text(0L);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        &program("    d.text(0);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        &program("    d.text(0x0);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        &program("    d.text(0L);\n}\n\nint64 main() {\n    return 0;\n}\n"),
        concat!("void text(std::string s) { }\nvoid g() {\n    text(0);\n}\n\nint64 main() {\n", "    return 0;\n}\n"),
        concat!(
            "void text(std::string s) { }\nvoid g() {\n    text(0x0);\n}\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
        concat!("void text(std::string s) { }\nvoid g() {\n    text(0L);\n}\n\nint64 main() {\n", "    return 0;\n}\n"),
        concat!(
            "void text(std::string s) { }\nvoid g() {\n    text((0));\n}\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
        "void f() {\n    std::string s = 0;\n}\n\nint64 main() {\n    return 0;\n}\n",
        "void f() { std::string s = 0; }\n\nint64 main() {\n    return 0;\n}\n",
        "std::string f() {\n    return 0;\n}\n\nint64 main() {\n    return 0;\n}\n",
    ]);
    cli.rejected(
        "member",
        &[
            (&variant("    d.text(1);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
            (&program("    d.text(1);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
        ],
    );
    cli.rejected(
        "call-type",
        &[(
            concat!(
                "void text(std::string s) { }\nvoid g() {\n    text(1);\n}\n\nint64 main() {\n",
                "    return 0;\n}\n"
            ),
            3,
            "text() parameter 's': no conversion from `int64` to `std::string`",
        )],
    );
    cli.rejected(
        "member",
        &[
            (&variant("    d.text(-1);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
            (&program("    d.text(-1);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
        ],
    );
    cli.rejected(
        "call-type",
        &[(
            concat!(
                "void text(std::string s) { }\nvoid g() {\n    text(-1);\n}\n\nint64 main() {\n",
                "    return 0;\n}\n"
            ),
            3,
            "text() parameter 's': no conversion from `int64` to `std::string`",
        )],
    );
    cli.rejected(
        "member",
        &[
            (&variant("    d.text(1.5);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
            (&program("    d.text(1.5);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
        ],
    );
    cli.rejected(
        "call-type",
        &[(
            concat!(
                "void text(std::string s) { }\nvoid g() {\n    text(1.5);\n}\n\nint64 main() {\n",
                "    return 0;\n}\n"
            ),
            3,
            "text() parameter 's': no conversion from `float64` to `std::string`",
        )],
    );
    cli.rejected(
        "member",
        &[
            (&variant("    d.text(0.0);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
            (&program("    d.text(0.0);\n}\n\nint64 main() {\n    return 0;\n}\n"), 5, message),
        ],
    );
    cli.rejected(
        "call-type",
        &[
            (
                concat!(
                    "void text(std::string s) { }\nvoid g() {\n    text(0.0);\n}\n\nint64 main() {\n",
                    "    return 0;\n}\n"
                ),
                3,
                "text() parameter 's': no conversion from `float64` to `std::string`",
            ),
            (
                concat!(
                    "void text(std::string s) { }\nvoid g() {\n    text(-0);\n}\n\nint64 main() {\n",
                    "    return 0;\n}\n"
                ),
                3,
                "text() parameter 's': no conversion from `int64` to `std::string`",
            ),
        ],
    );
    cli.rejected(
        "type-literal",
        &[(
            "void f() {\n    std::string s = 1;\n}\n\nint64 main() {\n    return 0;\n}\n",
            2,
            concat!(
                "no viable conversion from `int64` to `std::string` - `s` is declared ",
                "`std::string` and initialized from 1"
            ),
        )],
    );
}

#[test]
fn noexcept_is_a_keyword() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "int64 q(int64 a) noexcept;\nint64 q(int64 a) noexcept { return a; }\n\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "int64 q(int64 a) noexcept;\nint64 q(int64 a) noexcept;\n",
            "int64 q(int64 a) noexcept { return a; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "int64 q(int64 a) noexcept(true);\nint64 q(int64 a) noexcept(true);\n",
            "int64 q(int64 a) noexcept(true) { return a; }\n\nint64 main() {\n    return 0;\n",
            "}\n"
        ),
        concat!(
            "namespace n { int64 q(int64 a) noexcept; }\n",
            "int64 n::q(int64 a) noexcept { return a; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "int64 q(int64 a) noexcept { return a; }\n",
            "void g() { int64 (*p)(int64) noexcept = q; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "struct S { int64 v; int64 q() const noexcept; };\n",
            "int64 S::q() const noexcept { return v; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
    ]);
    cli.undeclared(
        concat!(
            "int64 q(int64 a) noexcept { return a; }\nvoid g() { int64 k = noexcep; }\n\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        &[(2, "undefined symbol 'noexcep'")],
    );
}

#[test]
fn return_type_spellings() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "struct w_t { int64 b; };\n",
            "namespace ui { struct w_t { int64 a; }; w_t make(int64 a); }\n",
            "namespace ui { ui::w_t make(int64 a); }\n",
            "namespace ui { w_t make(int64 a) { w_t w; return w; } }\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
        concat!(
            "namespace a { struct w_t { int64 v; }; namespace b { w_t make(int64 k); } }\n",
            "namespace a { namespace b { a::w_t make(int64 k); } }\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
        concat!(
            "auto later(int64 a) -> int64;\nauto later(int64 a) -> int64;\n",
            "auto later(int64 a) -> int64 { return a; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "auto later(int64 a) -> int64;\nint64 later(int64 a) { return a; }\n\n",
            "int64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "auto q(int64 a) noexcept -> int64;\nauto q(int64 a) noexcept -> int64;\n",
            "auto q(int64 a) noexcept -> int64 { return a; }\n\nint64 main() {\n    return 0;\n",
            "}\n"
        ),
        concat!(
            "const int64 lim(int64 a);\nint64 const lim(int64 a);\n",
            "const int64 lim(int64 a) { return a; }\n\nint64 main() {\n    return 0;\n}\n"
        ),
        concat!(
            "(int64, bool) parse(int64 n) { return (n, true); }\n",
            "(int64, bool) parse(int64 n, int64 base) { return (n, true); }\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
        concat!(
            "(int64, bool) parse(int64 n);\n",
            "(int64, bool) parse(int64 n) { return (n, true); }\n\nint64 main() {\n",
            "    return 0;\n}\n"
        ),
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                concat!(
                    "auto later(int64 a) -> int64 { return a; }\n",
                    "auto later(int64 a) -> int64 { return a; }\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`later` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "auto later(int64 a) -> int64;\nauto later(int64 a) -> float64;\n\nint64 main() {\n",
                    "    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`later` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "auto f(int64 a = 1) -> int64;\nauto f(int64 a = 1) -> int64;\n",
                    "auto f(int64 a) -> int64 { return a; }\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                "default argument of `f` is specified again (first declared at <stdin>:1)",
            ),
            (
                concat!(
                    "(int64, bool) parse(int64 n) { return (n, true); }\n",
                    "(int64, bool) parse(int64 n) { return (n, true); }\n\nint64 main() {\n",
                    "    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`parse` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "(int64, bool) parse(int64 n) { return (n, true); }\n",
                    "int64 parse(int64 n) { return n; }\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`parse` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "struct w_t { int64 b; };\n",
                    "namespace ui { struct w_t { int64 a; }; w_t make(int64 a); }\n",
                    "namespace ui { ::w_t make(int64 a); }\n\nint64 main() {\n    return 0;\n}\n"
                ),
                3,
                concat!(
                    "`make` is already declared at <stdin>:2 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "struct w_t { int64 b; };\n",
                    "namespace ui { struct w_t { int64 a; }; w_t make(int64 a) { w_t w; return w; } }\n",
                    "namespace ui { ui::w_t make(int64 a) { w_t w; return w; } }\n\nint64 main() {\n",
                    "    return 0;\n}\n"
                ),
                3,
                concat!(
                    "`make` is already declared at <stdin>:2 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "std::map<int64, int32> tab(int64 n);\nstd::map<int32, int64> tab(int64 n);\n\n",
                    "int64 main() {\n    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`tab` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "const int64 limit(int64 a);\nint64 limit(int64 a);\n",
                    "int64 limit(int64 a) { return a; }\n\nint64 main() {\n    return 0;\n}\n"
                ),
                2,
                concat!(
                    "`limit` is already declared at <stdin>:1 with the same parameter types, so ",
                    "this declaration redeclares it"
                ),
            ),
        ],
    );
}

#[test]
fn hidden_overload_and_ambiguous_static() {
    let cli = Cli::new();
    cli.rejected(
        "member",
        &[
            (
                concat!(
                    "struct A { void f(int64 a, int64 b) { } };\n",
                    "struct B : A { void f(int64 a) { } };\nstruct D : B { };\n",
                    "void g() { D d; d.f(1, 2); }\n"
                ),
                4,
                "D.f() expects 1 argument(s), got 2 (declared at <stdin>:2)",
            ),
            (
                concat!(
                    "int64 v = 5;\nstruct L { int64 v; };\nstruct R { int64 v; };\nstruct D : L, R {\n",
                    "    int64 get() { return v; }\n};\n"
                ),
                5,
                "`this->v` is ambiguous - `v` is reachable through both `L` and `R`",
            ),
            (
                concat!(
                    "struct L { static int64 count; };\nstruct R { static int64 count; };\n",
                    "struct D : L, R { };\nint64 g() { D d; return d.count; }\n"
                ),
                4,
                "`d.count` is ambiguous - `count` is reachable through both `L` and `R`",
            ),
        ],
    );
}

#[test]
fn tuple_function_inside_a_line() {
    let cli = Cli::new();
    cli.accepted(&[
        concat!(
            "namespace n { (int64, int64) a() { return (1, 2); } (int64, bool) b(int64 ",
            "k) { return (k, true); } }\nvoid g() { n::a(); n::b(1); }\n\nvoid main() {}\n"
        ),
        concat!(
            "namespace n { (int64, int64) a(); }\n",
            "namespace n { (int64, int64) a() { return (1, 2); } }\nvoid g() { n::a(); }\n\n",
            "void main() {}\n"
        ),
        concat!(
            "void h() { } (int64, bool) p(int64 k) { return (k, true); }\n",
            "void g() { h(); p(1); }\n\nvoid main() {}\n"
        ),
        concat!(
            "namespace n { static (int64, bool) p(int64 k) { return (k, true); } }\n",
            "void g() { n::p(1); }\n\nvoid main() {}\n"
        ),
        concat!(
            "namespace a { namespace b { (int64, bool) p(int64 k) { return (k, true); } } }\n",
            "void g() { a::b::p(1); }\n\nvoid main() {}\n"
        ),
    ]);
    cli.undeclared("void g() { (void) q(1); }\n\nvoid main() {}\n", &[(1, "undefined function 'q'")]);
    cli.undeclared(
        concat!(
            "namespace n { (int64, bool) p(int64 k) { return (k, true); } }\n",
            "void g() { n::q(1); }\n\nvoid main() {}\n"
        ),
        &[(2, "undefined function `n::q`")],
    );
    let dependent = concat!(
        "template<typename T> (T, bool) p(T x) { return (x, true); }\n",
        "void g() { p<int64>(1); }\n\nvoid main() {}\n"
    );
    cli.undeclared(dependent, &[(1, "unknown type `T`")]);
    cli.accepted(&[concat!(
        "template<typename T> (int64, bool) p(int64 x) { return (x, true); }\n",
        "void g() { p<int64>(1); }\n\nvoid main() {}\n"
    )]);
}

#[test]
fn prototype_signatures() {
    let cli = Cli::new();
    let message = concat!(
        "`f` is already declared at <stdin>:2 with the same parameter types, so this ",
        "declaration redeclares it"
    );
    let other_message = concat!(
        "`p` is already declared at <stdin>:1 with the same parameter types, so this ",
        "declaration redeclares it"
    );
    let third_message = concat!(
        "`f` is already declared at <stdin>:1 with the same parameter types, so this ",
        "declaration redeclares it"
    );
    cli.accepted(&[concat!(
        "struct w_t { int64 v; };\nvoid f(w_t* x) { }\nvoid f(const w_t* x) { }\n\n",
        "void main() {}\n"
    )]);
    cli.rejected(
        "redeclared",
        &[("struct w_t { int64 v; };\nw_t* f(int64 n);\nconst w_t* f(int64 n);\n\nvoid main() {}\n", 3, message)],
    );
    cli.accepted(&[concat!(
        "struct w_t { int64 v; };\nvoid f(w_t* x) { }\nvoid f(w_t const* x) { }\n\n",
        "void main() {}\n"
    )]);
    cli.rejected(
        "redeclared",
        &[
            ("struct w_t { int64 v; };\nw_t* f(int64 n);\nw_t const* f(int64 n);\n\nvoid main() {}\n", 3, message),
            (
                concat!(
                    "struct w_t { int64 v; };\nvoid f(w_t* x) { }\nvoid f(w_t* const x) { }\n\n",
                    "void main() {}\n"
                ),
                3,
                message,
            ),
        ],
    );
    cli.accepted(&[concat!(
        "struct w_t { int64 v; };\nvoid f(w_t* x);\nvoid f(w_t* const x) { }\n",
        "void g() { w_t w; f(&w); }\n\nvoid main() {}\n"
    )]);
    cli.rejected(
        "redeclared",
        &[
            ("struct w_t { int64 v; };\nw_t* f(int64 n);\nw_t* const f(int64 n);\n\nvoid main() {}\n", 3, message),
            (
                concat!(
                    "struct w_t { int64 v; };\nvoid f(const w_t* x) { }\nvoid f(w_t const* x) { }\n\n",
                    "void main() {}\n"
                ),
                3,
                message,
            ),
        ],
    );
    cli.accepted(&[
        concat!(
            "struct w_t { int64 v; };\nvoid f(const w_t* x);\nvoid f(w_t const* x) { }\n",
            "void g() { w_t w; f(&w); }\n\nvoid main() {}\n"
        ),
        concat!("struct w_t { int64 v; };\nconst w_t* f(int64 n);\nw_t const* f(int64 n);\n\n", "void main() {}\n"),
        concat!("struct w_t { int64 v; };\nvoid f(const w_t* x) { }\nvoid f(w_t* const x) { }\n\n", "void main() {}\n"),
    ]);
    cli.rejected(
        "redeclared",
        &[(
            concat!("struct w_t { int64 v; };\nconst w_t* f(int64 n);\nw_t* const f(int64 n);\n\n", "void main() {}\n"),
            3,
            message,
        )],
    );
    cli.accepted(&[concat!(
        "struct w_t { int64 v; };\nvoid f(w_t const* x) { }\nvoid f(w_t* const x) { }\n\n",
        "void main() {}\n"
    )]);
    cli.rejected(
        "redeclared",
        &[(
            concat!("struct w_t { int64 v; };\nw_t const* f(int64 n);\nw_t* const f(int64 n);\n\n", "void main() {}\n"),
            3,
            message,
        )],
    );
    cli.accepted(&[
        "(int64, bool) p(int64 n);\n(int64, bool) p(int64 n);\n\nvoid main() {}\n",
        "(int64, bool) p(int64 n);\n(bool, int64) p(int64 n, int64 k);\n\nvoid main() {}\n",
        concat!("using id_t = int64;\n(id_t, bool) p(int64 n);\n(id_t, bool) p(int64 n);\n\n", "void main() {}\n"),
        concat!("(int64, bool) p(int64 n);\n(int64, bool) p(int64 n) { return (n, true); }\n\n", "void main() {}\n"),
        "using id_t = int64;\nint64 p(int64 n);\nid_t p(int64 n);\n\nvoid main() {}\n",
        "void f(int64 n);\nvoid f(const int64 n) { }\nvoid g() { f(1); }\n\nvoid main() {}\n",
    ]);
    cli.rejected(
        "redeclared",
        &[
            ("(int64, bool) p(int64 n);\n(bool, int64) p(int64 n);\n\nvoid main() {}\n", 2, other_message),
            ("(int64, bool) p(int64 n);\nint64 p(int64 n);\n\nvoid main() {}\n", 2, other_message),
            (
                concat!(
                    "(int64, bool) p(int64 n);\n(int64, int64) p(int64 n) { return (n, n); }\n\n",
                    "void main() {}\n"
                ),
                2,
                other_message,
            ),
            (
                concat!(
                    "(int64, bool) p(int64 n) { return (n, true); }\n(bool, int64) p(int64 n);\n\n",
                    "void main() {}\n"
                ),
                2,
                other_message,
            ),
            (
                concat!(
                    "using id_t = int64;\n(int64, bool) p(int64 n);\n(id_t, bool) p(int64 n);\n\n",
                    "void main() {}\n"
                ),
                3,
                concat!(
                    "`p` is already declared at <stdin>:2 with the same parameter types, so this ",
                    "declaration redeclares it"
                ),
            ),
            (
                concat!(
                    "struct w_t { int64 v; };\nusing v_t = w_t;\n(w_t, bool) p(int64 n);\n",
                    "(v_t, bool) p(int64 n);\n\nvoid main() {}\n"
                ),
                4,
                concat!(
                    "`p` is already declared at <stdin>:3 with the same parameter types, so this ",
                    "declaration redeclares it"
                ),
            ),
            ("int64 f(int64 n);\nbool f(int64 n) { return true; }\n\nvoid main() {}\n", 2, third_message),
            ("bool f(int64 n) { return true; }\nint64 f(int64 n);\n\nvoid main() {}\n", 2, third_message),
            ("void f(int64 n) { }\nvoid f(const int64 n) { }\n\nvoid main() {}\n", 2, third_message),
            ("void f(const int64& n) { }\nvoid f(int64 const& n) { }\n\nvoid main() {}\n", 2, third_message),
        ],
    );
}

#[test]
fn instances_beside_unread_calls() {
    let cli = Cli::new();
    for (value, rule) in [("\"bad\"", "return"), ("x.absent", "member")] {
        let program = |body: &str| {
            format!(
                "template<typename T> int32 read(T x) {{ return {value}; }}\nint64 main() {{\n{body}\nreturn 0;\n}}"
            )
        };
        let arms = ["if constexpr (false) { read(1); }", "if constexpr (true) {} else { read(1); }"];
        cli.accepted(&[&program(arms[0]), &program(arms[1])]);
        for unread in ["std::vector<int32> v; v[read(1)] = 1;"].into_iter().chain(arms) {
            let calls = "read(2);\nread(3);";
            for (body, first) in [(format!("{unread}\n{calls}"), 4), (format!("{calls}\n{unread}"), 3)] {
                for mode in MODES {
                    let ds = cli.diagnostics(mode, &program(&body), 1);
                    assert_eq!(ds.len(), 2, "{body}: {ds:?}");
                    assert_eq!(ds[0]["rule"], rule);
                    assert_eq!(ds[0]["severity"], "error");
                    assert_eq!(ds[1]["rule"], "template");
                    assert_eq!(ds[1]["line"], first);
                    assert_eq!(ds[1]["severity"], if mode.is_empty() { "warning" } else { "error" });
                }
            }
        }
    }
}

#[test]
fn instances_beside_unevaluated_operands() {
    let cli = Cli::new();
    let message = "no field `missing` on type `Item`";
    let head = concat!(
        "struct Item { int32 v; };\n",
        "template<class T> struct Box { Box operator+(const Box& b) const { T x; x.missing = 1; return *this; } };\n",
        "template<class T> int32 read(T x) { return x.missing; }\n"
    );
    for (object, expr, line) in [("Box<Item> b;", "b + b", 2), ("Item x;", "read(x)", 3)] {
        let program = |body: &str| format!("{head}void inspect() {{ {object} {body} }}");
        let call = format!("auto result = {expr};");
        for query in [
            format!("int64 bytes = sizeof({expr});"),
            format!("std::vector<decltype({expr})> items;"),
            format!("bool safe = noexcept({expr});"),
        ] {
            cli.accepted(&[&program(&query)]);
            cli.rejected(
                "member",
                &[
                    (&program(&format!("{query} {call}")), line, message),
                    (&program(&format!("{call} {query}")), line, message),
                ],
            );
        }
    }
}

#[test]
fn local_sites_with_the_same_missing_name() {
    let cli = Cli::new();
    let program = |body: &str| format!("template<class T> void test(T x) {{\n{body}\n}}");
    let first = "struct A { int32 f() { return missing(); } };";
    let second = "struct B { int32 f() { return missing(); } };";
    let deferred = format!("defer {{ {first} }}");
    let message = "`missing` is not declared";
    cli.accepted(&[&program(&deferred)]);
    for (gap, line) in [("\n", 3), (" ", 2)] {
        cli.rejected(
            "undeclared",
            &[
                (&program(&format!("{deferred}{gap}{second}")), line, message),
                (&program(&format!("{second}{gap}{deferred}")), 2, message),
                (&program(&format!("{first}{gap}{second}")), 2, message),
            ],
        );
    }
    let other = second.replace("missing", "another");
    cli.undeclared(&entry(&program(&format!("{first}\n{other}"))), &[(2, message), (3, "`another` is not declared")]);
}

#[test]
fn local_sites_with_the_same_message() {
    let cli = Cli::new();
    let program = |body: &str| format!("int64 main() {{ if constexpr (false) {{\n{body}\n}} return 0; }}");
    for (member, rule, message) in [
        ("int32 n = missing();", "undeclared", "there is no function `missing`"),
        ("void f() { int32& n; }", "convert", "`n` is a reference and needs an initializer"),
    ] {
        let first = format!("struct A {{ {member} }};");
        let second = format!("struct B {{ {member} }};");
        let deferred = format!("defer {{ {first} }}");
        cli.accepted(&[&program(&deferred)]);
        cli.rejected(
            rule,
            &[
                (&program(&format!("{deferred} {second}")), 2, message),
                (&program(&format!("{second} {deferred}")), 2, message),
                (&program(&format!("{deferred}\n{second}")), 3, message),
                (&program(&format!("{second}\n{deferred}")), 2, message),
                (&program(&format!("{first} {second}")), 2, message),
            ],
        );
        for mode in MODES {
            let found = cli.diagnostics(mode, &program(&format!("{first}\n{second}")), 1);
            assert_eq!(found.len(), 2);
            for (i, item) in found.iter().enumerate() {
                assert_eq!(item["severity"], "error");
                assert_eq!(item["rule"], rule);
                assert_eq!(item["line"], i + 2);
                assert_eq!(item["message"], message);
            }
        }
    }
}

#[test]
fn property_body_checks_stay_in_their_accessor() {
    let cli = Cli::new();
    let property = |get: &str, gap: &str, set: &str| {
        format!("property int64 size {{ get {{ {get} return 0; }}{gap}set {{ {set} }} }}")
    };
    let nested = |body: &str| format!("struct Top {{ {body} }};");
    let object = |name: &str, body: &str| format!("struct {name} {{ {body} }};");
    let local = |body: &str| format!("int64 main() {{ {} return 0; }}", object("Object", body));
    let variable = "void size;";
    let discarded = "if constexpr (false) { void size; }";
    let assertion = "static_assert(4 == 5);";
    let message = "`size` cannot be a variable of type `void`";
    for (gap, second) in [(" ", 1), ("\n", 2)] {
        let active = object("Object", &property(variable, " ", ""));
        let quiet = object("Other", &property(discarded, " ", variable));
        cli.accepted(&[
            &nested(&object("Object", &property("", gap, variable))),
            &nested(&object("Object", &property(discarded, gap, ""))),
            &nested(&object("Object", &property(discarded, gap, variable))),
            &local(&property(assertion, gap, "")),
        ]);
        cli.rejected(
            "convert",
            &[
                (&nested(&active), 1, message),
                (&nested(&object("Object", &property(variable, gap, variable))), 1, message),
                (&nested(&format!("{quiet}{gap}{active}")), second, message),
                (&nested(&format!("{active}{gap}{quiet}")), 1, message),
            ],
        );
        cli.rejected("constant", &[(&local(&property("", gap, assertion)), second, "this `static_assert` is false")]);
    }
}

#[test]
fn instances_beside_other_default_uses() {
    let cli = Cli::new();
    let head = concat!(
        "int32 amount = 1;\n",
        "template<class T> int32 submit(T x, int32 n = amount[0]) { return n; }\n",
        "template<class T> void take(T x, int32 k = amount[1]) { }\n"
    );
    let program = |body: &str| format!("{head}void run() {{ {body} }}");
    let message = "`int32` has no `[]`";
    for arg in ["2", "2.4"] {
        for (other, call, line) in [
            (format!("int32 result = submit({arg});"), "submit(1);", 2),
            (format!("defer {{ take({arg}); }}"), "take(3);", 3),
        ] {
            cli.accepted(&[&program(&other)]);
            cli.rejected(
                "operand",
                &[
                    (&program(&format!("{other} {call}")), line, message),
                    (&program(&format!("{call} {other}")), line, message),
                ],
            );
        }
    }
    cli.accepted(&[&program("defer { take(2); } take(3, 4); submit(1, 2);")]);
    cli.rejected("operand", &[(&program("defer { take(2); } submit(1);"), 2, message)]);
}

#[test]
fn instances_beside_other_default_sites() {
    let cli = Cli::new();
    let message = "`int32` has no `[]`";
    let program = |defaults: &str, body: &str| {
        format!(
            "int32 amount = 1;\ntemplate<class T> void take(T x, int32 n = {defaults}) {{ }}\nvoid run() {{ {body} }}"
        )
    };
    for (defaults, line) in [("amount[0], int32 m = amount[1]", 2), ("amount[0],\nint32 m = amount[1]", 3)] {
        cli.rejected(
            "operand",
            &[
                (&program(defaults, "defer { take(2); } take(1, 4);"), line, message),
                (&program(defaults, "take(1, 4); defer { take(2.4); }"), line, message),
            ],
        );
    }
    cli.accepted(&[
        &program("T()[0]", "defer { take(2.4); } std::vector<int32> v; take(v);"),
        &program("T()[0]", "std::vector<int32> v; take(v); defer { take(2.4); }"),
    ]);
    cli.rejected(
        "operand",
        &[
            (&program("T()[0]", "take(1); defer { take(2.4); }"), 2, message),
            (&program("T()[0]", "defer { take(2.4); } take(1);"), 2, message),
        ],
    );
}

#[test]
fn instances_beside_default_queries() {
    let cli = Cli::new();
    let head = "int32 amount = 1;\ntemplate<class T> int32 submit(T x, int32 n = amount[0]) { return n; }\n";
    let program = |body: &str| format!("{head}void run() {{ {body} }}");
    let weak = "int32 result = submit(2);";
    let message = "`int32` has no `[]`";
    for query in [
        "int64 count = sizeof(submit(3));",
        "std::vector<decltype(submit(3))> items;",
        "bool safe = noexcept(submit(3));",
        "int64 count = sizeof(noexcept(submit(3)));",
        "std::vector<decltype(noexcept(submit(3)))> items;",
        "bool safe = noexcept(sizeof(submit(3)));",
    ] {
        cli.accepted(&[&program(query), &program(&format!("{weak} {query}")), &program(&format!("{query} {weak}"))]);
        cli.rejected(
            "operand",
            &[
                (&program(&format!("{weak} {query} submit(1);")), 2, message),
                (&program(&format!("submit(1); {query} {weak}")), 2, message),
            ],
        );
    }
}

#[test]
fn instances_beside_pack_expansions() {
    let cli = Cli::new();
    let head = concat!(
        "struct Item { int32 v; };\n",
        "template<class T> struct Box { Box operator+(const Box& b) const { T x; x.missing = 1; return *this; }\n",
        "    Box operator+(int32 n) const { return *this; } };\n",
        "void accept() { } void accept(int32 n) { }\n"
    );
    let expansion = "accept(((b + b), args)...);";
    let call = "auto result = b + b;";
    let message = "no field `missing` on type `Item`";
    for args in ["", "1"] {
        let program = |body: &str| {
            format!(
                "{head}template<class... A> void relay(A... args) {{ Box<Item> b; {body} }}\n\
                 int64 main() {{ relay({args}); return 0; }}"
            )
        };
        cli.accepted(&[&program(expansion)]);
        cli.rejected(
            "member",
            &[
                (&program(&format!("{expansion} {call}")), 2, message),
                (&program(&format!("{call} {expansion}")), 2, message),
            ],
        );
    }
}

#[test]
fn bare_function_receiver() {
    let cli = Cli::new();
    let head = "struct Panel { void paint(int64 n) {} };\nPanel panel() { return Panel(); }\n";
    let direct = format!("{head}void draw() {{\n    panel\n        .paint(1); }}");
    let method = format!("{head}struct View {{ void draw() {{ int64 n = 2; panel.paint(n); }} }};");
    let chain = "void panel(int64 n) {\n    panel.paint(n).finish(); }";
    let message = "`panel` is a function here, not an object, so it has no `paint`; call it, or declare the variable without `()`";
    cli.rejected("member", &[(&direct, 4, message), (&method, 3, message), (chain, 2, message)]);
    cli.accepted(&[
        &direct.replace("panel\n", "panel()\n"),
        &method.replace("panel.paint", "panel().paint"),
        &format!("{head}void draw(Panel panel) {{ panel.paint(1); }}"),
        &format!("{head}void draw() {{ Panel panel; panel.paint(1); }}"),
        &format!("{head}struct View {{ void draw() {{ panel.paint(1); }} Panel panel; }};"),
        &format!("{head}struct Base {{ Panel panel; }}; struct View : Base {{ void draw() {{ panel.paint(1); }} }};"),
        &format!("{head}void draw() {{ auto panel = []() {{ return Panel(); }}; panel().paint(1); }}"),
    ]);
    for mode in MODES {
        assert!(cli.diagnostics(mode, &direct, 0).is_empty());
        cli.lint(&[mode, &["--skip", "member"]].concat(), &direct, Expect::default());
        cli.lint(&[mode, &["--allow", "panel"]].concat(), &direct, error("member"));
    }
}

#[test]
fn bare_function_receiver_demand() {
    let cli = Cli::new();
    let head = "void brush() {}";
    for body in [
        "void draw() { return; brush.paint(); }",
        "void draw() { throw 1; brush.paint(); }",
        "void draw() { defer brush.paint(); }",
        "void draw() { if (false) brush.paint(); }",
        "void draw() { brush.paint<int64>(); }",
        "void draw() { (brush).paint(); }",
        "void draw() { brush.paint(); } void brush(int64 n) {}",
        "namespace ink { void brush() {} } void draw() { ink::brush.paint(); }",
        "namespace ink { void brush() {} } using namespace ink; void draw() { brush.paint(); }",
        "void draw() { if constexpr (false) { brush.paint(); } }",
        "template<class T> void draw(T t) { brush.paint(); }",
        "template<class T> struct View { void draw() { brush.paint(); } };",
        "void draw() { auto later = []() { brush.paint(); }; }",
        "void draw(int64 n = brush.paint()) {}",
        "void draw() { ::brush.paint(); }",
        "void draw() { brush->paint(); }",
    ] {
        for mode in MODES {
            cli.lint(&[mode, &["--rules", "member"]].concat(), &format!("{head} {body}"), Expect::default());
        }
    }
}

#[test]
fn bare_function_receiver_beside_another_error() {
    let cli = Cli::new();
    let source = "void brush() {}\nvoid main() { brush.paint(); int64 n = \"x\"; }";
    let missing = source.replace("\"x\"", "missing");
    for mode in MODES {
        let both = cli.diagnostics(mode, source, 1);
        assert_eq!(both.len(), 2, "{both:?}");
        assert_eq!(both[0]["rule"], "convert");
        assert_eq!(both[1]["rule"], "member");
        cli.lint(&[mode, &["--skip", "member"]].concat(), source, error("convert"));
        assert!(cli.diagnostics(mode, &missing, 1).iter().any(|d| d["rule"] == "undeclared"));
        cli.lint(&[mode, &["--allow", "missing"]].concat(), &missing, error("member"));
    }
}

#[test]
fn same_line_template_calls() {
    let cli = Cli::new();
    let template = "template<typename T> int32 number(T v) { return v; }";
    let call = "auto n = number(\"text\");";
    for (head, statement, rule) in [
        ("void wand() {}", "wand.paint();", "member"),
        (
            "struct Base { virtual ~Base() {} }; struct Leaf : Base {}; struct Box { Box(std::shared_ptr<Base> p) {} };",
            "auto item = std::make_shared<Leaf>(); auto box = std::make_unique<Box>(item);",
            "call-type",
        ),
        (
            "struct Label { Label(const std::string& s) {} }; \
             void side() { std::string name = \"x\"; auto t = std::make_shared<Label>(name); }",
            "auto text = std::make_shared<Label>(\"red\");",
            "call-type",
        ),
        (
            "struct A { int32 x; }; struct B { int32 y; }; using Item = std::variant<A,B>;",
            "std::vector<Item> items = {A{7}};",
            "call-type",
        ),
        (
            "void take(std::shared_ptr<std::string> p) {}",
            "take(std::make_shared<std::string>(\"x\"));",
            "call-type",
        ),
        (
            "struct A { int32 x; }; struct B { int32 y; }; using Item = std::variant<A,B>;",
            "std::map<int32, Item> items = {{1, A{7}}};",
            "call-type",
        ),
        (
            "struct Node { virtual ~Node() {} }; struct Leaf : Node {}; \
             void take(const std::vector<std::shared_ptr<Node>>& v) {}",
            "take({std::make_shared<Leaf>()});",
            "call-type",
        ),
        (
            "struct Node { virtual ~Node() {} }; struct Leaf : Node {};",
            "for (const auto& item : std::vector<std::shared_ptr<Node>>{std::make_shared<Leaf>()}) {}",
            "call-type",
        ),
    ] {
        for (first, second) in [(statement, call), (call, statement)] {
            let source = format!("{head}\n{template}\nvoid main() {{ {first} {second} }}");
            for mode in MODES {
                let found = cli.diagnostics(mode, &source, 1);
                assert_eq!(found.len(), 3, "{source} {found:?}");
                assert!(found.iter().any(|d| d["rule"] == rule && d["line"] == 3));
                let other = cli.diagnostics(&[mode, &["--skip", rule]].concat(), &source, 1);
                assert_eq!(other.len(), 2);
                assert!(other.iter().all(|d| found.contains(d)));
                assert_eq!(other[1]["rule"], "template");
                assert_eq!(other[1]["severity"], if mode.is_empty() { "warning" } else { "error" });
                let rules = format!("{rule},template");
                let only = [mode, &["--rules", &rules]].concat();
                let both = cli.diagnostics(&only, &source, 1);
                assert_eq!(both.len(), 2, "{source} {both:?}");
                for name in [rule, "template"] {
                    assert!(both.iter().any(|d| d["rule"] == name && d["line"] == 3 && d["severity"] == "error"));
                }
            }
        }
    }
}

#[test]
fn same_line_inference() {
    let cli = Cli::new();
    for mode in MODES {
        let selected = [mode, &["--rules", "call-type,inference"]].concat();
        for body in ["get(nullptr); static_assert(false);", "static_assert(false); get(nullptr);"] {
            let source = format!("void main() {{ {body} }}");
            let both = cli.diagnostics(&selected, &source, 1);
            assert_eq!(both.len(), 2, "{source} {both:?}");
            for rule in ["call-type", "inference"] {
                let alone = cli.lint(&[mode, &["--rules", rule]].concat(), &source, error(rule));
                assert!(both.contains(&alone["diagnostics"][0]));
            }
            let found = cli.diagnostics(mode, &source, 1);
            assert_eq!(found.len(), 2, "{found:?}");
            assert!(found.iter().any(|d| d["rule"] == "constant"));
            assert!(!found.iter().any(|d| d["rule"] == "inference"));
        }
        let repeated = "void main() { static_assert(false); get(nullptr); static_assert(false); }";
        assert_eq!(cli.diagnostics(&selected, repeated, 1).len(), 2);
        assert!(!cli.diagnostics(mode, repeated, 1).iter().any(|d| d["rule"] == "inference"));
    }
}

#[test]
fn same_line_after_block() {
    let cli = Cli::new();
    let template = "template<class T> int32 number(T v) { return v; }";
    for block in ["{ int32 i = 0; }", "defer { int32 i = 0; }"] {
        for mode in MODES {
            let selected = [mode, &["--rules", "call-type,inference"]].concat();
            for body in ["get(nullptr); static_assert(false);", "static_assert(false); get(nullptr);"] {
                let source = format!("void main() {{ {block} {body} }}");
                let found = cli.diagnostics(&selected, &source, 1);
                for rule in ["call-type", "inference"] {
                    assert!(found.iter().any(|d| d["rule"] == rule), "{source} {found:?}");
                }
            }
            for body in ["get(nullptr); auto n = number(\"x\");", "auto n = number(\"x\"); get(nullptr);"] {
                let source = format!("{template}\nvoid main() {{ {block} {body} }}");
                let found = cli.diagnostics(mode, &source, 1);
                assert!(found.iter().any(|d| d["rule"] == "call-type"));
                let severity = if mode.is_empty() { "warning" } else { "error" };
                assert!(
                    found.iter().any(|d| d["rule"] == "template" && d["severity"] == severity),
                    "{source} {found:?}"
                );
            }
        }
    }
}

#[test]
fn same_line_related_calls() {
    let cli = Cli::new();
    for (head, body) in [
        ("void take(int32 x, int32 y) {}", "take(number(\"x\"), \"x\");"),
        ("void take(int32 x, int32 y) {}", "defer {} take(number(\"x\"), \"x\");"),
        ("", "{ auto n = number(\"x\"); } get(nullptr);"),
        (
            "void take(std::shared_ptr<std::string> p) {}",
            "take(std::make_shared<std::string>(\"x\")); { auto n = number(\"x\"); }",
        ),
    ] {
        let source = format!("{head}\ntemplate<class T> int32 number(T v) {{ return v; }}\nvoid main() {{ {body} }}");
        for mode in MODES {
            cli.lint(&[mode, &["--rules", "template"]].concat(), &source, error("template"));
            cli.lint(&[mode, &["--rules", "call-type,template"]].concat(), &source, error("call-type"));
        }
    }
}

#[test]
fn same_line_receiver_sites() {
    let cli = Cli::new();
    let program = |body: &str| {
        format!("void wand() {{}}\ntemplate<class T> int32 number(T v) {{ return v; }}\nvoid main() {{ {body} }}")
    };
    cli.accepted(&[&program("wand(); auto n = number(1);")]);
    for mode in MODES {
        let selected = [mode, &["--rules", "member,template"]].concat();
        let both = program("wand.paint(); auto n = number(\"text\");");
        let allowed = [selected.as_slice(), &["--allow", "wand"]].concat();
        assert_eq!(cli.diagnostics(&allowed, &both, 1).len(), 2);
        let related = program("int32 x = number(\"text\").bad;");
        cli.lint(&[mode, &["--rules", "template"]].concat(), &related, error("template"));
        cli.lint(&selected, &related, error("member"));
        let mixed = program("wand.paint(); int32 x = number(\"text\").bad;");
        let found = cli.diagnostics(&selected, &mixed, 1);
        assert_eq!(found.len(), 2, "{found:?}");
        assert!(found.iter().all(|d| d["rule"] == "member"));
        for body in [
            "wand.paint(number(\"text\"));",
            "wand.paint(); if constexpr (false) { number(\"text\"); }",
            "wand.paint(); auto n = number(\"text\"); if constexpr (false) { number(\"x\"); }",
            "wand.paint(); auto n = number(1);",
        ] {
            cli.lint(&selected, &program(body), error("member"));
        }
    }
}

#[test]
fn same_line_repeated_member_sites() {
    let cli = Cli::new();
    let program = |body: &str| format!("template<class T> int32 number(T v) {{ return v; }}\nvoid main() {{ {body} }}");
    let first = "int32 x = number(1).bad;";
    let second = "int32 y = number(\"x\").bad;";
    for body in [format!("{first} {second}"), format!("{second} {first}")] {
        let related = program(&body);
        let independent = program(&format!("{} auto n = number(\"x\");", body.replace("\"x\"", "2")));
        for mode in MODES {
            let selected = [mode, &["--rules", "member,template"]].concat();
            cli.lint(&selected, &related, error("member"));
            cli.lint(&[mode, &["--rules", "template"]].concat(), &related, error("template"));
            assert!(!cli.diagnostics(mode, &related, 1).iter().any(|d| d["rule"] == "template"));
            for source in [&independent, &program(&format!("auto n = number(\"x\"); {body}"))] {
                let both = cli.diagnostics(&selected, source, 1);
                assert_eq!(both.len(), 2, "{both:?}");
                for rule in ["member", "template"] {
                    assert!(both.iter().any(|d| d["rule"] == rule && d["severity"] == "error"));
                }
            }
        }
    }
}

#[test]
fn discarded_member_checks() {
    let cli = Cli::new();
    let program =
        |rest: &str| ["struct s_t { int32 v; void text(std::string s) { } };\nstruct e_t : s_t { };\n", rest].concat();
    cli.accepted(&[
        &program("void g() { if constexpr (false) { s_t s; s.v(); } }\n\nvoid main() {}\n"),
        &program("void g() { if constexpr (false) { s_t s; s.text(); } }\n\nvoid main() {}\n"),
        concat!(
            "struct l_t { int32 v; };\nstruct r_t { int32 v; };\nstruct d_t : l_t, r_t { };\n",
            "void g() { if constexpr (false) { d_t d; int32 n = d.v; } }\n\nvoid main() {}\n"
        ),
        &program("template<typename T> void h(T x) { s_t s; s.v(); }\n\nvoid main() {}\n"),
        &program("template<typename T> void h(T x) { e_t s; s.text(); }\n\nvoid main() {}\n"),
        concat!(
            "struct l_t { int32 v; };\nstruct r_t { int32 v; };\nstruct d_t : l_t, r_t { };\n",
            "template<typename T> void h(T x) { d_t d; int32 n = d.v; }\n\nvoid main() {}\n"
        ),
        &program("template<typename T> void h(T x) { s_t s; s.nope = 1; }\n\nvoid main() {}\n"),
        &program("template<typename T> void h(T x) { e_t s; s.nope(); }\n\nvoid main() {}\n"),
        &program("template<typename T> void h(T x) { s_t s; s.nope(); }\n\nvoid main() {}\n"),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program("void g() { if constexpr (false) { s_t s; s.nope = 1; } }\n\nvoid main() {}\n"),
                3,
                "no field `nope` on type `s_t`",
            ),
            (
                &program("void g() { if constexpr (false) { e_t s; s.nope(); } }\n\nvoid main() {}\n"),
                3,
                "no method `nope()` on type `e_t`",
            ),
            (
                &program("void g() { if constexpr (false) { s_t s; s.nope(); } }\n\nvoid main() {}\n"),
                3,
                "no method `nope()` on type `s_t`",
            ),
            (
                &program(concat!(
                    "template<typename T> void h(T x) { e_t s; s.nope(); }\n\nvoid main() {}\n",
                    "void g() { h(1); }\n"
                )),
                3,
                "no method `nope()` on type `e_t`",
            ),
        ],
    );
}

#[test]
fn field_and_method_of_one_name() {
    let cli = Cli::new();
    let message = "`d.size` is ambiguous - `size` is declared by both `b_t` and `a_t`";
    let program = |rest: &str| {
        [
            concat!(
                "struct a_t { int32 size; };\nstruct b_t { int32 size() { return 1; } };\n",
                "struct d_t : a_t, b_t { };\nvoid use(int32 n) { }\nvoid by_ref(int32& n) { }\n",
                "void by_cref(const int32& n) { }\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program("void g(bool b, std::vector<int32>& v) { d_t d; d.size = 1; }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; d.size(); }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; int32* p = &d.size; }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; int32& r = d.size; }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; auto& r = d.size; }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; by_ref(d.size); }\n\nvoid main() {}\n"),
        &program("void g(bool b, std::vector<int32>& v) { d_t d; by_cref(d.size); }\n\nvoid main() {}\n"),
        &program(concat!(
            "void g(bool b, std::vector<int32>& v) { d_t d; int64 n = sizeof(d.size); }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g(bool b, std::vector<int32>& v) { d_t d; int32 n = d.a_t::size; }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g(bool b, std::vector<int32>& v) { d_t d; if constexpr (false) { int32 ",
            "n = d.size; } }\n\nvoid main() {}\n"
        )),
        &program("int32& g(d_t& d) { return d.size; }\n\nvoid main() {}\n"),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; int32 n = d.size; }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (&program("void g(bool b, std::vector<int32>& v) { d_t d; use(d.size); }\n\nvoid main() {}\n"), 7, message),
            (
                &program(concat!(
                    "void g(bool b, std::vector<int32>& v) { d_t d; int32 n = d.size + 1; }\n\n",
                    "void main() {}\n"
                )),
                7,
                message,
            ),
            (&program("void g(bool b, std::vector<int32>& v) { d_t d; d.size += 1; }\n\nvoid main() {}\n"), 7, message),
            (&program("void g(bool b, std::vector<int32>& v) { d_t d; d.size++; }\n\nvoid main() {}\n"), 7, message),
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; if (d.size) { } }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; if (d.size > 1) { } }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; auto n = d.size; }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (
                &program(concat!(
                    "void g(bool b, std::vector<int32>& v) { d_t d; int32 n = 0; n = d.size; }\n\n",
                    "void main() {}\n"
                )),
                7,
                message,
            ),
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; int32 n = -d.size; }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (
                &program("void g(bool b, std::vector<int32>& v) { d_t d; int32 n = (d.size); }\n\nvoid main() {}\n"),
                7,
                message,
            ),
            (
                &program(concat!(
                    "void g(bool b, std::vector<int32>& v) { d_t d; int32 n = b ? d.size : 1; }\n\n",
                    "void main() {}\n"
                )),
                7,
                message,
            ),
            (
                &program(concat!(
                    "void g(bool b, std::vector<int32>& v) { d_t d; int32 n = v[d.size]; }\n\n",
                    "void main() {}\n"
                )),
                7,
                message,
            ),
            (&program("int32 g() { d_t d; return d.size; }\n\nvoid main() {}\n"), 7, message),
        ],
    );
}

#[test]
fn auto_hides_a_typed_local() {
    let cli = Cli::new();
    let program = |rest: &str| ["struct s_t { void text(std::string s) { } void num(int64 n) { } };\n", rest].concat();
    cli.accepted(&[
        &program(concat!(
            "void g(int32 k) { s_t s; std::string v = \"a\"; { auto v = 1; s.num(v); } }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g(int32 k) { s_t s; std::string v = \"a\"; { const auto v = 1; s.num(v); } }\n",
            "\nvoid main() {}\n"
        )),
        &program(concat!(
            "void g(int32 k) { s_t s; std::string v = \"a\"; int64 n = 1; { auto& v = n; ",
            "s.num(v); } }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "void g(int32 k) { s_t s; std::string v = \"a\"; auto f = [&]() { auto v = 1; ",
            "s.num(v); }; f(); }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "void g(int32 k) { s_t s; std::string v = \"a\"; switch (k) { case 1: { auto v ",
            "= 1; s.num(v); break; } default: break; } }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "void g(int32 k) { s_t s; int64 v = 1; { auto v = std::string(\"a\"); s.text(v); } }\n",
            "\nvoid main() {}\n"
        )),
    ]);
    cli.rejected(
        "member",
        &[
            (
                &program(concat!(
                    "void g(int32 k) { s_t s; std::string v = \"a\"; s.num(v); { auto v = 1; ",
                    "s.num(v); } }\n\nvoid main() {}\n"
                )),
                2,
                concat!(
                    "s_t.num() arg 1: cannot pass `std::string` where `int64` is expected ",
                    "(declared at <stdin>:1)"
                ),
            ),
            (
                concat!(
                    "struct b_t { void text(int64 n) { } };\n",
                    "struct d_t : b_t { void text(std::string s) { } };\n",
                    "void g() { d_t d; d.text(1); }\n\nvoid main() {}\n"
                ),
                3,
                concat!(
                    "d_t.text() arg 1: cannot pass a number where `std::string` is expected ",
                    "(declared at <stdin>:2)"
                ),
            ),
        ],
    );
}

#[test]
fn ambiguous_field_bound_to_a_reference() {
    let cli = Cli::new();
    let program = |rest: &str| {
        [
            concat!(
                "struct a_t { int32 size; };\nstruct b_t { int32 size() { return 1; } };\n",
                "struct d_t : a_t, b_t { };\n"
            ),
            rest,
        ]
        .concat()
    };
    cli.accepted(&[
        &program(concat!(
            "struct k_t { int32 v; k_t(const int32& n) { v = 1; } };\n",
            "void g() { d_t d; k_t k = d.size; }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "struct k_t { int32 v; bool operator==(const int32& n) { return true; } };\n",
            "void g() { d_t d; k_t k; if (k == d.size) { } }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "void use(int32 n) { }\n",
            "void g() { d_t d; auto use = [](const int32& n) { }; use(d.size); }\n\n",
            "void main() {}\n"
        )),
        &program("void g() { d_t d; std::map<int32, int32> m; m[d.size] = 1; }\n\nvoid main() {}\n"),
        &program(concat!(
            "void use(int32 n) { }\n",
            "struct o_t { void use(const int32& n) { } void g() { d_t d; use(d.size); } };\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void use(int32 n) { }\n",
            "namespace n { void use(const int32& n) { } void g() { d_t d; use(d.size); } }\n\n",
            "void main() {}\n"
        )),
        &program("using ref_t = int32&;\nvoid g() { d_t d; ref_t r = d.size; }\n\nvoid main() {}\n"),
        &program("using ref_t = int32&;\nref_t g(d_t& d) { return d.size; }\n\nvoid main() {}\n"),
    ]);
    cli.rejected(
        "member",
        &[
            (
                concat!(
                    "struct a_t { int32 size; };\nstruct b_t { static int32 size() { return 1; } };\n",
                    "struct d_t : a_t, b_t { };\nvoid g() { d_t d; int32 n = d.size; }\n\n",
                    "void main() {}\n"
                ),
                4,
                "`d.size` is ambiguous - `size` is declared by both `b_t` and `a_t`",
            ),
            (
                concat!(
                    "struct a_t { int32 size; };\nstruct b_t { int32 size() { return 1; } };\n",
                    "class d_t : public a_t, private b_t { };\nvoid g() { d_t d; int32 n = d.size; }\n",
                    "\nvoid main() {}\n"
                ),
                4,
                "`d.size` is ambiguous - `size` is declared by both `b_t` and `a_t`",
            ),
        ],
    );
}

#[test]
fn host_type_names() {
    let cli = Cli::new();
    cli.accepted(&[
        "namespace n { struct button_t { int32 x; }; }\n\nvoid main() {}\n",
        "struct button_t;\n\nvoid main() {}\n",
        "void g() { int32 button_t = 1; }\n\nvoid main() {}\n",
        "struct my_button_t { int32 x; };\n\nvoid main() {}\n",
        "namespace n { using button_t = int32; }\n\nvoid main() {}\n",
    ]);
    cli.rejected(
        "redeclared",
        &[
            (
                "struct button_t { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'button_t' - a host type has this name",
            ),
            (
                "struct proc_t { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'proc_t' - a host type has this name",
            ),
            (
                "struct color { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'color' - a host type has this name",
            ),
            (
                "struct vec2 { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'vec2' - a host type has this name",
            ),
            (
                "struct mutex { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'mutex' - a host type has this name",
            ),
            (
                "struct ui_align { int32 x; };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'ui_align' - a host type has this name",
            ),
            (
                "enum button_t { first_one };\n\nvoid main() {}\n",
                1,
                "redefinition of struct/class 'button_t' - a host type has this name",
            ),
            (
                "using button_t = int32;\n\nvoid main() {}\n",
                1,
                concat!(
                    "`button_t` is already declared as a host type, so it cannot also be ",
                    "declared as a type alias here"
                ),
            ),
        ],
    );
    for mode in MODES {
        cli.cli(
            &[&["--json"][..], mode, &["--allow", "button_t", "-"]].concat(),
            "struct button_t { int32 x; };\n\nvoid main() {}\n",
            0,
        );
    }
}

#[test]
fn lambda_without_its_return() {
    let cli = Cli::new();
    let message = "control reaches the end of this lambda without a `return`, and it returns a value";
    let program = |rest: &str| ["struct w_t { int64 v; };\nvoid log(int32 x) { }\n", rest].concat();
    cli.accepted(&[
        &program("void g() { auto f = [](int32 x) { x++; }; f(1); }\n\nvoid main() {}\n"),
        &program("void g() { auto f = [](int32 x) -> void { x++; }; f(1); }\n\nvoid main() {}\n"),
        &program(concat!(
            "void g() { auto f = [](auto x) -> int32 { if (x > 0) { return 1; } }; }\n\n",
            "void main() {}\n"
        )),
        &program("void g() { auto f = [](int32 x) -> int32 { throw \"a\"; }; f(1); }\n\nvoid main() {}\n"),
        &program(concat!(
            "void g() { auto f = [](int32 x) -> int32 { while (true) { } }; f(1); }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g() { auto f = [](int32 x) -> int32 { if (x > 0) { return 1; } return ",
            "2; }; f(1); }\n\nvoid main() {}\n"
        )),
        &program(concat!(
            "void g() { auto f = [](int32 x) { if (x > 0) { return log(x); } }; f(1); }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g() { if constexpr (false) { auto f = [](int32 y) -> int32 { y++; }; } }\n\n",
            "void main() {}\n"
        )),
        &program(concat!(
            "void g() { auto f = [](auto x) { auto h = [](int32 y) -> int32 { y++; }; }; }\n\n",
            "void main() {}\n"
        )),
        concat!("template<typename T> void h(T x) { auto f = [](int32 y) -> int32 { y++; }; }\n\n", "void main() {}\n"),
        concat!(
            "template<typename T> struct box_t { T t; void m() { auto f = [](int32 y) -> ",
            "int32 { y++; }; } };\n\nvoid main() {}\n"
        ),
    ]);
    cli.rejected(
        "return",
        &[
            (
                &program(concat!(
                    "void g() { auto f = [](int32 x) -> int32 { if (x > 0) { return 1; } }; f(1); }\n\n",
                    "void main() {}\n"
                )),
                3,
                message,
            ),
            (
                &program(concat!(
                    "void g() { auto f = [](int32 x) -> int32 { if (x > 0) { return 1; } }; }\n\n",
                    "void main() {}\n"
                )),
                3,
                message,
            ),
            (
                &program(concat!(
                    "void g() { auto f = [](int32 x) { if (x > 0) { return 1; } }; f(1); }\n\n",
                    "void main() {}\n"
                )),
                3,
                message,
            ),
            (&program("void g() { auto f = [](int32 x) -> int32 { }; f(1); }\n\nvoid main() {}\n"), 3, message),
            (
                &program(concat!(
                    "void g() { auto f = [](int32 x) { if (x > 0) { return x; } }; f(1); }\n\n",
                    "void main() {}\n"
                )),
                3,
                message,
            ),
            (
                &program(concat!(
                    "void g() { auto f = [](auto x) -> int32 { if (x > 0) { return 1; } }; f(1); }\n\n",
                    "void main() {}\n"
                )),
                3,
                message,
            ),
            (
                &program(concat!(
                    "void g() { auto f = [](int32 x) -> int32 { auto h = [](int32 y) -> int32 { ",
                    "y++; }; return h(x); }; f(1); }\n\nvoid main() {}\n"
                )),
                3,
                message,
            ),
            (&program("void g() { int32 n = [](int32 x) -> int32 { x++; }(1); }\n\nvoid main() {}\n"), 3, message),
            (&program("void g() { auto f = [](int32 x) -> w_t { x++; }; f(1); }\n\nvoid main() {}\n"), 3, message),
            ("auto f = [](int32 x) -> int32 { x++; };\n\nvoid main() {}\n", 1, message),
            ("void main() { auto f = [](int32 x) -> int32 { if (x > 0) { return 1; } }; f(1); }\n", 1, message),
        ],
    );
}

#[test]
fn local_bit_width_evidence_is_specific_to_the_width() {
    let cli = Cli::new();
    let in_scope = |body: &str, width: &str| {
        let field = format!("struct Flag {{ int32 bits : {width}; }};");
        body.replace('@', &field)
    };
    for scope in [
        "int64 main() { if constexpr (false) { @ } return 0; }",
        "int64 main() { if constexpr (sizeof(int64) > 4) { @ } return 0; }",
        "template<class T> void run() {} template<> void run<int64>() { @ } int64 main() { return 0; }",
    ] {
        for mode in MODES {
            cli.diagnostics(mode, &in_scope(scope, "-1"), 0);
            let zero = cli.diagnostics(mode, &in_scope(scope, "0"), 1);
            assert_eq!(zero[0]["message"], "`bits` needs at least 1 bit");
            let named = in_scope(scope, "width");
            for qualifier in ["const ", "constexpr "] {
                cli.diagnostics(mode, &format!("{qualifier}int64 width = 2; {named}"), 0);
            }
            cli.diagnostics(mode, &format!("float64 width = 2.0; {named}"), 0);
            let local = in_scope(&scope.replace('@', "int64 width = 2; @"), "width");
            cli.diagnostics(mode, &local, 0);
            let runtime = cli.diagnostics(mode, &format!("int64 width = 2; {named}"), 1);
            assert_eq!(runtime[0]["message"], "the number of bits of `bits` is not known at compile time");
        }
    }
    for mode in MODES {
        let plain = in_scope("int64 main() { @ return 0; }", "-1");
        assert_eq!(cli.diagnostics(mode, &plain, 1)[0]["message"], "`bits` needs at least 1 bit");
        let stored = "int64 main() { auto f = [](auto arg) { @ }; return 0; }";
        for width in ["-1", "0"] {
            cli.diagnostics(mode, &in_scope(stored, width), 0);
        }
    }
}

#[test]
fn field_lambda_needs_a_known_class_before_checking_its_initializer() {
    let cli = Cli::new();
    let record = "struct Record { int64 count; };";
    let program = |outer: &str, inner: &str| {
        format!(
            "{outer} int64 main() {{ struct Holder {{ int64 size = []() -> int64 {{
                {inner} const Record item; return 0;
            }}(); }}; Holder holder; return 0; }}"
        )
    };
    for mode in MODES {
        let known = cli.diagnostics(mode, &program(record, ""), 1);
        assert!(known[0]["message"].as_str().unwrap().contains("`item` needs an initializer"));
        cli.diagnostics(mode, &program("", record), 0);
    }
}

#[test]
fn query_formation_needs_the_selected_field() {
    let cli = Cli::new();
    let program = |extra: &str, member: &str, body: &str| {
        format!("template<class T> struct Entry {{\n    int64 bytes = sizeof(uint8[]);\n    {member}\n}};\n{extra}\nint64 main() {{ {body} return 0; }}")
    };
    for mode in MODES {
        for body in ["", "Entry<int32>* p;", "Entry<int32> a{3};", "if constexpr(false) { Entry<int32> a; }"] {
            cli.diagnostics(mode, &program("", "", body), 0);
        }
        let made = "Entry<int32> a;";
        cli.diagnostics(mode, &program("", "Entry() : bytes(1) {}", made), 0);
        cli.diagnostics(mode, &program("template<> struct Entry<int32> { int64 bytes; };", "", made), 0);
        for body in ["Entry<int32>* p; Entry<int32> a;", "Entry<int32> a; Entry<int32>* p;"] {
            let found = cli.diagnostics(mode, &program("", "", body), 1);
            assert_eq!(found.len(), 1);
            assert_eq!(found[0]["line"], 2);
            assert_eq!(found[0]["message"], "`sizeof` needs a number of elements in `uint8[]`");
        }
    }
}

#[test]
fn accessor_statements_need_their_own_body_and_side() {
    let cli = Cli::new();
    let getter = "struct Reading { property int32 count { get { return; } } };";
    let nested = |get: &str, set: &str| {
        format!("struct Stream {{ struct Reading {{ property int32 count {{ get {{ {get} return 1; }} set {{ {set} }} }} }}; }}; {MAIN}")
    };
    for mode in MODES {
        let local = format!("int64 main() {{\n{getter}\nreturn 0; }}");
        let errors = cli.diagnostics(mode, &local, 1);
        assert_eq!(errors[0]["line"], 2);
        assert_eq!(errors[0]["message"], "non-void function `count` must return a value");
        cli.diagnostics(mode, &format!("void read() {{ {getter} }}"), 0);
        cli.diagnostics(mode, &local.replace("return;", "return 1; } set { return;"), 0);
        let invalid = "int32* ptr = &5;";
        cli.diagnostics(mode, &nested(invalid, ""), 0);
        let both = cli.diagnostics(mode, &nested(invalid, invalid), 1);
        assert_eq!(both.len(), 1);
        assert_eq!(both[0]["rule"], "operand");
        cli.diagnostics(mode, &nested("", "int32 n = 5; int32* ptr = &n;"), 0);
    }
}

#[test]
fn accessor_queries_require_the_selected_property() {
    let cli = Cli::new();
    let program = |use_site: &str| {
        format!(
            "int64 compute() {{ return 1; }}
             struct Entry {{
                 property int32 size {{ get {{ return sizeof(compute); }} set {{ int32 n = 1; auto a = alignof(n); }} }}
                 property int32 other {{ get {{ return 0; }} set {{ }} }}
             }};
             int64 main() {{ Entry item; {use_site} }}"
        )
    };
    for mode in MODES {
        for use_site in
            ["return 0;", "item.other = 1; return item.other;", "if constexpr (false) { item.size = 2; } return 0;"]
        {
            cli.diagnostics(mode, &program(use_site), 0);
        }
        for (use_site, message) in [
            ("return item.size;", "`compute` is a function and has no size"),
            ("item.size = 1; return 0;", "`alignof` needs a type, not `n`"),
        ] {
            let errors = cli.diagnostics(mode, &program(use_site), 1);
            assert_eq!(errors.len(), 1);
            assert_eq!(errors[0]["line"], 3);
            assert_eq!(errors[0]["message"], message);
        }
    }
}

#[test]
fn returning_a_local_address_through_a_pointer() {
    let cli = Cli::new();
    let record = "struct Record { int64 count; };";
    let function = |body: &str| format!("{record}\nRecord* pick(bool flag) {{\n{body}\nreturn ptr;\n}}");
    let binding = "Record item; Record* ptr = &item;";
    cli.accepted(&[
        "int64* pick() { int64 n = 1; return &n; }",
        "int64* pick() { int64 n = 1; int64* ptr = &n; return ptr; }",
        &function(&format!("static {binding}")),
        &function(&format!("thread_local {binding}")),
        &function(&format!("{binding} ptr = nullptr;")),
        &function(&format!("{binding} if (flag) ptr = nullptr;")),
        &function(&format!("{binding} Record*& alias = ptr; alias = nullptr;")),
        &function(&format!("{binding} Record** alias = &ptr; *alias = nullptr;")),
        &format!("{record} Record* pick(Record& item) {{ Record* ptr = &item; return ptr; }}"),
        &format!(
            "{record} void clear(Record*& p) {{ p = nullptr; }} Record* pick() {{ {binding} clear(ptr); return ptr; }}"
        ),
        &format!(
            "struct Record {{ Record* operator&() {{ return nullptr; }} }}; Record* pick() {{ {binding} return ptr; }}"
        ),
        &format!(
            "{record} Record* operator&(Record& r) {{ return nullptr; }} Record* pick() {{ {binding} return ptr; }}"
        ),
    ]);
    let message = "`item` ends with this function, so its address cannot be returned";
    cli.rejected("return", &[(&function(binding), 4, message)]);
}

#[test]
fn optional_cast_payload_domains() {
    let cli = Cli::new();
    cli.accepted(&[
        "void collect() {\n    json_value item;\n    auto text = static_cast<std::optional<std::string>>(item);\n}\n",
    ]);
}

#[test]
fn intrinsic_call_sites() {
    let cli = Cli::new();
    let alias = "void f() { float32 low; float64 high; using Limit = decltype(std::max(low, high)); }";
    let pointer = "void g() {\n    decltype(std::max(1.0f, 2.0))* limit = nullptr;\n}";
    cli.check_pair(alias, &alias.replace("float32", "float64"), "intrinsics", 1);
    cli.check_pair(pointer, &pointer.replace("2.0", "2.0f"), "intrinsics", 2);
    let unread = "bool test = noexcept(std::max(1.0f, 2.0));";
    let read = "using Limit = decltype(std::max(1.0f, 2.0));";
    let call = "std::max(1.0f, 2.0);";
    cli.accepted(&[
        &format!("void f() {{ {unread} }}"),
        &format!("void f() {{ {unread} if constexpr (false) {{ {call} }} }}"),
        &format!("void f(auto x) {{ {call} }}"),
        &alias.replace("std::max", "std::max<float64>"),
        "float32 a; void f(float64 b) { float64 a = b; using T = decltype(std::max(a, b)); }",
    ]);
    let expanded = pointer.replace("std::max", "LARGER");
    cli.write("part.em", &format!("#pragma once\n#define LARGER(a,b) std::max(a,b)\n{expanded}"));
    cli.write("main.em", &format!("#include \"part.em\"\n{MAIN}"));
    for mode in MODES {
        for body in [format!("{unread} {read}"), format!("{read} {unread}"), format!("{call} {call}")] {
            let source = format!("void f() {{ {body} }}");
            let report = cli.lint(mode, &source, error("intrinsics"));
            assert_eq!(report["diagnostics"].as_array().unwrap().len(), 1);
            let only = [mode, &["--rules", "intrinsics", "--allow", "max"]].concat();
            cli.lint(&only, &source, error("intrinsics"));
        }
        let report = cli.main_file(mode, error("intrinsics"));
        assert_eq!(report["findings"][0]["file"], "part.em");
        assert_eq!(report["findings"][0]["line"], 4);
        cli.lint(&[mode, &["--skip", "intrinsics"]].concat(), pointer, Expect::default());
        assert!(cli.diagnostics(mode, pointer, 0).is_empty());
        assert_eq!(cli.diagnostics(mode, &format!("void g() {{ {call} }}"), 1)[0]["rule"], "intrinsics");
    }
}

#[test]
fn enumerator_and_local_sites() {
    let cli = Cli::new();
    let types = "template<class T> struct Box {}; template<> struct Box<int64>";
    let method = "int64 size() { enum Unit { size }; int64 size = 2; return 1; }";
    for call in ["", "box.size();"] {
        let source = format!("{types} {{ {method} }}; int64 main() {{ Box<int64> box; {call} return 0; }}");
        cli.check_pair(&source, &source.replace("int64 size =", "int64 width ="), "redeclared", 1);
        for mode in MODES {
            let only = [mode, &["--rules", "redeclared"]].concat();
            let report = cli.lint(&only, &source, error("redeclared"));
            assert!(report["findings"][0]["message"].as_str().unwrap().contains("once as an enumerator"));
            cli.lint(&only, &source.replace("enum Unit", "enum class Unit"), Expect::default());
        }
    }
}

#[test]
fn selected_void_initializer() {
    let cli = Cli::new();
    let message = "a call without a result is used as a value";
    let getter = "void notify() {}\nstruct Box { property int64 size { get { int64 n = true ?\n notify() : 2; return n; } } };\nint64 main() { Box box; return box.size; }";
    let setter = "void notify() {}\nstruct Box { property int64 size { get { return 0; } set { int64 n = true ? notify() : 2; } } };\nint64 main() { Box box; box.size = 2; return 0; }";
    let field = "void notify() {}\nint64 main() { struct Box { int64 size = []() -> int64 { int64 n = true ? notify() : 2; return n; }(); }; Box box; return 0; }";
    cli.rejected("convert", &[(getter, 3, message), (setter, 2, message), (field, 2, message)]);
    cli.accepted(&[
        &getter.replace("void notify() {}", "int64 notify() { return 1; }"),
        &setter.replace("true ? notify()", "true ? 3"),
        &field.replace("notify() :", "1 :"),
        &getter.replace("true ?", "false ?"),
        &getter.replace("return box.size;", "return 0;"),
        &setter.replace("box.size = 2; return 0;", "return box.size;"),
        &getter.replace("void notify() {}", "void notify() {} void notify(int64 n) {}"),
        &getter.replace("int64 n = true ?\n notify() : 2; return n;", "defer (void)(true ? notify() : 2); return 1;"),
        "void notify() {} template<class T> struct Box {}; template<> struct Box<int64> { int64 x = []() -> int64 { int64 n = true ? notify() : 1; return n; }(); };",
    ]);
    for mode in MODES {
        let both = setter.replace("return 0; } set", "int64 a = true ? notify() : 2; return a; }\n set");
        let selected = cli.diagnostics(&[mode, &["--allow", "notify"]].concat(), &both, 1);
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0]["line"], 3);
        assert_eq!(selected[0]["message"], message);
    }
}

#[test]
fn demanded_result_binding() {
    let cli = Cli::new();
    let pair = "(int64, int64) get(int64 x) { return (x, x); }\n";
    let generic =
        format!("{pair}template<class T> void run(T x) {{\n auto (a, b) = get(3); }}\nvoid use_it() {{ run(1); }}");
    let lambda =
        format!("{pair}void run() {{ auto read = [](auto key) {{\n auto (a, b) = get(3); return a; }}; read(1); }}");
    let message =
        "the compiler counts the results of `std::get` here, not those of your `get`; give your function another name";
    cli.rejected("call-type", &[(&generic, 3, message), (&lambda, 3, message)]);
    cli.accepted(&[
        &generic.replace("run(1);", ""),
        &generic.replace("get", "parts"),
        &generic.replace("run(1);", "if constexpr (false) { run(1); }"),
        &lambda.replace("read(1);", ""),
        &lambda.replace("get", "parts"),
        &lambda.replace("read(1);", "auto other = [](auto key) { return key; }; other(1);"),
        &generic.replace("auto (a, b)", "auto [a, b]"),
        &generic.replace("auto (a, b)", "if constexpr (false) { auto (a, b)").replace("get(3);", "get(3); }"),
        &generic.replace("void use_it", "void run(int32 n) {} void use_it"),
        &generic.replace("template<class T>", "int64 get(std::string s) { return 1; } template<class T>"),
    ]);
}

#[test]
fn required_index_address_type() {
    let cli = Cli::new();
    let message = "cannot form this `decltype` template argument from the address of an indexed element";
    let pointer = "int64 main() { int32 x = 1; int32* p = &x;\n static_assert(std::is_same_v<\n decltype(&p[1]), int32*>); return 0; }";
    let vector = "int64 main() { std::vector<int64> items;\n static_assert(std::is_same_v<decltype(&items[0]), int64*>); return 0; }";
    let record = "struct Item { int64 key; };\nint64 main() { std::vector<Item> items;\n static_assert(std::is_same_v<decltype(&items[0]), Item*>); return 0; }";
    cli.rejected("declaration", &[(pointer, 3, message), (vector, 2, message), (record, 3, message)]);
    cli.accepted(&[
        &pointer.replace("&p[1]), int32*", "p[1]), int32&"),
        &pointer.replace("&p[1]", "&x"),
        &vector.replace("&items[0]), int64*", "items[0]), int64&"),
        &vector.replace("static_assert", "if constexpr (false) static_assert"),
        "void f() { int64* p; using Address = decltype(&p[0]); }",
        &vector.replace("items[0]", "items[index]").replace("static_assert", "int64 index = 0; static_assert"),
        &vector.replace("std::vector<int64>", "List").replace(
            "int64 main",
            "struct List { int64 n; int64& operator[](int64 i) { return this->n; } }; int64 main",
        ),
        &record.replace("int64 key;", "int64 key; Item* operator&() { return nullptr; }"),
    ]);
}

#[test]
fn imported_variable_and_local() {
    let cli = Cli::new();
    let source =
        "namespace config { int64 size = 4; }\nint64 main() { using config::size;\n int64 size = 3; return size; }";
    let message = "`using` brings in `size`, but a variable with that name is declared in the same scope";
    cli.rejected("redeclared", &[(source, 3, message)]);
    cli.accepted(&[
        &source.replace("int64 size = 3;", ""),
        &source.replace("int64 size = 3;", "{ int64 size = 3; }"),
        &source.replace("int64 size = 3;", "int64 width = 3;"),
        &source.replace("using config::size;", "using namespace config;"),
        &source.replace("using config::size;", "{ using config::size; }"),
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--rules", "redeclared", "--allow", "size"]].concat(), source, error("redeclared"));
        cli.diagnostics(mode, &source.replace("main", "run"), 0);
    }
}

#[test]
fn direct_property_initializer_use() {
    let cli = Cli::new();
    let source = "void notify() {}\nstruct Box { property int64 size { get { return 0; } set { int64 n = true ? notify() : 2; } } };\nint64 main() { Box b; b.size = 3; return 0; }";
    let setter = |usage: &str| source.replace("b.size = 3; return 0;", usage);
    cli.accepted(&[
        &setter("if constexpr (true) return 0; defer { b.size = 3; }"),
        &setter("return 0; defer { b.size = 3; }"),
        &setter("if constexpr (true) return 0; b.size = 3; return 0;"),
        &setter("if constexpr (false) { b.size = 3; } return 0;"),
        &setter("return b.size;"),
    ]);
    cli.check_pair(source, &setter("return 0;"), "convert", 2);
    let field = "void notify() {}\nstruct Box { int64 size = []() -> int64 { int64 n = true ? notify() : 1; return n; }(); };\nint64 main() { return 0; }";
    cli.check_pair(field, &field.replace("true ?", "false ?"), "convert", 2);
    cli.accepted(&[
        &field.replace("void notify() {}", "int64 notify() { return 0; }"),
        &field.replace("struct Box", "template<class T> struct Box"),
    ]);
}

#[test]
fn independent_intrinsic_statements() {
    let cli = Cli::new();
    let query = "using M = decltype(std::max(1.0f, 2.0));";
    let conversion = "int32 y = \"s\";";
    for mode in MODES {
        for (first, second) in [(query, conversion), (conversion, query)] {
            let text = format!("void main() {{ {first} {second} }}");
            let found = cli.diagnostics(mode, &text, 1);
            assert_eq!(found.len(), 2, "{found:?}");
            for rule in ["convert", "intrinsics"] {
                let only = cli.diagnostics(&[mode, &["--rules", rule]].concat(), &text, 1);
                assert_eq!(only.len(), 1);
                assert!(found.contains(&only[0]));
            }
            cli.lint(mode, &text.replace("2.0", "2.0f"), error("convert"));
            cli.lint(mode, &text.replace("\"s\"", "1"), error("intrinsics"));
        }
    }
}

#[test]
fn explicit_import_is_not_a_host_name() {
    let cli = Cli::new();
    let text = "namespace n { int64 x = 4; } void main() { using n::x; int64 x = 3; }";
    for mode in MODES {
        for name in ["using", "x", "n"] {
            let flags = [mode, &["--allow", name]].concat();
            cli.lint(&flags, text, error("redeclared"));
            cli.lint(&flags, &text.replace("int64 x = 3;", "int64 y = 3;"), Expect::default());
        }
    }
}

#[test]
fn distinct_enumerator_sites_after_proof() {
    let cli = Cli::new();
    let first = "template<> struct Box<int64> { int64 size() { enum Unit { size }; int64 size = 2; return 1; } };";
    let second = first.replace("Box<int64>", "Box<int32>");
    let pair = |other: &str| {
        format!("template<class T> struct Box {{}}; {first} {other} void main() {{ Box<int64> a; Box<int32> b; }}")
    };
    for mode in MODES {
        let one = cli.lint(mode, &pair(&second), error("redeclared"));
        assert_eq!(one["diagnostics"].as_array().unwrap().len(), 1);
        for other in [second.replace("size", "width"), format!("\n{second}")] {
            let found = cli.diagnostics(mode, &pair(&other), 1);
            assert_eq!(found.len(), 2, "{found:?}");
            assert_ne!(found[0], found[1]);
        }
    }
}

#[test]
fn allow_only_host_redeclarations() {
    let cli = Cli::new();
    let host = "int64 render(int64 a);";
    let conflict = "namespace app { int64 render() { return 1; } enum E { render }; }";
    let both = format!("{host} {conflict} void main() {{}}");
    for mode in MODES {
        let allowed = [mode, &["--allow", "render"]].concat();
        let user = cli.lint(mode, conflict, error("redeclared"));
        let found = cli.diagnostics(mode, &both, 1);
        assert_eq!(found.len(), 2);
        assert!(found.iter().all(|d| d["rule"] == "redeclared"));
        cli.lint(&allowed, host, Expect::default());
        let kept = cli.lint(&allowed, &both, error("redeclared"));
        assert_eq!(kept["diagnostics"], user["diagnostics"]);
        let unrelated = conflict.replace("render", "width");
        cli.lint(&allowed, &unrelated, error("redeclared"));
        cli.lint(&[mode, &["--allow", "width"]].concat(), &unrelated, error("redeclared"));
        for (name, text) in [
            ("render", host),
            ("normal", "int64 normal = 1;"),
            ("key_down", "enum E { key_down };"),
            ("nullptr_t", "struct nullptr_t {};"),
        ] {
            cli.lint(mode, text, error("redeclared"));
            cli.lint(&[mode, &["--allow", name]].concat(), text, Expect::default());
        }
    }
}

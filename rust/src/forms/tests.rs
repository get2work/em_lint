use super::answers::ANSWERS;
use super::{
    rule_class_forms, rule_literal, rule_reserved_names, rule_statement_forms, rule_statement_syntax,
    rule_syntax_forms, rule_template_forms,
};
use crate::base::{Finding, State, Unit};
use crate::pp::{build, Source};

type Rule = fn(&Unit, &State) -> Vec<Finding>;

const RULES: [Rule; 7] = [
    rule_statement_syntax,
    rule_literal,
    rule_reserved_names,
    rule_class_forms,
    rule_statement_forms,
    rule_syntax_forms,
    rule_template_forms,
];

#[track_caller]
fn check(rule: Rule, cases: &[(&str, &str)]) {
    for &(text, expected) in cases {
        let source = Source { text: Some(text), ..Source::default() };
        let (unit, state) = build(&source, false, &[]).expect("readable");
        let found: Vec<String> =
            rule(&unit, &state).into_iter().map(|f| format!("{}: {}", f.line, f.message)).collect();
        let expected: Vec<&str> = expected.split('|').filter(|one| !one.is_empty()).collect();
        assert_eq!(found, expected, "{text}");
        let all: usize = RULES.iter().map(|rule| rule(&unit, &state).len()).sum();
        assert_eq!(all, expected.len(), "another rule reports {text}");
    }
}

fn in_main(body: &str) -> String {
    format!("int64 main() {{\n{body}\nreturn 0; }}")
}

#[track_caller]
fn check_main(rule: Rule, cases: &[(&str, &str)]) {
    for &(body, expected) in cases {
        let expected = if expected.is_empty() { String::new() } else { format!("2: {expected}") };
        check(rule, &[(&in_main(body), &expected)]);
    }
}

#[test]
fn escapes() {
    let unknown = |letter: &str| format!("unknown escape sequence `\\{letter}`");
    for letter in ["q", "e", "s", "d", "8", "9", "X", "g", "%", "[", "/", " "] {
        check_main(rule_literal, &[(&format!("std::string s = \"a\\{letter}b\";"), &unknown(letter))]);
    }
    for letter in
        ["a", "b", "f", "n", "r", "t", "v", "0", "?", "'", "\"", "\\", "101", "377", "1234", "x41", "xff", "x041"]
    {
        check_main(rule_literal, &[(&format!("std::string s = \"a\\{letter}\";"), "")]);
    }
    check_main(
        rule_literal,
        &[
            (r#"s = "a\u00e4b";"#, r"`\u` is not supported; write the bytes as `\xHH`"),
            (r#"s = "a\U000000e4b";"#, r"`\U` is not supported; write the bytes as `\xHH`"),
            (r#"s = "a\xgb";"#, r"`\x` needs a hexadecimal digit"),
            (r#"s = "\x100";"#, r"`\x100` does not fit one byte"),
            (r#"s = "a\x00041b";"#, r"`\x00041b` does not fit one byte"),
            (r#"s = "a\777b";"#, r"`\777` does not fit one byte"),
            (r#"s = "\400";"#, r"`\400` does not fit one byte"),
            (r#"s = L"\777";"#, ""),
            (r#"s = L"\q";"#, r"unknown escape sequence `\q`"),
            (r#"s = L"\u00e4";"#, r"`\u` is not supported; write the bytes as `\xHH`"),
            (r"c = L'\x1F600';", r"`\x1F600` does not fit one `wchar`"),
            (r"c = '\xff';", ""),
            (r#"s = L"\x10000";"#, r"`\x10000` does not fit one `wchar`"),
            (r"c = '\x100';", r"`\x100` does not fit one byte"),
            (r"c = '\q';", r"unknown escape sequence `\q`"),
            (r#"s = L"\x1234"; t = R"(a\q)"; u = "\x0041";"#, ""),
            (r#"s = "a\\q"; t = "\\x100";"#, ""),
            (r#"s = "\q\q"; t = "\q";"#, r"unknown escape sequence `\q`|2: unknown escape sequence `\q`"),
        ],
    );
}

#[test]
fn places_of_escapes() {
    let bad = r"1: unknown escape sequence `\q`";
    check(
        rule_literal,
        &[
            ("[[dll(\"C:\\windows\\system32\\q.dll\", \"f\")]] int64 f();", ""),
            ("#pragma comment(\"a\\q\")\nint64 a;", ""),
            ("template<class T> void f(T a) { s = \"\\q\"; }", bad),
            ("template<class T> void f(T a) { c = 'ab'; }", "1: a character literal holds one character"),
            ("static_assert(true, \"a\\qb\");", bad),
        ],
    );
}

#[test]
fn characters_and_numbers() {
    check_main(
        rule_literal,
        &[
            ("c = '';", "a character literal needs a character"),
            ("c = 'ab';", "a character literal holds one character"),
            ("c = L'';", "a character literal needs a character"),
            ("c = L'ab';", "a character literal holds one character"),
            ("c = '\t';", ""),
            ("c = 'ä';", "`ä` does not fit one `char`; write `L'ä'`"),
            ("c = 'a'; d = L'ä'; e = '\\''; f = L'a'; g = 1'000'000; h = 0xFF'FF;", ""),
            ("a = 1e400;", "`1e400` is too large for a number"),
            ("a = 1e39f;", "`1e39f` is too large for a `float32`"),
            ("a = 3.5e38f;", "`3.5e38f` is too large for a `float32`"),
            ("a = 1e39F;", "`1e39F` is too large for a `float32`"),
            ("a = 1e400L;", "`1e400L` is too large for a number"),
            ("a = -1e400;", "`1e400` is too large for a number"),
            ("a = 1e39; b = 1e-400; c = 1e38f; d = 0x1e999; e = 1.5; f = 0x1ff; g = 1e39L; h = 18446744073709551615;", ""),
        ],
    );
}

#[test]
fn reserved_names() {
    let taken = |word: &str| format!("`{word}` is a keyword and cannot be used as a name");
    let words =
        "export register mutable thread_local typename volatile concept class new explicit virtual friend requires";
    for word in words.split(' ') {
        check_main(rule_reserved_names, &[(&format!("int64 {word} = 1;"), &taken(word))]);
    }
    for word in ["mutable", "typename"] {
        check(rule_reserved_names, &[(&format!("struct S {{ int64 {word}; }};"), &format!("1: {}", taken(word)))]);
    }
    check_main(rule_reserved_names, &[("register int64 a = 1;", &taken("register"))]);
    let export = format!("1: {}", taken("export"));
    check(
        rule_reserved_names,
        &[
            ("struct S { int64 export; };", &export),
            ("int64 f(int64 a, int64 export) { return 1; }", &export),
            ("int64 export() { return 1; }", &export),
            ("struct export { int64 a; };", &export),
            ("enum E { a, export };", &export),
            ("int64 f(int64 register) { return 1; }", &format!("1: {}", taken("register"))),
            ("int64 thread_local() { return 1; }", &format!("1: {}", taken("thread_local"))),
            ("int64 delete() { return 1; }", &format!("1: {}", taken("delete"))),
            ("template<class T> struct S { int64 export; };", ""),
            ("template<class T> int64 f(T a) { int64 class = 1; return 1; }", ""),
            ("int64 g(int64 volatile) { return 1; }", ""),
            ("struct S { T* operator new(int64 a) = delete; void operator delete(void* p) = delete; };", ""),
        ],
    );
    check_main(
        rule_reserved_names,
        &[("int64 match = 1; int64 import = 2; int64 module = 3; int64 final = 4; int64 volatile* p = q; auto f = [a]() mutable { }; int64* b = new int64;", "")],
    );
}

#[test]
fn classes() {
    let access = "1: `private` needs a `:` and applies to everything after it";
    let one = "1: only `0`, `default` or `delete` can follow this `=`";
    check(
        rule_class_forms,
        &[
            ("struct A { private int64 v; };", access),
            ("struct A { public: int64 a; private int64 v; };", access),
            ("struct A { private int64 f() { return 1; } };", access),
            ("class A { public int64 v; };", "1: `public` needs a `:` and applies to everything after it"),
            ("struct A { private: int64 v; protected: int64 w; public: int64 f() { return 1; } };", ""),
            ("struct B : A { override int64 f() { return 1; } };", "1: `override` belongs behind the parameters"),
            (
                "struct B : A { override virtual int64 f() { return 1; } };",
                "1: `override` belongs behind the parameters",
            ),
            ("struct B : A { final int64 f() { return 1; } };", "1: `final` belongs behind the parameters"),
            ("struct B : A { int64 f() override { return 1; } int64 g() final { return 1; } int64 override; };", ""),
            ("struct A { virtual int64 f() = 1; };", one),
            ("struct A { virtual int64 f() = 2; };", one),
            ("constexpr int64 z = 0; struct A { virtual int64 f(int64 a) = z; };", one),
            ("struct A { virtual int64 f() = 0; A() = default; A(const A& o) = delete; };", ""),
            (
                "struct S { int64 operator int64() { return 1; } };",
                "1: a conversion function has no return type; write `operator int64()`",
            ),
            (
                "struct S { auto operator int64() { return 1; } };",
                "1: a conversion function has no return type; write `operator int64()`",
            ),
            ("struct S { operator int64(int64 a) { return 1; } };", "1: a conversion function takes no parameters"),
            ("struct S { operator int64() { return 1; } int64 operator+(int64 a) { return a; } };", ""),
            ("struct B : public public A { };", "1: a base takes one access word"),
            ("struct B : virtual virtual A { };", "1: a base takes one `virtual`"),
            ("struct B : public private A { };", "1: a base takes one access word"),
            ("struct B : public A, private C { }; struct D : virtual public A { };", ""),
            ("template<class T> struct A { private int64 v; };", ""),
        ],
    );
}

#[test]
fn statements() {
    let first = "a `case` or `default` after it";
    check_main(
        rule_statement_forms,
        &[
            ("for (int64 i = 0; int64 a = 1, b = 2; i++) { break; }", "a condition declares one name"),
            ("for (int64 i = 0, j = 1; int64 a = f(1, b = 2); i++, j = 1) { break; }", ""),
            ("for (int64 i = 0; int64 a; i++) { break; }", "the condition `a` needs a value"),
            ("while (int64 a = 1, b = 2) { break; }", "a condition declares one name"),
            ("if (int64 a = 1, b = 2) { }", "a condition declares one name"),
            ("if (int64 a = f(1, b = 2)) { } if (int64 a = 1, b = 2; a) { } while (int64 a = 1) { }", ""),
            ("for (auto x : v) { } for (;;) { }", ""),
            ("n = reinterpret_cast(5);", "`reinterpret_cast` needs a type in `<...>`"),
            ("n = const_cast(5);", "`const_cast` needs a type in `<...>`"),
            ("n = dynamic_cast(5);", "`dynamic_cast` needs a type in `<...>`"),
            ("n = alignof();", "`alignof` needs a type"),
            ("int64 a = 1; int64 b = alignof(a);", "`alignof` needs a type, not `a`"),
            ("return static_cast(5);", "`static_cast` needs a type in `<...>`"),
            ("return static_cast<int64>(5);", ""),
            ("return sizeof();", "`sizeof` needs a type or a value"),
            ("return sizeof( ) + 1;", "`sizeof` needs a type or a value"),
            ("return sizeof(int64) + sizeof(a) + alignof(int64) + alignof(other_t);", ""),
            ("[[fallthrough]];", "`[[fallthrough]]` stands only inside a `switch`"),
            ("switch (n) { case 1: n = 2; [[fallthrough]]; }", &format!("`[[fallthrough]]` needs {first}")),
            ("switch (n) { case 1: n = 2; [[fallthrough]]; case 2: break; }", ""),
            ("while (n) { [[fallthrough]]; }", "`[[fallthrough]]` stands only inside a `switch`"),
            (
                "switch (n) { case 1: [[fallthrough]]; n = 2; case 2: break; }",
                &format!("`[[fallthrough]]` needs {first}"),
            ),
            (
                "switch (n) { case 1: auto f = []() { [[fallthrough]]; }; break; }",
                "`[[fallthrough]]` stands only inside a `switch`",
            ),
            (
                "switch (n) { case 1: if (n) { [[fallthrough]]; } case 2: break; default: s = \"[[fallthrough]];\"; }",
                "",
            ),
            ("switch (n) { case 1: { [[fallthrough]]; } case 2: break; }", ""),
        ],
    );
}

#[test]
fn functions_have_no_size() {
    let main = |rest: &str| format!("int64 f() {{ return 1; }}\nint64 main() {{ {rest} return 0; }}");
    let bad = "2: `f` is a function and has no";
    check(
        rule_statement_forms,
        &[
            (&main("int64 n = sizeof(f);"), &format!("{bad} size")),
            (&main("int64 n = alignof(f) + f();"), "2: `alignof` needs a type, not `f`"),
            (&main("int64 n = sizeof(f());"), ""),
            (
                "struct T { int64 g() { return 1; } int64 v; };\nint64 main() { return sizeof(T::g) + sizeof(T::v); }",
                "2: `T::g` is a function and has no size",
            ),
            (&main("int64 f = 1; int64 n = sizeof(f);"), ""),
            (&main("auto g = [](int64 f) { return sizeof(f); };"), ""),
            (&main("auto g = [](int64 a = sizeof(f)) { return a; };"), ""),
            (&format!("struct S {{ int64 f; int64 g() {{ return sizeof(f); }} }};\n{}", main("")), ""),
            (&format!("int64 f(int64 a) {{ return a; }}\n{}", main("int64 n = sizeof(f);")), ""),
            (&format!("using f = int64;\n{}", main("int64 n = sizeof(f);")), ""),
        ],
    );
    let unit = Unit::new(&main("int64 n = sizeof(f);"), "x.em").expect("readable");
    let mut state = State::default();
    state.macros.insert("f".to_string());
    assert!(rule_statement_forms(&unit, &state).is_empty());
}

#[test]
fn templates() {
    let bad = "1: `typename` needs a name with `::`";
    let main = " int64 main() { return f(1); }";
    let size = "template<class T> int64 f(T a) { return sizeof...(T); }";
    let fold = "template<class T> int64 f(T a) { return (a + ...); }";
    check(
        rule_template_forms,
        &[
            ("template<class T> int64 f(typename T a) { return 0; }", bad),
            ("template<typename T> int64 f(int64 b, typename T a) { return 0; }", bad),
            ("template<class T> typename T f(T a) { return a; }", bad),
            ("template<class T> int64 f(T a) { typename T b = a; return 1; }", bad),
            ("template<class T> int64 f(typename int64 a) { return 1; }", bad),
            ("struct S { int64 a; }; int64 f(typename S a) { return 1; }", bad),
            ("template<class T> typename T::type f(typename T::type a) { typename T::type b = a; return 1; }", ""),
            ("template<typename T, typename U> int64 f(T a, U b) { return 0; }", ""),
            (&format!("{size}{main}"), "1: `T` is no parameter pack"),
            (&format!("{fold}{main}"), "1: `a` is no parameter pack"),
            (size, ""),
            (fold, ""),
            (&format!("template<class... T> int64 f(T... a) {{ return sizeof...(T) + (a + ...); }}{main}"), ""),
            (&format!("{size} template<class T> int64 f(T a, T b) {{ return 1; }}{main}"), ""),
            (&format!("{size} template<class T> int64 g(T a) {{ return f(a); }}"), ""),
        ],
    );
}

#[test]
fn answers_of_the_compiler() {
    let all: Rule = |unit, state| RULES.iter().flat_map(|rule| rule(unit, state)).collect();
    check(all, ANSWERS);
}

#[test]
fn values_in_place_of_parameters() {
    let value = |text: &str| format!("1: a parameter needs a type, but this is the value `{text}`");
    check(
        rule_syntax_forms,
        &[
            ("void f({}) { }", &value("{")),
            ("int32 f(\"text\") { return 1; }", &value("\"text\"")),
            ("void g(0) { }", &value("0")),
            ("int32 one(true) { return 1; }", &value("true")),
            ("void b((int64)5) { }", &value("(")),
            ("int64 rank(nullptr) { return 2; }", &value("nullptr")),
            ("template<class T> void h(2.5) { }", &value("2.5")),
            ("int32 two(int32 a, -1) { return a; }", &value("-")),
            ("struct S { explicit S(2.5, int64 a) : v(a) { } int64 v; };", &value("2.5")),
            ("struct S { int64 v; S() : v(5) { } S(int64 a) : S() { } };", ""),
            ("int64 g(5); std::map<int64, int64> h(int64 a = 5, int64 b = -1) { return {}; }", ""),
            ("template<int64 A, int64 B> struct P { }; void f(P<1, 2> a) { if (true) { } while (false) { } }", ""),
        ],
    );
}

#[test]
fn missing_operands_and_operators() {
    check_main(
        rule_syntax_forms,
        &[
            ("char c = (char)();", "the cast to `char` needs a value"),
            ("return 1.0 / static_cast<float64>();", "`static_cast` needs a value in `(...)`"),
            ("int64 a = static_cast<int64>(0, 1);", "`static_cast` takes one value"),
            ("if ( == 1) { }", "expected a value before `==`"),
            ("int64 m = %k;", "expected a value before `%`"),
            ("w[ ] = 1;", "expected an index in `[]`"),
            ("int64 n = sizeof(int64) 2;", "expected an operator or `;` before `2`"),
            ("return (int64)(b 2.0);", "expected an operator or `)` before `2.0`"),
            ("auto f = [](uint32 a a, int64 b) { };", "expected `,` or `)` before `a`"),
            ("s. (1.0);", "expected a name after `.`"),
            ("int64 n == 0;", "a declaration takes its value with `=`, not `==`"),
            ("int64& r == g;", "a declaration takes its value with `=`, not `==`"),
            ("int64 a = 1, int64 b = 2;", "expected a name after `,`, not `int64`"),
            ("defer n++;", ""),
            ("int64 a = std::abs((int64)());", "the cast to `int64` needs a value"),
            ("int64 a = reinterpret_cast<int64>();", "`reinterpret_cast` needs a value in `(...)`"),
            ("if (&& true) { }", "expected a value before `&&`"),
            ("int64 a = ^ 1;", "expected a value before `^`"),
            ("int64 a = .b;", "expected a value before `.`"),
            ("std::vector<int64> w; int64 a = w[];", "expected an index in `[]`"),
            ("std::vector<int64> w; w[].size();", "expected an index in `[]`"),
            ("std::string b; auto a = (b \"x\");", "expected an operator or `)` before `\"x\"`"),
            ("auto f = [](std::string a a) { };", "expected `,` or `)` before `a`"),
            ("auto f = [](int64 a b = 1) { };", "expected `,` or `)` before `b`"),
            ("std::string* p = nullptr; p->(1);", "expected a name after `->`"),
            ("int64* p == nullptr;", "a declaration takes its value with `=`, not `==`"),
            ("std::string s == \"a\";", "a declaration takes its value with `=`, not `==`"),
            ("int64 n < 1;", "a declaration takes its value with `=`, not `<`"),
            ("int64 W<int64>::* d = &W<int64>::x;", ""),
            ("int64 a = 1, std::string b;", "expected a name after `,`, not `std`"),
            ("int64 a = 1, int64* b = nullptr;", "expected a name after `,`, not `int64`"),
            ("for (int64 i = 0, int64 j = 1; i < j; i++) { }", "expected a name after `,`, not `int64`"),
            (
                "bool c = s == \"a\"; c = *p == 1; int64 a = 1, b = int64(2); S s = {.a = 1}; auto x = new int64[]{1};",
                "",
            ),
            ("auto f = [](out S a, const std::string& b) -> S { return a; }; if (a && b) { } T(&&r)[2] = a;", ""),
            ("int64 w[] = {1, 2}; int64 a = (int64)(1); bool b = (a == 1); defer a = a + 1; a = a / 2;", ""),
            ("int64 a = static_cast<int64>(std::max<int64>(1, 2)); auto f = [](int64 a, int64 b) { };", ""),
            ("std::map<int64, int64> m; for (int64 i = 0, j = 1; i < j; i++) { } S s{1, .b = 2};", ""),
            ("auto f = []<class T, int64 N = 2>(T a) { }; std::function<int64()> g;", ""),
        ],
    );
    check(
        rule_syntax_forms,
        &[
            ("template<typename T auto> struct S { };", "1: expected `,` or `>` before `auto`"),
            ("struct S { int64* p, int64 n; };", "1: expected a name after `,`, not `int64`"),
            ("template<class T T> struct S { };", "1: expected `,` or `>` before `T`"),
            ("template<int64 N M> struct S { };", "1: expected `,` or `>` before `M`"),
            ("enum E { a == 1 };", "1: an enumerator takes its value with `=`, not `==`"),
            ("enum class E { a },", "1: expected `;` after this type, not `,`"),
            ("void f(new int64(1)) { }", "1: a parameter needs a type, but this is the value `new`"),
            ("void f([]() { }) { }", "1: a parameter needs a type, but this is the value `[`"),
            ("void f([[maybe_unused]] int64 a) { } enum E { a = 1 == 1, b }; struct S { enum { x }; } s, t;", ""),
            ("template<class T, int64 N = 1> struct S { }; template<typename T, typename U> struct R { };", ""),
        ],
    );
}

#[test]
fn members_out_of_place() {
    check(
        rule_syntax_forms,
        &[
            ("struct S { int64 v; println(1); };", "1: a call can stand only inside a function"),
            ("namespace n { std::format(\"{}\", 1); }", "1: a call can stand only inside a function"),
            ("struct S { },", "1: expected `;` after this type, not `,`"),
            ("struct S { S() = 1; };", "1: only `0`, `default` or `delete` can follow this `=`"),
            (
                "struct B { B(int64 a) { } }; struct S : B { B(int64 a) { } };",
                "1: `B` needs a return type, or a constructor the name of its class",
            ),
            ("struct S { S() = other(1) { } };", "1: only `0`, `default` or `delete` can follow this `=`"),
            (
                "template<class T> struct S { T v; other(T a) : v(a) { } };",
                "1: `other` needs a return type, or a constructor the name of its class",
            ),
            ("template<class T> struct S { S(T a) { } S() = default; }; struct R { R(int64 a) { } } r(1);", ""),
            ("struct S { explicit S(int64 a) { } operator int64() { return 1; } int64 operator()(int64 a) { return a; } };", ""),
            ("template<class T> struct S; template<> struct S<int64> { S() { } public: S(int64 a) { } };", ""),
        ],
    );
}

#[test]
fn statements_the_compiler_cannot_read() {
    check_main(
        rule_statement_syntax,
        &[
            ("while () { break; }", "`while` needs a condition"),
            ("else { return 1; }", "`else` without `if`"),
            ("try { } catch { }", "`catch` needs `(...)` or the type it catches in parentheses"),
            ("try { } catch (int32 a, int32 b) { }", "`catch` takes one parameter"),
            ("try { } catch (...) { } finally { }", "there is no `finally`"),
            ("template<class T> struct S { };", "a template cannot stand inside a function"),
            ("template<class T> void f(T a) { }", "a template cannot stand inside a function"),
            ("auto g = [](auto a) { template<class T> struct S { }; };", "a template cannot stand inside a function"),
            ("if constexpr (sizeof(int64) > 64) { template<class T> struct S { }; }", ""),
            ("int64 x = int64;", "`int64` is a type, not a value"),
            ("int64 float64 x = 1;", "expected a name after `int64`, not `float64`"),
            ("struct L { int64 a; int64 f() const { return 1; } static int64 g() { return 2; } };", ""),
            ("auto f = () { return 1; };", "a lambda starts with `[]`"),
            ("int64 a = true ? 1;", "expected `:` after this value of `?`"),
            ("float64 a = 1.5; return a as int64;", "there is no `as` operator"),
            ("delegate int64 d(int64 a);", "a `delegate` cannot be declared inside a function"),
            ("constexpr int64 n = 5 static ;", "expected an operator or `;` before `static`"),
            ("int64 f() { return 1; }", "a function cannot be defined inside a function; use a lambda"),
            ("void f(const int64& a = 1) { }", "a function cannot be defined inside a function; use a lambda"),
            ("int64 f(); int64 x(5); if (true) { int64 y(x); { } }", ""),
            ("switch (1) { case 1: : break; }", "one `:` ends a `case`"),
            ("std::vector<int64> v; v[[]() { return 0; }()];", "`[[` starts an attribute; put a blank between the two `[`"),
            ("std::vector<int64> v; v[ []() { return 0; }()]; int64 a [[maybe_unused]] = 1; bool g([]() { return true; }());", ""),
            ("int64 n = 1; n++ defer n = 2;", "expected `;` before `defer`"),
            ("int64 n = 1; n++; defer n = 2; switch (n) { case 1: ::f(); }", ""),
            ("do { } while (true); using A = int64; auto f = []() { }; int64 a = true ? 1 : 2; auto& b = a;", ""),
            ("if (true) { } else { } try { } catch (std::map<int64, int64>& a) { } auto g = []() noexcept { };", ""),
        ],
    );
    check(
        rule_statement_syntax,
        &[
            ("int64 main() { else { return 1; } return 0; }", "1: `else` without `if`"),
            ("namespace n;", "1: a namespace needs `{ }`"),
            ("if (1) { }", "1: `if` can stand only inside a function"),
            ("concept C = true;", "1: a concept needs `template<...>` before it"),
            ("void void f() { }", "1: expected a name after `void`, not `void`"),
            ("delegate int64 d(int64 a) { return a; }", "1: expected `;` after this delegate, not `{`"),
            ("delegate int64 d(int64 a), e(int64 a);", "1: expected `;` after this delegate, not `,`"),
            ("int64 g = 0; g = 5;", "1: a statement can stand only inside a function"),
            ("void f() { } f();", "1: a statement can stand only inside a function"),
            ("struct A { int64; };", "1: expected a name after `int64`"),
            ("struct A { static property int64 p { get { return 1; } } };", "1: a `property` cannot be `static`"),
            ("struct A { static int64 property; property int64 p { get { return 1; } } };", ""),
            ("struct Q { int64 a; } g; std::max(g.a, 1);", "1: a statement can stand only inside a function"),
            (
                "struct Q { int64 a; } g; std::pair<int32, int64>(1 + g.a, 1);",
                "1: a statement can stand only inside a function",
            ),
            ("struct Q { int64 a; }* g; int32(g->a);", "1: a statement can stand only inside a function"),
            ("std::vector<int64> v; v.push_back(1);", "1: a statement can stand only inside a function"),
            ("new int64(1);", "1: a statement can stand only inside a function"),
            ("---\nint64 g = 1;", "1: expected a declaration, not `--`"),
            ("! void f() { }", "1: expected a declaration, not `!`"),
            ("const std.vector<int64> v = {1};", "1: a name of `std` needs `::`, not `.`"),
            ("delegate int64 d(int64 a, int64 b = 1);", "1: a parameter of a delegate cannot have a default value"),
            ("struct S { }; S (*p)(int64); S f(); S::S() { } int64 k = S(1).a; T x(a.b);", ""),
            ("struct Q { int64 a; } g; std::vector<int64>{g.a};", "1: a statement can stand only inside a function"),
            ("bool g([]() { return true; }());", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("const std::vector<int64> g([](int64 a) { return a; }(1), 2);", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("std::vector<int32> g(std::vector<int32>{1, 2});", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("int32 g(std::get<0>(std::make_pair(1, 2)));", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("int32* g(same<int32*>(new int32(42)));", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("std::pair<int64, vec2> g(std::pair<int64, vec2>(false, vec2(3.0, 1.0)));", "1: outside of a function these `( )` are read as parameters; write `=` before the value"),
            ("int32 g(same<int32>(1)); std::vector<int32> h(std::vector<int32>()); A k(A{1}); int32* p(new int32(1));", ""),
            ("std::string s(same(std::string(\"a\"))); int32 m(std::max<int32>(1, 2)); std::pair<A, B> q(std::pair<A, B>(1, 2));", ""),
            ("void f([[maybe_unused]] int64 a); std::vector<bool> v(static_cast<std::vector<bool>>(std::vector<bool>{false}));", ""),
            ("struct S { int64 a; } g; std::pair<int64, bool> t = {g.a, !true}; int64* p{new int64(g.a)};", ""),
            ("constexpr bool b = requires(S c) { c.next(); }; bool c[2] = {!true, --g};", ""),
            ("struct A { int64 v; v = 1; };", "1: a statement can stand only inside a function"),
            ("struct A { } a = {}; struct B { B(); int64 v = 1; }; B::B() { } delegate int64 d(int64 a);", ""),
            (
                "template<class T> concept C = true; namespace n = std; enum E { x } y; delegate void e() void g() { }",
                "",
            ),
        ],
    );
}

#[test]
fn calls_in_place_of_parameters() {
    let value = |text: &str| format!("1: a parameter needs a type, but this is the value `{text}`");
    check(
        rule_syntax_forms,
        &[
            ("int32 one(std::string(\"s\")) { return 1; }", &value("std")),
            ("int64 route(color(1, 2, 3, 4)) { return 1; }", &value("color")),
            ("void h() { auto k = [](2.5, int32 x) { }; }", ""),
            ("void h(void (cb)(int64), std::function<void(int64)> g) { g(5); [](int64 a) { }(1); }", ""),
        ],
    );
}

#[test]
fn arrays_behind_the_body_of_a_type() {
    check_main(
        rule_syntax_forms,
        &[
            ("struct { int32 a; } t[] = { {1} };", ""),
            ("union { int32 a; } t[] = { {1} };", ""),
            ("enum { A, B } t[] = { A, B };", ""),
            ("int64 t[2]; t[] = 1;", "expected an index in `[]`"),
        ],
    );
}

#[test]
fn values_in_braces_before_values_in_parentheses() {
    for text in [
        "struct A { int32 x; int32 y; A() : x{1}, y(2) { } };",
        "A::A() : x{1}, y(2), z(3) { }",
        "struct A : B { A() : B{4}, x(nullptr) { } };",
        "struct A { A() : v{1, 2}, s(\"ab\"), n(-1) { } };",
        "template<class T> struct A { A() : x{}, y(new int32(4)) { } };",
        "int32 sum(int32 n ...) { return n; }",
        "struct C { static int32_t count(); static int32_t (*hook)(int32_t); static size_t (S::*m)(); };",
        "static int32_t (*const on_add)(int32_t, int32_t) = add; static size_t (&r)[3] = a; static vec2 (x) = y;",
        "struct S override(int64 i) { return S(); } struct S property(int64 i) { return S(); } struct S match = s;",
        "struct M { S (*p) = nullptr; S (q) = other; S (*r){nullptr}; S (t){1}; int32 k = 1; };",
        "void m() { S (*p){nullptr}; int32 (*(*q)(int32))(int32){pick}; }",
        "int32 first(std::array<int32,1<<2>&a) { return a[0]; }",
        "struct S { int32 property; S(int32 k) : property{ k } { } };",
        "struct A : S { int32 property() override { return 1; } int32 interface() const { return 1; } };",
        "void m() { struct A b(1), c{2}; struct A d, e{1, 2}, f = {3, 4}, g = d; }",
        "struct A { int32 a = 0; struct A operator+(const struct A& o) const { struct A r; r.a = a + o.a; return r; } };",
        "struct A { const struct B& operator[](int32 i) const { return all[i]; } };",
    ] {
        check(rule_syntax_forms, &[(text, "")]);
    }
    check(rule_syntax_forms, &[("void f(2) { }", "1: a parameter needs a type, but this is the value `2`")]);
}

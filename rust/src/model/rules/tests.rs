use super::answers::{ACCEPTED, REFUSED};
use crate::base::{Finding, State, Unit};
use crate::cli::places::is_proven;
use crate::model::{analyze, render};

fn findings(source: &str, keeps: fn(&Unit, &Finding) -> bool) -> Vec<String> {
    let Ok(unit) = Unit::new(source, "f.em") else { return vec!["unreadable".to_string()] };
    let typer = analyze(&unit, &State::default());
    typer
        .reports
        .iter()
        .map(|report| {
            let (rule, message) = (render::rule_of(&report.problem), render::message(&typer, &report.problem));
            Finding::new(rule, "f.em", 1, message).with_offsets(vec![report.at as usize])
        })
        .filter(|finding| keeps(&unit, finding))
        .map(|finding| format!("{}: {}", finding.rule, finding.message))
        .collect()
}

fn check(cases: &[(&str, &str)]) {
    check_with(is_proven, cases);
}

fn check_with(keeps: fn(&Unit, &Finding) -> bool, cases: &[(&str, &str)]) {
    let mut wrong = Vec::new();
    for (source, expected) in cases {
        let found = findings(source, keeps);
        let right = match &found[..] {
            [] => expected.is_empty(),
            [only] => !expected.is_empty() && only.contains(expected),
            _ => false,
        };
        if !right {
            wrong.push(format!("{source}\n  {found:?}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn answers_about_formats_and_copies() {
    let format = |text: &str| {
        format!("struct S {{ int64 a; }}; void q(int64 n, S v) {{ std::string s = std::format({text}); }}")
    };
    let owner = "void q() { std::unique_ptr<int64> a; ";
    let moved = "struct S { int64 a; S() { a = 1; } S(S&& o) { a = o.a; } }; void q() { S a; S b; ";
    check(&[
        (&format("\"{:x} {:c} {:02}\", 5, 5, 5"), ""),
        (&format("\"{:d} {:s} {:d} {:x} {:.2}\", true, true, 'a', 'a', std::string(\"abc\")"), ""),
        (&format("\"{} {:{}}\", 5, 6, 7, 8"), ""),
        (&format("\"{:f}\", 5"), "does not fit `int32`"),
        (&format("\"{:s}\", 5"), "does not fit `int32`"),
        (&format("\"{:p}\", 5"), "does not fit `int32`"),
        (&format("\"{:.2}\", 5"), "does not fit `int32`"),
        (&format("\"{:x}\", 1.5"), "does not fit `float64`"),
        (&format("\"{:f}\", true"), "does not fit `bool`"),
        (&format("\"{:f}\", 'a'"), "does not fit `char`"),
        (&format("\"{:d}\", std::string(\"a\")"), "does not fit `std::string`"),
        (&format("\"{:05}\", std::string(\"a\")"), "does not fit `std::string`"),
        (&format("\"{:+}\", std::string(\"a\")"), "does not fit `std::string`"),
        (&format("\"{:d}\", \"a\""), "has a specifier that does not fit"),
        (&format("\"{:{}}\", 5, \"a\""), "has a specifier that does not fit"),
        (&format("\"{0} {}\", 1, 2"), "brace"),
        (&format("n > 0 ? \"{}\" : \"{}!\", 1"), "`n` is known only at run time"),
        (&format("\"{}\", v"), "`std::format` cannot print `S`"),
        (&format!("std::string to_string(const S& v) {{ return \"s\"; }} {}", format("\"{}\", v")), ""),
        ("void q() { std::string_view f = \"{}\"; std::string s = std::format(f, 1); }", "must be a string literal"),
        ("constexpr const char* F = \"{}\"; void q() { std::string s = std::format(F, 1); }", ""),
        (&format!("{owner}std::vector<std::unique_ptr<int64>> v; auto w = v; }}"), "cannot be copied"),
        (&format!("{owner}std::vector<std::unique_ptr<int64>> v; for (auto p : v) {{ }} }}"), "cannot be copied"),
        (&format!("{owner}std::vector<std::unique_ptr<int64>> v; for (auto& p : v) {{ }} }}"), ""),
        (
            &format!("{owner}auto p = std::make_unique<int64>(1); auto f = [p]() {{ return *p; }}; }}"),
            "cannot be captured by copy",
        ),
        (
            &format!(
                "{owner}std::map<int64, std::unique_ptr<int64>> m; auto p = std::make_unique<int64>(1); m[1] = p; }}"
            ),
            "cannot be assigned",
        ),
        ("struct S { std::unique_ptr<int64> p; std::unique_ptr<int64> f() { return p; } };", "cannot be copied"),
        ("std::unique_ptr<int64> f() { std::unique_ptr<int64> a; return a; }", ""),
        ("struct S { mutex m; }; void q() { std::vector<S> v; v.emplace_back(); }", "neither copied nor moved"),
        ("void q() { regex a(\"x\"); regex b = a; }", "`regex` cannot be copied"),
        ("void q() { std::shared_ptr<int64> p = new int64(1); }", "cannot be set from `new`"),
        (&format!("{moved}S c = a; }}"), "`S` cannot be copied"),
        (&format!("{moved}b = a; }}"), "`S` cannot be assigned"),
        (
            "struct B { B() { } B(const B& o) = delete; }; struct S : B { int64 a; }; void q() { S a; S b = a; }",
            "cannot be copied",
        ),
        ("struct S { S() { } S(const S& o) = delete; }; void q() { S a; S b{a}; }", "cannot be copied"),
        (
            "struct S { const std::string c; S() : c(\"a\") { } }; void q() { S a; S b; a = b; }",
            "`c` cannot be copied or changed",
        ),
        ("struct S { const int64 c[2] = {1, 2}; }; void q() { S a; S b; a = b; }", "`c` cannot be copied or changed"),
        ("struct S { int64 a; S() { a = 1; } S& operator=(const S& o) = delete; }; void q() { S a; S b = a; }", ""),
    ]);
}

#[test]
fn answers_about_classes() {
    let a = "struct A { virtual int64 f() = 0; }; ";
    check(&[
        ("struct A { virtual ~A() = 0; }; A::~A() { } void q() { A a; }", "`A` is abstract"),
        (&format!("{a}void q() {{ try {{ }} catch (A a) {{ }} }}"), "is abstract"),
        (&format!("{a}void q() {{ try {{ }} catch (A& a) {{ }} }}"), ""),
        (&format!("{a}void q() {{ A a[2]; }}"), "is abstract"),
        (&format!("{a}void q() {{ std::vector<A> v; std::unique_ptr<A> p; }}"), ""),
        (
            &format!("{a}struct M {{ int64 f() {{ return 1; }} }}; struct B : A, M {{ }}; void q() {{ B b; }}"),
            "`B` is abstract",
        ),
        (&format!("{a}struct B : A {{ int64 f() = delete; }};"), "cannot be deleted"),
        ("struct S { static int64 v; S() : v(1) { } }; int64 S::v = 1;", "`v` is no field"),
        ("struct S { union { int64 a; float64 b; }; S() : a(1) { } };", ""),
        ("struct S { int64* const c; S() { } };", ""),
        ("struct S { const std::string c; S() { } };", ""),
        ("struct S { const int64 c; }; void q() { S s; }", "has a constant or a reference"),
        ("struct S { int64& r; }; void q() { S s; }", "has a constant or a reference"),
        ("struct S { const int64 c; }; void q() { S s{1}; }", ""),
        ("struct S { int64* p; }; void q() { const S s; }", "leaves members without a value"),
        ("struct S { std::string p; }; void q() { const S s; }", ""),
        ("struct S { static int64 f(); }; static int64 S::f() { return 1; }", "`static` belongs to the declaration"),
        ("struct S { virtual int64 f(); }; virtual int64 S::f() { return 1; }", "`virtual` belongs to the declaration"),
        ("struct S { int64 f() noexcept; }; int64 S::f() { return 1; }", "must repeat it here"),
        ("struct S { int64 f(int64 a = 1); }; int64 S::f(int64 a = 1) { return a; }", "already has a default value"),
        ("struct S { int64 f(int64 a); }; int64 S::f(int64 a = 1) { return a; }", ""),
        ("struct S { int32 b : 0; };", "at least 1 bit"),
        ("struct S { int32 a : 3; int32 : 0; int32 b : 3; bool c : 2; };", ""),
    ]);
}

#[test]
fn answers_about_constants() {
    check(&[
        ("constexpr int32 a = 2147483647 + 1;", "leaves the range of `int32`"),
        ("constexpr int32 a = -(-2147483647 - 1);", "leaves the range of `int32`"),
        ("constexpr int32 a = 65536 * 65536;", "leaves the range of `int32`"),
        ("constexpr int32 a = 1 << 32;", "cannot be shifted by 32"),
        ("constexpr int32 a = 1 << -1;", "cannot be shifted by -1"),
        ("int32 a = 2147483647 + 1; constexpr uint8 b = 300; constexpr int64 c = 1.5;", ""),
        ("constexpr float64 g = 1.0 / 0.0;", "divides by zero"),
        ("int64 g = 1 / 0;", "stops while it is loaded"),
        ("void q(int64 a) { int64 b = a / 0; }", ""),
        ("const float64 d = 1.5; static_assert(d == 1.5);", "cannot read `d`"),
        ("static_assert(5); static_assert(1.5); void q() { const float64 n = 2.0; int64 a[(int64)n]; }", ""),
        ("enum E { a = 1.5 };", "must be a whole number"),
        ("enum class E { a = 5000000000 };", "does not fit"),
        ("enum E { a = 5000000000 };", ""),
        ("enum class E : uint8 { a = 255, b };", "`b` = 256 does not fit"),
        ("enum class E : uint8 { a = 254, b };", ""),
        ("enum class E : bool { a = 2 };", "does not fit"),
        ("struct S { int64 a[4]; }; void q() { S s; int64 b = s.a[4]; }", "index 4 is outside of `a`"),
        ("void q() { int64 a[2][3] = {}; int64 b = a[1][3]; }", "index 3 is outside of `a`"),
        ("void q() { int64 a[4] = {}; int64* p = &a[5]; }", "index 5 is outside"),
        ("void q() { int64 a[4] = {}; int64* p = &a[-1]; }", "index -1 is outside"),
        ("void q() { int64 a[4] = {}; int64 b = sizeof(a[9]); if constexpr (false) { a[9] = 1; } }", ""),
        ("void q() { int64 a[2.5]; }", "must be a whole number"),
        ("struct S { int64 n; int64 a[n]; };", "`n` is known only at run time"),
        ("enum E { n = 3 }; void q() { int64 a[n]; }", ""),
        ("static int64 a[];", "needs a size"),
        ("struct S { int64 n; int64 a[]; };", "needs a size"),
        ("consteval int64 f(int64 a) { return a; } int64 g(int64 a) { return f(a); }", "`f` runs at compile time"),
        ("consteval int64 f(int64 a) { return a; } consteval int64 g(int64 a) { return f(a); }", ""),
        ("template<int64 N> struct A { }; void q() { A<1.5> a; }", "needs a whole number"),
        ("template<uint8 N> int64 f() { return N; } void q() { f<300>(); }", "300 does not fit `N`"),
        ("template<uint8 N> int64 f() { return N; } void q() { f<255>(); }", ""),
        ("void q(int64 n) { const int64 k = 1; switch (n) { case k: break; case 1: break; } }", "two `case` labels"),
        ("void q(int64 n) { const int64 k = 1; switch (n) { case k: break; case 2: break; } }", ""),
        (
            "template<class T> int64 f() { return 1; } void q() { if constexpr (f<int64>() == 1) { } }",
            "`f` is no `constexpr` function",
        ),
        ("int64 f() { return 1; } void q() { if constexpr (true || f() == 1) { } }", ""),
        ("constexpr std::vector<int64> v;", "gets its memory at run time"),
        (
            "struct S { int64 a; int64 f() const { return a; } }; constexpr S s{1}; constexpr int64 n = s.f();",
            "`f` is no `constexpr` function",
        ),
        ("constexpr int64 f() { static constexpr int64 n = 1; return n; }", "static local `n`"),
        ("int64 r() { return 1; } constexpr int64 f() { return r(); }", "it always calls `r`"),
        ("int64 r() { return 1; } constexpr int64 f(bool b) { return b ? r() : 2; }", ""),
    ]);
}

#[test]
fn answers_about_lifetimes_and_jumps() {
    let s = "struct S { int64 a; }; ";
    check(&[
        ("int64& f(int64 a) { return a; }", "`a` ends with this function"),
        (&format!("{s}S& f(S s) {{ return s; }}"), "`s` ends with this function"),
        (&format!("{s}S* f(S s) {{ return &s; }}"), "its address cannot be returned"),
        (&format!("{s}int64& f() {{ S s; return s.a; }}"), "`s` ends with this function"),
        (&format!("{s}int64* f() {{ S s; return &s.a; }}"), ""),
        ("int64& f() { int64 a[2] = {1, 2}; return a[0]; }", "`a` ends with this function"),
        ("int64* f() { int64 a[2] = {1, 2}; return a; }", ""),
        ("std::string* f() { std::string s = \"a\"; return &s; }", "its address cannot be returned"),
        (&format!("{s}struct B : S {{ }}; S* f() {{ B b; return &b; }}"), "its address cannot be returned"),
        ("int64& f(bool b) { int64 x = 1; int64 y = 2; return b ? x : y; }", "`x` ends with this function"),
        ("int64 g = 1; int64& f() { int64& r = g; return r; } int64& h() { int64* a = new int64(1); return *a; }", ""),
        ("struct S { int64 escape; const int64& slot() const { return escape; } };", "takes `escape` here for a constant"),
        ("struct S { int64& slot() { return v; } int64 v; };", "takes `v` here for a constant"),
        ("struct A { int64 v; }; struct S : A { int64& slot() { return v; } };", "takes `v` here for a constant"),
        ("struct S { int64 v; int64& slot(); }; int64& S::slot() { return v; }", "takes `v` here for a constant"),
        ("struct S { int64 v; int64* slot() { auto f = [this]() { return &v; }; return f(); } };", "takes `v` here for a constant"),
        ("struct S { int64 near; int64* f() { return &(near); } };", "takes `near` here for a constant"),
        ("void g(int64& p) { p = 1; } struct S { int64 v; void slot() { g(v); } };", "takes `v` here for a constant"),
        ("struct S { int64 v; void slot() { int64& r = v; r = 1; } };", "takes `v` here for a constant"),
        ("struct S { int64 v; static int64 s; int64& slot() { return this->v; } int64* g() { return &s; } void h() { v = 1; } };", ""),
        ("void q() { int64 a = 1; int64* p = &(a + 1); }", "no object with an address"),
        (&format!("{s}S f() {{ S s; return s; }} void q() {{ S* p = &f(); }}"), "no object with an address"),
        ("int64 g = 1; int64& f() { return g; } void q() { int64* p = &f(); }", ""),
        ("enum class E { a }; void q() { auto p = &E::a; }", "`a` is an enumerator and has no address"),
        (&format!("{s}void f(int64 a) {{ }} void q() {{ f(S); }}"), "`S` is a type, not a value"),
        (&format!("{s}void q() {{ int64 a = S + 1; }}"), "`S` is a type, not a value"),
        ("void q() { auto f = [&](int64 n) { return n > 0 ? f(n - 1) : 0; }; }", "declaration: this crashes the compiler: `f` is used"),
        ("int64 f(int64 a) { return a; } void q() { auto f = [&](int64 n) { return n > 0 ? f(n - 1) : 0; }; }", ""),
        ("void q() { auto f = [&](int64 f) { return f > 0 ? 1 : 0; }; auto g = [&](int64 n) { auto g = [](int64 a) { return a; }; return g(n); }; }", ""),
        ("void q() { auto g = [](int64 a) { return a; }; { auto g = [&](int64 n) { return g(n); }; } auto h = [&](int64 n) { return g(n); }; }", ""),
        ("auto f() { int64 a = 1; return [&]() { return a; }; }", "keeps a reference to `a`"),
        ("int64 a = 1; auto f() { return [&]() { return a; }; }", ""),
        ("auto f(int64 a) { return [&a]() { return a; }; }", "keeps a reference to `a`"),
        ("auto f() { int64 a = 1; auto h = [&a]() { return a; }; return h; }", "keeps a reference to `a`"),
        ("void q(int64 n) { if (n) { goto done; } int64 s = 1; done: ; }", "skips the initialization of `s`"),
        ("void q(int64 n) { if (n) { goto done; } n = 2; done: ; }", ""),
        ("void q() { goto done; std::string s; done: ; }", "skips the initialization of `s`"),
        (&format!("{s}void q() {{ goto done; S s; int64 n; done: ; }}"), ""),
        ("void q() { goto inside; { int64 s = 1; inside: ; } }", "skips the initialization of `s`"),
        ("void q() { goto inside; { inside: ; } }", ""),
        ("void q(int64 n) { again: int64 s = 1; if (n < 3) { goto again; } }", ""),
        ("void q(int64 n) { switch (n) { case 0: std::string s; break; case 1: break; } }", "skips the initialization of `s`"),
        ("void q(int64 n) { switch (n) { case 0: int64 s; break; case 1: s = 2; break; } }", ""),
        ("void q(int64 n) { while (true) { defer { if (n) { break; } } break; } }", "`break` cannot leave"),
        ("void q() { defer { while (true) { break; } } }", ""),
        ("void f() { a: ; } void q() { a: ; }", ""),
        ("void q() { int64 a = 1; auto f = [&, &a]() { return a; }; }", "by the `&` before it"),
        ("void q() { auto f = [&x = std::string(\"a\")]() { return x.length(); }; }", "cannot be a reference to a value"),
        ("void q() { auto f = [x = 1](int64 x) { return x; }; }", ""),
    ]);
}

#[test]
fn answers_about_declarations() {
    check(&[
        ("template<class T> int64 f(T a = 1, T b) { return 1; }", ""),
        ("int64 g(); int64 g() noexcept { return 1; }", "declared above without `noexcept`"),
        ("int64 g(); inline int64 g() { return 1; } int64 h(); constexpr int64 h() { return 1; }", ""),
        ("int64 operator+(int64* x, int64 y) { return 1; }", "of a class or enum type"),
        ("template<class T> int64 operator+(T a, T b) { return 1; }", ""),
        ("struct S { static int64 operator+(S a, S b) { return 1; } };", "cannot be a static member"),
        ("template<class T> int64 f(int64 T) { return 1; }", "already the name of a template parameter"),
        ("template<class T> struct S { int64 T; };", "already the name of a template parameter"),
        ("template<class T> struct S; template<class T = int64> struct S { }; template<class T = int64> struct S;", "already has a default"),
        ("template<class T> struct S; template<class T> struct S { }; template<class T = int64> struct P { }; template<class T = int64> struct Q { };", ""),
        ("template<class T> int64 f(T a) { return 1; } template<class U> int64 f(U a) { return 1; }", "defined twice"),
        ("template<class T> int64 f(T a) { return 1; } template<class U> int64 f(U* a) { return 1; }", ""),
        ("using namespace n; namespace n { int64 x = 1; }", "no namespace `n` is declared above"),
        ("namespace n { } int64 n::x = 1;", "`x` is not declared in the namespace `n`"),
        ("namespace n { extern int64 x; } int64 n::x = 1;", ""),
        ("const const int64 a = 1;", "`const` appears twice"),
        ("static static int64 a = 1;", "`static` appears twice"),
        ("constexpr const int64 a = 1; const char* const b = \"x\";", ""),
        ("constexpr consteval int64 f() { return 1; }", "cannot stand in one declaration"),
        ("[[nodiscard]] struct S { int64 a; }; [[deprecated]] struct T { int64 a; };", ""),
        ("[[gnu::packed]] struct S { int64 a; };", "`[[gnu::packed]]` is no attribute"),
        ("[[fast]] enum class E { a };", "is no attribute of an enum"),
        ("void q() { [[fast]] int64 a = 1; }", "is no attribute of a statement"),
        ("void q() { [[maybe_unused]] int64 a = 1; }", ""),
        ("struct S { alignas(1) int64 x; };", "needs an alignment of at least 8"),
        ("struct S { [[offset(8)]] int64 a; [[offset(0)]] int64 b; };", ""),
        ("struct S { [[offset(4)]] int64 a; [[offset(0)]] int64 b; };", "overlaps the field `a`"),
        ("struct S { [[offset(0)]] int64 a; int64 b; [[offset(8)]] int64 c; };", "overlaps the field `b`"),
        ("struct V { float32 x; float32 y; }; struct S { [[offset(0)]] V a; [[offset(4)]] int32 b; };", "overlaps the field `a`"),
        ("struct V { float32 x; float32 y; }; struct S { [[offset(0)]] V a; [[offset(8)]] int32 b; };", ""),
    ]);
}

#[test]
fn abstract_classes_are_no_objects() {
    let a = "struct A { virtual int64 f() = 0; }; ";
    check(&[
        (&format!("{a}void q() {{ A a; }}"), "class: `A` is abstract, because `f`"),
        (&format!("{a}void q() {{ A* a = new A(); }}"), "is abstract"),
        (&format!("{a}int64 g(A a) {{ return 0; }}"), "is abstract"),
        (&format!("{a}A g();"), "is abstract"),
        (&format!("{a}struct B {{ A a; }};"), "is abstract"),
        (&format!("{a}struct B : A {{ int64 f() {{ return 1; }} }}; void q() {{ B b; A* a = &b; A& r = b; }}"), ""),
        (&format!("{a}struct B : A {{ int64 g() {{ return 1; }} }}; void q() {{ B b; }}"), "`B` is abstract"),
        ("interface I { int64 f(); }; struct S : I { }; void q() { S s; }", "`S` is abstract"),
    ]);
}

#[test]
fn overriding_needs_a_virtual_function_like_it() {
    let a = "struct A { virtual int64 f(int64 x) const { return 1; } }; ";
    check(&[
        (&format!("{a}struct B : A {{ int64 f(int64 x) const override {{ return 2; }} }};"), ""),
        (&format!("{a}struct B : A {{ int64 f(float64 x) const override {{ return 2; }} }};"), "class: `f` is marked `override`"),
        (&format!("{a}struct B : A {{ int64 f(int64 x) override {{ return 2; }} }};"), "`f` is marked `override`"),
        (&format!("{a}struct B : A {{ float64 f(int64 x) const {{ return 2.0; }} }};"), "it overrides returns `int64`"),
        ("struct A { int64 f() { return 1; } }; struct B : A { int64 f() override { return 1; } };", "`override`"),
        ("struct A { virtual int64 f() final { return 1; } }; struct B : A { int64 f() { return 2; } };", "it is `final`"),
        ("struct A { int64 f() = 0; };", "`= 0` but not `virtual`"),
        ("struct A { int64 f() final { return 1; } };", "`final` but not `virtual`"),
        ("template<class T> struct A { virtual void f(T t) { } }; struct B : A<int32> { void f(int32 t) override { } };", ""),
    ]);
}

#[test]
fn bases_and_member_initializers() {
    check(&[
        ("struct A { }; struct B : A, A { };", "twice as its direct base"),
        ("struct A final { }; struct B : A { };", "which is `final`"),
        ("enum E { a }; struct B : E { };", "which is no class"),
        ("struct S { int64 a; S() : b(1) { } };", "`b` is no field and no base of `S`"),
        ("struct S { int64 a; S() : a(1), a(2) { } };", "`a` is initialized twice"),
        ("struct A { A(int64 x) { } }; struct S : A { int64 a; S() : A(1), a(2) { } };", ""),
        ("struct S { int64& r; S() { } };", "leaves the reference `r`"),
        ("struct S { const int64 c; S(int64 v) { } };", "leaves the constant `c`"),
        ("struct S { const int64 c = 1; int64& r; S(int64& v) : r(v) { } };", ""),
        ("struct S { int64 a; int64 b; S(int64 x) { a = x; } S() : S(1), b(2) { } };", "can initialize nothing else"),
        ("struct S { int64 a; }; int64 S::f() { return a; }", "`f` is not declared in `S`"),
        ("struct S { int64 f(int64 x); }; int64 S::f(float64 x) { return 1; }", "with other parameters"),
        ("struct S { int64 f(int64 x) const; }; int64 S::f(int64 y) const { return y; }", ""),
    ]);
}

#[test]
fn some_objects_cannot_be_copied() {
    let s = "struct S { S() { } S(const S& o) = delete; }; ";
    check(&[
        (&format!("{s}void q() {{ S a; S b = a; }}"), "cannot be copied"),
        (&format!("{s}void q() {{ S a; S& b = a; S* c = &a; }}"), ""),
        ("struct S { std::unique_ptr<int64> p; }; void q() { S a; S b = a; }", "`S` cannot be copied"),
        ("struct S { std::unique_ptr<int64> p; }; void q() { S a; S b = std::move(a); }", ""),
        (
            "struct S { const int64 c; S(int64 v) : c(v) { } }; void q() { S a(1); S b(2); a = b; }",
            "cannot be assigned",
        ),
        ("struct S { int64 c; }; void q() { S a; S b = a; a = b; }", ""),
    ]);
}

#[test]
fn constants_are_known_at_compile_time() {
    check(&[
        ("int64 f() { return 1; } constexpr int64 g = f();", "constant: a `constexpr` variable"),
        ("void q() { int64 n = 1; constexpr int64 c = n; }", "`n` is known only at run time"),
        (
            "constexpr int64 f(int64 a) { return a; } void q(int64 n) { constexpr int64 c = f(n + 1); }",
            "`n` is known only at run time",
        ),
        ("constexpr int64 f(int64 a) { return a; } void q(int64 n) { constexpr int64 c = f(1); }", ""),
        ("constexpr int64 f(int64& a) { return 1; } void q(int64 n) { constexpr int64 c = f(n); }", ""),
        ("constexpr int64 c = 1 % 0;", "divides by zero"),
        ("constexpr float64 c = 1.0 / 0;", "divides by zero"),
        ("enum E { a = 1 / 0 };", "divides by zero"),
        ("void q() { if constexpr (1 / 0 == 0) { } }", "divides by zero"),
        ("void q(int64 n) { switch (n) { case 1 / 0: break; } }", "divides by zero"),
        ("void q() { int64 a[1 / 0]; }", "divides by zero"),
        ("template<int64 N> struct B { }; void q() { B<1 / 0> a; }", "divides by zero"),
        ("inline namespace n { template<class T> int64 S(T a) { return 0; } } template<> struct S<int64> { };", ""),
        ("void q() { const int64 n = 1; constexpr int64 c = n + 1; int64 a[c]; }", ""),
        ("void q() { int64 n = 3; int64 a[n]; }", "the size of an array"),
        ("void q() { int64 a[0]; }", "must be positive, not 0"),
        ("void q() { int64 n = 1; if constexpr (n == 1) { } }", "`if constexpr` needs a constant"),
        ("int64 n = 1; static_assert(n == 1);", "`static_assert` needs a constant"),
        ("static_assert(1 == 2);", "is false"),
        ("static_assert(sizeof(int64) == 8);", ""),
        ("void q(int64 n) { int64 k = 2; switch (n) { case k: break; } }", "switch: a `case` label"),
        ("constexpr int64 a = 1 / 0;", "divides by zero"),
        ("int64 seed = 1; enum E { a = seed };", "an enumerator needs a constant"),
        ("enum E { a = b, b = 1 };", "`b` is declared after it"),
        ("enum class E : uint8 { a = 256 };", "`a` = 256 does not fit"),
        ("enum class E : uint8 { a = 255 };", ""),
        ("void q() { int64 a[4] = {}; int64 b = a[4]; }", "index 4 is outside of `a`"),
        ("void q() { int64 a[4] = {}; int64* b = &a[4]; int64 c = a[3]; }", ""),
        (
            "consteval int64 f(int64 a) { return a; } void q() { int64 n = 1; int64 m = f(n); }",
            "`f` runs at compile time",
        ),
        ("template<int64 N> struct A { }; void q() { int64 n = 1; A<n> a; }", "a template argument"),
    ]);
}

#[test]
fn formats_fit_their_values() {
    check(&[
        ("void q() { std::string s = std::format(\"{} {}\", 1); }", "needs 2 values, but only 1"),
        ("void q() { std::string s = std::format(\"{:d}\", 1.5); }", "does not fit `float64`"),
        ("void q() { std::string s = std::format(\"{:q}\", 1); }", "does not fit"),
        ("void q() { std::string s = std::format(\"{\", 1); }", "brace"),
        ("void q() { std::string f = \"{}\"; std::string s = std::format(f, 1); }", "must be a string literal"),
        ("void q() { std::string s = std::format(\"{:>8} {:02} {:.1f} {{}}\", \"a\", 2, 1.5); }", ""),
    ]);
}

#[test]
fn locals_do_not_leave_their_function() {
    check(&[
        ("struct T { int64 a; }; T& f() { T x; return x; }", "return: `x` ends with this function"),
        ("struct T { int64 a; }; T* f() { T x; return &x; }", "its address cannot be returned"),
        ("int64* f() { int64 x = 1; return &x; }", ""),
        ("struct S { int64 v; int64& slot() { return v; } };", "return: the compiler takes `v` here for a constant"),
        ("struct S { int64& m; int64& get() { return [this]() -> int64& { return m; }(); } };", ""),
        ("struct S { int64 v; int64 item; int64& slot() { return item; } int64 get() { return v; } };", ""),
        ("int64& f() { static int64 x = 1; return x; }", ""),
        ("void q() { int64 p = 1; auto get = [&p]() -> int64& { return p; }; }", ""),
        ("void q() { auto f = [](bool b) { if (b) return 1; return 2.5; }; }", "an earlier `return` gives `int32`"),
        ("void q() { auto f = [](bool b) { if (b) return 1; return 2; }; }", ""),
    ]);
}

#[test]
fn declarations_as_written() {
    check(&[
        ("int64 f(int64 a = 1, int64 b) { return a + b; }", "`b` needs a default value"),
        ("auto f(int64 a = 1) -> int64; auto f(int64 a = 1) -> int64;", "already has a default value"),
        ("int64 f(int64 a = 1); int64 f(int64 a) { return a; }", ""),
        ("int64 f() const { return 5; }", "cannot be `const`"),
        ("inline inline int64 f() { return 1; }", "`inline` appears twice"),
        ("int64 f(void v) { return 5; }", "type `void`"),
        ("int64 g(); static int64 g() { return 1; }", "redeclared: `g` is declared above without `static`"),
        ("int64 f(); int64 f() = delete;", "can no longer be deleted"),
        ("int64 f() noexcept; int64 f() { return 1; }", "with `noexcept`"),
        ("template<class T> void f(T a) { } template<class T> void f(T a) { }", "defined twice"),
        ("template<class T> void f(T a) { } template<class T> void f(T* a) { }", ""),
        ("int64 main(int64 a) { return a; }", "`main` takes no parameters"),
        ("int64 f(); int64 main() { return 0; } int64 g() { return main(); }", "`main` cannot be called"),
        ("consteval int64 v = 1;", "`consteval` applies to functions only"),
        ("struct S { }; S operator+(S a, S b, S c) { return a; }", "cannot have 3 parameters"),
        ("int64 operator*(int64 a, int64 b) { return a; }", "of a class or enum type"),
        ("struct S { }; int64 operator[](S s, int64 i) { return i; }", "must be a member function"),
        ("struct S { }; S operator+(S a, S b) { return a; } S operator-(S a) { return a; }", ""),
        ("template<class A = int64, class B> struct S { };", "the template parameter `B` needs a default"),
        ("template<class... T, class U> struct S { };", "must be the last template parameter"),
        ("template<int64 N> struct A { }; void q() { A<int64> a; }", "needs a value, not the type"),
        ("using namespace nope;", "undeclared: no namespace `nope`"),
        ("namespace n { } using n::x;", "`x` is not declared there"),
        ("namespace n { int64 x = 1; } using n::x; using namespace n;", ""),
        ("[[packd]] struct S { int64 a; };", "`[[packd]]` is no attribute of a class"),
        ("[[align(3)]] struct S { int64 a; };", "power of two"),
        ("[[packed]] [[align(16)]] struct S { [[offset(0)]] int64 a; }; [[noinline]] void f() { }", ""),
    ]);
}

#[test]
fn jumps_and_handlers() {
    check(&[
        ("void q() { try { } }", "stmt: `try` needs a `catch`"),
        ("void q() { try { } catch (...) { } catch (int32 e) { } }", "must be the last handler"),
        ("void q() { try { } catch (int32 e) { } catch (...) { } }", ""),
        ("void q() { case 1: return; }", "only inside a `switch`"),
        ("int64 q() { defer { return 1; } return 0; }", "cannot leave a `defer` block"),
        ("void q() { while (true) { defer { break; } break; } }", "`break` cannot leave"),
        ("void q() { a: ; a: ; }", "used twice"),
        ("void q() { goto done; int64 s = 1; done: ; }", "skips the initialization of `s`"),
        ("void q() { goto inside; try { inside: ; } catch (...) { } }", "cannot jump into"),
        ("void q() { goto done; { int64 s = 1; } done: ; }", ""),
        (
            "int64 q(int64 n) { switch (n) { case 0: int64 s = 5; return s; case 1: return 2; } return 0; }",
            "switch: this label skips",
        ),
        ("int64 q(int64 n) { switch (n) { case 0: { int64 s = 5; return s; } case 1: return 2; } return 0; }", ""),
    ]);
}

#[test]
fn more_refusals_of_classes() {
    check(&[
        ("struct T; union T { int64 a; };", "`T` is declared above as another kind"),
        ("struct S { void S() { } };", "`S` is the name of a constructor"),
        ("struct S { int64 a; int64 f() : a(1) { return a; } };", "`f` is no constructor"),
        ("struct S { int64 f() = default; };", "`f` cannot be `= default`"),
        ("struct A { virtual int64 f() noexcept { return 1; } }; struct B : A { int64 f() override { return 1; } };", "`f` must be `noexcept`"),
        ("struct A { virtual int64 f() noexcept { return 1; } }; struct B : A { int64 f() noexcept override { return 1; } };", ""),
        ("struct w_t { int32 v; }; void g() { const w_t a; }", "leaves members without a value"),
        ("struct w_t { int32 v = 1; }; void g() { const w_t a; const w_t b{}; }", ""),
        ("struct A { }; struct D : A { }; void g() { D d{ 1, 1 }; }", "goes to its empty base"),
        ("struct A { int64 v; }; int64 g() { return A::v; }", "`v` is a field and needs an object"),
        ("struct A { int64 v; struct B { int64 f() { return v; } }; };", "`v` belongs to the class around"),
        ("struct A { static int64 v; struct B { int64 v; int64 f() { return v + A::v; } }; };", ""),
        ("void g() { int64 t = 1; struct L { int64 f() { return t; } }; L l; }", "cannot use `t`"),
        ("void g() { static int64 t = 1; struct L { int64 f() { return t; } }; L l; }", ""),
        ("struct A { namespace n { } };", "cannot be defined inside a class"),
        ("struct S { int64 a; }; auto g() { return S; }", "`S` is a type, not a value"),
        ("void g() { std::unique_ptr<int64> p = new int64(1); }", "convert: `p` cannot be set from `new`"),
        ("void g() { std::unique_ptr<int64> p(new int64(1)); }", ""),
        ("void g() { std::vector<std::unique_ptr<int64>> v; std::unique_ptr<int64> p; v.push_back(p); }", "cannot be copied"),
        ("void g() { std::vector<std::unique_ptr<int64>> v; std::unique_ptr<int64> p; v.push_back(std::move(p)); }", ""),
    ]);
}

#[test]
fn more_refusals_of_values() {
    check(&[
        ("int64 f() { return 1; } constinit int64 g = f();", "a `constinit` variable needs a constant"),
        ("constinit int64 g = 5;", ""),
        ("constexpr std::vector<int64> v = {1, 2};", "gets its memory at run time"),
        ("constexpr uint8 a = 300.0;", "does not fit `a`"),
        ("void g() { int64 a[]; }", "needs a size or values"),
        ("void g() { int64 a[] = {1, 2}; }", ""),
        ("void g() { int64 b[2] = {1, 2}; try { throw b; } catch (int64 a[]) { b[0] = a[1]; } }", ""),
        ("void g(int64 n) { switch (n) { case 1.5: return; } }", "must be a whole number"),
        ("template<uint8 N> struct A { }; void g() { A<300> a; }", "300 does not fit `N`"),
        ("template<uint8 N> struct A { }; void g() { A<255> a; }", ""),
        ("void g() { auto x = x + 1; }", "in its own initializer"),
        ("void g() { int64* a = new int64(1); void* p = a; delete p; }", "`void*` cannot be deleted"),
        ("constexpr int64 f() { static int64 n = 1; return n; }", "static local `n`"),
        ("constexpr int64 f() { goto a; a: ; return 1; }", "cannot use `goto`"),
        ("void g() { int64 a = 1; auto f = [a, a]() { return a; }; }", "scope: `a` is captured twice"),
        ("void g() { int64 a = 1; auto f = [=, a]() { return a; }; }", "by the `=` before it"),
        ("void g() { int64 a = 1; auto f = [a, =]() { return a; }; }", "must be the first capture"),
        ("void g() { int64 a = 1; auto f = [a](int64 a) { return a; }; }", "no parameter can have this name"),
        ("void g() { auto f = [&x = 5]() { return x; }; }", "cannot be a reference to a value"),
        ("void g() { int64 a = 1; int64 b = 2; auto f = [=, &a]() { return a + b; }; auto h = [&, b]() { return a + b; }; }", ""),
        ("auto f() { int64 a = 1; return [&a]() { return a; }; }", "return: this lambda keeps a reference to `a`"),
    ]);
}

#[test]
fn more_refusals_of_declarations() {
    check(&[
        ("enum E : int64* { a };", "not a pointer"),
        ("enum class M : int16; enum class M : int32 { x };", "`M` is declared above with the type `int16`"),
        ("void g() { using x = int64; using x = int32; }", "`x` is declared above as `int64`"),
        ("void g() { using x = int64; using x = int64; }", ""),
        ("template<class T> int64 f(T a) { int64 T = 1; return T; }", "already the name of a template parameter"),
        ("alignas(16) int64 f() { return 1; }", "`alignas` has nothing to apply to"),
        ("int32* vk;", "redeclared: `vk` is a namespace of the host"),
        ("void g(int64 vk) { int64 render = vk; } struct S { int64 vk; }; namespace n { int64 vk = 1; }", ""),
        ("void none() { }", "redeclared: `none` is an enumerator of the host"),
        ("constexpr int64* none = nullptr;", "is an enumerator of the host"),
        ("void read() { } int64 off = 1; void g(int64 none) { int64 near = none; } struct S { int64 near; }; enum class E { none }; namespace n { int64 none = 1; }", ""),
        ("int64 none();", "`none` is an enumerator of the host"),
        ("template<class T> int64 none(T a) { return 1; }", ""),
        ("struct T { int64 a[4]; }; void g() { T s; int64* p = &s.a[5]; int64 b[2][3] = {}; int64* q = &b[0][4]; }", ""),
        ("void g() { int64 a[4] = {}; int64* p = &a[5]; }", "index 5 is outside of `a`"),
        ("struct none { int64 a; };", "`none` is an enumerator of the host"),
        ("enum E { none };", "`none` is an enumerator of the host"),
        ("int64 long_64 = 1;", "`long_64` is an enumerator of the host"),
        ("int64 render(int64 a) { return a; }", "`render` is a namespace of the host"),
        ("struct kernel { int64 a; };", "`kernel` is a namespace of the host"),
        ("using std = int64;", "`std` is a namespace of the host"),
        ("static int64 render = 1;", "`render` is a namespace of the host"),
        ("enum E { render }; struct S { int64 kernel; }; namespace own { int64 std = 1; } void g(int64 kernel) { int64 render = kernel; }", ""),
        ("enum E { println };", "`println` is a function or type of the host"),
        ("namespace vec2 { int64 a = 1; }", "`vec2` is a function or type of the host"),
        ("using hex_encode = int64;", "`hex_encode` is a function or type of the host"),
        ("enum E { ticks, sort, abs, size }; int64 println = 1; struct hex_encode { int64 a; }; int64 color(int64 a) { return a; }", ""),
        ("namespace n { int64 a = 1; } int64 n = 1;", "`n` is already a namespace here"),
        ("namespace n { int64 a = 1; } int64 n() { return 1; }", "`n` is already a namespace here"),
        ("int64 n = 1; namespace n { int64 a = 1; }", "`n` is already a variable or function here"),
        ("namespace n { int64 a = 1; } void g() { int64 n = 1; }", ""),
        ("enum E { go }; int64 go() { return 1; }", "no enumerator can have this name"),
        ("struct go { int64 a; }; enum E { go };", "no enumerator can have this name"),
        ("extern int64 ticks(); enum class E { ticks };", ""),
        ("struct P { int64 a; }; struct B { P s; P* f() { return &s; } };", "operand: the compiler takes `s` here for a constant"),
        ("struct P { int64 a; }; struct B { P s; P item; P* f() { return &this->s; } P* g() { return &item; } };", ""),
        ("int64 log = 1; int64 hex_encode = 2;", ""),
        ("alignas(1) int64 x = 1;", "an alignment of at least 8"),
        ("alignas(16) int64 x = 1; alignas(0) int64 y = 1;", ""),
        ("int64 f() requires true { return 1; }", "is no template"),
        ("template<class T> concept C = requires { };", "asks for nothing"),
        ("template<class T> requires !std::is_same_v<T, int64> int64 f(T a) { return 1; }", "needs parentheses"),
        ("template<> struct S<int64> { };", "no template of this name"),
        ("struct S { }; template<class T> struct S<T*> { };", "no template of this name"),
        ("template<class T> struct S { }; template<> struct S<int64> { }; template<class T> struct S<T*> { };", ""),
        ("void g() { std::vector<const int64> v; }", "cannot be `const`"),
        ("void g() { std::vector<int64&> v; }", "`std::vector` cannot be `int64&`"),
        ("std::vector<void> v;", "cannot be `void`"),
        ("std::vector<const int64*> v; std::vector<void*> w; std::vector<std::vector<int64>> x;", ""),
        ("struct S { }; void g() { using enum S; }", "`using enum` needs an enum"),
        ("enum class S { a }; void g() { using enum S; }", ""),
        ("struct S { [[offset(0)]] int64 a; [[offset(4)]] int64 b; };", "at offset 4 overlaps the field `a`"),
        ("struct S { [[offset(0)]] int64 a; [[offset(8)]] int64 b; [[offset(16)]] int32 c[2]; [[offset(24)]] int8 d; };", ""),
        ("template<class T> struct B { void set(T v, int64 f); }; template<class T> void B<T>::set(T v, int64 f = 0) { } void g() { B<int64> b; b.set(1); }", "belongs to the declaration in the class"),
        ("template<class T> struct B { void set(T v, int64 f); }; template<class T> void B<T>::set(T v, int64 f = 0) { }", "declaration: the default value of `f` belongs to the declaration in the class"),
        ("struct S{void f(int32 x);}; void S::f(int32 x=0){}", ""),
    ]);
}

#[test]
fn closures_keep_locals_of_outer_functions() {
    let kept = "return: ";
    check(&[
        ("void g() { int64 a = 1; auto f = [&]() { return [&a]() { return a; }; }; }", ""),
        ("void g() { int64 a = 1; auto f = [&]() { return [&]() { return a; }; }; }", ""),
        ("void g(int64 a) { auto f = [&]() { return [&a]() { return a; }; }; }", ""),
        ("void g() { int64 a = 1; auto f = [&]() { auto h = [&a]() { return a; }; return h; }; }", ""),
        ("void g() { auto f = []() { int64 a = 1; return [&a]() { return a; }; }; }", kept),
        ("void g() { auto f = []() { int64 a = 1; return [&]() { return a; }; }; }", kept),
        ("auto g() { int64 a = 1; return [&a]() { return a; }; }", kept),
    ]);
}

#[test]
fn default_arguments_are_read_by_calls() {
    check(&[
        ("struct S { int64 a; }; void h(int64 a = S + 1) { }", ""),
        ("int64 f() = delete; void h(int64 a = f()) { }", ""),
        ("int64 a[2] = {}; void h(int64 b = a[5]) { }", ""),
        ("void g() { auto k = [](int64 a = [](int64 b) { return &(b + 1); }(1)) { }; }", ""),
        ("void h(int64 a = [](int64 q) { defer { return 1; } return q; }(1)) { }", ""),
        ("int64 a[2] = {}; void h() { int64 b = a[5]; }", "index 5 is outside of `a`"),
    ]);
}

#[test]
fn what_the_compiler_accepts() {
    check(ACCEPTED);
}

#[test]
fn what_the_compiler_refuses() {
    check_with(|_, _| true, REFUSED);
}

#[test]
fn places_where_the_compiler_accepts_it() {
    let r = "int64 r() { return 3; } template<int64 N> struct P { };";
    let run = "is known only at run time";
    check(&[
        (&format!("{r} void f(int64 n) {{ static constexpr int64 x = n; }}"), ""),
        (&format!("{r} void f() {{ static constexpr int64 x = r(); }}"), ""),
        (&format!("{r} void f(int64 n) {{ constexpr int64 x = n; }}"), run),
        (&format!("{r} void f() {{ const int64 n = r(); P<n> x; std::array<int64, n> y; }}"), ""),
        (&format!("{r} int64 n = 3; const int64 m = r(); P<n> x; void f() {{ P<m> x; std::array<int64, n> y; }}"), ""),
        (&format!("{r} void f() {{ int64 n = 3; P<n> x; }}"), run),
        (&format!("{r} void f(const int64 n) {{ P<n> x; }}"), run),
        (&format!("{r} void f(int64 n) {{ std::array<int64, n * 0> x; }}"), run),
        (&format!("{r} void f() {{ static int64 n = 3; P<n> x; }}"), run),
        ("struct S { int64 r() { return 1; } constexpr int64 f() { return r(); } };", ""),
        ("namespace n { constexpr int64 b = 2; } using namespace n; enum E { a = b, b = 1 };", ""),
        ("void f() { bool n = noexcept(std::format(\"{}\")); }", ""),
        ("void f() { int64 n = sizeof(std::format(\"{}\")); bool b = requires { std::format(\"{}\"); }; }", ""),
        ("namespace n { int64 v = 1; } using namespace n; void g(int64& p) { } struct S { int64 v; void f() { g(v); } };", ""),
        (
            "struct T { int64 a; T() { } template<class A> T& operator=(const A& o) { return *this; } \
             T& operator=(T&& o) { return *this; } }; void f() { T a; T b; b = a; }",
            "",
        ),
        ("constexpr int64 q(int64 a) { return a * a; } void f() { int64 a[q(2)] = {}; a[0] = 1; }", ""),
        ("int64 g = 1; int64& f() { try { } catch (int64 a) { return a; } return g; }", ""),
        ("struct A { virtual void f() = 0; }; void g(A* p) { auto y = *p; }", ""),
        ("struct A { virtual void f() = 0; }; void g(A* p) { A y = *p; }", "is abstract"),
        ("void g() { int64 f(int64 a = 1, int64 b); }", ""),
        ("int64 g = 1; void f() { using x = int64; if (g) using x = int32; }", ""),
        ("namespace n { template<> struct S<int64> { }; }", ""),
        ("auto g = []() { a: ; a: ; return 0; };", ""),
        ("void f() { auto g = []() { a: ; a: ; return 0; }; }", "is used twice"),
        ("template<class A> struct S { template<class T> concept C = true; };", ""),
        ("template<class A> struct B { struct S { template<class T> concept C = true; }; };", ""),
        ("template<int64 N> struct A { }; void f() { int64 n = 1; struct L { void g() { A<n> a; } }; }", ""),
        (
            "struct S { }; int64 f(int64 a) { return a; } int64 g() { return f([]() { using enum S; return 0; }()); }",
            "",
        ),
        ("struct S { }; int64 g() { auto f = []() { using enum S; return 0; }; return 1; }", "`S` is none"),
    ]);
}

#[test]
fn code_nobody_calls_needs_its_own_answer() {
    let base = "struct A { }; struct B : A, A { };";
    check(&[
        (&format!("void f() {{ {base} }}"), "twice as its direct base"),
        (&format!("void f() {{ auto g = [](auto a) {{ {base} }}; }}"), "twice as its direct base"),
        (&format!("void f() {{ auto g = [](auto a) {{ {base} }}; g(1); }}"), "twice as its direct base"),
        (&format!("void f() {{ struct L {{ void g() {{ {base} }} }}; }}"), "twice as its direct base"),
        ("template<class A> struct S { [[align]] struct T { int64 a; }; }; S<int64> g;", ""),
        ("template<class A> struct S { void f() { using x = int64; using x = int32; } }; S<int64> g;", ""),
        ("void f() { struct S { int64 a; S() : a(1), a(2) { } }; }", "is initialized twice"),
        ("template<class T> void f(T a) { using x = int64; using x = int32; }", ""),
        (
            "template<class T> void f(T a) { using x = int64; using x = int32; } void g() { f(1); }",
            "is declared above as",
        ),
        ("template<class T> void f(T a) { try { } int64 b = 1; }", "`try`"),
        ("struct S { float64 x; float64 y; float64& operator[](int32 i) { return i == 0 ? x : y; } };", "`this->x`"),
        ("struct S { float64 x; float64 qq; float64& operator[](int32 i) { return i == 0 ? x : qq; } };", ""),
    ]);
}

#[test]
fn specifiers_behind_the_type() {
    check(&[
        ("struct A { int32 static n; }; int32 A::n = 4; int64 main() { return A::n; }", ""),
        ("struct A { int32 const static k = 4; }; int64 main() { int32 v[A::k]; return A::k; }", ""),
        ("struct A { int32 constexpr static k = 4; }; int64 main() { return A::k; }", ""),
        ("struct A { int32 static* p; }; int64 main() { A::p = nullptr; return 0; }", "never defined"),
        ("struct A { static int32 m; int32 n; }; int64 main() { return A::n; }", "needs an object here"),
    ]);
}

#[test]
fn addresses_and_lambdas_that_outlive_the_function() {
    let own = "struct A { int32 v = 1; A* operator&() { return nullptr; } };";
    check(&[
        ("int32& f() { thread_local int32 n = 0; return n; }", ""),
        ("struct A { int32 v = 1; }; A* f() { thread_local A a; return &a; }", ""),
        ("struct A { int32 v = 1; }; A* f() { A a; return &a; }", "its address cannot be returned"),
        (&format!("{own} A* f() {{ A a; return &a; }}"), ""),
        (&format!("{own} A make() {{ return A(); }} void f() {{ A* p = &make(); }}"), ""),
        ("int32 f() { int32 n = 0; if (n) goto end; thread_local int32 k = 3; n = k; end: return n; }", ""),
        ("int32 f(int32 a) { switch (a) { case 1: thread_local int32 x = 5; return x; case 2: return 2; } return 0; }", ""),
        ("auto f(int32 x) { return [&, y = x] { return y; }; }", ""),
        ("auto f(int32 x) { return [&] { decltype(x) y = 1; return y; }; }", ""),
        ("auto f(int32 x) { return [&, y = x] { return x + y; }; }", "keeps a reference to `x`"),
        ("auto f() { const int32 k = 3; return [&] { return k; }; }", "keeps a reference to `k`"),
        ("auto f(int32 a) { return [&, a](int32 b) { return a + b; }; }", ""),
        ("auto f(int32 a, int32 b) { return [&, a] { return a + b; }; }", "keeps a reference to `b`"),
        ("auto f() { constexpr int32 k = 3; return [&] { int32 a[k] = {}; return a[0]; }; }", ""),
    ]);
}

#[test]
fn own_copies_of_a_class() {
    let main = "void f() { A a; A b; a = b; }";
    let by_value = "A& operator=(A o) { v = o.v; return *this; }";
    let second = "struct A { int32 v = 1; A() { } A(const A&) = delete;";
    check(&[
        (&format!("struct A {{ const int32 k = 1; int32 v = 2; {by_value} }}; {main}"), ""),
        (&format!("struct A {{ const int32 k = 1; int32 v = 2; }}; {main}"), "cannot be assigned"),
        (&format!("struct A {{ int32 v = 1; A() {{ }} A(const A& o) {{ }} A(A&& o) {{ }} {by_value} }}; {main}"), ""),
        (&format!("struct A {{ int32 v = 1; A() {{ }} A(A&& o) {{ }} {by_value} }}; {main}"), "cannot be assigned"),
        (
            &format!("struct B {{ const int32 k = 1; int32 v = 2; B& operator=(B o) {{ return *this; }} }}; struct A {{ B b; }}; {main}"),
            "cannot be assigned",
        ),
        (
            &format!("struct B {{ B() {{ }} B(const B& o) {{ }} B(B&& o) {{ }} B& operator=(B o) {{ return *this; }} }}; struct A : B {{ int32 v = 1; }}; {main}"),
            "cannot be assigned",
        ),
        (&format!("{second} A(A& o) {{ v = o.v; }} }}; void f() {{ A a; A b = a; }}"), ""),
        (&format!("{second} }}; void f() {{ A a; A b = a; }}"), "cannot be copied"),
        (&format!("{second} template<typename T> A(T& o) {{ v = 2; }} }}; void f() {{ A a; A b = a; }}"), ""),
        ("struct A { mutex m; A() { } A(A&& o) { } }; void f() { std::vector<A> l; l.reserve(2); }", ""),
    ]);
}

#[test]
fn fields_named_like_a_key() {
    let holds = |field: &str, code: &str| {
        format!("struct P {{ int32 v = 1; std::string s; }}; struct A {{ {field}; void f() {{ {code} }} }};")
    };
    check(&[
        (&holds("P w", "w.v = 2;"), "write `this->w`"),
        (&holds("P w", "w.s += 'a';"), ""),
        ("struct P { std::string s; }; struct A { P& w; A(P& p) : w(p) { w.s += 'a'; } };", ""),
        ("struct P { int32 v = 1; }; struct A { P& w; A(P& p) : w(p) { w.v += 1; } };", ""),
        (&holds("P w", "this->w.v = 2;"), ""),
    ]);
}

#[test]
fn bases_repeated_on_many_levels() {
    let mut source = "struct A0 { virtual int32 f() = 0; }; struct B0 : A0 { };".to_string();
    for k in 1..40 {
        let before = k - 1;
        source += &format!(" struct A{k} : A{before}, B{before} {{ }}; struct B{k} : A{before}, B{before} {{ }};");
    }
    let found = findings(&(source + " void g() { A39 a; }"), is_proven);
    assert!(found.len() == 1 && found[0].contains("is abstract"), "{found:?}");
}

#[test]
fn interfaces_shared_by_two_bases() {
    let interface = "interface I { int32 f(); };";
    let pure = "struct I { virtual int32 f() = 0; };";
    let other = "struct B : virtual I { int32 f() override { return 2; } };";
    check(&[
        (&format!("{interface} interface J : virtual I {{ }}; {other} struct C : J, B {{ }}; void g() {{ C c; }}"), ""),
        (&format!("{interface} interface J : virtual I {{ }}; struct C : J {{ }}; void g() {{ C c; }}"), "is abstract"),
        (&format!("{interface} struct A : virtual I {{ }}; {other} struct C : A, B {{ }}; void g() {{ C c; }}"), ""),
        (
            &format!("{pure} struct J : virtual I {{ virtual int32 h() = 0; }}; {other} struct C : J, B {{ int32 h() override {{ return 2; }} }}; void g() {{ C c; }}"),
            "",
        ),
        (&format!("{pure} struct A : virtual I {{ }}; {other} struct C : A, B {{ }}; void g() {{ C c; }}"), "is abstract"),
        (
            &format!("{pure} struct A : virtual I {{ int32 a = 1; int32 h() {{ return 1; }} }}; {other} struct C : A, B {{ }}; void g() {{ C c; }}"),
            "is abstract",
        ),
        (
            &format!("{pure} struct A : virtual I {{ virtual int32 h() {{ return 1; }} }}; {other} struct C : A, B {{ }}; void g() {{ C c; }}"),
            "",
        ),
    ]);
}

#[test]
fn words_behind_the_type_and_lost_declarations() {
    let interface = "interface I { int32 f(std::map<int32, std::vector<int32>>::iterator* a); };";
    check(&[
        ("int32 consteval f() { return 1; } void g() { constexpr int32 k = f(); }", ""),
        ("struct I { int32 virtual f() { return 1; } }; struct A : I { int32 f() override { return 2; } };", ""),
        ("struct I { int32 f() { return 1; } }; struct A : I { int32 f() override { return 2; } };", "`override`"),
        ("namespace z { int32 (g)(int32 a) { return a; } int32 f(); } int32 z::f() { return 1; }", ""),
        ("namespace z { int32 g(int32 a) { return a; } } int32 z::f() { return 1; }", "is not declared in the namespace"),
        ("struct A { int32 (x)(int32 a) { return a; } int32 i(); }; int32 A::i() { return 1; }", ""),
        ("struct A { struct B { int32 i(); }; }; int32 A::i() { return 1; }", "is not declared in"),
        (
            &format!(
                "{interface} struct M : I {{ int32 f(std::map<int32, std::vector<int32>>::iterator* a) override {{ return 1; }} }};"
            ),
            "",
        ),
    ]);
}

#[test]
fn octal_numbers() {
    check(&[
        ("struct A { uint8 a : 010; uint32 b : 0x10; uint32 c : 0b11; };", ""),
        ("struct A { uint8 a : 10; };", "`a` has 10 bits"),
        ("struct A { uint8 a : 0; };", "needs at least 1 bit"),
        ("struct A { [[offset(0)]] int64 a; [[offset(010)]] int32 b; };", ""),
    ]);
}

#[test]
fn members_of_an_unnamed_union() {
    let union = "union { int32 i; float32 f; };";
    let given = "union { int32 i = 1; float32 f; };";
    check(&[
        (&format!("struct A {{ {union} [[offset(4)]] int32 b; }};"), ""),
        ("struct A { int64 k; union { [[offset(8)]] int32 i; [[offset(8)]] float32 f; }; };", ""),
        ("struct A { [[offset(0)]] int32 k; [[offset(2)]] int32 b; };", "overlaps the field `k`"),
        (&format!("struct A {{ int32 k = 0; {given} }}; void f() {{ const A a; }}"), ""),
        (&format!("struct A {{ int32 k = 0; {union} }}; void f() {{ const A a; }}"), "needs an initializer"),
    ]);
}

#[test]
fn constexpr_addresses() {
    check(&[
        ("int32 g = 1; constexpr const int32& r = g;", ""),
        ("int32 g = 1; constexpr int32& r = g;", ""),
        ("int32 g = 1; constexpr int32 r = g;", "`g` is known only at run time"),
        ("const char* name() { return \"a\"; } constexpr const char* n = name();", ""),
        ("int32 one() { return 1; } constexpr auto n = one();", "`one` is no `constexpr` function"),
        ("int32 g() { return 1; } constexpr const int32& p = g();", "`g` is no `constexpr` function"),
        ("int32 w = 1; constexpr const int32& p = w + 1;", "`w` is known only at run time"),
        (
            "const char* g() { return \"a\"; } void f() { constexpr const char* p = g(); }",
            "`g` is no `constexpr` function",
        ),
        ("int32 g(int32 a) { return a; } constexpr int32 f(int32 a) { const int32 b = g(a) + 1; return b; }", ""),
        ("int32 g(int32 a) { return 1; } int32 g(float32 a) { return 1; } constexpr int32 f() { return g(1); }", ""),
        ("int32 g() { return 1; } constexpr int32 f() { int32 a = g(), b = 2; return a + b; }", ""),
        ("int32 g() { return 1; } constexpr int32 f() { const int32 b = g() + 1; return b; }", "always calls `g`"),
        ("int32 g(); constexpr int32 f() { return g(); } int32 g() { return 1; }", "always calls `g`"),
    ]);
}

#[test]
fn names_of_inner_and_opened_places() {
    let base = "struct Base { int32 v; Base(int32 v) : v(v) { } };";
    let inner = "template<typename T> struct S { int32 v = 1; };";
    let full = "template<> struct S<int32> { int32 v = 2; };";
    let partial = "template<typename T> struct S<T*> { int32 v = 2; };";
    check(&[
        (&format!("{base} struct A : Base {{ using Super = Base; A() : Super(1) {{ }} }};"), ""),
        (&format!("{base} struct A : Base {{ A() : Base(1), Super(1) {{ }} }};"), "`Super` is no field and no base"),
        ("namespace n { inline namespace v1 { int32 f(); } } int32 n::f() { return 1; }", ""),
        ("namespace n { namespace { int32 f(); } } int32 n::f() { return 1; }", ""),
        ("namespace n { namespace v1 { int32 f(); } } int32 n::f() { return 1; }", "not declared in the namespace"),
        (&format!("namespace n {{ {inner} }} using namespace n; {full}"), ""),
        (&format!("inline namespace n {{ {inner} }} {full}"), ""),
        (&format!("namespace {{ {inner} }} {full}"), ""),
        ("using namespace std; struct K { }; template<> struct hash<K> { };", ""),
        (&format!("namespace n {{ {inner} }} {full}"), "no template of this name"),
        (&format!("inline namespace n {{ {inner} }} {partial}"), "no template of this name"),
        ("enum Color { Red, Color };", ""),
        ("struct S { int32 v = 1; }; enum E { S, T };", "is also a function or type here"),
        ("enum struct E : int32; enum class E : int32 { A, B };", ""),
        ("enum struct E : int32; enum E : int32 { A, B };", "once as `enum`"),
    ]);
}

#[test]
fn templates_declared_in_two_steps() {
    let first = "template<typename T, typename U> int32 f(T a, U b) { return 1; }";
    check(&[
        (
            "template<typename A, typename B = int32> struct S; \
             template<typename A = int32, typename B> struct S { A a; B b; };",
            "",
        ),
        ("template<typename A = int32, typename B> struct S { A a; B b; };", "needs a default"),
        (&format!("{first} template<typename U, typename T> int32 f(T a, U b) {{ return 2; }}"), ""),
        (&format!("{first} template<typename U, typename T> int32 f(U a, T b) {{ return 2; }}"), "is defined twice"),
    ]);
}

#[test]
fn generic_lambdas_lose_what_they_capture() {
    let head = "struct W { template<typename C> void number(C c) { c(1); } template<typename C> void idle(C c) { } }; ";
    let rows = [
        ("void f() { int64 low = 0; W w; w.number([&](auto s) { low += s; }); }", "low"),
        ("void f() { int64 low = 0; W* p = nullptr; p->number([&low](const auto& s) { low += s; }); }", "low"),
        ("struct Z { int64 low = 0; W w; void f() { w.number([this](auto s) { low += s; }); } };", "low"),
        ("void f() { int64 low = 0; W w; w.number([&](int64 s) { low += s; }); }", ""),
        ("void f() { int64 low = 0; W w; w.number([q = low](auto s) { int64 r = q + s; }); }", ""),
        ("void f() { int64 low = 0; W w; w.number([&](auto s) { int64 low = 1; low += s; }); }", ""),
        ("void f() { int64 low = 0; W w; w.idle([&](auto s) { low += s; }); }", ""),
        ("int64 low = 0; void f() { W w; w.number([](auto s) { low += s; }); }", ""),
        ("struct Z { template<typename C> void run(C c) { c(1); } void f() { int64 low = 0; run([&](auto s) { low += s; }); } };", ""),
        ("template<typename T> struct X { template<typename C> void run(C c) { c(1); } }; void f() { int64 low = 0; X<int64> x; x.run([&](auto s) { low += s; }); }", ""),
    ];
    for (source, name) in rows {
        let wanted = match name {
            "" => String::new(),
            _ => format!("scope: `{name}` is not found: a lambda with an `auto` parameter loses what it captures in a template method of another class; write the type of the parameter"),
        };
        check(&[(&format!("{head}{source}"), &wanted)]);
    }
}

#[test]
fn direct_algorithm_callbacks() {
    let body = |code: &str| format!("void f() {{ std::vector<int32> v; {code} }} int64 main() {{ return 0; }}");
    let sort = |code: &str| body(&format!("std::sort(v.begin(), v.end(), [](auto a, auto b) {{ {code} }});"));
    let absent = "undeclared: `missing_limit` is not declared";
    check(&[
        (&body("std::sort(v.begin(), v.end(), [](const auto& a, const auto& b) { return missing_limit < b; });"), absent),
        (&body("auto n = std::count_if(v.begin(), v.end(), [](auto a) { return a == missing_limit; });"), absent),
        (&body("int32 n = std::accumulate(v.begin(), v.end(), 0, [](auto a, auto b) { return missing_limit; });"), absent),
        (&sort("auto x = a; auto y = b; return std::max(x, y) == x;"), "call-type: `std::max` finds no type for the `auto` parameter `a`"),
        (&sort("return std::max(a, 1) < b;"), ""),
        (&sort("auto x = a; return std::max(x, 1) < b;"), ""),
        (&sort("int32 x = a; auto y = b; return std::max(x, y) == x;"), ""),
        (&sort("auto x = (int32)a; auto y = b; return std::max(x, y) == x;"), ""),
        (&sort("auto x = a; x = 1; auto y = b; return std::max(x, y) == x;"), ""),
        (&sort("return q < b;"), ""),
        (&body("auto pred = [](auto a) { return missing_limit; };"), ""),
        (&body("auto pred = [](auto a, auto b) { return std::max(a, b) == a; }; std::sort(v.begin(), v.end(), pred); bool r = pred(1, 2);"), ""),
        (&format!("template<typename F> void take(F fn) {{ }} {}", body("take([](auto a) { return missing_limit; });")), ""),
        (&format!("int32 missing_limit = 3; {}", sort("return missing_limit < b;")), ""),
    ]);
}

#[test]
fn generic_lambdas_transferred_to_methods() {
    let program = |methods: &str, body: &str| {
        format!(
            "struct Sink {{ template<typename F> {methods} }};
             void send() {{ int64 total = 0; Sink sink; {body} }}
             int64 main() {{ return 0; }}"
        )
    };
    let direct = "void use(F f) { f(1); }";
    let copy = "void use(F f) { auto next = f; next(1); }";
    let stored = "auto add = [&](auto x) { total += x; }; sink.use(add);";
    let literal = "sink.use([&](auto x) { total += x; });";
    let lost = "scope: `total` is not found: a lambda with an `auto` parameter";
    check(&[
        (&program(direct, stored), lost),
        (&program("static void use(F f) { f(1); }", "Sink::use([&](auto x) { total += x; });"), lost),
        (&program(copy, literal), lost),
        (&program("void use(F f) { pass(f); } template<typename G> void pass(G g) { g(1); }", literal), lost),
        (&program("void use(F f) { }", stored), ""),
        (&program("static void use(F f) { }", "Sink::use([&](auto x) { total += x; });"), ""),
        (&program("void use(F f) { f(1); } void use(int64 x) { }", stored), ""),
        (&program(direct, "auto add = [&](auto x) { total += x; }; auto other = add; sink.use(add);"), ""),
        (&program(copy, "sink.use([&](auto x) { if constexpr (false) { total += x; } });"), ""),
        (&program("void use(F f) { auto next = f; }", literal), ""),
        (&program("void use(F f) { pass(f); } template<typename G> void pass(G g) { }", literal), ""),
        (&program(direct, "auto add = [&](int64 x) { total += x; }; sink.use(add);"), ""),
        (&program(copy, "sink.use([n = total](auto x) { int64 v = n + x; });"), ""),
        (&program(copy, "sink.use([&](auto x) { int64 total = 0; total += x; });"), ""),
        (&program(copy, "sink.use([&](auto x) { int64 v = x; });"), ""),
        (&program("void use(F f) { if constexpr (false) { f(1); } }", stored), ""),
        (&program(direct, "auto add = [&](auto x) { total += x; }; if constexpr (false) { sink.use(add); }"), ""),
    ]);
}

#[test]
fn arguments_follow_the_written_template_parameters() {
    let head = "template<uint8 N, typename T> struct A { }; template<typename T, int64 M> using X = A<M, T>;";
    check(&[
        (&format!("{head} void f() {{ X<int32, 3> x; }}"), ""),
        (&format!("{head} void f() {{ X<int32, 300> x; }}"), "300 does not fit `N`"),
        (&format!("{head} void f() {{ X<int32, int64> x; }}"), "`M` needs a value, not the type `int64`"),
        ("template<typename T, typename U> using X = std::array<U, 4>; void f() { X<int32, int64> x; }", ""),
    ]);
}

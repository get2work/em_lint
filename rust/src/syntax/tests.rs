use std::time::{Duration, Instant};

#[cfg(feature = "model")]
use super::rule_semicolon;
use super::{discarded_possible, rule_adjacent, rule_balance, rule_jumps, rule_separator, rule_stmt, rule_switch};
use crate::base::{Finding, State, Unit};

fn found(rule: fn(&Unit, &State) -> Vec<Finding>, text: &str) -> Vec<(usize, String)> {
    let mut state = State::default();
    state.macros.insert("u8".to_string());
    let unit = Unit::new(text, "x.em").unwrap();
    rule(&unit, &state).into_iter().map(|f| (f.line, f.message)).collect()
}

fn check(rule: fn(&Unit, &State) -> Vec<Finding>, text: &str, expected: &[(usize, &str)]) {
    let found = found(rule, text);
    let found: Vec<(usize, &str)> = found.iter().map(|(line, text)| (*line, text.as_str())).collect();
    assert_eq!(found, expected, "{text}");
}

#[test]
fn balance() {
    let open = "expected `}` got eof - `{` opened here is never closed";
    check(rule_balance, "void f() {\n(", &[(1, open)]);
    check(rule_balance, "f(]\n)", &[(1, "expected `)` got `]`")]);
    check(rule_balance, "}\n)", &[(1, "expected nothing, got `}`")]);
    check(rule_balance, "#if (\n\"(\" ()", &[]);
    check(rule_balance, "#line 1 \"a.em\"\nnamespace n {\n#line 1 \"b.em\"\n}", &[]);
    let two = [(1, open), (1, "expected nothing, got `}`")];
    check(rule_balance, "#line 1 \"a.em\"\nnamespace n {\n#line 1 \"b.em\"\n}}", &two);
}

#[test]
fn separator() {
    let sibling = "expected `,` before `{` - this sibling braced initializer entry starts here";
    check(rule_separator, "S s[] = { {1}\n{2} };", &[(2, sibling)]);
    check(rule_separator, "int32 a[] = { 1 2 };", &[(1, "expected `,` before numeric initializer element `2`")]);
    check(rule_separator, "x = ;", &[(1, "expected an assignment expression before `;`")]);
    check(rule_separator, "x =", &[(1, "expected an assignment expression after `=` before eof")]);
    check(rule_separator, "f(1,);", &[(1, "empty argument before `)`")]);
    check(rule_separator, "f(,);", &[(1, "empty argument before `,`")]);
    check(rule_separator, "if (a) { } { b; } auto g = [=] { };", &[]);
    check(rule_separator, "S s = { \"a\" \"b\" };", &[]);
}

#[test]
fn stmt() {
    let missing = "expected ; got identifier";
    check(rule_stmt, "void f() {\n a = 1\n b = 2;\n}", &[(3, missing)]);
    check(rule_stmt, "void f() {\n a\n .b()\n .c();\n S t\n .x;\n}", &[(6, "expected ; got .")]);
    check(rule_stmt, "S s = {\n .x = 1\n .y = 2\n};", &[(3, "expected , got .")]);
    check(rule_stmt, "struct S { int32 a; }\nint32 b;", &[(1, "expected ; after definition of `S`")]);
    check(rule_stmt, "void f() {\n a = b\n 'c';\n}", &[(3, "expected ; got char")]);
    let prefix = "`u` string prefix is not supported; Enma accepts only L and R";
    check(rule_stmt, "x = u\"a\";\ny = u8\"a\";", &[(1, prefix)]);
}

#[test]
#[cfg(feature = "model")]
fn semicolon() {
    check(rule_semicolon, "struct S {\n int32 a\n};", &[(3, "expected ; got }")]);
    check(rule_semicolon, "struct S {\n int32 a;\n S() = default\n};", &[]);
    check(rule_semicolon, "int64 f(int16 a)\nint64 main() { }", &[(2, "expected { got keyword")]);
    check(rule_semicolon, "delegate int64 f(int16 a)\nint64 main() { }", &[]);
    check(rule_semicolon, "struct S {\n virtual void f() = 0\n};", &[]);
    let field = "struct S {\n bool a = (false && false)\n std::string b;\n};";
    check(rule_stmt, field, &[(3, "expected ; got identifier")]);
    for text in
        ["static\nint64 f();", "void f() {\n int64\n a = 1;\n r\n .f();\n}", "void f() {\n a = std::\n max(1, 2);\n}"]
    {
        check(rule_stmt, text, &[]);
    }
}

#[test]
fn switch() {
    let twice = "duplicate `case 1` label";
    check(rule_switch, "void f() { switch (x) { case 1: case 'a': case 'b':\ncase 1: } }", &[(2, twice)]);
    check(rule_switch, "void f() { switch (x) { case a: const int32 a = 1; case a: } }", &[]);
    check(rule_switch, "void f() { switch (x) { case 1: case 1: switch (y) { } } }", &[]);
    check(rule_switch, "void f(auto x) { switch (x) { case 1: case 1: } }", &[]);
}

#[test]
fn a_property_behind_an_access_word_has_no_entries() {
    let property = "property int64 p { get { return 1; } set { m = value; } } };";
    check(rule_separator, &format!("class S {{ int64 m = 0; public: {property}"), &[]);
    check(rule_separator, &format!("class S {{ int64 m = 0; {property}"), &[]);
    check(rule_separator, &format!("class S {{ int64 m = 0; public: private: static {property}"), &[]);
}

#[test]
fn a_line_break_in_the_head_of_a_lambda_ends_nothing() {
    for head in ["vec2\nN", "typename\nT", "Integral\nT", "typename\nT\n=\nint32", "int64\nN, class\nT"] {
        check(rule_stmt, &format!("void f() {{ auto g = [=]<{head}>(int64 a) {{ return 1; }}; }}"), &[]);
    }
    check(rule_stmt, "void f() { int64 a = b[1] < 2\nint64 c = 1; }", &[(2, "expected ; got identifier")]);
}

#[test]
fn a_missing_semicolon_has_a_hint() {
    let unit = Unit::new("int64 main() { int64 a = 1\nreturn a; }", "x.em").unwrap();
    let found = rule_adjacent(&unit, &State::default());
    assert_eq!(found[0].hint.as_deref(), Some("add `;` at the end of the statement before this line"));
}

#[test]
fn an_unknown_prefix_is_told_once() {
    check(rule_adjacent, "int64 main() { std::string a = u8\"x\"; return 0; }", &[]);
}

#[test]
fn a_member_behind_default_needs_no_semicolon() {
    for word in ["default", "delete"] {
        for text in ["S a;", "S\na;", "S\na\n;", "int64\na;"] {
            check(rule_stmt, &format!("struct S {{ }}; struct T {{ T() = {word}\n{text} }};"), &[]);
        }
    }
}

#[test]
fn discarded_branches() {
    for text in ["auto f() {", "f() { if constexpr (a) }", "f(int32 a, const auto b) {", "{ template<class T> }"] {
        assert!(discarded_possible(text), "{text}");
    }
    for text in ["f() { auto a = 1; }", "f(autos a)", "f() { constexpr if (a) }"] {
        assert!(!discarded_possible(text), "{text}");
    }
}

#[test]
fn long_and_endless_input_stays_linear() {
    let texts = [
        format!("void f() {{\n a\n{};\n}}", " .go(1, 2)\n".repeat(20_000)),
        format!(") int32 v = a\n{}", "a, b\n.x\n".repeat(20_000)),
        format!("{}{}", "{".repeat(100_000), ";".repeat(100_000)),
        format!("void f() {{ {} }}", "switch (] ".repeat(50_000)),
        format!("void f() {{ switch (x) {{ {} }} }}", "const int32 b = 1; case a: ".repeat(5_000)),
        "struct a : ".repeat(100_000),
        format!("{}1 2", "1+".repeat(100_000)),
    ];
    let start = Instant::now();
    for text in &texts {
        for rule in [rule_balance, rule_separator, rule_stmt, rule_switch] {
            found(rule, text);
        }
    }
    assert!(start.elapsed() < Duration::from_secs(20));
}

#[test]
#[cfg(feature = "model")]
fn valid_code_that_looks_like_a_mistake() {
    for text in [
        "void f() { for (;;) try { g(); } catch (int32) { continue; } }",
        "void f() { while (a) try { g(); } catch (int32) { break; } catch (...) { continue; } }",
        "void f() { for (;;) if (a) try { g(); } catch (...) { continue; } else break; }",
        "void f() { switch (a) case 1: try { g(); } catch (int32) { break; } }",
        "void f() { switch (a) { case 1: case 2: break; default: break; } }",
        "struct S { int32 n; }; void f() { struct S b{5}; class S c{5}; }",
        "template<class A, class B = int32> struct P { A a; P(A x, B y) : a(x) { } };",
        "struct H : Slot<int32(Key k, Val v)> { int32 m = 3; }; class I : public Slot<void(int32 a, Val v)> { };",
        "int32 f(int32 a ...) { return a; }",
        "void f() {\nbool g = std::is_same_v<int32 C::*, U\nC::*>;\n}",
        "struct S { };\nauto make() -> struct S { return S{}; }\nint64 main() { return 0; }",
        "struct T : S<int32{ 3 }> { int32 b = 2; int32 f() { return b; } };",
        "struct T : S<(1 < 2)>, U { int32 b = 2; }; auto f() -> V<int32{ 2 }> { return V<int32{ 2 }>{}; }",
        "struct T { bool operator<(T a) requires C { return b; } bool operator>(T a) const { return b; } };",
        "void f() { if (std::string(\"\") < [](int32 a) -> std::string { return g(a); }(1)) { h(); } }",
        "struct T : S<int32{ 3 }, int32{ 4 }> { int32 b = 2; int32 f() { return b; } };",
        "void f() { S a{1}, b{2}; int32 c[] = {1, 2}; auto d = std::pair<int32, int32>{1, 2}; S<int32{ 3 }> e{4}; }",
        "struct S { int32 interface; S() : interface{ 1 } { interface = 2; } int32 property() override { return 1; } };",
        "struct D : public A, public B, public C, public E, public F, public G, public H, public I { int32 z = 9; };",
        "auto f = []() -> std::map<std::string, std::vector<std::pair<int32, std::pair<std::string, int32>>>> { m(); };",
        "typedef int32 MyInt; int32 f(int32 v) {\nMyInt x = (MyInt)\nv; return x; }",
        "constexpr auto f = [](int32 a) constexpr { return a * 2; }; auto g = [] constexpr { return 1; };",
        "int32 f() { if consteval { return 1; } return 2; } constexpr auto g = [] constexpr { return 1; };",
        "auto f = [](int32 a) mutable constexpr noexcept { return a; }; auto g = [] consteval -> int32 { return 1; };",
        "struct A { A() : x{1}, y(2) { } A(int32 a) : v{1, 2}, s(\"ab\"), n{3} { } };",
        "void f() { S a{1}, b(2); auto c = S{1}.d + S{2}.d; }",
        "void f() { auto p = &A::operator+=; auto q = &A::operator<<=; }",
        "V override(int64 i) { V v;\nv\n.\ni = i; return v; }",
        "struct V final(int64 i) { struct V v;\nv\n.\ni = i; return v; }",
    ] {
        for rule in [rule_jumps, rule_semicolon, rule_adjacent, rule_separator, rule_stmt] {
            check(rule, text, &[]);
        }
    }
    check(rule_jumps, "void f() { try { } catch (int32) { continue; } }", &[(1, "`continue` outside of a loop")]);
}

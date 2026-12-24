use super::{rule_member, rule_type_literal, rule_type_order, Hierarchy};
use crate::base::{file_scope, Finding, State, Unit};

fn check(rule: fn(&Unit, &State) -> Vec<Finding>, text: &str) -> Vec<String> {
    let unit = Unit::new(text, "a.em").expect("a readable unit");
    let mut state = State::default();
    state.file_scope = file_scope(&unit);
    rule(&unit, &state).into_iter().map(|finding| format!("{}: {}", finding.line, finding.message)).collect()
}

#[test]
fn missing_and_inherited_members() {
    let text = "struct A { int32 v; void run(int32 a) {} };\nstruct B : A { int32 w; };\n\
                void f(B b) {\n  b.v = 1;\n  b.x = 1;\n  b.run();\n  b.run(\"a\");\n}\n";
    assert_eq!(
        check(rule_member, text),
        [
            "5: no field `x` on type `B`",
            "6: B.run() expects 1 argument(s), got 0 (declared at a.em:1)",
            "7: B.run() arg 1: cannot pass a string literal where `int32` is expected (declared at a.em:1)",
        ]
    );
}

#[test]
fn a_field_default_that_no_constructor_uses() {
    for (constructors, wrong) in [
        ("", true),
        ("S() { }", true),
        ("S() = default;", true),
        ("S() : b(1) { }", true),
        ("S(int32 x) : a(\"b\") { } S() { }", true),
        ("void go() { S(1); }", true),
        ("S(int32 x) : b(x), a(\"b\") { }", false),
        ("public: explicit S(int32 x) : a{\"b\"} { S y(1); } S() : S(1) { }", false),
        ("S();", false),
    ] {
        let text = format!("struct S {{\n  std::string a = 2;\n  int32 b;\n  {constructors}\n}};\n");
        assert_eq!(check(rule_type_literal, &text).len(), usize::from(wrong), "{constructors}");
    }
}

#[test]
fn ambiguous_members() {
    let text = "struct L { int32 v; };\nstruct R { int32 v; };\nstruct D : L, R {\n  int32 get() { return v; }\n};\n\
                int32 f(D d) {\n  return d.v;\n}\n";
    assert_eq!(
        check(rule_member, text),
        [
            "7: `d.v` is ambiguous - `v` is reachable through both `L` and `R`",
            "4: `this->v` is ambiguous - `v` is reachable through both `L` and `R`",
        ]
    );
    let shared = text.replace("D : L, R", "D : virtual L, R");
    assert!(check(rule_member, &shared).is_empty());
}

#[test]
fn a_nested_type_has_members_of_its_own() {
    for (body, count) in [
        ("struct K { int32 v; int32 get() { return v; } };", 0),
        ("struct K { int32 v; int32 get() { return this->v; } };", 0),
        ("struct alignas(16) K { int32 v; int32 get() { return v; } };", 0),
        ("struct K final { int32 v; int32 get() { return v; } };", 0),
        ("struct K { int32 v; }; int32 get() { return v; }", 1),
        ("int32 get() { if (true) { return v; } return 0; }", 1),
    ] {
        let text = format!("struct L {{ int32 v; }};\nstruct R {{ int32 v; }};\nstruct D : L, R {{ {body} }};\n");
        assert_eq!(check(rule_member, &text).len(), count, "{body}");
    }
}

#[test]
fn literals_that_are_no_numbers() {
    for (text, count) in [
        ("std::string a = 7_s;\nstd::string f() {\n  return 0x10_hex;\n}\n", 0),
        ("std::string a = 7_5;\nstd::string f() {\n  return 7_5a;\n}\n", 0),
        ("std::string a = R\"(\nstd::string b = 5;\nint64 c = \"x\";\n)\";\n", 0),
        ("std::string f() {\n  return R\"(\n  return 5;\n)\";\n}\n", 0),
        ("int64 a = \"x_y\";\nstd::string f() {\n  return 5;\n}\n", 2),
    ] {
        assert_eq!(check(rule_type_literal, text).len(), count, "{text}");
    }
}

#[test]
fn classes_above_themselves_end() {
    let text = "struct S : S { int32 a; };\nstruct P : Q, S { };\nstruct Q : P { int32 b; };\nvoid f(P p, S s) { p.b; s.a; }\n";
    let unit = Unit::new(text, "a.em").expect("a readable unit");
    let hierarchy = Hierarchy::new(&unit);
    let id = hierarchy.table.id("P").expect("P");
    assert!(!hierarchy.may_be_ambiguous(id));
    assert_eq!(hierarchy.inherited_member(id, "a").0.len(), 1);
    assert!(check(rule_member, text).is_empty());
}

#[test]
fn depth_of_the_input_does_not_nest_calls() {
    let mut text = String::from("struct C0 { int32 v; };\nstruct M { void v() {} };\n");
    for i in 1..5_000 {
        text += &format!("struct C{i} : C{} {{ }};\n", i - 1);
    }
    text += "struct D : C4999, M { };\n";
    let (open, close) = ("(".repeat(5_000), ")".repeat(5_000));
    text += &format!("void f(D d) {{\n  if {open}d.v{close} {{ }}\n}}\n");
    assert!(check(rule_member, &text).is_empty());
}

#[test]
fn a_text_is_a_bool() {
    let text = "bool a = \"a\";\nbool f() {\n  return \"a\";\n}\nint32 g() {\n  return \"a\";\n}\n";
    let found = check(rule_type_literal, text);
    assert_eq!(found, ["6: no viable conversion from `std::string` to `int32` - `g()` returns `int32`"]);
}

#[test]
fn a_repeated_typedef_is_no_use() {
    assert!(check(rule_type_order, "typedef int64 A;\ntypedef int64 A;\nusing A = int64;\n").is_empty());
}

#[test]
fn methods_nobody_declares() {
    let text = "struct [[serialize]] S { int32 a; };\nvoid f(S s) {\n  s.step(1);\n  s.to_bytes();\n  s.clamp(1);\n}\n\
                struct B { void step() { } };\nstruct D : B { };\nvoid g(D d) { d.step(1); }\n";
    assert_eq!(
        check(rule_member, text),
        ["5: no method `clamp()` on type `S`", "9: D.step() expects 0 argument(s), got 1 (declared at a.em:7)",]
    );
}

#[test]
fn a_member_of_an_interface() {
    let text = "interface I { int64 f() { return 1; } };\nstruct S : I { };\nvoid g(S s) {\n  s.f();\n  s.h();\n}\n";
    assert_eq!(check(rule_member, text), ["5: no method `h()` on type `S`"]);
}

#[test]
fn members_in_unchecked_code() {
    let text = "struct S { int32 a; void m(int32 a) { } };\nstruct T : S { };\nvoid f() {\n\
                \x20 auto k = [](auto x) { S s; s.nope = 1; T t; t.m(\"a\"); };\n\
                \x20 auto j = [](auto x) { S s; s.nope = 1; };\n  j(1);\n\
                \x20 if constexpr (false) { S s; s.nope = 1; s.m(\"a\"); }\n}\n\
                template<typename T> void h(T x) { S s; s.nope = 1; }\n";
    assert_eq!(check(rule_member, text), ["5: no field `nope` on type `S`", "7: no field `nope` on type `S`"]);
}

#[test]
fn literals_and_order() {
    let text = "std::string s = 5;\nint32 n = \"0123456789012345678901234567\";\nT t;\nstruct T { };\n";
    assert_eq!(
        check(rule_type_literal, text),
        [
            "1: no viable conversion from `int64` to `std::string` - `s` is declared `std::string` and initialized from 5",
            "2: no viable conversion from `std::string` to `int32` - `n` is declared `int32` and initialized from \
             \"01234567890123456789012",
        ]
    );
    assert_eq!(check(rule_type_order, text).len(), 1);
}

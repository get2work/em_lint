use super::{check_calls, check_intrinsics};
use crate::base::{State, Unit};

const TEXT: &str = "void text(std::string s) { }\nvoid number(int32 n) { }\n";

fn found(source: &str) -> Vec<String> {
    let unit = Unit::new(source, "in.em").expect("readable");
    let state = State::default();
    let all = check_calls(&unit, &state).into_iter().chain(check_intrinsics(&unit, &state));
    all.map(|(file, line, message)| format!("{file}:{line}: {message}")).collect()
}

fn accepted(body: &str) {
    assert_eq!(found(&format!("{TEXT}{body}")), Vec::<String>::new(), "{body}");
}

fn rejected(body: &str, want: &str) {
    assert_eq!(found(&format!("{TEXT}{body}")), [want], "{body}");
}

#[test]
fn literals() {
    for zero in ["0", "0x0", "0L", "(0)", "\"0\""] {
        accepted(&format!("void f() {{ text({zero}); }}"));
    }
    for (value, kind) in [("1", "int64"), ("-0", "int64"), ("1.5", "float64"), ("1.5f", "float32"), ("'c'", "char")] {
        rejected(
            &format!("void f() {{ text({value}); }}"),
            &format!("in.em:3: text() parameter 's': no conversion from `{kind}` to `std::string`"),
        );
    }
}

#[test]
fn innermost_declaration_wins() {
    let error = "in.em:3: number() parameter 'n': no conversion from `std::string` to `int32`";
    rejected("void f(std::string a) { { int32 a = 1; number(a); } number(a); }", error);
    rejected("void f(int32 a) { for (std::string a : g()) { number(a); }number(a); }", error);
    rejected("void f() { auto h = [](std::string a) { number(a); }; }", error);
    accepted("void f(std::string a) { { unknown_t a = g(); number(a); } }");
    accepted("void f(std::string a) { auto h = [a]() { number(a); }; }");
    accepted("void f() { auto number = [](std::string s) { }; number(\"a\"); }");
}

#[test]
fn unrelated_types_and_overloads() {
    let types = "struct a_t { int32 v; }; struct b_t { int32 v; }; void g(a_t a) { } ";
    rejected(
        &format!("{types}void f(b_t b) {{ g(b); }}"),
        "in.em:3: g() parameter 'a': no conversion from `b_t` to `a_t` - they are unrelated types",
    );
    accepted("struct a_t { a_t(int32 v) { } }; void g(a_t a) { } void f() { g(1); }");
    rejected(
        "void g(int32 a) { } void g(float32 a) { } void f() { g(\"a\"); }",
        "in.em:3: g() has no overload accepting argument types (`std::string`); every local candidate has a provably \
         incompatible parameter",
    );
}

#[test]
fn std_max() {
    let calls = "void f(float32 a, float64 b) { std::max(a, b); }";
    let messages = found(calls);
    assert_eq!(messages.len(), 1);
    assert!(messages[0].starts_with("in.em:1: no matching function template for call to `std::max` - "));
    accepted(&format!("#define max(a, b) a\n{calls}"));
    accepted("void f(float32 a, float64 b) { std::max(b, a); std::min(a, b); { int32 a = 1; std::max(a, b); } }");
    accepted("struct s_t { float32 a; void f(float64 b) { std::max(1.0f, b); } };");
}

#[test]
#[cfg(feature = "model")]
fn std_max_takes_the_nearest_declaration() {
    let source = |code: &str| format!("float32 a = 1.0f;\n{code}\nint64 main() {{ return 0; }}\n");
    for code in [
        "namespace n { float64 a = 0.5; float64 f(float64 b) { return std::max(a, b); } }",
        "namespace { struct s_t { float64 a = 0.5; float64 f(float64 b) { return std::max(a, b); } }; }",
        "union u_t { float64 a; float64 f(float64 b) { return std::max(a, b); } };",
        "struct s_t final { float64 a = 0.5; float64 f(float64 b) { return std::max(a, b); } };",
        "float64 f(float64 b) { if (float64 a = b) return std::max(a, b); return b; }",
        "float64 f(float64 b) { if (float64 a = b; a > 1.0) return std::max(a, b); return b; }",
        "float64 f(std::pair<float64, float64> p) { auto [a, b] = p; return std::max(a, b); }",
        "float64 f(std::map<float64, float64> m) { for (auto& [a, b] : m) return std::max(a, b); return 0.0; }",
    ] {
        assert_eq!(found(&source(code)), Vec::<String>::new(), "{code}");
    }
    assert_eq!(found(&source("void f(float64 b) { std::max(a, b); }")).len(), 1);
}

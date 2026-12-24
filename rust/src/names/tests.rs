use super::text::{declarator_shapes, ends_qualified_name};
use super::{rule_undeclared, unevaluated_spans};
use crate::base::{State, Unit, OUT_OF_LINE};
use crate::patterns;

patterns! {
    DECLARATOR_SHAPE = [r"(?<![\w.>:])([A-Za-z_][\w:]*)(?:\s*<[^;{}()]*>)?[\s*&]+([A-Za-z_]\w*)\s*(?=[=;,)\[{(:])"];
    UNEVALUATED_OPERAND = [r"\b(?:sizeof\s*(?:\.\.\.)?|alignof|typeid|decltype|noexcept)\s*\("];
}

const TOKENS: &[&str] = &[
    "a", "b1", "_c", "9", "\u{e9}", "\u{b2}", "sizeof", "decltype", "noexcept", "::", "::", ":", "~", "<", "<", ">",
    ">", "(", "(", ")", " ", " ", "\n", "\u{a0}", "*", "&", "...", ".", ",", ";", "{", "}", "=", "->", "[",
];

fn soups() -> impl Iterator<Item = String> {
    let mut state = 7u64;
    let mut next = move |size: usize| {
        state = state.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (state >> 33) as usize % size
    };
    (0..200_000).map(move |_| (0..2 + next(22)).map(|_| TOKENS[next(TOKENS.len())]).collect())
}

#[test]
fn scanners_agree_with_their_patterns() {
    let (mut qualified, mut shapes, mut operands) = (0, 0, 0);
    for text in soups() {
        let mut expected: Vec<usize> = OUT_OF_LINE.find_iter(&text).map(|m| m.end() - 1).collect();
        expected.dedup();
        let found: Vec<usize> =
            text.match_indices('(').map(|(at, _)| at).filter(|&at| ends_qualified_name(&text, at)).collect();
        assert_eq!(found, expected, "{text:?}");
        qualified += found.len();

        let expected: Vec<_> =
            DECLARATOR_SHAPE.find_iter(&text).map(|m| (m[1].to_string(), m[2].to_string())).collect();
        let found: Vec<_> =
            declarator_shapes(&text).into_iter().map(|(kind, name)| (kind.to_string(), name.to_string())).collect();
        assert_eq!(found, expected, "{text:?}");
        shapes += found.len();

        let expected: Vec<usize> = UNEVALUATED_OPERAND.find_iter(&text).map(|m| m.end() - 1).collect();
        let found: Vec<usize> = unevaluated_spans(&text).into_iter().map(|(open, _)| open).collect();
        assert_eq!(found, expected, "{text:?}");
        operands += found.len();
    }
    assert!(qualified > 300 && shapes > 500 && operands > 500, "{qualified} {shapes} {operands}");
}

#[cfg(feature = "pp")]
#[test]
fn unknown_values_can_be_errors() {
    use super::undeclared::undeclared;
    use crate::pp::{build, Source};

    let errors = |body: &str, strict: bool| {
        let source = Source { text: Some(body), ..Source::default() };
        let (unit, state) = build(&source, false, &[]).expect("readable");
        undeclared(&unit, &state, strict).expect("closed literals").iter().filter(|one| !one.advisory).count()
    };
    for (body, count) in [
        ("void main() { int32 a = nope; }", 1),
        ("void h(int32 a = nope) { } void main() { h(); }", 1),
        ("template<typename T> void h(T x) { x + nope; } void main() { }", 1),
        ("void g() { if constexpr (false) { nope = 1; } } void main() { }", 1),
        ("void h(int32 a = nope) { } void main() { h(1); }", 0),
        ("void main() { std::vector<int32> v; v[nope] = 1; }", 0),
        ("void main() { auto k = [](auto x) { return nope; }; }", 0),
        ("struct P { int32 x; } *p; void main() { p = nullptr; }", 0),
        ("struct defer { int32 n; }; void main() { struct defer d{5}; d.n = 1; }", 0),
        ("void main() { int64 k = 1; decltype(k)(w); w = 2; }", 0),
        ("enum class e_t { ONE }; void main() { using e_t::ONE; auto a = ONE; }", 0),
        ("using namespace other; void main() { int32 a = nope; }", 0),
        ("void g() { int32 a = nope; }", 0),
    ] {
        assert_eq!((errors(body, true), errors(body, false)), (count, 0), "{body}");
    }
}

#[cfg(feature = "pp")]
#[test]
fn externs_without_a_body() {
    use super::rule_undeclared;
    use crate::pp::{build, Source};

    for (head, more, count) in [
        ("extern uint32 ticks();", "", 1),
        ("extern uint32 ticks() noexcept;", "", 1),
        ("[[nodiscard]] extern uint32 ticks();", "", 1),
        ("[[deprecated(\"use dll(x)\")]] extern uint32 ticks();", "", 1),
        ("extern uint32 ticks() noexcept;", "uint32 ticks() noexcept { return 1; }", 0),
        ("[[dll(\"a.dll\", \"b\")]] extern uint32 ticks();", "", 0),
        ("[[other]] extern uint32 ticks();", "", 0),
    ] {
        let text = format!("{head}\nvoid f() {{ ticks(); }}\n{more}\nvoid main() {{ }}");
        let source = Source { text: Some(&text), ..Source::default() };
        let (unit, state) = build(&source, false, &[]).expect("readable");
        let found = rule_undeclared(&unit, &state).expect("closed literals");
        assert_eq!(found.iter().filter(|one| one.message.contains("never defined")).count(), count, "{text}");
        assert!(found.iter().all(|one| !one.advisory), "{text}");
    }
}

#[cfg(feature = "pp")]
#[test]
fn defaults_of_constructors() {
    use super::rule_undeclared;
    use crate::pp::{build, Source};

    let class = "struct W { int32 v; W(int32 a = nope()) { } };";
    for (more, count) in [
        ("void g() { W w; }", 1),
        ("void g() { W w{}; }", 1),
        ("struct Q { int32 k; W w; };", 1),
        ("void g() { W w(1); W x{1}; }", 0),
        ("struct Q { W* w; W f(); static W k; };", 0),
        ("int32 g_x; W f();", 0),
        ("struct Q { W w; Q() : w(1) { } };", 0),
        ("template<typename T> struct Q { W w; };", 0),
    ] {
        let text = format!("{class} {more} void main() {{ }}");
        let source = Source { text: Some(&text), ..Source::default() };
        let (unit, state) = build(&source, false, &[]).expect("readable");
        assert_eq!(rule_undeclared(&unit, &state).expect("closed literals").len(), count, "{text}");
    }
}

#[test]
fn unfinished_match() {
    for text in ["void f(int32 a) { match (a", "void f(int32 a) { match (", "void f() { match (1 { 1 => 2 }; }"] {
        let unit = Unit::new(text, "x.em").unwrap();
        rule_undeclared(&unit, &State::default()).unwrap();
    }
}

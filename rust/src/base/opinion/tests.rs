use super::*;
use crate::base::Unit;

fn of(text: &str) -> Opinion {
    read(&Unit::new(text, "x.em").unwrap()).unwrap()
}

#[test]
fn names() {
    let text =
        "int32 g(int32 a, int32 b = 1); int32 g(int32 a = 2, int32 b); int32 f(int32 (*h)()) { { int32 x = 1; } \
                static int32 s = 1; const int32 k = 1; return g(1) + h() + x + s + k + std::abs(1); }";
    let known = of(text);
    let at = |name: &str| known.at(text.rfind(name).unwrap());
    assert_eq!(*at("g("), Meaning::Functions(vec![(0, Some(2))]));
    assert_eq!(*at("h()"), Meaning::Local(text.find("h)").unwrap()));
    assert_eq!(*at("x +"), Meaning::Nothing);
    assert_eq!((at("s +"), at("k +")), (&Meaning::Other, &Meaning::Other));
    assert_eq!(*at("std::abs"), Meaning::Library);
}

#[test]
fn results() {
    for (text, gives) in [
        ("int32 f() { }", true),
        ("using V = void; V f() { }", false),
        ("void const f() { }", false),
        ("struct S { using R = void; R f() { } };", false),
        ("template<typename T> T f() { } void g() { f<int32>(); }", false),
        ("template<typename T> std::vector<T> f() { } void g() { f<int32>(); }", true),
        ("std::enable_if_t<true> f() { }", false),
        ("struct S { }; S f() { }", true),
        ("(int32, bool) f() { }", true),
        ("decltype(auto) f() { }", false),
    ] {
        assert_eq!(of(text).gives_a_value(text.find("f()").unwrap()), gives, "{text}");
    }
}

#[test]
fn blocks() {
    let text = "void f(int32 a) { int32 b = 1; { int32 c = 2; } int32 d = p->\n e; }";
    let unit = Unit::new(text, "x.em").unwrap();
    let at = |name: &str| text.find(name).unwrap();
    assert!(are_in_one_block(&unit, at("a)"), at("b =")));
    assert!(!are_in_one_block(&unit, at("b ="), at("c =")));
    assert!(!are_in_one_block(&unit, at("b ="), at("e;")));
}

#[test]
fn templates_nobody_calls() {
    for (text, is_compiled) in [
        ("template<typename T> int32 f(T a) { return 1; }", false),
        ("template<typename T> int32 f(T a) { return 1; } int32 g() { return f(1); }", true),
        ("template<typename T> int32 f(T a); int32 g() { return f(1); } template<typename T> int32 f(T a) { return 1; }", true),
        ("template<typename T> requires requires(T b) { b.x; } int32 f(T a) { return 1; }", false),
        ("template<typename T> concept C = true; int32 f(C auto a) { return 1; }", false),
        ("int32 f(int32 a) { return 1; }", true),
    ] {
        assert_eq!(of(text).is_compiled(text.rfind("return 1").unwrap()), is_compiled, "{text}");
    }
}

#[cfg(feature = "names")]
#[test]
fn unused_specialization_does_not_wait_for_demand() {
    let make = "template<class T> void make(T x) { Box<T> b; }";
    let class = "template<> struct Box<int32> { int32 value = 1; };";
    let check = |first: &str, second: &str| {
        let text =
            format!("template<class T> struct Box {{ }}; {first} {second} int64 main() {{ make(1); return 0; }}");
        let unit = Unit::new(&text, "x.em").unwrap();
        let state = crate::base::State::default();
        let checked = crate::flow::dead_code(&unit, &state).looks_up_names(text.find("value").unwrap());
        (unit, checked)
    };
    assert!(check(class, make).1);
    let (unit, checked) = check(make, class);
    assert!(!checked);
    let mut asked = true;
    unit.cached(|| {
        asked = false;
        Demand::default()
    });
    assert!(!asked);
}

#[test]
fn needless_values() {
    for (text, count) in [
        ("void f() { return time_ms; }", 1),
        ("void f() { return {}; }", 1),
        ("delegate void d_t(); void f(d_t d) { return d; }", 1),
        ("void f() { return key_down; }", 0),
        ("int32 g() { return 1; } void f() { return g; }", 0),
        ("void g() { } void f() { return g(); }", 0),
        ("void f() { auto h = [] { return time_ms; }; }", 0),
    ] {
        let (at, function) = (text.rfind("return").unwrap(), text.rfind("f(").unwrap());
        assert_eq!(usize::from(of(text).returns_too_much(at, function)), count, "{text}");
    }
}

#[test]
fn bare_returns_belong_to_their_function() {
    let text = "int32 f(int32 a) { static struct { void g() { return; } } p; auto h = [] { return; }; if (a) return; \
                match (a) { 1 => { return; }, _ => { } }; }";
    let known = of(text);
    let returns: Vec<usize> = text.match_indices("return;").map(|(at, _)| at).collect();
    let function = text.find("f(").unwrap();
    assert_eq!(
        returns.iter().map(|&at| known.returns_from(at, function)).collect::<Vec<_>>(),
        [false, false, true, true]
    );
}

#[test]
fn calls_of_functions_with_several_results() {
    for (text, takes) in [
        ("(int32, bool) f(int32 a); void g() { f(1, 2); }", true),
        ("(int32, bool) f(int32 a); (int32, bool) f(int32 b) { } void g() { f(1, 2); }", true),
        ("(int32, bool) f(int32 a); int32 f(bool a, bool b, bool c); void g() { f(1, 2); }", false),
        ("std::pair<int32, bool> f(int32 a); void g() { f(1, 2); }", false),
        ("struct S { (int32, bool) f(int32 a); }; void g(const S& s) { s.f(1, 2); }", true),
        ("struct S { (int32, bool) f(int32 a); int32 f(bool a, bool b, bool c); }; void g(S s) { s.f(1, 2); }", false),
        ("(int32, bool) f(auto a) { } void g() { f(1, 2); }", false),
    ] {
        assert_eq!(of(text).takes_anything(text.rfind("f(").unwrap()), takes, "{text}");
    }
}

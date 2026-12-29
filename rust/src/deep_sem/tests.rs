use crate::base::{Finding, Unit};

use super::engine::Semantics;
use super::index::Model;
use super::log::Log;
use super::{deep_analyze, DeepInput, DeepReport};

fn analyze_with(source: &str, existing: &[Finding]) -> (Vec<String>, DeepReport) {
    let unit = Unit::new(source, "t.em").expect("lexes");
    let input = DeepInput {
        api: &|name| name == "print",
        api_present: true,
        known: &|name| name == "elsewhere",
        bundle_errors: false,
        existing,
    };
    let (found, report) = deep_analyze(&unit, &input);
    (found.iter().map(|f| format!("{}:{}: {}", f.line, f.rule, f.message)).collect(), report)
}

fn analyze(source: &str) -> (Vec<String>, DeepReport) {
    analyze_with(source, &[])
}

#[test]
fn members_assignments_and_returns() {
    let (found, _) = analyze(
        "struct P { int32 x; };\nauto pick(int32 a) { if (a > 1) { return 1; } return 2.5; }\nint32 main() {\n\
         P p;\nauto a = p.x;\na.y;\nstd::string s = p;\nconst int32 k = 1;\nk = 2;\nreturn missing;\n}\n",
    );
    assert_eq!(
        found,
        [
            "2:inference: inconsistent auto return types for `pick`: float64, int32",
            "6:inference: no member `y` on type `int32`",
            "10:inference: undeclared identifier `missing` in return expression",
        ]
    );
}

#[test]
fn templates_and_overloads() {
    let (found, report) = analyze(
        "struct S { int32 v; };\ntemplate <typename T> int32 id(T a) { return a.id; }\n\
         int32 f(int32 a) { return a; }\nint32 f(S a) { return 1; }\nint32 main() {\nS s;\nid(s);\nf(\"x\");\nreturn 0;\n}\n",
    );
    assert_eq!(found, ["7:template: in `id<S>`: no member `id` on type `S`"]);
    assert_eq!((report.instantiated, report.resolved), (1, 1));
}

#[test]
fn only_live_calls_instantiate_bodies() {
    let program = |call: &str| {
        format!(
            "template<typename T> auto lookup(T x) {{ return x.value; }}\n\
             int32 main() {{\nif constexpr (false) {{ if constexpr (true) {{ lookup(1); lookup(2.0); }} }}\n\
             {call}\nreturn 0;\n}}"
        )
    };
    let (found, report) = analyze(&program(""));
    assert!(found.is_empty());
    assert_eq!(report.instantiated, 0);
    let (found, report) = analyze(&program("lookup<int32>(3);\nlookup(4);"));
    assert_eq!(found, ["4:template: in `lookup<int32>`: no member `value` on type `int32`"]);
    assert_eq!(report.instantiated, 1);
}

#[test]
fn discarded_arm_keeps_only_scalar_members() {
    let (found, _) =
        analyze("int32 main() {\nif constexpr (false) {\nauto k = 1;\nk.foo;\nk = \"s\";\n}\nreturn 0;\n}\n");
    assert_eq!(found, ["4:inference: no member `foo` on type `int32`"]);
}

#[test]
fn blanks_around_a_dot_change_nothing() {
    for text in [
        "struct S { int32 f; };\nS* make() { return nullptr; }\nvoid g() { int32 z = make().f; }\n",
        "struct S { int32 f; };\nvoid g() { std::vector<S> x; int32 z = x[0]->f; }\n",
        "struct S { int32 v; };\nint32 f(int32 x) { return x; }\nvoid g(S s) { if constexpr (false) { s.v.a(); } }\n",
    ] {
        let spaced = text.replace('.', "\n.\n").replace("->", "\n->\n");
        assert_eq!((analyze(text).0, analyze(&spaced).0), (vec![], vec![]), "{text}");
    }
}

#[test]
fn a_local_of_any_type_hides_a_global() {
    for declared in [
        "T<int32, int32>::E copy;",
        "const T<int32, int32>::E& copy = t.e;",
        "T<int32, int32> :: E copy{1};",
        "typename T<int32, int32>::E copy;",
        "T<int32, int32>::E first, copy;",
        "T<int32, int32>::E copy(t.e);",
        "alignas(16) M copy;",
        "using n::P; P copy;",
    ] {
        let source = format!(
            "float64 copy = 1.0;\ntemplate<typename K, typename V> struct T {{ struct E {{ int32 v; }}; E e; }};\n\
             struct M {{ int32 v; }}; namespace n {{ struct P {{ int32 v; }}; }}\n\
             void f(T<int32, int32>& t) {{ {declared} copy.v; }}\n\
             template<typename Q> void g(Q t) {{ {declared} copy.v; }}\nvoid h() {{ g(1); }}\n"
        );
        assert!(analyze(&source).0.is_empty(), "{declared} {:?}", analyze(&source).0);
    }
    assert_eq!(analyze("float64 copy = 1.0;\nvoid f() { copy.v; }\n").0.len(), 1);
}

#[test]
fn an_existing_finding_wins() {
    let source = "int32 main() {\nint32 a = 1;\na.y;\nreturn 0;\n}\n";
    assert_eq!(analyze(source).0, ["3:inference: no member `y` on type `int32`"]);
    let known = Finding::new("member", "t.em", 3, "no field `y` on type `int32`");
    assert!(analyze_with(source, &[known]).0.is_empty());
}

#[test]
fn the_statement_limit_counts_characters() {
    let source = |size: usize| {
        let text = "é".repeat(size - "auto x = g(\"\")".len());
        format!("int32 g(const char* a) {{ return 1; }} int32 main() {{ auto x = g(\"{text}\"); x.y; return 0; }}")
    };
    assert_eq!(analyze(&source(8192)).0.len(), 1);
    let (found, report) = analyze(&source(8193));
    assert!(found.is_empty());
    assert_eq!(report.reasons, ["statement budget"]);
}

#[test]
fn a_wide_literal_does_not_hide_later_declarators() {
    let text = "漢".repeat(6000);
    let (found, _) = analyze(&format!("int32 main() {{ std::string a = \"{text}\", b = a; return nope; }}"));
    assert_eq!(found, ["1:inference: undeclared identifier `nope` in return expression"]);
}

#[test]
fn math_keeps_float32() {
    for (value, count) in [("std::sqrt(x)", 0), ("std::pow(x, 2.0f)", 0), ("std::pow(x, 2)", 1), ("std::sqrt(2)", 1)] {
        let source = format!("auto len(float32 x) {{ if (x == 0.0f) {{ return 0.0f; }} return {value}; }}");
        assert_eq!(analyze(&source).0.len(), count, "{value}");
    }
}

#[test]
fn only_numbers_in_a_handler_are_checked_for_const() {
    for (body, count) in [
        ("try { } catch (const int32& e) { e = 1; }", 1),
        ("try { } catch (const std::string& e) { e = e; }", 0),
        ("try { } catch (const int32& e) { } const int32 e = 1; { alignas(16) int32 e = 2; e = 3; }", 0),
    ] {
        assert_eq!(analyze(&format!("int32 main() {{ {body} return 0; }}")).0.len(), count, "{body}");
    }
}

#[test]
fn the_step_counter_stops_the_walk_at_the_same_statement() {
    let source =
        |count: usize| format!("int32 main() {{ int32 k = 1;\n{}k.b; return 0; }}\n", "k = 2;\n".repeat(count));
    assert_eq!(analyze(&source(66_665)).0.len(), 1);
    let (found, report) = analyze(&source(66_666));
    assert!(found.is_empty());
    assert_eq!(report.unresolved, 1);
}

#[test]
fn only_twelve_reasons_are_listed() {
    let lines = [
        "auto a = [](int32 q) { return q; };",
        "for (auto i : v) { }",
        "int32 b[3];",
        "int32 f(int32);",
        "auto c = f;",
        "auto* d = 1;",
        "decltype(k) e;",
        "auto g = f(1).__x;",
        "using std::sort;",
        "k = (T{1}) + f(u);",
        "static_assert(k > 1);",
        "int32* p = k; p = k + 0;",
        "auto h = f<int32>(1);",
        "auto w = [&]() { return 1; }(); ",
    ];
    let body: String = lines.iter().map(|line| format!("{{ int32 k = 1; {line} }}\n")).collect();
    let (_, report) = analyze(&format!("int32 f(int32 a) {{ return a; }}\nint32 main() {{\n{body}return 0;\n}}\n"));
    assert_eq!(report.reasons.len(), 12);
    assert!(report.unresolved > 12);
}

#[test]
fn a_reached_limit_is_named() {
    let limits = |change: fn(&mut Semantics)| {
        let source = "template <typename T> T id(T a) { return a; }\nint32 main() { id(1); id(2.0); return 0; }\n";
        let unit = Unit::new(source, "t.em").expect("lexes");
        let input =
            DeepInput { api: &|_| false, api_present: true, known: &|_| false, bundle_errors: false, existing: &[] };
        let mut log = Log::new(&unit);
        let model = Model::build(&unit, &input, &mut log);
        let mut analysis = Semantics::new(&model, log);
        change(&mut analysis);
        analysis.run();
        analysis.log.report.limits
    };
    assert!(limits(|_| ()).is_empty());
    assert_eq!(limits(|analysis| analysis.work = 1), ["step limit"]);
    assert_eq!(limits(|analysis| analysis.body_budget = 10), ["body limit"]);
    assert_eq!(limits(|analysis| analysis.instantiations = 1), ["instantiation limit"]);
}

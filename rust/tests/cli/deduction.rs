use super::*;

const PAIR: &str = "template<class V> V choose_one(V a, V b) { return a; }";

#[test]
fn nested_local_callable() {
    let cli = Cli::new();
    for name in ["hour", "sum"] {
        let head = format!("{PAIR}\nvoid run(int64 n, float64 f) {{ auto {name} = []() {{ return 0.5; }};");
        cli.check_pair(
            &format!("{head}\nchoose_one(n, {name}()); }}"),
            &format!("{head}\nchoose_one(f, {name}()); }}"),
            "call-type",
            3,
        );
    }
}

#[test]
fn nested_method_or_namespace_function() {
    let cli = Cli::new();
    for owner in ["struct Timer", "namespace timers"] {
        let head = format!("{PAIR}\n{owner} {{ float64 hour() {{ return 1.5; }} void run(int64 n, float64 f) {{");
        cli.check_pair(
            &format!("{head}\nchoose_one(n, hour()); }} }};"),
            &format!("{head}\nchoose_one(f, hour()); }} }};"),
            "call-type",
            3,
        );
    }
}

#[test]
fn nested_function_with_an_uncertain_result() {
    let cli = Cli::new();
    for owner in ["struct Ledger", "namespace totals"] {
        let head = format!("{PAIR}\n{owner} {{ float64 sum() {{ return 1.5; }} void run(int64 n, float64 f) {{");
        for args in ["n, sum()", "sum(), n", "f, sum()", "sum(), f"] {
            cli.accepted(&[&format!("{head}\nchoose_one({args}); }} }};")]);
        }
    }
}

#[test]
fn nested_call_hiding_an_outer_function() {
    let cli = Cli::new();
    let head = format!("{PAIR}\nint64 hour() {{ return 1; }}");
    cli.accepted(&[
        &format!("{head}\nvoid run(int64 n) {{ auto hour = []() {{ return 1.5; }}; choose_one(n, hour()); }}"),
        &format!("{head}\nstruct Timer {{ float64 hour() {{ return 1.5; }} void run(int64 n) {{ choose_one(n, hour()); }} }};"),
        &format!("{head}\nnamespace timers {{ float64 hour() {{ return 1.5; }} void run(int64 n) {{ choose_one(n, hour()); }} }}"),
    ]);
}

#[test]
fn nested_free_call_with_a_distinct_signature() {
    let cli = Cli::new();
    let head = format!("{PAIR}\nfloat64 hour(const std::vector<int64>& items) {{ return 1.5; }}\nvoid run(const std::vector<int64>& v, int64 n, float64 f) {{");
    for call in ["choose_one(n, hour(v))", "choose_one(hour(v), n)"] {
        cli.check_pair(&format!("{head}\n{call}; }}"), &format!("{head}\nchoose_one(f, hour(v)); }}"), "call-type", 4);
    }
}

#[test]
fn nested_free_call_with_an_associated_signature() {
    let cli = Cli::new();
    let head = format!("{PAIR}\nfloat64 sum(const std::vector<int64>& items) {{ return 1.5; }}\nvoid run(const std::vector<int64>& v, int64 n, float64 f) {{");
    cli.check_pair(
        &format!("{head}\nchoose_one(f, sum(v)); }}"),
        &format!("{head}\nchoose_one(n, sum(v)); }}"),
        "call-type",
        4,
    );
}

#[test]
fn competing_and_explicit_nested_calls() {
    let cli = Cli::new();
    let body = "void run(int64 n) { auto sum = []() { return 0.5; }; choose_one(n, sum()); }";
    cli.accepted(&[
        &format!("{PAIR}\nvoid choose_one(int64 n, float64 f) {{ }}\n{body}"),
        &format!("{PAIR}\nvoid run(int64 n) {{ auto sum = []() {{ return 0.5; }}; choose_one<float64>(n, sum()); }}"),
        &format!("{PAIR}\ntemplate<class T> void run(int64 n) {{ auto sum = []() {{ return 0.5; }}; choose_one(n, sum()); }}"),
        &format!("{PAIR}\nvoid run(int64 n) {{ if constexpr (false) {{ auto sum = []() {{ return 0.5; }}; choose_one(n, sum()); }} }}"),
        &format!("{PAIR}\ntemplate<class T> T sum(const std::vector<T>& v) {{ return v[0]; }}\nvoid run(int64 n, const std::vector<float64>& v) {{ choose_one(n, sum(v)); }}"),
    ]);
}

#[test]
fn deduction_from_a_setter_local() {
    let cli = Cli::new();
    for ty in ["int64", "std::string"] {
        let head = format!(
            "template<class T> void accept_one(T item) {{ }}\nstruct Counter {{ {ty} current;
             property {ty} count {{ get {{ return current; }} set {{ {ty} copy = value; current = copy;"
        );
        let broken = format!("{head}\naccept_one(copy); }} }} }};");
        cli.check_pair(&broken, &format!("{head}\naccept_one(current); }} }} }};"), "call-type", 4);
        cli.accepted(&[
            &format!("{head}\naccept_one<{ty}>(copy); }} }} }};"),
            &format!("void accept_one({ty} item) {{ }}\n{broken}"),
            &broken.replace("copy = value", "copy = current"),
        ]);
    }
}

#[test]
fn deduction_inside_an_algorithm_comparison() {
    let cli = Cli::new();
    let head = "template<class T> T score_of(T item) { return item; }\nvoid order(std::vector<int32>& v) {\nstd::sort(v.begin(), v.end(), [](auto x, auto y) {";
    for (broken, repaired) in [
        ("score_of(x) < score_of(y)", "score_of<int32>(x) < score_of<int32>(y)"),
        ("std::max(x + 1, y + 1) == x", "std::max(x + 1, 1) == x"),
    ] {
        cli.check_pair(
            &format!("{head}\nreturn {broken}; }}); }}"),
            &format!("{head}\nreturn {repaired}; }}); }}"),
            "call-type",
            4,
        );
    }
}

#[test]
fn callbacks_with_other_deduction_sources() {
    let cli = Cli::new();
    let head = "template<class T> T score_of(T x) { return x; }";
    let use_it = "void rank_items(std::vector<int32>& items) {
        std::sort(items.begin(), items.end(), [](auto a, auto b) { return score_of(a) < score_of(b); }); }";
    cli.accepted(&[
        &format!("{head}\nint32 score_of(int32 x) {{ return x; }}\n{use_it}"),
        &format!("{head}\n{}", use_it.replace("auto", "int32")),
        &format!("{head}\n{}", use_it.replace("score_of(a)", "score_of((int32)a)")),
        &format!("{head}\n{}", use_it.replace("std::sort", "if constexpr (false) std::sort")),
        &format!("template<class T = int32> T score_of(T x) {{ return x; }}\n{use_it}"),
        &format!("template<class T> T score_of(T x) requires std::is_integral_v<T> {{ return x; }}\n{use_it}"),
    ]);
}

#[test]
fn setter_local_with_an_enumerator_name_is_not_a_proven_deduction_failure() {
    let cli = Cli::new();
    let source = "template<class T> void accept_one(T item) { }
        struct Counter { int64 current;
            property int64 count { get { return current; }
                set { int64 v = value; current = v; accept_one(v); }
            }
        };";
    for mode in MODES {
        cli.lint(&[mode, &["--rules", "call-type"]].concat(), source, Expect::default());
    }
}

#[test]
fn explicit_call_beside_failed_deduction() {
    let cli = Cli::new();
    let head = "template<class T> T pick(T a, T b) { return sizeof(1 + missing(7)); }
        float64 sum(const std::vector<int64>& v) { return 0.5; }";
    let failed = "void run(const std::vector<int64>& v, float64 f) { pick(f, sum(v)); }";
    let explicit = "void main() { pick<float64>(1.0, 2.0); }";
    for mode in MODES {
        for flags in [["--rules", "undeclared"], ["--skip", "call-type"]] {
            let args = [mode, &flags].concat();
            for body in [format!("{failed}\n{explicit}"), format!("{explicit}\n{failed}"), explicit.to_string()] {
                let report = cli.lint(&args, &format!("{head}\n{body}"), error("undeclared"));
                assert_eq!(report["findings"][0]["line"], 1);
                assert_eq!(report["findings"][0]["message"], "`missing` is not declared");
            }
            for body in [
                "",
                "return; pick<float64>(1.0, 2.0);",
                "if constexpr (false) { pick<float64>(1.0, 2.0); }",
                "int64 n = sizeof(pick<float64>(1.0, 2.0));",
                "pick<float64>(1.0, \"bad\");",
            ] {
                let source = format!("{head}\n{failed}\nvoid main() {{ {body} }}");
                cli.lint(&args, &source, Expect::default());
            }
        }
    }
}

#[test]
fn setter_deduction_does_not_suggest_a_typed_copy() {
    let cli = Cli::new();
    for (copy, arg) in [("", "value"), ("auto item = value;", "item")] {
        let source = format!(
            "template<class T> void accept_one(T item) {{ }}
             struct Counter {{ int64 current; property int64 count {{ get {{ return current; }}
             set {{ {copy} current = {arg}; accept_one({arg}); }} }} }};"
        );
        for mode in MODES {
            let report = cli.lint(mode, &source, error("call-type"));
            let message = report["findings"][0]["message"].as_str().unwrap();
            assert!(message.contains("a template finds no type") && !message.contains(';'), "{message}");
        }
    }
}

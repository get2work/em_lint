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

#[test]
fn sizeof_checks_deduction_without_instantiating() {
    let cli = Cli::new();
    let call = "std::max(1.25f, 4.5)";
    let source = format!("void inspect() {{\n    int64 bytes = sizeof({call});\n}}");
    cli.check_pair(&source, &source.replace("4.5", "4.5f"), "call-type", 2);
    cli.accepted(&[
        &source.replace("max(", "max<float64>("),
        &source.replace(call, &format!("1 + {call}")),
        &format!("template<class U> {source}"),
        &format!("void inspect() {{ if constexpr (false) {{ int64 n = sizeof({call}); }} }}"),
        "template<class T> int64 measure(T item) { return item.absent; } void inspect() { int64 n = sizeof(measure(7)); }",
    ]);
    for mode in MODES {
        assert!(cli.diagnostics(mode, &source, 0).is_empty());
        cli.write("main.em", &entry(&source));
        let only = [mode, &["--rules", "call-type", "--bundle"]].concat();
        let report = cli.main_file(&only, error("call-type"));
        assert_eq!(report["findings"][0]["message"], "no overload of `std::max` takes arguments of these types");
        cli.main_file(&[mode, &["--skip", "call-type", "--bundle"]].concat(), Expect::default());
    }
}

#[test]
fn text_accessor_requires_a_receiver_value() {
    let cli = Cli::new();
    for ty in ["text_editor_t", "text_input_t", "inline_text_input_t"] {
        let head = format!("void update({ty} field) {{");
        for bad in ["nullptr", "\"label\"", "&field"] {
            for call in ["get(field)", "set(field, \"new\")"] {
                cli.check_pair(
                    &format!("{head}\n{}; }}", call.replace("field", bad)),
                    &format!("{head}\n{call}; }}"),
                    "call-type",
                    2,
                );
            }
        }
    }
}

#[test]
fn template_arity_through_argument_lookup() {
    let cli = Cli::new();
    let head = "void walk(std::string label, std::vector<std::string> names) {";
    for (bad, good) in [
        ("size(label, 2)", "size(label)"),
        ("begin(label, 2)", "begin(label)"),
        ("distance(names.begin())", "distance(names.begin(), names.end())"),
        ("copy(names.begin(), names.end())", "copy(names.begin(), names.end(), names.begin())"),
        ("exchange(label)", "exchange(label, label)"),
    ] {
        cli.check_pair(&format!("{head}\n{bad}; }}"), &format!("{head}\n{good}; }}"), "api-arity", 2);
    }
}

#[test]
fn library_deduction_needs_an_uncontested_call() {
    let cli = Cli::new();
    for (call, name, rule) in [("get(nullptr)", "get", "call-type"), ("copy(items)", "copy", "api-arity")] {
        let body = format!("void visit(std::vector<int32> items) {{\n{call}; }}");
        for mode in MODES {
            for opt in [["--rules", rule], ["--allow", name]] {
                let report = cli.lint(&[mode, &opt].concat(), &body, error(rule));
                assert_eq!(report["findings"][0]["line"], 2);
            }
            cli.lint(&[mode, &["--skip", rule]].concat(), &body, Expect::default());
            assert!(!cli.diagnostics(mode, &body, 0).iter().any(|d| d["severity"] == "error"));
        }
        cli.accepted(&[
            &format!("template<class Arg> void {name}(Arg arg) {{ }}\n{body}"),
            &format!("template<class T> {body}"),
            &body.replace(call, &format!("if constexpr (false) {call}")),
            &body.replace(call, &format!("return; {call}")),
            &body.replace(call, &format!("auto {name} = [](auto x) {{ }}; {call}")),
        ]);
    }
}

#[test]
fn independent_algorithm_input_from_a_delegate() {
    let cli = Cli::new();
    let head = "delegate std::string Label(int64 id);
        void lookup(Label describe, std::vector<std::string>& names) {";
    let body = "auto pos = std::find(names.begin(), names.end(), describe(7)); }";
    let broken = format!("{head}\n{body}");
    cli.check_pair(
        &broken,
        &format!("{head} std::string key = describe(7);\n{}", body.replace("describe(7)", "key")),
        "call-type",
        3,
    );
    cli.accepted(&[
        &broken.replace("void lookup", "template<class U> void lookup"),
        &broken.replace("describe(7)", "std::string(\"key\")"),
    ]);
}

#[test]
fn shared_text_beside_template_demand() {
    let cli = Cli::new();
    let body = "template<class T> int32 take(T x) { return sizeof(1 + missing(7)); }";
    let default = "int32 amount = 1; template<class T> void take(T x, int32 n = amount[0]) {}";
    let label = "struct Label { Label(const std::string& s) {} };";
    for (head, make) in [
        ("", "std::make_shared<std::string>(\"x\")"),
        (label, "std::make_shared<Label>(\"x\")"),
        (&format!("{label} const char title[] = \"x\";"), "std::make_shared<Label>(title)"),
    ] {
        for (template, rule, message) in
            [(body, "undeclared", "`missing` is not declared"), (default, "operand", "`int32` has no `[]`")]
        {
            let source = format!("{head}\n{template}\nvoid main() {{ take({make}); }}");
            for mode in MODES {
                for flags in [["--rules", rule], ["--skip", "call-type"]] {
                    let report = cli.lint(&[mode, &flags].concat(), &source, error(rule));
                    assert_eq!(report["findings"][0]["line"], 2);
                    assert_eq!(report["findings"][0]["message"], message);
                }
                let report = cli.lint(&[mode, &["--rules", "call-type"]].concat(), &source, error("call-type"));
                assert_eq!(report["findings"][0]["line"], 3);
                let both = cli.diagnostics(mode, &source, 1);
                assert_eq!(both.len(), 2, "{both:?}");
                assert_eq!(both[0]["rule"], rule);
                assert_eq!(both[1]["rule"], "call-type");
            }
        }
    }
}

#[test]
fn shared_text_does_not_select_a_template() {
    let cli = Cli::new();
    let head = "int32 amount = 1;
        template<class T> int32 take(T x, int32 n = amount[0]) { return sizeof(1 + missing(7)); }";
    let call = "take(std::make_shared<std::string>(\"x\"))";
    let source = format!("{head}\nvoid main() {{ {call}; }}");
    for mode in MODES {
        let flags = [mode, &["--rules", "undeclared,operand"]].concat();
        for quiet in [
            source.replace("T x", "T* x"),
            source.replace(") { return", ") requires std::is_integral_v<T> { return"),
            source.replace("T x", "T x, int32 required"),
            source.replace("void main", "void take(std::shared_ptr<std::string> x) {} void main"),
            source.replace(call, &format!("sizeof({call})")),
            source.replace(call, &format!("if constexpr (false) {{ {call}; }}")),
            source.replace(call, &format!("return; {call}")),
            source.replace(call, "take(std::max(1.25f, 4.5))"),
        ] {
            cli.lint(&flags, &quiet, Expect::default());
        }
    }
}

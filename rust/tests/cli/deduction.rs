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

#[test]
fn getter_does_not_accept_unrelated_values() {
    let cli = Cli::new();
    for ty in ["std::string", "std::vector<std::string>", "checkbox_t"] {
        let body = format!("void inspect({ty} item, text_input_t field) {{\nget(item); }}");
        cli.check_pair(&body, &body.replace("get(item)", "get(field)"), "call-type", 2);
        cli.accepted(&[
            &format!("void get({ty} x) {{ }}\n{body}"),
            &format!("template<class T> void get(T x) {{ }}\n{body}"),
            &body.replace("get(item)", "if constexpr (false) get(item)"),
        ]);
    }
}

#[test]
fn iterator_offset_through_argument_lookup() {
    let cli = Cli::new();
    let source = "void walk(std::vector<std::string> labels) {\nnext(labels.begin(), \"one\"); }";
    cli.check_pair(source, &source.replace("\"one\"", "1"), "call-type", 2);
    cli.accepted(&[
        &format!("template<class It> void next(It it, const char* s) {{ }}\n{source}"),
        &source.replace("next(", "return; next("),
        &source.replace("next(", "auto next = [](auto it, const char* s) { }; next("),
        &source.replace(", \"one\"", ""),
    ]);
}

#[test]
fn format_key_from_a_map_reference() {
    let cli = Cli::new();
    for item in ["uint64", "std::map<int64, std::vector<float64>>"] {
        let map = format!("std::map<std::string, {item}>");
        let body = format!("using Entries = {map};\nvoid show(const Entries& items) {{ for (const auto& [key, row] : items) {{\nprintln(std::format(\"{{}}\", key)); }} }}");
        cli.check_pair(&body, &body.replace("const Entries&", &format!("const {map}&")), "call-type", 3);
        cli.accepted(&[
            &body.replace("println", "std::string copy = key; println").replace(", key)", ", copy)"),
            &body.replace("void show", "template<class T> void show"),
            &body.replace("println", "if constexpr (false) println"),
        ]);
    }
}

#[test]
fn formatted_key_needs_a_reached_loop() {
    let cli = Cli::new();
    let head = "using Entries = std::map<std::string, uint64>;\nvoid show(const Entries& items, bool flag) {";
    let body = "for (const auto& [key, row] : items) { std::format(\"{}\", key); } }";
    let source = format!("{head} {body}");
    cli.check_pair(&source, &format!("{head} {{ return; }} {body}"), "call-type", 2);
    for stop in ["return;", "throw 1;", "if constexpr (true) return;", "if (flag) { return; } else { return; }"] {
        cli.accepted(&[&format!("{head} {stop} {body}")]);
    }
    let peer = format!("{head} static_assert(false); {body}\nvoid main() {{}}");
    for mode in MODES {
        let both = cli.diagnostics(mode, &peer, 1);
        assert_eq!(both.len(), 2, "{both:?}");
        assert!(both.iter().any(|d| d["rule"] == "call-type"));
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &peer, error("constant"));
    }
}

#[test]
fn format_field_of_a_qualified_result() {
    let cli = Cli::new();
    let body = "struct Point { float64 x = 0.0; }; namespace geo { (Point, Point) ends() { Point a; Point b; return (a, b); } }
        void draw() { auto (left, right) = geo::ends();
        std::format(\"{}\", left.x); }";
    cli.check_pair(
        body,
        &body.replace("std::format", "float64 n = left.x; std::format").replace(", left.x)", ", n)"),
        "call-type",
        3,
    );
    cli.accepted(&[&body.replace("void draw", "template<class T> void draw")]);
}

#[test]
fn sorted_parameters_through_calls_and_copies() {
    let cli = Cli::new();
    for (ty, params, body, repair) in [
        (
            "int32",
            "auto a, auto b",
            "return std::max(std::abs(a), std::abs(b)) == 1;",
            "return std::max(std::abs(a), 1) == 1;",
        ),
        (
            "std::string",
            "const auto& a, const auto& b",
            "return std::find(a.begin(), a.end(), 'x') == a.end();",
            "return a < b;",
        ),
        (
            "std::string",
            "auto a, auto b",
            "auto x = a; auto y = std::move(x); return y < b;",
            "std::string x = a; auto y = std::move(x); return y < b;",
        ),
    ] {
        let source = format!("void order(std::vector<{ty}>& items) {{ std::sort(items.begin(), items.end(), []({params}) {{\n{body} }}); }}");
        cli.check_pair(&source, &source.replace(body, repair), "call-type", 2);
        cli.accepted(&[
            &source.replace(params, &params.replace("auto", ty)),
            &source.replace("std::sort", "if constexpr (false) std::sort"),
            &format!("template<class T> {source}"),
        ]);
        let sort = format!("std::sort(items.begin(), items.end(), []({params}) {{ {body} }});");
        let head =
            format!("template<typename T> int32 number(T v) {{ return v; }}\nvoid order(std::vector<{ty}>& items) {{");
        for (peer, rule) in [("auto n = number(\"text\");", "template"), ("static_assert(false);", "inference")] {
            let rules = format!("call-type,{rule}");
            for (first, second) in [(sort.as_str(), peer), (peer, sort.as_str())] {
                let source = format!("{head} {first} {second} }}\nvoid main() {{}}");
                for mode in MODES {
                    let both = cli.diagnostics(&[mode, &["--rules", &rules]].concat(), &source, 1);
                    assert_eq!(both.len(), 2, "{source} {both:?}");
                    for name in ["call-type", rule] {
                        assert!(both.iter().any(|d| d["rule"] == name && d["line"] == 2 && d["severity"] == "error"));
                    }
                    let fixed = source.replace(body, repair);
                    cli.lint(&[mode, &["--rules", &rules]].concat(), &fixed, error(rule));
                    if rule == "template" {
                        let all = cli.diagnostics(mode, &source, 1);
                        let other = cli.diagnostics(&[mode, &["--skip", "call-type"]].concat(), &source, 1);
                        assert_eq!(other.len(), 2, "{other:?}");
                        assert!(other.iter().all(|d| all.contains(d)));
                        assert_eq!(other[1]["rule"], rule);
                        assert_eq!(other[1]["severity"], if mode.is_empty() { "warning" } else { "error" });
                    }
                }
            }
        }
    }
}

#[test]
fn sorted_local_comparison_needs_its_own_instance() {
    let cli = Cli::new();
    let head =
        "void order(std::vector<int32>& items) { auto compare = [](auto a, auto b) {\nreturn std::max(a, b) == a; };";
    let sort = "std::sort(items.begin(), items.end(), compare);";
    let direct = "bool ok = compare(1, 2);";
    let body = format!("{head}\n{sort} }}");
    cli.check_pair(&body, &format!("{head}\n{sort} {direct} }}"), "call-type", 3);
    cli.check_pair(
        &format!("{head}\nbool ok = compare(1.5, 2.5); {sort} }}"),
        &format!("{head}\n{direct} {sort} }}"),
        "call-type",
        3,
    );
    cli.accepted(&[
        &body.replace("max(", "max<int32>("),
        &body.replace("max(a, b)", "max(a, 1)"),
        &body.replace(sort, ""),
        &body.replace(sort, &format!("return; {sort}")),
    ]);
}

#[test]
fn formatted_key_beside_a_template_call() {
    let cli = Cli::new();
    let source = "using Labels = std::map<std::string, uint64>;
        template<class T> int32 store(T value) { return sizeof(1 + missing(7)); }
        void visit(const Labels& labels) { for (const auto& [key, value] : labels) {
        store(std::format(\"{}\", key)); } }";
    for mode in MODES {
        for flags in [["--rules", "undeclared"], ["--skip", "call-type"]] {
            let report = cli.lint(&[mode, &flags].concat(), source, error("undeclared"));
            assert_eq!(report["findings"][0]["line"], 2);
        }
    }
}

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

#[test]
fn competing_text_receivers() {
    let cli = Cli::new();
    let head = "void update(text_input_t field) { int64 handle = 2;";
    for arg in ["0", "handle", "{}"] {
        for (name, tail) in [("get", ""), ("set", ", \"label\"")] {
            let call = format!("{name}({arg}{tail})");
            let source = format!("{head}\n{call}; }}");
            for mode in MODES {
                let report = cli.lint(mode, &source, error("call-type"));
                let finding = &report["findings"][0];
                assert_eq!(finding["line"], 2);
                assert_eq!(
                    finding["message"],
                    format!("call to `{name}` is ambiguous: more than one overload fits equally well")
                );
            }
            cli.accepted(&[&format!("{head}\n{name}(field{tail}); }}")]);
        }
    }
    cli.accepted(&[
        "void read_label(text_editor_t field) { get(field); }",
        "void write_label(inline_text_input_t field) { set(field, \"new\"); }",
        "void update(frame_t parent) { int64 handle = 1; create_widget(handle, \"title\", 1, true); create_widget({}, \"title\", 1, true); }",
    ]);
}

#[test]
fn shared_factory_argument() {
    let cli = Cli::new();
    let head = "void build(layer_t layer, sidebar_section_t section) { std::vector<std::string> options;";
    for (name, args, handle, index) in [
        ("create_popup", "\"title\", vec2(1.0, 2.0), vec2(3.0, 4.0), layer", "layer", 4),
        ("create_multi_options", "section, \"title\", options, 1", "section", 1),
    ] {
        let call = format!("{name}({args})");
        cli.accepted(&[&format!("{head}\n{call}; }}")]);
        for bad in ["nullptr", "\"other\"", &format!("&{handle}")] {
            let source = format!("{head}\n{}; }}", call.replace(handle, bad));
            for mode in MODES {
                let report = cli.lint(mode, &source, error("call-type"));
                let finding = &report["findings"][0];
                assert_eq!(finding["line"], 2);
                let message = finding["message"].as_str().unwrap();
                assert!(message.starts_with(&format!("argument {index} of `{name}`")), "{message}");
                assert!(message.contains(if index == 1 { "sidebar_section_t" } else { "layer_t" }));
            }
        }
    }
}

#[test]
fn factory_as_a_value() {
    let cli = Cli::new();
    let call = "create_default_frame(\"box\", vec2(1.0, 2.0), vec2(2.0, 4.0), nullptr)";
    for target in ["frame_t local", "current"] {
        let source = format!("frame_t current; void build(layer_t layer) {{\n{target} = {call}; }}");
        cli.check_pair(&source, &source.replace("nullptr", "layer"), "call-type", 2);
    }
}

#[test]
fn library_handle_needs_a_direct_call() {
    let cli = Cli::new();
    let head = "void visit(std::vector<std::string> labels) {";
    for (name, args) in [("get", "0"), ("set", "{}, \"a\""), ("create_multi_dropdown", "nullptr, \"label\", labels, 1")]
    {
        let call = format!("{name}({args})");
        let source = format!("{head}\n{call}; }}");
        let user = format!("void {name}(int64 n) {{ }}");
        for mode in MODES {
            for opt in [["--allow", name], ["--rules", "call-type"]] {
                let report = cli.lint(&[mode, &opt].concat(), &source, error("call-type"));
                assert_eq!(report["findings"][0]["line"], 2);
            }
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
            assert!(!cli.diagnostics(mode, &source, 0).iter().any(|d| d["severity"] == "error"));
            for quiet in [
                format!("{source}\n{user}"),
                format!("template<class T> {source}"),
                format!("{head} return; {call}; }}"),
                format!("{head} if constexpr (false) {{ {call}; }} }}"),
                format!("{head} int64 bytes = sizeof({call}); }}"),
                format!("{head} bool ok = noexcept({call}); }}"),
                format!("{head} {name}<int64>({args}); }}"),
            ] {
                cli.lint(&[mode, &["--rules", "call-type"]].concat(), &quiet, Expect::default());
            }
        }
    }
    cli.accepted(&[
        "void get(int32 n) { } void run() { get(0); }",
        "namespace ui { void set(int32 item, const char* s) {} } using namespace ui; void run() { set(0, \"label\"); }",
        "void run() { int64 n = 1; get(text_input_t(n)); set(text_editor_t(n), \"label\"); }",
        "void run() { create_popup(\"ok\", vec2(1.0, 1.0), vec2(2.0, 3.0), {}); }",
        "void run() { int64 n = 1; create_popup(\"ok\", vec2(1.0, 1.0), vec2(2.0, 3.0), n); }",
        "void run() { auto get = [](int32 n) { }; get(0); }",
        "void set(int32** out, int32* p) { *out = p; } void run(int32* p) { set(&p, p); }",
        "namespace ui { struct List {}; void create_multi_options(int32* x, const char* s, List a, int32 n) {} } void run(ui::List items) { create_multi_options(nullptr, \"ok\", items, 1); }",
    ]);
}

#[test]
fn handle_beside_an_independent_call() {
    let cli = Cli::new();
    let first = "get(0);";
    let second = "create_draggable_frame(\"box\", vec2(1.0, 1.0), vec2(2.0, 2.0), nullptr);";
    for (left, right) in [(first, second), (second, first)] {
        let source = format!("void main() {{ {left} {right} static_assert(false); }}");
        for mode in MODES {
            let both = cli.diagnostics(&[mode, &["--rules", "call-type"]].concat(), &source, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            for name in ["get", "create_draggable_frame"] {
                assert!(both.iter().any(|d| d["message"].as_str().unwrap().contains(name) && d["line"] == 1));
            }
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("constant"));
        }
    }
}

#[test]
fn alias_range_arguments() {
    let cli = Cli::new();
    let head = "template<class T> int64 count_one(T item) { return 1; }";
    for (container, binding, init) in [
        ("std::map<std::string, int64>", "auto&", "int64 n = count_one(x)"),
        ("std::map<std::string, int64>", "const auto&", "auto n = std::make_pair(x, 3)"),
        ("std::map<std::string, int64>", "auto", "int64 n = count_one(y)"),
        ("std::vector<std::pair<std::string, int64>>", "const auto&", "auto n = std::make_pair(y, 3)"),
        ("std::vector<std::pair<std::string, int64>>", "const auto&", "std::string n = std::format(\"{}\", y)"),
    ] {
        let source = format!("{head}\nusing Rows = {container};\nvoid run() {{ Rows rows; for ({binding} [x, y] : rows) {{\n{init}; }} }}");
        cli.check_pair(&source, &source.replace("Rows rows", &format!("{container} rows")), "call-type", 4);
        cli.accepted(&[
            &source.replace("Rows rows", "auto rows = Rows{}"),
            &source.replace("for (", "return; for ("),
            &source.replace("void run", "template<class U> void run"),
            &source.replace(init, &format!("if constexpr (false) {{ {init}; }}")),
        ]);
    }
}

#[test]
fn alias_binding_needs_an_unopposed_enumerator() {
    let cli = Cli::new();
    let head = "typedef std::map<std::string, int64> Table; template<class T> int64 count_one(T item) { return 1; }";
    let body = "void run() { Table rows; for (const auto& [key, v] : rows) {\nint64 n = count_one(v); } }";
    let source = format!("{head}\n{body}");
    for mode in MODES {
        let report = cli.lint(mode, &source, error("call-type"));
        let finding = &report["findings"][0];
        assert_eq!(finding["line"], 3);
        assert!(finding["message"].as_str().unwrap().contains("vk::codes"));
        assert!(!cli.diagnostics(mode, &source, 0).iter().any(|d| d["severity"] == "error"));
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
    }
    cli.accepted(&[
        &source.replace("key, v", "key, number").replace("(v)", "(number)"),
        &source.replace("(v)", "(v + 1)"),
        &source.replace("(v)", "((v))"),
        &format!("enum class Key {{ v }}; {source}"),
        &source.replace("int64 n = count_one(v)", "int64 n = 0; n = count_one(v)"),
        &source.replace("int64 n = count_one(v)", "int64 n = count_one(v) + 1"),
        &source.replace("count_one(v)", "count_one<int64>(v)"),
        &source.replace("int64 n", "int64 copy = v; int64 n").replace("(v)", "(copy)"),
        &format!("int64 v = 1; {source}"),
        &format!("int64 count_one(int64 i) {{ return i; }} {source}"),
    ]);
}

#[test]
fn shared_factory_position() {
    let cli = Cli::new();
    let head = "void draw() { const char* title = \"title\"; vec2 pos; color tint;";
    let source = format!("{head}\ncreate_popup(title, pos, pos, get_default_layer()); }}");
    for bad in ["nullptr", "tint"] {
        cli.check_pair(&source.replace("title, pos", &format!("title, {bad}")), &source, "call-type", 2);
    }
    let source = "void draw() {\nframe_t f = create_default_frame(\"title\", vec2(1.0, 1.0), vec2(2.0, 2.0), get_default_layer()); }";
    for broken in [source.replace("\"title\"", "7"), source.replace("vec2(1.0, 1.0), vec2(2.0, 2.0)", "1.0, 2.0")] {
        cli.check_pair(&broken, source, "call-type", 2);
    }
}

#[test]
fn unsigned_argument_between_signed_overloads() {
    let cli = Cli::new();
    for call in ["data.push_value(n)", "data.set_key(\"count\", n)"] {
        let source = format!("void save(uint64 n) {{ json_value data;\n{call}; }}");
        cli.check_pair(&source, &source.replace("uint64", "int64"), "call-type", 2);
        cli.accepted(&[
            &source.replace("uint64", "int32"),
            &source.replace(call, &format!("if constexpr (false) {call}")),
            &source.replace(call, &format!("return; {call}")),
            &format!("template<class T> {source}"),
        ]);
    }
}

#[test]
fn constraint_on_a_sized_class() {
    let cli = Cli::new();
    let types = "struct Record { int64 id; };
        template<class T> concept Scalar = std::is_integral_v<T> || std::is_floating_point_v<T>;
        template<Scalar T> struct Bucket { T item; };";
    for ty in ["Record", "std::string"] {
        let bad = format!("{types}\nvoid inspect() {{ int64 bytes = sizeof(Bucket<{ty}>); }}");
        cli.check_pair(&bad, &bad.replace(&format!("Bucket<{ty}>"), "Bucket<int32>"), "declaration", 4);
    }
    cli.accepted(&[
        &format!("{types}\nvoid inspect() {{ int64 bytes = sizeof(Bucket<Record>*); }}"),
        &format!("{types}\ntemplate<class U> void inspect() {{ int64 bytes = sizeof(Bucket<U>); }}"),
        &format!("{types}\nvoid inspect() {{ if constexpr (false) {{ int64 bytes = sizeof(Bucket<Record>); }} }}"),
    ]);
}

#[test]
fn constraint_on_an_identity_specialization() {
    let cli = Cli::new();
    let types = "struct Mark { int64 id; };
        template<class T> concept Scalar = std::is_arithmetic_v<T>;
        template<class T> struct Code { static constexpr int32 n = 4; };
        template<Scalar U> struct Code<U> { static constexpr int32 n = 9; };";
    let bad = format!("{types}\nvoid inspect() {{ static_assert(Code<Mark>::n == 9); }}");
    cli.check_pair(&bad, &bad.replace("== 9", "== 4"), "constant", 5);
    cli.accepted(&[
        &bad.replace("Code<Mark>", "Code<int64>"),
        &bad.replace("void inspect", "template<> struct Code<Mark> { static constexpr int32 n = 9; }; void inspect"),
    ]);
}

#[test]
fn requires_free_call_on_a_function_parameter() {
    let cli = Cli::new();
    let head = "template<class T> int64 magnitude(T item) requires requires { std::abs(item); } { return 2; }";
    let bad = format!("{head}\nint64 main() {{ int64 n = 4; return magnitude(n); }}");
    cli.check_pair(&bad, &bad.replace("std::abs(item)", "item + item"), "call-type", 2);
    cli.accepted(&[
        head,
        &format!(
            "{head}\nint64 magnitude(int64 n) {{ return n; }}\nint64 main() {{ int64 n = 4; return magnitude(n); }}"
        ),
        &format!("{head}\nint64 main() {{ int64 n = 4; if constexpr (false) {{ return magnitude(n); }} return 0; }}"),
        &bad.replace("int64 n = 4;", "int64 n = 4; auto magnitude = [](int64 x) { return x; };"),
        &bad.replace("return magnitude(n)", "return sizeof(1 + magnitude(n))"),
        &bad.replace("return magnitude(n)", "{ return 0; } return magnitude(n)"),
        &bad.replace("return magnitude(n)", "if (n) { return 0; } else { return 1; } return magnitude(n)"),
    ]);
    for mode in MODES {
        for flags in [["--rules", "call-type"], ["--allow", "magnitude"]] {
            cli.lint(&[mode, &flags].concat(), &bad, error("call-type"));
        }
        let both = bad.replace("return magnitude", "int64 x = missing_total; return magnitude");
        for flags in [["--rules", "undeclared"], ["--skip", "call-type"]] {
            cli.lint(&[mode, &flags].concat(), &both, error("undeclared"));
        }
        cli.lint(&[mode, &["--allow", "missing_total"]].concat(), &both, error("call-type"));
    }
}

#[test]
fn requires_index_on_a_function_parameter() {
    let cli = Cli::new();
    let source = "template<class T> int64 first(const T& items) requires requires { items[0]; } { return 1; }
        int64 main() { std::vector<int64> values = {3}; return first(values); }";
    cli.check_pair(source, &source.replace("requires { items[0]", "requires(T v) { v[0]"), "call-type", 2);
}

#[test]
fn requires_call_in_a_query() {
    let cli = Cli::new();
    let head = "struct Item { int64 score() { return 1; } };
        template<class T> int64 weight(T v) requires requires { v.score(); } { return 1; }";
    for (body, rule) in [
        ("return sizeof(weight(item));", "call-type"),
        ("if constexpr (requires { weight(item); }) { return 1; } return 0;", "constant"),
    ] {
        let bad = format!("{head}\nint64 main() {{ Item item; {body} }}");
        cli.check_pair(&bad, &bad.replace("requires { v.score()", "requires(T x) { x.score()"), rule, 3);
        cli.accepted(&[
            &bad.replace("int64 main", "int64 weight(Item item) { return 3; } int64 main"),
            &bad.replace("int64 main", "template<class U> int64 unused"),
            &bad.replace("Item item;", "Item item; { return 0; }"),
            &bad.replace("Item item;", "Item item; if (true) { return 0; } else { return 1; }"),
            &bad.replace(body, &format!("if constexpr (false) {{ {body} }} return 0;")),
        ]);
    }
    cli.accepted(&[
        &format!("{head}\nint64 main() {{ Item item; return sizeof(1 + weight(item)); }}"),
        &format!("{head}\nint64 main() {{ Item item; return sizeof(weight(item) + 1); }}"),
        &format!("{head}\nint64 main() {{ Item item; return sizeof(weight(item, 1)); }}"),
    ]);
}

#[test]
fn constraint_with_an_unbound_method_receiver() {
    let cli = Cli::new();
    let source = "struct Reading { int64 sample() const { return 1; } };
        template<class T> concept Measured = requires(const T x) { other.sample(); };
        template<class T> requires Measured<T> int64 rate(T t) { return 2; }
        template<class T> int64 rate(T t) { return 1; }
        int64 main() { Reading r; return rate(r); }";
    cli.check_pair(source, &source.replace("other.sample", "x.sample"), "call-type", 5);
    cli.accepted(&[
        &source.replace("return rate(r);", "return 0;"),
        &source.replace("int64 main", "int64 rate(Reading x) { return 3; } int64 main"),
        &source.replace("template<class T> concept", "Reading other; template<class T> concept"),
        &source.replace("return rate(r);", "{ return 0; } return rate(r);"),
    ]);
}

#[test]
fn iterator_predicate_constraint() {
    let cli = Cli::new();
    let any = "void check(std::vector<std::string> names) {\nany_of(names.begin(), names.end()); }";
    let find = "std::vector<int32> entries;\nvoid check() { std::find_if(entries.begin(), entries.end()); }";
    cli.check_pair(
        any,
        &any.replace("names.begin(), names.end()", "names, [](std::string s) { return true; }"),
        "call-type",
        2,
    );
    cli.check_pair(find, &find.replace("entries.end()", "entries.end(), [](int32 n) { return true; }"), "call-type", 2);
    cli.accepted(&[
        &format!("template<class A, class B> bool any_of(A a, B b) {{ return false; }}\n{any}"),
        &any.replace("any_of(", "if constexpr (false) any_of("),
        &find.replace("std::find_if(", "if constexpr (false) std::find_if("),
        &any.replace("any_of(", "{ return; } any_of("),
        &find.replace("std::find_if(", "if (true) { return; } else { return; } std::find_if("),
    ]);
}

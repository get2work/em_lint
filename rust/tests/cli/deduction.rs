use super::*;

const PAIR: &str = "template<class V> V choose_one(V a, V b) { return a; }";

#[test]
fn hidden_type_without_parameters() {
    let cli = Cli::new();
    for (head, name) in [("", "vec2"), ("using namespace std;", "string"), ("struct Point {};", "Point")] {
        let source = format!("{head}\nvoid f(int64 {name}) {{ {name}<int32>* p = nullptr; }}");
        cli.rejected("stmt", &[(&source, 2, "expected a value before `>`")]);
    }
}

#[test]
fn hidden_type_in_a_comparison() {
    Cli::new().accepted(&[
        "void f(int64 vec2) { int64 b = 1; vec2 < 3 > b; }",
        "void f() { int64 color = 1; int64 b = 1; color < 3 > b; }",
        "struct Point {}; void f(int64 Point) { int64 b = 1; Point < 3 > b; }",
    ]);
}

#[test]
fn hidden_type_beside_a_method_template() {
    let cli = Cli::new();
    let head = "template<class T> struct List { T last; };
        struct S { template<class U> int64 List(U a) { return 1; } void f() {";
    for name in ["List", "::List"] {
        let body = format!("{head}\n{name}<int64> a; a.nope(); }} }};");
        cli.rejected("member", &[(&body, 3, "no method `nope` on type `List<int64>`")]);
        cli.accepted(&[&body.replace("a.nope()", "a.last = List<int64>(1)")]);
    }
    cli.rejected(
        "call-type",
        &[(
            &format!("{head}\nList<int64>(\"bad\"); }} }};"),
            3,
            "argument 1 (`a`) of `S::List` is a string literal, but `int64` is wanted",
        )],
    );
}

#[test]
fn hidden_type_with_library_and_alias_templates() {
    let cli = Cli::new();
    for (head, name) in [("using namespace std;", "vector"), ("template<class T> using Rows = std::vector<T>;", "Rows")]
    {
        let method = format!("struct S {{ template<class T> int64 {name}(T n) {{ return 1; }}");
        let body = format!("{head}\n{method} void f() {{ {name}<int64> a; a.nope(); }} }};");
        cli.rejected("member", &[(&body, 2, "no method `nope` on type `std::vector<int64>`")]);
        cli.accepted(&[
            &body.replace("a.nope()", &format!("a.push_back({name}<int64>(1))")),
            &format!("{head}\nvoid f(int64 {name}) {{ {name}<int64> a; a.push_back({name}); }}"),
        ]);
    }
    let head = "template<class T> struct List { T last; };";
    cli.accepted(&[
        &format!("{head} namespace n {{ template<class T> T List(T x) {{ return x; }} int64 f() {{ return List<int64>(1); }} }}"),
        &format!("{head} namespace n {{ template<class T> constexpr int64 List = 1; int64 f() {{ return List<int64>; }} }}"),
    ]);
}

#[test]
fn written_type_beside_a_library_namesake() {
    let cli = Cli::new();
    let head = "namespace std { struct S { template<class T> int64 vector(T n) { return 1; }";
    for ty in ["vector", "std::vector"] {
        let source = format!("{head}\nvoid f() {{ {ty}<int64> a; a.push_back(1); }} }}; }}");
        cli.accepted(&[&source, &source.replace("push_back(1)", "push_back(vector<int64>(1))")]);
        let bad = source.replace("push_back(1)", "nope()");
        cli.rejected("member", &[(&bad, 2, "no method `nope` on type `std::vector<int64>`")]);
        for mode in MODES {
            cli.lint(&[mode, &["--rules", "undeclared"]].concat(), &bad, Expect::default());
            cli.lint(&[mode, &["--rules", "member"]].concat(), &bad, error("member"));
        }
        cli.rejected(
            "call-type",
            &[(
                &source.replace("push_back(1)", "push_back(vector<int64>(\"bad\"))"),
                2,
                "argument 1 (`n`) of `std::S::vector` is a string literal, but `int64` is wanted",
            )],
        );
    }
    let missing = format!("{head}\nvoid f() {{ vectro<int64> a; }} }}; }}");
    cli.rejected("undeclared", &[(&missing, 2, "unknown type `vectro`")]);
}

#[test]
fn written_type_beside_a_non_type_method_argument() {
    let cli = Cli::new();
    let source = "namespace std { struct S { template<int64 N> int64 array() { return N; }
        void f() { array<int64, 2> a; a[1] = array<1>(1); } }; }";
    cli.rejected("arity", &[(source, 2, "call to `std::S::array` passes 1 argument(s), but it takes 0")]);
    cli.accepted(&[&source.replace("(1)", "()")]);
}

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

#[test]
fn delegate_overloads_across_the_binding() {
    let cli = Cli::new();
    let source = "delegate void Draw(int32 x); namespace paint { void line() {} }\nvoid attach() { Draw draw = paint::line; }\nnamespace paint { void line(int32 x, int32 y) {} }";
    cli.check_pair(source, &source.replace(", int32 y", ""), "convert", 2);
    cli.accepted(&[
        &source.replace("line()", "line(int32 z)"),
        &source.replace("int32 y", "int32 y = 0"),
        &source.replace("void attach", "template<class T> void attach"),
        &source.replace("void attach", "namespace other = paint; void attach").replace("paint::line", "other::line"),
        &source.replace("void line(int32 x, int32 y)", "template<typename V> void line(V v)"),
        &source.replace("Draw draw", "if constexpr (false) { Draw draw").replace("::line;", "::line; }"),
        &format!("{source}\nnamespace paint {{ void line(int32 z) {{}} }}"),
    ]);
    for mode in MODES {
        cli.diagnostics(mode, source, 0);
    }
}

const SELECT_NUMBER: &str = "template<class T> T sum(const std::vector<T>& data) { return data[0]; }\nvoid write() { std::vector<int64> counts = {7}; std::vector<float64> sizes = {0.25}; int64 n = 4;";

#[test]
fn text_consumer_of_an_extremum() {
    let cli = Cli::new();
    for value in ["std::min(sum(counts), sum(sizes))", "std::max(n, sum(sizes))"] {
        let source = format!("{SELECT_NUMBER}\nprintln({value}); }}");
        cli.check_pair(&source, &source.replace(value, &format!("float_to_str({value})")), "call-type", 3);
        cli.accepted(&[
            &source.replace(&format!("println({value})"), value),
            &source.replace("println(", "if constexpr (false) println("),
            &source.replace("void write", "template<class U> void write"),
            &source.replace("println(", "return; println("),
            &format!("void println(int64 x) {{}}\n{source}"),
        ]);
        for mode in MODES {
            cli.diagnostics(mode, &source, 0);
        }
    }
}

#[test]
fn text_consumer_through_a_copy() {
    let cli = Cli::new();
    let head = format!("{PAIR}\n{SELECT_NUMBER}\nauto picked = choose_one(sum(counts), sum(sizes));");
    cli.check_pair(
        &format!("{head}\nprintln(picked); }}"),
        &format!("{head}\nprintln(float_to_str(picked)); }}"),
        "call-type",
        5,
    );
    cli.accepted(&[
        &format!("{head} }}"),
        &format!("{head} (void)sizeof(picked); }}"),
        &format!("{head} bool valid = noexcept(println(picked)); }}"),
        &format!("{head} if (true) {{ return; }} else {{ return; }} println(picked); }}"),
        &format!("{head} if constexpr (false) println(picked); }}"),
        &format!("std::string choose_one(int64 x, float64 y) {{ return \"\"; }}\n{head} println(picked); }}"),
    ]);
}

#[test]
fn text_consumer_of_a_deduced_return() {
    let cli = Cli::new();
    let source = "auto pick(auto a, auto b) { return a < b ? a : b; }\nvoid write() { int64 n = 2; float64 f = 0.25;\nprintln(pick(n, f)); }";
    cli.check_pair(source, &source.replace("pick(n, f)", "float_to_str(pick(n, f))"), "call-type", 3);
    cli.accepted(&[
        &source.replace("a < b ? a : b", "std::string(\"result\")"),
        &source.replace("println(pick(n, f))", "pick(n, f)"),
        &source.replace("println(", "if constexpr (false) println("),
    ]);
}

#[test]
fn tuple_projection_needs_the_comparator_instance() {
    let cli = Cli::new();
    let head = "void order() { std::vector<std::tuple<int32, int32>> rows = {{3, 4}, {7, 8}}; auto key = [](const auto& x, const auto& y) { return std::get<0>(x) < std::get<0>(y); };";
    let sort = "std::sort(rows.begin(), rows.end(), key);";
    let call = "bool before = key(rows[0], rows[1]);";
    let body = format!("{head}\n{sort} }}");
    cli.check_pair(&body, &format!("{head} {call}\n{sort} }}"), "call-type", 2);
    cli.accepted(&[
        &format!("{head}\n{sort} {call} }}"),
        &body.replace(sort, ""),
        &body.replace("const auto&", "const std::tuple<int32, int32>&"),
        &body.replace("std::sort", "if constexpr (false) std::sort"),
        &body.replace("void order", "template<class T> void order"),
        &body.replace("std::sort", "return; std::sort"),
        &body.replace("std::sort", "auto copy = key; std::sort"),
    ]);
}

#[test]
fn tuple_projection_in_a_predicate() {
    let cli = Cli::new();
    let source = "void measure() { std::vector<std::tuple<int32, int32>> rows;\nauto count = std::count_if(rows.begin(), rows.end(), [](const auto& row) { return std::get<0>(row) == 3; }); }";
    cli.check_pair(source, &source.replace("std::get<0>(row) == 3", "true"), "call-type", 2);
    cli.accepted(&[
        &source.replace("void measure", "template<typename T> void measure"),
        &source.replace("auto count", "if constexpr (false) auto count"),
        &source.replace("std::tuple<int32, int32>", "std::pair<int32, int32>"),
    ]);
}

#[test]
fn tuple_parameter_in_the_selected_range() {
    let cli = Cli::new();
    let head = "template<class C, class F> void apply_rows(C& rows, F visit) { for (auto& row : rows) visit(row); }\nvoid send() { std::vector<std::tuple<int32, int32>> rows;";
    for (ty, rule) in [("auto", "call-type"), ("std::tuple<int32, int32>", "convert")] {
        let source = format!("{head}\napply_rows(rows, [](const {ty}& row) {{ return std::get<0>(row); }}); }}");
        cli.check_pair(&source, &source.replace("visit(row);", "{}"), rule, 3);
        cli.accepted(&[
            &source.replace("visit(row);", "if constexpr (false) visit(row);"),
            &source.replace("apply_rows(rows,", "return; apply_rows(rows,"),
        ]);
    }
}

#[test]
fn tuple_parameter_at_a_selected_invocation() {
    let cli = Cli::new();
    let source = "template<typename F> void emit(F consume) { consume(std::make_tuple(3, 9)); }\nvoid send() {\nemit([](std::tuple<int32, int32> value) {}); }";
    cli.check_pair(source, &source.replace("consume(std::make_tuple(3, 9));", ""), "convert", 3);
    cli.accepted(&[
        &source.replace("void send", "template<class T> void send"),
        &source.replace("emit([]", "bool valid = noexcept(emit([]").replace("{});", "{}));"),
        &source.replace("emit(F consume)", "emit(F consume, int32 n = 1)"),
        &format!("using Pair = std::tuple<int32, int32>;\n{source}"),
        &source.replace("emit([]", "if constexpr (false) emit([]"),
        &source.replace("emit([]", "return; emit([]"),
        &source.replace("std::tuple<int32, int32>", "auto"),
        &source.replace("consume(std::make_tuple", "if constexpr (false) consume(std::make_tuple"),
        &format!("using Row = std::tuple<int32, int32>;\n{}", source.replace("std::tuple<int32, int32>", "Row")),
    ]);
}

#[test]
fn numeric_overloads_with_a_vector() {
    let cli = Cli::new();
    for (ty, name) in [("vec2", "ceil"), ("vec4", "fabs")] {
        let source = format!("void measure() {{ {ty} position;\n{name}(position); }}");
        cli.check_pair(&source, &source.replace("(position)", "(position.x)"), "call-type", 2);
        cli.accepted(&[
            &format!("void {name}({ty} value) {{}}\n{source}"),
            &source.replace("void measure", "template<class T> void measure"),
            &source.replace(&format!("{name}("), &format!("if constexpr (false) {name}(")),
        ]);
    }
}

#[test]
fn text_consumer_beside_an_independent_error() {
    let cli = Cli::new();
    let outer = "println(std::max(n, sum(sizes)));";
    let other = "missing_action();";
    for (a, b) in [(outer, other), (other, outer)] {
        let source = entry(&format!("{SELECT_NUMBER}\n{a} {b} }}"));
        for mode in MODES {
            let both = cli.diagnostics(mode, &source, 1);
            assert!(both.iter().any(|d| d["rule"] == "undeclared"));
            for (rule, skip) in [("call-type", "undeclared"), ("undeclared", "call-type")] {
                let only = cli.diagnostics(&[mode, &["--rules", rule]].concat(), &source, 1);
                assert_eq!(only, cli.diagnostics(&[mode, &["--skip", skip]].concat(), &source, 1));
                assert_eq!(only.len(), 1);
                assert_eq!(only[0]["line"], 3);
                assert_eq!(only[0]["severity"], "error");
                assert_eq!(only[0]["rule"], rule);
            }
            let conversion = source.replace(other, "int64 count = \"text\";");
            let independent = cli.diagnostics(mode, &conversion, 1);
            assert_eq!(independent.len(), 2, "{conversion} {independent:?}");
            for rule in ["call-type", "convert"] {
                assert!(independent.iter().any(|d| d["rule"] == rule));
            }
            cli.lint(&[mode, &["--allow", "missing_action"]].concat(), &source, error("call-type"));
            cli.lint(mode, &source.replace(outer, ""), error("undeclared"));
        }
    }
}

#[test]
fn argument_origin_wrapped_record() {
    let cli = Cli::new();
    let head = "namespace shapes { struct Point { int32 x; }; void draw(Point p) {}";
    for more in ["", "void draw(Point* p) {} void draw(int32 n, Point p) {}"] {
        for wrapper in ["vector", "optional"] {
            let ty = format!("std::{wrapper}<shapes::Point>");
            let body = format!("void paint(shapes::Point p) {{ {ty} rows;\ndraw(rows); }}");
            let source = format!("{head} {more} }}\n{body}");
            cli.check_pair(&source, &source.replace("draw(rows)", "draw(p)"), "call-type", 3);
            cli.accepted(&[
                &format!("{head} {more} void draw({ty} rows) {{}} }}\n{body}"),
                &format!("{source}\nnamespace shapes {{ void draw({ty} rows) {{}} }}"),
                &format!("{head} {more} }} void draw({ty} rows) {{}}\n{body}"),
                &format!("{head} template<class T> void draw(T value) {{}} }}\n{body}"),
            ]);
        }
    }
    let source = format!("{head} }} void paint(std::vector<shapes::Point> rows) {{ draw(rows); }}");
    for mode in MODES {
        let report = cli.lint(mode, &source, error("call-type"));
        assert!(report["findings"][0]["message"].as_str().unwrap().contains("vector"));
    }
}

#[test]
fn argument_origin_beside_handles() {
    let cli = Cli::new();
    let head = "namespace rows { struct Row { int32 n; }; void set(Row& row, int32 n = 0) {}";
    let body = "void edit(rows::Row row, rows::Row* ptr) {";
    for (args, rule) in [("row, \"x\"", "call-type"), ("row, 1, 2", "arity"), ("ptr", "call-type")] {
        let source = format!("{head} }} {body}\nset({args}); }}");
        cli.check_pair(&source, &format!("{head} }} {body}\nset(row); }}"), rule, 2);
    }
    cli.accepted(&[
        &format!("{head} }} {body} set(row, 4); }}"),
        &format!("{head} void set(Row& row, const char* text) {{}} }} {body} set(row, \"x\"); }}"),
        &format!("{head} }} {body} set(row, 1, 2); }} namespace rows {{ void set(Row row, int32 n, int32 m) {{}} }}"),
        &format!("{head} }} void edit(text_input_t field) {{ set(field, \"x\"); }}"),
        &format!("{head} template<class T> void set(Row& row, T x) {{}} }} {body} set(row, \"x\"); }}"),
    ]);
}

#[test]
fn argument_origin_format_input() {
    let cli = Cli::new();
    let head = "void print_label(std::string label) {";
    for args in ["label", "label, 3", "&label", "\"{:d}\", label"] {
        cli.check_pair(
            &format!("{head}\nformat({args}); }}"),
            &format!("{head}\nformat(\"{{}}\", label); }}"),
            "constant",
            2,
        );
    }
    cli.check_pair("std::string fmt; void log_line() { format(fmt); }", "void log_line() {}", "constant", 1);
    cli.accepted(&[
        &format!("void format(std::string s) {{}} {head} format(label); }}"),
        &format!("{head} format(label); }} void format(std::string s) {{}}"),
        &format!("{head} auto format = [](std::string s) {{}}; format(label); }}"),
        &format!("void format(const char* fmt, std::string s) {{}} {head} format(\"{{:d}}\", label); }}"),
        &format!("{head} format(&label); }} void format(std::string* text) {{}}"),
        "namespace n { struct X {}; void format(std::string fmt, X x) {} } void run(std::string s, n::X x) { format(s, x); }",
    ]);
}

#[test]
fn argument_origin_fixed_numeric_input() {
    let cli = Cli::new();
    for name in ["Sleep", "usleep"] {
        for arg in ["vec2()", "text"] {
            let head = "std::string text; void pause() {";
            let bad = format!("{head}\n{name}({arg}); }}");
            cli.check_pair(&bad, &format!("{head}\n{name}(1); }}"), "call-type", 2);
            let ty = if arg == "text" { "std::string" } else { "vec2" };
            cli.accepted(&[&format!("{bad} void {name}({ty} s) {{}}")]);
        }
    }
    cli.accepted(&[
        "enum class Key { first }; void pause() { Sleep(Key::first); }",
        "void show() { get_window_title(vec2()); }",
        "namespace n { struct X {}; void Sleep(X x) {} } void pause(n::X x) { Sleep(x); }",
    ]);
}

#[test]
fn argument_origin_range_input() {
    let cli = Cli::new();
    let head = "void walk(std::string text, std::vector<std::string> rows) {";
    for (bad, good) in [("size(&text)", "size(text)"), ("begin(&rows)", "begin(rows)")] {
        cli.check_pair(&format!("{head}\n{bad}; }}"), &format!("{head}\n{good}; }}"), "call-type", 2);
    }
    cli.accepted(&[&format!("void size(std::string* p) {{}} {head} size(&text); }}")]);
}

#[test]
fn argument_origin_iterator_step() {
    let cli = Cli::new();
    let head = "void walk(std::vector<std::string> rows) {";
    for (name, it) in [("next", "rows.begin()"), ("prev", "rows.end()")] {
        cli.check_pair(&format!("{head}\n{name}(rows); }}"), &format!("{head}\n{name}({it}); }}"), "operand", 2);
        let op = if name == "next" { "++" } else { "--" };
        cli.accepted(&[&format!("{head} {name}(rows); }} void operator{op}(std::vector<std::string>& rows) {{}}")]);
        cli.accepted(&[&format!("{head} {name}(rows); }} void {name}(std::vector<std::string> rows) {{}}")]);
    }
}

#[test]
fn argument_origin_same_line_and_allow() {
    let cli = Cli::new();
    for (one, other) in [("format(text);", "Sleep(text);"), ("Sleep(text);", "format(text);")] {
        let source = format!("std::string text; void main() {{ {one} {other} }}");
        for mode in MODES {
            let found = cli.diagnostics(mode, &source, 1);
            assert_eq!(found.len(), 2, "{found:?}");
            for (name, rule, skip) in [("format", "constant", "call-type"), ("Sleep", "call-type", "constant")] {
                let only = cli.diagnostics(&[mode, &["--allow", name, "--rules", rule]].concat(), &source, 1);
                assert_eq!(only, cli.diagnostics(&[mode, &["--skip", skip]].concat(), &source, 1));
                assert_eq!(only.len(), 1);
                assert_eq!(only[0]["rule"], rule);
            }
        }
    }
}

#[test]
fn argument_origin_needs_a_reached_statement() {
    let cli = Cli::new();
    let ns = "namespace items { struct Item {}; void show(Item x) {} void set(Item& x, int32 n) {} }";
    let head = "void run(items::Item x, std::vector<items::Item> rows, std::string text) {";
    for call in ["format(text)", "Sleep(text)", "show(rows)", "set(x, \"text\")"] {
        let source = format!("{ns} {head} {call}; }}");
        for mode in MODES {
            assert!(!cli.diagnostics(mode, &source, 0).iter().any(|d| d["severity"] == "error"));
            for quiet in [
                format!("{ns} template<class T> {head} {call}; }}"),
                format!("{ns} {head} if constexpr (false) {{ {call}; }} }}"),
                format!("{ns} {head} return; {call}; }}"),
                format!("{ns} {head} bool ok = noexcept({call}); }}"),
            ] {
                cli.lint(&[mode, &["--rules", "constant,call-type"]].concat(), &quiet, Expect::default());
            }
            cli.cli(&[mode, &["--json", "-"]].concat(), &entry(&source), 1);
        }
    }
}

#[test]
fn argument_origin_after_selected_exit() {
    let cli = Cli::new();
    let stop = "[[noreturn]] void halt() { throw 1; }";
    let program = |body: &str| format!("{stop}\nvoid main() {{ std::string s; {body} }}");
    for (first, rule, last) in [("format(s);", "constant", "Sleep(s);"), ("Sleep(s);", "call-type", "format(s);")] {
        for mode in MODES {
            for args in [mode.to_vec(), [mode, &["--rules", "constant,call-type"]].concat()] {
                cli.lint(&args, &program(&format!("halt(); {first} {last}")), Expect::default());
                let found = cli.lint(&args, &program(&format!("{first} halt(); {last}")), error(rule));
                assert_eq!(found["findings"][0]["line"], 2);
                cli.lint(&args, &program(&format!("noexcept(halt()); {first}")), error(rule));
            }
        }
    }
    let ns = "namespace items { struct Item {}; void show(Item x) {} void set(Item& x, int32 n) {} }";
    for call in ["size(&text)", "show(rows)", "set(x, \"text\")"] {
        let head = "void run(items::Item x, std::vector<items::Item> rows, std::string text) {";
        let source = format!("{stop} {ns} {head}\n{call}; }}");
        cli.check_pair(&source, &source.replace('\n', "\n{ halt(); } "), "call-type", 2);
    }
}

const TUPLE_ROWS: &str = "void order() { std::vector<std::tuple<int32, int32>> rows = {{2, 8}, {4, 5}};";

#[test]
fn algorithm_tuple_comparison() {
    let cli = Cli::new();
    let compare = "[](const auto& x, const auto& y) { return x < y; }";
    let sort = "std::sort(rows.begin(), rows.end(), less);";
    let head = format!("{TUPLE_ROWS} auto less = {compare};");
    let body = format!("{head}\n{sort} }}");
    let inline = format!("{TUPLE_ROWS}\n{} }}", sort.replace("less", compare));
    for source in [&inline, &body] {
        cli.check_pair(source, &source.replace("x < y", "false"), "operand", 2);
        cli.accepted(&[
            &source.replace("std::tuple", "std::pair"),
            &source.replace("std::sort", "return; std::sort"),
            &source.replace("std::sort", "if constexpr (false) std::sort"),
            &source.replace("void order", "template<class U> void order"),
            &source.replace("[](const", "[&](const"),
            &source.replace("const auto&", "auto"),
            &source.replace("return x < y;", "return false; return x < y;"),
        ]);
    }
    let other = "less(rows[1], rows[0]);";
    cli.accepted(&[
        &format!("{head} {other} {sort} }}"),
        &format!("{head} {sort} {other} }}"),
        &format!("{head} auto copy = less; {sort} }}"),
        &format!("{head} {sort} auto copy = less; }}"),
        &body.replace("std::sort", "if (true) { return; } else { return; } std::sort"),
        &body.replace("auto less", "const auto& less"),
        &format!("using Row = std::tuple<int32, int32>; {}", body.replace("std::tuple<int32, int32>", "Row")),
        &format!("{body} bool operator<(const std::tuple<int32, int32>& a, const std::tuple<int32, int32>& b) {{ return true; }}"),
    ]);
}

#[test]
fn algorithm_tuple_bindings() {
    let cli = Cli::new();
    let body = "auto [i, j] = a; auto [k, l] = b; return i < k;";
    let source =
        format!("{TUPLE_ROWS}\nstd::sort(rows.begin(), rows.end(), [](const auto& a, const auto& b) {{ {body} }}); }}");
    cli.check_pair(&source, &source.replace(body, "return false;"), "convert", 2);
    cli.accepted(&[
        &source.replace("std::tuple", "std::pair"),
        &source.replace("auto [", "auto& ["),
        &source.replace(body, &format!("if constexpr (false) {{ {body} }} return true;")),
        &source.replace(body, "auto copy = a; auto [i, j] = copy; return i < j;"),
    ]);
}

#[test]
fn algorithm_tuple_predicate() {
    let cli = Cli::new();
    let test = "[](const auto& row) { return std::get<1>(row) == 7; }";
    let source = format!("{TUPLE_ROWS}\nauto pos = std::find_if(rows.begin(), rows.end(), {test}); }}");
    cli.check_pair(&source, &source.replace("std::get<1>(row) == 7", "true"), "call-type", 2);
    cli.accepted(&[
        &source.replace("std::tuple", "std::pair"),
        &source.replace("[](const", "[=](const"),
        &source.replace("auto pos", "return; auto pos"),
        &source.replace("auto pos", "if constexpr (false) auto pos"),
        &source.replace("auto pos = ", "bool valid = noexcept(").replace("});", "}));"),
        &source.replace("auto pos", "auto more = rows; auto pos").replace("rows.end", "more.end"),
    ]);
}

#[test]
fn algorithm_accumulator_assignment() {
    let cli = Cli::new();
    for start in ["0", "\"prefix\""] {
        let source = format!("std::vector<std::string> items;\nvoid combine() {{ std::accumulate(items.begin(), items.end(), {start}); }}");
        cli.check_pair(&source, &source.replace(start, "std::string()"), "convert", 2);
        cli.accepted(&[
            &source.replace("std::accumulate", "if constexpr (false) std::accumulate"),
            &source.replace("std::accumulate", "return; std::accumulate"),
            &source.replace("void combine", "template<class T> void combine"),
            &source.replace("std::accumulate", "bool ok = noexcept(std::accumulate").replace("); }", ")); }"),
            &source.replace("items;", "items, more;").replace("items.end", "more.end"),
        ]);
    }
    cli.accepted(&[
        "void combine() { std::vector<int64> items; std::accumulate(items.begin(), items.end(), 0); }",
        "void combine() { std::vector<std::string> items; std::accumulate(items.begin(), items.end(), 0, [](int32 x, const std::string& y) { return x; }); }",
    ]);
}

#[test]
fn algorithm_transform_operand() {
    let cli = Cli::new();
    let source = "void adjust() { std::vector<int32> values = {2, 3};\nauto result = std::transform(values, [](auto n) { return n + 2; }); }";
    cli.check_pair(source, &source.replace("int32", "int64"), "call-type", 2);
    cli.accepted(&[
        &source.replace("auto result", "return; auto result"),
        &source.replace("auto result", "if constexpr (false) auto result"),
        &source.replace("void adjust", "template<class T> void adjust"),
        &source.replace("auto result = ", "bool ok = noexcept(").replace("});", "}));"),
        &source.replace("[](auto", "[&](auto"),
        &source.replace("std::transform(values", "std::transform({2, 3}"),
        &format!("using Values = std::vector<int32>; {}", source.replace("std::vector<int32>", "Values")),
    ]);
}

#[test]
fn algorithm_same_line() {
    let cli = Cli::new();
    let call = "std::transform(items, [](auto n) { return n + 1; });";
    let peer = "missing_action();";
    for (a, b) in [(call, peer), (peer, call)] {
        let source = entry(&format!("void adjust() {{ std::vector<int32> items;\n{a} {b} }}"));
        for mode in MODES {
            for (rule, skip) in [("call-type", "undeclared"), ("undeclared", "call-type")] {
                let only = cli.diagnostics(&[mode, &["--rules", rule]].concat(), &source, 1);
                assert_eq!(only, cli.diagnostics(&[mode, &["--skip", skip]].concat(), &source, 1));
                assert_eq!(only.len(), 1);
                assert_eq!(only[0]["rule"], rule);
                assert_eq!(only[0]["line"], 2);
            }
            cli.lint(&[mode, &["--allow", "missing_action"]].concat(), &source, error("call-type"));
            let both = cli.diagnostics(mode, &source.replace(peer, "int32 n = \"text\";"), 1);
            assert_eq!(both.len(), 2, "{both:?}");
            assert!(both.iter().any(|d| d["rule"] == "convert"));
            assert!(both.iter().any(|d| d["rule"] == "call-type"));
        }
    }
}

#[test]
fn algorithm_text_size() {
    let cli = Cli::new();
    let source = "void order() { std::vector<std::string> items;\nstd::sort(items.begin(), items.end(), [](const auto& a, const auto& b) { return std::size(a) < std::size(b); }); }";
    cli.check_pair(source, &source.replace("std::size(a) < std::size(b)", "a.size() < b.size()"), "call-type", 2);
    cli.accepted(&[
        &source.replace("const auto&", "const std::string&"),
        &source.replace("std::sort", "return; std::sort"),
        &source.replace("[](const", "[&](const"),
    ]);
}

#[test]
fn algorithm_formatter_in_a_selected_callback() {
    let cli = Cli::new();
    let source = "template<class F> void supply(F emit) { emit(2); }\nvoid display() { supply([](const auto& value) { println(std::format(\"{}\", value)); }); }";
    cli.check_pair(source, &source.replace("const auto&", "const int32&"), "call-type", 2);
    cli.accepted(&[
        &source.replace("emit(2);", ""),
        &source.replace("emit(2);", "if constexpr (false) emit(2);"),
        &source.replace("supply([]", "return; supply([]"),
        &source.replace("[](const", "[&](const"),
        &source.replace("void display", "template<class T> void display"),
        &format!("{source} void println(std::string s) {{}}"),
        &format!("void println(std::string s) {{}} {source}"),
        &format!("{source} void supply(int64 n) {{}}"),
        &source.replace("emit(2);", "return; emit(2);"),
    ]);
}

#[test]
fn algorithm_unqualified_input() {
    let cli = Cli::new();
    let compare = "[](const auto& left, const auto& right) { return q < right; }";
    let source =
        format!("void order() {{ std::vector<int64> values;\nstd::sort(values.begin(), values.end(), {compare}); }}");
    cli.check_pair(&source, &source.replace("q <", "left <"), "undeclared", 2);
    cli.accepted(&[
        &format!("int64 q; {source}"),
        &format!("{source} int64 q;"),
        &source.replace("const auto&", "auto"),
        &source.replace("[](", "[&]("),
        &source.replace("std::sort", "if constexpr (false) std::sort"),
        &source.replace("std::sort", "return; std::sort"),
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "q"]].concat(), &source, Expect::default());
        cli.lint(&[mode, &["--allow", "right"]].concat(), &source, error("undeclared"));
    }
}

#[test]
fn algorithm_void_format() {
    let cli = Cli::new();
    let source = "void log_event() {}\nvoid write() { auto text = std::format(log_event()); }";
    cli.check_pair(source, &source.replace("format(log_event())", "format(\"ok\")"), "convert", 2);
    cli.accepted(&[
        &source.replace("auto text", "return; auto text"),
        &source.replace("auto text", "if constexpr (false) auto text"),
        &source.replace("auto text = ", "bool ok = noexcept(").replace("());", "()));"),
        &format!("{source} void log_event(int64 x) {{}}"),
        &format!("void log_event(int64 x) {{}} {source}"),
        &source.replace("void write", "template<class T> void write"),
    ]);
}

const BLOCK_FRIENDS: &str = "template<class T, int64 N> struct Block { T cells[N];
    friend Block operator+(const Block& x, const Block& y) { return x; }
    friend Block operator*(const Block& x, T scale) { return x; }
    friend Block operator-(const Block& x) { return x; } };";
const BLOCK_FREE: &str = "template<class T, int64 N> struct Block { T cells[N]; };
    template<class T, int64 N> Block<T,N> operator+(const Block<T,N>& x, const Block<T,N>& y) { return x; }
    template<class T, int64 N> Block<T,N> operator*(const Block<T,N>& x, T scale) { return x; }
    template<class T, int64 N> Block<T,N> operator-(const Block<T,N>& x) { return x; }";
const BLOCK_CALLS: &str = "template<class T, int64 N> Block<T,N> copy_block(const Block<T,N>& x) { return x; }
    template<class T, int64 N> T dot(const Block<T,N>& x, const Block<T,N>& y) { return x.cells[0]; }";
const BLOCK_BODY: &str = "void run(const Block<float64,3>& a, const Block<float64,3>& b) {";

#[test]
fn producer_operand_side() {
    let cli = Cli::new();
    for operators in [BLOCK_FREE, BLOCK_FRIENDS] {
        let source = |body: &str| format!("{operators}\n{BLOCK_CALLS}\n{BLOCK_BODY}\n{body} }}");
        for arg in ["(a + b) * 2.0", "-(a + b)"] {
            cli.check_pair(&source(&format!("auto y = {arg};")), &source("auto y = a * 2.0 * 2.0;"), "operand", 8);
        }
        cli.accepted(&[
            &source("auto y = a + b;"),
            &source("auto y = a + copy_block(b);"),
            &source("Block<float64,3> sum = a + b; auto y = sum * 2.0;"),
            &source("return; auto y = -(a + b);"),
            &source("{ return; } auto y = -(a + b);"),
            &source("if constexpr (false) { auto y = -(a + b); }"),
            &source("bool ok = noexcept(-(a + b));"),
            &format!("{operators} Block<float64,3> operator-(Block<float64,3> x) {{ return x; }} {BLOCK_BODY} auto y = -(a + b); }}"),
        ]);
    }
}

#[test]
fn producer_friend_deduction() {
    let cli = Cli::new();
    let source = |body: &str| format!("{BLOCK_FRIENDS}\n{BLOCK_CALLS}\n{BLOCK_BODY}\n{body} }}");
    cli.check_pair(
        &source("auto y = copy_block(a + b);"),
        &source("auto y = copy_block(copy_block(a));"),
        "call-type",
        8,
    );
    cli.check_pair(&source("auto y = a * 2.0 + b * 2.0;"), &source("auto y = a + b * 2.0;"), "operand", 8);
    cli.check_pair(
        &source("auto x = a * 2.0; auto z = x * 2.0; auto y = z + x;"),
        &source("auto x = a * 2.0; auto y = b + x;"),
        "operand",
        8,
    );
    cli.accepted(&[
        &source("auto y = a * 2.0 + b;"),
        &source("auto y = dot(a + b, b);"),
        &source("auto y = copy_block<float64,3>(a + b);"),
        &source("auto y = copy_block(a) + b;"),
        &source("Block<float64,3> part = b * 2.0; auto y = a + part;"),
        &source("auto part = b * 2.0; Block<float64,3> other = a * 2.0; auto y = other + part;"),
        &source("return; copy_block(a + b);"),
        &format!(
            "{BLOCK_FRIENDS} {BLOCK_CALLS} void copy_block(Block<float64,3> x) {{}} {BLOCK_BODY} copy_block(a + b); }}"
        ),
    ]);
}

#[test]
fn producer_same_line() {
    let cli = Cli::new();
    let first = "auto x = copy_block(a + b);";
    let second = "auto y = -(a + b);";
    let body = |name: &str, stmt: &str| format!("{} {stmt} }}", BLOCK_BODY.replace("run", name));
    for (a, b) in [(first, second), (second, first)] {
        for pair in [
            body("go", &format!("{a} {b}")),
            format!("{} {}", body("go", a), body("test", b)),
            format!("#line 12 \"code.em\"\n{}\n#line 12 \"code.em\"\n{}", body("go", a), body("test", b)),
        ] {
            let source = entry(&format!("{BLOCK_FRIENDS}\n{BLOCK_CALLS}\n{pair}"));
            for mode in MODES {
                let all = cli.diagnostics(mode, &source, 1);
                assert_eq!(all.len(), 2, "{all:?}");
                for (rule, other) in [("operand", "call-type"), ("call-type", "operand")] {
                    let only = cli.diagnostics(&[mode, &["--rules", rule]].concat(), &source, 1);
                    assert_eq!(only.len(), 1);
                    assert_eq!(only[0]["rule"], rule);
                    assert_eq!(
                        only,
                        cli.diagnostics(&[mode, &["--skip", other, "--allow", "copy_block"]].concat(), &source, 1)
                    );
                }
            }
        }
    }
}

#[test]
fn producer_selected_loop_argument() {
    let cli = Cli::new();
    let head = "struct Item { int64 n; }; template<class T> bool equal_size(const T& x, const T& y) { return true; }";
    let rows = "std::deque<Item> rows[3];";
    let each = "for (auto& row : rows) { equal_size(row.size(), row.size()); }";
    let source = format!("{head}\nstruct Range {{ void visit() {{ {each} }} {rows} }};");
    cli.check_pair(&source, &format!("{head}\nstruct Range {{ {rows} void visit() {{ {each} }} }};"), "call-type", 2);
    cli.accepted(&[
        &source.replace("row.size(), row.size()", "row.size(), (int64)0"),
        &source.replace("equal_size(row", "equal_size<int64>(row"),
        &source.replace("auto&", "std::deque<Item>&"),
        &source.replace("for (", "return; for ("),
        &source.replace("for (", "{ return; } for ("),
        &format!("{source} bool equal_size(int64 x, int64 y) {{ return true; }}"),
    ]);
}

#[test]
fn producer_selected_instance() {
    let cli = Cli::new();
    let head = "template<class T, int32 R, int32 C> struct Tile {
        template<int32 K> Tile<T,R,K> operator*(const Tile<T,C,K>& rhs) const { return {}; } };
        template<class T, int32 N> Tile<T,N,N> repeat_tile(const Tile<T,N,N>& x, int32 n) {
        if (n == 0) return x;
        return repeat_tile(x * x, n / 2); }";
    let call = "void main() { Tile<int64,2,2> t; auto next = repeat_tile(t, 4); }";
    let source = format!("{head}\n{call}");
    cli.check_pair(&source, &source.replace("repeat_tile(x * x", "repeat_tile<T,N>(x * x"), "call-type", 5);
    cli.accepted(&[
        head,
        &source.replace("auto next", "return; auto next"),
        &source.replace("auto next = repeat_tile(t, 4);", "bool b = noexcept(repeat_tile(t, 4));"),
        &source.replace("auto next = repeat_tile(t, 4);", "if constexpr (false) { repeat_tile(t, 4); }"),
        &source.replace("return repeat_tile", "return x; return repeat_tile"),
        &source.replace("repeat_tile(x * x", "repeat_tile(x"),
        &source.replace("auto next", "{ return; } auto next"),
        &source.replace("return repeat_tile", "if constexpr (true) return x; return repeat_tile"),
        &source.replace(
            "void main",
            "Tile<int64,2,2> repeat_tile(const Tile<int64,2,2>& x, int32 n) { return x; } void main",
        ),
    ]);
    for calls in [
        "auto x = repeat_tile(a, 2); auto y = repeat_tile(b, 2);",
        "auto y = repeat_tile(b, 2); auto x = repeat_tile(a, 2);",
    ] {
        let text = format!("{head}\nvoid main() {{ Tile<int64,2,2> a; Tile<int32,3,3> b; {calls} }}");
        for mode in MODES {
            let found = cli.diagnostics(mode, &text, 1);
            assert_eq!(found.len(), 1, "{found:?}");
            assert_eq!(found[0]["line"], 5);
        }
    }
}

#[test]
fn producer_const_format_input() {
    let cli = Cli::new();
    let source = "struct Counter { int64 n; property int64 count { get { return n; } set { n = value; } } };
        void show(Counter& a) { std::string s = std::format(\"{}\", std::max<int64>(a.count, 1)); }";
    cli.check_pair(
        source,
        &source.replace("std::max<int64>(a.count, 1)", "static_cast<int64>(a.count)"),
        "call-type",
        2,
    );
    let any = "void run() { std::map<std::string, std::any> bag;\nprintln(std::format(\"{}\", std::any_cast<const std::string&>(bag[\"s\"]))); }";
    cli.check_pair(any, &any.replace("const std::string&", "std::string"), "call-type", 2);
    cli.accepted(&[
        &source.replace("std::max<int64>(a.count, 1)", "(int64)std::max<int64>(a.count, 1)"),
        &source.replace("std::string s", "return; std::string s"),
        &any.replace("println", "{ return; } println"),
    ]);
}

#[test]
fn producer_binding_storage() {
    let cli = Cli::new();
    let head = "void run() { struct Entry { const char* label; int64 n; }; const Entry entries[] = {{\"a\", 1}};";
    let show = "println(std::format(\"{}\", label));";
    let source = format!("{head}\nfor (const auto& [label, n] : entries) {{ {show} }} }}");
    let copied = format!("{head}\nfor (const Entry& row : entries) {{ std::string label = row.label; {show} }} }}");
    cli.check_pair(&source, &copied, "call-type", 2);
    cli.accepted(&[
        &source.replace("const char*", "std::string"),
        &source.replace("println", "return; println"),
        &source.replace("for (", "{ return; } for ("),
        &source.replace("label));", "std::string(label)));"),
        &source.replace("label));", "n));"),
    ]);
}

#[test]
fn producer_format_pack_lookup() {
    let cli = Cli::new();
    for args in ["a", "a,b"] {
        let call = format!("vformat(\"{{}}\", make_format_args({args}))");
        for body in ["using namespace std; void go() {", "void go() { using namespace std;"] {
            let source = format!("{body} int32 a = 1; int32 b = 2;\nstring s = {call}; }}");
            cli.check_pair(
                &source,
                &source.replace("vformat", "std::vformat").replace("make_format_args", "std::make_format_args"),
                "call-type",
                2,
            );
            cli.accepted(&[
                &source.replace("string s", "return; string s"),
                &source.replace("string s", "{ return; } string s"),
                &source.replace(&call, "format(\"{}\", a)"),
                &source.replace("make_format_args", "std::make_format_args"),
                &source.replace("vformat", "std::vformat"),
                &format!("{source} int32 make_format_args(int32 a, int32 b = 0) {{ return a; }}"),
                &format!("{source} template<class T> std::string vformat(const char* s, T a) {{ return s; }}"),
            ]);
        }
    }
}

#[test]
fn producer_downstream_demand() {
    let cli = Cli::new();
    let field = "struct Counter { int64 value; property int64 n { get { return value; } set { value = 1; } } };";
    let body = "template<class T> int32 save(T text) { return sizeof(1 + gone(1)); }";
    let default = "int32 n = 1; template<class T> void save(T x, int32 m = n[0]) {}";
    let arg = "std::format(\"{}\", std::max<int64>(c.n, 1))";
    for (head, rule) in [(body, "undeclared"), (default, "operand")] {
        let source = format!("{field}\n{head}\nvoid run(Counter& c) {{ save({arg}); }}");
        for mode in MODES {
            for flags in [["--rules", rule], ["--skip", "call-type"]] {
                let report = cli.lint(&[mode, &flags].concat(), &source, error(rule));
                assert_eq!(report["findings"][0]["line"], 2);
            }
            let both = cli.diagnostics(mode, &entry(&source), 1);
            assert_eq!(both.len(), 2, "{both:?}");
            assert_eq!(both[0]["rule"], rule);
            assert_eq!(both[1]["rule"], "call-type");
        }
    }
}

#[test]
fn producer_downstream_capture() {
    let cli = Cli::new();
    let head = concat!(
        "struct Counter { int64 value; property int64 n { get { return value; } set { value = 1; } } };\n",
        "#line 32 \"pair.em\"\n",
        "template<class T> void save(T text) { int32 n = 3; auto read = [n, n]() { }; }\n",
    );
    let arg = "std::format(\"{}\", std::max<int64>(c.n, 1))";
    let call = format!("save({arg});");
    let source = format!("{head}#line 32 \"pair.em\"\nvoid run(Counter& c) {{ {call} }}");
    for mode in MODES {
        let both = cli.diagnostics(mode, &entry(&source), 1);
        assert_eq!(both.len(), 2, "{both:?}");
        assert!(both.iter().all(|d| d["line"] == 32 && d["file"] == "pair.em"));
        for (keep, skip) in [("call-type", "scope"), ("scope", "call-type")] {
            let one = cli.lint(&[mode, &["--rules", keep]].concat(), &source, error(keep));
            assert!(both.contains(&one["diagnostics"][0]));
            let rest = cli.lint(&[mode, &["--skip", skip]].concat(), &source, error(keep));
            assert_eq!(rest["diagnostics"], one["diagnostics"]);
        }
        cli.lint(mode, &source.replace("[n, n]", "[n]"), error("call-type"));
        cli.lint(mode, &source.replace(arg, "std::string(\"a\")"), error("scope"));
        cli.lint(mode, &source.replace(&call, ""), Expect::default());
    }
}

#[test]
fn producer_keeps_result() {
    let cli = Cli::new();
    for expr in ["-(a + b)", "(a + b) * 2.0"] {
        let source = entry(&format!("{BLOCK_FREE}\n{BLOCK_BODY}\nauto y = {expr};\ny.missing(); }}"));
        for mode in MODES {
            let all = cli.diagnostics(mode, &source, 1);
            assert_eq!(all.len(), 2, "{all:?}");
            assert_eq!(all[0]["rule"], "operand");
            assert_eq!(all[1]["rule"], "member");
            assert_eq!(all[1]["line"], 7);
            assert_eq!(cli.diagnostics(&[mode, &["--skip", "operand"]].concat(), &source, 1), all[1..]);
        }
    }
}

#[test]
fn producer_same_line_template_peer() {
    let cli = Cli::new();
    let head = format!("{BLOCK_FRIENDS}\n{BLOCK_CALLS}\ntemplate<class T> int32 number(T x) {{ return x; }}");
    let peer = "void test() { auto v = number(\"x\"); }";
    for (expr, rule) in [("-(a + b)", "operand"), ("copy_block(a + b)", "call-type")] {
        let body = format!("{BLOCK_BODY} auto x = {expr}; }}");
        for (a, b) in [(&body[..], peer), (peer, &body[..])] {
            for sep in [" ", "\n#line 8 \"pair.em\"\n"] {
                let source = entry(&format!("{head}\n#line 8 \"pair.em\"\n{a}{sep}{b}"));
                for mode in MODES {
                    let selected = format!("{rule},template");
                    let both = cli.diagnostics(&[mode, &["--rules", &selected]].concat(), &source, 1);
                    assert_eq!(both.len(), 2, "{source} {both:?}");
                    assert!(both.iter().all(|d| d["file"] == "pair.em" && d["line"] == 8));
                    for r in [rule, "template"] {
                        let one = cli.lint(&[mode, &["--rules", r]].concat(), &source, error(r));
                        assert!(both.contains(&one["diagnostics"][0]));
                    }
                }
            }
        }
    }
}

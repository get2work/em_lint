use super::*;

fn required(broken: &str, repair: &str, rule: &str, message: &str) {
    let cli = Cli::new();
    for mode in MODES {
        cli.lint(mode, repair, Expect::default());
        for args in [mode.to_vec(), [mode, &["--rules", rule]].concat()] {
            let result = cli.lint(&args, broken, error(rule));
            let item = &result["findings"][0];
            assert_eq!(item["line"], 2, "{item}");
            assert!(item["message"].as_str().unwrap().contains(message), "{item}");
        }
        cli.lint(&[mode, &["--skip", rule]].concat(), broken, Expect::default());
    }
}

#[test]
fn defer_statement_attributes() {
    let cli = Cli::new();
    cli.accepted(&[
        "template<class U> struct Job { [[quick]] int32 run() { return 1; } };",
        "void main() { auto work = [](auto n) { defer { struct Row { int32 id = 3; } r = 4; } }; }",
        "void main() { defer { int32 width; int32 width; } }",
    ]);
    for source in [
        "template<class U> struct Job { U n; int32 run() { defer {\n[[quick]] int32 x = 2; } return 0; } };",
        "void main() { auto work = [](auto n) -> int32 { defer {\n[[quick]] int32 x = 1; } return 2; }; }",
        concat!(
            "template<class T> struct Item {}; template<class T> struct Item<T*> { ",
            "int32 n = []() -> int32 { defer {\n[[quick]] int32 x = 2; } return 0; }(); };"
        ),
        concat!(
            "template<class T> struct Item {}; template<class T> struct Item<T*> { ",
            "int32 n = []() -> int32 {\n[[quick]] int32 x = 2; return x; }(); }; void main() { Item<int32*> row; }"
        ),
    ] {
        required(source, &source.replace("[[quick]]", "[[maybe_unused]]"), "declaration", "attribute of a statement");
    }
}

#[test]
fn defer_attribute_arguments() {
    for (source, wrong, right) in [
        ("template<class U> struct Job {\n[[noopt(2)]] int32 run() { return 2; } };", "noopt(2)", "noopt"),
        (
            "void main() { auto work = [](auto n) -> int32 { defer {\n[[packed(2)]] union Value { int32 x; }; } return 2; }; }",
            "packed(2)",
            "packed",
        ),
    ] {
        required(source, &source.replace(wrong, right), "declaration", "takes no value");
    }
}

#[test]
fn defer_operators() {
    for (member, repaired, reason) in [
        (
            "Number operator+(Number x, Number y) { return x; }",
            "Number operator+(Number x) { return x; }",
            "2 parameters",
        ),
        ("int32 operator+(int32 x = 2) { return x; }", "int32 operator+(int32 x) { return x; }", "default value"),
        ("static Number& operator=(const Number& n);", "Number& operator=(const Number& n);", "static member"),
    ] {
        for (prefix, suffix) in [
            ("match (0) { 0 => {", "}, _ => {} };"),
            ("return; defer {", "}"),
            ("while (true) { break;", "}"),
            ("if constexpr (sizeof(int32) > 4) {", "}"),
        ] {
            let program = |body| format!("void main() {{ {prefix} struct Number {{\n{body} }}; {suffix} }}");
            required(&program(member), &program(repaired), "declaration", reason);
        }
    }
}

#[test]
fn defer_local_members() {
    for (member, repaired, reason) in [
        ("void Gauge() {}", "Gauge() {}", "constructor"),
        ("int64 x; int64 read() : x(3) { return x; }", "int64 x; int64 read() { return x; }", "no constructor"),
        ("mutable const int64 x = 1;", "mutable int64 x = 1;", "mutable"),
    ] {
        for (prefix, suffix) in [("return; defer {", "}"), ("return;", "")] {
            let program = |body| format!("void main() {{ {prefix} struct Gauge {{\n{body} }}; {suffix} }}");
            required(&program(member), &program(repaired), "class", reason);
        }
    }
}

#[test]
fn defer_specifiers() {
    for (source, remove, reason) in [
        ("void main() { return; defer {\nconst const int32 rows = 3; } }", "const ", "appears twice"),
        ("void compute(auto x) { defer {\nconstexpr constinit int32 n = 1; } }", "constinit ", "cannot stand"),
        (
            "void main() { struct Job {\nconsteval constexpr int32 run() { return 1; } }; }",
            "consteval ",
            "cannot stand",
        ),
    ] {
        required(source, &source.replacen(remove, "", 1), "declaration", reason);
    }
}

#[test]
fn defer_qualified_constructor() {
    let header = "struct Meter { explicit Meter(int32 n); }; template<class T> struct Gauge {};";
    for home in ["struct Reader", "template<> struct Gauge<int32>"] {
        let source = format!("{header} {home} {{\nexplicit Meter::Meter(int32 n) {{}} }};");
        required(&source, &source.replace("explicit Meter::Meter(int32 n) {}", ""), "class", "`explicit`");
    }
}

#[test]
fn guide_declaration_name() {
    let source = concat!(
        "template<class U> struct Holder { U data; Holder(U v) { data = v; } };\n",
        "template<class V> Holde(V) -> Holder<V>; void main() { Holder a(4); }"
    );
    required(source, &source.replace("Holde(", "Holder("), "declaration", "`Holde`");
    let fragment = source.split("void main").next().unwrap();
    for mode in MODES {
        assert!(Cli::new().diagnostics(mode, fragment, 0).is_empty());
    }
}

#[test]
fn setter_lambda_capture() {
    let source = concat!(
        "struct Meter { int32 n; property int32 count { set { auto read = []() {\n",
        "return value; }; n = read(); } } };"
    );
    required(source, &source.replace("[]", "[&]"), "scope", "not captured");
    Cli::new().accepted(&[
        &source.replace("[]", "[=]"),
        &source.replace("n = read();", "n = value;"),
        &source.replace("return value", "return 2"),
        &source.replace("return value", "int32 value = 3; return value"),
    ]);
}

#[test]
fn defer_same_line() {
    let cli = Cli::new();
    let shape = "defer { struct Gauge { static Gauge& operator=(const Gauge& other); }; }";
    let program = |peer: &str| format!("void main() {{\n{peer} return; {shape} }}");
    for mode in MODES {
        let source = program("missing_count = 1;");
        let items = cli.diagnostics(mode, &source, 1);
        assert_eq!(items.len(), 2, "{items:?}");
        for rule in ["declaration", "undeclared"] {
            assert!(items.iter().any(|d| d["rule"] == rule && d["line"] == 2 && d["severity"] == "error"));
        }
        cli.lint(&[mode, &["--allow", "missing_count"]].concat(), &source, error("declaration"));
        let both = [mode, &["--rules", "undeclared,declaration", "--allow", "missing_length"]].concat();
        assert_eq!(cli.diagnostics(&both, &source, 1), items);
        cli.lint(&[mode, &["--skip", "declaration"]].concat(), &source, error("undeclared"));
    }
}

#[test]
fn defer_template_shadow() {
    let source = "template<class U> void read(U data) { defer {\nint32 U = 1; } }";
    required(source, &source.replace("U =", "x ="), "declaration", "template parameter");
}

#[test]
fn defer_parameter_lambda() {
    let source = concat!(
        "delegate int32 Action(int32 n); void main() { struct Job {\n",
        "int32 run(Action op = (int32 n) => { return n; }) { return op(1); } }; }"
    );
    required(source, &source.replace("(int32 n) =>", "[](int32 n)"), "stmt", "lambda");
}

#[test]
fn defer_namespace_definition() {
    let source = "namespace data {} template<class U> void read() {\nnamespace detail { int32 n; } }";
    required(source, &source.replace("{ int32 n; }", "= data;"), "declaration", "namespace");
}

#[test]
fn defer_namespace_header() {
    for (source, rule) in [
        ("template<class U> void work() {\nnamespace work_items { println(4); } }", "declaration"),
        ("template<class U> void work() {\nnamespace { return 1; } }", "stmt"),
    ] {
        required(source, "template<class U> void work() { namespace alias = outside; }", rule, "namespace");
    }
}

#[test]
fn defer_layout_needs_the_right_method() {
    let program = |use_site: &str| {
        format!(
            concat!(
                "template<class E> struct Bag {{}}; template<class E> struct Bag<E*> {{ int32 total() {{ defer {{\n",
                "[[packed]] int32 cost = 1; }} return 0; }} }}; void main() {{ {} }}"
            ),
            use_site
        )
    };
    let cli = Cli::new();
    cli.accepted(&[
        &program("Bag<int32*> first; bool ok = noexcept(first.total());"),
        &program("Bag<int32*> first; if constexpr (false) { first.total(); }"),
        &program("Bag<int32*> first; { return; } first.total();"),
    ]);
    for bad in [
        program("Bag<int32*> first; first.total();"),
        program("Bag<int32*> first;"),
        program("Bag<int32*> first; std::vector<int32> xs; xs.total();").replace("total", "size"),
    ] {
        required(&bad, &bad.replace("[[packed]]", ""), "declaration", "statement");
    }
}

#[test]
fn same_line_operator_and_field_choice() {
    let cli = Cli::new();
    let source = concat!(
        "bool test = true; int32 small(int32 x) { return x; } int64 wide(int64 x) { return x; }\n",
        "#line 14 \"item.em\"\n",
        "struct Row { int32 x = []() -> int32 { auto cb = test ? small : wide; return 0; }(); };\n",
        "#line 2 \"user.em\"\nvoid main() {\n",
        "#line 14 \"item.em\"\n",
        "if constexpr (sizeof(int32) > 4) { struct A { int32 operator!(int32 n); }; }\n",
        "#line 6 \"user.em\"\nint32 n = 0;\n",
        "#line 14 \"item.em\"\n",
        "missing_count = n; match (1) { 1 => { struct B { int32 operator!(int32 n); }; }, _ => {} }; }"
    );
    for mode in MODES {
        let pair = cli.diagnostics(&[mode, &["--allow", "missing_count"]].concat(), source, 1);
        assert_eq!(pair.len(), 2, "{pair:?}");
        assert_eq!(pair[0]["rule"], "declaration");
        assert_eq!(pair[1]["rule"], "operand");
        assert_eq!(cli.diagnostics(&[mode, &["--skip", "undeclared"]].concat(), source, 1), pair);
        let all = cli.diagnostics(mode, source, 1);
        assert_eq!(all.len(), 3, "{all:?}");
        assert!(all.iter().all(|d| d["file"] == "item.em" && d["line"] == 14 && d["severity"] == "error"));
        assert!(pair.iter().all(|d| all.contains(d)));
        assert_eq!(cli.diagnostics(&[mode, &["--allow", "missing_length"]].concat(), source, 1), all);
        let fixed = source.replace("!(int32 n)", "!()").replace(": wide", ": small").replace("missing_count", "n");
        cli.diagnostics(mode, &fixed, 0);
    }
}

#[test]
fn defer_layout_needs_plain_primary() {
    let cli = Cli::new();
    let source = concat!(
        "template<class U> concept Never = false; template<class V> struct Bag {}; ",
        "template<class E> struct Bag<E*> { int32 total() { defer {\n",
        "[[packed]] int32 cost = 1; } return 0; } }; void main() { Bag<float64*> row; row.total(); }"
    );
    for head in ["<Never V>", "<class V> requires Never<V>", "<std::integral V>", "<int64 V>", "<class... V>"] {
        let quiet = source.replace("<class V>", head);
        for mode in MODES {
            cli.diagnostics(mode, &quiet, 0);
            cli.diagnostics(&[mode, &["--rules", "declaration"]].concat(), &quiet, 0);
        }
    }
    cli.accepted(&[
        &source.replace("class E", "Never E"),
        &source.replace("row.total();", "bool ok = noexcept(row.total());"),
    ]);
    for mode in MODES {
        cli.lint(mode, &source.replace("row.total();", ""), error("declaration"));
    }
    required(source, &source.replace("[[packed]]", ""), "declaration", "statement");
}

#[test]
fn same_line_operator_activation_order() {
    let cli = Cli::new();
    let ordinary = "void a() { struct First { int32 operator!(int32 x); }; }";
    let branch = "void b() { if constexpr (sizeof(int64) > 4) { struct Second { int32 operator!(int32 x); }; } }";
    let peer = "void main() { missing(); }";
    for mode in MODES {
        let name = cli.diagnostics(mode, peer, 1);
        let only = cli.diagnostics(&[mode, &["--rules", "declaration"]].concat(), &format!("{branch} {peer}"), 1);
        assert_eq!(only.len(), 1);
        assert_eq!(only[0]["rule"], "declaration");
        assert_eq!(cli.diagnostics(mode, &format!("{ordinary} {peer}"), 1), name);
        for (first, second) in [(ordinary, branch), (branch, ordinary)] {
            let source = format!("{first} {second} {peer}");
            let both = cli.diagnostics(mode, &source, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            assert!(both.contains(&only[0]) && both.contains(&name[0]));
            assert_eq!(cli.diagnostics(&[mode, &["--allow", "missing"]].concat(), &source, 1), only);
            assert_eq!(cli.diagnostics(&[mode, &["--allow", "other"]].concat(), &source, 1), both);
            assert_eq!(cli.diagnostics(&[mode, &["--skip", "declaration"]].concat(), &source, 1), name);
            assert_eq!(cli.diagnostics(&[mode, &["--rules", "declaration"]].concat(), &source, 1), only);
            let mapped = format!(
                "#line 8 \"row.em\"\n{first}\n#line 11 \"box.em\"\nint32 i;\n#line 8 \"row.em\"\n{second} {peer}"
            );
            let found = cli.diagnostics(mode, &mapped, 1);
            assert_eq!(found.len(), 2, "{found:?}");
            assert!(found.iter().all(|d| d["file"] == "row.em" && d["line"] == 8));
        }
    }
}

#[test]
fn partial_demand_excludes_overridden_method() {
    let cli = Cli::new();
    let header = concat!(
        "template<class T> struct Bag {}; template<class E> struct Bag<E*> { ",
        "int32 total() { defer { [[packed]] int32 cost = 1; } return 0; } }; ",
        "template<> int32 Bag<int32*>::total() { return 5; } "
    );
    let called = "void main() { Bag<int32*> row; row.total(); }";
    let other = "void read() { Bag<int64*> row; row.total(); }";
    for mode in MODES {
        for args in [mode.to_vec(), [mode, &["--rules", "declaration"]].concat()] {
            cli.lint(&args, &format!("{header}{called}"), Expect::default());
            for callers in [format!("{called} {other}"), format!("{other} {called}")] {
                cli.lint(&args, &format!("{header}{callers}"), error("declaration"));
            }
        }
    }
}

#[test]
fn default_local_method_reference() {
    let source = "void prepare() { struct Point {\nvoid move(int32& distance = 3) {} }; }";
    required(source, &source.replace("int32&", "int32&&"), "const", "temporary");
    Cli::new().accepted(&[
        &source.replace("int32&", "const int32&"),
        &source.replace("int32&", "int32* const&"),
        &source.replace("int32&", "int32"),
        &format!("int32 _units(int32 n) {{ return n; }} {}", source.replace("3)", "3_units)")),
    ]);
}

#[test]
fn default_reference_after_exit() {
    let cli = Cli::new();
    let local = "struct Point { void move(int32& distance = 3) {} };";
    let head = "[[noreturn]] void stop_now() { throw 1; }";
    for mode in MODES {
        for args in [mode.to_vec(), [mode, &["--rules", "const"]].concat()] {
            for exit in
                ["{ return; }", "return;", "{ throw 2; }", "if (true) return;", "while (true) {}", "stop_now();"]
            {
                let source = format!("{head} void main() {{ {exit} {local} }}");
                cli.lint(&args, &source, Expect::default());
                let active = format!("void prepare() {{ {local} }}\n");
                for program in [format!("{active}{source}"), format!("{source}\n{active}")] {
                    let report = cli.lint(&args, &program, error("const"));
                    let expected = if program.starts_with(&active) { 1 } else { 2 };
                    assert_eq!(report["findings"][0]["line"], expected, "{program}");
                }
            }
        }
        let live = format!("void main() {{ if (false) return; {local} }}");
        cli.lint(mode, &live, error("const"));
        cli.lint(&[mode, &["--skip", "const"]].concat(), &live, Expect::default());
        cli.lint(mode, &format!("void main() {{ if constexpr (false) {{ {local} }} }}"), Expect::default());
    }
}

#[test]
fn default_parameter_passed_to_call() {
    let source = "void prepare(int32 length,\nint32 width = adjust(length)) {}";
    required(source, &source.replace("adjust(length)", "adjust(2)"), "declaration", "parameter `length`");
    Cli::new().accepted(&[
        &source.replace("adjust(length)", "sizeof(length)"),
        &source.replace("void prepare(int32 length", "template<class T> void prepare(T length"),
    ]);
}

#[test]
fn default_argument_conversion_at_omission() {
    let source = concat!(
        "int64 scale(int64 factor) { return factor; }\n",
        "int64 width(int64 size = (scale(\"px\"), 1)) { return size; } int64 main() { return width(); }"
    );
    required(source, &source.replace("\"px\"", "2"), "call-type", "`scale`");
    let cli = Cli::new();
    for body in [
        "return width(2);",
        "return 1; width();",
        "{ return 1; } width();",
        "if constexpr (false) { width(); } return 0;",
        "auto ok = noexcept(width()); return 0;",
        "auto width = [] { return 4; }; return width();",
    ] {
        cli.accepted(&[&source.replace("return width();", body)]);
    }
    cli.accepted(&[&format!("int64 scale(const char* s) {{ return 1; }} {source}")]);
}

#[test]
fn default_explicit_inner_call() {
    let source = "void paint(int64 n =\n(absent<4>(2), 3)) {} void main() { paint(); }";
    required(source, &source.replace("paint();", "paint(2);"), "undeclared", "`absent`");
    let cli = Cli::new();
    cli.accepted(&[
        &source.replace("paint();", ""),
        &source.replace("paint();", "{ return; } paint();"),
        &format!("template<int32 N> int32 absent(int32 a) {{ return N; }} {source}"),
    ]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "absent"]].concat(), source, Expect::default());
    }
}

#[test]
fn default_inner_call_once() {
    let cli = Cli::new();
    for mode in MODES {
        for callee in ["absent", "absent<3>"] {
            let head = format!("void draw(int64 n = ({callee}(3), 4)) {{}}");
            let source = format!("{head} void main() {{ draw(); }}");
            for args in
                [mode.to_vec(), [mode, &["--rules", "undeclared"]].concat(), [mode, &["--allow", "draw"]].concat()]
            {
                for text in [&source, &source.replace("draw();", "draw(); draw();")] {
                    let report = cli.lint(&args, text, error("undeclared"));
                    assert_eq!(report["diagnostics"].as_array().unwrap().len(), 1, "{report}");
                    assert!(report["diagnostics"][0]["message"].as_str().unwrap().contains("absent"));
                }
            }
            cli.lint(&[mode, &["--skip", "undeclared"]].concat(), &source, Expect::default());
            cli.lint(&[mode, &["--allow", "absent"]].concat(), &source, Expect::default());
            cli.lint(mode, &source.replace("draw();", "draw(1);"), Expect::default());
            let peer = source.replace("draw();", "unrelated(); draw();");
            let both = cli.diagnostics(mode, &peer, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            for name in ["absent", "unrelated"] {
                assert!(both.iter().any(|d| d["message"].as_str().unwrap().contains(name)));
                cli.lint(&[mode, &["--allow", name]].concat(), &peer, error("undeclared"));
            }
        }
    }
}

#[test]
fn default_partial_omission() {
    let source = concat!(
        "int64 scale(int64 factor) { return factor; }\n",
        "void draw(int32 rows, int64 size = (scale(\"px\"), 1)) {} void main() { draw(2); }"
    );
    required(source, &source.replace("draw(2);", "draw(2, 1);"), "call-type", "`scale`");
    Cli::new().accepted(&[
        &source.replace("draw(2);", ""),
        &source.replace("draw(2);", "if (true) return; draw(2);"),
        &source.replace("draw(2);", "auto ok = noexcept(draw(2));"),
        &format!("int32 _units(int32 n) {{ return n; }} {}", source.replace("draw(2);", "draw(2_units);")),
    ]);
}

#[test]
fn default_argument_member_at_omission() {
    let source = concat!(
        "struct Span { int32 size = 1; }; int32 scale(int32 n) { return n; }\n",
        "void align(int64 n = scale(Span().length)) {} void render_row() { align(); }"
    );
    required(source, &source.replace("length", "size"), "member", "`length`");
    for body in ["", "align(1);", "return; align();", "while (true) {} align();"] {
        Cli::new().accepted(&[&source.replace("align();", body)]);
    }
}

#[test]
fn default_operand_at_omission() {
    for (declarations, value, message) in [
        ("int64 rows = 1;", "*rows", "not a pointer"),
        ("int64 rows = 1;", "rows * *3", "not a pointer"),
        ("int64 rows;", "rows == \"full\"", "cannot compare"),
        ("void clear_rows() {}", "true ? clear_rows() : 1", "no common type"),
    ] {
        let source =
            format!("{declarations}\nint64 area(int64 n = {value}) {{ return n; }} int64 main() {{ return area(); }}");
        required(&source, &source.replace(value, "2"), "operand", message);
        Cli::new().accepted(&[&source.replace("area();", "area(2);")]);
    }
}

#[test]
fn default_name_at_omission() {
    let cli = Cli::new();
    let source = "void render_row() { align(); }";
    let head = "\nvoid align(int64 n = true ? 3 : missing_width) {}";
    let broken = format!("{head} {source}");
    required(&broken, &broken.replace("missing_width", "5"), "undeclared", "`missing_width`");
    cli.accepted(&[head, &broken.replace("align();", "align(1);"), &format!("int32 missing_width = 1;{broken}")]);
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "missing_width"]].concat(), &broken, Expect::default());
        cli.lint(&[mode, &["--allow", "n"]].concat(), &broken, error("undeclared"));
    }
}

#[test]
fn default_capture_at_omission() {
    let source = "void draw() { int32 width = 1;\nauto calc = [](int32 n = width) { return n; }; calc(); }";
    required(source, &source.replace("n = width", "n = 1"), "scope", "`width`");
    for body in ["", "calc(1);", "return; calc();", "{ auto calc = [] {}; calc(); }"] {
        Cli::new().accepted(&[&source.replace("calc();", body)]);
    }
}

#[test]
fn default_capture_storage() {
    for (local, body) in [
        ("constexpr int32& size = count;", "return size;"),
        ("constexpr auto& size = count;", "return size;"),
        ("const int32 size = 2;", "auto address = &size;"),
        ("int32 size = 2;", "{ int32 size = 4; } return size;"),
        ("int32 size = 2;", "enum { size = 3 }; return size;"),
        ("int32 size = 2;", "int32 sum = 0; enum { size = 3 }; sum += size; return sum;"),
    ] {
        let source = format!("int32 count = 4; void draw() {{ {local}\nauto read = [] {{ {body} }}; read(); }}");
        required(&source, &source.replace("[]", "[&]"), "scope", "`size` is not captured");
    }
    Cli::new().accepted(&[
        "void draw() { const int32 size = 2; auto read = [] { return size; }; read(); }",
        "void draw() { int32 size = 2; auto read = [] { int32 size = 4; return size; }; read(); }",
        "void draw() { int32 size = 2; auto read = [] { enum { size = 4 }; return 1; }; read(); }",
        "void draw() { int32 size = 2; auto read = [n = size] { return n; }; read(); }",
        "void draw() { static const int32 size = 2; auto read = [] { auto p = &size; }; read(); }",
        "void draw() { const int32 size = 2; auto read = [] { { int32 size = 4; } return size; }; read(); }",
        "void draw() { const int32 size = 2; auto read = [] { auto p = &size; }; return; read(); }",
        "void draw() { const int32 size = 2; auto read = [] { auto p = &size; }; bool ok = noexcept(read()); }",
        "void draw() { int32 size = 2; auto read = [] { { int32 size = 4; return size; } }; read(); }",
        "int32 count = 1; void draw() { constexpr auto& size = count; auto read = [size] { return size; }; read(); }",
        "int32 count = 1; void draw() { constexpr auto& size = count; auto read = [] { return size; }; }",
        "int32 size = 2; void draw() { { int32 size = 4; } auto read = [] { return size; }; read(); }",
    ]);
}

#[test]
fn default_same_line() {
    let cli = Cli::new();
    let head = "int64 scale(int64 n) { return n; } void draw(int64 n = (scale(\"px\"), 1)) {}";
    for mode in MODES {
        for body in ["draw(); missing_width = 1;", "missing_width = 1; draw();"] {
            let source = format!("{head} void main() {{ {body} }}");
            let items = cli.diagnostics(mode, &source, 1);
            assert_eq!(items.len(), 2, "{items:?}");
            for rule in ["undeclared", "call-type"] {
                assert!(items.iter().any(|d| d["rule"] == rule && d["line"] == 1 && d["severity"] == "error"));
                cli.lint(&[mode, &["--rules", rule]].concat(), &source, error(rule));
            }
            cli.lint(&[mode, &["--allow", "missing_width"]].concat(), &source, error("call-type"));
        }
    }
}

#[test]
fn same_line_capture_template_peers() {
    let cli = Cli::new();
    let head = "int32 total = 1; template<class T> int32 number(T x) { return x; }";
    let capture = "auto f = [&d = -total]() { return d; };";
    let peer = "auto v = number(\"x\");";
    for mode in MODES {
        let selected = [mode, &["--rules", "scope,template"]].concat();
        for (a, b) in [(capture, peer), (peer, capture)] {
            let source = format!("{head}\nvoid main() {{ {a} {b} }}");
            let both = cli.diagnostics(&selected, &source, 1);
            assert_eq!(both.len(), 2, "{mode:?} {source} {both:?}");
            for rule in ["scope", "template"] {
                let only = cli.lint(&[mode, &["--rules", rule]].concat(), &source, error(rule));
                assert!(both.contains(&only["diagnostics"][0]));
            }
            let all = cli.diagnostics(mode, &source, 1);
            let skipped = cli.diagnostics(&[mode, &["--skip", "scope"]].concat(), &source, 1);
            assert_eq!(all.len(), 3);
            assert_eq!(skipped.len(), 2);
            assert!(skipped.iter().all(|d| all.contains(d)));
            let severity = if mode.is_empty() { "warning" } else { "error" };
            assert!(all.iter().any(|d| d["rule"] == "template" && d["severity"] == severity));
            cli.lint(mode, &source.replace("&d", "d").replace("\"x\"", "1"), Expect::default());
        }
        for (a, b) in [("run", "main"), ("main", "run")] {
            let source = format!("{head}\n#line 7 \"both.em\"\nvoid {a}() {{ {capture} }}\n#line 3 \"other.em\"\nint32 i;\n#line 7 \"both.em\"\nvoid {b}() {{ {capture} {peer} }}");
            let both = cli.diagnostics(&selected, &source, 1);
            assert_eq!(both.len(), 2, "{source} {both:?}");
            assert!(both.iter().all(|d| d["file"] == "both.em" && d["line"] == 7));
            for mixed in
                [source.replacen("-total", "1", 1), source.replace("-total", "1").replacen("&d = 1", "&d = -total", 1)]
            {
                cli.lint(&selected, &mixed, error("scope"));
            }
        }
        for body in
            [format!("{capture} {{ {peer} }}"), format!("{}, v = number(\"x\");", capture.trim_end_matches(';'))]
        {
            let source = format!("{head}\nvoid main() {{ {body} }}");
            cli.lint(&[mode, &["--rules", "template"]].concat(), &source, error("template"));
            cli.lint(&selected, &source, error("scope"));
        }
    }
}

#[test]
fn same_line_template_in_another_function() {
    let cli = Cli::new();
    let template = "template<class T> int32 number(T item) { return item; }";
    let peer = "void main() { auto n = number(\"text\"); }";
    for (head, body, rule) in [
        ("std::string title;", "Sleep(title); Sleep(title);", "call-type"),
        ("std::string title;", "format(title);", "constant"),
        ("int32 read_one(char* input) { return 1; }", "read_one(\"x\");", "const"),
        ("std::vector<std::string> items;", "std::accumulate(items.begin(), items.end(), 0);", "convert"),
        ("", "std::map<int32,int32> m; for (auto [id, n] : m) { std::string title = id; }", "convert"),
        ("", "auto (index, width) = std::make_tuple(7, 4.5); println(std::format(\"{}\", index));", "call-type"),
        ("template<class T> struct Packet { T data; };", "int64 k = 1; auto& entry = Packet{k}.data;", "const"),
    ] {
        let other = format!("void check() {{ {body} }}");
        for (a, b) in [(peer, other.as_str()), (other.as_str(), peer)] {
            let source = format!("{template} {head}\n{a} {b}");
            for mode in MODES {
                let rules = format!("{rule},template");
                let both = cli.diagnostics(&[mode, &["--rules", &rules]].concat(), &source, 1);
                assert_eq!(both.len(), 2, "{source} {both:?}");
                for name in [rule, "template"] {
                    assert!(both.iter().any(|d| d["rule"] == name && d["line"] == 2 && d["severity"] == "error"));
                }
            }
        }
    }
}

#[test]
fn same_line_propagated_inference() {
    let cli = Cli::new();
    let setter = concat!(
        "template<class T> int64 count_one(T item) { return 1; } ",
        "struct Counter { int64 current; property int64 count { get { return current; } ",
        "set { int64 v = value; current = v;\ncount_one(v); } } };"
    );
    let default = "void prepare(int32 length,\nint32 width = adjust(length)) {}";
    for mode in MODES {
        for (declaration, rule) in [(setter, "call-type"), (default, "declaration")] {
            let source = format!("{declaration} void main() {{ static_assert(false); }}");
            let rules = format!("{rule},inference");
            let both = cli.diagnostics(&[mode, &["--rules", &rules]].concat(), &source, 1);
            assert_eq!(both.len(), 2, "{source} {both:?}");
            for name in [rule, "inference"] {
                assert!(both.iter().any(|d| d["rule"] == name && d["line"] == 2 && d["severity"] == "error"));
            }
            let all = cli.diagnostics(mode, &source, 1);
            assert!(all.iter().any(|d| d["rule"] == "constant"));
            assert!(!all.iter().any(|d| d["rule"] == "inference"));
        }
    }
}

fn mapped_peers(head: &str, site: &str, rule: &str, other: &str, peer: &str) {
    let cli = Cli::new();
    let map = "\n#line 13 \"pair.em\"\n";
    for mode in MODES {
        for (a, b, sep) in [(site, peer, " "), (peer, site, " "), (site, peer, map), (peer, site, map)] {
            let source = format!("{head}{map}{a}{sep}{b}");
            let rules = format!("{other},{rule}");
            let selected = [mode, &["--rules", &rules]].concat();
            let both = cli.diagnostics(&selected, &source, 1);
            assert_eq!(both.len(), 2, "{mode:?} {source} {both:?}");
            assert!(both.iter().all(|d| d["file"] == "pair.em" && d["line"] == 13 && d["severity"] == "error"));
            for name in [rule, other] {
                let one = cli.lint(&[mode, &["--rules", name]].concat(), &source, error(name));
                assert!(both.contains(&one["diagnostics"][0]));
            }
        }
    }
}

#[test]
fn same_line_indirect_conversions() {
    let template = "template<class T> int32 number(T item) { return item; }";
    let peer = "void main() { auto n = number(\"text\"); }";
    for (decl, body) in [
        ("", "auto send = [](std::optional<std::string> y) {}; send(\"input\");"),
        ("void take(std::variant<int32, std::string> y) {}", "auto send = take; send(1);"),
        ("struct Store { void operator()(std::variant<int32, std::string> y) {} };", "Store send; send(1);"),
    ] {
        let head = format!("{template} {decl}");
        let site = format!("void run() {{ {body} }}");
        mapped_peers(&head, &site, "call-type", "template", peer);
        let cli = Cli::new();
        for mode in MODES {
            let source = format!("{head}\n{site} {peer}");
            let all = cli.diagnostics(mode, &source, 1);
            let rest = cli.diagnostics(&[mode, &["--skip", "call-type"]].concat(), &source, 1);
            let severity = if mode.is_empty() { "warning" } else { "error" };
            assert!(rest.iter().any(|d| d["rule"] == "template" && d["severity"] == severity));
            assert_eq!(rest, all.into_iter().filter(|d| d["rule"] != "call-type").collect::<Vec<_>>());
        }
    }
}

#[test]
fn same_line_shared_constructor_sites() {
    let template = "template<class T> int32 number(T item) { return item; }";
    let peer = "void main() { auto n = number(\"text\"); }";
    let label = "struct Label { Label(const std::string& name) {} };";
    let fold = "template<class... Ts> void append(std::vector<int32>& v, Ts... x) { (v.push_back(x), ...); }";
    let other = "struct Row { Row(int32 n) {} }; void init() { auto row = std::make_shared<Row>(3); }";
    for head in [
        "struct Label { int32 n; template<class V> Label(V&& x) : n(0) {} };".to_string(),
        "struct Base { Base(const std::string& s) {} }; struct Label : Base { using Base::Base; };".to_string(),
        format!("{label} {other}"),
        format!("{label} {fold}"),
    ] {
        let call = "void draw() { auto v = std::make_shared<Label>(\"text\"); }";
        mapped_peers(&format!("{template} {head}"), call, "call-type", "template", peer);
    }
    let paired = "struct Label { Label(const std::string& s, int32 n) {} }; void init(const std::string& text, int32 n) { auto e = std::make_shared<Label>(text, n); }";
    let call = "void draw() { auto v = std::make_shared<Label>(\"text\", 3); }";
    mapped_peers(&format!("{template} {paired}"), call, "call-type", "template", peer);
}

const ASSERTION: &str = "void main() { static_assert(false); }";

#[test]
fn same_line_template_heads() {
    let pack = "template<class... Params> int32 count(Params values) { return 1; } void run() { count(3); }";
    mapped_peers("", pack, "declaration", "inference", ASSERTION);
    for head in [
        "template<class X> using Alias = missing_box<X>;",
        "template<class X> using Alias = std::missing_box<X>;",
        "template<class X> struct Box<std::missing_box<X>> {};",
    ] {
        mapped_peers("template<class T> struct Box {};", head, "undeclared", "inference", ASSERTION);
    }
    let cli = Cli::new();
    for mode in MODES {
        let source = format!("{pack} {ASSERTION}");
        let all = cli.diagnostics(mode, &source, 1);
        assert_eq!(all.len(), 2);
        assert!(all.iter().any(|d| d["rule"] == "constant"));
        assert!(!all.iter().any(|d| d["rule"] == "inference"));
        let idle = source.replace("count(3);", "");
        cli.lint(mode, &idle, error("constant"));
        cli.lint(&[mode, &["--rules", "declaration,inference"]].concat(), &idle, error("inference"));
    }
}

#[test]
fn concept_order_selection() {
    let cli = Cli::new();
    let after = "template<class T> concept Ready = true;";
    for before in [
        "template<class X> concept Useful = Ready<X>;",
        "template<class X> requires Ready<X> X fetch(X a) { return a; }",
    ] {
        let source = format!("{before} {after} void main() {{}}");
        for mode in MODES {
            let selected = [mode, &["--rules", "order"]].concat();
            let issue = cli.lint(&selected, &source, error("order"));
            let both = cli.lint(&[mode, &["--rules", "order,undeclared"]].concat(), &source, error("order"));
            assert_eq!(both["diagnostics"], issue["diagnostics"]);
            cli.lint(&selected, &format!("{after}\n{before}"), Expect::default());
            cli.lint(&[mode, &["--skip", "order"]].concat(), &source, Expect::default());
            cli.lint(&[mode, &["--rules", "undeclared"]].concat(), &source, Expect::default());
        }
        mapped_peers("", &format!("{before} {after}"), "order", "inference", ASSERTION);
    }
}

#[test]
fn same_line_nested_default() {
    let head = "int32 adjust(int32 x) { return x; } template<class T> struct Cell { T data; };";
    let field = "template<> struct Cell<int32> { int32 n = adjust(1, 2); };";
    for object in ["Cell<Cell<int32>> rows;", "void build() { Cell<Cell<int32>> rows; }"] {
        mapped_peers(head, &format!("{field} {object}"), "arity", "inference", ASSERTION);
    }
}

#[test]
fn same_line_implicit_instances() {
    let head = "struct Item { int64 tag; };";
    for (method, use_site) in [
        ("Item* operator->() { T x; x.missing(); return nullptr; }", "v->tag;"),
        ("operator std::string() { T x; x.missing(); return \"text\"; }", "std::string s = v;"),
        ("explicit operator bool() { T x; x.missing(); return true; }", "if (v) {}"),
    ] {
        let site = format!("template<class T> struct View {{ {method} }}; void show() {{ View<Item> v; {use_site} }}");
        mapped_peers(head, &site, "member", "inference", ASSERTION);
    }
    let eq = "template<class T> bool operator==(T x, int32 n) { x.missing(); return true; }";
    let site = format!("{eq} void show() {{ Item x; x == 2; }}");
    mapped_peers(head, &site, "member", "inference", ASSERTION);
    let cli = Cli::new();
    let repeat = "auto y = Item{}; y.missing();";
    for mode in MODES {
        let selected = [mode, &["--rules", "member,inference"]].concat();
        for (a, b) in [(site.as_str(), ASSERTION), (ASSERTION, site.as_str())] {
            let source = format!("{head} {a} {b}");
            let both = cli.diagnostics(&selected, &source, 1);
            let known = source.replace("static_assert", &format!("{repeat} static_assert"));
            assert_eq!(cli.diagnostics(&selected, &known, 1), both);
            for other in [format!("void run() {{ {repeat} }}"), format!("void run() {{ {{ {repeat} }} }}")] {
                for mixed in [format!("{head} {other} {a} {b}"), format!("{source} {other}")] {
                    cli.lint(&selected, &mixed, error("member"));
                }
            }
        }
    }
}

#[test]
fn same_line_selected_operations() {
    let encoder = "template<class T> struct Encoder; template<> struct Encoder<int64> { static int64 encode(int64 x) { return x; } };";
    for site in [
        "void run() { Encoder<int64>::missing(2); }",
        "using Code = Encoder<bool>; void run() { Code::encode(true); }",
        "template<class X> int64 save(const X& x) { return Encoder<X>::encode(x); } void run() { int64 n = save(true); }",
    ] {
        mapped_peers(encoder, site, "undeclared", "inference", ASSERTION);
    }
    let head = "template<class T> T echo_value(T x) { return x; }";
    for query in ["int64 n = sizeof", "auto& n = typeid"] {
        let site = format!("void inspect() {{ {query}(1 + echo_value<lost_type>(2)); }}");
        mapped_peers(head, &site, "undeclared", "inference", ASSERTION);
    }
}

#[test]
fn same_line_range_sources() {
    let head = "struct Item { int64 n; }; template<class T> bool equal_size(const T& x, const T& y) { return true; }";
    let site = "struct Range { void visit() { for (auto& row : rows) { equal_size(row.size(), row.size()); } } std::deque<Item> rows[3]; };";
    mapped_peers(head, site, "call-type", "inference", ASSERTION);
    let binding = "void run() { struct Entry { const char* label; int64 n; }; const Entry entries[] = {{\"a\", 1}}; for (const auto& [label, n] : entries) { println(std::format(\"{}\", label)); } }";
    mapped_peers("", binding, "call-type", "inference", ASSERTION);
}

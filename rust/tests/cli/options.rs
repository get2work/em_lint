use super::*;

#[test]
fn deep_instantiates_the_called_template() {
    let cli = Cli::new();
    let source = concat!(
        "template<typename T> int32 number(T v) { return v; }\n",
        "void demo() { auto n = number(\"text\"); }\n"
    );
    let auto = cli.lint(&[], source, Expect { warning: Some("template:"), ..error("return") });
    assert_eq!(auto["analysis"]["mode"], "auto");
    assert_eq!(auto["analysis"]["performed"], true);
    let summary = |ds: &[Value]| ds.iter().map(|d| json!([d["rule"], d["severity"]])).collect::<Vec<_>>();
    assert_eq!(
        summary(auto["diagnostics"].as_array().unwrap()),
        [json!(["return", "error"]), json!(["template", "warning"])]
    );
    let deep = cli.diagnostics(&["--deep"], &entry(source), 1);
    assert_eq!(summary(&deep), [json!(["return", "error"]), json!(["template", "error"])]);
    let report = cli.lint(&["--rules", "template"], source, error("template"));
    assert_eq!(report["analysis"]["mode"], "deep");
    let mut finding = report["findings"][0].clone();
    finding["severity"] = json!("error");
    finding["confidence"] = json!("medium");
    assert_eq!(report["diagnostics"], json!([finding]));
    let fixed = cli.lint(&["--deep"], &source.replace("\"text\"", "42"), Expect::default());
    let analysis = &fixed["analysis"];
    assert_eq!(analysis["performed"], true);
    for key in ["inferred", "instantiated", "resolved"] {
        assert!(analysis[key].as_u64().unwrap() > 0);
    }
    assert_eq!(analysis["unresolved"], 0);
}

#[test]
fn auto_keeps_blocking_error_when_semantic_rule_overlaps() {
    let cli = Cli::new();
    let report = cli.lint(&[], "void need(int32 n) {}\nvoid demo() { need(); }\n", error("arity"));
    assert_eq!(report["analysis"]["performed"], true);
    assert_eq!(report["diagnostics"][0]["severity"], "error");
}

#[test]
fn define_selects_branch_without_enabling_deep() {
    let cli = Cli::new();
    let source = "#if DEBUG\nvoid demo() { chart_hook(); }\n#else\nvoid demo() {}\n#endif\n";
    cli.lint(&[], source, Expect::default());
    let report = cli.lint(&["-DDEBUG=1"], source, error("undeclared"));
    assert_eq!(report["analysis"]["mode"], "auto");
    cli.lint(&["--deep", "-DDEBUG=1"], source, error("undeclared"));
}

#[test]
fn active_macro_and_mapped_line() {
    let cli = Cli::new();
    let source = r#"#define BROKEN 1
#if BROKEN
#define VALUES 1 2
#else
#define VALUES 1, 2
#endif
#line 41 "table.em"
const int32 numbers[] = { VALUES };
"#;
    for mode in MODES {
        let report = cli.lint(mode, source, error("separator"));
        assert_eq!(report["findings"][0]["file"], "table.em");
        assert_eq!(report["findings"][0]["line"], 41);
        cli.lint(mode, &source.replace("BROKEN 1", "BROKEN 0"), Expect::default());
    }
}

#[test]
fn missing_then_guarded_include() {
    let cli = Cli::new();
    cli.write(
        "main.em",
        concat!(
            "#include \"part.em\"\n#include \"part.em\"\n",
            "void main() { println(std::format(\"{}\", answer())); }\n"
        ),
    );
    for mode in MODES {
        cli.main_file(mode, problem("part.em"));
    }
    let body = "int32 answer() { return 42; }\n";
    cli.write("part.em", body);
    for mode in MODES {
        let report = cli.main_file(mode, error("redeclared"));
        assert_eq!(report["findings"][0]["file"], "part.em");
        assert_eq!(report["findings"][0]["line"], 1);
    }
    let definitions = || cli.cli(&["-E", "main.em"], "", 0).stdout.matches("int32 answer(").count();
    assert_eq!(definitions(), 2);
    for guarded in [format!("#pragma once\n{body}"), format!("#ifndef PART_EM\n#define PART_EM\n{body}#endif\n")] {
        cli.write("part.em", &guarded);
        assert_eq!(definitions(), 1);
        for mode in MODES {
            assert_eq!(cli.main_file(mode, Expect::default())["files"], 2);
        }
    }
}

#[test]
fn repeated_uninitialized_global() {
    let cli = Cli::new();
    let include = "#include \"part.em\"\n";
    cli.write("main.em", &include.repeat(2));
    for (header, name) in [
        ("int32 counter;", "counter"),
        ("std::vector<int32> items;", "items"),
        ("namespace util {\n  int32 counter;\n}", "counter"),
        ("struct S { int32 x; };", "struct/class 'S'"),
        ("class C {\n  int32 x;\n};", "struct/class 'C'"),
        ("enum E { A, B };", "struct/class 'E'"),
    ] {
        let line = if header.contains("namespace") { 2 } else { 1 };
        for mode in MODES {
            cli.write("part.em", &format!("{header}\n"));
            let report = cli.main_file(mode, error("redeclared"));
            let f = &report["findings"][0];
            assert_eq!(f["file"], "part.em");
            assert_eq!(f["line"], line);
            assert_eq!(f["message"], format!("redefinition of {name} (first declared at part.em:{line})"));
            cli.write("part.em", &format!("#pragma once\n{header}\n"));
            cli.main_file(mode, Expect::default());
        }
    }
    for header in
        ["extern int32 counter;", "struct S;", "typedef int32 Count;", "using Count = int32;", "void f(int32 n);"]
    {
        cli.write("part.em", &format!("{header}\n"));
        for mode in MODES {
            assert_eq!(cli.main_file(mode, Expect::default())["findings"], json!([]));
        }
    }
    for header in ["int32 x;", "struct S { int32 x; };"] {
        cli.write("part.em", &format!("{header}\n"));
        for main in [
            format!("namespace A {{\n{include}}}\nnamespace B {{\n{include}}}\n"),
            format!("{include}namespace B {{\n{include}}}\n"),
            format!("namespace A {{\nnamespace B {{\n{include}}}\n}}\nnamespace B {{\n{include}}}\n"),
        ] {
            cli.write("main.em", &main);
            for mode in MODES {
                cli.main_file(mode, Expect::default());
            }
        }
        cli.write("main.em", &format!("namespace A {{\n{include}{include}}}\n"));
        cli.main_file(&[], error("redeclared"));
    }
}

#[test]
fn unsupported_literal_prefixes() {
    let cli = Cli::new();
    for literal in ["u8\"a\"", "U\"a\"", "u'a'", "u8R\"(a)\"", "UR\"(a)\""] {
        let prefix = literal.split(['\'', '"']).next().unwrap();
        let source = format!("void f(){{auto s={literal};}}");
        for mode in MODES {
            let report = cli.lint(mode, &source, error("stmt"));
            assert_eq!(report["diagnostics"].as_array().unwrap().len(), 1);
            let message = report["findings"][0]["message"].as_str().unwrap();
            assert!(message.contains(&format!("`{prefix}`")));
            assert!(message.contains("prefix is not supported"));
        }
    }
    cli.accepted(&[
        r#"void f(){auto s=L"a"; auto r=LR"(a)"; auto q=R"(a)"; auto c=L'a';}"#,
        "#define u \"pre\"\nvoid f(){ std::string s = u\"a\"; }",
    ]);
    let report = cli.lint(&["--deep", "--skip", "stmt"], "void f(){auto s=U\"a\";}", error("undeclared"));
    assert_eq!(report["findings"][0]["message"], "undefined symbol 'U'");
    cli.rejected("stmt", &[("void f(){auto s=UTF\"a\";}", 1, "expected ; got string")]);
}

const HOOK: &str = "void demo() { chart_hook(); }\n";

#[test]
fn unknown_name_is_advisory_without_a_main() {
    let cli = Cli::new();
    for mode in [&[][..], &["--deep"], &["--rules", "undeclared"]] {
        let found = cli.diagnostics(mode, HOOK, 0);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0]["rule"], "undeclared");
        assert_eq!(found[0]["line"], 1);
        assert_eq!(found[0]["message"], "undefined function 'chart_hook'");
        assert_eq!(found[0]["severity"], "warning");
        cli.lint(mode, HOOK, error("undeclared"));
        cli.lint(mode, &format!("import tools;\n{HOOK}"), Expect::default());
    }
    for mode in MODES {
        cli.lint(&[mode, &["--allow", "chart_hook"]].concat(), HOOK, Expect::default());
    }
    let result = cli.cli(&["--quiet", "-"], HOOK, 0);
    assert_eq!(result.stdout, "");
    assert!(result.stderr.contains("warning:"));
    assert!(result.stderr.contains("chart_hook"));
}

#[test]
fn undeclared_import_scope_on_one_line() {
    let cli = Cli::new();
    for mode in [&["--deep"][..], &["--rules", "undeclared"]] {
        for call in ["chart_hook()", "obj.chart_hook()"] {
            let source = format!("void demo(){{ chart_hook(); {{using namespace tools; {call};}} }}\n");
            let report = cli.lint(mode, &source, error("undeclared"));
            assert!(report["findings"][0]["message"].as_str().unwrap().contains("chart_hook"));
        }
    }
}

#[test]
fn text_diagnostics_and_legacy_options() {
    let cli = Cli::new();
    let result = cli.cli(&["--diagnostics", "--quiet", "-"], HOOK, 0);
    assert!(result.stderr.contains("warning [low confidence]: undeclared:"));
    for mode in ["--deep", "--d"] {
        let result = cli.cli(&[mode, "--quiet", "-"], &entry(HOOK), 1);
        assert!(result.stdout.contains("error [medium confidence]: undeclared:"));
        assert_eq!(result.stdout.lines().count(), 1);
    }
    for option in ["--dee", "--di"] {
        cli.lint(&[option], HOOK, problem(option));
    }
}

#[test]
fn main_em_fallback_only_for_lint_input() {
    let cli = Cli::new();
    cli.report(&[], None, problem("choose one input"));
    cli.write("main.em", &entry("void demo() { println(); }\n"));
    assert!(cli.cli(&[], "", 1).stdout.contains("api-arity:"));
    cli.report(&["--deep"], None, error("api-arity"));
    cli.lint(&[], "void demo() {}\n", Expect::default());
    for option in ["--list-rules", "--list-api", "--version", "--self-test"] {
        cli.cli(&[option], "", 0);
    }
}

#[test]
fn list_rules() {
    let cli = Cli::new();
    let listing = cli.cli(&["--list-rules", "--json"], "", 0).json();
    let rules = listing["rules"].as_array().unwrap();
    let text = cli.cli(&["--list-rules"], "", 0).stdout;
    let names: Vec<_> = rules.iter().map(|row| row["name"].as_str().unwrap()).collect();
    assert_eq!(text.lines().map(|line| line.split_whitespace().next().unwrap()).collect::<Vec<_>>(), names);
    let mut seen = std::collections::HashSet::new();
    let default = cli.lint(&[], "void demo() {}\n", Expect::default());
    for row in rules {
        assert!(seen.insert(row["name"].as_str().unwrap()));
        assert!(!row["description"].as_str().unwrap().is_empty());
        assert_eq!(row["default"], true);
        assert_eq!(row["deep_only"], false);
        assert_eq!(row["stdin_bundle"], default["rules"].as_array().unwrap().contains(&row["name"]));
    }
    let rule = |name: &str| rules.iter().find(|row| row["name"] == name).unwrap();
    for name in ["arity", "undeclared"] {
        assert_eq!(rule(name)["default_severity"], "error");
    }
    assert_eq!(rule("pragma")["deep_severity"], "advisory");
    for name in ["inference", "template", "overload"] {
        assert_eq!(rule(name)["default_severity"], "advisory");
        assert_eq!(rule(name)["deep_severity"], "error");
    }
}

#[test]
fn list_api() {
    let cli = Cli::new();
    let listing = cli.cli(&["--list-api", "--json"], "", 0);
    assert_eq!(listing.stderr, "");
    let api = listing.json();
    for kind in ["free", "members"] {
        assert_eq!(api["totals"][kind], api[kind].as_object().unwrap().len());
    }
    assert_eq!(api["free"]["println"], json!([[1, 1]]));
    assert_eq!(api["free"]["register_routine"], json!([[2, 2]]));
    assert_eq!(api["free"]["unregister_routine"], json!([[1, 1]]));
    assert_eq!(api["members"]["std::vector.push_back"], json!([[1, 1]]));
    assert!(cli.cli(&["--list-api"], "", 0).stdout.contains("std::vector.push_back"));
}

#[test]
fn host_arity_catalog() {
    let cli = Cli::new();
    let source = r#"int64 hook(int64 address) {
    cpu_t active = cpu_active();
    return 1;
}
void f(){
    cpu_t cpu = cpu_create();
    uc_prot p = prot_or(uc_prot::read, uc_prot::exec);
    cpu.mem_map(0x10000, 0x1000, p);
    zydis_req_t request;
    request.set_operand_count(2);
    std::vector<uint8> code = zydis_encode(request);
    int64 rc = cpu.start(0x10000, 0x10000 + code.size(), 1000, 0);
    int64 rc2 = cpu.start(0x1000, 0x2000);
    proc_t process = ref_process("notepad.exe");
    cpu_t other = cpu_create_process(process, false);
    int32 v = process.r32(process.base_address() + 0x3C);
    uint32 w = process.__rvm<uint32>(0);
    udp_t u = udp_create();
    u.close();
    ws_t s = ws_connect("ws://127.0.0.1/", 1);
    s.recv();
    bool e = set_thread_priority(highest);
}
"#;
    for (old, new, line) in [
        ("cpu_active()", "cpu_active(0)", 2),
        ("cpu_create();", "cpu_create(1);", 6),
        ("uc_prot::exec)", "uc_prot::exec, uc_prot::read)", 7),
        ("0x1000, p)", "0x1000)", 8),
        ("zydis_encode(request)", "zydis_encode(request, 0)", 11),
        ("0x2000)", "0x2000, 0)", 13),
        ("process, false)", "process)", 15),
        ("r32(process.base_address() + 0x3C)", "r32()", 16),
        ("u.close()", "u.close(1)", 19),
        ("s.recv()", "s.close()", 21),
        ("priority(highest)", "priority()", 22),
    ] {
        cli.check_pair(&source.replace(old, new), source, "api-arity", line);
    }
    cli.lint(&["--deep"], "void f(){ int64 n = render::readback_get(1, 2); }", error("api-arity"));
    let read = source.replace("__rvm<uint32>(0)", "__rvm<uint32>()");
    let title = "int32 title(int32 a, int32 b){ return a; }\nvoid f(){ int32 n = title(1, 2); }\n";
    for fragment in [read.as_str(), title] {
        assert!(cli.diagnostics(&["--deep"], fragment, 0).is_empty());
    }
}

#[test]
fn host_result_chain() {
    let cli = Cli::new();
    let source = r#"void f(){
    bool a = get_key_state(vk::f1).down();
    bool b = get_key_state(0x70).pressed_edge();
    bool c = get_key_state(0x70)
        .released_edge();
    bool d = http_get("http://127.0.0.1/", 1000).ok();
}
"#;
    for (old, new, line) in [
        ("down()", "down(1)", 2),
        ("pressed_edge()", "pressed()", 3),
        (".released_edge()", ".released_edge(1)", 5),
        (".ok()", ".ok(1)", 6),
    ] {
        cli.check_pair(&source.replace(old, new), source, "api-arity", line);
    }
    let report = cli.lint(&[], &source.replace("pressed_edge()", "pressed()"), error("api-arity"));
    assert_eq!(report["findings"][0]["message"], "no method `pressed()` on type `key_state_t`");
    for (chain, message) in [
        ("ref_process(\"a.exe\").r32()", "proc_t.r32() expects 1 argument(s), got 0"),
        ("cpu_create().mem_map(0, 1)", "cpu_t.mem_map() expects 3 argument(s), got 2"),
        ("load_sound(\"a.wav\").play(0.5)", "sound_t.play() expects 3 argument(s), got 1"),
        ("create_menu().add_separator(1)", "menu_t.add_separator() expects 0 argument(s), got 1"),
        ("get_default_layer().promote_to_top(1)", "layer_t.promote_to_top() expects 0 argument(s), got 1"),
    ] {
        let report = cli.lint(&["--deep"], &format!("void f(){{ {chain}; }}"), error("api-arity"));
        assert_eq!(report["findings"][0]["message"], message);
    }
    let shadow = concat!(
        "struct K { bool down(int32 x){ return true; } };\nK get_key_state(int32 a){ K k; return k; }\n",
        "void f(){ bool a = get_key_state(1).down(1); }\n"
    );
    cli.accepted(&[shadow]);
    cli.rejected("member", &[(&shadow.replace("down(1)", "pressed()"), 3, "no method `pressed` on type `K`")]);
}

#[test]
fn macro_before_quote() {
    let cli = Cli::new();
    let source =
        "#define u \"pre\"\n\nint64 main() {\n    std::string s = u\"a\";\n    println(s);\n    return 0;\n}\n";
    let flat = cli.cli(&["-E", "-"], source, 0).stdout;
    assert!(flat.contains("std::string s = \"pre\" \"a\";"));
    assert!(!flat.contains("u\"a\""));
    cli.accepted(&[source, &flat]);
    for define in ["#define u(x) x\n", ""] {
        let broken = source.replace("#define u \"pre\"\n", define);
        assert!(cli.cli(&["-E", "-"], &broken, 0).stdout.contains("u\"a\""));
    }
    let report = cli.lint(&[], &source.replace("#define u \"pre\"\n", ""), error("stmt"));
    assert_eq!(report["findings"][0]["message"], "`u` string prefix is not supported; Enma accepts only L and R");
    let report = cli.lint(&["--deep"], "std::string f() {\n    return u8\"a\";\n}\n", error("stmt"));
    let ds = report["diagnostics"].as_array().unwrap();
    assert_eq!(ds.len(), 1);
    assert_eq!(ds[0]["rule"], "stmt");
    assert_eq!(ds[0]["line"], 2);
}

#[test]
fn small_malformed_input_finishes() {
    let cli = Cli::new();
    let keys: String = (0..12).map(|n| format!("KEY_{n}   // comment\n")).collect();
    for source in ["word         ".repeat(8) + ";\n", "word  ".repeat(24) + "{ }\n", keys + ";\n"] {
        for mode in MODES {
            let args = [&["--json"][..], mode, &["-"]].concat();
            assert_eq!(cli.run(&args, &source, &[0, 1]).json()["complete"], true);
        }
    }
    fn diamond(levels: u32) -> String {
        let mut text = String::from("struct A0 { int32 m; };\n");
        for n in 0..levels {
            text +=
                &format!("struct L{n} : A{n} {{}};\nstruct R{n} : A{n} {{}};\nstruct A{} : L{n}, R{n} {{}};\n", n + 1);
        }
        text + &format!("void f(A{levels} d) {{\n    d.m = 1;\n}}\n")
    }
    let ambiguous = |n: u32| format!("`d.m` is ambiguous - `m` is reachable through both `L{n}` and `R{n}`");
    cli.rejected("member", &[(&diamond(2), 9, &ambiguous(1))]);
    let nested = format!(
        "int64 f(int64 x) {{\n{}{}\n    return 1;\n}}\n",
        "while (true) { if (x) break;\n".repeat(60),
        "}".repeat(60)
    );
    for mode in MODES {
        let ds = cli.diagnostics(mode, &diamond(40), 1);
        assert_eq!(ds.len(), 1);
        assert_eq!(ds[0]["rule"], "member");
        assert_eq!(ds[0]["line"], 123);
        assert_eq!(ds[0]["message"], ambiguous(39));
        assert!(cli.diagnostics(mode, &nested, 0).is_empty());
    }
}

#[test]
fn method_argument_types() {
    let cli = Cli::new();
    let types = concat!(
        "struct s_t { void text(std::string s) { } void cref(const std::string& s) { } void num(int64 n) { } ",
        "void flag(bool b) { } void real(float64 f) { } void ch(char c) { } void ref(int64& n) { } ",
        "void two(int64 a) { } void two(std::string a) { } };\nstruct d_t : s_t { };\n"
    );
    let main = "\nvoid main() {}\n";
    let program = |kind: &str, body: &str| format!("{types}void g() {{ {kind} s; {body} }}\n{main}");
    for kind in ["s_t", "d_t"] {
        for body in [
            "s.text(0);",
            "s.num(1.5);",
            "float64 v = 1.0; s.num(v);",
            "s.num(true);",
            "int64 v = 1; s.flag(v);",
            "int64 v = 1; s.real(v);",
            "std::string v = \"a\"; s.text(v);",
            "s.flag(\"a\");",
            "int64 v = 1; s.two(v);",
            "int64 v = 1; { std::string v = \"a\"; s.text(v); }",
            "int64 v[2]; s.text(\"a\");",
        ] {
            cli.accepted(&[&program(kind, body)]);
        }
        let text = "std::string v = \"a\"; ";
        for (method, before, value, what, want) in [
            ("text", "", "1", "a number", "std::string"),
            ("text", "", "1.5", "a number", "std::string"),
            ("text", "", "true", "`bool`", "std::string"),
            ("text", "", "false", "`bool`", "std::string"),
            ("text", "", "'a'", "`char`", "std::string"),
            ("text", "int64 v = 1; ", "v", "`int64`", "std::string"),
            ("text", "bool v = true; ", "v", "`bool`", "std::string"),
            ("text", "float64 v = 1.0; ", "v", "`float64`", "std::string"),
            ("text", "char v = 'a'; ", "v", "`char`", "std::string"),
            ("cref", "", "1", "a number", "std::string"),
            ("cref", "int64 v = 1; ", "v", "`int64`", "std::string"),
            ("num", "", "\"a\"", "a string literal", "int64"),
            ("ch", "", "\"a\"", "a string literal", "char"),
            ("num", text, "v", "`std::string`", "int64"),
            ("flag", text, "v", "`std::string`", "bool"),
            ("real", text, "v", "`std::string`", "float64"),
            ("ch", text, "v", "`std::string`", "char"),
            ("ref", text, "v", "`std::string`", "int64"),
        ] {
            let source = program(kind, &format!("{before}s.{method}({value});"));
            let message = format!(
                "{kind}.{method}() arg 1: cannot pass {what} where `{want}` is expected (declared at <stdin>:1)"
            );
            cli.rejected("member", &[(&source, 3, &message)]);
        }
    }
    for body in [
        "void g() { if constexpr (false) { s_t s; s.text(1); } }",
        "void g() { if constexpr (false) { d_t s; s.text(1); } }",
        "void g() { if constexpr (false) { d_t s; s.text(); } }",
        "void g() { auto f = [](auto x) { s_t s; s.text(1); }; }",
        "template<typename T> void h(T x) { s_t s; s.text(1); }",
        "template<typename T> struct box_t { T t; void m() { s_t s; s.text(1); } };",
    ] {
        cli.accepted(&[&format!("{types}{body}\n{main}")]);
    }
}

#[test]
fn diagnostic_locations_and_hints() {
    let cli = Cli::new();
    let source = "int32 f(int32 a) {\n    return a;\n}\nvoid g() {\n    f(1, 2);\n}\n";
    let report = cli.lint(&[], source, error("arity"));
    let finding = &report["findings"][0];
    assert_eq!(finding["message"], "f() expects 1 argument(s), got 2 (declared at <stdin>:1)");
    assert!(finding.get("hint").is_none());
    for (source, rule, line, message, hint) in [
        (
            "int32 a[] = {1 2};\n",
            "separator",
            1,
            "expected `,` before numeric initializer element `2`",
            "add a comma between the entries",
        ),
        (
            "void f(int32 n) {\n    int32 x = (n)\n    n = 1;\n}\n",
            "stmt",
            3,
            "expected ; got identifier",
            "add `;` at the end of the statement before this line",
        ),
        (
            "int32 f(int32 x) {\n    while (x) {\n        return 1;\n    }\n}\n",
            "return",
            1,
            "control reaches the end of `f` without a `return`, and it returns a value",
            "add a `return` with a value before the closing `}` of `f`",
        ),
    ] {
        let report = cli.lint(&["--deep"], source, error(rule));
        let ds = report["diagnostics"].as_array().unwrap();
        assert_eq!(ds.len(), 1);
        assert_eq!(ds[0]["line"], line);
        assert_eq!(ds[0]["message"], message);
        assert_eq!(ds[0]["hint"], hint);
        assert_eq!(report["findings"][0]["hint"], hint);
        let human = cli.cli(&["-"], source, 1).stdout;
        let mut lines = human.lines();
        assert_eq!(lines.next().unwrap(), format!("<stdin>:{line}: {rule}: {message}"));
        assert_eq!(lines.next().unwrap(), format!("  hint: {hint}"));
    }
    let report = cli.lint(&["--deep"], "uint32 ticks();\nvoid f() {\n    ticks();\n}\n", error("undeclared"));
    let ds = report["diagnostics"].as_array().unwrap();
    assert_eq!(ds.len(), 1);
    assert_eq!(ds[0]["message"], "function 'ticks' is declared at <stdin>:1 but never defined");
    assert_eq!(ds[0]["hint"], "write its body, or register it with the host under this exact signature");
    assert_eq!(ds[0]["severity"], "error");
}

#[test]
fn lint_does_not_run_main() {
    let cli = Cli::new();
    cli.write("main.em", "void main() { println(\"ran\"); std::filesystem::create_directory(\"ran\"); }\n");
    for mode in MODES {
        let output = cli.cli(&[mode, &["--quiet", "main.em"]].concat(), "", 0);
        assert!(!cli.dir.join("ran").exists());
        assert_eq!(output.stdout, "");
        assert_eq!(output.stderr, "");
    }
}

#[test]
fn allow_applies_only_to_missing_parameter_types() {
    let cli = Cli::new();
    for mode in MODES {
        let allowed = [mode, &["--allow", "provided_t"]].concat();
        let wrong = [mode, &["--allow", "consume"]].concat();
        for tag in ["struct", "class", "union"] {
            let source = format!("int64 consume({tag} provided_t) {{ return 1; }}");
            let report = cli.lint(mode, &source, error("class"));
            assert_eq!(cli.lint(&wrong, &source, error("class"))["diagnostics"], report["diagnostics"]);
            cli.lint(&allowed, &source, Expect::default());
        }
        let pair = "int64 consume(struct provided_t, class other_t) { return 1; }";
        let report = cli.lint(&allowed, pair, error("class"));
        assert!(report["findings"][0]["message"].as_str().unwrap().contains("`other_t`"));
        for source in [
            "struct provided_t; void f() { auto p = new provided_t(); }",
            "struct provided_t; int64 consume(provided_t item) { return 1; } struct provided_t {};",
        ] {
            let report = cli.lint(mode, source, error("class"));
            assert_eq!(cli.lint(&allowed, source, error("class"))["diagnostics"], report["diagnostics"]);
        }
    }
}

#[test]
fn allow_applies_only_to_missing_query_inputs() {
    let cli = Cli::new();
    for mode in MODES {
        let allowed = [mode, &["--allow", "chart_hook"]].concat();
        let direct = "int64 main() { return sizeof(chart_hook(1)); }";
        cli.lint(mode, direct, error("undeclared"));
        cli.lint(&allowed, direct, Expect::default());
        for source in [
            "int64 main() { return sizeof(chart_hook(1) + 2); }",
            "int64 main() { return sizeof -chart_hook(1); }",
            "int64 main() { return sizeof(chart_hook + 1); }",
            "int64 main() { return sizeof(1, chart_hook); }",
            "int64 main() { return sizeof(std::max(2, chart_hook)); }",
            "int64 main() { return sizeof(static_cast<chart_hook>(1)); }",
            "void f() { auto& info = typeid((chart_hook(1))); }",
            "void f() { decltype(chart_hook(1))* p = nullptr; }",
            "void f() { decltype(chart_hook{})* p = nullptr; }",
            "struct Point { int32 x; }; int64 main() { return sizeof(Point{chart_hook}); }",
            "int32 copy(int32 n) { return n; } int64 main() { return sizeof copy(chart_hook.width); }",
            "template<class T> T id(T n) { return n; } void f() { decltype(id(chart_hook))* p = nullptr; }",
            "template<class T> T id(T n) { return n; } void f() { auto& info = typeid(id(chart_hook)); }",
        ] {
            cli.lint(&allowed, source, Expect::default());
        }
        for source in [
            "int64 main() { return sizeof(other_hook + 1); }",
            "int64 main() { return sizeof(std::max(chart_hook, other_hook)); }",
            "struct Point { int32 x; }; void f(Point p) { int64 n = sizeof(p.chart_hook); }",
            "struct Point { int32 x; }; void f(Point chart_hook) { int64 n = sizeof(chart_hook + chart_hook); }",
        ] {
            cli.lint(&allowed, source, error("constant"));
        }
        let wrong = [mode, &["--allow", "sizeof"]].concat();
        cli.lint(&wrong, "int64 main() { return sizeof(chart_hook + 1); }", error("constant"));
    }
}

#[test]
fn allow_does_not_supply_a_constructor_for_a_local() {
    let cli = Cli::new();
    for mode in MODES {
        let allowed = [mode, &["--allow", "rows"]].concat();
        for source in [
            "template<class T> struct Batch { Batch(int32 n); T first; };\nvoid open_batch() { Batch<int64> rows(3); }",
            "struct Batch { Batch(int32 n); };\nvoid open_batch() { Batch rows(3); }",
        ] {
            let report = cli.lint(mode, source, error("undeclared"));
            assert!(report["findings"][0]["message"].as_str().unwrap().contains("constructor"));
            for name in ["rows", "items"] {
                let renamed = source.replace("rows", name);
                assert_eq!(cli.lint(&allowed, &renamed, error("undeclared"))["diagnostics"], report["diagnostics"]);
            }
            let defined = source.replace("Batch(int32 n);", "Batch(int32 n) {}");
            cli.lint(&allowed, &defined, Expect::default());
        }
    }
}

#[test]
fn allow_applies_only_to_the_missing_enumerator_in_a_template_query() {
    let cli = Cli::new();
    let source = concat!(
        "enum class Level { low, high };\n",
        "void fill() {\n    std::vector<decltype(1 + Level::medium)> values;\n}\n"
    );
    for mode in MODES {
        let owner = [mode, &["--allow", "Level"]].concat();
        let member = [mode, &["--allow", "medium"]].concat();
        let report = cli.lint(mode, source, error("undeclared"));
        assert_eq!(cli.lint(&owner, source, error("undeclared"))["diagnostics"], report["diagnostics"]);
        cli.lint(&member, source, Expect::default());
        cli.lint(mode, &source.replace("low, high", "low, medium, high"), Expect::default());
        let mixed = format!("{source}void record() {{ chart_hook(); }}");
        let both = [mode, &["--allow", "chart_hook", "--allow", "Level"]].concat();
        assert_eq!(cli.lint(&both, &mixed, error("undeclared"))["diagnostics"], report["diagnostics"]);
        let left = cli.lint(&member, &mixed, error("undeclared"));
        assert!(left["findings"][0]["message"].as_str().unwrap().contains("chart_hook"));
    }
}

#[test]
fn lexical_exponent_at_the_source_token() {
    let cli = Cli::new();
    for mode in MODES {
        for number in ["28e", "3.25E-", ".7e+"] {
            let source = format!("int64 main() {{\r\n  auto x = {number};\r\n  return 0;\r\n}}");
            let report = cli.lint(mode, &source, error("literal"));
            assert_eq!(report["files"], 1);
            assert!(report["analysis"].is_null());
            assert_eq!(
                report["diagnostics"],
                json!([{
                    "rule": "literal", "file": "<stdin>", "line": 2, "severity": "error", "confidence": "high",
                    "message": format!("floating literal `{number}` has no exponent digits (column 12)")
                }])
            );
            cli.lint(mode, &source.replace(number, &format!("{number}2")), Expect::default());
        }
    }
}

#[test]
fn lexical_pragma_needs_a_literal_in_parentheses() {
    let cli = Cli::new();
    let source = "void f() {\n    _Pragma;\n}\nint64 main() { return 0; }\n";
    cli.write("main.em", source);
    for mode in MODES {
        for args in [&["main.em"][..], &["--bundle", "main.em"]] {
            let report = cli.report(&[mode, args].concat(), None, error("literal"));
            assert_eq!(
                report["diagnostics"],
                json!([{
                    "rule": "literal", "file": "main.em", "line": 2, "severity": "error", "confidence": "high",
                    "message": "`_Pragma` expects a string literal in parentheses (column 5)"
                }])
            );
        }
        cli.lint(&[mode, &["--rules", "literal"]].concat(), source, error("literal"));
    }
}

#[test]
fn lexical_rejection_requires_the_entire_direct_program() {
    let cli = Cli::new();
    for (token, message) in [
        ("7e+", "invalid number: 7e+"),
        ("_Pragma", "expected _Pragma(\"text\")"),
        ("089", "invalid number: 089"),
        ("$", "invalid token: '$'"),
    ] {
        let program = format!("void main() {{\n  {token};\n}}\n");
        let expanded = cli.cli(&["-E", "-"], &program, 2);
        assert!(expanded.stdout.is_empty());
        assert_eq!(expanded.stderr, format!("error: <stdin>:2: {message}\n"));
        for mode in MODES {
            for options in [&["--skip", "literal"][..], &["--rules", "stmt"], &["-DOTHER=1"]] {
                cli.lint(&[mode, options].concat(), &program, problem(message));
            }
            for source in [
                program.replace("main", "helper"),
                format!("namespace n {{ {program} }}"),
                format!("void f() {{ {program} }}"),
                format!("struct C {{ {program} }};"),
                format!("auto x = {token}; // void main() {{}}"),
                format!("auto x = {token}; string s = \"void main() {{}}\";"),
                format!("{{ {program}"),
                format!("{program}([)]"),
                format!("{program}{};", " ".repeat(20_000)),
                format!("{program}{}0{};", "(".repeat(100), ")".repeat(100)),
                format!("{program}/* note */"),
                format!("{program}auto s = \"text\";"),
                format!("{program}auto n = {token};"),
                format!("{program}auto n = "),
                format!("{program}auto n = {token}"),
                format!("int64 C::main() {{ {token}; }}"),
                format!("int64 main(int a) {{ {token}; }}"),
                format!("int64 main(); void f() {{ {token}; }}"),
                format!("void main() {{ {token};"),
                format!("{program}void unfinished"),
                format!("{program}/*"),
                format!("{program}\""),
                format!("{program}\0"),
                format!("{program}auto n = 0b2;"),
                format!("{program}auto n = INT_MAX;"),
                format!("{program}{};", "a".repeat(4097)),
                format!("{program}auto x = 9e;"),
                format!("{program}auto x = `;"),
                format!("{program}auto x = é;"),
                format!("{program}auto x = 1u; \\ "),
                format!("{program}auto s = R\"(text\";"),
                format!("{program}auto n = __LINE__;"),
                format!("{program}#if UNKNOWN\n"),
                format!("#if UNKNOWN\n{program}#else\n{program}#endif\n"),
                format!("#define BAD {token}\nvoid main() {{ BAD; }}"),
                format!("#line 90 \"test.em\"\n{program}"),
                format!("{program}_Pragma(7);"),
                format!("{program}@"),
            ] {
                let report = cli.cli(&[mode, &["--json", "-"]].concat(), &source, 2).json();
                assert_eq!(report["status"], "incomplete");
                assert_eq!(report["complete"], false);
                assert_eq!(report["diagnostics"], json!([]));
                assert_eq!(report["problems"].as_array().unwrap().len(), 1);
            }
            for (directive, first) in [
                ("#include \"missing.em\"\n", "does not resolve"),
                ("#unknown\n", "unknown preprocessor directive"),
                ("#if UNKNOWN(1)\n#endif\n", "unexpected token"),
            ] {
                cli.write("main.em", &format!("{directive}{program}"));
                cli.main_file(mode, problem(first));
                cli.write("main.em", &format!("{program}{directive}"));
                cli.main_file(mode, problem(message));
            }
        }
    }
}

#[test]
fn lexical_lookalikes_keep_their_meaning() {
    let cli = Cli::new();
    cli.accepted(&[
        "void main() { auto x = 0x1e; auto y = 12e-3; }",
        "void main() { auto s = \"1e; _Pragma;\"; /* 8e+; */ } // _Pragma;",
        "#if 0\n_Pragma; 1e;\n#endif\nvoid main() {}",
        "#define DROP(x)\nvoid main() { DROP(1e) DROP(_Pragma) }",
        "_Pragma(L\"once\") void main() {}",
        "float64 operator\"\"_km(float64 v) { return v; } void main() { auto d = 1.5_km; }",
    ]);
    cli.rejected("stmt", &[("void main() { auto n = a.08; }", 1, "expected ; got float")]);
    for mode in MODES {
        for value in [
            "1e_km",
            "1.2.3",
            "12foo",
            "1e\\\n+",
            "_Pragma()",
            "a._Pragma",
            "a.7e",
            "2.e",
            "07e",
            "0x1.a",
            "0x1.8.3",
            "0x1p_foo",
            "0x1e+1",
            "0xp",
            "1..2",
            "0b1'2",
            "1.2d",
            "1.2f32",
            "1.2ll_foo",
            "1.2e3.4",
            "9i64",
            "0x1g",
            "1u8",
            "08u",
            "1lulu_km",
            "1e-foo",
            "0x1p+foo",
            "@",
            "$abc",
            "`abc`",
            "a$b",
            "1.uw",
            "0x1.8foo",
        ] {
            let source = format!("void main() {{ auto n = {value}; }}");
            assert!(cli.diagnostics(mode, &source, 2).is_empty());
        }
    }
}

#[test]
fn lexical_radix_and_suffix_errors() {
    let cli = Cli::new();
    for (bad, good, reason) in [
        ("0197", "0177", "invalid digit `9` in octal literal"),
        ("0b", "0b0", "expected binary digits"),
        ("0B1012", "0B1011", "invalid digit `2` in binary literal"),
        ("0b11f", "0b11u", "invalid integer suffix"),
        ("0x", "0x0", "expected hexadecimal digits"),
        ("0XG2", "0Xf2", "expected hexadecimal digits"),
        ("0xA.32", "0xA.32p1", "needs a binary exponent"),
        ("0x1p", "0x1p0", "has no binary exponent digits"),
        ("0X1P-", "0X1P-3", "has no binary exponent digits"),
        ("27ULU", "27ULL", "invalid integer suffix"),
        ("27lul", "27llu", "invalid integer suffix"),
        ("27LF", "27L", "invalid integer suffix"),
        ("4.25ff", "4.25f", "invalid floating suffix"),
        ("4.25u", "4.25L", "invalid floating suffix"),
        ("4e-8U", "4e-8F", "invalid floating suffix"),
    ] {
        let source = format!("void main() {{\n  auto x = {bad};\n}}\n");
        let expanded = cli.cli(&["-E", "-"], &source, 2);
        assert_eq!(expanded.stderr, format!("error: <stdin>:2: invalid number: {bad}\n"));
        for mode in MODES {
            cli.lint(mode, &source.replace(bad, good), Expect::default());
            let report = cli.lint(mode, &source, error("literal"));
            let d = &report["diagnostics"][0];
            let message = d["message"].as_str().unwrap();
            assert!(message.contains(reason) && message.contains(bad) && message.ends_with("(column 12)"), "{message}");
            assert_eq!(d["line"], 2);
            assert_eq!(d["severity"], "error");
            assert_eq!(d["confidence"], "high");
        }
    }
}

#[test]
fn lexical_stray_punctuation() {
    let cli = Cli::new();
    cli.accepted(&["int64 main() { return 0; }", "struct S { void f() {} };"]);
    cli.rejected(
        "literal",
        &[
            ("int64 main() {\n  ` return 0;\n}", 2, "unexpected character: ` (column 3)"),
            ("int64 main() {\n  return $;\n}", 2, "unexpected character: $ (column 10)"),
            ("struct S {\n  void f$() {}\n};", 2, "unexpected character: $ (column 9)"),
        ],
    );
}

#[test]
fn macro_definition_errors_are_at_the_directive() {
    let cli = Cli::new();
    for (definition, message) in [
        ("PAIR(left, right, left) left + right", "duplicate macro parameter 'left'"),
        ("TEXT(x) #not_x", "# must be followed by a macro parameter"),
        ("NUMBER(x) # 2", "# must be followed by a macro parameter"),
        ("EMPTY() #", "# must be followed by a macro parameter"),
        ("JOIN(part) ##part", "## requires two operands"),
        ("END(part) part ##", "## requires two operands"),
    ] {
        let source = format!("int64 n = 1;\r\n  #define {definition}\r\nvoid main() {{}}\r\n");
        for mode in MODES {
            let report = cli.lint(mode, &source, error("declaration"));
            assert_eq!(report["analysis"], Value::Null);
            let d = &report["diagnostics"][0];
            assert_eq!(d["severity"], "error");
            assert_eq!(d["confidence"], "high");
            assert_eq!(d["file"], "<stdin>");
            assert_eq!(d["line"], 2);
            assert!(d["message"].as_str().unwrap().contains(message));
            assert!(d["message"].as_str().unwrap().ends_with("(column 3)"));
            for flags in [&["--skip", "declaration"][..], &["--rules", "literal"], &["-DFLAG=1"]] {
                cli.lint(&[mode, flags].concat(), &source, problem(message));
            }
        }
        let strict = cli.cli(&["-E", "-"], &source, 2);
        assert!(strict.stdout.is_empty());
        assert!(strict.stderr.contains(&format!("<stdin>:2: {message}")));
    }
}

#[test]
fn macro_definition_on_disk_and_in_a_bundle() {
    let cli = Cli::new();
    cli.write("main.em", "int32 main() { return 0; }\n#define NAME(a) #b\n");
    for mode in MODES {
        for file in [&["main.em"][..], &["--bundle", "main.em"]] {
            let args = [mode, &["--rules", "declaration"], file].concat();
            let report = cli.report(&args, None, error("declaration"));
            assert_eq!(report["rules"], json!(["declaration"]));
            let d = &report["diagnostics"][0];
            assert_eq!(d["file"], "main.em");
            assert_eq!(d["line"], 2);
            assert!(d["message"].as_str().unwrap().ends_with("(column 1)"));
        }
    }
}

#[test]
fn macro_definition_requires_a_single_direct_problem() {
    let cli = Cli::new();
    let bad = "#define M(a, a) a\n";
    let missing = "#include \"absent.em\"\n";
    for mode in MODES {
        for text in [
            bad,
            &format!("{bad}struct S {{ void main() {{}} }};"),
            &format!("{bad}void other() {{ void main() {{}} }}"),
            &format!("{bad}void main() {{"),
            &format!("{bad}{MAIN}int64 value ="),
        ] {
            assert!(cli.diagnostics(mode, text, 2).is_empty());
        }
        for text in [
            "M(a,a",
            "M(a,a,)",
            "M(a,a,b b) a",
            "M(a,a,a) a",
            "M(a,a) #b",
            "M(a,a) 1e",
            "M(a,a) (",
            "M(a,a,...) a",
            "M(1,1) 1",
            "M(1) #b",
            "5(a) ##a",
            "M ##a",
            "M(a) #b #c",
            "M(a, ...) #b",
            "INT_MAX(a) #b",
            "__LINE__(a) #b",
            "M(a) #M",
            "M(a) #b\\\n x",
            "M(a) #b /* tail */",
        ] {
            assert!(cli.diagnostics(mode, &format!("#define {text}\n{MAIN}"), 2).is_empty(), "{text}");
        }
        for extra in [
            "#line 10\n",
            "#define M 2\n",
            "#undef M\n",
            "#if 0\n#endif\n",
            "#error stop\n",
            "/*",
            "1e;\n",
            "_Pragma;\n",
            "int64 n = M(1,2);\n",
            "M;\n",
            "int64 n = INT_MAX;\n",
            "void other() {\n",
        ] {
            assert!(cli.diagnostics(mode, &format!("{bad}{MAIN}{extra}"), 2).is_empty(), "{extra}");
        }
        for text in [format!("{missing}{bad}{MAIN}"), format!("{bad}{missing}{MAIN}")] {
            cli.write("main.em", &text);
            cli.main_file(mode, problem(if text.starts_with(bad) { "duplicate" } else { "absent.em" }));
        }
        cli.write("part.em", bad);
        cli.write("main.em", &format!("#include \"part.em\"\n{MAIN}"));
        cli.main_file(mode, problem("part.em:1: duplicate"));
        cli.lint(mode, &format!("#ifndef MAYBE\n{bad}#endif\n"), problem("duplicate"));
        cli.lint(mode, &format!("{}{}", bad, " ".repeat(16_385)), problem("duplicate"));
        cli.lint(mode, "#define JOIN(x,y) x##y\nJOIN(+,*)", problem("single token"));
    }
}

#[test]
fn macro_definition_valid_forms() {
    Cli::new().accepted(&[
        "#define NAME(x) #x",
        "#define JOIN(x,y) x ## y",
        "#define PAIR(a,b) a + b",
        "#define M (a,a) a",
        "#define F(1) 1",
        "#define F(a,b) a ## ## b",
        "#define F(...) __VA_OPT__(## 1)",
        "#define F(...) __VA_OPT__(1 ##)",
        "#if 0\n#define BAD(x,x) x\n#endif",
        "// #define F(x) #y",
    ]);
}

#[test]
fn direct_errors_need_their_own_rule_and_no_other_preprocessing_failure() {
    let cli = Cli::new();
    let definition = "#define JOIN(x) x ##\n";
    let literal = "void main() { auto n = 08; }\n";
    let both = ["--rules", "literal,declaration"];
    for mode in MODES {
        for (source, rule, other, cause) in [
            (literal.to_owned(), "literal", "declaration", "invalid number"),
            (format!("{definition}{MAIN}"), "declaration", "literal", "two operands"),
        ] {
            let selected = [mode, &both, &["--skip", other, "--allow", "JOIN"]].concat();
            let report = cli.lint(&selected, &source, error(rule));
            assert_eq!(report["rules"], json!([rule]));
            assert_eq!(report["analysis"], Value::Null);
            cli.lint(&[mode, &both, &["--skip", rule]].concat(), &source, problem(cause));
        }
        for flags in [&both[..], &["--rules", "literal"], &["--rules", "declaration"], &[]] {
            let args = [mode, flags].concat();
            for (text, first) in [
                (format!("{definition}{literal}"), "two operands"),
                (format!("{literal}{definition}"), "invalid number"),
            ] {
                let report = cli.lint(&args, &text, problem(first));
                assert_eq!(report["diagnostics"], json!([]));
            }
        }
        cli.lint(mode, &literal.replace("void", "int32"), problem("invalid number"));
        cli.lint(mode, &format!("#if 0\n{definition}{literal}#endif\n{MAIN}"), Expect::default());
    }
}

fn directive_pair(bad: &str, good: &str, rule: &str, reason: &str, strict: &str) {
    let cli = Cli::new();
    let source = format!("int64 n = 1;\r\n  {bad}\r\n{MAIN}");
    let expanded = cli.cli(&["-E", "-"], &source, 2);
    assert!(expanded.stdout.is_empty());
    assert!(expanded.stderr.contains(&format!("<stdin>:2: {strict}")), "{}", expanded.stderr);
    cli.write("main.em", &source);
    for mode in MODES {
        let report = cli.lint(mode, &source, error(rule));
        assert_eq!(report["analysis"], Value::Null);
        let d = &report["diagnostics"][0];
        assert_eq!(d["confidence"], "high");
        assert_eq!(d["severity"], "error");
        assert_eq!(d["file"], "<stdin>");
        assert_eq!(d["line"], 2);
        let message = d["message"].as_str().unwrap();
        assert!(message.contains(reason) && message.ends_with("(column 3)"), "{message}");
        for file in [&["main.em"][..], &["--bundle", "main.em"]] {
            let selected = [mode, &["--rules", rule, "--allow", "M"], file].concat();
            let report = cli.report(&selected, None, error(rule));
            assert_eq!(report["rules"], json!([rule]));
            let d = &report["diagnostics"][0];
            assert_eq!(d["file"], "main.em");
            assert_eq!(d["line"], 2);
            assert_eq!(d["message"], message);
        }
        for flags in [&["--skip", rule][..], &["--rules", "literal"], &["-DOTHER=1"]] {
            cli.lint(&[mode, flags].concat(), &source, problem(strict));
        }
        cli.lint(mode, &source.replace(bad, good), Expect::default());
    }
}

#[test]
fn directive_condition_grammar() {
    directive_pair(
        "#if 2 ? 1\nint64 branch;\n#endif",
        "#if 2 ? 1 : 0\nint64 branch;\n#endif",
        "constant",
        "missing ':'",
        "missing ':'",
    );
    for (bad, good, reason) in [
        ("if", "if 0", "expected operand at end"),
        ("if 3 +", "if 3 + 1", "expected operand at end"),
        ("if 0 ? 1", "if 0 ? 1 : 2", "missing ':'"),
        ("if 1 : 2", "if 1 ? 1 : 2", "unexpected ':'"),
        ("if 2 ? : 3", "if 2 ? 1 : 3", "expected #if operand"),
        ("if 3 = 1", "if 3 == 1", "unexpected token in #if"),
        ("if 1 2", "if 1 + 2", "unexpected token in #if"),
        ("if 0.5", "if 5", "floating-point literal not allowed"),
        ("if 4_000", "if 4000", "invalid integer literal"),
        ("if 12 / 0", "if 0 && 12 / 0", "division by zero"),
        ("if 12 % 0", "if 1 || 12 % 0", "modulo by zero"),
        ("if defined(42)", "if defined(FLAG)", "expected a macro name"),
        ("if defined(X Y)", "if defined(X)", "expected ')' after defined"),
        ("ifdef", "ifdef FLAG", "#ifdef expects one macro name"),
        ("ifndef X Y", "ifndef X", "#ifndef expects one macro name"),
    ] {
        directive_pair(&format!("#{bad}\n#endif"), &format!("#{good}\n#endif"), "constant", reason, reason);
    }
}

#[test]
fn directive_line_grammar() {
    for (bad, reason) in [
        ("", "decimal line number"),
        (" -2", "decimal line number"),
        (" 0x30", "decimal line number"),
        (" 5u", "decimal line number"),
        (" 1.5", "decimal line number"),
        (" 0", "out of range"),
        (" 2147483648", "out of range"),
        (" 8 label", "quoted filename"),
        (" 3 \"file\" extra", "quoted filename"),
        (" 9 + 2", "quoted filename"),
    ] {
        directive_pair(&format!("#line{bad}"), "#line 40 \"file\"", "declaration", reason, "expected #line N");
    }
}

#[test]
fn directive_macro_grammar() {
    directive_pair("#undef", "#undef M", "declaration", "expects one macro name", "#undef expects");
    for (bad, good, reason, strict) in [
        ("", " M", "expected macro name", "expected macro name"),
        (" + 1", " M 1", "expected macro name", "expected macro name"),
        (" M(a,) a", " M(a) a", "empty macro parameter", "expected macro parameter"),
        (" M(,a) a", " M(a) a", "empty macro parameter", "expected macro parameter"),
        (" M(xs...) xs", " M(...) __VA_ARGS__", "named variadic", "expected comma"),
        (" M(...,x) x", " M(x,...) x", "last macro parameter", "... must be the last"),
        (" M(__VA_ARGS__) 1", " M(x) 1", "reserved macro parameter", "expected macro parameter"),
        (" M(x) __VA_ARGS__", " M(...) __VA_ARGS__", "requires a variadic", "__VA_ARGS__ requires"),
        (" M(x) __VA_OPT__(x)", " M(x,...) __VA_OPT__(x)", "requires a variadic", "__VA_OPT__ requires"),
        (" M(...) __VA_OPT__ x", " M(...) __VA_OPT__(x)", "expected ( after", "expected ( after"),
        (" M(...) __VA_OPT__(__VA_OPT__(1))", " M(...) __VA_OPT__(1)", "nested __VA_OPT__", "nested __VA_OPT__"),
    ] {
        directive_pair(&format!("#define{bad}"), &format!("#define{good}"), "declaration", reason, strict);
    }
}

#[test]
fn directive_closure_and_selection() {
    let cli = Cli::new();
    for mode in MODES {
        for problem_line in ["#if 1 ? 2\n#endif\n", "#line 3 label\n", "#define M(args...) args\n"] {
            for text in [
                problem_line.to_owned(),
                format!("{problem_line}struct S {{ void main() {{}} }};"),
                format!("{problem_line}void main() {{"),
                format!("{problem_line}{MAIN}int64 n ="),
                format!("{problem_line}{MAIN}auto n = 7e;"),
                format!("{problem_line}{MAIN}_Pragma;"),
                format!("{problem_line}{MAIN}auto n = INT_MAX;"),
                format!("{problem_line}{MAIN}{}", " ".repeat(16_385)),
                format!("{problem_line}{MAIN}{};", "a".repeat(4097)),
                format!("{problem_line}{MAIN}/*"),
                format!("{problem_line}{MAIN}#define X(a,a) a\n"),
                format!("{problem_line}{MAIN}#line 0\n"),
                format!("#line 5\n{problem_line}{MAIN}"),
                format!("#if 1\n{problem_line}#endif\n{MAIN}"),
                format!("#if UNSET(1)\n#endif\n{problem_line}{MAIN}"),
            ] {
                assert!(cli.diagnostics(mode, &text, 2).is_empty(), "{text}");
            }
            let missing = "#include \"absent.em\"\n";
            for text in [format!("{missing}{problem_line}{MAIN}"), format!("{problem_line}{missing}{MAIN}")] {
                cli.write("main.em", &text);
                assert_eq!(cli.main_file(mode, problem("main.em:1:"))["diagnostics"], json!([]));
            }
            cli.write("problem.em", problem_line);
            cli.write("main.em", &format!("#include \"problem.em\"\n{MAIN}"));
            cli.main_file(mode, problem("problem.em:1:"));
            cli.lint(mode, &format!("#if 0\n{problem_line}#endif\n{MAIN}"), Expect::default());
        }
        for head in [
            "#if 1 ? 2",
            "#if 1 ? 2\n#else\n#endif",
            "#if 1 ? 2\n#endif extra",
            "#if 1 ? 2\nvoid main() {}\n#endif",
            "#if 1 ? 2\n0b2;\n#endif",
            "#if 1 ? 2\n{\n#endif",
            "#if (1\n#endif",
            "#if defined(NAME\n#endif",
            "#if defined(4) MAYBE\n#endif",
            "#if 1.\n#endif",
            "#if MAYBE(1)\n#endif",
            "#if 1 / 0 +\n#endif",
            "#if 1_000 + 3.5\n#endif",
            "#if 1 \\\n+\n#endif",
            "#if 1.2.3\n#endif",
            "#if \"unterminated\n#endif",
            "#line 3 \"open",
            "#line 0 bad",
            "#line 0x55 other",
            "#line 1 /* comment */ label",
            "#define M(args...) args\nM(2);",
            "#define M(x,x,)",
            "#define M(a,,)",
            "#define M(..., a, ...)",
            "#define M(args...) #args",
            "#define M(__VA_ARGS__) __VA_ARGS__",
            "#define M(...) __VA_OPT__(1",
            "#define M(...) __VA_OPT__(__VA_OPT__)",
            "#define M(...) __VA_OPT__ x __VA_OPT__ y",
            "#define M(x) __VA_OPT__",
        ] {
            assert!(cli.diagnostics(mode, &format!("{head}\n{MAIN}"), 2).is_empty(), "{head}");
        }
    }
}

fn macro_call_pair(definition: &str, bad: &str, good: &str, rule: &str, cause: &str) {
    let cli = Cli::new();
    let source = format!("int64 n = 1;\r\n  #define {definition}\r\nint64 main() {{\r\n  return {bad};\r\n}}\r\n");
    let strict = cli.cli(&["-E", "-"], &source, 2);
    assert!(strict.stdout.is_empty());
    assert!(strict.stderr.contains(&format!("<stdin>:4: {cause}")), "{}", strict.stderr);
    cli.write("main.em", &source);
    for mode in MODES {
        let report = cli.lint(mode, &source, error(rule));
        assert_eq!(report["analysis"], Value::Null);
        let d = &report["diagnostics"][0];
        assert_eq!(d["file"], "<stdin>");
        assert_eq!(d["line"], 4);
        assert_eq!(d["confidence"], "high");
        assert_eq!(d["severity"], "error");
        let message = d["message"].as_str().unwrap();
        assert!(message.contains(cause) && message.ends_with("(column 10)"), "{message}");
        for file in [&["main.em"][..], &["--bundle", "main.em"]] {
            let selected = [mode, &["--rules", rule, "--allow", "M"], file].concat();
            let report = cli.report(&selected, None, error(rule));
            assert_eq!(report["rules"], json!([rule]));
            let d = &report["diagnostics"][0];
            assert_eq!(d["file"], "main.em");
            assert_eq!(d["line"], 4);
            assert_eq!(d["message"], message);
        }
        let other = if rule == "arity" { "declaration" } else { "arity" };
        for flags in [&["--skip", rule][..], &["--rules", other], &["-DFLAG=1"]] {
            cli.lint(&[mode, flags].concat(), &source, problem(cause));
        }
        cli.lint(mode, &source.replace(bad, good), Expect::default());
    }
}

#[test]
fn macro_call_arity() {
    for (definition, bad, good, cause) in [
        ("M(x,y) (x + y)", "M(3)", "M(3, 2)", "wrong argument count"),
        ("M() 2", "M(1)", "M()", "wrong argument count"),
        ("M(x) 2", "M(,)", "M()", "too many arguments"),
        ("M(x,y) 2", "M()", "M(,)", "wrong argument count"),
        ("M(x,y,...) 2", "M(1)", "M(1,2)", "wrong argument count"),
        ("M(x) 2", "M({3, 2})", "M((3, 2))", "too many arguments"),
        ("M(x) 2", "M(std::pair<int64, int64>)", "M((std::pair<int64, int64>))", "too many arguments"),
        ("M(x,y) 2", "M(\r\n    (3, 2)\r\n  )", "M(3, 2)", "wrong argument count"),
    ] {
        macro_call_pair(definition, bad, good, "arity", &format!("{cause} for macro 'M'"));
    }
}

#[test]
fn macro_call_paste() {
    for (bad, paste) in [("M(+, 2)", "+2"), ("M(n, .)", "n."), ("M(-, n)", "-n"), ("M(/, *)", "/*")] {
        let cause = format!("## does not form a single token: '{paste}'");
        macro_call_pair("M(x,y) x ## y", bad, "M(1, 2)", "declaration", &cause);
    }
}

#[test]
fn macro_call_redefinition() {
    let cli = Cli::new();
    let cause = "incompatible redefinition of macro 'M'";
    for (first, second) in [("M 1", "M 2"), ("M", "M 3"), ("M 1", "M() 1"), ("M(a) (a)", "M(a) (a + 1)")] {
        let source = format!("  #define {first}\r\n\r\n #define {second}\r\n{MAIN}");
        let strict = cli.cli(&["-E", "-"], &source, 2);
        assert_eq!(strict.stderr, format!("error: <stdin>:3: {cause}\n"));
        for mode in MODES {
            let d = &cli.lint(mode, &source, error("declaration"))["diagnostics"][0];
            assert_eq!(d["file"], "<stdin>");
            assert_eq!(d["line"], 3);
            assert_eq!(d["message"], format!("{cause} (column 2)"));
            cli.lint(&[mode, &["--skip", "declaration"]].concat(), &source, problem(cause));
            cli.lint(mode, &format!("#define {first}\n#define {first}\n{MAIN}"), Expect::default());
        }
    }
}

#[test]
fn macro_call_scope() {
    let cli = Cli::new();
    for mode in MODES {
        for body in [
            "#define M(a,b) a\nint64 value = M(1);",
            "#define M(a,b) a ## b\nint64 value = M(+,2);",
            "#define M 3\n#define M 4",
        ] {
            for text in [
                body.to_owned(),
                format!("{body}\nvoid main() {{"),
                format!("{body}\nstruct C {{void main() {{}}}};"),
                format!("{body}\nvoid main() {{}}\nint x ="),
                format!("{body}\nvoid main() {{}}\nint x = 9e;"),
                format!("{body}\nvoid main() {{}}\nint x = INT_MIN;"),
                format!("{body}\nvoid main() {{}}\n_Pragma;"),
                format!("{body}\nvoid main() {{}}\n/*"),
                format!("{body}\n{MAIN}#line 0\n"),
                format!("{body}\n{MAIN}#define M(x,x) x\n"),
                format!("{body}\n{MAIN}int64 extra = M(2);"),
                format!("{body}\n{MAIN}{}", " ".repeat(16_385)),
                format!("#if 1\n{body}\n#endif\n{MAIN}"),
                format!("#define OTHER 1\n{body}\n{MAIN}"),
                format!("#line 2\n{body}\n{MAIN}"),
            ] {
                assert!(cli.diagnostics(mode, &text, 2).is_empty(), "{text}");
            }
            let missing = "#include \"missing.em\"\n";
            for text in [format!("{body}\n{missing}{MAIN}"), format!("{missing}{body}\n{MAIN}")] {
                cli.write("main.em", &text);
                cli.main_file(mode, problem("main.em:"));
            }
            cli.write("child.em", &format!("{body}\n{MAIN}"));
            cli.write("main.em", "#include \"child.em\"\n");
            cli.main_file(mode, problem("child.em:"));
            cli.lint(mode, &format!("#if 0\n{body}\n#endif\n{MAIN}"), Expect::default());
        }
        for prefix in [
            "#define M(a,b) 1\nint64 g = M(0;",
            "#define M(a) 1\nint64 g = M(0, 1;",
            "#define M(a) 1\nint64 g = M(0, 9e);",
            "#define M(a,b) 1\nint64 g = M(M(1));",
            "#define M(a,b) 1\nint64 g = M(2) + M(3);",
            "#define M(a,b) 1\nint64 g = M(1,\\\n2,3);",
            "#define M(a,b) (\nint64 g = M(1);",
            "#define M(a,b) a ## b\nint64 g = M(1,a);",
            "#define M(a,b) a ## b\nint64 g = M(n,@);",
            "#define M(a,b) a ## ## b\nint64 g = M(+,1);",
            "#define M(a,b) a ## b\nint64 g = M(+,1) #;",
            "#define M(a,b) M(a)\nint64 g = M(1);",
            "#define M(a,b) 1\n#if M(1)\n#endif",
            "#define M 1\n#define M 2\nint64 g = M;",
            "#define M 1\n#define M 9e",
            "#define M 1\n#define M (",
            "#define INT_MAX 4",
        ] {
            assert!(cli.diagnostics(mode, &format!("{prefix}\n{MAIN}"), 2).is_empty(), "{prefix}");
        }
    }
}

#[test]
fn directive_unfinished_operand_at_eof() {
    let cli = Cli::new();
    for (head, suffix, cause) in [
        ("#define M(...) __VA_OPT__", "(45)", "expected ( after __VA_OPT__"),
        ("#define", " M 2", "expected macro name"),
        ("#undef", " M", "expects one macro name"),
        ("#line", " 12", "expected #line N"),
    ] {
        let source = format!("void main() {{}}\n{head}");
        let expanded = cli.cli(&["-E", "-"], &source, 2);
        assert!(expanded.stdout.is_empty() && expanded.stderr.contains(cause));
        cli.write("main.em", &format!("{source} \t"));
        for mode in MODES {
            let incomplete = cli.lint(mode, &source, problem(cause));
            assert_eq!(incomplete["diagnostics"], json!([]));
            let args = [mode, &["--rules", "declaration", "--bundle", "main.em"]].concat();
            cli.report(&args, None, problem(cause));
            cli.lint(mode, &format!("{source}{suffix}"), Expect::default());
            cli.lint(mode, &format!("{source}\r\n"), error("declaration"));
        }
    }
    for mode in MODES {
        cli.lint(mode, "void main() {}\n#define M(a,a) a", error("declaration"));
        cli.lint(mode, "void main() {}\n#define M(...) __VA_OPT__ 45", error("declaration"));
    }
}

#[test]
fn directive_defined_requires_an_isolated_operand() {
    let cli = Cli::new();
    for mode in MODES {
        for expr in ["defined 4 MAYBE", "defined 4 5", "defined 4 MAYBE NEXT", "defined(4) MAYBE"] {
            let source = format!("#if {expr}\n#endif\nvoid main(){{}}");
            let report = cli.lint(mode, &source, problem("expected a macro name after defined"));
            assert_eq!(report["diagnostics"], json!([]));
        }
        for expr in ["defined 4", "defined(4)", "defined(A B)"] {
            cli.lint(mode, &format!("#if {expr}\n#endif\n{MAIN}"), error("constant"));
        }
        cli.lint(mode, &format!("#if defined FLAG MAYBE\n#endif\n{MAIN}"), problem("unexpected token in #if"));
        cli.lint(mode, &format!("#if defined FLAG\n#endif\n{MAIN}"), Expect::default());
    }
}

fn shortened_token(source: &str, rule: &str, prefix: &str, truncated: bool) {
    let cli = Cli::new();
    let strict = cli.cli(&["-E", "-"], source, 2);
    assert!(strict.stdout.is_empty() && strict.stderr.ends_with(&format!("'{prefix}'\n")), "{}", strict.stderr);
    for mode in MODES {
        let d = &cli.lint(mode, source, error(rule))["diagnostics"][0];
        let message = d["message"].as_str().unwrap();
        assert!(message.contains(&format!("'{prefix}'")), "{message}");
        assert_eq!(message.contains("(truncated)"), truncated, "{message}");
        cli.lint(&[mode, &["--skip", rule]].concat(), source, problem(&format!("'{prefix}'")));
    }
}

#[test]
fn directive_shortened_number() {
    let digits = "0".repeat(40);
    shortened_token(&format!("#if {digits}.5\n#endif\n{MAIN}"), "constant", &digits, true);
    shortened_token(&format!("#if 1 {digits}0\n#endif\n{MAIN}"), "constant", &digits, true);
    let quoted = format!("\"{digits}\"");
    shortened_token(&format!("#if {quoted}\n#endif\n{MAIN}"), "constant", &quoted[..40], true);
    let exact = format!("{}.5", "0".repeat(38));
    shortened_token(&format!("#if {exact}\n#endif\n{MAIN}"), "constant", &exact, false);
}

#[test]
fn macro_call_shortened_paste() {
    let word = "a".repeat(60);
    let code = |name: &str| format!("#define CAT(a,b) a ## b\nvoid main() {{ CAT({name}, .); }}");
    shortened_token(&code(&word), "declaration", &word, true);
    let exact = &word[..59];
    shortened_token(&code(exact), "declaration", &format!("{exact}."), false);
}

#[test]
fn direct_pp_unmatched_branch() {
    for (bad, reason) in [("#endif", "unmatched #endif"), ("#else", "unmatched #else"), ("#elif 2", "unmatched #elif")]
    {
        directive_pair(bad, "#if 1\n#endif", "constant", reason, reason);
    }
}

#[test]
fn direct_pp_branch_order() {
    let cli = Cli::new();
    for (prefix, branch, reason) in [
        ("#if 0\n", "#elif", "expected operand at end"),
        ("#if 0\n", "#elif 1 2", "unexpected token in #if"),
        ("#if 1\n#else\n", "#elif 1", "#elif after #else"),
        ("#if 0\n#else\n", "#else", "#else after #else"),
    ] {
        let line = prefix.lines().count() + 2;
        let source = format!("int64 n;\n{prefix}   {branch}\nint64 a;\n#endif\n{MAIN}").replace('\n', "\r\n");
        cli.write("main.em", &source);
        let strict = cli.cli(&["-E", "--bundle", "main.em"], "", 2);
        assert!(strict.stdout.is_empty() && strict.stderr.contains(&format!("main.em:{line}: {reason}")));
        for mode in MODES {
            let report = cli.lint(mode, &source, error("constant"));
            assert_eq!(report["analysis"], Value::Null);
            let d = &report["diagnostics"][0];
            assert_eq!(d["line"], line);
            let message = d["message"].as_str().unwrap();
            assert!(message.contains(reason) && message.ends_with("(column 4)"), "{message}");
            let selected = [mode, &["--rules", "constant", "--bundle", "main.em"]].concat();
            assert_eq!(cli.report(&selected, None, error("constant"))["diagnostics"][0]["message"], message);
            for flags in [&["--skip", "constant"][..], &["--rules", "literal"], &["-DOTHER=1"]] {
                cli.lint(&[mode, flags].concat(), &source, problem(reason));
            }
            cli.lint(mode, &source.replace(&format!("   {branch}"), ""), Expect::default());
        }
    }
}

#[test]
fn direct_pp_integer_condition() {
    for (bad, good, reason) in [
        ("019", "017", "invalid digit `9` in octal literal"),
        ("0B102", "0B101", "invalid digit `2` in binary literal"),
        ("0x", "0xA", "expected hexadecimal digits"),
        ("23Ulu", "23Ull", "invalid integer suffix"),
    ] {
        directive_pair(
            &format!("#if {bad}\n#endif"),
            &format!("#if {good}\n#endif"),
            "constant",
            reason,
            "invalid number",
        );
    }
}

#[test]
fn direct_pp_character_range() {
    directive_pair(
        "#if '\\x1ff'\n#endif",
        "#if '\\xff'\n#endif",
        "constant",
        "character constant out of range",
        "character constant out of range",
    );
}

#[test]
fn direct_pp_parameter_separator() {
    for bad in ["F(a b) a", "F(a = 3) a", "F(c, a b, d) a"] {
        directive_pair(
            &format!("#define {bad}"),
            "#define F(a,b) a",
            "declaration",
            "expected comma or )",
            "expected comma or )",
        );
    }
}

#[test]
fn direct_pp_quoted_names() {
    for bad in ["\"word\" 1", "'q' 2"] {
        directive_pair(
            &format!("#define {bad}"),
            "#define X 1",
            "declaration",
            "expected macro name",
            "expected macro name",
        );
    }
    directive_pair(
        "#define F(\"word\") 1",
        "#define F(word) 1",
        "declaration",
        "expected macro parameter name",
        "expected macro parameter name",
    );
}

#[test]
fn direct_pp_object_replacement() {
    for bad in ["__VA_ARGS__", "__VA_OPT__(3)"] {
        directive_pair(
            &format!("#define N {bad}"),
            &format!("#define N(...) {bad}"),
            "declaration",
            "requires a variadic",
            if bad == "__VA_ARGS__" { "__VA_ARGS__ requires" } else { "__VA_OPT__ requires" },
        );
    }
}

#[test]
fn direct_pp_quoted_paste() {
    for (bad, word) in [("M(\"one\", two)", "\"one\"two"), ("M(\"one\", \"two\")", "\"one\"\"two\"")] {
        macro_call_pair(
            "M(x,y) x ## y",
            bad,
            "M(1, 2)",
            "declaration",
            &format!("## does not form a single token: '{word}'"),
        );
    }
}

#[test]
fn direct_pp_isolation() {
    let cli = Cli::new();
    for mode in MODES {
        for prefix in [
            "#endif extra",
            "#else 1",
            "#elif",
            "#elif NAME",
            "#elif 1 2",
            "#if 0\n#elif 2 +",
            "#if 0\n#elif 1 2\n#else\n#endif",
            "#if 0\n#elif NAME(1)\n#endif",
            "#if 0\n#elif 1 2\n#endif extra",
            "#if 1\n#else\n#else",
            "#if 1\n#else extra\n#else\n#endif",
            "#if 1\n#else\n#elif FLAG\n#endif",
            "#if 1\n#else\n#elif 0\n#elif 1\n#endif",
            "#if 1\n#else\n#else\n{\n#endif",
            "#if 0\n{\n#else\n#else\n#endif",
            "#if 1\n#else\nvoid main() {}\n#else\n#endif",
            "#if FLAG\n#else\n#else\n#endif",
            "#if 1\n#if 1\n#else\n#else\n#endif\n#endif",
            "#if 1\n#endif\n#endif",
            "#line 12\n#endif",
            "#if 08\n#endif\n#define X 1",
            "#if 09 + 1\n#endif",
            "#if 09\n#else\n#endif",
            "#if 0x\n#endif extra",
            "#if 1.0.1\n#endif",
            "#if 1i64\n#endif",
            "#if 0x1g\n#endif",
            "#if 18446744073709551616\n#endif",
            "#if '\\x141' + 1\n#endif",
            "#if '\\x141'\n#end\\\nif",
            "#if '\\q'\n#endif",
            "#define F(a b",
            "#define F(a b,)",
            "#define F(a = ) 1",
            "#define F(a b, x y) 1",
            "#define F(a b) 1e",
            "#define F(a b) #x",
            "#define F(\"p\", \"q\") 1",
            "#define F(\"p\" extra) 1",
            "#define F(\"p\") 1\nint64 y = F(1);",
            "#define \"name\"_suffix 1",
            "#define N __VA_OPT__",
            "#define N __VA_OPT__(1",
            "#define N __VA_ARGS__ __VA_OPT__(1)",
            "#define N __VA_ARGS__\nint64 y = N;",
            "#define N(x,y) x##y\nint64 g = N(\"one\",two) + N(1,2);",
            "#define N(x,y) x##y\nint64 g = N(\"one\",two); auto q = \"text\";",
            "#define N(x,y) x##y\nint64 g = N(\"one\",two) + 09;",
            "#define N(x,y) x##y\nint64 g = N(\"one\",two + b);",
            "#define N(x,y) x##y\nint64 g = N(\"one\"_q,+);",
            "#define N(x,y) x##y\nint64 g = N(\"one\",two;",
        ] {
            assert!(cli.diagnostics(mode, &format!("{prefix}\n{MAIN}"), 2).is_empty(), "{prefix}");
        }
        for source in [
            "#endif\n",
            "#if 1\n#else\n#else\n#endif\nvoid main() {",
            "#if 0\n#elif 1 2\n#endif\nvoid main() {}\nauto n =",
            "#if 09\n#endif\nstruct S { void main() {} };",
            "void main() {}\n#define F(a = ",
            "void main() {}\n#define F(a b) x +",
            "void main() {}\n#define N __VA_ARGS__",
            "void main() {}\n#elif 1",
            "void main() {}\n#define N __VA_OPT__",
        ] {
            assert!(cli.diagnostics(mode, source, 2).is_empty(), "{source}");
        }
        for ok in [
            "#define N(x,y) x##y\nint64 g = N(\"one\"_q,two);",
            "#if 1\n#elif 1 2\n#endif",
            "#if 0\n#elif 1\n#else\n#endif",
            "#if L'\\x141'\n#endif",
            "#define N 1",
        ] {
            cli.lint(mode, &format!("{ok}\n{MAIN}"), Expect::default());
        }
    }
}

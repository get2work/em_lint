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

use super::*;

fn independent(source: &str, rule: &str, line: u32) {
    let cli = Cli::new();
    for mode in MODES {
        let only = |rule: &str| cli.diagnostics(&[mode, &["--rules", rule]].concat(), source, 1);
        let selected = only(rule);
        assert_eq!(selected.len(), 1);
        assert_eq!(selected[0]["line"], line);
        assert_eq!(selected[0]["severity"], "error");
        let peer = only("convert");
        assert_eq!(peer.len(), 1);
        assert_eq!(cli.diagnostics(&[mode, &["--skip", rule]].concat(), source, 1), peer);
        assert_eq!(cli.diagnostics(&[mode, &["--skip", "convert"]].concat(), source, 1), selected);
        let both = cli.diagnostics(mode, source, 1);
        assert_eq!(both.len(), 2);
        assert!(both.contains(&selected[0]) && both.contains(&peer[0]));
    }
}

#[test]
fn selected_capture() {
    let cli = Cli::new();
    let source = "int64 total = 3; using Width = uint64;\nvoid main() { if constexpr (sizeof(Width) == 8) { auto save = [&total]() { return total; }; } }";
    cli.check_pair(source, &source.replace("== 8", "== 4"), "scope", 2);
    cli.check_pair(&source.replace("Width) == 8", "int64) > 4"), &source.replace("[&total]", "[]"), "scope", 2);
    cli.accepted(&[
        &source.replace("sizeof(Width) == 8", "false"),
        &source.replace("auto save", "int64 total = 1; auto save"),
        &source.replace("if constexpr", "using Width = int32; if constexpr"),
        &source.replace("if constexpr", "{ return; } if constexpr"),
        &source.replace("if constexpr", "if constexpr (false) {} else { return; } if constexpr"),
        &source.replace("if constexpr", "if constexpr (false) if constexpr"),
        &source.replace("auto save", "return; defer { auto save").replace("; } }", "; } } }"),
    ]);
    independent(&source.replace("if constexpr", "int64* p = \"x\"; if constexpr"), "scope", 2);
}

#[test]
fn selected_return_and_lambda() {
    let cli = Cli::new();
    let source = "void main() { if constexpr (sizeof(int32) > 4) { } else {\n return \"ready\"; } }";
    cli.check_pair(source, &source.replace("int32", "int64"), "return", 2);
    let source = "void main() { if constexpr (sizeof(int64) > 4) { auto work = [](int32 k) { switch (k) { int64 n = 1;\n case 2: break; } }; } }";
    cli.check_pair(source, &source.replace("int64 n = 1;", ""), "switch", 2);
}

#[test]
fn formed_operator() {
    let cli = Cli::new();
    for source in [
        "void main() { if constexpr (sizeof(int32) > 4) { struct Flag {\n int32 operator!(int32 x) { return 1; } }; } }",
        "void main() { match (1) { 1 => { struct Flag {\n int32 operator!(int32 x) { return 1; } }; }, _ => {} }; }",
    ] {
        cli.check_pair(source, &source.replace("int32 x", ""), "declaration", 2);
    }
}

#[test]
fn formed_case() {
    let cli = Cli::new();
    let source =
        "void main() { int32 k = 2; switch (k) { if constexpr (sizeof(int32) == 4) {} else {\n case 2: break; } } }";
    cli.check_pair(source, &source.replace("case 2:", ""), "switch", 2);
    cli.accepted(&[&source.replace("case 2: break;", "switch (k) { case 2: break; }")]);
}

#[test]
fn callable_formation() {
    let cli = Cli::new();
    let head = "bool left = true; int64 wide(int64 n) { return n; } int32 small(int32 n) { return n; }";
    for (before, after) in [
        ("void run() { return;", "} void main() { run(); }"),
        ("template<class T> void f() {} template<> void f<int32>() {", "} void main() {}"),
        ("void main() { struct Item { void f() {", "} }; Item item; }"),
        ("struct Item { int64 n = []() -> int64 {", "return 0; }(); }; void main() {}"),
    ] {
        let source = format!("{head} {before}\nauto f1 = left ? wide : small; {after}");
        cli.check_pair(&source, &source.replace(": small", ": wide"), "operand", 2);
        let closures = source.replace("wide : small", "[](int32 v) { return 1; } : [](int64 v) { return 2; }");
        cli.check_pair(&closures, &closures.replace("int64 v", "int32 v"), "operand", 2);
    }
    let source = format!("{head}\nvoid main() {{ int64* p = \"x\"; return; auto f1 = left ? wide : small; }}");
    independent(&source, "operand", 2);
    cli.accepted(&[
        &format!("{head} template<class T> void f() {{ auto f1 = left ? wide : small; }} void main() {{}}"),
        &format!("{head} template<class T> struct X {{}}; template<> struct X<int32> {{ int64 n = []() -> int64 {{ auto f1 = left ? wide : small; return 0; }}(); }}; void main() {{}}"),
        &format!("{head} void main() {{ return; defer {{ auto f1 = left ? wide : small; }} }}"),
    ]);
}

#[test]
fn closure_scalar_and_match() {
    let cli = Cli::new();
    let capture =
        "int32 value = 1; bool ok = true; void main() { return;\n auto x = ok ? [&]() { return value; } : 2; }";
    cli.check_pair(capture, &capture.replace("[&]() { return value; }", "value"), "operand", 2);
    let source =
        "void test(int32 k) {\n auto x = match (k) { 1 => [](int32 a) { return a; }, _ => 1.5 }; } void main() {}";
    cli.check_pair(source, &source.replace("[](int32 a) { return a; }", "3.0"), "operand", 2);
    let local = "void main() { struct Table { bool ready = true; void test() {\n auto x = match (ready) { true => 1, _ => []() { return 2; } }; } }; Table t; }";
    cli.check_pair(local, &local.replace("[]() { return 2; }", "2"), "operand", 2);
}

#[test]
fn shared_choice_by_value() {
    let cli = Cli::new();
    let source = "struct Row { int32 id; }; struct Entry : Row {}; void main() { bool first = true; std::shared_ptr<Row> a; std::shared_ptr<Entry> b;\n auto choice = first ? b : a; }";
    for ty in ["auto", "std::shared_ptr<Row>"] {
        let source = source.replace("auto choice", &format!("{ty} choice"));
        cli.check_pair(&source, &source.replace(" choice =", "& choice ="), "operand", 2);
        cli.accepted(&[&source.replace("? b", "? a")]);
    }
}

#[test]
fn discarded_lookup() {
    let cli = Cli::new();
    let source = "void main() { if constexpr (false) { auto fn = [](auto arg) {\n absent(1); }; } }";
    cli.check_pair(source, &format!("void absent(int32) {{}} {source}"), "undeclared", 2);
    for mode in MODES {
        cli.diagnostics(&[mode, &["--allow", "absent"]].concat(), source, 0);
        cli.diagnostics(&[mode, &["--allow", "other"]].concat(), source, 1);
    }
    cli.accepted(&[
        &source.replace("absent(1);", "arg(1);"),
        &source.replace("absent(1);", "arg.absent(1);"),
        "namespace detail {} void main() { if constexpr (false) { detail::missing_t row; } }",
    ]);
}

#[test]
fn discarded_setter() {
    let cli = Cli::new();
    let source = "struct Level { explicit Level(int32 n) {} }; void main() { if constexpr (sizeof(int32) > 4) { struct Row { property int32 index { get { return 1; } set {\n Level v = {2}; } } }; } }";
    cli.check_pair(source, &source.replace("v = {2}", "v{2}"), "convert", 2);
}

#[test]
fn shared_choice_read() {
    let cli = Cli::new();
    let source = "struct Row { int32 id; }; struct Item : Row {}; void main() { bool test = true; std::shared_ptr<Row> x; std::shared_ptr<Item> y; int32 n;\n n = (test ? y : x)->id; }";
    cli.check_pair(source, &source.replace("? y", "? x"), "operand", 2);
    cli.accepted(&[&source.replace("n = (test", "{ return; } n = (test")]);
}

#[test]
fn discarded_name_and_suffix_peers() {
    let peer = "int64* p = \"x\";";
    for (name, rule) in [("auto act = [](auto arg) { absent(2); };", "undeclared"), ("int64 sum = 5_000;", "literal")] {
        independent(&format!("void main() {{ {peer} if constexpr (false) {{ {name} }} }}"), rule, 1);
        independent(&format!("void main() {{ if constexpr (false) {{ {name} }} {peer} }}"), rule, 1);
    }
}

#[test]
fn case_in_selected_template() {
    let cli = Cli::new();
    let source = "template<class T> int64 run() { int32 n = 1; switch (n) { if constexpr (sizeof(int32) == 4) {} else {\n case 2: break; } } return 0; } void main() { run<int64>(); }";
    cli.check_pair(source, &source.replace("case 2:", ""), "switch", 2);
    cli.accepted(&[
        &source.replace("run<int64>();", ""),
        &source.replace("run<int64>();", "if constexpr (false) { run<int64>(); }"),
        &source.replace("run<int64>();", "bool test = noexcept(run<int64>());"),
        &source.replace("run<int64>();", "{ return; } run<int64>();"),
    ]);
}

#[test]
fn deferred_choice() {
    let cli = Cli::new();
    for source in [
        "void notify() {} void main() { struct Entry { int32 f() {\n defer (void)(true ? notify() : 2); return 0; } }; Entry item; }",
        "void notify() {} void main() { struct Entry { int32 n = []() -> int32 {\n defer (void)(true ? notify() : 2); return 0; }(); }; Entry item; }",
    ] {
        cli.check_pair(source, &source.replace("notify() : 2", "1 : 2"), "operand", 2);
        cli.accepted(&[&source.replace("defer", "return 1; defer"), &source.replace("defer", "{ return 1; } defer")]);
    }
}

#[test]
fn constructor_choice() {
    let cli = Cli::new();
    let source = "void notify() {} void main() { if constexpr (false) { struct Entry { Entry() {\n int64 code = true ? notify() : 1; } }; } }";
    cli.check_pair(source, &source.replace("notify() : 1", "1 : 1"), "operand", 2);
    cli.check_pair(
        &source.replace("constexpr (false)", "constexpr (sizeof(int64) > 4)"),
        &source.replace("notify() : 1", "1 : 1"),
        "operand",
        2,
    );
    cli.accepted(&[&source.replace("int64 code", "{ return; } int64 code")]);
}

#[test]
fn deferred_choice_needs_reached_construction() {
    let cli = Cli::new();
    let source = "void notify() {} void main() { struct Row { int32 n = []() -> int32 { defer (void)(true ? notify() : 2); return 0; }(); }; Row item; }";
    for prefix in ["{ return; }", "if constexpr (true) return;", "if (true) { return; } else { return; }", "return;"] {
        let quiet = source.replace("Row item;", &format!("{prefix} Row item;"));
        for mode in MODES {
            cli.diagnostics(mode, &quiet, 0);
            cli.diagnostics(&[mode, &["--rules", "operand"]].concat(), &quiet, 0);
        }
    }
    cli.check_pair(source, &source.replace("Row item;", ""), "operand", 1);
    for mode in MODES {
        let reached = source.replace("Row item;", "if constexpr (false) { return; } Row item;");
        cli.lint(mode, &reached, error("operand"));
        cli.diagnostics(&[mode, &["--skip", "operand"]].concat(), &reached, 0);
    }
}

#[test]
fn selected_capture_needs_reached_branch() {
    let cli = Cli::new();
    let branch = "if constexpr (sizeof(int32) == 4) { auto save = [&total]() { return total; }; }";
    let program = |prefix: &str| format!("int32 total = 3; void main() {{ {prefix} {branch} }}");
    for prefix in [
        "do { return; } while (false);",
        "switch (0) { default: return; }",
        "{ switch (1) { case 1: return; default: { return; } } }",
    ] {
        for mode in MODES {
            let source = program(prefix);
            cli.diagnostics(mode, &source, 0);
            cli.diagnostics(&[mode, &["--rules", "scope"]].concat(), &source, 0);
        }
    }
    for prefix in [
        "do { break; } while (false);",
        "do { if (true) break; return; } while (false);",
        "do { if (true) continue; return; } while (false);",
        "switch (0) { case 1: return; }",
        "switch (0) { case 0: break; default: return; }",
    ] {
        let source = program(prefix);
        cli.check_pair(&source, &source.replace("[&total]", "[]"), "scope", 1);
    }
}

#[test]
fn selected_template_needs_reached_call() {
    let cli = Cli::new();
    let source = "template<class T> void run() { switch (1) { if constexpr (sizeof(int32) == 4) {} else { case 1: break; } } } void main() { run<int32>(); }";
    for prefix in ["switch (0) { default: return; }", "do { return; } while (false);"] {
        let quiet = source.replace("run<int32>();", &format!("{prefix} run<int32>();"));
        cli.check_pair(source, &quiet, "switch", 1);
        let calls = "void use() { run<int32>(); }";
        for mode in MODES {
            cli.lint(mode, &format!("{quiet} {calls}"), error("switch"));
            cli.lint(mode, &quiet.replace("void main", &format!("{calls} void main")), error("switch"));
            cli.diagnostics(&[mode, &["--skip", "switch"]].concat(), &quiet, 0);
        }
    }
}

#[test]
fn compound_demand_after_selected_call() {
    let cli = Cli::new();
    let header = "vec3& operator*=(vec3& v, float64 f) { return v; }";
    let halt = "[[noreturn]] void halt() { throw 1; }";
    let program = |decl: &str, prefix: &str| {
        format!("{header} {decl} void f(vec2 v, int32* p) {{ std::map<int32, int32> m; {prefix} m[p] += 1; v *= 1.5; }} {MAIN}")
    };
    for mode in MODES {
        let only = [mode, &["--rules", "operand"]].concat();
        let expected = cli.diagnostics(&only, &program(halt, ""), 1);
        assert_eq!(expected.len(), 2);
        for args in [mode.to_vec(), only, [mode, &["--allow", "halt"]].concat()] {
            cli.lint(&args, &program(halt, "halt();"), Expect::default());
            for prefix in ["noexcept(halt());", "defer halt();", "auto f = []() { halt(); };"] {
                assert_eq!(cli.diagnostics(&args, &program(halt, prefix), 1), expected);
            }
            let overload = "[[noreturn]] void halt(int32 n) { throw n; } void halt() {}";
            assert_eq!(cli.diagnostics(&args, &program(overload, "halt();"), 1), expected);
            cli.lint(&args, &program(overload, "halt(3);"), Expect::default());
        }
        cli.lint(&[mode, &["--skip", "operand"]].concat(), &program(halt, ""), Expect::default());
    }
}

#[test]
fn selected_demand_after_exits() {
    let cli = Cli::new();
    let select = "if constexpr (sizeof(int32) == 4) { auto fn = [&q]() { return q; }; }";
    let row = "struct Row { int32 n = []() -> int32 { defer (void)(true ? notify() : 2); return 0; }(); };";
    let template =
        "template<class T> void run() { switch (1) { if constexpr (sizeof(int32) == 4) {} else { case 1: break; } } }";
    for (rule, header, local, use_site) in [
        ("scope", "", "", select),
        ("operand", "void notify() {}", row, "Row x;"),
        ("switch", template, "", "run<int32>();"),
    ] {
        let program = |prefix: &str| {
            format!("[[noreturn]] void halt() {{ throw 1; }} int32 q = 1; {header} void main() {{ {local} {prefix} {use_site} }}")
        };
        for mode in MODES {
            let only = [mode, &["--rules", rule]].concat();
            for prefix in [
                "halt();",
                "while (true) {}",
                "for (;;) {}",
                "do {} while (true);",
                "while (1) { continue; }",
                "try { return; } catch (int32 e) { return; }",
            ] {
                cli.lint(mode, &program(prefix), Expect::default());
                cli.lint(&only, &program(prefix), Expect::default());
            }
            for prefix in [
                "noexcept(halt());",
                "if (q) halt();",
                "while (q) {}",
                "for (;;) { if (q) break; }",
                "try { halt(); } catch (int32 e) {}",
            ] {
                cli.lint(&only, &program(prefix), error(rule));
            }
            if rule == "switch" {
                let live = "void other() { run<int32>(); }";
                let dead = program("halt();");
                cli.lint(mode, &format!("{dead} {live}"), error(rule));
                cli.lint(mode, &dead.replace("void main", &format!("{live} void main")), error(rule));
            }
        }
    }
}

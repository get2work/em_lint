use super::*;

fn format_call(count: usize) -> String {
    format!("std::format(\"{}\"{})", "{}".repeat(count), ", 1".repeat(count))
}

fn depth_warning() -> Expect<'static> {
    Expect { warning: Some("24 levels"), ..Expect::default() }
}

#[test]
fn wide_format_is_only_an_advisory() {
    let cli = Cli::new();
    let source = format!("void main() {{\n    auto s = {};\n}}", format_call(25));
    for mode in MODES {
        for args in [mode.to_vec(), [mode, &["--rules", "constant"]].concat()] {
            let report = cli.lint(&args, &source, depth_warning());
            let found = &report["diagnostics"][0];
            assert_eq!(found["severity"], "warning");
            assert_eq!(found["confidence"], "low");
            assert_eq!(found["rule"], "constant");
            assert_eq!(found["line"], 2);
            let message = found["message"].as_str().unwrap();
            assert!(message.contains("`std::format`") && message.contains("25 values") && message.contains("split"));
        }
        cli.lint(&[mode, &["--skip", "constant"]].concat(), &source, Expect::default());
        assert!(cli.diagnostics(mode, &source.replace("main", "helper"), 0).is_empty());
    }
}

#[test]
fn nested_format_in_an_include() {
    let cli = Cli::new();
    cli.write("main.em", "#include \"text.em\"\nvoid main() { show(3); }\n");
    let text = format!(
        "#pragma once\nvoid emit(const std::string& s) {{}}\nvoid show(int64 n) {{\n    emit(std::format(\"{{:d}}{}\", n,\n         n + 1{}));\n}}\n",
        "{}".repeat(27), ", n".repeat(26)
    );
    cli.write("text.em", &text);
    for mode in MODES {
        let report = cli.report(&[mode, &["--root", ".", "main.em"]].concat(), None, depth_warning());
        let found = &report["diagnostics"][0];
        assert_eq!(found["file"], "text.em");
        assert_eq!(found["line"], 4);
        assert!(found["message"].as_str().unwrap().contains("28 values"));
    }
}

#[test]
fn only_values_consumed_by_one_format_count() {
    let cli = Cli::new();
    let small = format_call(24);
    let wide = format_call(28);
    let repeated = format!("std::format(\"{}\", 1)", "{0}".repeat(40));
    let escaped = format!("std::format(\"{}\"{})", "{{}}".repeat(40), ", 1".repeat(28));
    let params = (0..32).map(|i| format!("int64 v{i}")).collect::<Vec<_>>().join(", ");
    cli.accepted(&[
        &format!("void main() {{ auto a = {small}; auto b = {small}; }}"),
        &format!("void main() {{ auto a = {repeated}; auto b = {escaped}; }}"),
        &format!("void main() {{ // {wide}\n /* {wide} */ auto s = \"{}\"; }}", wide.replace('"', "\\\"")),
        &format!("void main() {{ if constexpr (false) {{ auto a = {wide}; }} }}"),
        &format!("#if 0\nvoid f() {{ auto a = {wide}; }}\n#endif\nvoid main() {{}}"),
        &format!("void take({params}) {{}} void main() {{ take(0{}); }}", ", 0".repeat(31)),
        &format!("void main() {{ int64 x = {}1{}; {} }}", "(".repeat(30), ")".repeat(30), "x += 1; ".repeat(150)),
    ]);
}

#[test]
fn wrong_format_keeps_its_error() {
    let cli = Cli::new();
    let missing = format!("void main() {{ auto s = std::format(\"{}\"{}); }}", "{}".repeat(26), ", 1".repeat(25));
    for mode in MODES {
        let report = cli.lint(mode, &missing, error("constant"));
        assert!(report["findings"][0]["message"].as_str().unwrap().contains("needs 26 values"));
    }
}

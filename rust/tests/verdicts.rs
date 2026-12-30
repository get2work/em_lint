use std::path::Path;
use std::process::Command;

fn programs(name: &str) -> Vec<(String, String)> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(name);
    let text = std::fs::read_to_string(path).expect("readable").replace("\r\n", "\n");
    let sections = text.strip_prefix("== ").expect("a first section").split("\n== ");
    let split = |section: &str| {
        let (title, program) = section.split_once('\n').expect("a program");
        (title.to_string(), format!("{program}\n"))
    };
    sections.map(split).collect()
}

fn findings(file: &Path, program: &str, name: &str, expected: i32) -> String {
    std::fs::write(file, program).expect("writable");
    let run = Command::new(env!("CARGO_BIN_EXE_em_lint"))
        .arg("--deep")
        .arg(file)
        .output()
        .unwrap_or_else(|error| panic!("{name}: cannot run em_lint: {error}"));
    let code = run.status.code().unwrap_or_else(|| panic!("{name}: {run:?}"));
    assert_eq!(code, expected, "{name}: expected exit {expected}, got {code}: {run:?}");
    String::from_utf8(run.stdout).expect("text")
}

#[test]
#[should_panic(expected = "incomplete: expected exit 0, got 2")]
fn incomplete_run_cannot_pass_as_accepted() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("incomplete.em");
    findings(&file, "#include \"missing-verdict-input.em\"\n", "incomplete", 0);
}

#[test]
#[should_panic(expected = "clean: expected exit 1, got 0")]
fn clean_run_cannot_pass_as_rejected() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("clean.em");
    findings(&file, "int64 main() { return 0; }\n", "clean", 1);
}

#[test]
fn reference_return_in_discarded_size_branch() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("reference.em");
    let selected =
        "int64 f() { if constexpr (sizeof(int32) == 4) { return 1; } else { } }\nint64 main() { return 0; }\n";
    findings(&file, selected, "selected return", 0);
    for storage in ["", "static "] {
        let program = format!(
            "int64& f() {{ {storage}int64 x = 1; if constexpr (sizeof(int32) == 4) {{ }} else {{ return x; }} }}\nint64 main() {{ return 0; }}\n"
        );
        let found = findings(&file, &program, "discarded return", 1);
        let correct = found.lines().any(|line| {
            line.contains("reference.em:1: error") && line.contains("return: control reaches the end of `f`")
        });
        assert!(correct, "{found}");
    }
}

#[test]
fn accepted_programs_have_no_findings() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("accepted.em");
    let mut wrong = String::new();
    for (name, program) in programs("accepted.txt") {
        let found = findings(&file, &program, &name, 0);
        if found.contains(": error") {
            wrong += &format!("{name}: {found}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn rejected_programs_keep_their_finding() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("rejected.em");
    let mut wrong = String::new();
    for (title, program) in programs("rejected.txt") {
        let (name, wanted) = title.split_once(' ').expect("a name and what is found");
        if name.starts_with("names_") && !cfg!(feature = "model") {
            continue;
        }
        let found = findings(&file, &program, name, 1);
        let (line, message) = wanted.split_once(": ").expect("a line and a rule");
        let start = format!("rejected.em:{line}: ");
        if !found.lines().any(|one| one.starts_with(&start) && one.contains(message)) {
            wrong += &format!("{name}: wanted {wanted}, found {found}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
#[cfg(feature = "model")]
fn selected_size_declarations() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("selected.em");
    let mut wrong = String::new();
    for (test, local, message) in [
        ("sizeof(int64) > 4", "Flag<2> f;", "constant: the template argument 2 does not fit `On`"),
        ("sizeof(Word) == 8", "Row<float32, -2> r;", "constant: the template argument -2 does not fit `Count`"),
        ("sizeof(int64) > 4", "alignas(1) int64 n = 1;", "declaration: `n` needs an alignment of at least 8"),
        ("sizeof(int64) > 4", "alignas(8192) int64 n = 1;", "declaration: `n` asks for an alignment of 8192"),
        ("sizeof(int64) > 4", "std::vector<void> v;", "declaration: the elements of a `std::vector` cannot be `void`"),
        (
            "sizeof(int64) > 4",
            "std::vector<int64&> v;",
            "declaration: the elements of a `std::vector` cannot be `int64&`",
        ),
    ] {
        let program = format!(
            "template<bool On> struct Flag {{ }};\n\
             template<typename T, uint64 Count> struct Row {{ T one; }};\n\
             using Word = uint64;\n\
             void check() {{\n\
                 if constexpr (false) {{ {local} }}\n\
                 if constexpr (sizeof(int64) == 4) {{ {local} }}\n\
                 if constexpr ({test}) {{ println(1); {local} }}\n\
             }}\n\
             int64 main() {{ check(); return 0; }}\n"
        );
        let found = findings(&file, &program, local, 1);
        let wanted = |line: &str| line.starts_with("selected.em:7: ") && line.contains(message);
        if !found.lines().any(wanted) || found.contains("selected.em:5:") || found.contains("selected.em:6:") {
            wrong += &format!("{local}: {found}\n");
        }
    }
    assert!(wrong.is_empty(), "{wrong}");
}

#[cfg(feature = "model")]
#[test]
fn query_formation_checks_explicit_types_not_unread_calls() {
    let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join("formation.em");
    let program = |body: &str| format!("int32 take(int32 v) {{ return v; }}\nint64 main() {{ {body} return 0; }}\n");
    for body in [
        "int64 n = sizeof(take(new Missing()));",
        "auto& t = typeid(take(new Missing()));",
        "bool b = noexcept(take(new Missing()));",
        "int64 n = sizeof new Missing();",
        "int64 n = sizeof take(new Missing());",
        "decltype(new Missing()) item;",
        "decltype(take(new Missing())) item;",
        "int64 n = sizeof(1 + static_cast<Missing>(1));",
        "auto& t = typeid(1 + static_cast<Missing>(1));",
        "decltype(static_cast<Missing>(1))* p = nullptr;",
        "static_assert(sizeof(take(new Missing())) > 0);",
        "int64 raw[sizeof(take(new Missing()))];",
    ] {
        let found = findings(&file, &program(body), body, 1);
        assert!(
            found
                .lines()
                .any(|line| line.contains("formation.em:2: error")
                    && line.contains("undeclared: unknown type `Missing`")),
            "{body}: {found}"
        );
    }
    for body in [
        "int64 raw[sizeof(new Missing())];",
        "int64 n = sizeof(take(missing(1)));",
        "decltype(take(missing(1))) item;",
        "bool b = noexcept(take(missing(1)));",
    ] {
        findings(&file, &program(body), body, 0);
    }
}

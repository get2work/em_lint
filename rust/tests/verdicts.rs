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

#![cfg(feature = "cli")]

use std::fs::{self, File};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use serde_json::Value;

fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_em_lint"))
}

fn stdout(run: Output, code: i32) -> String {
    assert_eq!(run.status.code(), Some(code), "{run:?}");
    assert!(run.stderr.is_empty(), "{run:?}");
    String::from_utf8(run.stdout).unwrap()
}

#[test]
fn help_names_the_native_command() {
    let mut cmd = command();
    #[cfg(unix)]
    std::os::unix::process::CommandExt::arg0(&mut cmd, "em_lint.exe");
    let text = stdout(cmd.arg("--help").output().unwrap(), 0);
    assert!(text.starts_with("usage: em_lint [OPTIONS]"), "{text}");
    for example in ["  em_lint main.em", "  em_lint --deep --json main.em"] {
        assert!(text.lines().any(|line| line == example), "{text}");
    }
}

#[test]
fn version_matches_the_package() {
    let version = env!("CARGO_PKG_VERSION");
    let text = stdout(command().arg("--version").output().unwrap(), 0);
    assert_eq!(text.trim_end(), format!("em_lint {version}"));
    let json = stdout(command().args(["--version", "--json"]).output().unwrap(), 0);
    let report: Value = serde_json::from_str(&json).unwrap();
    assert_eq!(report["schema"], 1);
    assert_eq!(report["version"], version);
    assert_eq!(report["diagnostics"], serde_json::json!([]));
}

#[test]
fn self_test_reports_its_checks() {
    let text = stdout(command().arg("--self-test").output().unwrap(), 0);
    let mut checks = text.lines();
    let summary = checks.next_back().unwrap();
    let total = checks.clone().count();
    assert!(total > 0);
    for (index, check) in (1..).zip(checks) {
        assert!(check.starts_with(&format!("ok {index} - ")), "{check}");
    }
    assert_eq!(summary, format!("self-test: {total} passed"));
}

#[test]
fn quiet_files_and_piped_stdin() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("command");
    fs::create_dir_all(&dir).unwrap();
    for (name, source, code) in [
        ("clean.em", "int64 main() { return 0; }\n", 0),
        ("café.em", "int64 main() { return 0; }}\n", 1),
        ("lost.em", "#include \"absent.em\"\nint64 main() { return 0; }\n", 2),
    ] {
        fs::write(dir.join(name), source).unwrap();
        let disk = command().current_dir(&dir).args([name, "--quiet"]).output().unwrap();
        let mut child = command()
            .current_dir(&dir)
            .args(["--quiet", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
        let pipe = child.wait_with_output().unwrap();
        for (entry, run) in [(name, disk), ("<stdin>", pipe)] {
            if code == 2 {
                assert_eq!(run.status.code(), Some(code), "{run:?}");
                assert!(run.stdout.is_empty(), "{run:?}");
                let error = String::from_utf8(run.stderr).unwrap();
                let expected = if entry == "<stdin>" { "live #include" } else { "absent.em" };
                assert!(error.contains(expected), "{error}");
                continue;
            }
            let text = stdout(run, code);
            if code == 0 {
                assert!(text.is_empty(), "{text}");
            } else {
                assert!(text.starts_with(&format!("{entry}:1: balance:")), "{text}");
            }
        }
    }
}

#[test]
fn redirected_streams_keep_utf8() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("redirect");
    fs::create_dir_all(&dir).unwrap();
    let out = dir.join("out.txt");
    let err = dir.join("err.txt");
    let source = "string s = \"café 雪\";\n";
    fs::write(dir.join("accent.em"), source).unwrap();
    let run =
        command().current_dir(&dir).args(["-E", "accent.em"]).stdout(File::create(&out).unwrap()).output().unwrap();
    assert!(stdout(run, 0).is_empty());
    assert!(fs::read_to_string(&out).unwrap().contains(source));

    fs::write(dir.join("lost.em"), "#include \"雪.em\"\n").unwrap();
    let run = command().current_dir(&dir).arg("lost.em").stderr(File::create(&err).unwrap()).output().unwrap();
    assert_eq!(run.status.code(), Some(2), "{run:?}");
    assert!(run.stdout.is_empty());
    assert!(fs::read_to_string(err).unwrap().contains("雪.em"));
    let run =
        command().current_dir(&dir).args(["lost.em", "--json"]).stdout(File::create(&out).unwrap()).output().unwrap();
    assert!(stdout(run, 2).is_empty());
    let report: Value = serde_json::from_slice(&fs::read(out).unwrap()).unwrap();
    assert_eq!(report["schema"], 1);
    assert_eq!(report["status"], "incomplete");
    assert_eq!(report["complete"], false);
    assert!(report["problems"][0].as_str().unwrap().contains("雪.em"));
}

#[cfg(feature = "model")]
#[test]
fn lexical_error_is_a_finding_only_in_lint_mode() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lexical");
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("entry.em"), "int64 main() {\n  return 42e-;\n}\n").unwrap();
    let lint = command().current_dir(&dir).args(["--quiet", "entry.em"]).output().unwrap();
    assert_eq!(
        stdout(lint, 1).trim(),
        "entry.em:2: literal: floating literal `42e-` has no exponent digits (column 10)"
    );
    let expand = command().current_dir(&dir).args(["-E", "entry.em"]).output().unwrap();
    assert_eq!(expand.status.code(), Some(2));
    assert!(expand.stdout.is_empty());
    assert_eq!(String::from_utf8(expand.stderr).unwrap().trim(), "error: entry.em:2: invalid number: 42e-");
    for data in [b"\xff".as_slice(), b"\0"] {
        fs::write(dir.join("entry.em"), [b"void main() { _Pragma; }".as_slice(), data].concat()).unwrap();
        let lint = command().current_dir(&dir).args(["--json", "entry.em"]).output().unwrap();
        let report: Value = serde_json::from_str(&stdout(lint, 2)).unwrap();
        assert_eq!(report["complete"], false);
        assert_eq!(report["diagnostics"], serde_json::json!([]));
    }
}

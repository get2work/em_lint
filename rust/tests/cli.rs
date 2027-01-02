#![cfg(all(feature = "cli", feature = "forms"))]

use serde_json::{json, Value};
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, Instant};

#[path = "cli/arms.rs"]
mod arms;
#[path = "cli/cases.rs"]
mod cases;
#[path = "cli/constructors.rs"]
mod constructors;
#[path = "cli/deduction.rs"]
mod deduction;
#[path = "cli/depth.rs"]
mod depth;
#[path = "cli/names.rs"]
mod names;
#[path = "cli/obligations.rs"]
mod obligations;
#[path = "cli/options.rs"]
mod options;
#[path = "cli/specialization.rs"]
mod specialization;
#[path = "cli/types.rs"]
mod types;

const MODES: [&[&str]; 2] = [&[], &["--deep"]];
const MAIN: &str = "int64 main() { return 0; }\n";

fn entry(source: &str) -> String {
    if source.match_indices("main").any(|(i, _)| {
        !source[..i].ends_with(|c: char| c.is_alphanumeric() || c == '_')
            && source[i + 4..].trim_start().starts_with('(')
    }) {
        return source.to_string();
    }
    let newline = if source.ends_with('\n') { "" } else { "\n" };
    format!("{source}{newline}{MAIN}")
}

struct Cli {
    dir: PathBuf,
}

impl Drop for Cli {
    fn drop(&mut self) {
        if let Err(error) = fs::remove_dir_all(&self.dir) {
            eprintln!("cannot remove {}: {error}", self.dir.display());
        }
    }
}

struct Output {
    stdout: String,
    stderr: String,
}

impl Output {
    fn json(&self) -> Value {
        serde_json::from_str(&self.stdout).unwrap_or_else(|error| panic!("{error}\n{}", self.stdout))
    }
}

fn read(mut stream: impl Read) -> String {
    let mut text = String::new();
    stream.read_to_string(&mut text).unwrap();
    text.replace("\r\n", "\n")
}

#[derive(Default)]
struct Expect<'a> {
    error: Option<&'a str>,
    warning: Option<&'a str>,
    problem: Option<&'a str>,
}

fn error(rule: &str) -> Expect<'_> {
    Expect { error: Some(rule), ..Expect::default() }
}

fn problem(message: &str) -> Expect<'_> {
    Expect { problem: Some(message), ..Expect::default() }
}

impl Cli {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut root = PathBuf::from(env!("CARGO_TARGET_TMPDIR"));
        if !root.starts_with(manifest.parent().unwrap()) {
            root = manifest.join("target/tmp");
        }
        fs::create_dir_all(&root).unwrap();
        loop {
            let dir = root.join(format!("cli-{}-{}", process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
            match fs::create_dir(&dir) {
                Ok(()) => return Self { dir },
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot create {}: {e}", dir.display()),
            }
        }
    }

    fn write(&self, file: &str, text: &str) {
        fs::write(self.dir.join(file), text).unwrap();
    }

    #[track_caller]
    fn run(&self, args: &[&str], input: &str, codes: &[i32]) -> Output {
        let mut child = Command::new(env!("CARGO_BIN_EXE_em_lint"))
            .current_dir(&self.dir)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let stdout = child.stdout.take().unwrap();
        let stderr = child.stderr.take().unwrap();
        let stdout = thread::spawn(move || read(stdout));
        let stderr = thread::spawn(move || read(stderr));
        let mut stdin = child.stdin.take().unwrap();
        let bytes = input.as_bytes().to_vec();
        let writer = thread::spawn(move || stdin.write_all(&bytes));
        let start = Instant::now();
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break status;
            }
            if start.elapsed() >= Duration::from_secs(30) {
                let _ = child.kill();
                child.wait().unwrap();
                panic!("timeout: {args:?}\n{input}");
            }
            thread::sleep(Duration::from_millis(1));
        };
        if let Err(e) = writer.join().unwrap() {
            assert_eq!(e.kind(), io::ErrorKind::BrokenPipe, "{e}");
        }
        let stdout = stdout.join().unwrap();
        let stderr = stderr.join().unwrap();
        assert!(
            status.code().is_some_and(|code| codes.contains(&code)),
            "{args:?}: expected {codes:?}, got {status}\n{input}\n{stdout}\n{stderr}"
        );
        Output { stdout, stderr }
    }

    #[track_caller]
    fn cli(&self, args: &[&str], input: &str, code: i32) -> Output {
        self.run(args, input, &[code])
    }

    #[track_caller]
    fn report(&self, args: &[&str], source: Option<&str>, expected: Expect) -> Value {
        let mut args = [&["--json"][..], args].concat();
        let input = match source {
            Some(source) => {
                args.push("-");
                entry(source)
            }
            None => String::new(),
        };
        let code = if expected.problem.is_some() { 2 } else { i32::from(expected.error.is_some()) };
        let output = self.cli(&args, &input, code);
        assert_eq!(output.stderr, "");
        let report = output.json();
        assert_eq!(report["schema"], 1);
        assert!(report["diagnostics"].is_array());
        assert_eq!(report["status"], ["complete", "findings", "incomplete"][code as usize]);
        assert_eq!(report["complete"], code != 2);
        let rules: Vec<_> =
            report["findings"].as_array().unwrap().iter().map(|f| f["rule"].as_str().unwrap()).collect();
        assert_eq!(rules, expected.error.as_slice(), "{args:?}\n{input}\n{report}");
        for (key, message) in [("problems", expected.problem), ("warnings", expected.warning)] {
            let messages = report[key].as_array().unwrap();
            assert_eq!(messages.len(), usize::from(message.is_some()), "{args:?}\n{input}\n{report}");
            if let Some(message) = message {
                assert!(messages[0].as_str().unwrap().contains(message), "{report}");
            }
        }
        report
    }

    #[track_caller]
    fn lint(&self, args: &[&str], source: &str, expected: Expect) -> Value {
        self.report(args, Some(source), expected)
    }

    #[track_caller]
    fn main_file(&self, mode: &[&str], expected: Expect) -> Value {
        self.report(&[mode, &["main.em"]].concat(), None, expected)
    }

    #[track_caller]
    fn diagnostics(&self, args: &[&str], source: &str, code: i32) -> Vec<Value> {
        let args = [&["--json"][..], args, &["-"]].concat();
        let mut report = self.cli(&args, source, code).json();
        let diagnostics = std::mem::take(report["diagnostics"].as_array_mut().unwrap());
        for item in &diagnostics {
            for key in ["rule", "line", "message", "severity"] {
                assert!(item.get(key).is_some(), "missing {key}: {item}");
            }
        }
        diagnostics
    }

    #[track_caller]
    fn accepted(&self, sources: &[&str]) {
        for source in sources {
            for mode in MODES {
                self.lint(mode, source, Expect::default());
            }
        }
    }

    #[track_caller]
    fn rejected(&self, rule: &str, cases: &[(&str, u32, &str)]) {
        for &(source, line, message) in cases {
            for mode in MODES {
                let report = self.lint(mode, source, error(rule));
                let found = &report["findings"][0];
                assert_eq!(found["line"], line, "{mode:?}\n{source}");
                assert_eq!(found["message"], message, "{mode:?}\n{source}");
            }
        }
    }

    #[track_caller]
    fn check_pair(&self, broken: &str, repaired: &str, rule: &str, line: u32) {
        for mode in MODES {
            let report = self.lint(mode, broken, error(rule));
            let found = &report["findings"][0];
            assert_eq!(found["file"], "<stdin>");
            assert_eq!(found["line"], line, "{mode:?}\n{broken}");
            assert!(!found["message"].as_str().unwrap().is_empty());
            self.lint(mode, repaired, Expect::default());
        }
    }

    #[track_caller]
    fn undeclared(&self, source: &str, expected: &[(u32, &str)]) {
        let main = entry(source);
        let mut inputs = vec![(main.as_str(), "error")];
        if main != source && !expected.iter().any(|(_, message)| message.ends_with("never defined")) {
            inputs.push((source, "warning"));
        }
        for (input, severity) in inputs {
            for mode in MODES {
                let code = i32::from(!expected.is_empty() && severity == "error");
                let found = self.diagnostics(mode, input, code);
                assert_eq!(found.len(), expected.len(), "{mode:?}\n{input}\n{found:?}");
                for (d, &(line, message)) in found.iter().zip(expected) {
                    assert_eq!(d["rule"], "undeclared", "{input}");
                    assert_eq!(d["line"], line, "{input}");
                    assert_eq!(d["message"], message, "{input}");
                    assert_eq!(d["severity"], severity, "{input}");
                }
            }
        }
    }
}

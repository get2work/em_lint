#![cfg(feature = "cli")]

use std::env;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Component, Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant, SystemTime};

use em_lint::base::{masked, strip_comments};
use serde_json::{json, Value};

#[path = "compile_gate/tests.rs"]
mod tests;

em_lint::patterns! {
    MAIN = [r"(?<![\w:.])main\s*\([^()]*\)\s*(?:const\s*)?\{"];
    MISSING_FILE = [r"\b(?:module|include) not found\b"];
    DLL = [r"\bdll\b"];
    SKIP = [r"\b(?:import|extern|visit)\b|#\s*include\b"];
}

const TIMEOUT: Duration = Duration::from_secs(30);
const CLASSES: [&str; 8] = [
    "COMPILE_OK",
    "EXPECTED_REJECTION",
    "FALSE_POSITIVE",
    "FALSE_NEGATIVE",
    "FFI_PERMISSION",
    "EXPECTED_PREPROCESSING_FAILURE",
    "UNSUPPORTED",
    "INFRASTRUCTURE_FAILURE",
];

struct Reply {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

fn capture(command: &mut Command, out: &Path, timeout: Duration) -> io::Result<Reply> {
    let stdout = out.join("stdout.txt");
    let stderr = out.join("stderr.txt");
    let mut child = command.stdout(File::create(&stdout)?).stderr(File::create(&stderr)?).spawn()?;
    let start = Instant::now();
    let status = loop {
        let result = child.try_wait();
        if start.elapsed() >= timeout || result.is_err() {
            if child.kill().is_ok() {
                let _ = child.wait();
            }
            result?;
            return Err(io::Error::new(io::ErrorKind::TimedOut, format!("timed out after {timeout:?}")));
        }
        if let Some(status) = result? {
            break status;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    Ok(Reply { code: status.code(), stdout: fs::read_to_string(stdout)?, stderr: fs::read_to_string(stderr)? })
}

fn verdict(reply: Reply) -> (&'static str, String) {
    let text = format!("{}{}", reply.stdout, reply.stderr).trim().to_owned();
    if text.is_empty() {
        let code = reply.code.map_or_else(|| "unknown".to_owned(), |code| code.to_string());
        return ("infrastructure", format!("empty reply, exit code {code}"));
    }
    let Ok(value) = serde_json::from_str::<Value>(&text) else {
        return ("infrastructure", text);
    };
    if value.get("error").is_some() || value.get("code").is_some() || text.contains("Traceback (most recent call last)")
    {
        return ("infrastructure", text);
    }
    let diagnostic = |error: &Value| {
        let Some(message) = error.as_str() else { return false };
        let message = message.trim().to_ascii_lowercase();
        !message.is_empty()
            && !["connection", "timed out", "timeout", "server error", "socket closed"]
                .iter()
                .any(|word| message.contains(word))
    };
    let outcome = match (reply.code, value["ok"].as_bool(), value.get("errors")) {
        (Some(0), Some(true), None) => "compiled",
        (Some(0), Some(true), Some(Value::Array(errors))) if errors.is_empty() => "compiled",
        (Some(1), Some(false), Some(Value::Array(errors))) if !errors.is_empty() && errors.iter().all(diagnostic) => {
            "rejected"
        }
        _ => "infrastructure",
    };
    (outcome, text)
}

fn classify(expect: &str, outcome: &str, text: &str) -> &'static str {
    match (expect, outcome) {
        (_, "infrastructure") => "INFRASTRUCTURE_FAILURE",
        _ if text.contains("requires FFI permission") => "FFI_PERMISSION",
        ("problem", "compiled") => "UNSUPPORTED",
        ("problem", "rejected") => "EXPECTED_PREPROCESSING_FAILURE",
        ("clean", "compiled") => "COMPILE_OK",
        ("clean", "rejected") => "FALSE_NEGATIVE",
        ("broken", "rejected") if MISSING_FILE.is_match(text) => "UNSUPPORTED",
        ("broken", "rejected") => "EXPECTED_REJECTION",
        ("broken", "compiled") => "FALSE_POSITIVE",
        _ => "INFRASTRUCTURE_FAILURE",
    }
}

struct Fixture<'a> {
    file: &'a str,
    expect: &'a str,
    ffi: bool,
    proof: Vec<String>,
}

fn fixture(item: &Value) -> io::Result<Fixture<'_>> {
    let file = item["file"].as_str().unwrap_or_default();
    let expect = item["expect"].as_str().unwrap_or_default();
    if !file.ends_with(".em")
        || file.contains([':', '\\'])
        || !Path::new(file).components().all(|c| matches!(c, Component::Normal(_)))
        || !matches!(expect, "clean" | "broken" | "problem")
    {
        return Err(io::Error::other(format!("invalid fixture: {item}")));
    }
    let ffi = item.get("ffi").map(|v| serde_json::from_value(v.clone())).transpose()?.unwrap_or(false);
    let proof = item.get("compile_proof").map(|v| serde_json::from_value(v.clone())).transpose()?.unwrap_or_default();
    Ok(Fixture { file, expect, ffi, proof })
}

fn skipped(result: &mut Value, status: &str, detail: &str) -> io::Result<Option<PathBuf>> {
    result["status"] = json!(status);
    result["detail"] = json!(detail);
    Ok(None)
}

fn prepare(item: &Fixture, fixtures: &Path, out: &Path, result: &mut Value) -> io::Result<Option<PathBuf>> {
    if item.ffi {
        let mut detail = "not compiled".to_owned();
        if !item.proof.is_empty() {
            detail += &format!("; compile_proof {}", item.proof.join(", "));
        }
        return skipped(result, "FFI_PERMISSION", &detail);
    }
    let entry = fixtures.join(item.file);
    if !entry.canonicalize()?.starts_with(fixtures) || !entry.is_file() {
        return Err(io::Error::other("invalid fixture path"));
    }
    let (target, mut text) = if entry.ends_with("main.em") {
        result["flattened"] = json!(true);
        let mut command = Command::new(env!("CARGO_BIN_EXE_em_lint"));
        command.current_dir(entry.parent().unwrap()).args(["-E", "main.em"]).stdin(Stdio::null());
        let flat = capture(&mut command, out, TIMEOUT)?;
        if flat.code != Some(0) {
            let detail = format!("em_lint -E failed: {}{}", flat.stdout, flat.stderr);
            if flat.code != Some(2) || flat.stderr.trim().is_empty() || flat.stderr.contains("internal error:") {
                return Err(io::Error::other(detail));
            }
            let status = if item.expect == "clean" { "UNSUPPORTED" } else { "EXPECTED_PREPROCESSING_FAILURE" };
            return skipped(result, status, detail.trim_end());
        }
        (out.join("flat").join(item.file.replace('/', "__")), flat.stdout)
    } else {
        (out.join("sources").join(item.file), fs::read_to_string(entry)?)
    };
    let Ok(code) = strip_comments(&text).and_then(|s| masked(&s)) else {
        return skipped(result, "UNSUPPORTED", "not compiled: cannot tokenize source");
    };
    if DLL.is_match(&code) {
        return skipped(result, "FFI_PERMISSION", "not compiled");
    }
    if SKIP.is_match(&code) {
        return skipped(result, "UNSUPPORTED", "not compiled: excluded construct");
    }
    if !MAIN.is_match(&code) {
        text += "\nvoid main() {}\n";
    }
    fs::create_dir_all(target.parent().unwrap())?;
    File::create_new(&target)?.write_all(text.as_bytes())?;
    Ok(Some(target))
}

fn record(log: &mut File, entry: &Value) -> io::Result<()> {
    writeln!(log, "{entry}")?;
    log.sync_all()
}

fn summarize(results: Vec<Value>, total: usize) -> Value {
    let mut counts = json!({});
    for status in CLASSES {
        counts[status] = json!(results.iter().filter(|r| r["status"] == status).count());
    }
    let count = |key: &str| counts[key].as_u64().unwrap();
    let eligible = results.len() as u64
        - count("FFI_PERMISSION")
        - count("INFRASTRUCTURE_FAILURE")
        - count("EXPECTED_PREPROCESSING_FAILURE");
    let agree = count("COMPILE_OK") + count("EXPECTED_REJECTION");
    let agreement = (eligible != 0).then(|| (agree as f64 * 10000.0 / eligible as f64).round() / 100.0);
    let stopped = results.last().filter(|r| r["status"] == "INFRASTRUCTURE_FAILURE").map(|r| &r["file"]);
    json!({"counts": counts, "eligible": eligible, "agree": agree, "agreement": agreement,
        "complete": stopped.is_none(), "stopped_at": stopped, "not_run": total - results.len(), "results": results})
}

fn passed(report: &Value) -> bool {
    let eligible = report["eligible"].as_u64().unwrap_or(0);
    report["complete"] == true && eligible > 0 && report["agree"] == eligible
}

fn gate(
    fixtures: &Path,
    out: &Path,
    lock: &Path,
    mut progress: impl Write,
    mut validate: impl FnMut(&Path) -> io::Result<Reply>,
) -> io::Result<Value> {
    let lock = File::options().create(true).truncate(false).read(true).write(true).open(lock)?;
    lock.try_lock()?;
    let fixtures = fixtures.canonicalize()?;
    let manifest: Value = serde_json::from_slice(&fs::read(fixtures.join("manifest.json"))?)?;
    let items = manifest
        .get("fixtures")
        .unwrap_or(&manifest)
        .as_array()
        .ok_or_else(|| io::Error::other("expected a fixture list"))?;
    let items = items.iter().map(fixture).collect::<io::Result<Vec<_>>>()?;
    let total = items.len();
    fs::create_dir(out)?;
    let out = out.canonicalize()?;
    let mut log = File::create_new(out.join("journal.jsonl"))?;
    let mut results = Vec::new();
    for item in items {
        let n = results.len() + 1;
        let file = item.file;
        let mut result = json!({"file": file, "expect": item.expect});
        let reply = match prepare(&item, &fixtures, &out, &mut result) {
            Ok(Some(target)) => {
                writeln!(progress, "{n}/{total} compiling {file}")?;
                progress.flush()?;
                let timestamp =
                    SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default().as_millis();
                record(&mut log, &json!({"file": file, "compiling": timestamp}))?;
                Some(validate(&target))
            }
            Ok(None) => None,
            Err(error) => Some(Err(error)),
        };
        if let Some(reply) = reply {
            let (outcome, detail) = reply.map(verdict).unwrap_or_else(|error| ("infrastructure", error.to_string()));
            result["status"] = json!(classify(item.expect, outcome, &detail));
            result["outcome"] = json!(outcome);
            result["detail"] = json!(detail);
        }
        record(&mut log, &result)?;
        let status = result["status"].as_str().unwrap();
        if !matches!(status, "COMPILE_OK" | "EXPECTED_REJECTION") {
            writeln!(progress, "{n}/{total} {status} {file}\n    {}", result["detail"].as_str().unwrap())?;
        }
        let stopped = status == "INFRASTRUCTURE_FAILURE";
        results.push(result);
        if stopped {
            break;
        }
    }
    let report = summarize(results, total);
    let mut summary = File::create_new(out.join("results.json"))?;
    writeln!(summary, "{report:#}")?;
    summary.sync_all()?;
    for status in CLASSES {
        write!(progress, "{status}={} ", report["counts"][status])?;
    }
    write!(progress, "\neligible agreement: {}/{}", report["agree"], report["eligible"])?;
    if !report["agreement"].is_null() {
        write!(progress, " ({}%)", report["agreement"])?;
    }
    writeln!(progress)?;
    if let Some(file) = report["stopped_at"].as_str() {
        writeln!(progress, "INCOMPLETE: stopped at {file}, {} of {total} fixtures not run. Check whether the compiler is still busy before retrying.", report["not_run"])?;
    }
    Ok(report)
}

fn input(name: &str) -> io::Result<PathBuf> {
    env::var_os(name)
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .ok_or_else(|| io::Error::other(format!("set {name} to an absolute path")))
}

fn selected(args: &[std::ffi::OsString]) -> bool {
    ["--exact", "--ignored", "compile_reviewed_fixtures"].iter().all(|&word| args.iter().any(|arg| arg == word))
}

#[test]
#[ignore = "only for reviewed fixtures with an explicitly selected trusted compile-only validator"]
fn compile_reviewed_fixtures() -> io::Result<()> {
    if !selected(&env::args_os().skip(1).collect::<Vec<_>>()) {
        eprintln!("skipped: requires --ignored --exact compile_reviewed_fixtures");
        return Ok(());
    }
    let fixtures = input("EM_LINT_GATE_FIXTURES")?;
    let out = input("EM_LINT_GATE_OUT")?;
    let lock = input("EM_LINT_GATE_LOCK")?;
    let validator = input("EM_LINT_GATE_VALIDATOR")?.canonicalize()?;
    let extension = validator.extension().unwrap_or_default();
    if !validator.is_file()
        || extension.eq_ignore_ascii_case("em")
        || cfg!(windows) && !extension.eq_ignore_ascii_case("exe")
    {
        return Err(io::Error::other("expected a trusted compile-only executable"));
    }
    let timeout = match env::var_os("EM_LINT_GATE_TIMEOUT") {
        None => TIMEOUT,
        Some(value) => value
            .to_str()
            .and_then(|s| s.parse::<u64>().ok())
            .filter(|n| (1..=30).contains(n))
            .map(Duration::from_secs)
            .ok_or_else(|| io::Error::other("expected a timeout in seconds from 1 to 30"))?,
    };
    let report = gate(&fixtures, &out, &lock, io::stdout(), |target| {
        capture(Command::new(&validator).arg(target).stdin(Stdio::null()), &out, timeout)
    })?;
    if !passed(&report) {
        return Err(io::Error::other("compile gate failed"));
    }
    Ok(())
}

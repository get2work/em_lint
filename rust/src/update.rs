mod install;

use std::env;
use std::fs::{self, File};
use std::io::{self, IsTerminal, Read};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant, SystemTime};

use em_lint::cli::Console;

const CURRENT: &str = env!("CARGO_PKG_VERSION");
const MANIFEST: &str = "https://raw.githubusercontent.com/get2work/em_lint/main/rust/Cargo.toml";
const DOWNLOAD: &str = "https://github.com/get2work/em_lint/releases/latest";
const LIMIT: usize = 64 * 1024;

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Check,
    Json,
    Install,
}

fn requested(args: &[String]) -> Option<Mode> {
    match args {
        [flag] if flag == "--update" => Some(Mode::Install),
        [flag] if flag == "--check-update" => Some(Mode::Check),
        [a, b] if (a == "--check-update" && b == "--json") || (b == "--check-update" && a == "--json") => {
            Some(Mode::Json)
        }
        _ => None,
    }
}

fn version(text: &str) -> Option<[u64; 3]> {
    let mut parts = text.split('.');
    let mut numbers = [0; 3];
    for number in &mut numbers {
        let part = parts.next()?;
        if (part.len() > 1 && part.starts_with('0')) || !part.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        *number = part.parse().ok()?;
    }
    parts.next().is_none().then_some(numbers)
}

fn package_version(manifest: &str) -> Option<&str> {
    let mut lines = manifest.lines().map(str::trim).filter(|line| !line.is_empty() && !line.starts_with('#'));
    if lines.next()? != "[package]" {
        return None;
    }
    let mut name = None;
    let mut latest = None;
    for line in lines.take_while(|line| !line.starts_with('[')) {
        let (key, value) = line.split_once('=')?;
        let value = value.trim();
        if value.contains("\"\"\"") || value.contains("'''") {
            return None;
        }
        match key.trim() {
            "name" if name.is_none() => name = Some(value),
            "version" if latest.is_none() => latest = Some(value.strip_prefix('"')?.strip_suffix('"')?),
            "name" | "version" => return None,
            _ => (),
        }
    }
    (name? == "\"em_lint\"").then_some(latest?)
}

fn discover(response: &str) -> Result<(&str, bool), &'static str> {
    let invalid = "invalid em_lint package version";
    let latest = package_version(response).ok_or(invalid)?;
    Ok((latest, version(latest).ok_or(invalid)? > version(CURRENT).ok_or(invalid)?))
}

fn curl(timeout: Duration) -> Command {
    #[cfg(windows)]
    let program = Path::new(r"C:\Windows\System32\curl.exe");
    #[cfg(not(windows))]
    let program = Path::new("/usr/bin/curl");
    let mut cmd = Command::new(program);
    cmd.current_dir(program.parent().unwrap()).env_clear();
    #[cfg(windows)]
    cmd.env("SystemRoot", r"C:\Windows");
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .args(["--disable", "--silent", "--fail", "--proto", "=https", "--tlsv1.2"])
        .arg("--max-time")
        .arg(timeout.as_secs_f64().to_string())
        .arg("--max-filesize")
        .arg(LIMIT.to_string())
        .args(["--write-out", r"\n%{http_code}", MANIFEST]);
    cmd
}

fn body(mut text: String) -> Option<String> {
    if text.len() > LIMIT + 4 || !text.ends_with("\n200") {
        return None;
    }
    text.truncate(text.len() - 4);
    Some(text)
}

fn download(timeout: Duration) -> Result<String, &'static str> {
    let failed = "cannot fetch the em_lint manifest from GitHub";
    let start = Instant::now();
    let mut child = curl(timeout).spawn().map_err(|_| "cannot start system curl")?;
    let pipe = child.stdout.take().unwrap();
    let reader = thread::Builder::new().spawn(move || {
        let mut text = String::new();
        pipe.take(LIMIT as u64 + 5).read_to_string(&mut text)?;
        Ok::<_, io::Error>(text)
    });
    if let Ok(reader) = reader {
        while start.elapsed() < timeout {
            match child.try_wait() {
                Ok(Some(status)) if status.success() => {
                    return reader.join().ok().and_then(Result::ok).and_then(body).ok_or(failed);
                }
                Ok(Some(_)) => return Err(failed),
                Ok(None) => thread::sleep(Duration::from_millis(10)),
                Err(_) => break,
            }
        }
    }
    let _ = child.kill();
    let _ = child.wait();
    Err(failed)
}

fn notice(latest: &str) -> String {
    format!("em_lint {latest} is available (installed {CURRENT}). Run em_lint --update or download: {DOWNLOAD}")
}

fn failure(console: &mut Console, error: &str) {
    console.error(&format!("error: {error}"));
    console.error(&format!("Manual download: {DOWNLOAD}"));
}

fn report(
    mode: Mode,
    manifest: Result<&str, &'static str>,
    install: impl FnOnce(&str) -> Result<(), String>,
    console: &mut Console,
) -> i32 {
    let result = manifest.and_then(discover);
    if mode == Mode::Json {
        let fields = match result {
            Ok((latest, available)) => format!(
                r#""latest":"{latest}","update_available":{available},"status":"complete","complete":true,"problems":[]"#
            ),
            Err(error) => format!(
                r#""latest":null,"update_available":null,"status":"incomplete","complete":false,"problems":["{error}"]"#
            ),
        };
        console.print(&format!(
            r#"{{"schema":1,"current":"{CURRENT}",{fields},"download_url":"{DOWNLOAD}","diagnostics":[]}}"#
        ));
    } else {
        match result {
            Ok((latest, true)) if mode == Mode::Install => {
                if let Err(error) = install(latest) {
                    failure(console, &error);
                    return 2;
                }
                console.print(&format!("Updated em_lint from {CURRENT} to {latest}."));
            }
            Ok((latest, true)) => console.print(&notice(latest)),
            Ok((latest, false)) => console.print(&format!("No newer version (installed {CURRENT}, GitHub {latest}).")),
            Err(error) => failure(console, error),
        }
    }
    if console.finish().is_err() || result.is_err() {
        2
    } else {
        0
    }
}

pub fn explicit(args: &[String], console: &mut Console) -> Option<i32> {
    let mode = requested(args)?;
    let response = download(Duration::from_secs(8));
    Some(report(mode, response.as_deref().map_err(|&e| e), install::run, console))
}

fn cache_root() -> Option<PathBuf> {
    #[cfg(windows)]
    let root = env::var_os("LOCALAPPDATA").map(PathBuf::from)?;
    #[cfg(not(windows))]
    let root = env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
        .or_else(|| env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))?;
    #[cfg(windows)]
    if !matches!(root.components().next(), Some(std::path::Component::Prefix(p)) if matches!(p.kind(), std::path::Prefix::Disk(_)))
    {
        return None;
    }
    root.is_absolute().then_some(root)
}

fn cache_dir(root: &Path, cwd: &Path) -> Option<PathBuf> {
    let mut dir = root.to_path_buf();
    let mut missing = Vec::new();
    while !dir.try_exists().ok()? {
        missing.push(dir.file_name()?.to_owned());
        if !dir.pop() {
            return None;
        }
    }
    let mut dir = dir.canonicalize().ok()?;
    if dir.starts_with(cwd) {
        return None;
    }
    for part in missing.into_iter().rev() {
        dir.push(part);
    }
    dir.push("em_lint");
    fs::create_dir_all(&dir).ok()?;
    let dir = dir.canonicalize().ok()?;
    (!dir.starts_with(cwd)).then_some(dir)
}

fn due(dir: &Path) -> bool {
    let marker = dir.join("update-check");
    match File::create_new(&marker) {
        Ok(_) => return true,
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => (),
        Err(_) => return false,
    }
    if !marker.symlink_metadata().is_ok_and(|m| m.is_file() && m.len() == 0) {
        return false;
    }
    let Ok(file) = File::options().write(true).open(marker) else {
        return false;
    };
    file.try_lock().is_ok()
        && file
            .metadata()
            .and_then(|m| m.modified())
            .is_ok_and(|time| time.elapsed().is_ok_and(|age| age >= Duration::from_secs(86400)))
        && file.set_modified(SystemTime::now()).is_ok()
}

fn ordinary(args: &[String]) -> bool {
    !args.iter().any(|arg| {
        arg.starts_with("-E")
            || arg.starts_with("-h")
            || matches!(
                arg.as_str(),
                "-" | "--help"
                    | "--json"
                    | "--quiet"
                    | "--expand"
                    | "--list-api"
                    | "--list-rules"
                    | "--version"
                    | "--self-test"
            )
    })
}

pub fn notify(args: &[String], console: &mut Console) {
    if !ordinary(args)
        || env::var_os("EM_LINT_NO_UPDATE").is_some_and(|v| v == "1")
        || ["CI", "GITHUB_ACTIONS", "GITLAB_CI", "BUILD_NUMBER", "TF_BUILD"]
            .iter()
            .any(|key| env::var_os(key).is_some())
        || !io::stdin().is_terminal()
        || !io::stdout().is_terminal()
        || !io::stderr().is_terminal()
    {
        return;
    }
    let Some(root) = cache_root() else { return };
    let Ok(cwd) = Path::new(".").canonicalize() else { return };
    if let Some(dir) = cache_dir(&root, &cwd) {
        check_once(&dir, console, download);
    }
}

fn check_once(dir: &Path, console: &mut Console, get: impl FnOnce(Duration) -> Result<String, &'static str>) {
    if !due(dir) {
        return;
    }
    if let Ok(body) = get(Duration::from_millis(900)) {
        if let Ok((latest, true)) = discover(&body) {
            console.error(&notice(latest));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    fn manifest(version: &str) -> String {
        format!("[package]\nname = \"em_lint\"\nversion = \"{version}\"\n")
    }

    #[test]
    fn only_stable_package_versions() {
        assert_eq!(discover(include_str!("../Cargo.toml")), Ok((CURRENT, false)));
        assert!(version("1.10.0") > version("1.9.99"));
        assert!(version("2.0.0") > version("1.20.30"));
        for invalid in [
            "",
            "1",
            "1.2",
            "1..1",
            "1.2.3.4",
            "01.2.3",
            "+1.2.3",
            "-1.2.3",
            "1.2.3-beta",
            "1.2.3+build",
            "1.2.3 ",
            "1.２.3",
            "1.2.18446744073709551616",
            "1.2.3\";echo",
        ] {
            assert!(discover(&manifest(invalid)).is_err(), "{invalid}");
        }
        let valid = manifest("9.9.9");
        for broken in [
            valid.replace("[package]", "[dependencies]"),
            valid.replace("em_lint", "other"),
            valid.replace("version", "[dependencies]\nversion"),
            valid.replace("version", "# version"),
            valid + "version = \"1.2.3\"",
        ] {
            assert!(discover(&broken).is_err(), "{broken}");
        }
    }

    #[test]
    fn fixed_system_request_and_bounded_response() {
        let cmd = curl(Duration::from_millis(900));
        let path = Path::new(cmd.get_program());
        assert!(path.is_absolute());
        assert_eq!(cmd.get_current_dir(), path.parent());
        let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
        assert_eq!(args[0], "--disable");
        assert_eq!(args.last(), Some(&MANIFEST));
        assert!(args.windows(2).any(|a| a == ["--proto", "=https"]));
        assert!(args.windows(2).any(|a| a == ["--max-time", "0.9"]));
        assert!(body("text\n301".into()).is_none());
        assert!(body("text\n404".into()).is_none());
        assert!(body("x".repeat(LIMIT + 1) + "\n200").is_none());
        assert_eq!(body("text\n200".into()).as_deref(), Some("text"));
    }

    #[test]
    fn only_exact_commands_request_an_update() {
        let mode = |args: &str| requested(&args.split_whitespace().map(str::to_owned).collect::<Vec<_>>());
        assert_eq!(mode("--check-update"), Some(Mode::Check));
        assert_eq!(mode("--check-update --json"), Some(Mode::Json));
        assert_eq!(mode("--json --check-update"), Some(Mode::Json));
        assert_eq!(mode("--update"), Some(Mode::Install));
        for args in ["--update --json", "-- --update", "--update main.em", "--check-update -", "--update --help"] {
            assert_eq!(mode(args), None);
        }
    }

    #[test]
    fn json_check_reports_availability_or_failure_without_installing() {
        let latest = manifest("99.0.0");
        let current = manifest(CURRENT);
        for (response, code, expected) in [
            (Ok(latest.as_str()), 0, json!(true)),
            (Ok(current.as_str()), 0, json!(false)),
            (Err("offline"), 2, Value::Null),
            (Ok("invalid"), 2, Value::Null),
        ] {
            let (mut out, mut err) = (Vec::new(), Vec::new());
            assert_eq!(report(Mode::Json, response, |_| panic!(), &mut Console::new(&mut out, &mut err)), code);
            assert!(err.is_empty());
            let result: Value = serde_json::from_slice(&out).unwrap();
            assert_eq!(result["schema"], 1);
            assert_eq!(result["current"], CURRENT);
            assert_eq!(result["download_url"], DOWNLOAD);
            assert_eq!(result["diagnostics"], json!([]));
            assert_eq!(result["update_available"], expected);
            assert_eq!(result["complete"], code == 0);
            assert_eq!(result["status"], if code == 0 { "complete" } else { "incomplete" });
            assert_eq!(result["problems"].as_array().unwrap().len(), usize::from(code == 2));
            assert_eq!(result["latest"].as_str(), response.ok().and_then(package_version));
        }
    }

    #[test]
    fn install_only_when_explicit_and_newer() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut console = Console::new(&mut out, &mut err);
        let latest = manifest("99.0.0");
        assert_eq!(report(Mode::Check, Ok(&latest), |_| panic!(), &mut console), 0);
        for (response, code) in [(Ok(manifest("0.0.0")), 0), (Ok(manifest(CURRENT)), 0), (Err("offline"), 2)] {
            assert_eq!(report(Mode::Install, response.as_deref().map_err(|&e| e), |_| panic!(), &mut console), code);
        }
        let mut installed = String::new();
        let install = |v: &str| {
            installed = v.into();
            Ok(())
        };
        assert_eq!(report(Mode::Install, Ok(&latest), install, &mut console), 0);
        assert_eq!(installed, "99.0.0");
        assert_eq!(report(Mode::Install, Ok(&latest), |_| Err("no Cargo".to_owned()), &mut console), 2);
        drop(console);
        assert!(String::from_utf8(out).unwrap().contains(DOWNLOAD));
        assert!(String::from_utf8(err).unwrap().contains(&format!("no Cargo\nManual download: {DOWNLOAD}")));
    }

    #[test]
    fn notices_only_for_disk_lint() {
        for option in [
            "-",
            "--quiet",
            "--json",
            "-E",
            "-EDONE",
            "--expand",
            "--list-api",
            "--list-rules",
            "--version",
            "--self-test",
            "--help",
            "-h",
            "-hE",
        ] {
            assert!(!ordinary(&[option.into()]), "{option}");
        }
        assert!(ordinary(&[]));
        assert!(ordinary(&["--bundle".into(), "flat.em".into()]));
        assert!(ordinary(&["--deep".into(), "main.em".into()]));
    }

    #[test]
    fn one_attempt_per_day_even_offline() {
        let id = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
        let base = env::current_exe().unwrap().with_file_name(format!("notice-{id}"));
        let project = base.join("project");
        fs::create_dir_all(&project).unwrap();
        let cwd = project.canonicalize().unwrap();
        assert_eq!(cache_dir(&project.join("cache"), &cwd), None);
        assert!(!project.join("cache").exists());
        let cache = cache_dir(&base.join("cache"), &cwd).unwrap();
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut console = Console::new(&mut out, &mut err);
        check_once(&cache, &mut console, |_| Err("offline"));
        check_once(&cache, &mut console, |_| panic!());
        let marker = File::options().write(true).open(cache.join("update-check")).unwrap();
        marker.set_modified(SystemTime::UNIX_EPOCH).unwrap();
        drop(marker);
        check_once(&cache, &mut console, |_| Ok(manifest("99.0.0")));
        check_once(&cache, &mut console, |_| panic!());
        drop(console);
        assert!(out.is_empty());
        assert_eq!(String::from_utf8(err).unwrap(), format!("{}\n", notice("99.0.0")));
    }
}

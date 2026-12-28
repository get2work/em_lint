mod download;
mod install;

pub(super) use download::download_binary;

use std::env;
use std::fs::{self, File};
use std::io::{self, IsTerminal};
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use em_lint::cli::Console;

const CURRENT: &str = env!("CARGO_PKG_VERSION");
const DOWNLOAD: &str = "https://github.com/get2work/em_lint/releases/latest";

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Check,
    Json,
    Install,
    Source,
}

fn requested(args: &[String]) -> Option<Mode> {
    match args {
        [flag] if flag == "--update" => Some(Mode::Install),
        [a, b] if a == "--update" && b == "--source" => Some(Mode::Source),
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

#[derive(serde::Deserialize)]
struct Release<'a> {
    tag_name: &'a str,
    draft: bool,
    prerelease: bool,
}

fn discover(response: &str) -> Result<(&str, bool), &'static str> {
    let invalid = "invalid stable em_lint release on GitHub";
    if !response.trim_start().starts_with('{') {
        return Err(invalid);
    }
    let release: Release = serde_json::from_str(response).map_err(|_| invalid)?;
    if release.draft || release.prerelease {
        return Err(invalid);
    }
    let latest = release.tag_name.strip_prefix('v').ok_or(invalid)?;
    Ok((latest, version(latest).ok_or(invalid)? > version(CURRENT).ok_or(invalid)?))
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
    response: Result<&str, &'static str>,
    install: impl FnOnce(&str, bool) -> Result<(), String>,
    console: &mut Console,
) -> i32 {
    let result = response.and_then(discover);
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
            Ok((latest, true)) if matches!(mode, Mode::Install | Mode::Source) => {
                if let Err(error) = install(latest, mode == Mode::Source) {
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
    let response = download::release(Duration::from_secs(8));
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
        check_once(&dir, console, download::release);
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

    fn release(version: &str) -> String {
        json!({"tag_name": format!("v{version}"), "prerelease": false, "draft": false}).to_string()
    }

    #[test]
    fn stable_release_required() {
        let valid = r#"{"tag_name":"v99.0.0","prerelease":false,"draft":false,"name":"other"}"#;
        for invalid in [
            include_str!("../Cargo.toml").to_owned(),
            valid.replace("v99", "99"),
            valid.replace("v99", "vv99"),
            valid.replace("tag_name", "tag"),
            valid.replace("draft", "other_flag"),
            valid.replace("prerelease", "other_flag"),
            valid.replace("\"draft\":false", "\"draft\":true"),
            valid.replace("\"prerelease\":false", "\"prerelease\":true"),
            valid.replace("false", "\"false\""),
            valid.replace("false", "0"),
            valid.replace("\"name\":\"other\"", "\"tag_name\":\"v1.2.3\""),
            valid.replace("\"draft\":false", "\"draft\":true,\"draft\":false"),
            format!("{valid} trailing"),
            r#"["v99.0.0",false,false]"#.to_owned(),
        ] {
            assert!(discover(&invalid).is_err(), "{invalid}");
        }
        assert_eq!(discover(valid), Ok(("99.0.0", true)));
    }

    #[test]
    fn only_stable_release_versions() {
        assert_eq!(discover(&release(CURRENT)), Ok((CURRENT, false)));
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
            assert!(discover(&release(invalid)).is_err(), "{invalid}");
        }
    }

    #[test]
    fn only_exact_commands_request_an_update() {
        let mode = |args: &str| requested(&args.split_whitespace().map(str::to_owned).collect::<Vec<_>>());
        assert_eq!(mode("--check-update"), Some(Mode::Check));
        assert_eq!(mode("--check-update --json"), Some(Mode::Json));
        assert_eq!(mode("--json --check-update"), Some(Mode::Json));
        assert_eq!(mode("--update"), Some(Mode::Install));
        assert_eq!(mode("--update --source"), Some(Mode::Source));
        for args in [
            "--update --json",
            "-- --update",
            "--update main.em",
            "--check-update -",
            "--update --help",
            "--source",
            "--source --update",
            "--check-update --source",
            "--update --source --json",
            "--update --source main.em",
        ] {
            assert_eq!(mode(args), None);
        }
    }

    #[test]
    fn json_check_reports_availability_or_failure_without_installing() {
        let latest = release("99.0.0");
        let current = release(CURRENT);
        let old = release("0.0.0");
        for (response, code, expected, reported) in [
            (Ok(latest.as_str()), 0, json!(true), json!("99.0.0")),
            (Ok(current.as_str()), 0, json!(false), json!(CURRENT)),
            (Ok(old.as_str()), 0, json!(false), json!("0.0.0")),
            (Err("offline"), 2, Value::Null, Value::Null),
            (Ok("invalid"), 2, Value::Null, Value::Null),
        ] {
            let (mut out, mut err) = (Vec::new(), Vec::new());
            assert_eq!(report(Mode::Json, response, |_, _| panic!(), &mut Console::new(&mut out, &mut err)), code);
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
            assert_eq!(result["latest"], reported);
        }
    }

    #[test]
    fn install_only_when_explicit_and_newer() {
        let mut out = Vec::new();
        let mut err = Vec::new();
        let mut console = Console::new(&mut out, &mut err);
        let latest = release("99.0.0");
        assert_eq!(report(Mode::Check, Ok(&latest), |_, _| panic!(), &mut console), 0);
        for (mode, source) in [(Mode::Install, false), (Mode::Source, true)] {
            for (response, code) in [(Ok(release("0.0.0")), 0), (Ok(release(CURRENT)), 0), (Err("offline"), 2)] {
                assert_eq!(report(mode, response.as_deref().map_err(|&e| e), |_, _| panic!(), &mut console), code);
            }
            let mut installed = None;
            let install = |v: &str, from_source| {
                installed = Some((v.to_owned(), from_source));
                Ok(())
            };
            assert_eq!(report(mode, Ok(&latest), install, &mut console), 0);
            assert_eq!(installed, Some(("99.0.0".to_owned(), source)));
        }
        assert_eq!(report(Mode::Source, Ok(&latest), |_, _| Err("no Cargo".to_owned()), &mut console), 2);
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
        check_once(&cache, &mut console, |timeout| {
            assert_eq!(timeout, Duration::from_millis(900));
            Ok(release("99.0.0"))
        });
        check_once(&cache, &mut console, |_| panic!());
        drop(console);
        assert!(out.is_empty());
        assert_eq!(String::from_utf8(err).unwrap(), format!("{}\n", notice("99.0.0")));
    }
}

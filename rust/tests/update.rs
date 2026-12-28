#![cfg(feature = "cli")]

use std::process::Command;

use serde_json::{json, Value};

fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_em_lint"))
}

#[test]
fn help_describes_update_controls() {
    let run = command().arg("--help").output().unwrap();
    assert!(run.status.success() && run.stderr.is_empty(), "{run:?}");
    let text = String::from_utf8(run.stdout).unwrap();
    for expected in [
        "em_lint --check-update [--json] | --update [--source]",
        "stable release",
        "prebuilt",
        "Cargo",
        "EM_LINT_NO_UPDATE=1",
        "https://github.com/get2work/em_lint/releases/latest",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

#[test]
fn mixed_update_commands_are_usage_errors() {
    for flag in ["--check-update", "--update"] {
        for input in ["main.em", "-", "--version", "--deep", "--quiet", "--self-test", "--update", "--check-update"] {
            let run = command().args([flag, input]).output().unwrap();
            assert_eq!(run.status.code(), Some(2), "{run:?}");
            assert!(run.stdout.is_empty() && !run.stderr.is_empty(), "{run:?}");
        }
        let run = command().args(["--json", "--bundle", "test.em", flag]).output().unwrap();
        assert_eq!(run.status.code(), Some(2), "{run:?}");
        assert!(run.stderr.is_empty(), "{run:?}");
        let result: Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(result["schema"], 1);
        assert_eq!(result["status"], "incomplete");
        assert_eq!(result["complete"], false);
        assert_eq!(result["diagnostics"], json!([]));
        assert!(result["problems"][0].as_str().unwrap().contains(flag));
    }
    for args in [
        "--source",
        "--source main.em",
        "--check-update --source",
        "--update --source --source",
        "--update --source --deep",
        "--update --source main.em",
    ] {
        let run = command().args(args.split_whitespace()).output().unwrap();
        assert_eq!(run.status.code(), Some(2), "{args}: {run:?}");
        assert!(run.stdout.is_empty() && !run.stderr.is_empty(), "{args}: {run:?}");
    }
    for args in ["--update --json", "--update --source --json", "--json --update --source"] {
        let run = command().args(args.split_whitespace()).output().unwrap();
        assert_eq!(run.status.code(), Some(2), "{args}: {run:?}");
        assert!(run.stderr.is_empty(), "{args}: {run:?}");
        let result: Value = serde_json::from_slice(&run.stdout).unwrap();
        assert_eq!(result["status"], "incomplete");
        assert!(result["problems"][0].as_str().unwrap().contains("use --update alone or with --source"));
    }
}

#[test]
fn redirected_disk_lints_keep_their_status_without_touching_the_cache() {
    let base = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("update");
    let dir = base.join("project");
    let cache = base.join("cache");
    std::fs::create_dir_all(&dir).unwrap();
    for (source, code) in [("int64 main() { return 0; }", 0), ("int64 main() { return 0; }}", 1)] {
        std::fs::write(dir.join("main.em"), source).unwrap();
        for args in [&[][..], &["--json", "--deep"]] {
            let run = command()
                .args(args)
                .current_dir(&dir)
                .env_remove("EM_LINT_NO_UPDATE")
                .env_remove("CI")
                .env_remove("GITHUB_ACTIONS")
                .env_remove("GITLAB_CI")
                .env_remove("BUILD_NUMBER")
                .env_remove("TF_BUILD")
                .env("XDG_CACHE_HOME", &cache)
                .env("LOCALAPPDATA", &cache)
                .output()
                .unwrap();
            assert_eq!(run.status.code(), Some(code), "{run:?}");
            assert!(run.stderr.is_empty(), "{run:?}");
            if !args.is_empty() {
                let result: Value = serde_json::from_slice(&run.stdout).unwrap();
                assert_eq!(result["complete"], true);
                assert_eq!(result["status"], if code == 0 { "complete" } else { "findings" });
                assert!(result.get("update_available").is_none());
            }
            assert!(!cache.exists());
        }
    }
}

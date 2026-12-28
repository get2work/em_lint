use super::*;

struct Directory(PathBuf);

impl Directory {
    fn new(name: &str) -> Self {
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("gate-{}-{name}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) {
        let file = self.0.join(name);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, text).unwrap();
    }

    fn read(&self, name: &str) -> String {
        fs::read_to_string(self.0.join(name)).unwrap()
    }

    fn run(&self, manifest: Value, validate: impl FnMut(&Path) -> io::Result<Reply>) -> (Value, String) {
        self.write("manifest.json", &manifest.to_string());
        let mut progress = Vec::new();
        let report = gate(&self.0, &self.0.join("out"), &self.0.join("gate.lock"), &mut progress, validate).unwrap();
        let saved: Value = serde_json::from_str(&self.read("out/results.json")).unwrap();
        assert_eq!(report, saved);
        (report, String::from_utf8(progress).unwrap())
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

const YES: &str = r#"{"ok": true, "errors": []}"#;
const NO: &str = r#"{"ok": false, "errors": ["1:1: expected ;"]}"#;

fn reply(code: i32, text: &str) -> Reply {
    Reply { code: Some(code), stdout: text.to_owned(), stderr: String::new() }
}

#[test]
fn classify_missing_files_and_permissions() {
    for reason in ["module not found: timing", "include not found: part.em"] {
        let text = format!("[compile] {reason} (1:1)");
        assert_eq!(classify("broken", "rejected", &text), "UNSUPPORTED");
        assert_eq!(classify("problem", "rejected", &text), "EXPECTED_PREPROCESSING_FAILURE");
        assert_eq!(classify("clean", "rejected", &text), "FALSE_NEGATIVE");
    }
    assert_eq!(classify("broken", "rejected", "undefined symbol 'module'"), "EXPECTED_REJECTION");
    assert_eq!(classify("broken", "rejected", "submodule not found"), "EXPECTED_REJECTION");
    assert_eq!(classify("problem", "compiled", ""), "UNSUPPORTED");
    assert_eq!(classify("clean", "infrastructure", "requires FFI permission"), "INFRASTRUCTURE_FAILURE");
    let report = summarize(vec![json!({"status": "FFI_PERMISSION"})], 1);
    assert_eq!(report["eligible"], 0);
    assert!(report["agreement"].is_null());
}

#[test]
fn unsupported_results_prevent_agreement() {
    for good in [0, 1] {
        let dir = Directory::new(&format!("unsupported-{good}"));
        dir.write("unexpected.em", "void main() {}");
        let mut fixtures = vec![json!({"file":"unexpected.em", "expect":"problem"})];
        if good == 1 {
            dir.write("ok.em", "void main() {}");
            fixtures.push(json!({"file":"ok.em", "expect":"clean"}));
        }
        let (report, _) = dir.run(json!(fixtures), |_| Ok(reply(0, YES)));
        assert_eq!(report["complete"], true);
        assert_eq!(report["counts"]["UNSUPPORTED"], 1);
        assert_eq!(report["agree"], good);
        assert_eq!(report["eligible"], good + 1);
        assert!(!passed(&report), "{report}");
    }
}

#[test]
fn no_eligible_results_cannot_pass() {
    for manifest in [json!([]), json!([{"file":"skip.em", "expect":"clean", "ffi":true}])] {
        let dir = Directory::new("no-eligible");
        let (report, _) = dir.run(manifest, |_| panic!("must not validate"));
        assert_eq!(report["complete"], true);
        assert_eq!(report["eligible"], 0);
        assert!(report["agreement"].is_null());
        assert!(!passed(&report), "{report}");
    }
}

#[test]
fn classification_and_flattening() {
    let dir = Directory::new("classification");
    let mut fixtures = Vec::new();
    let mut statuses = Vec::new();
    for (file, expect, source, status) in [
        ("ok.em", "clean", "void f() {}", "COMPILE_OK"),
        ("missed.em", "clean", "void g() {}", "FALSE_NEGATIVE"),
        ("caught.em", "broken", "void h() {}", "EXPECTED_REJECTION"),
        ("fp.em", "broken", "void f() {}", "FALSE_POSITIVE"),
        ("perm.em", "broken", "void p() {}", "FFI_PERMISSION"),
        ("multi/main.em", "clean", "#include \"part.em\"\n", "COMPILE_OK"),
        ("missing/main.em", "problem", "#include \"gone.em\"\n", "EXPECTED_PREPROCESSING_FAILURE"),
        ("offline.em", "clean", "void o() {}", "INFRASTRUCTURE_FAILURE"),
    ] {
        dir.write(file, source);
        fixtures.push(json!({"file": file, "expect": expect}));
        statuses.push(status);
    }
    dir.write("multi/part.em", "void g() {}\n");
    fixtures.insert(0, json!({"file":"gated.em", "expect":"clean", "ffi":true, "compile_proof":["x.em"]}));
    statuses.insert(0, "FFI_PERMISSION");
    let (report, progress) = dir.run(json!({"notes":[], "fixtures":fixtures}), |target| {
        assert!(target.is_absolute());
        Ok(match target.file_name().unwrap().to_str().unwrap() {
            "ok.em" | "fp.em" | "multi__main.em" => reply(0, YES),
            "missed.em" | "caught.em" => reply(1, NO),
            "perm.em" => reply(1, r#"{"ok":false,"errors":["dll requires FFI permission"]}"#),
            "offline.em" => return Err(io::Error::other("not connected")),
            file => panic!("unexpected input: {file}"),
        })
    });
    let results = report["results"].as_array().unwrap();
    let found: Vec<_> = results.iter().map(|r| r["status"].as_str().unwrap()).collect();
    assert_eq!(found, statuses, "{progress}");
    assert_eq!(report["eligible"], 5);
    assert_eq!(report["agree"], 3);
    assert!(!passed(&report));
    assert!(progress.contains("eligible agreement: 3/5 (60.0%)"));
    assert_eq!(results[0]["detail"], "not compiled; compile_proof x.em");
    assert_eq!(results[2]["detail"], NO);
    assert_eq!(results[6]["flattened"], true);
    let flat = dir.read("out/flat/multi__main.em");
    assert!(flat.contains("void g() {}") && flat.contains("void main() {}"));
    assert!(!dir.0.join("out/sources/multi").exists());
    assert!(!dir.0.join("out/sources/gated.em").exists());
}

#[test]
fn entry_points_and_complete_run() {
    let dir = Directory::new("entries");
    let mut manifest = Vec::new();
    for (i, (source, defined)) in [
        ("void main() {}", true),
        ("int64 main() {\n    return 0;\n}", true),
        ("int32 main(int32 argc) { return 0; }", true),
        ("void f() {}", false),
        ("int64 main();", false),
        ("void f() { s.main(); }", false),
        ("void my_main() {}", false),
        ("// void main() {}", false),
    ]
    .iter()
    .enumerate()
    {
        let name = format!("{i}.em");
        dir.write(&name, source);
        manifest.push(json!({"file":name, "expect": if *defined {"clean"} else {"broken"}}));
    }
    let mut sent = 0;
    let (report, progress) = dir.run(json!(manifest), |target| {
        let source = dir.read(&format!("{sent}.em"));
        let defined = manifest[sent]["expect"] == "clean";
        let expected = if defined { source } else { format!("{source}\nvoid main() {{}}\n") };
        assert_eq!(fs::read_to_string(target)?, expected);
        sent += 1;
        Ok(if defined { reply(0, YES) } else { reply(1, NO) })
    });
    assert_eq!(sent, manifest.len());
    assert!(passed(&report));
    assert_eq!(report["agreement"], 100.0);
    assert!(report["stopped_at"].is_null());
    assert_eq!(report["not_run"], 0);
    assert!(!progress.contains("INCOMPLETE"));
}

#[test]
fn no_verdict_stops_the_run() {
    assert_eq!(TIMEOUT, Duration::from_secs(30));
    for (name, code, text, wanted) in [
        ("timeout", 0, "", "timed out after"),
        ("refused", 1, "ConnectionRefusedError", "ConnectionRefusedError"),
        ("reset", 1, "FAIL", "FAIL"),
        ("silent", 1, "", "empty reply, exit code 1"),
        ("empty", 0, "", "empty reply, exit code 0"),
        ("unknown", 1, r#"{"code":-32000,"message":"server error"}"#, "server error"),
        ("traceback", 1, NO, "Traceback"),
        ("transport", 1, r#"{"ok":false,"errors":["ConnectionRefusedError"]}"#, "ConnectionRefusedError"),
        ("mixed", 1, r#"{"ok":false,"errors":["unknown",null]}"#, "unknown"),
        ("no-diagnostic", 1, r#"{"ok":false,"errors":[]}"#, "false"),
        ("conflict", 0, NO, NO),
        ("invalid", 2, NO, NO),
        ("truncated", 1, r#"{"ok":false,"#, "false"),
    ] {
        let dir = Directory::new(name);
        let mut entries = Vec::new();
        for file in ["a.em", "b.em", "bad.em", "c.em", "d.em"] {
            dir.write(file, "void f() {}\n");
            entries.push(json!({"file":file, "expect": if file == "b.em" {"broken"} else {"clean"}}));
        }
        let mut sent = Vec::new();
        let journal = || {
            dir.read("out/journal.jsonl")
                .lines()
                .map(|line| serde_json::from_str::<Value>(line).unwrap())
                .collect::<Vec<_>>()
        };
        let (report, progress) = dir.run(json!({"fixtures":entries}), |target| {
            let file = target.file_name().unwrap().to_str().unwrap();
            sent.push(file.to_owned());
            let log = journal();
            assert_eq!(log.len(), 2 * sent.len() - 1);
            assert_eq!(log.last().unwrap()["file"], file);
            assert!(log.last().unwrap().get("compiling").is_some());
            match file {
                "a.em" => Ok(reply(0, YES)),
                "b.em" => Ok(reply(1, NO)),
                "bad.em" if name == "timeout" => {
                    let mut command = Command::new(env!("CARGO_BIN_EXE_em_lint"));
                    command.args(["-E", "-"]).stdin(Stdio::piped());
                    capture(&mut command, &dir.0, Duration::from_millis(100))
                }
                "bad.em" => {
                    let mut bad = reply(code, text);
                    if name == "traceback" {
                        bad.stderr = "Traceback (most recent call last)".to_owned();
                    }
                    Ok(bad)
                }
                _ => panic!("continued after no verdict"),
            }
        });
        assert_eq!(sent, ["a.em", "b.em", "bad.em"]);
        assert_eq!(report["results"][0]["status"], "COMPILE_OK");
        assert_eq!(report["results"][1]["status"], "EXPECTED_REJECTION");
        assert_eq!(report["results"][2]["status"], "INFRASTRUCTURE_FAILURE");
        assert!(report["results"][2]["detail"].as_str().unwrap().contains(wanted), "{progress}");
        assert!(!passed(&report));
        assert_eq!(report["complete"], false);
        assert_eq!(report["stopped_at"], "bad.em");
        assert_eq!(report["not_run"], 2);
        assert!(progress.contains("INCOMPLETE: stopped at bad.em, 2 of 5 fixtures not run"));
        assert!(progress.contains("3/5 compiling bad.em\n"));
        let log = journal();
        assert_eq!(log.len(), sent.len() * 2);
        for (i, pair) in log.chunks_exact(2).enumerate() {
            assert_eq!(pair[0]["file"], sent[i]);
            assert_eq!(pair[1], report["results"][i]);
        }
    }
}

#[test]
fn exclusive_lock_and_input_checks() {
    let dir = Directory::new("lock");
    let lock = dir.0.join("gate.lock");
    let out = dir.0.join("out");
    dir.write("a.em", "void main() {}");
    dir.write("manifest.json", r#"[{"file":"a.em","expect":"clean"}]"#);
    let run = || gate(&dir.0, &out, &lock, io::sink(), |_| panic!("must not validate"));
    let held = File::create_new(&lock).unwrap();
    held.try_lock().unwrap();
    assert_eq!(run().unwrap_err().kind(), io::ErrorKind::WouldBlock);
    assert!(!out.exists());
    drop(held);
    for invalid in [
        json!({"file":"../a.em","expect":"clean"}),
        json!({"file":"a.em","expect":"other"}),
        json!({"file":"a.em","expect":"clean","ffi":"yes"}),
    ] {
        dir.write("manifest.json", &json!([{"file":"a.em","expect":"clean"}, invalid]).to_string());
        assert!(run().is_err());
        assert!(!out.exists());
    }
    let (report, _) = dir.run(json!([{"file":"a.em","expect":"clean"}]), |_| {
        assert_eq!(run().unwrap_err().kind(), io::ErrorKind::WouldBlock);
        Ok(reply(1, NO))
    });
    assert!(report["complete"].as_bool().unwrap());
    assert!(!passed(&report));
    assert_eq!(run().unwrap_err().kind(), io::ErrorKind::AlreadyExists);
}

#[test]
fn manual_gate_needs_explicit_selection() {
    let name = "compile_reviewed_fixtures";
    let opted_in = |args: &[&str]| selected(&args.iter().map(std::ffi::OsString::from).collect::<Vec<_>>());
    assert!(!opted_in(&[]));
    assert!(!opted_in(&["--include-ignored", "--exact", name]));
    assert!(!opted_in(&["--ignored"]));
    assert!(!opted_in(&["--ignored", name]));
    assert!(!opted_in(&["--ignored", "--exact", "other"]));
    assert!(opted_in(&["--ignored", "--exact", name, "--nocapture"]));
}

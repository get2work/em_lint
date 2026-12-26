#![cfg(all(feature = "model", feature = "cli"))]

use std::fs;
use std::path::Path;
use std::process::Command;

#[test]
fn references_in_included_signatures() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("include_order");
    let root = dir.join("headers");
    fs::create_dir_all(&root).unwrap();
    let entry = dir.join("main.em");
    let user = "#include \"read.em\"\n";
    let types = "#include \"types.em\"\n";
    let main = "void main() {}\n";
    let mut wrong = Vec::new();
    for (signature, declaration, name) in [
        ("void update(Row& row) {}", "struct Row { int32 n; };", "Row"),
        ("Action&& take(\nAction& a) { return std::move(a); }", "delegate int64 Action(int64 n);", "Action"),
    ] {
        fs::write(root.join("read.em"), format!("#pragma once\n{signature}\n")).unwrap();
        fs::write(root.join("types.em"), format!("#pragma once\n\n{declaration}\n")).unwrap();
        let mut cases = vec![
            (format!("{types}{user}{main}"), false),
            (format!("{user}{types}"), false),
            (format!("{user}{types}{main}"), true),
        ];
        if name == "Row" {
            cases.extend([
                (format!("struct Row;\n{user}{types}{main}"), false),
                (format!("#define Row int32\n{user}#undef Row\n{types}{main}"), false),
                (format!("namespace local {{ struct Row {{}};\n{user}}}\n{types}{main}"), false),
            ]);
        }
        for (source, rejected) in cases {
            fs::write(&entry, &source).unwrap();
            for args in [&[][..], &["--deep"]] {
                let run = Command::new(env!("CARGO_BIN_EXE_em_lint"))
                    .args(args)
                    .arg("--root")
                    .arg(&root)
                    .arg(&entry)
                    .output()
                    .unwrap();
                let text = String::from_utf8(run.stdout).unwrap();
                let wanted = format!("type-order: `{name}` is used before its declaration");
                let found = text.lines().any(|line| {
                    line.starts_with("read.em:2: ") && line.contains(&wanted) && line.contains("types.em:3)")
                });
                if run.status.code() != Some(i32::from(rejected)) || rejected && !found {
                    wrong.push(format!("{signature} {args:?}\n{source}{text}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

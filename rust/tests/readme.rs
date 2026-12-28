#![cfg(all(feature = "cli", feature = "model"))]

use std::fmt::Write;
use std::fs;
use std::ops::Range;
use std::path::Path;
use std::process::Command;

use serde_json::Value;

fn cli(args: &[&str]) -> String {
    let run = Command::new(env!("CARGO_BIN_EXE_em_lint")).args(args).output().unwrap();
    assert!(run.status.success(), "em_lint {args:?}: {run:?}");
    String::from_utf8(run.stdout).unwrap().replace("\r\n", "\n")
}

fn rules_table() -> String {
    let list: Value = serde_json::from_str(&cli(&["--list-rules", "--json"])).unwrap();
    let mut table = String::from("| Rule | Default | `--deep` | Stdin / bundle | Description |\n");
    table.push_str("| --- | --- | --- | --- | --- |\n");
    for rule in list["rules"].as_array().unwrap() {
        let text = |key: &str| rule[key].as_str().unwrap();
        let name = text("name");
        let default = if rule["default"].as_bool().unwrap() { text("default_severity") } else { "off" };
        let deep = text("deep_severity");
        let flat = if rule["stdin_bundle"].as_bool().unwrap() { "yes" } else { "no" };
        let description = text("description").replace('|', "\\|");
        writeln!(table, "| `{name}` | {default} | {deep} | {flat} | {description} |").unwrap();
    }
    table
}

fn section(readme: &str, name: &str) -> Range<usize> {
    let marker = |prefix: &str| {
        let tag = format!("<!-- {prefix}generated: {name} -->");
        let mut matches = readme.match_indices(&tag);
        let (start, _) = matches.next().unwrap_or_else(|| panic!("missing {tag}"));
        assert!(matches.next().is_none(), "duplicate {tag}");
        start..start + tag.len()
    };
    let range = marker("").end..marker("/").start;
    assert!(range.start <= range.end, "reversed README.md markers for {name}");
    range
}

fn sync_readme(refresh: bool) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../README.md");
    let mut readme = fs::read_to_string(&path).unwrap();
    let help = section(&readme, "help");
    let rules = section(&readme, "rules");
    assert!(help.end < rules.start, "expected help before rules in README.md");
    let usage = format!("```text\n{}```\n", cli(&["--help"]));
    let newline = if readme.contains("\r\n") { "\r\n" } else { "\n" };
    for (name, range, body) in [("rules", rules, rules_table()), ("help", help, usage)] {
        let expected = format!("\n\n{body}\n").replace('\n', newline);
        if refresh {
            readme.replace_range(range, &expected);
        } else if readme[range] != expected {
            panic!("README.md {name} is stale; run `cargo test --locked --test readme -- --ignored` in rust");
        }
    }
    if refresh {
        fs::write(path, readme).unwrap();
    }
}

#[test]
fn generated_sections() {
    sync_readme(false);
}

#[test]
#[ignore = "updates README.md"]
fn refresh_readme() {
    sync_readme(true);
}

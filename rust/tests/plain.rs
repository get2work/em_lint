#![cfg(all(feature = "model", feature = "cli"))]

use std::collections::BTreeSet;
use std::io::Write;
use std::process::{Command, Stdio};

use em_lint::base::{Finding, State, Unit};
use em_lint::decl::{rule_template_args, rule_twice};
use em_lint::flow::rule_captures;
use em_lint::model::TypeCheck;
use em_lint::names::{rule_qualified_name, rule_unknown_type};
use em_lint::pp::{build, Source};
use em_lint::syntax::{rule_adjacent, rule_jumps, rule_semicolon};

type Check = fn(&Unit, &State) -> Vec<Finding>;

macro_rules! written {
    ($($name:ident $section:literal $check:expr;)*) => { $(
        #[test]
        fn $name() {
            check_section($section, $check);
        }
    )* };
}

written! {
    missing_comma 2 rule_adjacent;
    stray_syntax 3 rule_semicolon;
    jumps 4 rule_jumps;
    assignment_to_a_value 5 assignments;
    template_arguments 6 rule_template_args;
    declared_twice 7 rule_twice;
    unknown_names 8 unknown;
    captures 9 rule_captures;
}

fn assignments(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut found = TypeCheck::start(unit).finish(unit, state).expect("no panic");
    found.retain(|one| one.message.starts_with("the target of the assignment is a value of type"));
    found
}

fn unknown(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut found = rule_unknown_type(unit, state);
    found.extend(rule_qualified_name(unit, state));
    found
}

const COMBINED: u32 = 10;

struct Case {
    name: &'static str,
    accepted: bool,
    compiler: &'static str,
    wanted: Vec<(u32, String)>,
    program: String,
}

impl Case {
    fn read(section: &'static str) -> Case {
        let (title, rest) = section.split_once('\n').expect("a program");
        let (name, verdict) = title.split_once(' ').expect("a name and a verdict");
        let mut case =
            Case { name, accepted: verdict == "accepts", compiler: "", wanted: Vec::new(), program: String::new() };
        for line in rest.split_inclusive('\n') {
            let Some(note) = line.strip_prefix("//: ") else {
                case.program += line;
                continue;
            };
            let (kind, note) = note.trim_end().split_once(' ').expect("a note");
            match kind.parse() {
                Ok(section) => case.wanted.push((section, note.to_string())),
                Err(_) => case.compiler = note,
            }
        }
        case.program += "\n";
        case
    }

    fn wanted(&self, section: u32) -> BTreeSet<&str> {
        self.wanted.iter().filter(|(one, _)| *one == section).map(|(_, note)| note.as_str()).collect()
    }
}

fn cases() -> Vec<Case> {
    let text: &'static str = include_str!("plain/cases.txt");
    text.strip_prefix("== ").expect("a first case").split("\n== ").map(Case::read).collect()
}

fn read(case: &Case) -> (Unit, State) {
    let source = Source { text: Some(&case.program), ..Source::default() };
    build(&source, true, &[]).unwrap_or_else(|error| panic!("{}: {error}", case.name))
}

fn check_section(section: u32, check: Check) {
    let mut wrong = String::new();
    for case in cases() {
        let (unit, state) = read(&case);
        let severity = |one: &Finding| if one.advisory { "warning" } else { "error" };
        let found: BTreeSet<String> = check(&unit, &state)
            .iter()
            .map(|one| {
                format!("{} {} {}: {}", one.line, severity(one), one.rule, one.message.replace(&one.file, "<stdin>"))
            })
            .collect();
        let wanted = case.wanted(section);
        for missing in wanted.iter().filter(|one| !found.contains(**one)) {
            wrong += &format!("{}: missing  {missing}\n    compiler: {}\n", case.name, case.compiler);
        }
        for extra in found.iter().filter(|one| !wanted.contains(one.as_str())) {
            let verdict = if case.accepted { "FALSE ERROR" } else { "not wanted" };
            wrong += &format!("{}: {verdict}  {extra}\n", case.name);
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[test]
fn cases_are_sound() {
    let cases = cases();
    let names: BTreeSet<_> = cases.iter().map(|case| case.name).collect();
    assert_eq!(names.len(), cases.len());
    for case in &cases {
        read(case);
        let has_error = case.wanted.iter().any(|(_, note)| note.contains(" error "));
        assert!(!(case.accepted && has_error), "{}", case.name);
    }
    for section in 2..=COMBINED {
        let count = cases.iter().filter(|case| !case.wanted(section).is_empty()).count();
        assert!(count >= 10, "section {section}: {count}");
    }
}

#[test]
fn follow_up_errors() {
    let mut wrong = String::new();
    for case in cases() {
        let mut run = Command::new(env!("CARGO_BIN_EXE_em_lint"))
            .args(["--deep", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("runs");
        run.stdin.take().expect("a pipe").write_all(case.program.as_bytes()).expect("reads");
        let ended = run.wait_with_output().expect("ends");
        let output = String::from_utf8([ended.stdout, ended.stderr].concat()).expect("text");
        if case.accepted && output.contains(": error") {
            wrong += &format!("{}: FALSE ERROR\n{output}", case.name);
        }
        let single: BTreeSet<&str> = case.wanted(COMBINED);
        let dropped: BTreeSet<&str> = (2..COMBINED).flat_map(|section| case.wanted(section)).collect();
        for note in single.iter().chain(&dropped) {
            let (place, message) = note.split_once(": ").expect("a message");
            let line = place.split(' ').next().expect("a line");
            let shown =
                output.lines().any(|one| one.starts_with(&format!("<stdin>:{line}: ")) && one.contains(message));
            if shown != single.contains(note) {
                wrong += &format!("{}: {} {note}\n", case.name, if shown { "not dropped " } else { "missing " });
            }
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

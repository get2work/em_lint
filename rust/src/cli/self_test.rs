use std::path::Path;

use super::ahead::Ahead;
use super::check::{check, deep_check, start_type_check, Checked};
use super::guarded;
use super::rules::{DEEP_RULES, TYPE_RULES};
use super::text::Console;
use crate::base::{Finding, LintError};
use crate::pp::{build, Source};

struct Case {
    name: &'static str,
    source: &'static str,
    rules: &'static [&'static str],
    expected: Option<(&'static str, Option<(&'static str, usize)>)>,
    deep: bool,
}

const CASES: &[Case] = &[
    Case {
        name: "initializer missing comma",
        source: "const int32 TABLE[2][2] = {\n    {1, 2}\n    {3, 4}\n};\n",
        rules: &["separator"],
        expected: Some(("separator", None)),
        deep: false,
    },
    Case {
        name: "clean map initializer",
        source: "const std::map<int32, int32> VALUES = {\n    {1, 10},\n    {2, 20},\n};\n",
        rules: &["separator"],
        expected: None,
        deep: false,
    },
    Case {
        name: "mapped diagnostic",
        source: "#line 37 \"mapped_case.em\"\nconst int32 VALUES[] = {1 2};\n",
        rules: &["separator"],
        expected: Some(("separator", Some(("mapped_case.em", 37)))),
        deep: false,
    },
    Case {
        name: "host API arity",
        source: "void smoke() {\n    std::string name = get_username(1);\n}\nint64 main() { return 0; }\n",
        rules: &["api-arity"],
        expected: Some(("api-arity", None)),
        deep: false,
    },
    Case {
        name: "nested controls",
        source: "int32 choose(bool outer, bool inner) {\n    if (outer) {\n        while (inner) {\n            \
                 if (!outer) { break; }\n            return 1;\n        }\n    }\n    return 0;\n}\n",
        rules: &["balance", "separator", "stmt", "scope", "return"],
        expected: None,
        deep: false,
    },
    Case {
        name: "mapped macro expansion",
        source: "#define PAIR 1 2\n#line 41 \"expanded.em\"\nconst int32 VALUES[] = {PAIR};\n",
        rules: &["separator"],
        expected: Some(("separator", Some(("expanded.em", 41)))),
        deep: true,
    },
    Case {
        name: "template call and local inference",
        source: "template<typename T> T smoke_identity(T value) { return value; }\n\
                 void smoke() { auto result = smoke_identity(42); }\n",
        rules: DEEP_RULES,
        expected: None,
        deep: true,
    },
    Case {
        name: "mapped type error",
        source: "void smoke(const std::string& text) {\n    int64 size = text.size();\n#line 12 \"types.em\"\n    \
                 size = text;\n}\n",
        rules: &["convert"],
        expected: Some(("convert", Some(("types.em", 12)))),
        deep: false,
    },
];

impl Case {
    fn findings(&self, index: usize) -> Result<Vec<Finding>, LintError> {
        let entry = format!("<self-test-{index}>");
        let source = Source { entry: Some(Path::new(&entry)), text: Some(self.source), ..Source::default() };
        let (unit, mut state) = build(&source, self.deep, &[])?;
        let types = start_type_check(&unit, self.rules);
        let mut ahead = Ahead::default();
        if !self.deep {
            let findings = check(&unit, &mut state, self.rules, &mut ahead)?;
            let checked = Checked::new(&unit, &state, self.rules, findings, types, &mut ahead);
            return match ahead.failures.pop() {
                Some(failure) => Err(LintError::Runtime(failure)),
                None => Ok(checked.guessed.into_iter().chain(checked.proven).collect()),
            };
        }
        let (findings, analysis) = deep_check(&unit, &mut state, self.rules, &mut ahead)?;
        if let Some(failure) = ahead.failures.pop() {
            return Err(LintError::Runtime(failure));
        }
        let counts = &analysis.counts()[..3];
        if analysis.performed && counts.iter().any(|&(_, count)| count == 0) {
            return Err(LintError::Runtime(format!("missing semantic results: {counts:?}")));
        }
        Ok(findings)
    }

    fn passes(&self, findings: &[Finding]) -> bool {
        let Some((rule, site)) = self.expected else {
            return findings.is_empty();
        };
        findings.iter().any(|f| f.rule == rule && site.is_none_or(|(file, line)| f.file == file && f.line == line))
    }
}

pub fn run(console: &mut Console) -> i32 {
    let mut failed = 0;
    let cases = || CASES.iter().filter(|case| !TYPE_RULES.is_empty() || case.rules != ["convert"]);
    for (index, case) in (1..).zip(cases()) {
        let problem = match guarded(|| case.findings(index)) {
            Ok(findings) if case.passes(&findings) => {
                console.print(&format!("ok {index} - {}", case.name));
                continue;
            }
            Ok(findings) if findings.is_empty() => "no finding".to_owned(),
            Ok(findings) => {
                let findings: Vec<String> = findings.iter().map(ToString::to_string).collect();
                findings.join("; ")
            }
            Err(error) => error.to_string(),
        };
        failed += 1;
        console.error(&format!("not ok {index} - {}: {problem}", case.name));
    }
    let total = cases().count();
    if failed > 0 {
        console.error(&format!("self-test: {failed} of {total} failed"));
        return 1;
    }
    console.print(&format!("self-test: {total} passed"));
    0
}

use std::time::Instant;

use super::args::Args;
use super::check::{Analysis, Record, ANALYSIS_NOTICE};
use super::json::Json;
use super::text::Console;
use crate::base::{Finding, State, Unit};

type Fields<'a> = Vec<(&'a str, Json<'a>)>;

pub fn write_json<'a>(
    console: &mut Console,
    mut payload: Fields<'a>,
    diagnostics: Vec<Json<'a>>,
    indent: Option<usize>,
) {
    payload.push(("schema", Json::Int(1)));
    payload.push(("diagnostics", Json::List(diagnostics)));
    let mut text = Json::Object(payload).dump(indent);
    text.push('\n');
    console.text(&text);
}

fn elapsed_ms(start: Instant) -> f64 {
    start.elapsed().as_secs_f64() * 1000.0
}

#[derive(Default)]
pub struct Outcome<'a> {
    pub findings: &'a [Finding],
    pub rules: &'a [&'static str],
    pub skipped: &'a [&'static str],
    pub problems: &'a [String],
    pub warnings: Vec<String>,
    pub records: Option<Vec<Record>>,
    pub analysis: Option<&'a Analysis>,
    pub deep: bool,
    pub unit: Option<&'a Unit>,
}

impl Outcome<'_> {
    fn status(&self) -> &'static str {
        if !self.problems.is_empty() {
            "incomplete"
        } else if !self.findings.is_empty() {
            "findings"
        } else {
            "complete"
        }
    }

    fn files_and_lines(&self) -> (usize, usize) {
        self.unit.map_or((0, 0), |unit| (unit.files.len(), unit.line_count()))
    }

    pub fn write_json(&self, console: &mut Console, start: Instant) {
        let ms = elapsed_ms(start);
        let (files, lines) = self.files_and_lines();
        let payload = vec![
            ("findings", Json::List(self.findings.iter().map(finding_json).collect())),
            ("rules", Json::texts(self.rules)),
            ("files", Json::Int(files)),
            ("lines", Json::Int(lines)),
            ("ms", Json::Millis(ms)),
            ("status", self.status().into()),
            ("complete", Json::Bool(self.problems.is_empty())),
            ("problems", Json::texts(self.problems)),
            ("skipped_rules", Json::texts(self.skipped)),
            (
                "analysis",
                self.analysis.map_or(Json::Null, |analysis| analysis.as_json(if self.deep { "deep" } else { "auto" })),
            ),
            ("warnings", Json::texts(&self.warnings)),
        ];
        let records = self.records.iter().flatten().map(record_json).collect();
        write_json(console, payload, records, Some(2));
    }

    fn write_text(&self, console: &mut Console, args: &Args, start: Instant) {
        let ms = elapsed_ms(start);
        if let Some(records) = &self.records {
            for record in records {
                print_record(console, record);
            }
        } else {
            print_warnings(console, &self.warnings);
            for finding in self.findings {
                console.print(&finding.to_string());
                if let Some(hint) = finding.hint.as_deref().filter(|hint| !hint.is_empty()) {
                    console.print(&format!("  hint: {hint}"));
                }
            }
        }
        for problem in self.problems {
            console.error(&format!("error: incomplete check: {problem}"));
        }
        if !self.problems.is_empty() || args.quiet {
            return;
        }
        let (files, lines) = self.files_and_lines();
        let summary = if self.records.is_none() {
            format!("{} finding(s)", self.findings.len())
        } else {
            format!("{} error(s), {} warning(s)", self.findings.len(), self.warnings.len())
        };
        console.print(&format!("{summary} in {files} file(s), {lines} lines ({ms:.0} ms)"));
        console.print(&format!("  status: {}; rules: {}", self.status(), self.rules.join(" ")));
        if let Some(analysis) = self.analysis.filter(|_| args.deep) {
            let detail = if analysis.performed {
                analysis.counts().map(|(key, count)| format!("{key}: {count}")).join(", ")
            } else {
                "skipped (no semantic rules selected)".to_owned()
            };
            console.print(&format!("  analysis: {detail}"));
            for limit in &analysis.limits {
                console.print(&format!(
                    "  deep analysis stopped early: {limit}; later code was checked by the other rules only"
                ));
            }
            console.print(&format!("  {ANALYSIS_NOTICE}"));
        }
        if !self.skipped.is_empty() {
            console.print(&format!("  skipped for this input: {}", self.skipped.join(" ")));
        }
        if !args.allow.is_empty() {
            console.print(&format!("  additional host symbols: {}", args.allow.len()));
        }
    }
}

pub fn emit(console: &mut Console, args: &Args, state: &State, start: Instant, mut outcome: Outcome) {
    let mut warnings = state.pp_warnings.clone();
    if let Some(records) = &mut outcome.records {
        records.extend(warnings.iter().map(|text| warning_record(text)));
        records.sort_by(|a, b| record_key(a).cmp(&record_key(b)));
    }
    warnings.append(&mut outcome.warnings);
    outcome.warnings = warnings;
    if args.json {
        outcome.write_json(console, start);
    } else {
        outcome.write_text(console, args, start);
    }
}

fn record_key(record: &Record) -> (bool, Option<&(String, usize)>, &str, &str) {
    (record.site.is_none(), record.site.as_ref(), record.rule, &record.message)
}

// `#line` names and warning bodies can hold `:N: ` too, so the place counts only when there is exactly one.
fn warning_record(text: &str) -> Record {
    let mut marks = line_marks(text);
    let (site, message) = match (marks.next(), marks.next()) {
        (Some((start, number, end)), None) if start > 0 => (Some((text[..start].to_owned(), number)), &text[end..]),
        _ => (None, text),
    };
    Record {
        severity: "warning",
        confidence: "low",
        rule: "preprocessor",
        site,
        message: message.to_owned(),
        hint: None,
    }
}

fn line_marks(text: &str) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
    let mut from = 0;
    std::iter::from_fn(move || loop {
        let start = from + text[from..].find(':')?;
        from = start + 1;
        let digits = text[from..].bytes().take_while(u8::is_ascii_digit).count();
        let end = from + digits;
        if (1..=10).contains(&digits) && !text[from..].starts_with('0') && text[end..].starts_with(": ") {
            let number = text[from..end].parse().unwrap_or(usize::MAX);
            from = end + 2;
            return Some((start, number, from));
        }
    })
}

fn finding_json(finding: &Finding) -> Json<'_> {
    let mut out: Fields = vec![
        ("rule", finding.rule.into()),
        ("file", finding.file.as_str().into()),
        ("line", Json::Int(finding.line)),
        ("message", finding.message.as_str().into()),
    ];
    push_hint(&mut out, finding.hint.as_deref());
    Json::Object(out)
}

fn push_hint<'a>(out: &mut Fields<'a>, hint: Option<&'a str>) {
    if let Some(hint) = hint.filter(|hint| !hint.is_empty()) {
        out.push(("hint", hint.into()));
    }
}

fn record_json(record: &Record) -> Json<'_> {
    let severity = ("severity", record.severity.into());
    let confidence = ("confidence", record.confidence.into());
    let (file, line) =
        record.site.as_ref().map_or((Json::Null, Json::Null), |site| (site.0.as_str().into(), Json::Int(site.1)));
    let mut place: Fields =
        vec![("rule", record.rule.into()), ("file", file), ("line", line), ("message", record.message.as_str().into())];
    push_hint(&mut place, record.hint.as_deref());
    // The field order of both kinds is part of the JSON output.
    if record.rule == "preprocessor" {
        place.splice(0..0, [severity, confidence]);
    } else {
        place.extend([severity, confidence]);
    }
    Json::Object(place)
}

fn print_record(console: &mut Console, record: &Record) {
    let site = record.site.as_ref().map_or(String::new(), |(file, line)| format!("{file}:{line}: "));
    let mut print = |line: &str| {
        if record.severity == "warning" {
            console.error(line);
        } else {
            console.print(line);
        }
    };
    print(&format!(
        "{site}{} [{} confidence]: {}: {}",
        record.severity, record.confidence, record.rule, record.message
    ));
    if let Some(hint) = record.hint.as_deref().filter(|hint| !hint.is_empty()) {
        print(&format!("  hint: {hint}"));
    }
}

pub fn print_warnings(console: &mut Console, warnings: &[String]) {
    for warning in warnings {
        console.error(&format!("warning: {warning}"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_preprocessor_warning_has_a_place_only_with_one_mark() {
        for (text, site, message) in [
            ("a.em:3: text", Some(("a.em", 3)), "text"),
            ("a:b.em:3: text: more", Some(("a:b.em", 3)), "text: more"),
            ("a.em:3: see b.em:4: text", None, "a.em:3: see b.em:4: text"),
            ("a.em:03: text", None, "a.em:03: text"),
            ("a.em:12345678901: text", None, "a.em:12345678901: text"),
            (":3: text", None, ":3: text"),
            ("a.em:3:4: text", Some(("a.em:3", 4)), "text"),
            ("a.em:3: ", Some(("a.em", 3)), ""),
            ("é::7: ü", Some(("é:", 7)), "ü"),
        ] {
            let record = warning_record(text);
            let found = record.site.as_ref().map(|(file, line)| (file.as_str(), *line));
            assert_eq!((found, record.message.as_str()), (site, message), "{text}");
        }
    }
}

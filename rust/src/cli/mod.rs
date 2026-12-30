mod ahead;
mod args;
mod check;
mod json;
mod output;
#[cfg(feature = "model")]
mod part;
mod path;
#[cfg(feature = "model")]
pub mod places;
#[cfg(feature = "model")]
mod plain;
mod rules;
mod self_test;
mod text;

use std::any::Any;
use std::io::{ErrorKind, Read};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::time::Instant;

use ahead::Ahead;
use args::{Args, Parsed};
use check::Checked;
use output::{emit, print_warnings, write_json, Outcome};
use path::CliPath;
use rules::{cli_rules, parse_cli_rules, CLOSURE_RULES, DEEP_RULES};
use text::repr;

pub use check::{check, deep_check, Analysis};
pub use rules::parse_rule_option;
pub use text::Console;

use crate::base::{LintError, LintInputError, StripError, API_RULES};
use crate::pp::{decode_utf8_sig, pp_source, prepare, strerror, Source};

const VERSION: &str = env!("CARGO_PKG_VERSION");

struct Run<'c, 'w> {
    console: &'c mut Console<'w>,
    start: Instant,
    json: bool,
    rules: Vec<&'static str>,
    skipped: Vec<&'static str>,
}

pub fn main(prog: &str, argv: &[String], console: &mut Console) -> i32 {
    let mut run = Run {
        start: Instant::now(),
        json: argv.iter().any(|arg| arg == "--json"),
        rules: Vec::new(),
        skipped: Vec::new(),
        console,
    };
    let code = match guarded(|| Ok::<_, LintError>(run.main(prog, argv))) {
        Ok(Ok(code)) => code,
        Ok(Err(message)) => run.incomplete(message),
        Err(error) => run.incomplete(problem_text(error, "cannot complete check")),
    };
    match run.console.finish() {
        Ok(()) => code,
        Err(error) => {
            if error.kind() != ErrorKind::BrokenPipe {
                run.console.error(&format!("error: cannot write the output: {error}"));
            }
            2
        }
    }
}

fn guarded<T, E: Into<LintError>>(work: impl FnOnce() -> Result<T, E>) -> Result<T, LintError> {
    let payload = match catch_unwind(AssertUnwindSafe(work)) {
        Ok(result) => return result.map_err(Into::into),
        Err(payload) => payload,
    };
    let payload = match payload.downcast::<LintError>() {
        Ok(error) => return Err(*error),
        Err(payload) => payload,
    };
    Err(LintError::Runtime(format!("internal error: {}", panic_text(&*payload))))
}

fn panic_text(payload: &(dyn Any + Send)) -> &str {
    let text = payload.downcast_ref::<String>().map(String::as_str);
    text.or_else(|| payload.downcast_ref::<&str>().copied()).unwrap_or("unknown")
}

fn problem_text(error: LintError, stage: &str) -> String {
    match error {
        LintError::Input(_) | LintError::Strip(_) => error.to_string(),
        LintError::Recursion => "input nesting is too deep to analyze safely".to_owned(),
        LintError::Value(text) => format!("invalid source metadata: {text}"),
        LintError::Runtime(text) | LintError::Os(_, text) => format!("{stage}: {text}"),
    }
}

impl Run<'_, '_> {
    fn incomplete(&mut self, message: String) -> i32 {
        if self.json {
            let outcome =
                Outcome { rules: &self.rules, skipped: &self.skipped, problems: &[message], ..Outcome::default() };
            outcome.write_json(self.console, self.start);
        } else {
            self.console.error(&format!("error: {message}"));
        }
        2
    }

    fn main(&mut self, prog: &str, argv: &[String]) -> Result<i32, String> {
        let mut args = match args::parse(argv) {
            Ok(Parsed::Run(args)) => *args,
            Ok(Parsed::Help) => {
                self.console.text(&args::help(&text::safe_text(prog)));
                return Ok(0);
            }
            Err(error) => return Err(format!("{error}; use --help for usage")),
        };
        self.json = args.json;
        let info = args.list_rules || args.list_api || args.version || args.self_test;
        if !info && args.entry.is_none() && args.bundle.is_none() && Path::new("main.em").is_file() {
            args.entry = Some("main.em".to_owned());
        }
        mode_problem(&args)?;
        if args.version {
            if args.json {
                let payload = vec![("version", VERSION.into())];
                write_json(self.console, payload, Vec::new(), None);
            } else {
                self.console.print(&format!("em_lint {VERSION}"));
            }
            return Ok(0);
        }
        if args.self_test {
            return Ok(self_test::run(self.console));
        }
        if args.list_rules {
            return Ok(rules::list_rules(self.console, args.json));
        }
        if args.list_api {
            return Ok(rules::list_api(self.console, args.json));
        }
        self.select(&mut args)?;
        self.lint(&args)
    }

    fn select(&mut self, args: &mut Args) -> Result<(), String> {
        for define in &args.defines {
            let name = define.split('=').next().unwrap_or("");
            if !is_bare_name(name) || define.contains(['\r', '\n', '\0']) {
                return Err(format!(
                    "-D expects NAME[=VALUE] with a bare ASCII name and one line; invalid: {}",
                    repr(define)
                ));
            }
        }
        let selected =
            if args.expand { Vec::new() } else { parse_cli_rules(args.rules.as_deref(), "--rules", &cli_rules())? };
        if args.rules.is_some() && selected.iter().any(|name| DEEP_RULES.contains(name)) {
            args.deep = true;
        }
        let dropped = parse_cli_rules(args.skip.as_deref(), "--skip", &[])?;
        self.rules = selected;

        let invalid: Vec<String> =
            args.allow.iter().filter(|name| !is_bare_name(name)).map(|name| repr(name)).collect();
        if !invalid.is_empty() {
            return Err(format!("--allow expects one bare ASCII symbol per option; invalid: {}", invalid.join(", ")));
        }
        for path in [&mut args.root, &mut args.bundle].into_iter().flatten() {
            if path.is_empty() {
                path.push('.');
            }
        }
        let mut allowed: Vec<String> = Vec::new();
        for name in args.allow.drain(..) {
            if !allowed.contains(&name) {
                allowed.push(name);
            }
        }
        args.allow = allowed;

        let disk_entry = args.entry.as_deref().filter(|&entry| entry != "-");
        if args.bundle.as_deref() == Some("-") {
            return Err("--bundle - is not supported; use positional - to lint UTF-8 stdin".to_owned());
        }
        if args.root.is_some() && disk_entry.is_none() {
            return Err("--root is only valid with a disk ENTRY.em".to_owned());
        }
        if let Some(entry) = disk_entry {
            if !CliPath::new(entry).suffix().eq_ignore_ascii_case(".em") {
                return Err(format!("entry must be an .em file: {entry}"));
            }
        }

        let rules = std::mem::take(&mut self.rules);
        (self.skipped, self.rules) = rules.into_iter().partition(|name| dropped.contains(name));
        if disk_entry.is_none() {
            let rules = std::mem::take(&mut self.rules);
            let (unavailable, rules): (Vec<_>, _) = rules.into_iter().partition(|name| CLOSURE_RULES.contains(name));
            self.rules = rules;
            self.skipped.extend(unavailable);
        }
        if self.rules.is_empty() && !args.expand {
            return Err("no effective rules remain after --skip and input-specific filtering".to_owned());
        }
        Ok(())
    }

    fn lint(&mut self, args: &Args) -> Result<i32, String> {
        let root = args.root.as_deref().map(existing_root).transpose()?;
        let (stdin, entry);
        let source = match args.entry.as_deref() {
            Some("-") => {
                stdin = read_stdin().map_err(|error| error.to_string())?;
                Source { entry: Some(Path::new("<stdin>")), text: Some(&stdin), ..Source::default() }
            }
            Some(path) => {
                entry = entry_path(path, root);
                Source { entry: Some(&entry), root, ..Source::default() }
            }
            None => Source { bundle: args.bundle.as_deref().map(Path::new), ..Source::default() },
        };
        let unprepared = |error| problem_text(error, "cannot prepare source");
        if args.expand {
            let mut warnings = Vec::new();
            let expanded = guarded(|| pp_source(&source, &args.defines, &mut warnings));
            print_warnings(self.console, &warnings);
            let (raw, ..) = expanded.map_err(unprepared)?;
            return match self.console.raw(raw.as_bytes()) {
                Ok(()) => Ok(0),
                Err(error) => Err(format!("<stdout>: cannot write expanded source: {error}")),
            };
        }
        let (unit, mut state, direct) =
            guarded(|| prepare(&source, args.deep, &args.defines, &self.rules)).map_err(unprepared)?;

        let mut problems: Vec<String> = state
            .bundle_errors
            .iter()
            .map(|error| format!("{}: incomplete include closure: {error}", state.source))
            .collect();
        let need_api: Vec<&str> = self.rules.iter().copied().filter(|name| API_RULES.contains(name)).collect();
        if state.api.is_empty() && !need_api.is_empty() {
            problems.push(format!("host symbol inventory is empty; required by: {}", need_api.join(" ")));
        }
        state.api.added.extend(args.allow.iter().cloned());
        state.allowed = args.allow.iter().cloned().collect();

        let mut records = (args.json || args.deep || args.diagnostics).then(Vec::new);
        let (mut findings, mut advisories, mut analysis) = Default::default();
        let strict = args.deep || args.rules.is_some();
        if problems.is_empty() && !direct.is_empty() {
            let checked = Checked { proven: direct, ..Checked::default() };
            (findings, advisories) = check::diagnostics(checked, strict, records.as_mut());
        } else if problems.is_empty() {
            let types = check::start_type_check(&unit, &self.rules);
            let mut ahead = Ahead::default();
            let checked = guarded(|| {
                check::run_ahead(&unit, &mut state, &self.rules, &mut ahead);
                let (findings, analysis) = deep_check(&unit, &mut state, &self.rules, &mut ahead)?;
                let checked = Checked::new(&unit, &state, &self.rules, findings, types, &mut ahead);
                let (blocking, warnings) = check::diagnostics(checked, strict, records.as_mut());
                Ok::<_, StripError>((blocking, warnings, Some(analysis)))
            });
            match checked {
                Ok(checked) => (findings, advisories, analysis) = checked,
                Err(error) => problems.push(problem_text(error, "cannot complete check")),
            }
            problems.append(&mut ahead.failures);
        }
        let outcome = Outcome {
            findings: &findings,
            rules: &self.rules,
            skipped: &self.skipped,
            problems: &problems,
            warnings: advisories,
            records,
            analysis: analysis.as_ref(),
            deep: args.deep,
            unit: Some(&unit),
        };
        emit(self.console, args, &state, self.start, outcome);
        Ok(if !problems.is_empty() { 2 } else { i32::from(!findings.is_empty()) })
    }
}

fn is_bare_name(name: &str) -> bool {
    name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

fn existing_root(root: &str) -> Result<&Path, String> {
    let path = Path::new(root);
    let problem = if !path.exists() {
        "does not exist"
    } else if !path.is_dir() {
        "is not a directory"
    } else {
        return Ok(path);
    };
    Err(format!("include root {problem}: {}", CliPath::new(root).text()))
}

fn entry_path(entry: &str, root: Option<&Path>) -> PathBuf {
    let path = PathBuf::from(entry);
    if let Some(root) = root.filter(|_| !path.is_absolute() && !path.exists()) {
        let fallback = root.join(&path);
        if fallback.exists() {
            return fallback;
        }
    }
    path
}

fn read_stdin() -> Result<String, LintInputError> {
    let mut data = Vec::new();
    if let Err(error) = std::io::stdin().lock().read_to_end(&mut data) {
        let reason = format!("cannot read input: {}", strerror(&error));
        return Err(LintInputError::new("<stdin>", reason));
    }
    decode_utf8_sig(data).map_err(|(at, reason)| {
        let reason = format!("input is not valid UTF-8 at byte {at}: {reason}");
        LintInputError::new("<stdin>", reason)
    })
}

fn mode_problem(args: &Args) -> Result<(), String> {
    let modes = [args.entry.is_some(), args.bundle.is_some(), args.self_test, args.list_rules];
    let modes = modes.iter().filter(|&&mode| mode).count();
    let problem = if args.version && (modes > 0 || args.list_api) {
        "use --version alone or with --json"
    } else if args.list_api && modes > 0 {
        "--list-api cannot be combined with ENTRY.em, --bundle, -, --self-test, or --list-rules"
    } else if modes == 0 && !(args.list_api || args.version) {
        "choose one input: ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    } else if modes > 1 {
        "choose exactly one of ENTRY.em, --bundle FILE, -, --self-test, or --list-rules"
    } else {
        ""
    };
    if !problem.is_empty() {
        return Err(problem.to_owned());
    }
    let info = args.self_test || args.list_rules || args.list_api || args.version;
    if !info && !args.expand {
        return Ok(());
    }
    let json = args.json && !(args.list_rules || args.list_api || args.version);
    let extras: Vec<&str> = [
        (info && args.root.is_some(), "--root"),
        (info && !args.defines.is_empty(), "-D"),
        (info && args.expand, "--expand"),
        (args.deep, "--deep"),
        (!args.allow.is_empty(), "--allow"),
        (args.rules.is_some(), "--rules"),
        (args.skip.is_some(), "--skip"),
        (args.quiet, "--quiet"),
        (args.diagnostics, "--diagnostics"),
        (json, "--json"),
    ]
    .iter()
    .filter_map(|&(given, option)| given.then_some(option))
    .collect();
    if extras.is_empty() {
        return Ok(());
    }
    let extras = extras.join(", ");
    Err(if args.version {
        format!("--version cannot be combined with {extras}")
    } else if args.list_api {
        format!("--list-api cannot be combined with {extras}")
    } else if !info {
        format!("-E/--expand cannot be combined with {extras}")
    } else {
        format!("{extras} may only be used for a lint input")
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn problem(work: impl FnOnce() -> Result<(), StripError>) -> String {
        guarded(work).map_or_else(|error| problem_text(error, "cannot complete check"), |()| String::new())
    }

    struct Full(usize);

    impl std::io::Write for Full {
        fn write(&mut self, data: &[u8]) -> std::io::Result<usize> {
            if self.0 == 0 {
                return Err(ErrorKind::StorageFull.into());
            }
            let count = data.len().min(self.0);
            self.0 -= count;
            Ok(count)
        }

        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn lost_output_is_no_success() {
        for (room, code) in [(0, 2), (5, 2), (1000, 0)] {
            let mut errors = Vec::new();
            let argv = ["--version".to_owned()];
            assert_eq!(main("em_lint", &argv, &mut Console::new(Full(room), &mut errors)), code);
            assert_eq!(String::from_utf8_lossy(&errors).contains("cannot write the output"), code == 2);
        }
    }

    #[test]
    fn every_way_to_fail_becomes_a_problem() {
        assert_eq!(problem(|| Ok(())), "");
        assert_eq!(problem(|| Err(StripError("a.em:1: open comment".into()))), "a.em:1: open comment");
        assert_eq!(
            problem(|| std::panic::resume_unwind(Box::new(LintError::Recursion))),
            "input nesting is too deep to analyze safely"
        );
        assert_eq!(
            problem(|| std::panic::resume_unwind(Box::new("index 3".to_owned()))),
            "cannot complete check: internal error: index 3"
        );
    }
}

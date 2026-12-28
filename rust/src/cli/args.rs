use super::text::repr;
use crate::base::is_decimal;

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Args {
    pub entry: Option<String>,
    pub deep: bool,
    pub json: bool,
    pub quiet: bool,
    pub diagnostics: bool,
    pub bundle: Option<String>,
    pub root: Option<String>,
    pub defines: Vec<String>,
    pub expand: bool,
    pub rules: Option<String>,
    pub skip: Option<String>,
    pub allow: Vec<String>,
    pub list_rules: bool,
    pub list_api: bool,
    pub version: bool,
    pub self_test: bool,
}

#[derive(Debug, PartialEq)]
pub enum Parsed {
    Run(Box<Args>),
    Help,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Action {
    Deep,
    Json,
    Quiet,
    Diagnostics,
    Bundle,
    Root,
    Define,
    Expand,
    Rules,
    Skip,
    Allow,
    ListRules,
    ListApi,
    Version,
    SelfTest,
    Help,
}

const OPTIONS: &[(&str, Action, &str)] = &[
    ("--deep", Action::Deep, "--deep"),
    ("--json", Action::Json, "--json"),
    ("--quiet", Action::Quiet, "--quiet"),
    ("--d", Action::Deep, "--d"),
    ("--diagnostics", Action::Diagnostics, "--diagnostics"),
    ("--bundle", Action::Bundle, "--bundle"),
    ("--root", Action::Root, "--root"),
    ("-D", Action::Define, "-D"),
    ("-E", Action::Expand, "-E/--expand"),
    ("--expand", Action::Expand, "-E/--expand"),
    ("--rules", Action::Rules, "--rules"),
    ("--skip", Action::Skip, "--skip"),
    ("--allow", Action::Allow, "--allow"),
    ("--list-rules", Action::ListRules, "--list-rules"),
    ("--list-api", Action::ListApi, "--list-api"),
    ("--version", Action::Version, "--version"),
    ("--self-test", Action::SelfTest, "--self-test"),
    ("-h", Action::Help, "-h/--help"),
    ("--help", Action::Help, "-h/--help"),
];

#[derive(Clone, Copy)]
struct Known {
    action: Action,
    name: &'static str,
    short: bool,
}

struct Optional<'a> {
    known: Option<Known>,
    equals: bool,
    explicit: Option<&'a str>,
}

impl Action {
    fn takes_value(self) -> bool {
        matches!(self, Action::Bundle | Action::Root | Action::Define | Action::Rules | Action::Skip | Action::Allow)
    }
}

fn find_option(spelling: &str) -> Option<Known> {
    OPTIONS.iter().find(|(option, _, _)| *option == spelling).map(|&(option, action, name)| Known {
        action,
        name,
        short: !option.starts_with("--"),
    })
}

fn looks_negative(arg: &str) -> bool {
    let digits = &arg[1..];
    let digits = digits.strip_prefix('.').unwrap_or(digits);
    digits.starts_with(is_decimal)
}

fn parse_optional(arg: &str) -> Option<Optional<'_>> {
    if !arg.starts_with('-') {
        return None;
    }
    if let Some(known) = find_option(arg) {
        return Some(Optional { known: Some(known), equals: false, explicit: None });
    }
    if arg.len() == 1 {
        return None;
    }
    if let Some((option, value)) = arg.split_once('=') {
        if let Some(known) = find_option(option) {
            return Some(Optional { known: Some(known), equals: true, explicit: Some(value) });
        }
    }
    if !arg.starts_with("--") {
        let second = arg[1..].chars().next().map_or(0, char::len_utf8);
        if let Some(known) = find_option(&arg[..1 + second]) {
            return Some(Optional { known: Some(known), equals: false, explicit: Some(&arg[1 + second..]) });
        }
    }
    if looks_negative(arg) || arg.contains(' ') {
        return None;
    }
    Some(Optional { known: None, equals: false, explicit: None })
}

struct Parser<'a> {
    strings: &'a [String],
    pattern: Vec<u8>,
    optionals: Vec<Option<Optional<'a>>>,
    entry_open: bool,
    args: Args,
    extras: Vec<String>,
}

enum Stop {
    Help,
    Error(String),
}

pub fn parse(strings: &[String]) -> Result<Parsed, String> {
    let mut parser = Parser {
        strings,
        pattern: Vec::with_capacity(strings.len()),
        optionals: Vec::with_capacity(strings.len()),
        entry_open: true,
        args: Args::default(),
        extras: Vec::new(),
    };
    match parser.run() {
        Ok(()) if parser.extras.is_empty() => Ok(Parsed::Run(Box::new(parser.args))),
        Ok(()) => Err(format!("unrecognized arguments: {}", parser.extras.join(" "))),
        Err(Stop::Help) => Ok(Parsed::Help),
        Err(Stop::Error(message)) => Err(message),
    }
}

impl<'a> Parser<'a> {
    fn run(&mut self) -> Result<(), Stop> {
        let mut separated = false;
        for arg in self.strings {
            let optional = if separated || arg == "--" { None } else { parse_optional(arg) };
            self.pattern.push(if optional.is_some() {
                b'O'
            } else if arg == "--" && !separated {
                separated = true;
                b'-'
            } else {
                b'A'
            });
            self.optionals.push(optional);
        }

        let last = self.optionals.iter().rposition(Option::is_some);
        let mut start = 0;
        while last.is_some_and(|last| start <= last) {
            let next =
                (start..self.optionals.len()).find(|&i| self.optionals[i].is_some()).unwrap_or(self.optionals.len());
            if start != next {
                let end = self.consume_entry(start);
                if end > start {
                    start = end;
                    continue;
                }
                self.extras.extend_from_slice(&self.strings[start..next]);
                start = next;
            }
            start = self.consume_optional(start)?;
        }
        let stop = self.consume_entry(start);
        self.extras.extend_from_slice(&self.strings[stop..]);
        Ok(())
    }

    fn consume_entry(&mut self, start: usize) -> usize {
        if !self.entry_open {
            return start;
        }
        let rest = &self.pattern[start..];
        let dashes = |from: usize| rest[from..].iter().take_while(|&&c| c == b'-').count();
        let mut length = dashes(0);
        length += usize::from(rest.get(length) == Some(&b'A'));
        length += dashes(length);
        if length == 0 && rest.first() == Some(&b'O') {
            return start;
        }
        self.entry_open = false;
        let end = start + length;
        self.args.entry = (start..end).find(|&i| self.pattern[i] == b'A').map(|i| self.strings[i].clone());
        end
    }

    fn consume_optional(&mut self, start: usize) -> Result<usize, Stop> {
        let Some(Optional { known, mut equals, mut explicit }) = self.optionals[start].take() else {
            return Ok(start + 1);
        };
        let Some(mut known) = known else {
            match self.strings[start].as_str() {
                "--update" => return Err(Stop::Error("use --update alone or with --source".to_owned())),
                "--source" => return Err(Stop::Error("use --source only after --update".to_owned())),
                "--check-update" => return Err(Stop::Error("use --check-update alone or with --json".to_owned())),
                _ => (),
            }
            self.extras.push(self.strings[start].clone());
            return Ok(start + 1);
        };
        // Nothing takes effect until the whole argument is understood: `-hE=1` is an error, not the help.
        let mut taken: Vec<(Action, String)> = Vec::new();
        let mut stop = start + 1;
        loop {
            let takes_value = known.action.takes_value();
            let Some(value) = explicit else {
                let value = if takes_value {
                    if self.pattern.get(start + 1) != Some(&b'A') {
                        return Err(Stop::Error(format!("argument {}: expected one argument", known.name)));
                    }
                    stop = start + 2;
                    self.strings[start + 1].clone()
                } else {
                    String::new()
                };
                taken.push((known.action, value));
                break;
            };
            if takes_value {
                taken.push((known.action, value.to_owned()));
                break;
            }
            let first = value.chars().next();
            let Some(first) = first.filter(|&c| known.short && !equals && c != '-') else {
                return Err(Stop::Error(format!("argument {}: ignored explicit argument {}", known.name, repr(value))));
            };
            taken.push((known.action, String::new()));
            let Some(joined) = find_option(&format!("-{first}")) else {
                self.extras.push(format!("-{value}"));
                break;
            };
            known = joined;
            let rest = &value[first.len_utf8()..];
            (equals, explicit) = match rest.strip_prefix('=') {
                Some(rest) => (true, Some(rest)),
                None => (false, Some(rest).filter(|rest| !rest.is_empty())),
            };
        }
        for (action, value) in taken {
            self.take(action, value)?;
        }
        Ok(stop)
    }

    fn take(&mut self, action: Action, value: String) -> Result<(), Stop> {
        let args = &mut self.args;
        match action {
            Action::Deep => args.deep = true,
            Action::Json => args.json = true,
            Action::Quiet => args.quiet = true,
            Action::Diagnostics => args.diagnostics = true,
            Action::Bundle => args.bundle = Some(value),
            Action::Root => args.root = Some(value),
            Action::Define => args.defines.push(value),
            Action::Expand => args.expand = true,
            Action::Rules => args.rules = Some(value),
            Action::Skip => args.skip = Some(value),
            Action::Allow => args.allow.push(value),
            Action::ListRules => args.list_rules = true,
            Action::ListApi => args.list_api = true,
            Action::Version => args.version = true,
            Action::SelfTest => args.self_test = true,
            Action::Help => return Err(Stop::Help),
        }
        Ok(())
    }
}

pub fn help(prog: &str) -> String {
    let summary = if cfg!(feature = "model") {
        "Offline EnmaScript checks. Certain errors block; other semantic checks run as warnings."
    } else {
        "Offline EnmaScript checks. Semantic checks run automatically as warnings."
    };
    let strict = if cfg!(feature = "model") {
        "treat inference, template and overload findings as errors;\n                   show severity and confidence"
    } else {
        "treat inference, template, overload and undeclared findings as errors\n                   \
         (except possible imports); show severity and confidence"
    };
    HELP.replace("{summary}", summary).replace("{strict}", strict).replace("{prog}", prog)
}

const HELP: &str = "\
usage: {prog} [OPTIONS] [ENTRY.em | --bundle FILE | -]
       {prog} --list-rules [--json] | --list-api [--json]
       {prog} --version [--json] | --self-test
       {prog} --check-update [--json] | --update [--source]

{summary}

common:
  ENTRY.em         entry file (default: ./main.em), or - for UTF-8 stdin
  --deep           {strict}
  --json           write one JSON result with diagnostics to stdout
  --quiet          hide all text summaries, keep findings and warnings

input:
  --bundle FILE    check a flattened bundle
  --root DIR       fallback include root for disk entries
  -D NAME[=VALUE]  define a macro (repeatable)
  -E, --expand     preprocess only, with #line markers (accepts -D)

rule selection:
  --rules LIST     run only comma-separated rules; semantic rules imply --deep
  --skip LIST      skip comma-separated rules
  --allow NAME     allow a bare host symbol (repeatable)

info:
  --list-rules     list rules and descriptions
  --list-api       list documented API arity checks (partial coverage)
  --version        show the linter version
  --self-test      run built-in smoke tests
  -h, --help       show this help message and exit

updates:
  --check-update   check GitHub for a newer stable release without installing
  --update         verify and install a newer prebuilt binary (Windows and Linux x64)
  --source         with --update, build the release with Cargo instead
  Interactive disk checks can notify once a day. Set EM_LINT_NO_UPDATE=1 to opt out.
  Manual downloads: https://github.com/get2work/em_lint/releases/latest

Examples:
  {prog} main.em
  {prog} --deep --json main.em

Exit: 0 no blocking findings, 1 blocking findings, 2 invalid or incomplete.
Warnings never block. Possible imports always warn.
";

#[cfg(test)]
mod tests {
    use super::*;

    fn read(line: &str) -> Result<Parsed, String> {
        parse(&line.split('|').map(str::to_owned).collect::<Vec<_>>())
    }

    #[test]
    fn invalid_arguments_have_specific_errors() {
        for (line, error) in [
            ("-hE=1", "argument -E/--expand: ignored explicit argument '1'"),
            ("-E-", "argument -E/--expand: ignored explicit argument '-'"),
            ("--json=it's", "argument --json: ignored explicit argument \"it's\""),
            ("--rules|--json", "argument --rules: expected one argument"),
            ("-EX|-", "unrecognized arguments: -X"),
            ("--dee|-", "unrecognized arguments: --dee"),
            ("a b|c", "unrecognized arguments: c"),
            ("-|--|x", "unrecognized arguments: x"),
        ] {
            assert_eq!(read(line), Err(error.to_owned()), "{line}");
        }
    }

    #[test]
    fn values_and_joined_options() {
        let entry = |entry: &str| Args { entry: Some(entry.to_owned()), ..Args::default() };
        let define = |value: &str| Args { defines: vec![value.to_owned()], ..entry("-") };
        for (line, args) in [
            ("-EDA=1|-", Args { expand: true, ..define("A=1") }),
            ("-ED|A|-", Args { expand: true, ..define("A") }),
            ("-D=A=B|-", define("A=B")),
            ("--rules|-5", Args { rules: Some("-5".to_owned()), ..Args::default() }),
            ("-5", entry("-5")),
            ("-a b", entry("-a b")),
            ("--|--json", entry("--json")),
        ] {
            assert_eq!(read(line), Ok(Parsed::Run(Box::new(args))), "{line}");
        }
        assert_eq!(read("-Eh"), Ok(Parsed::Help));
        assert_eq!(read("--bogus|-h"), Ok(Parsed::Help));
    }
}

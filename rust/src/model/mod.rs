pub mod index;
pub mod library;
pub mod parse;
pub mod problem;
pub mod program;
pub mod quirks;
pub mod render;
pub mod rules;
pub mod syntax;
pub mod syntax_errors;
#[cfg(test)]
pub mod testing;
pub mod tokens;
pub mod typer;
pub mod types;
pub mod words;

use std::any::Any;
use std::sync::mpsc::{channel, Receiver, Sender};
use std::sync::Mutex;
use std::thread::{Builder, JoinHandle};

use library::Library;
use problem::{Problem, Report};
use program::{Extent, Program};
use tokens::Tokens;
use typer::Typer;
use words::Symbol;

use crate::base::{has_entry_point, Finding, HashMap, HashSet, LintError, LocalCheck, State, Unit};

const STACK: usize = 512 << 20;
const REPEATED: usize = 100;

#[cfg(test)]
pub fn analyze(unit: &Unit, state: &State) -> Typer {
    let extent = if state.bundle_errors.is_empty() { Extent::Whole } else { Extent::Open };
    analyze_tokens(Tokens::of_unit(unit), extent)
}

fn analyze_tokens(tokens: Tokens, extent: Extent) -> Typer {
    let library = Library::load();
    let program = Program::read(tokens, extent, &library);
    let mut typer = Typer::new(program, library);
    typer.walk();
    rules::check(&mut typer);
    typer.walk_instances();
    typer.walk_templates();
    // Last, because it remembers the values it asks for, and a remembered value reports nothing.
    rules::check_instances(&mut typer);
    typer
}

/// Refused by the compiler without `render::` or `using namespace render;`.
const ONLY_IN_RENDER: &[&str] =
    &["destroy_texture", "draw_line", "draw_rect", "draw_text", "draw_texture", "get_font18", "get_text_size"];

struct Mistake {
    at: usize,
    certain: bool,
    in_instance: bool,
    local: Option<LocalCheck>,
    rule: &'static str,
    message: String,
    unknown: Option<String>,
    name_group: Option<(Symbol, usize)>,
    allowable: Vec<String>,
}

impl Mistake {
    fn new(typer: &Typer, report: &Report) -> Mistake {
        let rule = render::rule_of(&report.problem);
        let unknown = match report.problem {
            Problem::Other { parts, .. } if rule == "undeclared" => match parts.names {
                [name, Symbol::NONE] => Some(typer.program.tokens.names.text(name).to_string()),
                _ => None,
            },
            _ => None,
        };
        Mistake {
            at: report.at as usize,
            certain: !matches!(report.problem, Problem::Other { kind, .. } if rules::advisory(kind)),
            in_instance: report.in_instance,
            local: report.local.or_else(|| match &report.problem {
                Problem::Other { kind, .. } => (kind.rule == "constant").then_some(LocalCheck::Constant),
                Problem::Convert { how: typer::Init::Return, .. } => None,
                problem => quirks::compared_types(problem)[0].map(|_| LocalCheck::Expression),
            }),
            rule,
            message: render::message(typer, &report.problem),
            unknown,
            name_group: None,
            allowable: allowable(typer, report),
        }
    }
}

fn mistakes(tokens: Tokens, extent: Extent) -> (Vec<Mistake>, Typer) {
    let typer = analyze_tokens(tokens, extent);
    let mut mistakes = Vec::with_capacity(typer.reports.len());
    let mut names = HashMap::default();
    let mut count = 0;
    for report in &typer.reports {
        let mut mistake = Mistake::new(&typer, report);
        if let Some(name) = report.problem.undeclared_name() {
            let first = names.entry(name).or_insert(count);
            if count - *first > REPEATED {
                *first = count;
            }
            mistake.name_group = Some((name, *first));
        }
        if mistake.name_group.is_none_or(|(_, first)| first == count) {
            count += 1;
        }
        mistakes.push(mistake);
    }
    mistakes.extend(syntax_errors::first(&typer.program).map(|(at, message)| Mistake {
        at,
        certain: true,
        rule: "stmt",
        message,
        unknown: None,
        name_group: None,
        in_instance: false,
        local: None,
        allowable: Vec::new(),
    }));
    (mistakes, typer)
}

/// Without `main` the rest of the program can declare more: only what holds with any rest is certain.
fn mistakes_of_part(tokens: Tokens) -> (Vec<Mistake>, Typer) {
    let (mut out, _) = mistakes(tokens.clone(), Extent::Part);
    let known: HashSet<(usize, String)> = out.iter().map(|one| (one.at, one.message.clone())).collect();
    for one in &mut out {
        one.certain &= one.rule != "undeclared";
    }
    let (more, typer) = mistakes(tokens, Extent::Whole);
    let mut named = HashSet::default();
    let more = more.into_iter().filter(|one| {
        !known.contains(&(one.at, one.message.clone()))
            && one.unknown.as_ref().is_none_or(|name| named.insert(name.clone()))
    });
    out.extend(more.map(|one| Mistake { certain: false, ..one }));
    (out, typer)
}

type Job = Box<dyn FnOnce(&mut Typer) + Send>;

/// The one reading of a file, for the type check and for the older rules that ask what a name means.
/// Its thread keeps the types, which cannot move to another one, and answers until the file is done.
pub struct Analysis {
    mistakes: Vec<Mistake>,
    jobs: Sender<Job>,
}

impl Analysis {
    /// None for a file with brackets that do not match.
    pub fn wait(unit: &Unit) -> Result<Option<&Analysis>, &str> {
        TypeCheck::start(unit);
        let end = || {
            let running = unit.cached(Running::default);
            let thread = running.0.lock().map_err(|error| error.to_string())?.take();
            let Thread { handle, mistakes, jobs } = thread.ok_or("not started")?.map_err(|error| error.to_string())?;
            match mistakes.recv() {
                Ok(mistakes) => Ok(mistakes.map(|mistakes| Analysis { mistakes, jobs })),
                Err(_) => Err(handle.join().map_or_else(reason, |()| "unknown".to_string())),
            }
        };
        unit.cached(|| Ended(end())).0.as_ref().map(Option::as_ref).map_err(String::as_str)
    }

    pub fn ask<T: Send + 'static>(&self, read: impl FnOnce(&mut Typer) -> T + Send + 'static) -> Option<T> {
        let (send, answer) = channel();
        self.jobs.send(Box::new(move |typer| drop(send.send(read(typer))))).ok()?;
        answer.recv().ok()
    }
}

fn reason(payload: Box<dyn Any + Send>) -> String {
    match payload.downcast::<LintError>() {
        Ok(error) => error.to_string(),
        Err(payload) => payload
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| payload.downcast_ref::<&str>().map(ToString::to_string))
            .unwrap_or_else(|| "unknown".to_string()),
    }
}

struct Thread {
    handle: JoinHandle<()>,
    mistakes: Receiver<Option<Vec<Mistake>>>,
    jobs: Sender<Job>,
}

#[derive(Default)]
struct Running(Mutex<Option<std::io::Result<Thread>>>);

struct Ended(Result<Option<Analysis>, String>);

/// Runs beside the older rules, on a thread of its own: a panic in here ends only this check.
pub struct TypeCheck;

/// The names that `--allow` may permit in this report.
fn allowable(typer: &Typer, report: &Report) -> Vec<String> {
    let Problem::Other { kind, parts } = &report.problem else { return Vec::new() };
    let names = if *kind == &rules::MISSING_ENUMERATOR {
        &parts.names[1..]
    } else if report.local == Some(LocalCheck::Lookup) {
        &parts.names[..1]
    } else if kind.rule == "undeclared" {
        &parts.names[..]
    } else if *kind == &rules::MISSING_PARAMETER_TYPE || rules::allows_redeclaration(kind) {
        &parts.names[..1]
    } else if *kind == &typer::NO_OPERAND_TYPE && parts.names[1] != Symbol::NONE {
        &parts.names[1..]
    } else {
        return Vec::new();
    };
    names.iter().map(|&name| typer.program.tokens.names.text(name).to_string()).collect()
}

impl TypeCheck {
    pub fn start(unit: &Unit) -> TypeCheck {
        TypeCheck::run(unit, || {
            let (tokens, whole) = (Tokens::of_unit(unit), has_entry_point(unit));
            move || {
                tokens.is_balanced().then(|| {
                    if whole {
                        mistakes(tokens, Extent::Whole)
                    } else {
                        mistakes_of_part(tokens)
                    }
                })
            }
        })
    }

    fn run<T: FnOnce() -> Option<(Vec<Mistake>, Typer)> + Send + 'static>(
        unit: &Unit,
        work: impl FnOnce() -> T,
    ) -> TypeCheck {
        unit.cached(|| {
            let ((send, mistakes), (jobs, asked), work) = (channel(), channel::<Job>(), work());
            let run = move || {
                let (found, typer) = work().unzip();
                if send.send(found).is_ok() {
                    typer.into_iter().for_each(|mut typer| asked.iter().for_each(|job| job(&mut typer)));
                }
            };
            let handle = Builder::new().stack_size(STACK).spawn(run);
            Running(Mutex::new(Some(handle.map(|handle| Thread { handle, mistakes, jobs }))))
        });
        TypeCheck
    }

    #[cfg(test)]
    pub fn broken(unit: &Unit) -> TypeCheck {
        TypeCheck::run(unit, || || panic!("index {}", 3))
    }

    pub fn finish(self, unit: &Unit, state: &State) -> Result<Vec<Finding>, String> {
        let mut findings = self.finish_with(unit, state, |_| true)?;
        let default = |f: &Finding| matches!(f.local, Some(LocalCheck::DefaultArgument { .. }));
        findings.dedup_by(|a, b| {
            !default(a) && !default(b) && (&a.file, a.line, a.rule, &a.message) == (&b.file, b.line, b.rule, &b.message)
        });
        Ok(findings)
    }

    pub(crate) fn finish_with(
        self,
        unit: &Unit,
        state: &State,
        keep: impl Fn(&Finding) -> bool,
    ) -> Result<Vec<Finding>, String> {
        let Some(analysis) = Analysis::wait(unit)? else { return Ok(Vec::new()) };
        let mut named = HashSet::default();
        let mut findings: Vec<Finding> = analysis
            .mistakes
            .iter()
            .filter(|one| !one.allowable.iter().any(|name| state.allowed.contains(name)))
            .filter(|one| {
                !matches!(one.local, Some(LocalCheck::DefinitionLookup { .. }))
                    || !one.allowable.iter().any(|name| state.macros.contains(name))
            })
            .filter(|one| {
                one.unknown.as_deref().is_none_or(|name| ONLY_IN_RENDER.contains(&name) || !state.api.contains(name))
            })
            .filter_map(|one| {
                let (file, line) = unit.at(unit.line_of(one.at));
                let (unknown_value, advisory) = (one.unknown.clone(), !one.certain);
                let finding = Finding {
                    unknown_value,
                    advisory,
                    in_instance: one.in_instance,
                    local: one.local,
                    ..Finding::new(one.rule, &**file, line, one.message.clone())
                }
                .with_offsets(vec![one.at]);
                (keep(&finding) && one.name_group.is_none_or(|group| named.insert(group))).then_some(finding)
            })
            .collect();
        findings.sort_by(|a, b| (&a.file, a.line, a.rule, &a.message).cmp(&(&b.file, b.line, b.rule, &b.message)));
        Ok(findings)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn certain(text: &str) -> Vec<String> {
        let Ok(unit) = Unit::new(text, "f.em") else { return vec!["unreadable".to_string()] };
        let (mistakes, _) = mistakes_of_part(Tokens::of_unit(&unit));
        mistakes.into_iter().filter(|one| one.certain).map(|one| one.message).collect()
    }

    #[test]
    fn an_including_file_can_add_overloads() {
        for text in [
            "void helper(int32 a) { } void f() { helper(1, 2); helper(); helper(\"x\"); }",
            "namespace n { void g(int32 a) { } } void f() { n::g(1, 2); }",
            "namespace n { void g(int32 a) { } void f() { g(\"x\"); } }",
            "int64 g(int64 a) { return a; } void f() { std::string s = g(true); }",
            "template<typename T> void g(T a) { a.nope(); } void f() { g(1); }",
            "struct A { int32 v = 0; A operator+(int32 a) { return *this; } }; void f(A a) { A c = a + a; }",
            "struct A { }; bool operator==(const A& a, const A& b) { return true; } void f(A a) { bool b = a == 1; }",
            "void f(vec2 a) { vec2 b = a - \"x\"; }",
            "void f() { auto (a, b) = min(1, 2); }",
            "std::string f(std::pair<int64, int64> p) { return std::format(\"{}\", p); }",
            "std::string f(std::optional<int64> o) { return std::format(\"{}\", o); }",
            "int32 f(int32 a = 1, int32 b) { return a + b; }",
            "enum { N = 0 ERROR_LIST(ONE) }; static_assert(N == 4);",
            "template<typename T = int32, int32 N> struct S { T a[N]; };",
            "struct D : B { void m() { this.go(); } };",
            "struct B { int32 size() { return 1; } }; struct D : A, B { }; void f(D& d) { int32 k = d.size; }",
        ] {
            assert_eq!(certain(text), [""; 0], "{text}");
        }
    }

    #[test]
    fn no_including_file_can_change_these() {
        for text in [
            "void f() { std::string s = 1; }",
            "enum { N = 3 }; static_assert(N == 4);",
            "void f() { LOG(1); } static_assert(1 == 2);",
            "void f() { int32 a = 1; a.x = 2; }",
            "void f() { const int32 a = 1; a = 2; }",
            "void f() { auto l = [](int32 a) { }; int32 k = 0; k = \"a\"; }",
            "void f() { std::vector<int32> v; v.push_back(1, 2, 3); }",
            "struct A { void m(int32 a) { } }; void f(A a) { a.m(1, 2); }",
            "struct A { int32 v = 0; }; void f(A a) { a.nope = 1; }",
        ] {
            assert_eq!(certain(text).len(), 1, "{text}");
        }
    }
}

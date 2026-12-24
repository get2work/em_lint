use std::collections::BTreeMap;

use super::ahead::{Ahead, Jobs};
use super::json::Json;
#[cfg(feature = "model")]
use super::part::trust_the_including_file;
#[cfg(feature = "model")]
use super::places::is_proven;
#[cfg(feature = "model")]
use super::plain::{add_plain_findings, plain_findings, words_of};
use super::rules::{auto_advisory, ADVISORY_RULES, DEEP_RULES, DIRECT_RULES, TYPE_CHECKED_RULES, TYPE_RULES};
use crate::api::{prepare_api_rules, rule_api_arity, user_receiver_findings};
#[cfg(feature = "model")]
use crate::base::{has_entry_point, opinion::lacks_a_name};
use crate::base::{unchecked_lines, Finding, HashMap, HashSet, State, StripError, Unit, IDENT, RULES, UNCHECKED_RULES};
use crate::decl::rule_redeclared;
use crate::deep_sem::{deep_analyze, drop_repeated, DeepInput};
use crate::flow::{rule_arity, rule_return, rule_scope};
use crate::members::{
    rule_call_type, rule_delegate_ref, rule_intrinsics, rule_member, rule_tuple_param, rule_type_literal,
    rule_type_order,
};
#[cfg(feature = "model")]
use crate::model::TypeCheck;
use crate::names::{rule_const_order, rule_order, rule_undeclared};
use crate::pp::{rule_cycle, rule_pragma};
use crate::syntax::{rule_balance, rule_separator, rule_stmt, rule_switch, unsupported_prefixes};

fn run_rule(name: &str, unit: &Unit, state: &State) -> Result<Vec<Finding>, StripError> {
    Ok(match name {
        "pragma" => rule_pragma(unit, state),
        "cycle" => rule_cycle(unit, state),
        "balance" => rule_balance(unit, state),
        "separator" => rule_separator(unit, state),
        "undeclared" => rule_undeclared(unit, state)?,
        "order" => rule_order(unit, state),
        "const-order" => rule_const_order(unit, state),
        "redeclared" => rule_redeclared(unit, state),
        "stmt" => rule_stmt(unit, state),
        "switch" => rule_switch(unit, state),
        "arity" => rule_arity(unit, state),
        "member" => rule_member(unit, state),
        "type-literal" => rule_type_literal(unit, state),
        "type-order" => rule_type_order(unit, state),
        "delegate-ref" => rule_delegate_ref(unit, state),
        "tuple-param" => rule_tuple_param(unit, state),
        "scope" => rule_scope(unit, state),
        "return" => rule_return(unit, state),
        "call-type" => rule_call_type(unit, state),
        "intrinsics" => rule_intrinsics(unit, state),
        "api-arity" => rule_api_arity(unit, state),
        _ => Vec::new(),
    })
}

const DEEP: &str = "deep";
#[cfg(feature = "model")]
const PLAIN: &str = "plain";
const SMALL: usize = 2000;
const COUNT_RULES: &[&str] = &["api-arity", "arity", "call-type"];
const SLOW_RULES: &[&str] = &["member", "call-type", "api-arity", "scope", "intrinsics", "redeclared"];

pub fn run_ahead(unit: &Unit, state: &mut State, rules: &[&'static str], ahead: &mut Ahead) {
    if unit.text.len() < SMALL {
        return;
    }
    prepare_api_rules(unit, state, rules);
    let state = &*state;
    let regular: Vec<&'static str> = rules.iter().copied().filter(|name| RULES.contains(name)).collect();
    let (slow, quick): (Vec<_>, Vec<_>) = regular.iter().partition(|name| SLOW_RULES.contains(name));
    let mut jobs = Jobs::default();
    if regular.contains(&"undeclared") {
        jobs.add("undeclared", move || run_rule("undeclared", unit, state));
    }
    if rules.iter().any(|name| DEEP_RULES.contains(name)) {
        jobs.add(DEEP, move || deep_findings(unit, state));
    }
    #[cfg(feature = "model")]
    if regular.iter().any(|name| super::plain::RULES.contains(name)) {
        jobs.add(PLAIN, move || plain_findings(unit, state));
    }
    for name in slow.into_iter().chain(quick).filter(|name| *name != "undeclared") {
        jobs.add(name, move || run_rule(name, unit, state));
    }
    ahead.run(jobs);
}

pub fn check(unit: &Unit, state: &mut State, rules: &[&str], ahead: &mut Ahead) -> Result<Vec<Finding>, StripError> {
    prepare_api_rules(unit, state, rules);
    let state = &*state;
    let mut out: Vec<Finding> = Vec::new();
    for name in rules {
        if let Some(found) = ahead.take(name, || run_rule(name, unit, state)) {
            out.extend(found?);
        }
    }
    let (arity, member) = (rules.contains(&"arity"), rules.contains(&"member"));
    if arity || member {
        let found = ahead.take("receiver", || user_receiver_findings(unit, state, arity, member));
        out.extend(found.unwrap_or_default());
    }
    if out.iter().any(|f| UNCHECKED_RULES.contains(f.rule)) {
        let unchecked = unchecked_lines(unit);
        out.retain(|f| !UNCHECKED_RULES.contains(f.rule) || !unchecked.contains(&f.file, f.line));
    }
    if rules.contains(&"stmt") && rules.contains(&"undeclared") {
        let prefixed = unsupported_prefixes(unit, state);
        out.retain(|f| {
            f.rule != "undeclared" || f.offsets.is_empty() || !f.offsets.iter().all(|at| prefixed.contains_key(at))
        });
    }
    out.sort_by(|a, b| (&a.file, a.line, a.rule, &a.message).cmp(&(&b.file, b.line, b.rule, &b.message)));
    Ok(out)
}

#[derive(Clone, Debug, Default)]
pub struct Analysis {
    pub inferred: usize,
    pub instantiated: usize,
    pub resolved: usize,
    pub unresolved: usize,
    pub reasons: Vec<&'static str>,
    pub limits: Vec<&'static str>,
    pub performed: bool,
}

pub const ANALYSIS_NOTICE: &str =
    "Unresolved cases are unknown; a clean result does not certify compilation or runtime success.";

impl Analysis {
    pub fn counts(&self) -> [(&'static str, usize); 4] {
        [
            ("inferred", self.inferred),
            ("instantiated", self.instantiated),
            ("resolved", self.resolved),
            ("unresolved", self.unresolved),
        ]
    }

    pub fn as_json(&self, mode: &'static str) -> Json<'_> {
        let mut out: Vec<(&str, Json)> = self.counts().map(|(key, count)| (key, Json::Int(count))).into();
        if self.performed {
            out.push(("reasons", Json::texts(&self.reasons)));
            if cfg!(feature = "model") {
                out.push(("limits", Json::texts(&self.limits)));
            }
        }
        out.push(("performed", Json::Bool(self.performed)));
        out.push(("notice", ANALYSIS_NOTICE.into()));
        out.push(("mode", mode.into()));
        Json::Object(out)
    }
}

pub fn deep_check(
    unit: &Unit,
    state: &mut State,
    rules: &[&str],
    ahead: &mut Ahead,
) -> Result<(Vec<Finding>, Analysis), StripError> {
    let regular: Vec<&str> = rules.iter().copied().filter(|name| RULES.contains(name)).collect();
    let mut findings = if regular.is_empty() { Vec::new() } else { check(unit, state, &regular, ahead)? };
    let mut analysis = Analysis::default();
    if rules.iter().any(|name| DEEP_RULES.contains(name)) {
        let (mut extra, report) = ahead.take(DEEP, || deep_findings(unit, state)).unwrap_or_default();
        drop_repeated(&mut extra, &findings);
        analysis = report;
        let inferred: HashSet<(&str, _, &str)> = extra
            .iter()
            .filter(|f| f.rule == "inference" && f.message.starts_with("undeclared identifier `"))
            .filter_map(|f| Some((f.file.as_str(), f.line, f.message.split('`').nth(1)?)))
            .collect();
        findings.retain(|f| {
            f.unknown_value
                .as_deref()
                .is_none_or(|name| name.is_empty() || !inferred.contains(&(f.file.as_str(), f.line, name)))
        });
        findings.extend(extra);
    }
    let mut unique = BTreeMap::new();
    for f in findings {
        if rules.contains(&f.rule) {
            unique.insert((f.file.clone(), f.line, f.rule, f.message.clone()), f);
        }
    }
    Ok((unique.into_values().collect(), analysis))
}

#[cfg(not(feature = "model"))]
pub struct TypeCheck;

#[cfg(not(feature = "model"))]
impl TypeCheck {
    fn start(_: &Unit) -> TypeCheck {
        TypeCheck
    }

    fn finish(self, _: &Unit, _: &State) -> Result<Vec<Finding>, String> {
        Ok(Vec::new())
    }
}

pub fn start_type_check(unit: &Unit, rules: &[&str]) -> Option<TypeCheck> {
    let wanted = rules.iter().any(|name| TYPE_RULES.contains(name) || TYPE_CHECKED_RULES.contains(name));
    (wanted && !TYPE_RULES.is_empty()).then(|| TypeCheck::start(unit))
}

#[derive(Default)]
pub struct Checked {
    pub guessed: Vec<Finding>,
    pub proven: Vec<Finding>,
}

impl Checked {
    pub fn new(
        unit: &Unit,
        state: &State,
        rules: &[&str],
        findings: Vec<Finding>,
        types: Option<TypeCheck>,
        ahead: &mut Ahead,
    ) -> Checked {
        #[cfg(feature = "model")]
        let has_types = types.is_some();
        let mut proven = types.map_or(Ok(Vec::new()), |types| types.finish(unit, state)).unwrap_or_else(|reason| {
            ahead.stopped("types", &reason);
            Vec::new()
        });
        #[cfg(feature = "model")]
        let is_confirmed = |f: &Finding| !has_types || is_confirmed(unit, f);
        #[cfg(feature = "model")]
        let mut findings = findings;
        #[cfg(feature = "model")]
        findings.retain(|f| is_confirmed(f) && is_proven(unit, f));
        #[cfg(feature = "model")]
        let broken = add_plain_findings(unit, rules, &mut findings, || {
            let mut found = ahead.take(PLAIN, || plain_findings(unit, state)).unwrap_or_default();
            found.retain(|(_, f)| is_confirmed(f) && is_proven(unit, f));
            found
        });
        proven.retain(|f| rules.contains(&f.rule));
        let is_allowed = |f: &Finding| f.message.split('`').nth(1).is_some_and(|name| state.allowed.contains(name));
        proven.retain(|f| f.rule != "redeclared" || !is_allowed(f));
        #[cfg(feature = "model")]
        proven.retain(|f| is_proven(unit, f) && !broken.explain(f));
        let mut checked = Checked { guessed: findings, proven };
        checked.keep_one_message();
        #[cfg(feature = "model")]
        if !has_entry_point(unit) {
            trust_the_including_file(unit, state, &mut checked.guessed, &mut checked.proven);
        }
        checked
    }

    fn keep_one_message(&mut self) {
        let mut certain: HashMap<(&str, usize), Vec<&str>> = HashMap::default();
        for f in self.guessed.iter().filter(|f| !f.advisory && !auto_advisory(f.rule)) {
            certain.entry((&f.file, f.line)).or_default().push(&f.message);
        }
        self.proven.retain(|new| {
            let told = certain.get(&(new.file.as_str(), new.line)).map_or(&[][..], Vec::as_slice);
            told.is_empty()
                || new.unknown_value.as_deref().is_some_and(|name| {
                    !told.iter().any(|message| IDENT.find_iter(message).any(|word| word.as_str() == name))
                })
        });
        let guessed = by_line(&self.guessed);
        self.proven.retain(|new| {
            let is_told = |old: &&Finding| {
                DEEP_RULES.contains(&old.rule)
                    || COUNT_RULES.contains(&old.rule) && new.rule == old.rule
                    || is_same_name(old, new)
            };
            !new.advisory || !on_line_of(&guessed, new).iter().any(is_told)
        });
        for new in &mut self.proven {
            let old = on_line_of(&guessed, new).iter().find(|old| is_same_name(old, new));
            if let Some((message, hint)) = old.map(|old| (old.message.clone(), old.hint.clone())) {
                new.message = message;
                new.hint = new.hint.take().or(hint);
            }
        }
        let proven = by_line(&self.proven);
        let is_told = |old: &Finding| {
            let tells = |new: &&Finding| !new.advisory && (DEEP_RULES.contains(&old.rule) || is_same_name(old, new));
            on_line_of(&proven, old).iter().any(tells)
        };
        let told: Vec<bool> = self.guessed.iter().map(is_told).collect();
        let mut told = told.into_iter();
        self.guessed.retain(|_| !told.next().unwrap_or(false));
    }
}

#[cfg(feature = "model")]
fn is_confirmed(unit: &Unit, finding: &Finding) -> bool {
    match finding.rule {
        "undeclared" if finding.message.ends_with("but never defined") => true,
        "undeclared" => finding.offsets.iter().all(|&at| lacks_a_name(unit, at)),
        _ => true,
    }
}

#[cfg(not(feature = "model"))]
fn words_of(_: &str) -> impl Iterator<Item = &str> {
    std::iter::empty()
}

type ByLine<'f> = HashMap<(&'f str, usize), Vec<&'f Finding>>;

fn by_line(findings: &[Finding]) -> ByLine<'_> {
    let mut out = ByLine::default();
    for one in findings {
        out.entry((&one.file, one.line)).or_default().push(one);
    }
    out
}

fn on_line_of<'m, 'f>(lines: &'m ByLine<'f>, finding: &'m Finding) -> &'m [&'f Finding] {
    lines.get(&(finding.file.as_str(), finding.line)).map_or(&[], Vec::as_slice)
}

fn is_same_name(old: &Finding, new: &Finding) -> bool {
    (old.rule, new.rule) == ("undeclared", "undeclared")
        && (old.message.starts_with("undefined ") || old.message.starts_with("unknown "))
        && words_of(&old.message).any(|word| match &new.unknown_value {
            Some(name) => name == word,
            None => words_of(&new.message).any(|other| other == word),
        })
}

fn deep_findings(unit: &Unit, state: &State) -> (Vec<Finding>, Analysis) {
    let input = DeepInput {
        api: &|name| state.api.contains(name),
        api_present: !state.api.is_empty(),
        known: &|name| state.known.contains(name),
        bundle_errors: !state.bundle_errors.is_empty(),
        existing: &[],
    };
    let (extra, report) = deep_analyze(unit, &input);
    let analysis = Analysis {
        inferred: report.inferred,
        instantiated: report.instantiated,
        resolved: report.resolved,
        unresolved: report.unresolved,
        reasons: report.reasons,
        limits: report.limits,
        performed: true,
    };
    (extra, analysis)
}

pub struct Record {
    pub severity: &'static str,
    pub confidence: &'static str,
    pub rule: &'static str,
    pub site: Option<(String, usize)>,
    pub message: String,
    pub hint: Option<String>,
}

pub fn diagnostics(
    checked: Checked,
    strict: bool,
    mut records: Option<&mut Vec<Record>>,
) -> (Vec<Finding>, Vec<String>) {
    let (mut blocking, mut warnings) = (Vec::new(), Vec::new());
    for finding in checked.guessed {
        let advisory = finding.advisory
            || if strict { ADVISORY_RULES.contains(&finding.rule) } else { auto_advisory(finding.rule) };
        if let Some(records) = records.as_deref_mut() {
            let (severity, confidence) = match advisory {
                true => ("warning", "low"),
                false if DIRECT_RULES.contains(&finding.rule) => ("error", "high"),
                false => ("error", "medium"),
            };
            records.push(Record {
                severity,
                confidence,
                rule: finding.rule,
                site: Some((finding.file.clone(), finding.line)),
                message: finding.message.clone(),
                hint: finding.hint.clone(),
            });
        }
        if advisory {
            warnings.push(finding.to_string());
        } else {
            blocking.push(finding);
        }
    }
    if let Some(records) = records {
        records.extend(checked.proven.iter().map(|finding| Record {
            severity: if finding.advisory { "warning" } else { "error" },
            confidence: if finding.advisory { "low" } else { "high" },
            rule: finding.rule,
            site: Some((finding.file.clone(), finding.line)),
            message: finding.message.clone(),
            hint: finding.hint.clone(),
        }));
    }
    let (possible, certain): (Vec<_>, Vec<_>) = checked.proven.into_iter().partition(|finding| finding.advisory);
    warnings.extend(possible.iter().map(ToString::to_string));
    if !certain.is_empty() {
        blocking.extend(certain);
        blocking.sort_by(|a, b| (&a.file, a.line, a.rule, &a.message).cmp(&(&b.file, b.line, b.rule, &b.message)));
    }
    (blocking, warnings)
}

#[cfg(all(test, feature = "model"))]
mod tests {
    use std::path::Path;

    use super::super::rules::cli_rules;
    use super::*;
    use crate::pp::{build, Source};

    fn checked(source: &str, rules: &[&str], is_broken: bool) -> (Vec<String>, Vec<String>) {
        let source = Source { entry: Some(Path::new("t.em")), text: Some(source), ..Source::default() };
        let (unit, mut state) = build(&source, false, &[]).expect("readable");
        let types = if is_broken { Some(TypeCheck::broken(&unit)) } else { start_type_check(&unit, rules) };
        let mut ahead = Ahead::default();
        let (findings, _) = deep_check(&unit, &mut state, rules, &mut ahead).expect("closed literals");
        let checked = Checked::new(&unit, &state, rules, findings, types, &mut ahead);
        let (blocking, mut warnings) = diagnostics(checked, false, None);
        warnings.append(&mut ahead.failures);
        (blocking.iter().map(ToString::to_string).collect(), warnings)
    }

    #[test]
    fn one_mistake_gives_one_message() {
        let all = cli_rules();
        for (source, blocking) in [
            (
                "void f() { int32 x = 1; x = \"a\"; }",
                &["t.em:1: convert: cannot convert a string literal to `int32`"][..],
            ),
            ("void main() { missing(); }", &["t.em:1: undeclared: undefined function 'missing'"]),
            (
                "struct S { }; void main() { S s; s.no(); int32 a = missing; }",
                &["t.em:1: member: no method `no()` on type `S`", "t.em:1: undeclared: undefined symbol 'missing'"],
            ),
            (
                "#line 9 \"a.em\"\nvoid f() { int32 x = 1;\nx = \"a\"; }",
                &["a.em:10: convert: cannot convert a string literal to `int32`"],
            ),
        ] {
            assert_eq!(checked(source, &all, false), (blocking.iter().map(ToString::to_string).collect(), Vec::new()));
        }
    }

    #[test]
    fn rules_choose_what_the_type_check_reports() {
        let source = "void f() { int32 x = 1; x = \"a\"; int32 y = missing; }";
        assert_eq!(checked(source, &["member"], false).0.len(), 0);
        assert_eq!(checked(source, &["convert"], false).0.len(), 1);
        assert!(start_type_check(&crate::base::Unit::new(source, "t.em").expect("readable"), &["pragma"]).is_none());
        assert_eq!(checked("void f() { int32 x = \"a\";", &["convert"], false).0.len(), 0);
    }

    #[test]
    fn a_part_of_a_program_proves_nothing_by_what_it_lacks() {
        for (source, wanted) in [
            ("void f() { missing(); }", (0, 1)),
            ("int32 f() { int32 a = other; return a + other; }", (0, 1)),
            ("void f(std::string a) { log(1, a, \"b\", 2); }", (0, 1)),
            ("void f() { cpu_active(1); }", (0, 1)),
            ("struct S { int32 a; }; void f(S s) { s + s; }", (0, 1)),
            ("int64 log(int64 a) { return a; } void f() { log(1); }", (0, 0)),
            ("int64 g(int64 a) { return a; } void f() { g(1, 2); }", (0, 1)),
            ("void f() { int32 x = 1; x = \"a\"; }", (1, 0)),
        ] {
            let (blocking, warnings) = checked(source, &cli_rules(), false);
            assert_eq!((blocking.len(), warnings.len()), wanted, "{source} {blocking:?} {warnings:?}");
        }
        let whole = "void f(std::string a) { log(1, a, \"b\", 2); } int64 main() { return 0; }";
        assert_eq!(checked(whole, &cli_rules(), false).0.len(), 1);
    }

    #[test]
    fn macros_of_the_including_file_may_be_any_text() {
        for (source, wanted) in [
            ("int32 f() { int32 s = 0; EACH(k, 3) s += k; return s; }", (0, 1)),
            ("struct S { FIELD(int32, a) = 2; };", (0, 1)),
            ("BEGIN_NS\nint32 made() { return 2; }\n}", (0, 1)),
            ("int32 f() { int32 s = 0 return s; }", (1, 0)),
            ("int32 f() { g(LIMIT); return 0; }\nint32 h() { return 1; }\nint32 k() { int32 s = 0 return s; }", (1, 1)),
            ("int32 f() { int32 s = 0; EACH(k, 3) s += k; return s; }\nint64 main() { return 0; }", (1, 0)),
        ] {
            let (blocking, warnings) = checked(source, &["stmt", "separator", "balance", "undeclared"], false);
            let is_told = (blocking.len().min(1), warnings.len().min(1));
            assert_eq!(is_told, wanted, "{source} {blocking:?} {warnings:?}");
        }
    }

    #[test]
    fn macros_of_the_including_file_may_declare_anything() {
        for (head, body, is_certain) in [
            ("struct S { int32 v; MEMBERS };", "void f(S s) { s.go(); }", false),
            ("struct S { GENERATED_BODY() int32 v; };", "void f(S s) { s.go(); }", false),
            ("struct S { int32 v; PROPERTY(int32, w); };", "void f(S s) { s.w = 1; }", false),
            ("struct S { int32 v; declare_rest(S) };", "void f(S s) { s.go(); }", false),
            ("struct S { MIXIN };\nstruct D : S { };", "void f(D d) { int32 k = d; }", false),
            ("struct S { private: int32 v; MEMBERS };", "void f(S s) { s.v = 1; }", false),
            ("struct S { MIXIN };\nstruct T { S s; };", "static_assert(sizeof(T) == 4);", false),
            ("enum E { e_a, MORE, e_b };", "static_assert(e_b == 2);", false),
            ("", "void f(int32 a) { ForEach(k, 3) { if (a > 1) break; } }", false),
            ("", "void f(int32 a) { repeat(3) if (a > 1) break; }", false),
            ("", "void f() { int32 x = 1; WITH(x) { x.go(); } }", false),
            ("struct S { int32 v; Thing t; Thing* make(); };", "void f(S s) { s.go(); }", true),
            ("enum E { e_a, e_b };", "static_assert(e_b == 2);", true),
            ("struct S { int32 v; } [[maybe_unused]] s;", "", true),
            ("", "void f(int32 a) { helper(a); break; }", true),
            ("", "void f() { helper(1) helper(2); }", true),
        ] {
            let part = format!("{head}\n{body}\n");
            let (blocking, warnings) = checked(&part, &cli_rules(), false);
            assert_eq!(!blocking.is_empty(), is_certain, "{part} {blocking:?} {warnings:?}");
        }
        let whole = "struct S { int32 v; MEMBERS };\nvoid f(S s) { s.go(); }\nint64 main() { return 0; }\n";
        assert!(!checked(whole, &cli_rules(), false).0.is_empty());
    }

    #[test]
    fn branches_the_including_file_chooses_only_warn() {
        let wrong = "int32 f() { int32 a = 1; a(2); return 0; }\n";
        let holder = "struct S { int32 v; };\n";
        let user = "int32 g(S s) { return s.big; }\n";
        let limited = "int32 f() { int32 a = 1; a(LIMIT); return 0; }\n";
        for (source, wanted) in [
            (wrong.to_string(), (1, 0)),
            (format!("#ifndef WIDE\n{wrong}#endif\n"), (0, 1)),
            (format!("#ifdef WIDE\n#else\n{wrong}#endif\n"), (0, 1)),
            (format!("#ifndef WIDE\n#endif\n{wrong}"), (1, 0)),
            (format!("#ifndef PART_EM\n#define PART_EM\n{wrong}#endif\n"), (1, 0)),
            (format!("#define WIDE 0\n#if !WIDE\n{wrong}#endif\n"), (1, 0)),
            (format!("{holder}{user}"), (1, 0)),
            (format!("#ifndef WIDE\n{holder}#endif\n{user}"), (0, 1)),
            (format!("#ifndef WIDE\n{wrong}#endif\nint64 main() {{ return 0; }}\n"), (1, 0)),
            (format!("#ifndef LIMIT\n#define LIMIT 2\n#endif\n{limited}"), (0, 1)),
            (
                format!(
                    "#ifndef LIMIT\n#define LIMIT 2\n#endif\n#define TWICE LIMIT\n{}",
                    limited.replace("(LIMIT", "(TWICE")
                ),
                (0, 1),
            ),
            (format!("#define LIMIT 2\n{limited}"), (1, 0)),
        ] {
            let (blocking, warnings) = checked(&source, &["operand", "member"], false);
            assert_eq!((blocking.len(), warnings.len()), wanted, "{source} {blocking:?} {warnings:?}");
        }
    }

    #[test]
    fn a_broken_statement_gets_one_message() {
        for (body, wanted) in [
            ("one(1 2);", "separator: expected `,` or `)` before `2`"),
            ("for (int32 i = 0; i < 3) { }", "stmt: expected ; got ) - a `for` head needs two `;`"),
            ("break;", "stmt: `break` outside of a loop or switch"),
            ("std::vector<int32, int32> v;", "separator: template `std::vector` takes 1 template argument(s), got 2"),
        ] {
            let source = format!("int32 one(int32 a) {{ return a; }}\nint64 main() {{\n{body}\nreturn 0; }}");
            assert_eq!(checked(&source, &cli_rules(), false).0, [format!("t.em:3: {wanted}")]);
        }
        let source = "void f(int32 a, int32 a) { }\nint64 main() { return 0; }";
        assert_eq!(checked(source, &cli_rules(), false).0, ["t.em:1: redeclared: duplicate parameter name `a`"]);
    }

    #[test]
    #[cfg(feature = "forms")]
    fn checks_without_types_reach_a_normal_run() {
        for (body, wanted) in [
            ("nope_t x;", "undeclared: unknown type `nope_t`"),
            ("std::mutex m;", "undeclared: unknown name `std::mutex`"),
            ("foo::bar();", "undeclared: unknown namespace or type `foo`"),
            ("int64 export = 1;", "stmt: "),
            ("std::string s = \"a\\qb\";", "literal: "),
        ] {
            let whole = format!("int64 main() {{\n{body}\nreturn 0; }}");
            let (blocking, warnings) = checked(&whole, &cli_rules(), false);
            let expected = format!("t.em:2: {wanted}");
            assert!(blocking.len() == 1 && blocking[0].starts_with(&expected), "{body} {blocking:?}");
            assert!(warnings.is_empty(), "{body} {warnings:?}");
            if wanted.starts_with("undeclared") {
                let part = whole.replace("main", "part");
                assert_eq!(checked(&part, &cli_rules(), false).0.len(), 0, "{body}");
            }
        }
    }

    #[test]
    fn unchecked_places_stay_silent() {
        for (body, count) in [
            ("v[nope] = 1; v[nope()] = 1; v[a[nope]] = 1; w[nope][0] = 1; p[nope] = 1; foo::x[0] = 1;", 0),
            ("a[nope] = 1;", 1),
            ("v[nope] += 1;", 1),
            ("int32 n = v[nope];", 1),
            ("v[0] = nope;", 1),
            ("nope[0] = 1;", 1),
        ] {
            let source = format!(
                "void h(int32 b = one(1, 2), int32 c = foo::x, int32 d = [](int32 q) {{ return nope; }}(1)) {{ }}\n\
                 void main() {{ std::vector<int32> v; std::vector<std::vector<int32>> w; int32 a[2]; int32* p = a;\n\
                 {body} }}"
            );
            let (blocking, _) = checked(&source, &["convert", "undeclared", "operand"], false);
            assert_eq!(blocking.len(), count, "{body} {blocking:?}");
        }
        for (end, is_silent) in [("noexcept(s.step)", true), ("noexcept(s\n.step)", true), ("s\n.step", false)] {
            let source = format!("struct S {{ int32 v; }};\nint64 main() {{ S s; if ({end}) {{ }} return 0; }}");
            assert_eq!(checked(&source, &["member"], false).0.is_empty(), is_silent, "{source}");
        }
    }

    #[test]
    fn fields_take_more_than_variables() {
        for (body, count) in [
            ("struct M { int32 k = K::a; bool b = nullptr; M() : k(K::a) { } }; struct N { bool b; N() : b(K::a) { } };", 0),
            ("struct M { std::string s; M() : s(A{1}) { } }; void f() { K k{e_a}; clamp(text, text, text); }", 0),
            ("struct M { int32 k; M() : k{K::a} { } };", 1),
            ("struct M { std::string s; M() : s{A{1}} { } };", 1),
            ("struct M { int32 k; M() : k(\"a\") { } };", 1),
            ("struct M { std::string s; M() : s(1) { } };", 1),
            ("void f() { int32 k = K::a; }", 1),
            ("void f() { K k(e_a); }", 1),
        ] {
            let source = format!(
                "enum class K {{ a, b }}; enum E {{ e_a }}; struct A {{ int32 x; }}; std::string text;\n{body}\n\
                 int64 main() {{ return 0; }}"
            );
            let (blocking, _) = checked(&source, &["convert", "call-type", "constant"], false);
            assert_eq!(blocking.len(), count, "{body} {blocking:?}");
        }
    }

    #[test]
    fn a_broken_type_check_loses_nothing_else() {
        let source = "void f(int32 a) { f(); } int64 main() { return 0; }";
        let (blocking, warnings) = checked(source, &cli_rules(), true);
        assert_eq!(blocking.len(), 1);
        assert_eq!(warnings, ["the check `types` stopped (index 3); the other checks are complete"]);
    }
}

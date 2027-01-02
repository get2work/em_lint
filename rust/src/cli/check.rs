use std::collections::BTreeMap;

use super::ahead::{Ahead, Jobs};
use super::json::Json;
#[cfg(feature = "model")]
use super::part::trust_the_including_file;
#[cfg(feature = "model")]
use super::places::{activation_only, is_proven};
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

    fn finish_with(self, _: &Unit, _: &State, _: impl Fn(&Finding) -> bool) -> Result<Vec<Finding>, String> {
        Ok(Vec::new())
    }
}

pub fn start_type_check(unit: &Unit, rules: &[&str]) -> Option<TypeCheck> {
    let wanted = rules.iter().any(|name| TYPE_RULES.contains(name) || TYPE_CHECKED_RULES.contains(name));
    (wanted && !TYPE_RULES.is_empty()).then(|| TypeCheck::start(unit))
}

/// The parser of the model stops where another rule has already found the same mistake.
#[cfg(feature = "model")]
fn tells_syntax(old: &Finding, new: &Finding) -> bool {
    let is_of_parser = new.message.starts_with("expected ");
    is_of_parser && matches!(old.rule, "stmt" | "separator" | "balance") && !old.advisory && old.file == new.file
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
        #[cfg(feature = "model")]
        let is_confirmed = |f: &Finding| !has_types || is_confirmed(unit, f);
        #[cfg(feature = "model")]
        let mut findings = findings;
        #[cfg(feature = "model")]
        findings.retain_mut(|f| {
            // Deep offsets distinguish reports, not proof of activation.
            let sites = DEEP_RULES.contains(&f.rule).then(|| std::mem::take(&mut f.offsets));
            let keep = is_confirmed(f) && is_proven(unit, f);
            if let Some(sites) = sites.filter(|_| has_entry_point(unit)) {
                f.offsets = sites;
            }
            keep
        });
        #[cfg(feature = "model")]
        let broken = add_plain_findings(unit, rules, &mut findings, || {
            let mut found = ahead.take(PLAIN, || plain_findings(unit, state)).unwrap_or_default();
            let mut separate = Vec::new();
            found.retain(|&(kind, ref f)| {
                if !is_confirmed(f) {
                    return false;
                }
                if is_proven(unit, f) {
                    return true;
                }
                let mut groups = crate::names::field_type_groups(unit, f);
                groups.retain(|one| is_proven(unit, one));
                groups.dedup_by_key(|one| one.line);
                separate.extend(groups.into_iter().map(|one| (kind, one)));
                false
            });
            found.extend(separate);
            found
        });
        let keep = |f: &Finding| rules.contains(&f.rule);
        #[cfg(feature = "model")]
        let keep = |f: &Finding| keep(f) && is_proven(unit, f) && !broken.explain(f);
        let proven =
            types.map_or(Ok(Vec::new()), |types| types.finish_with(unit, state, keep)).unwrap_or_else(|reason| {
                ahead.stopped("types", &reason);
                Vec::new()
            });
        let mut checked = Checked { guessed: findings, proven };
        #[cfg(feature = "model")]
        {
            let proven = &mut checked.proven;
            let mut defaults = HashSet::default();
            proven.retain(|f| match f.local {
                Some(crate::base::LocalCheck::DefaultArgument { at, .. }) => defaults.insert(at),
                _ => true,
            });
            proven.retain(|new| {
                new.rule != "stmt"
                    || !checked.guessed.iter().any(|old| tells_syntax(old, new) && !activation_only(unit, old))
            });
        }
        checked.keep_one_message(unit);
        #[cfg(feature = "model")]
        if !has_entry_point(unit) {
            trust_the_including_file(unit, state, &mut checked.guessed, &mut checked.proven);
        }
        checked
    }

    fn keep_one_message(&mut self, unit: &Unit) {
        let mut certain: HashMap<(&str, usize), HashSet<&str>> = HashMap::default();
        let mut intrinsic = HashMap::default();
        #[cfg(feature = "model")]
        let mut other_names = HashMap::<_, Statements>::default();
        #[cfg(feature = "model")]
        let separate =
            self.proven.iter().any(|f| f.local == Some(crate::base::LocalCheck::ClassUse) || f.rule == "call-type");
        let statement = |&at: &usize| crate::base::statement_start(&unit.text, at);
        for f in self.guessed.iter().filter(|f| !f.advisory && !auto_advisory(f.rule)) {
            if f.rule == "intrinsics" && !f.offsets.is_empty() {
                let sites: HashSet<_> = f.offsets.iter().map(statement).collect();
                intrinsic.insert((f.file.as_str(), f.line), sites);
                continue;
            }
            #[cfg(feature = "model")]
            if !self.proven.is_empty() && activation_only(unit, f) {
                continue;
            }
            #[cfg(feature = "model")]
            if separate {
                let sites = other_names.entry((f.file.as_str(), f.line)).or_default();
                if f.rule == "undeclared" {
                    sites.record(unit, f, false);
                } else {
                    sites.uncertain = true;
                }
            }
            let words = IDENT.find_iter(&f.message).map(|word| word.as_str());
            certain.entry((&f.file, f.line)).or_default().extend(words);
        }
        self.proven.retain(|new| {
            let key = (new.file.as_str(), new.line);
            if let Some(told) = certain.get(&key) {
                #[cfg(feature = "model")]
                if new.local == Some(crate::base::LocalCheck::ClassUse)
                    && other_names.get(&key).is_some_and(|s| s.independent(unit, new))
                {
                    return true;
                }
                #[cfg(feature = "model")]
                if new.rule == "call-type" && other_names.get(&key).is_some_and(|s| s.separate_conversion(unit, new)) {
                    return true;
                }
                #[cfg(feature = "model")]
                if matches!(
                    new.local,
                    Some(crate::base::LocalCheck::Syntax { .. } | crate::base::LocalCheck::CommonResult { .. })
                ) && activation_only(unit, new)
                {
                    return true;
                }
                return new.unknown_value.as_deref().is_some_and(|name| !told.contains(name));
            }
            true
        });
        #[cfg(feature = "model")]
        {
            let deep = self.guessed.iter().any(|f| DEEP_RULES.contains(&f.rule) && !f.offsets.is_empty());
            self.proven.dedup_by(|next, first| {
                let same = (&next.file, next.line, next.rule, &next.message)
                    == (&first.file, first.line, first.rule, &first.message);
                if same && deep && !next.advisory {
                    first.offsets.append(&mut next.offsets);
                }
                same
            });
        }
        if !intrinsic.is_empty() {
            self.proven.retain(|new| {
                let key = (new.file.as_str(), new.line);
                new.unknown_value.is_some()
                    || certain.contains_key(&key)
                    || intrinsic
                        .get(&key)
                        .is_none_or(|sites| new.offsets.first().is_some_and(|at| !sites.contains(&statement(at))))
            });
        }
        let mut guessed = ByLine::default();
        for old in &self.guessed {
            let line = guessed.entry((&old.file, old.line)).or_default();
            line.rules.insert(old.rule);
            for word in unknown_names(old) {
                line.names.entry(word).or_insert_with(|| (line.count, old));
            }
            line.count += 1;
        }
        let same_name = |new: &Finding| {
            let line = guessed.get(&(new.file.as_str(), new.line)).filter(|_| new.rule == "undeclared")?;
            let first = asked_names(new).into_iter().filter_map(|name| line.names.get(name));
            first.min_by_key(|(k, _)| *k).map(|(_, old)| *old)
        };
        self.proven.retain(|new| {
            let is_told =
                |line: &OnLine| line.has_deep() || COUNT_RULES.contains(&new.rule) && line.rules.contains(new.rule);
            !new.advisory
                || !guessed.get(&(new.file.as_str(), new.line)).is_some_and(is_told) && same_name(new).is_none()
        });
        for new in &mut self.proven {
            if let Some((message, hint)) = same_name(new).map(|old| (old.message.clone(), old.hint.clone())) {
                new.message = message;
                new.hint = new.hint.take().or(hint);
            }
        }
        let mut proven: HashMap<(&str, usize), HashSet<&str>> = HashMap::default();
        for new in self.proven.iter().filter(|new| !new.advisory) {
            let key = (new.file.as_str(), new.line);
            #[cfg(feature = "model")]
            if guessed.contains_key(&key) && activation_only(unit, new) {
                continue;
            }
            let names = proven.entry(key).or_default();
            if new.rule == "undeclared" {
                names.extend(asked_names(new));
            }
            #[cfg(feature = "model")]
            if let Some(line) = guessed.get_mut(&key).filter(|line| line.has_deep()) {
                line.proven.record(unit, new, true);
            }
        }
        let is_told = |old: &Finding| {
            let key = (old.file.as_str(), old.line);
            proven.get(&key).is_some_and(|names| {
                #[cfg(feature = "model")]
                if DEEP_RULES.contains(&old.rule) && guessed[&key].proven.independent(unit, old) {
                    return false;
                }
                DEEP_RULES.contains(&old.rule) || unknown_names(old).any(|word| names.contains(word))
            })
        };
        let told: Vec<bool> = self.guessed.iter().map(is_told).collect();
        let mut told = told.into_iter();
        self.guessed.retain(|_| !told.next().unwrap_or(false));
    }
}

#[cfg(feature = "model")]
#[derive(Default)]
struct Statements {
    body: Option<usize>,
    heads: HashSet<usize>,
    uncertain: bool,
}

#[cfg(feature = "model")]
impl Statements {
    fn statement(unit: &Unit, at: usize, outer: bool) -> Option<(Option<usize>, usize)> {
        use crate::base::tokens::{Block, TokenIndex};
        use crate::model::words::{Op, Symbol};

        let tokens = TokenIndex::of(unit);
        let mut i = tokens.count_before(at);
        if tokens.at(i) != at {
            return None;
        }
        for _ in 0..16 {
            let parent = tokens.parent(i);
            if outer && parent.is_none_or(|up| tokens.block(up) == Some(Block::Namespace)) {
                let head = tokens.head(i);
                return (tokens.parent(head) == parent).then_some((None, head));
            }
            let parent = parent?;
            tokens.partner(parent)?;
            if tokens.is(parent, Op::OpenParen) || tokens.block(parent) == Some(Block::Init) {
                i = parent;
                continue;
            }
            let head = tokens.head(i);
            if tokens.block(parent) != Some(Block::Function) || tokens.parent(head) != Some(parent) {
                return None;
            }
            let before = head.checked_sub(1)?;
            let after_block = tokens.is(before, Op::CloseBrace)
                && tokens.partner(before).is_some_and(|open| {
                    let start = tokens.head(open);
                    match tokens.block(open) {
                        Some(Block::Block) => start == open,
                        Some(Block::Control) => {
                            tokens.is_word(start, Symbol::FOR)
                                || start + 1 == open && tokens.is_word(start, Symbol::DEFER)
                        }
                        _ => false,
                    }
                });
            return (before == parent || tokens.is(before, Op::Semicolon) || after_block)
                .then_some((Some(parent), head));
        }
        None
    }

    fn sort_site(unit: &Unit, at: usize) -> Option<usize> {
        struct Sites(HashMap<u32, u32>);
        let Sites(sites) = unit.cached(|| {
            let model = crate::model::Analysis::wait(unit).ok().flatten();
            Sites(model.and_then(|m| m.ask(|typer| typer.sort_sites.clone())).unwrap_or_default())
        });
        Some(*sites.get(&u32::try_from(at).ok()?)? as usize)
    }

    fn direct_update(unit: &Unit, at: usize) -> bool {
        struct Updates(HashSet<u32>);
        let Updates(sites) = unit.cached(|| {
            let model = crate::model::Analysis::wait(unit).ok().flatten();
            Updates(model.and_then(|m| m.ask(|typer| typer.direct_updates.clone())).unwrap_or_default())
        });
        u32::try_from(at).is_ok_and(|at| sites.contains(&at))
    }

    fn record(&mut self, unit: &Unit, finding: &Finding, proven: bool) {
        struct Sites(HashMap<(u32, &'static str), u32>);
        let sites = proven.then(|| {
            unit.cached(|| {
                let model = crate::model::Analysis::wait(unit).ok().flatten();
                Sites(model.and_then(|m| m.ask(|typer| typer.statement_sites.clone())).unwrap_or_default())
            })
        });
        let lookup = finding.local == Some(crate::base::LocalCheck::Lookup);
        self.uncertain |= finding.offsets.is_empty();
        for &at in &finding.offsets {
            let marked = sites.and_then(|s| s.0.get(&(u32::try_from(at).ok()?, finding.rule)));
            let site = match marked {
                Some(&site) => site as usize,
                None if finding.rule == "call-type" => Self::sort_site(unit, at).unwrap_or(at),
                None => at,
            };
            let outer = lookup || marked.is_some();
            let Some((body, head)) = Self::statement(unit, site, outer) else {
                self.uncertain = true;
                return;
            };
            let update = finding.rule == "operand" && Self::direct_update(unit, at);
            if let Some(parent) = body.filter(|_| !outer && !update) {
                self.uncertain |= *self.body.get_or_insert(parent) != parent;
            }
            self.heads.insert(head);
        }
    }

    fn separate_conversion(&self, unit: &Unit, finding: &Finding) -> bool {
        struct Calls(HashSet<u32>);
        if self.uncertain || finding.offsets.is_empty() {
            return false;
        }
        let Calls(sites) = unit.cached(|| {
            let model = crate::model::Analysis::wait(unit).ok().flatten();
            Calls(model.and_then(|m| m.ask(|typer| typer.conversion_sites.clone())).unwrap_or_default())
        });
        finding.offsets.iter().all(|&at| {
            u32::try_from(at).is_ok_and(|k| sites.contains(&k))
                && Self::statement(unit, at, false).is_some_and(|(_, head)| !self.heads.contains(&head))
        })
    }

    fn independent(&self, unit: &Unit, finding: &Finding) -> bool {
        !self.uncertain
            && finding.offsets.iter().any(|&at| {
                Self::statement(unit, at, self.body.is_none()).is_some_and(|(body, head)| {
                    (self.body.is_none() || self.body == body) && !self.heads.contains(&head)
                })
            })
    }
}

#[cfg(feature = "model")]
fn is_confirmed(unit: &Unit, finding: &Finding) -> bool {
    match finding.rule {
        "undeclared" if finding.message.ends_with("but never defined") => true,
        "undeclared" if finding.message.contains(" is an alias inside ") => true,
        // The names of `std` are all listed; the model doubts them behind any `using namespace`.
        "undeclared" if finding.message.contains(" `std::") => true,
        "undeclared" => finding.offsets.iter().all(|&at| lacks_a_name(unit, at)),
        _ => true,
    }
}

#[cfg(not(feature = "model"))]
fn words_of(_: &str) -> impl Iterator<Item = &str> {
    std::iter::empty()
}

#[derive(Default)]
struct OnLine<'f> {
    #[cfg(feature = "model")]
    proven: Statements,
    count: usize,
    rules: HashSet<&'static str>,
    names: HashMap<&'f str, (usize, &'f Finding)>,
}

impl OnLine<'_> {
    fn has_deep(&self) -> bool {
        DEEP_RULES.iter().any(|rule| self.rules.contains(rule))
    }
}

type ByLine<'f> = HashMap<(&'f str, usize), OnLine<'f>>;

fn unknown_names(old: &Finding) -> impl Iterator<Item = &str> {
    let is_unknown =
        old.rule == "undeclared" && (old.message.starts_with("undefined ") || old.message.starts_with("unknown "));
    words_of(&old.message).filter(move |_| is_unknown)
}

fn asked_names(new: &Finding) -> Vec<&str> {
    match &new.unknown_value {
        Some(name) => vec![name],
        None => words_of(&new.message).collect(),
    }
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
            ("constexpr int64 K = min(2, 3); int64 t[max(2, 3)]; void f() { static_assert(abs(-1) == 1); }", (0, 3)),
            ("struct Q { std::string s() { return std::format(\"{}\", n_); } int32 n_ = 0; };", (0, 1)),
            ("namespace a { int64 n_ = 1; } using namespace a; void f() { auto s = std::format(\"{}\", n_); }", (0, 1)),
            ("template<typename T> struct R { T a; int64 u; }; int64 f(const R& r) { return r.u; }", (0, 1)),
            ("struct H { delegate int64 cb(int64 a); std::vector<cb> v; };", (0, 1)),
            ("struct R { int64 left = 0; int64 b = 0; int64& f(bool c) { return c ? left : b; } };", (0, 1)),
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
            ("int64 t[] = { row(1) row(2) };", (0, 1)),
            ("struct P { int64 a; }; P t[] = { P{1} last };", (0, 1)),
            ("struct P { int64 a; }; P t[] = { P{1} P{2} };", (1, 0)),
            ("void f() { defer leave(1) int64 v = 1; }", (0, 1)),
            ("void go(int64 a) { } void f() { defer go(1) int64 v = 1; }", (1, 0)),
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
            ("void helper(int32 a) { }", "void f(int32 a) { helper(a); break; }", true),
            ("", "void f(int32 a) { helper(a); break; }", false),
            ("", "void f() { helper(1) helper(2); }", false),
        ] {
            let part = format!("{head}\n{body}\n");
            let (blocking, warnings) = checked(&part, &cli_rules(), false);
            assert_eq!(!blocking.is_empty(), is_certain, "{part} {blocking:?} {warnings:?}");
        }
        let whole = "struct S { int32 v; MEMBERS };\nvoid f(S s) { s.go(); }\nint64 main() { return 0; }\n";
        assert!(!checked(whole, &cli_rules(), false).0.is_empty());
    }

    #[test]
    fn accepted_parts_have_no_errors() {
        for part in [
            "int64 table[] = {values};\nint64 run() { static_assert(sizeof(table) == 24); return table[2] - 3; }\n",
            "int64 add(int64 x, int64 y) { return x + y; }\nint64 run() { int64 (*f)(two_args) = add; return f(0, 0); }\n",
            "using Op = int64 (*)(two_args);\nint64 add(int64 x, int64 y) { return x + y; }\nstruct H { Op op = nullptr; };\nint64 use(Op cb) { return cb(0, 0); }\nint64 run() { H h; h.op = add; Op o = add; return use(add) + h.op(0, 0) + o(0, 0); }\n",
            "template<type_args> struct Both { T a = T(); U b = U(); };\nint64 run() { Both<int64, bool> x; return x.a; }\n",
            "template<typename T, typename U> struct Both { T a = T(); U b = U(); };\nint64 run() { Both<two_types> x; return x.a; }\n",
            "struct P { int64 go(int64 a) { return a; } };\nint64 run() { P p; dbg(p.go(1, 2)); dbg(p.nope()); dbg(\"a\" - 1); return p.go(0); }\n",
            "int64 run() { begin_scope(1); int64 n = 1; end_scope(); begin_scope(2); int64 n = 2; end_scope(); return 0; }\n",
            "int64 run() { begin_scope; int64 n = 1; end_scope; begin_scope; int64 n = 2; end_scope; return 0; }\n",
            "int64 run() { int64 n = 0; begin_each(k, 3); if (n == 2) break; n += 1; end_each(); return n - 2; }\n",
            "int64 run() { int64 n = 0; begin_scope(1); n = 0; } return n; }\n",
            "int64 run() { int64 n = 0; if (n == 0) { n = 0; close_all(); return n; }\n",
            "int64 run() { int64 n = 0; when (n == 0) return 0; otherwise(1) return 1; }\n",
            "int64 run() { int64 a = 0; bool b = a is_not 1; bool c = b also b; return b also c ? 0 : 1; }\n",
            "int64 run() { std::vector<int64> v; int64 n = 0; for (int64 x in v) n += x; for (auto& x in v) { n += x; } return n; }\n",
            "struct S { int64 put(args_a) { return x; } int64 put(args_b) { return x + y; } S(args_b) { } };\nint64 run() { S s(1, 2); return s.put(0) + s.put(0, 0); }\n",
            "enum E { e_a, e_b, more e_last };\nint64 run() { static_assert(e_last == 4); return e_a; }\n",
            "enum E { e_a, e_b more };\nint64 run() { E e = e_c; switch (e) { case e_a: return 1; case e_c: return 0; case e_d: return 2; default: return 3; } }\n",
            "int64 run() { int64 n = 2 kilo; int64 t[3 kilo]; return n - 2000; }\n",
            "struct P { int64 x; const char* s; };\nint64 run() { P all[] = { row(1, \"a\") row(2, \"b\") { 3, \"c\" } }; return all[0].x - 1; }\n",
            "int64 run() { std::string s = quote(a b + ) ; std::string t = quote(1 2 3); return static_cast<int64>(s.size() + t.size()) * 0; }\n",
            "int64 run() { vec2 v = \"ab\"; return v.dot(0, 0) + v.x; }\n",
            "int64 one(int64 a) { return a; }\nint64 run() { return one lparen 0 rparen; }\n",
            "struct S { int64 go(int64 a, int64 b) { return a + b; } };\nint64 run() { S s; return s.go(0 second) + s.go(0, 0 unused_arg(1)); }\n",
            "#line 7 \"gen.em\"\nint64 run() {\n#line 7 \"gen.em\"\nint64 n = 0;\n#line 7 \"gen.em\"\nunless (n == 0) return 1;\nreturn n; }\n",
            "int64 run() {\ntrace(\"a\")\n#line 3 \"gen.em\"\nint64 n = 0;\nreturn n; }\n",
            "struct P { int64 go(int64 a\n#ifdef WIDE\n, int64 b\n#endif\n) { return a; } };\nint64 run() { P p; return p.go(0, 0); }\n",
            "#ifndef LEVEL\n#define LEVEL 1\n#endif\nconstexpr int64 kLevel = LEVEL;\nconstexpr int64 kNext = kLevel + 1;\nint64 run() { static_assert(kNext == 4); int64 t[kNext]; static_assert(sizeof(t) == 32); return 0; }\n",
            "#define ZERO CALL_ARGS\nstruct P { int64 go(int64 a, int64 b) { return a + b; } };\nint64 run() { P p; return p.go(ZERO); }\n",
            "enum E { e_a, e_b,\n#ifdef HAS_EXTRA\ne_c,\n#endif\ne_last };\nint64 run() { static_assert(e_last == 3); int64 t[e_last]; static_assert(sizeof(t) == 24); return 0; }\n",
            "int64 run() { int64 n = 0; if (n == 1) return 1; end_with(0) }\n",
            "struct P { int64 operator()(int64 a, int64 b) { return a + b; } int64 go(int64 a, int64 b, int64 c = 0) { return a; } };\nint64 run() { P p; auto f = [](int64 a, int64 b) { return a + b; }; return p(ORIGIN) + f(ORIGIN) + p.go(ORIGIN, 1); }\n",
            "int64 put(int64 n, const char* s, int64 k) { return k; }\nstruct S { int64 put(int64 n, const char* s, int64 k) { return k; } };\nint64 run() { S s; return put(SWAPPED, 0) + s.put(SWAPPED, 0); }\n",
            "handlers_begin\non(1) return 5;\non(2) return 6;\nhandlers_end\nint64 run() { return dispatch(0); }\n",
            "static vec_of(int64) all;\nconst vec_of(int64) nothing;\nint64 run() { int64 x = 0; const ptr_to(int64) p = &x; static vec_of(int64) mine; vec_of(int64)* q = &mine; for (vec_of(int64) v : std::vector<std::vector<int64>>()) x += v[0]; return *p + static_cast<int64>(all.size() + nothing.size() + q->size()); }\n",
            "int64 run() { int64 n = 0; begin_switch(n); case 0: return 0; case 1: return 1; end_switch(); return n; }\n",
            "int64 add(int64 x, int64 y more_params) { return x + y + z; }\nstruct S { int64 add(int64 x, int64 y more_params) { return x + y + z; } };\nint64 run() { S s; return add(0, 0, 0) + s.add(0, 0, 0); }\n",
            "auto one() returns(int64) { return 0; }\nstruct S { auto two() pure returns(int64) { return 0; } };\nint64 run() { S s; return one() + s.two(); }\n",
            "int64 move_to(int64 x, int64 y) { return x + y; }\nint64 tint(int64 r, int64 g, int64 b) { return r + g + b; }\nstruct Pen { int64 go(int64 x, int64 y) { return x + y; } };\nint64 draw() { Pen p; return move_to(ORIGIN) + tint(RED) - 255 + p.go(ORIGIN); }\n",
            "int64 on_event(callback_params) { return code + data; }\nstruct Sink { int64 put(callback_params) { return code + data; } };\nint64 fire() { Sink s; return on_event(0, 0) + s.put(0, 0); }\n",
            "int64 settle(int64 n) {\n    unless (n >= 0) return 1;\n    until (n == 0) n -= 1;\n    unless (n == 0) { return 1; }\n    return n;\n}\n",
            "int64 count() {\n    vec_of(int64) items;\n    int64 x = 0;\n    ptr_to(int64) p = &x;\n    items.push_back(*p);\n    return static_cast<int64>(items.size()) - 1;\n}\n",
            "int64 sum() {\n    var(int64 total, 0);\n    var(float64 part, 0.5);\n    total += cast(int64, part);\n    return total;\n}\n",
            "std::string label() {\n    std::string s = fmt_prefix \"ready\";\n    return s;\n}\nint64 size_of_label() { return static_cast<int64>(label().size()) - 11; }\n",
            "int64 size_of(vec3 v) { return v.length(2); }\nint64 fade(color c) { return c.lerp(2); }\n",
            "float64 blend(vec3 a) { return a.lerp(HALF_WAY).length(); }\nint64 grow(std::string s) { s.insert(AT_START); return static_cast<int64>(s.size()) - 1; }\n",
            "struct Pen {\n    int64 x = 0;\n    Pen() {}\n    Pen(int64 a, int64 b) : x(a + b) {}\n    static Pen at(int64 a, int64 b) { return Pen(a, b); }\n    int64 go(int64 a, int64 b);\n};\nint64 Pen::go(int64 a, int64 b) { return a + b; }\nint64 draw() { Pen p(ORIGIN); Pen q = Pen::at(ORIGIN); Pen* r = &q; return p.x + q.x + r->go(ORIGIN); }\n",
            "struct Sink {\n    int64 put(HANDLER_ARGS);\n    int64 twice(HANDLER_ARGS) { return put(code, data) + put(code, data); }\n};\nint64 Sink::put(HANDLER_ARGS) { return code + data; }\nint64 fire(Sink& s) { return s.put(0, 0) + s.twice(0, 0); }\n",
            "int64 total(std::vector<int64>& items) {\n    int64 sum = 0;\n    for_each(int64 x, items) sum += x;\n    for_each(auto& y, items) { sum += y; }\n    times(k, 2) sum += k;\n    return sum - 1;\n}\n",
            "int64 check(int64 a, int64 b) {\n    if (a == 0 and_also b == 0) return 0;\n    if (a is_not b or_else a > 5) return 1;\n    return 2;\n}\n",
            "int64 work() {\n    int64 x = 1;\n    trace(\"work\")\n    x -= 1;\n    trace(\"done\")\n    return x;\n}\n",
            "int64 f(int64 a) { unless (a > 1) ++a; else --a; return a; }\n",
            "int64 f(int64 a) {\n    unless (a > 1) return -1;\n    else return 2;\n}\n",
            "int64 f(int64 a) {\n    if (a > 90) return 1;\n    elif (a > 50) return -2;\n    else return 3;\n}\n",
            "STRUCT(T) int64 a = 1; int64 get() const { return a; } int64 get() { return a; } ENDS\n",
            "namespace n {\nBEGIN_CLASS(S)\n    int64 size();\n    int64 size() const;\nEND_CLASS\n}\n",
            "DEFINE_TYPE(One)\n    int64 kind() override { return 1; }\n    int64 more() final { return 2; }\nEND_TYPE\n",
            "{\"tea\", 3},\n{\"mug\", 1},\n",
            "{\n    int64 a = 1;\n    total += a;\n}\n",
            "if (value < 0) return -1;\nfor (int64 i = 0; i < 2; ++i) value += i;\n",
            "defer { ++g_cleaned; }\n",
            "switch (code) {\n    case 1: result = 10; break;\n    default: result = 20;\n}\n",
            "if (a) { break; }\n{ continue; }\n",
            "int64 get() const { return this->amount; }\nint64& operator[](int64 index) { return values[index]; }\n",
            ": first(1), second(first + 1)\n",
        ] {
            let (blocking, warnings) = checked(part, &cli_rules(), false);
            assert_eq!(blocking, [""; 0], "{part}");
            assert!(!warnings.is_empty(), "{part}");
        }
    }

    #[test]
    fn bounds_and_logical_results_can_depend_on_the_includer() {
        for part in [
            "wchar_t s[] = {L\"abc\"}; int64 f() { return s[4]; }",
            "struct Filter { int64 n; };
             bool operator||(const Filter& a, const Filter& b) { return true; }
             Filter operator!(const Filter& a) { return a; }
             struct Column { Filter operator>(int64 n) const { return {n}; } };
             int64 f() { Column age; Filter item = age > 30 || !(age > 40); return item.n; }",
        ] {
            let (blocking, warnings) = checked(part, &cli_rules(), false);
            assert_eq!((blocking.len(), warnings.len()), (0, 1), "{part}");
            let whole = format!("{part}\nint64 main() {{ return f(); }}");
            let (blocking, warnings) = checked(&whole, &cli_rules(), false);
            assert_eq!((blocking.len(), warnings.len()), (1, 0), "{whole}");
        }
    }

    #[test]
    fn a_part_that_explains_its_names_keeps_its_errors() {
        for part in [
            "struct P { int64 go(int64 a) { return a; } };\nint64 f() { P p; return p.go(1, 2); }",
            "struct P { int64 v; P(int64 a) : v(a) { } };\nint64 f() { P p(1); return p.v + p.w; }",
            "int64 one(int64 a) { return a; }\nint64 f(int64 n) { one(n) return n; }",
            "int64 f(int64 a) { a = 1 return a; }",
            "int64 f(Thing* t, int64 a) { std::string s = a; return a; }",
            "int64 f() { int64 n = 1; int64 n = 2; return n; }",
            "int64 f() { other(1); int64 n = 1 return n; }",
            "int64 f() { other(1); std::string s = 1; return 0; }",
            "int64 f() { if (true) { return 1; ",
            "int64 f(int64 a) { a = 1; ++a; else --a; return a; }",
            "int64 f(int64 a) { return a; }\nint64 f(int64 b) { return b; }",
            "template<typename T, int64 N> struct Row { T cells[N]; };\nint64 f() { Row<int64> r; return 0; }",
            "void f(out int64 a) { std::map<std::string, int64> m; for (auto& [key, count] : m) { count.nope(); } }",
        ] {
            assert!(!checked(part, &cli_rules(), false).0.is_empty(), "{part}");
        }
    }

    #[test]
    fn a_whole_program_is_no_fragment() {
        for text in [
            "int64 f(int64 a) { unless (a > 1) ++a; else --a; return a; }",
            "int64 get() const { return 1; }",
            "int64 size();\nint64 size() const;",
            "{\"tea\", 3},",
            "defer { }",
            "if (true) { }",
            ": first(1)",
        ] {
            let whole = format!("{text}\nint64 main() {{ return 0; }}\n");
            assert!(!checked(&whole, &cli_rules(), false).0.is_empty(), "{text}");
        }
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

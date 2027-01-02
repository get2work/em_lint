use std::collections::BTreeMap;

use super::rules::DEEP_RULES;
use crate::base::tokens::TokenIndex;
use crate::base::{Finding, HashMap, HashSet, State, Unit, IDENT};
use crate::decl::{rule_template_args, rule_twice};
use crate::flow::rule_captures;
#[cfg(feature = "forms")]
use crate::forms;
use crate::model::words::Op;
use crate::names::{rule_qualified_name, rule_unknown_type};
use crate::syntax::{rule_adjacent, rule_jumps, rule_semicolon};

pub const RULES: &[&str] = &["stmt", "separator", "redeclared", "scope", "undeclared", "literal", "declaration"];
const FOLLOWING: &[&str] = &[
    "undeclared",
    "arity",
    "api-arity",
    "call-type",
    "type-literal",
    "intrinsics",
    "member",
    "scope",
    "return",
    "convert",
    "operand",
    "constant",
];

const DECLARED: &str = "(declared at ";

#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Comma,
    Syntax,
    #[cfg(feature = "forms")]
    Form,
    Jump,
    Twice,
    Name,
    Capture,
    Standalone,
}

impl Kind {
    fn is_syntax(self) -> bool {
        !matches!(self, Kind::Jump | Kind::Twice) && !self.stands_alone()
    }

    fn stands_alone(self) -> bool {
        matches!(self, Kind::Standalone | Kind::Name | Kind::Capture)
    }
}

pub fn words_of(message: &str) -> impl Iterator<Item = &str> {
    let quoted = message.split(['\'', '`']).nth(1).unwrap_or("");
    IDENT.find_iter(quoted).map(|word| word.as_str()).filter(|&word| word != "std")
}

type Spans = HashMap<String, Vec<(usize, usize)>>;

fn merged(mut spans: Spans) -> Spans {
    for list in spans.values_mut() {
        list.sort_unstable();
        list.dedup_by(|next, last| {
            let touches = next.0 <= last.1;
            if touches {
                last.1 = last.1.max(next.1);
            }
            touches
        });
    }
    spans
}

fn hold(spans: &Spans, finding: &Finding) -> bool {
    spans.get(&finding.file).is_some_and(|list| {
        let next = list.partition_point(|&(first, _)| first <= finding.line);
        next > 0 && finding.line <= list[next - 1].1
    })
}

#[derive(Default)]
pub struct BrokenStatements {
    declared: HashSet<String>,
    lines: Spans,
    after_comma: Spans,
}

impl BrokenStatements {
    fn add(&mut self, kind: Kind, one: &Finding, lines: (usize, usize)) {
        self.declared.insert(format!("{DECLARED}{}:{})", one.file, one.line));
        self.lines.entry(one.file.clone()).or_default().push(lines);
        if kind == Kind::Comma {
            self.after_comma.entry(one.file.clone()).or_default().push(lines);
        }
    }

    pub fn explain(&self, finding: &Finding) -> bool {
        let message = &finding.message;
        let declared = || message.rfind(DECLARED).is_some_and(|at| self.declared.contains(&message[at..]));
        let follows = FOLLOWING.contains(&finding.rule) || DEEP_RULES.contains(&finding.rule);
        finding.rule == "arity" && declared()
            || follows && hold(&self.lines, finding)
            || finding.rule == "stmt"
                && !message.contains(" prefix is not supported")
                && hold(&self.after_comma, finding)
    }
}

fn statements(unit: &Unit, found: &[(Kind, Finding)]) -> Vec<(usize, usize)> {
    let tokens = TokenIndex::of(unit);
    let mut places: HashMap<(&str, usize), (usize, usize)> = HashMap::default();
    for (_, one) in found {
        places.insert((&one.file, one.line), (one.line, one.line));
    }
    let count = if found.is_empty() { 0 } else { tokens.len() };
    let mut end = 0;
    for i in 0..count {
        let (file, line) = unit.at(tokens.line(unit, i));
        let Some((first, last)) = places.get_mut(&(&**file, line)) else { continue };
        let ends = |k: &usize| matches!(tokens.op(*k), Some(Op::Semicolon | Op::OpenBrace | Op::CloseBrace));
        if end < i || i == 0 {
            end = (i..tokens.len()).find(ends).unwrap_or(tokens.len() - 1);
        }
        for k in [tokens.head(i), end] {
            let (its_file, its_line) = unit.at(tokens.line(unit, k));
            if its_file == file {
                *first = (*first).min(its_line);
                *last = (*last).max(its_line);
            }
        }
    }
    found.iter().map(|(_, one)| places[&(one.file.as_str(), one.line)]).collect()
}

#[cfg(feature = "forms")]
fn is_form(kind: Kind) -> bool {
    kind == Kind::Form
}

#[cfg(not(feature = "forms"))]
fn is_form(_: Kind) -> bool {
    false
}

type Check = fn(&Unit, &State) -> Vec<Finding>;

pub fn plain_findings(unit: &Unit, state: &State) -> Vec<(Kind, Finding)> {
    let checks: &[(Kind, Check)] = &[
        (Kind::Comma, rule_adjacent),
        (Kind::Syntax, rule_semicolon),
        (Kind::Syntax, rule_template_args),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_syntax_forms),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_statement_syntax),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_statement_forms),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_class_forms),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_reserved_names),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_template_forms),
        #[cfg(feature = "forms")]
        (Kind::Form, forms::rule_grammar),
        (Kind::Jump, rule_jumps),
        (Kind::Twice, rule_twice),
        (Kind::Name, rule_unknown_type),
        (Kind::Name, rule_qualified_name),
        (Kind::Capture, rule_captures),
        #[cfg(feature = "forms")]
        (Kind::Standalone, forms::rule_literal),
    ];
    checks.iter().flat_map(|&(kind, check)| check(unit, state).into_iter().map(move |new| (kind, new))).collect()
}

fn without_followers(unit: &Unit, found: Vec<(Kind, Finding)>, rules: &[&str]) -> Vec<(Kind, Finding)> {
    let mut out: Vec<(Kind, Finding)> = Vec::new();
    let mut lines: HashMap<(String, usize), Vec<usize>> = HashMap::default();
    for (mut kind, new) in found.into_iter().filter(|(_, new)| rules.contains(&new.rule)) {
        if (kind == Kind::Syntax && new.rule == "separator"
            || matches!(new.local, Some(crate::base::LocalCheck::Syntax { .. })))
            && super::places::activation_only(unit, &new)
        {
            kind = Kind::Standalone;
        }
        let line = lines.entry((new.file.clone(), new.line)).or_default();
        let is_told = line.iter().map(|&i| &out[i]).any(|(earlier, old)| {
            matches!(kind, Kind::Name | Kind::Capture) && !earlier.stands_alone()
                || is_form(kind) && earlier.is_syntax()
                || *earlier == Kind::Comma && new.message.contains("a `for` head")
                || old.message.starts_with("empty template argument") && new.message.contains("template argument")
        });
        if !is_told {
            line.push(out.len());
            out.push((kind, new));
        }
    }
    out
}

pub fn add_plain_findings(
    unit: &Unit,
    rules: &[&str],
    findings: &mut Vec<Finding>,
    found: impl FnOnce() -> Vec<(Kind, Finding)>,
) -> BrokenStatements {
    let mut broken = BrokenStatements::default();
    if findings.iter().any(|old| old.rule == "balance") || !RULES.iter().any(|rule| rules.contains(rule)) {
        return broken;
    }
    let found = without_followers(unit, found(), rules);
    let places = statements(unit, &found);
    let mut lines: BTreeMap<(&str, usize), Vec<usize>> = BTreeMap::new();
    for (i, old) in findings.iter().enumerate() {
        lines.entry((&old.file, old.line)).or_default().push(i);
    }
    let mut inferred: HashMap<&str, Vec<usize>> = HashMap::default();
    for (i, old) in findings.iter().enumerate().filter(|(_, old)| old.rule == "inference") {
        inferred.entry(&old.message).or_default().push(i);
    }
    let mut dropped = vec![false; findings.len()];
    let mut kept = Vec::new();
    for ((kind, new), (first, last)) in found.into_iter().zip(places) {
        let line = lines.get(&(new.file.as_str(), new.line)).map_or(&[][..], Vec::as_slice);
        let is_on_line =
            |dropped: &[bool], test: &dyn Fn(&Finding) -> bool| line.iter().any(|&i| !dropped[i] && test(&findings[i]));
        let is_same = |old: &Finding| old.rule == "separator" || old.rule == new.rule && old.message == new.message;
        if is_on_line(&dropped, &is_same) {
            continue;
        }
        if kind == Kind::Name {
            let names_it = |old: &Finding| {
                words_of(&new.message).any(|word| IDENT.find_iter(&old.message).any(|m| m.as_str() == word))
            };
            let same = |old: &Finding| (DEEP_RULES.contains(&old.rule) || old.rule == "undeclared") && names_it(old);
            let is_told = |old: &Finding| {
                matches!(old.rule, "redeclared" | "member") && names_it(old)
                    || new.advisory && !old.advisory && same(old)
            };
            if is_on_line(&dropped, &is_told) {
                continue;
            }
            for &i in line {
                dropped[i] |= same(&findings[i]);
            }
        }
        if is_form(kind) && is_on_line(&dropped, &|old| old.rule == "stmt") {
            continue;
        }
        if kind.is_syntax() {
            let file = new.file.as_str();
            let mut around = lines.range((file, first.saturating_sub(1))..=(file, last)).flat_map(|(_, line)| line);
            if kind == Kind::Syntax && around.any(|&i| !dropped[i] && findings[i].rule == "stmt") {
                continue;
            }
            broken.add(kind, &new, (first, last));
        }
        if kind == Kind::Twice {
            let mut quoted = new.message.split('`').skip(1);
            if let Some(name) = quoted.next().filter(|_| new.message.starts_with("duplicate parameter")) {
                let again = format!("`{name}` is already declared in this block");
                for &i in line {
                    dropped[i] |= findings[i].rule == "scope" && findings[i].message.starts_with(&again);
                }
            }
            if let Some(rest) = new.message.strip_prefix("redefinition of ") {
                let again = format!("cannot assign to const `{}`", rest.split(' ').next().unwrap_or(rest));
                for &i in inferred.get(again.as_str()).into_iter().flatten() {
                    dropped[i] = true;
                }
            }
        }
        kept.push(new);
    }
    broken.lines = merged(broken.lines);
    broken.after_comma = merged(broken.after_comma);
    let mut dropped = dropped.into_iter();
    findings.retain(|old| !dropped.next().unwrap_or(false) && !broken.explain(old));
    findings.append(&mut kept);
    findings.sort_by(|a, b| (&a.file, a.line, a.rule, &a.message).cmp(&(&b.file, b.line, b.rule, &b.message)));
    findings.dedup_by(|a, b| {
        a.rule == "redeclared"
            && !a.offsets.is_empty()
            && !b.offsets.is_empty()
            && (a.rule, &a.file, a.line, &a.message, a.advisory) == (b.rule, &b.file, b.line, &b.message, b.advisory)
    });
    broken
}

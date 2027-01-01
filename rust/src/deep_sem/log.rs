use std::collections::BTreeMap;

use crate::base::{chars_back, trim_space, word_end, HashSet, Shared, Unit};
use crate::flow::is_left_of_an_assigned_index;
use crate::names::in_assigned_index;

use super::decl::is_numeric;
use super::scan::{is_literal, is_scalar_member, last_declaration, receiver};
use super::types::DValue;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct DeepReport {
    pub inferred: usize,
    pub instantiated: usize,
    pub resolved: usize,
    pub unresolved: usize,
    pub reasons: Vec<&'static str>,
    pub limits: Vec<&'static str>,
}

pub(super) struct Log<'u> {
    pub unit: &'u Unit,
    pub findings: BTreeMap<(Shared<str>, usize, &'static str, String), Vec<usize>>,
    skipped: HashSet<usize>,
    pub report: DeepReport,
    pub discarded: usize,
    pub in_template: bool,
}

impl<'u> Log<'u> {
    pub fn new(unit: &'u Unit) -> Log<'u> {
        Log {
            unit,
            findings: BTreeMap::new(),
            skipped: HashSet::default(),
            report: DeepReport::default(),
            discarded: 0,
            in_template: false,
        }
    }

    pub fn skip(&mut self, pos: usize, reason: &'static str) -> DValue {
        if self.skipped.insert(pos) {
            self.report.unresolved += 1;
        }
        let reasons = &mut self.report.reasons;
        if reasons.len() < 12 && !reasons.contains(&reason) {
            reasons.push(reason);
        }
        DValue::unknown()
    }

    pub fn limit(&mut self, reached: &'static str) {
        if !self.report.limits.contains(&reached) {
            self.report.limits.push(reached);
        }
    }

    pub fn emit(&mut self, pos: usize, rule: &'static str, message: String) {
        let is_unread_call = || {
            (rule == "overload" || message.starts_with("no member `"))
                && is_left_of_an_assigned_index(&self.unit.text, word_end(&self.unit.text, pos))
        };
        if in_assigned_index(self.unit, pos) || is_unread_call() {
            return;
        }
        if self.discarded > 0
            && !(rule == "inference" && is_scalar_member(&message) && is_scalar_variable(&self.unit.text, pos))
        {
            return;
        }
        let rule = if self.in_template && rule == "inference" { "template" } else { rule };
        let (file, line) = self.unit.at(self.unit.line_of(pos));
        self.findings.entry((Shared::clone(file), line, rule, message)).or_default().push(pos);
    }
}

fn is_scalar_variable(text: &str, pos: usize) -> bool {
    let Some(dot) = text[..pos].rfind('.') else {
        return false;
    };
    if !trim_space(&text[dot + 1..pos]).is_empty() {
        return false;
    }
    let Some(name) = receiver(&text[chars_back(text, dot, 128)..dot]) else {
        return false;
    };
    let before = &text[chars_back(text, dot, 20000)..dot];
    last_declaration(before, name)
        .is_some_and(|(kind, init)| is_numeric(kind) || kind == "auto" && is_literal(trim_space(init)))
}

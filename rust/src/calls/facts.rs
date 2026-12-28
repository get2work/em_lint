use std::borrow::Cow;

use super::patterns::{ALIAS_TARGET, CALLS_VALUE_DECL, CONVERSION, PARAM_NAME};
use super::text::{calls_namespace_functions, calls_using_alias, normal, Aliases};
use crate::base::{
    is_word_char, trim_space, trim_space_start, HashMap, HashSet, State, Unit, DELEGATE_DECL, KEYWORDS, TYPE_BODY,
    TYPE_DECL,
};
use crate::decl::{param_types, type_definition_counts};
use crate::flow::{head_params, line_delta, split_params, tables};

pub(super) struct Param {
    pub kind: String,
    pub name: String,
    pub defaulted: bool,
}

pub(super) struct Signature {
    pub params: Vec<Param>,
}

impl Signature {
    pub fn accepts(&self, count: usize) -> bool {
        let minimum = self.params.iter().filter(|param| !param.defaulted).count();
        (minimum..=self.params.len()).contains(&count)
    }
}

pub(super) type ClosedTypes<'a> = HashMap<&'a str, bool>;

pub(super) fn aliases(unit: &Unit) -> Aliases<'_> {
    let mut aliases = Aliases::default();
    for (_, statement) in unit.statements() {
        if let Some((name, target)) = calls_using_alias(trim_space_start(statement)) {
            let target = normal(target);
            if ALIAS_TARGET.fullmatch(&target).is_some() {
                aliases.insert(name, target.into_owned());
            }
        }
    }
    aliases
}

pub(super) fn types(unit: &Unit) -> ClosedTypes<'_> {
    let mut out = ClosedTypes::default();
    let counts = type_definition_counts(&unit.text);
    for (_, statement) in unit.statements() {
        let head = trim_space_start(statement);
        if let Some(name) = DELEGATE_DECL.match_(head).and_then(|m| m.get(1)) {
            out.insert(name, false);
        } else if let Some(name) = TYPE_BODY.match_(head).and_then(|m| m.get(1)) {
            let (prefix, body) = head.split_once('{').unwrap_or((head, ""));
            let single = counts.get(name).is_none_or(|&count| count == 1);
            let closed = single && !prefix.contains(':') && !is_constructible(body, name) && !CONVERSION.is_match(body);
            out.insert(name, closed);
        } else if head.starts_with("enum") {
            if let Some(name) = TYPE_DECL.match_(head).and_then(|m| m.get(1)) {
                out.insert(name, false);
            }
        }
    }
    out
}

pub(super) fn is_constructible(body: &str, name: &str) -> bool {
    let (mut depth, mut from) = (0i64, 0);
    body.match_indices(name).any(|(at, _)| {
        depth += line_delta(&body[from..at]);
        from = at;
        let before = &body[..at];
        depth == 0
            && trim_space_start(&body[at + name.len()..]).starts_with('(')
            && !before.ends_with(|c| is_word_char(c) || c == '~')
    })
}

pub(super) fn param(part: &str, parsed: &str) -> Param {
    let before = trim_space(part.split('=').next().unwrap_or(part));
    let kind = normal(parsed);
    let name = PARAM_NAME.search(before).and_then(|m| m.get(1)).filter(|name| !KEYWORDS.contains(name));
    let name = name.filter(|_| normal(before) != kind).unwrap_or("");
    Param { name: name.to_owned(), defaulted: part.contains('='), kind: kind.into_owned() }
}

fn signature(params: &str) -> Option<Signature> {
    if params.contains("...") {
        return None;
    }
    let (parts, parsed) = (split_params(params, true, false), param_types(params));
    if parts.len() != parsed.len() || parsed.iter().any(|kind| matches!(&*normal(kind), "" | "auto")) {
        return None;
    }
    Some(Signature { params: parts.iter().zip(&parsed).map(|(part, kind)| param(part, kind)).collect() })
}

pub(super) fn functions<'a>(unit: &'a Unit, state: &State, types: &ClosedTypes) -> HashMap<&'a str, Vec<Signature>> {
    let mut candidates: HashMap<&str, Vec<Signature>> = HashMap::default();
    let mut unsafe_names = HashSet::default();
    for (_, statement) in unit.statements() {
        let head = trim_space_start(statement);
        if head.starts_with("namespace") {
            unsafe_names.extend(calls_namespace_functions(head));
            continue;
        }
        let Some((name, params)) = head_params(head) else {
            continue;
        };
        let signature = if head.starts_with("template") { None } else { signature(params) };
        let Some(mut signature) = signature else {
            unsafe_names.insert(name);
            continue;
        };
        let overloads = candidates.entry(name).or_default();
        let same = |old: &&mut Signature| {
            old.params.iter().map(|param| &param.kind).eq(signature.params.iter().map(|param| &param.kind))
        };
        let Some(prior) = overloads.iter_mut().find(same) else {
            overloads.push(signature);
            continue;
        };
        for (old, new) in prior.params.iter_mut().zip(&mut signature.params) {
            if old.name.is_empty() {
                old.name = std::mem::take(&mut new.name);
            }
            old.defaulted |= new.defaulted;
        }
    }
    if !candidates.is_empty() {
        let methods = &tables(unit, state).methods;
        candidates.retain(|name, _| {
            !unsafe_names.contains(name)
                && !methods.contains(*name)
                && !state.api.contains(name)
                && !types.contains_key(name)
        });
    }
    candidates
}

pub(super) type Globals<'a> = HashMap<&'a str, Vec<String>>;

pub(super) fn variable(head: &str) -> Option<(Cow<'_, str>, &str)> {
    let m = CALLS_VALUE_DECL.match_(head)?;
    Some((normal(m.get(1)?), m.get(2)?))
}

pub(super) fn globals(unit: &Unit) -> Globals<'_> {
    const OTHER: [&str; 7] = ["template", "namespace", "struct", "class", "enum", "delegate", "using"];
    let mut out = Globals::default();
    for (_, statement) in unit.statements() {
        let head = trim_space_start(statement);
        if OTHER.iter().any(|word| head.starts_with(word)) || head_params(head).is_some() {
            continue;
        }
        if let Some((kind, name)) = variable(head) {
            let kinds = out.entry(name).or_default();
            if !kinds.iter().any(|known| *known == kind) {
                kinds.push(kind.into_owned());
            }
        }
    }
    out
}

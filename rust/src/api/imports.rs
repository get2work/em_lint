use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use super::catalog::FUNCTIONS;
use super::patterns::{NAMESPACE_DEF, USING_NAME, USING_NAMESPACE};
use super::table::{function, is_namespace, Arity};
use super::text::joined_names;
use crate::base::{trim_space, HashMap, HashSet, Unit};
use crate::flow::Body;

pub struct GlobalImports<'u> {
    pub namespaces: BTreeSet<String>,
    pub named: BTreeMap<&'u str, BTreeSet<&'static str>>,
}

pub fn global_imports(unit: &Unit) -> GlobalImports<'_> {
    let mut found = GlobalImports { namespaces: BTreeSet::new(), named: BTreeMap::new() };
    for (_, statement) in unit.statements() {
        let line = trim_space(statement);
        if !line.starts_with("using") {
            continue;
        }
        if let Some(m) = USING_NAMESPACE.fullmatch(line) {
            found.namespaces.insert(joined_names(&m[1]));
        } else if let Some(m) = USING_NAME.fullmatch(line) {
            if let (Some(known), Some(name)) = (function(&joined_names(&m[1])), m.get(2)) {
                found.named.entry(name).or_default().insert(known.name);
            }
        }
    }
    found
}

pub fn api_bare_names(unit: Option<&Unit>) -> HashSet<&str> {
    let mut names: HashSet<&str> = FUNCTIONS.iter().map(|one| one.name).filter(|name| !name.contains("::")).collect();
    if let Some(unit) = unit {
        let imports = global_imports(unit);
        names.extend(imports.named.keys());
        if !imports.namespaces.is_empty() {
            names.extend(
                FUNCTIONS
                    .iter()
                    .filter_map(|one| one.name.rsplit_once("::"))
                    .filter(|(namespace, _)| imports.namespaces.contains(*namespace))
                    .map(|(_, terminal)| terminal),
            );
        }
    }
    names
}

pub fn resolve(spelling: &str, imports: &GlobalImports, shadows: &HashSet<String>) -> Option<Cow<'static, [Arity]>> {
    if spelling.contains("::") {
        return function(spelling).filter(|one| !shadows.contains(one.name)).map(|one| Cow::Borrowed(one.ranges));
    }
    let mut candidates: Vec<_> = function(spelling).into_iter().collect();
    candidates.extend(imports.named.get(spelling).into_iter().flatten().filter_map(|name| function(name)));
    let mut imported: Vec<_> =
        imports.namespaces.iter().filter_map(|namespace| function(&format!("{namespace}::{spelling}"))).collect();
    imported.sort_unstable_by_key(|one| one.name);
    candidates.extend(imported);
    if candidates.iter().any(|one| shadows.contains(one.name)) {
        return None;
    }
    let (first, others) = candidates.split_first()?;
    let mut ranges = Cow::Borrowed(first.ranges);
    for range in others.iter().flat_map(|one| one.ranges) {
        if !ranges.contains(range) {
            ranges.to_mut().push(*range);
        }
    }
    Some(ranges)
}

pub(super) fn qualified_shadows(text: &str, bodies: &[Body]) -> HashSet<String> {
    let mut out = HashSet::default();
    let spaces: Vec<(usize, String)> = NAMESPACE_DEF
        .find_iter(text)
        .map(|m| (m.end() - 1, joined_names(&m[1])))
        .filter(|(_, name)| is_namespace(name))
        .collect();
    if spaces.is_empty() {
        return out;
    }
    let (mut stack, mut closes) = (Vec::new(), HashMap::default());
    for at in memchr::memchr2_iter(b'{', b'}', text.as_bytes()) {
        if text.as_bytes()[at] == b'{' {
            stack.push(at);
        } else if let Some(open) = stack.pop() {
            closes.insert(open, at);
        }
    }
    for body in bodies {
        let mut owners = spaces
            .iter()
            .filter(|(left, _)| *left < body.head && closes.get(left).is_some_and(|&right| body.head < right))
            .map(|(_, name)| name.as_str())
            .peekable();
        if owners.peek().is_none() {
            continue;
        }
        let mut qualified = String::new();
        let mut innermost = "";
        for name in owners {
            qualified.push_str(name);
            qualified.push_str("::");
            innermost = name;
        }
        for spelling in [qualified + &body.name, format!("{innermost}::{}", body.name)] {
            if function(&spelling).is_some() {
                out.insert(spelling);
            }
        }
    }
    out
}

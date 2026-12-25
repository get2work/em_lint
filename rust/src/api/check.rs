use std::borrow::Cow;

use super::imports::{global_imports, qualified_shadows, resolve};
use super::patterns::{CHAIN, POINTER_CALL, STD_NAMESPACE};
use super::receivers::{defined_macros, member_sites, receiver_sites, Shadows, Sites};
use super::table::{function, has_methods, host_type, is_terminal, method};
use super::text::{
    argument_bounds, call_heads, call_open, directive_line, looks_like_declaration, member_bounds, message,
    own_api_name, qualified_name, range_intersects,
};
use super::{api_bare_names, is_host_name, Arity};
use crate::base::opinion::is_of_the_host;
use crate::base::{
    closing_paren, has_entry_point, Finding, HashSet, Shared, State, Text, Unit, ACCESS_METHOD, API_RULES,
};
use crate::flow::{call_at, dead_code, in_default_argument, names_a_type, tables};
use crate::names::declares;

/// The type check knows no counts for these; in a file without `main` they get a warning here.
const UNCHECKED_BY_TYPES: [&str; 3] = ["get", "set", "lerp"];

pub fn prepare_api_rules(unit: &Unit, state: &mut State, rules: &[&str]) {
    if state.api.is_empty() || !rules.iter().any(|name| API_RULES.contains(name)) {
        return;
    }
    let names = api_bare_names(Some(unit)).into_iter().filter(|name| !is_host_name(name)).map(str::to_string);
    state.api.added.extend(names);
}

pub fn rule_api_arity(unit: &Unit, state: &State) -> Vec<Finding> {
    if state.api.is_empty() || !state.bundle_errors.is_empty() {
        return Vec::new();
    }
    check_api_arity(unit, state)
        .into_iter()
        .map(|(file, line, message, open)| Finding::new("api-arity", &*file, line, message).with_advisory(open))
        .collect()
}

fn std_sites(unit: &Unit, state: &State, macros: &HashSet<&str>) -> Sites {
    let text: &str = &unit.text;
    let sites = receiver_sites(unit, state).iter().filter(|site| site.owner.starts_with("std::"));
    let mut found = Sites::default();
    for site in sites {
        if let Some(known) = method(&site.owner, site.access.member(text)) {
            found.insert(site.access.method, known);
        }
    }
    if found.is_empty() || macros.contains("auto") || macros.contains("std") || STD_NAMESPACE.is_match(text) {
        return Sites::default();
    }
    found
}

fn opens_type(text: &Text, end: usize) -> bool {
    let Some(open) = call_at(text, end) else { return false };
    let close = closing_paren(text, open - 1);
    let inside = text[open..close].trim_start();
    let pointer = inside.starts_with(['*', '&']) || call_at(text, close + 1).is_some() && inside.contains("::*");
    pointer && call_at(text, close + 1).is_some() || names_a_type(text, open - 1)
}

pub(super) fn check_api_arity(unit: &Unit, state: &State) -> Vec<(Shared<str>, usize, String, bool)> {
    let text: &str = &unit.text;
    let bodies = &tables(unit, state).bodies;
    let whole = has_entry_point(unit);
    let macros = defined_macros(text);
    let mut shadows = Shadows { known: &state.known, more: HashSet::default() };
    shadows.more.extend(POINTER_CALL.find_iter(text).filter_map(|m| m.get(1)));
    shadows.more.extend(bodies.iter().map(|body| body.name.as_str()));
    shadows.more.extend(ACCESS_METHOD.find_iter(text).filter_map(|m| m.name("name")));
    let qualified_shadows = qualified_shadows(text, bodies);
    let imports = global_imports(unit);
    let mut sites = std_sites(unit, state, &macros);
    sites.extend(member_sites(unit, bodies, &macros, &shadows));
    let mut chains = Sites::default();
    let (mut seen, mut missing) = (HashSet::default(), HashSet::default());
    let mut out = Vec::new();

    for (start, end) in call_heads(text) {
        let terminal = &text[start..end];
        let member = sites.get(&start).or_else(|| chains.get(&start)).copied();
        let (spelling, chain_start);
        let ranges: Cow<'static, [Arity]> = match member {
            Some(member) => {
                (spelling, chain_start) = (format!("{}.{}", member.owner, member.name), start);
                Cow::Borrowed(member.ranges)
            }
            None => {
                if !is_terminal(terminal) {
                    continue;
                }
                (spelling, chain_start) = qualified_name(text, start, terminal);
                if (spelling.contains("::") && function(&spelling).is_none())
                    || !own_api_name(text, chain_start, end)
                    || macros.contains(terminal)
                    || (!spelling.contains("::") && shadows.contains(terminal))
                {
                    continue;
                }
                match resolve(&spelling, &imports, &qualified_shadows) {
                    Some(ranges) => ranges,
                    None => continue,
                }
            }
        };
        let index = unit.line_of(start);
        if directive_line(unit, index)
            || member.is_none() && !whole && !spelling.contains("::") && !UNCHECKED_BY_TYPES.contains(&terminal)
            || member.is_none() && (opens_type(&unit.text, end) || declares(unit, start, end - start))
            || !dead_code(unit, state).checks_types(start)
            || in_default_argument(unit, start)
            || bodies.binary_search_by_key(&start, |body| body.head).is_ok()
            || (member.is_none() && looks_like_declaration(text, unit.starts[index], chain_start))
        {
            continue;
        }
        let Some(opening) = call_open(text, end, &spelling) else {
            continue;
        };
        let close = closing_paren(&unit.text, opening);
        if close == text.len() {
            continue;
        }
        let owner = match member {
            Some(member) => member.result,
            None => function(&spelling).and_then(|one| one.result).filter(|_| {
                let imported = |namespace: &String| function(&format!("{namespace}::{terminal}")).is_some();
                !imports.named.contains_key(spelling.as_str()) && !imports.namespaces.iter().any(imported)
            }),
        };
        if let Some(owner) = owner.filter(|owner| has_methods(owner)) {
            let chained = CHAIN.match_at(text, close + 1).and_then(|m| Some((m.span(1)?.0, m.get(1)?)));
            if let Some((at, name)) = chained.filter(|(_, name)| !macros.contains(name)) {
                if let Some(known) = method(owner, name) {
                    chains.insert(at, known);
                } else if host_type(owner).is_some_and(|one| one.all_methods) {
                    let (file, line) = unit.at(unit.line_of(at));
                    if is_of_the_host(unit, chain_start) && missing.insert((Shared::clone(file), line, owner, name)) {
                        out.push((Shared::clone(file), line, format!("no method `{name}()` on type `{owner}`"), false));
                    }
                }
            }
        }
        let got = if member.is_some() {
            member_bounds(&unit.text, opening + 1, close, &macros)
        } else {
            argument_bounds(&unit.text, opening + 1, close)
        };
        let Some(got) = got.filter(|&got| !ranges.iter().any(|&range| range_intersects(got, range))) else {
            continue;
        };
        // `color(c)` copies.
        if member.is_none() && range_intersects(got, (1, Some(1))) && host_type(&spelling).is_some() {
            continue;
        }
        if !is_of_the_host(unit, chain_start) {
            continue;
        }
        let (file, line) = unit.at(index);
        let text = message(&spelling, &ranges, got);
        let is_open = member.is_none() && !whole && !spelling.contains("::");
        if seen.insert((Shared::clone(file), line, spelling, got)) {
            out.push((Shared::clone(file), line, text, is_open));
        }
    }
    out
}

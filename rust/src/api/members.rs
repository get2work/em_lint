use super::patterns::{AFTER_PARAMS_COMMA, NAMED_TYPE, QUALIFIER, TYPE_NAME_LIST};
use super::receivers::receiver_sites;
use super::text::{names_in, range_intersects};
use super::Arity;
use crate::base::opinion::{is_compiled, takes_anything};
use crate::base::{
    further_names, identifiers, slice, split_statements, trim_space, trim_space_start, Finding, HashMap, HashSet,
    State, Unit, ACCESS_LABEL, CALL_HEAD, PARAM_DECL,
};
use crate::calls::is_calls_numeric;
use crate::decl::type_definition_at_start;
use crate::flow::{
    ambiguous_defaults, arity_message, arity_of, arity_text, call_arity, call_at, dead_code, head_params, paren_end,
    split_params, tables, UNCHECKED,
};

#[derive(Default)]
struct Inventory<'u> {
    methods: HashMap<(&'u str, &'u str), Vec<Arity>>,
    opaque: HashSet<(&'u str, &'u str)>,
    fields: HashSet<(&'u str, &'u str)>,
    params: HashSet<(&'u str, &'u str)>,
    names: HashSet<(&'u str, &'u str)>,
}

impl<'u> Inventory<'u> {
    fn new(unit: &'u Unit, needed: &HashSet<&str>) -> Inventory<'u> {
        let text: &str = &unit.text;
        let mut renamed: HashSet<&str> = NAMED_TYPE.find_iter(text).filter_map(|m| m.get(1)).collect();
        for list in TYPE_NAME_LIST.find_iter(text) {
            renamed.extend(names_in(list.as_str()));
        }
        let numeric = |name: &str| is_calls_numeric(name) && !renamed.contains(name);
        let mut found = Inventory::default();
        for (_, statement) in unit.statements() {
            let head = trim_space_start(statement);
            let Some(kind) = type_definition_at_start(head) else {
                continue;
            };
            if !needed.contains(kind.name)
                || head[kind.start..kind.end].contains(':')
                || AFTER_PARAMS_COMMA.is_match(head)
            {
                continue;
            }
            let last = head.char_indices().next_back().map_or(0, |(at, _)| at);
            for (_, part) in split_statements(slice(head, kind.end, last)) {
                found.add(kind.name, part, &numeric);
            }
        }
        found
    }

    fn add(&mut self, owner: &'u str, part: &'u str, numeric: &impl Fn(&str) -> bool) {
        let mut part = trim_space_start(part);
        if let Some(access) = ACCESS_LABEL.match_(part) {
            part = &part[access.end()..];
        }
        let Some((name, args)) = head_params(part) else {
            self.names.extend(identifiers(part, 0, part.len()).map(|word| (owner, word.text)));
            self.opaque.extend(CALL_HEAD.find_iter(part).filter_map(|m| Some((owner, m.get(1)?))));
            if let Some(field) = PARAM_DECL.match_(part) {
                if let (None, true, Some(name)) = (field.name("indirect"), numeric(&field["type"]), field.name("name"))
                {
                    self.fields.insert((owner, name));
                    self.fields.extend(further_names(part, field.end()).into_iter().map(|extra| (owner, extra)));
                }
            }
            return;
        };
        let key = (owner, name);
        self.names.insert(key);
        for arg in split_params(args, true, false) {
            if let Some(name) = PARAM_DECL.match_(arg).and_then(|m| m.name("name")) {
                self.params.insert((owner, name));
            }
        }
        if ambiguous_defaults(args) {
            self.opaque.insert(key);
            return;
        }
        let count = if trim_space(args) == "void" { (0, Some(0)) } else { arity_of(args) };
        let known = self.methods.entry(key).or_default();
        if !known.contains(&count) {
            known.push(count);
        }
    }
}

pub fn user_receiver_findings(unit: &Unit, state: &State, arity: bool, member: bool) -> Vec<Finding> {
    let mut out = Vec::new();
    let types = &tables(unit, state).members;
    let sites: Vec<_> = receiver_sites(unit, state).iter().filter(|site| types.contains_key(&site.owner)).collect();
    if sites.is_empty() {
        return out;
    }
    let text: &str = &unit.text;
    let mut needed: HashSet<&str> = sites.iter().map(|site| site.owner.as_str()).collect();
    for m in QUALIFIER.find_iter(text) {
        needed.remove(&m[1]);
    }
    let found = Inventory::new(unit, &needed);
    let mut seen = HashSet::default();
    for site in sites {
        let (owner, name) = (site.owner.as_str(), site.access.member(text));
        let start = site.access.start;
        let dead = dead_code(unit, state);
        let checked = dead.checks_types(start);
        let looked_up = dead.looks_up_members(start);
        let key = (owner, name);
        let at = call_at(text, site.access.end);
        let (file, line) = unit.at(unit.line_of(site.access.start));
        let not_a_member = found.params.contains(&key) && !found.names.contains(&key);
        if member && looked_up && (not_a_member || (at.is_some() && found.fields.contains(&key))) {
            let what = if at.is_some() { format!("method `{name}()`") } else { format!("field `{name}`") };
            out.push(Finding::new("member", &**file, line, format!("no {what} on type `{owner}`")));
        }
        let (true, Some(at), Some(counts)) =
            (arity && checked && !found.opaque.contains(&key), at, found.methods.get(&key))
        else {
            continue;
        };
        let got = call_arity(&text[at..paren_end(text, at)]);
        if counts.iter().any(|&count| range_intersects(got, count)) || !is_compiled(unit, start) {
            continue;
        }
        let mut message = arity_message(&format!("{owner}.{name}"), counts, &arity_text(got.0, got.1));
        let is_unchecked = takes_anything(unit, site.access.end - name.len());
        if is_unchecked {
            message += UNCHECKED;
        }
        if seen.insert((file, line, message.clone())) {
            out.push(Finding::new("arity", &**file, line, message).with_advisory(is_unchecked));
        }
    }
    out
}

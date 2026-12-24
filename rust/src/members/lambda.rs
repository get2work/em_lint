use super::patterns::{BOUND_LAMBDA, LOCAL_TYPE};
use crate::base::{
    chars_back, constexpr_arms, in_span, py_strip, slice, unchecked_spans, word_sites, HashMap, HashSet, State, Text,
    Unit, BRACE, RETURN_STMT,
};
use crate::calls::is_calls_numeric;
use crate::decl::{const_first, type_definition_counts, type_tokens};
use crate::flow::{call_at, lambda_definitions, nested_bodies, LambdaDefinition};
use crate::names::{name_role, Role};

pub fn returns_value(unit: &Unit, lambda: &LambdaDefinition) -> bool {
    let text = unit.text.as_str();
    let written = slice(text, lambda.tail, lambda.body).split_once("->").map_or("", |(_, kind)| kind);
    let declared = const_first(&type_tokens(written));
    if let Some(&last) = declared.last() {
        let name = declared.iter().find(|&&token| token != "const").copied().unwrap_or("");
        return matches!(last, "*" | "&")
            || is_calls_numeric(name)
            || name.starts_with("std::") && !name.ends_with("_t")
            || type_definition_counts(text).contains_key(name);
    }
    if LOCAL_TYPE.search_in(text, lambda.body, lambda.stop).is_some() {
        return false;
    }
    let nested = nested_bodies(&unit.text, lambda.body, lambda.stop);
    let found = RETURN_STMT.find_iter_in(text, lambda.body, lambda.stop).any(|m| {
        let at = m.start();
        !py_strip(&m[1]).is_empty()
            && !m[1].contains(['(', '{'])
            && !nested.iter().any(|&(a, b)| a < at && at < b)
            && !constexpr_arms(&unit.text).iter().any(|arm| arm.live == Some(false) && arm.start <= at && at < arm.end)
    });
    found
}

struct LambdaBlocks {
    ends: HashMap<usize, usize>,
    sites: HashMap<String, Vec<usize>>,
}

fn bound_name(text: &str, start: usize) -> Option<&str> {
    BOUND_LAMBDA.search_in(text, chars_back(text, start, 128), start)?.get(1)
}

impl LambdaBlocks {
    fn new(text: &Text) -> Self {
        let generic: Vec<usize> =
            lambda_definitions(text, 0, text.len()).iter().filter(|one| one.generic).map(|one| one.start).collect();
        let names: HashSet<&str> = generic.iter().filter_map(|&start| bound_name(text, start)).collect();
        let mut sites: HashMap<String, Vec<usize>> = HashMap::default();
        for word in word_sites(text, |word| names.contains(word), 0) {
            sites.entry(word.text.to_owned()).or_default().push(word.start);
        }
        let mut ends = HashMap::default();
        let mut starts = generic.into_iter().peekable();
        let (mut depth, mut open) = (0usize, Vec::new());
        for brace in BRACE.find_iter(text) {
            while let Some(start) = starts.next_if(|&start| start < brace.start()) {
                open.push((depth, start));
            }
            if brace.byte() == b'{' {
                depth += 1;
            } else if depth > 0 {
                while let Some((_, start)) = open.pop_if(|&mut (inside, _)| inside == depth) {
                    ends.insert(start, brace.start());
                }
                depth -= 1;
            }
        }
        LambdaBlocks { ends, sites }
    }
}

pub fn lambda_called(unit: &Unit, state: &State, lambda: &LambdaDefinition) -> bool {
    let text = unit.text.as_str();
    if call_at(text, lambda.stop + 1).is_some() {
        return true;
    }
    let Some(name) = bound_name(text, lambda.start) else { return false };
    let blocks = unit.cached(|| LambdaBlocks::new(&unit.text));
    let Some(places) = blocks.sites.get(name) else { return false };
    let end = blocks.ends.get(&lambda.start).copied().unwrap_or(text.len());
    let first = places.partition_point(|&at| at <= lambda.stop);
    let places = &places[first..places.partition_point(|&at| at < end).max(first)];
    places.iter().all(|&at| name_role(unit, at, name.len()) == Role::Use && call_at(text, at + name.len()).is_some())
        && places.iter().any(|&at| !in_span(unchecked_spans(unit, state), at))
}

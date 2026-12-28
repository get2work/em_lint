use super::text::{ends_qualified_name, in_directive};
use crate::base::{
    back_token, byte_at, called_bodies, closing_paren, discardable_spans, generic_bodies, in_span, innermost,
    merge_spans, plain_call, scopes_of, span_index, template_type_before, trim_space, HashMap, HashSet, PrototypeHead,
    ScopeKind, State, Text, Unit, BODY_AFTER, KEYWORDS, NOT_A_TYPE, PARAM_DECL, UNNAMED_PARAM,
};
use crate::flow::{semantic_types, split_params, word_index};
use crate::patterns;

patterns! {
    DECLTYPE_WORD = [r"\bdecltype\b"];
    UNEVALUATED_WORD = [r"\b(?:sizeof|alignof|typeid)\b|\bnoexcept\s*\("];
}

pub fn prototype_calls<'u>(unit: &'u Unit, state: &State, prototypes: &'u [PrototypeHead]) -> Vec<(&'u str, usize)> {
    let text = &unit.text;
    let (mut heads, mut dropped) = (HashSet::default(), HashSet::<&str>::default());
    let mut names = HashSet::<&str>::default();
    let is_type = |name: &str| name == "auto" || semantic_types(text).contains(name);
    for head in prototypes {
        let (kind, name) = (&head.m["type"], &head.m["name"]);
        if NOT_A_TYPE.contains(kind) || KEYWORDS.contains(name) || state.api.contains(name) {
            continue;
        }
        let params = trim_space(&head.m["params"]);
        let is_parameter = |part: &&str| {
            PARAM_DECL.match_(part).is_some()
                || UNNAMED_PARAM
                    .fullmatch(part)
                    .is_some_and(|bare| is_type(&bare["type"]) || bare["type"].starts_with("std::"))
        };
        let typed = matches!(params, "" | "void") || split_params(params, true, false).iter().all(is_parameter);
        if !typed || !head.attributes.is_empty() {
            dropped.insert(name);
        }
        heads.insert(head.name_at);
        names.insert(name);
    }
    names.retain(|name| !dropped.contains(name) && !state.macros.contains(*name));
    if names.is_empty() || DECLTYPE_WORD.is_match(text) || has_out_of_line_body(text) {
        return Vec::new();
    }

    let scopes = scopes_of(text);
    let discarded = span_index(merge_spans(discardable_spans(text)));
    let mut uses: Vec<(&str, usize)> = Vec::new();
    let mut shadows: HashMap<&str, Vec<(usize, usize)>> = HashMap::default();
    for word in word_index(&unit.text).sites_of_all(text, names.iter().copied()) {
        let (name, start) = (word.text, word.start);
        if heads.contains(&start) || dropped.contains(name) {
            continue;
        }
        if !in_directive(unit, start)
            && !in_span(&discarded, start)
            && plain_call(unit, start, word.end(), scopes, &is_type)
        {
            uses.push((name, start));
            continue;
        }
        let declares = back_token(unit, start)
            .is_some_and(|j| byte_at(text, j) == b'>' && template_type_before(text, j, &is_type));
        let mut k = innermost(scopes, start).filter(|_| declares);
        while let Some(outer) = k.filter(|&k| scopes[k].kind != ScopeKind::Block) {
            k = scopes[outer].parent;
        }
        match k {
            Some(k) => shadows.entry(name).or_default().push((scopes[k].open, scopes[k].close)),
            None => {
                dropped.insert(name);
            }
        }
    }
    uses.retain(|(name, start)| {
        let hidden = |&(a, b): &(usize, usize)| a < *start && *start < b;
        !dropped.contains(name) && !shadows.get(name).is_some_and(|spans| spans.iter().any(hidden))
    });
    let bodies = generic_bodies(unit);
    if uses.is_empty() || (!bodies.is_empty() && UNEVALUATED_WORD.is_match(text)) {
        return Vec::new();
    }
    let calls = called_bodies(unit);
    let mut out = Vec::new();
    let spans = |is_meant: &dyn Fn(usize) -> bool| {
        let meant = bodies.iter().enumerate().filter(|&(k, _)| is_meant(k));
        span_index(merge_spans(meant.map(|(_, body)| (body.open, body.close + 1))))
    };
    let unsure = spans(&|k| bodies[k].name.as_ref().is_none_or(|name| calls.ambiguous.contains(name)));
    let uncalled = spans(&|k| !calls.called.contains(&k));
    for (name, start) in uses {
        if in_span(&unsure, start) {
            dropped.insert(name);
        } else if !dropped.contains(name) && !in_span(&uncalled, start) {
            out.push((name, start));
        }
    }
    out.retain(|(name, _)| !dropped.contains(name));
    out
}

fn has_out_of_line_body(text: &Text) -> bool {
    memchr::memchr_iter(b'(', text.as_bytes()).any(|open| {
        ends_qualified_name(text, open) && BODY_AFTER.match_at(text, closing_paren(text, open) + 1).is_some()
    })
}

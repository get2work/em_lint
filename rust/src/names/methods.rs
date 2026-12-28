use super::text::{in_directive, last_word, shown, starts_name};
use super::undeclared::unevaluated_spans;
use crate::base::{
    byte_at, char_at, char_before, chars_back, discardable_spans, generic_bodies, in_span, is_space, is_word_char,
    merge_spans, slice, span_index, split_space, split_statements, trim_space, trim_space_end, trim_space_start,
    word_end, Flags, HashMap, HashSet, OrderedMap, Pattern, State, Text, Unit, ACCESS_LABEL, BODY_AFTER, TEMPLATE_HEAD,
    TYPE_BODY,
};
use crate::decl::type_definition_counts;
use crate::flow::{
    bisect_right, head_params, lambda_shadows, matching_bracket, scope_types, skip_space, tables, word_index,
};
use crate::patterns;

patterns! {
    METHOD_TAIL = [r"\)\s*(?:const\s*)?$"];
    NOT_A_PROTOTYPE = [r"(?:virtual|friend|template)\b"];
    SPECIALISED = [r"\b(?:struct|class)\s+([A-Za-z_]\w*)\s*<"];
}

pub struct MethodCall {
    pub method: String,
    pub at: usize,
    pub declared: usize,
}

struct Method<'u> {
    owner: &'u str,
    name: String,
    open: usize,
    close: usize,
    template: bool,
    declared: usize,
}

pub fn method_prototype_calls(unit: &Unit, state: &State) -> Vec<MethodCall> {
    let text = &unit.text;
    let mut methods = method_prototypes(unit, state);
    if methods.is_empty() {
        return Vec::new();
    }
    let sites = qualifiers(text, &methods.iter().map(|method| method.owner).collect());
    methods.retain(|method| {
        let sites = sites.get(method.owner).map_or(Vec::new(), |sites| sites.of(&method.name));
        !defined_out_of_line(text, &sites, method.owner, &method.name)
    });
    let mut candidates: HashMap<&str, Vec<&Method>> = HashMap::default();
    for method in &methods {
        candidates.entry(&method.name).or_default().push(method);
    }
    if candidates.is_empty() {
        return Vec::new();
    }

    let bodies = &tables(unit, state).bodies;
    let mut skipped = discardable_spans(text);
    skipped.extend(generic_bodies(unit).iter().map(|body| (body.open, body.close)));
    skipped.extend(unevaluated_spans(text));
    let skipped = span_index(merge_spans(skipped));
    let (mut scopes, mut out) = (HashMap::default(), Vec::new());
    for word in word_index(&unit.text).sites_of_all(text, candidates.keys().copied()) {
        let (name, at) = (word.text, word.start);
        if byte_at(text, skip_space(text, word.end(), text.len())) != b'('
            || in_directive(unit, at)
            || in_span(&skipped, at)
        {
            continue;
        }
        let mut k = bisect_right(bodies, at, |body| body.start);
        while k > 0 && bodies[k - 1].end < at {
            k -= 1;
        }
        let Some(k) = k.checked_sub(1) else { continue };
        let Some(called_on) = target(text, at) else { continue };
        let body = &text[bodies[k].head..bodies[k].end];
        let scope: &HashMap<&str, Vec<&str>> = scopes.entry(k).or_insert_with(|| scope_types(body));
        for method in &candidates[name] {
            let Method { owner, template, .. } = *method;
            let mut report = |kind: &str| {
                out.push(MethodCall {
                    method: format!("{kind}::{}", shown(unit, name)),
                    at,
                    declared: method.declared,
                });
            };
            match called_on {
                Target::Type(qualifier) => {
                    if qualifier == *owner && !template && !scope.contains_key(qualifier) {
                        report(owner);
                    }
                }
                Target::This => {
                    let inside = method.open <= bodies[k].head && bodies[k].head < method.close;
                    if inside && !template && !scope.contains_key(name) && !assigns(body, name) {
                        report(owner);
                    }
                }
                Target::Object(receiver) => {
                    let Some([kind]) = scope.get(receiver).map(Vec::as_slice) else { continue };
                    if lambda_shadows(text, receiver, at, true) {
                        continue;
                    }
                    let kind: String = split_space(kind).collect();
                    let fits = if *template { is_instance(&kind, owner) } else { kind == *owner };
                    if fits {
                        report(&kind);
                    }
                }
            }
        }
    }
    out
}

fn method_prototypes<'u>(unit: &'u Unit, state: &State) -> Vec<Method<'u>> {
    let text = &unit.text;
    let counts = type_definition_counts(text);
    let mut specialised: Option<HashSet<&str>> = None;
    let mut out = Vec::new();
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        let template = TEMPLATE_HEAD.match_(head);
        let rest = template.as_ref().map_or(head, |m| trim_space_start(&head[m.end()..]));
        let Some(kind) = TYPE_BODY.match_(rest) else { continue };
        let owner = kind.get(1).unwrap_or("");
        if counts.get(owner) != Some(&1) {
            continue;
        }
        if let Some(m) = &template {
            let specialised =
                specialised.get_or_insert_with(|| SPECIALISED.find_iter(text).filter_map(|m| m.get(1)).collect());
            if trim_space(&m[1]).is_empty() || specialised.contains(owner) {
                continue;
            }
        }
        let open = offset + statement.len() - head.len();
        let close = open + head.len();
        let body_at = close - rest.len() + kind.end();
        let body = slice(rest, kind.end(), rest.len() - 1);
        for (name, declared) in undefined_prototypes(body, owner) {
            if !state.macros.contains(&name) && !brought_in(body, &name) {
                out.push(Method {
                    owner,
                    name,
                    open,
                    close,
                    template: template.is_some(),
                    declared: body_at + declared,
                });
            }
        }
    }
    out
}

fn undefined_prototypes(body: &str, owner: &str) -> Vec<(String, usize)> {
    let mut found: OrderedMap<String, Vec<usize>> = OrderedMap::new();
    let mut defined: HashSet<String> = HashSet::default();
    for (at, part) in split_statements(body) {
        let declared = at + part.len() - trim_space_start(part).len();
        let part = ACCESS_LABEL.sub(trim_space(part), |_, _| {});
        let Some((name, params)) = head_params(&part) else { continue };
        let tail = part.find('(').map_or("", |open| slice(&part, open + params.len() + 1, part.len()));
        if part.ends_with('}') || tail.contains('=') {
            defined.insert(name.to_string());
        } else if METHOD_TAIL.is_match(&part)
            && NOT_A_PROTOTYPE.match_(&part).is_none()
            && name != owner
            && name != "operator"
        {
            found.or_default(name.to_string()).push(declared);
        }
    }
    found
        .into_items()
        .filter(|(name, places)| places.len() == 1 && !defined.contains(name))
        .map(|(name, places)| (name, places[0]))
        .collect()
}

/// `using B::m;` could bring a base's definitions into the overload set.
fn brought_in(body: &str, name: &str) -> bool {
    body.contains("using") && Pattern::dynamic(format!(r"\busing\b[^;]*::\s*{name}\s*;"), Flags::NONE).is_match(body)
}

enum Target<'t> {
    This,
    Object(&'t str),
    Type(&'t str),
}

fn target(text: &str, at: usize) -> Option<Target<'_>> {
    let end = text[..at].trim_end_matches([' ', '\t', '\n']).len();
    let before = &text[..end];
    let named = |window_start: usize, end: usize, not_after: &[char]| {
        let window = trim_space_end(slice(text, window_start, end));
        let name = last_word(window);
        let start = window.len() - name.len();
        (starts_name(name) && !window[..start].ends_with(not_after)).then_some(name)
    };
    if before.ends_with('.') || before.ends_with("->") {
        let operator = if before.ends_with('.') { 1 } else { 2 };
        let receiver = named(chars_back(text, end - 1, 128), end - operator, &['.', '>', ':'])?;
        return Some(if receiver == "this" { Target::This } else { Target::Object(receiver) });
    }
    if before.ends_with("::") {
        return named(chars_back(text, end - 1, 129), end - 2, &[':', '>']).map(Target::Type);
    }
    (!before.ends_with([']', ')'])).then_some(Target::This)
}

fn assigns(body: &str, name: &str) -> bool {
    body.match_indices(name).any(|(at, _)| {
        !char_before(body, at).is_some_and(is_word_char)
            && byte_at(body, skip_space(body, at + name.len(), body.len())) == b'='
    })
}

fn is_instance(kind: &str, owner: &str) -> bool {
    let arguments = kind.strip_prefix(owner).and_then(|rest| rest.strip_prefix('<')?.strip_suffix('>'));
    arguments.is_some_and(|arguments| !arguments.contains(['<', '>']))
}

#[derive(Default)]
struct Qualifiers<'t> {
    named: HashMap<&'t str, Vec<usize>>,
    open: Vec<usize>,
}

impl Qualifiers<'_> {
    fn of(&self, name: &str) -> Vec<usize> {
        let mut sites = self.named.get(name).cloned().unwrap_or_default();
        sites.extend(&self.open);
        sites.sort_unstable();
        sites
    }
}

fn qualifiers<'t>(text: &'t Text, owners: &HashSet<&str>) -> HashMap<&'t str, Qualifiers<'t>> {
    let mut found: HashMap<&str, Qualifiers> = HashMap::default();
    for word in word_index(text).sites_of_all(text, owners.iter().copied()) {
        let after = skip_space(text, word.end(), text.len());
        if text[..word.start].ends_with(':') {
            continue;
        }
        if byte_at(text, after) == b'<' {
            found.entry(word.text).or_default().open.push(word.start);
        } else if text[after..].starts_with("::") {
            let start = skip_space(text, after + 2, text.len());
            let name = &text.as_str()[start..word_end(text, start)];
            found.entry(word.text).or_default().named.entry(name).or_default().push(word.start);
        }
    }
    found
}

fn defined_out_of_line(text: &str, sites: &[usize], owner: &str, name: &str) -> bool {
    let mut end = 0;
    for &at in sites {
        let Some(found) = (at >= end).then(|| qualified_end(text, at + owner.len(), name)).flatten() else { continue };
        end = found;
        let after = skip_space(text, end, text.len());
        if byte_at(text, after) != b'(' {
            return true;
        }
        let close = matching_bracket(text, after, b'(', b')', text.len()) + 1;
        if BODY_AFTER.match_at(text, close).is_some() || starts_initializers(text, close) {
            return true;
        }
        let before = trim_space_end(&text[chars_back(text, at, 64)..at]);
        let declares = before.chars().next_back().is_some_and(|c| is_word_char(c) || matches!(c, '>' | '*' | '&'));
        if declares && !matches!(last_word(before), "return" | "else" | "case" | "throw") {
            return true;
        }
    }
    false
}

fn starts_initializers(text: &str, at: usize) -> bool {
    match char_at(text, at) {
        Some(':') => byte_at(text, at + 1) != b':',
        Some(c) => is_space(c) && byte_at(text, at + c.len_utf8()) == b':',
        None => false,
    }
}

fn qualified_end(text: &str, at: usize, name: &str) -> Option<usize> {
    let size = text.len();
    let member = |at: usize| {
        let colons = skip_space(text, at, size);
        let start = skip_space(text, text[colons..].starts_with("::").then_some(colons + 2)?, size);
        (text[start..].starts_with(name) && word_end(text, start) == start + name.len()).then_some(start + name.len())
    };
    let open = skip_space(text, at, size);
    if byte_at(text, open) != b'<' {
        return member(at);
    }
    let stop = text[open..].find([';', '{', '}', '(', ')']).map_or(size, |k| open + k);
    text[open..stop].rmatch_indices('>').find_map(|(k, _)| member(open + k + 1))
}

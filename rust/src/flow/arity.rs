use std::cell::OnceCell;

use super::args::{arity_message, arity_of, arity_text, call_arity, call_arity_at, split_params, Arity};
use super::dead::{dead_code, in_default_argument, names_a_type};
use super::decls::{further_declarations, loop_scope_declarations};
use super::lambda::{lambda_definitions, lambda_shadows};
use super::offsets::{call_at, matching_bracket, own_name, paren_end, skip_space, skip_space_back};
use super::tables::{call_heads, tables, Body, Tables};
use super::words::word_index;
use crate::base::opinion::{no_function_takes, takes_anything};
use crate::base::{
    byte_at, closing_brace, closing_paren, declaration_type, has_entry_point, innermost, is_space, scopes_of,
    statement_start, trim_space, type_heads, word_end, BraceScope, Finding, HashMap, HashSet, ScopeKind, Shared, State,
    Text, Unit, IDENT, PARAM_DECL,
};
use crate::names::{declares, enclosing, in_assigned_index, in_unread_initializer, name_role, Role};

pub const UNCHECKED: &str = " - the compiler does not count them, because the function returns several values";

type Intervals<'t> = HashMap<&'t str, Vec<(usize, usize)>>;

fn local_lambda_shadows(text: &Text, start: usize, end: usize) -> Intervals<'_> {
    let mut initializers: HashMap<usize, usize> = HashMap::default();
    for lambda in lambda_definitions(text, start + 1, end) {
        let after = skip_space(text, lambda.stop + 1, end);
        if after < end && matches!(byte_at(text, after), b';' | b',') {
            initializers.insert(lambda.start, after);
        }
    }
    let mut shadows = Intervals::default();
    if initializers.is_empty() {
        return shadows;
    }
    let binding = |name: &str, at: usize| {
        let equal = skip_space(text, at + name.len(), end);
        if equal < end && byte_at(text, equal) == b'=' {
            initializers.get(&skip_space(text, equal + 1, end)).copied()
        } else {
            None
        }
    };
    for decl in loop_scope_declarations(text, start + 1, end, None) {
        let name = &text[decl.name.0..decl.name.1];
        if let Some(begin) = binding(name, decl.name.0) {
            shadows.entry(name).or_default().push((begin, decl.closed));
        }
    }
    let mut blocks: Vec<Vec<(&str, usize)>> = Vec::new();
    for at in memchr::memchr3_iter(b'{', b'}', b';', &text.as_bytes()[start..=end]).map(|i| start + i) {
        match byte_at(text, at) {
            b'{' => blocks.push(Vec::new()),
            b'}' => {
                for (name, begin) in blocks.pop().unwrap_or_default() {
                    shadows.entry(name).or_default().push((begin, at));
                }
                if blocks.is_empty() {
                    break;
                }
            }
            _ => {}
        }
        let Some(decl) = PARAM_DECL.match_in(text, at + 1, end).filter(|decl| declaration_type(decl, |_| false)) else {
            continue;
        };
        let first = decl.name_span("name").map(|(a, b)| (&text[a..b], a));
        for (name, at) in first.into_iter().chain(further_declarations(text, decl.end())) {
            if let (Some(begin), Some(block)) = (binding(name, at), blocks.last_mut()) {
                block.push((name, begin));
            }
        }
    }
    shadows
}

fn void_functions<'s>(text: &str, tables: &'s Tables) -> HashSet<&'s str> {
    let only_void = |sigs: &[Vec<String>]| matches!(sigs, [params] if matches!(&params[..], [one] if one == "void"));
    let mut uses: HashMap<&str, i64> =
        tables.sigs.iter().filter(|(_, sigs)| only_void(sigs)).map(|(name, _)| (name.as_str(), 0)).collect();
    if uses.is_empty() {
        return HashSet::default();
    }
    for word in IDENT.find_iter(text) {
        if let Some(count) = uses.get_mut(word.as_str()) {
            *count += 1;
        }
    }
    for (start, end, _) in call_heads(text, is_space) {
        let before = skip_space_back(text, start);
        if before > 0 && matches!(byte_at(text, before - 1), b';' | b'{' | b'}') {
            if let Some(count) = uses.get_mut(&text[start..end]) {
                *count -= 1;
            }
        }
    }
    uses.into_iter().filter(|&(_, count)| count == 1).map(|(name, _)| name).collect()
}

fn has_parameter(text: &str, body: &Body, name: &str) -> bool {
    let start = text[body.head..].find('(').map_or(0, |i| body.head + i + 1);
    split_params(&text[start..paren_end(text, start)], true, false)
        .into_iter()
        .any(|part| PARAM_DECL.match_(part).is_some_and(|m| m.name("name") == Some(name)))
}

fn all_literals(args: &str) -> bool {
    !args.contains(|c: char| {
        c == '_' || c.is_alphabetic() && !matches!(c, 'x' | 'X' | 'f' | 'F' | 'u' | 'U' | 'l' | 'L')
    })
}

fn in_parameters(unit: &Unit, at: usize) -> bool {
    let text = unit.text.as_str();
    let indirect = |open| {
        let close = closing_paren(&unit.text, open);
        let before = text[open + 1..at].trim_end();
        before.strip_suffix("const").unwrap_or(before).trim_end().ends_with(['*', '&'])
            && matches!(byte_at(text, skip_space(text, close + 1, text.len())), b'(' | b'[')
    };
    enclosing(unit, at).is_some_and(|open| byte_at(text, open) == b'(' && !indirect(open))
}

pub fn visible_everywhere(unit: &Unit, name: &str, site: usize) -> bool {
    let scopes = scopes_of(&unit.text);
    if name_role(unit, site, name.len()) != Role::Binding {
        return true;
    }
    let mut scope = innermost(scopes, site);
    if in_parameters(unit, site) && scope.is_none_or(|k| scopes[k].kind != ScopeKind::Block) {
        return false;
    }
    while let Some(k) = scope.filter(|&k| scopes[k].kind == ScopeKind::Namespace && scopes[k].name.is_none()) {
        scope = scopes[k].parent;
    }
    scope.is_none_or(|k| scopes[k].kind == ScopeKind::Enum)
}

#[derive(Default)]
struct Rivals {
    inner: Vec<(usize, usize)>,
    members: HashMap<usize, Sites>,
    free: Vec<(Option<Arity>, Sites)>,
}

struct Sites {
    first: usize,
    is_only: bool,
}

impl Sites {
    fn has_other(&self, at: usize) -> bool {
        self.first != at || !self.is_only
    }

    fn add(known: Option<&mut Sites>, site: usize) -> Option<Sites> {
        match known {
            Some(known) => known.is_only = false,
            None => return Some(Sites { first: site, is_only: true }),
        }
        None
    }
}

impl Rivals {
    fn of(unit: &Unit, scopes: &[BraceScope], name: &str) -> Rivals {
        let (source, text) = (&unit.text, unit.text.as_str());
        let mut out = Rivals::default();
        for site in word_index(source).sites(name).filter(|&site| declares(unit, site, name.len())) {
            let scope = innermost(scopes, site);
            if in_parameters(unit, site) && scope.is_none_or(|k| scopes[k].kind != ScopeKind::Block) {
                let close = enclosing(unit, site).map_or(text.len(), |open| closing_paren(source, open));
                let head = &text[close.min(text.len())..];
                if let Some(body) = head.find([';', '{']).map(|i| close + i).filter(|&at| byte_at(text, at) == b'{') {
                    out.add_inner(site, closing_brace(source, body));
                }
                continue;
            }
            let Some(k) = scope else { continue };
            let is_friend = || text[statement_start(source, site)..site].split(is_space).any(|word| word == "friend");
            match scopes[k].kind {
                ScopeKind::Block => out.add_inner(site, scopes[k].close),
                ScopeKind::Type if !is_friend() => {
                    if let Some(new) = Sites::add(out.members.get_mut(&k), site) {
                        out.members.insert(k, new);
                    }
                }
                ScopeKind::Type | ScopeKind::Namespace => {
                    let arity = call_at(text, site + name.len())
                        .map(|open| arity_of(&text[open..closing_paren(source, open - 1)]));
                    let known = out.free.iter_mut().find(|one| one.0 == arity).map(|one| &mut one.1);
                    if let Some(new) = Sites::add(known, site) {
                        out.free.push((arity, new));
                    }
                }
                ScopeKind::Enum => {}
            }
        }
        out
    }

    fn add_inner(&mut self, site: usize, end: usize) {
        let furthest = self.inner.last().map_or(end, |last| last.1.max(end));
        self.inner.push((site, furthest));
    }

    fn is_inside(&self, at: usize) -> bool {
        let k = self.inner.partition_point(|one| one.0 < at);
        k > 0 && at < self.inner[k - 1].1
    }
}

struct HasUsing(bool);

pub fn rebound(unit: &Unit, state: &State, name: &str, at: usize) -> bool {
    let (source, text) = (&unit.text, unit.text.as_str());
    let scopes = scopes_of(source);
    let rivals = unit.per_name::<Rivals, _>(name, || Shared::new(Rivals::of(unit, scopes, name)));
    if rivals.is_inside(at) {
        return true;
    }
    if rivals.members.is_empty() && rivals.free.is_empty() {
        return false;
    }
    let chain = |at: usize| std::iter::successors(innermost(scopes, at), |&k| scopes[k].parent);
    let kind = |k: usize| scopes[k].kind;
    let in_initializers = || {
        let start = statement_start(source, at);
        let mut colons = text[start..at].match_indices(':').map(|(k, _)| start + k);
        let is_single = |k: usize| byte_at(text, k + 1) != b':' && text[..k].trim_end().ends_with(')');
        text[start..at].contains("::") && colons.any(is_single)
    };
    let out_of_line = tables(unit, state)
        .last_body_around(at)
        .is_some_and(|body| text[..skip_space_back(text, body.head)].ends_with("::"))
        || in_initializers();
    let derived = |k: usize| text[statement_start(source, scopes[k].open)..scopes[k].open].contains(':');
    let is_member = rivals.members.values().any(|sites| sites.has_other(at))
        && (out_of_line
            || chain(at)
                .filter(|&k| kind(k) == ScopeKind::Type)
                .any(|k| rivals.members.get(&k).is_some_and(|sites| sites.has_other(at)) || derived(k)));
    if is_member || rivals.free.is_empty() {
        return is_member;
    }
    let args = call_at(text, at + name.len()).map_or("", |open| &text[open..closing_paren(source, open - 1)]);
    let count = call_arity(args);
    let is_open = out_of_line
        || chain(at).any(|k| kind(k) == ScopeKind::Namespace)
        || unit.cached(|| HasUsing(text.contains("using"))).0;
    rivals.free.iter().filter(|(_, sites)| sites.has_other(at)).any(|(arity, _)| match *arity {
        None => is_open,
        Some((low, high)) => {
            let taken = high.is_none_or(|high| count.0 <= high) && count.1.is_none_or(|most| most >= low);
            taken && (is_open || !all_literals(args))
        }
    })
}

/// The compiler never compares the arguments in `one()[0] = 1;`.
pub fn is_left_of_an_assigned_index(text: &Text, name_end: usize) -> bool {
    let (mut at, mut last) = (name_end, b' ');
    loop {
        at = skip_space(text, at, text.len());
        match byte_at(text, at) {
            b'[' => {
                at = matching_bracket(text, at, b'[', b']', text.len()) + 1;
                last = b']';
            }
            b'(' => {
                at = closing_paren(text, at) + 1;
                last = b')';
            }
            b')' => at += 1,
            b'.' => {
                at = word_end(text, skip_space(text, at + 1, text.len()));
                last = b'.';
            }
            b'-' if byte_at(text, at + 1) == b'>' => {
                at = word_end(text, skip_space(text, at + 2, text.len()));
                last = b'.';
            }
            b'=' => return last == b']' && byte_at(text, at + 1) != b'=',
            _ => return false,
        }
    }
}

pub fn rule_arity(unit: &Unit, state: &State) -> Vec<Finding> {
    let tables = tables(unit, state);
    let (source, text): (&Text, &str) = (&unit.text, &unit.text);
    let voids = void_functions(text, tables);
    let types = OnceCell::new();
    let type_names =
        || type_heads(source).iter().map(|head| &text[head.name.0..head.name.1]).collect::<HashSet<&str>>();
    let mut local_shadows: HashMap<usize, Intervals> = HashMap::default();
    let mut seen: HashSet<(Shared<str>, usize, &str, String)> = HashSet::default();
    let mut out = Vec::new();
    for (start, end, paren) in call_heads(text, |c| matches!(c, ' ' | '\t' | '\n')) {
        let name = &text[start..end];
        let Some(counts) = tables.arity.get(name) else {
            continue;
        };
        let void = voids.contains(name);
        let counts: &[Arity] = if void { &[(0, Some(0))] } else { counts };
        debug_assert_eq!(call_at(text, end), Some(paren + 1));
        let close = closing_paren(source, paren);
        let args = &text[paren + 1..close];
        let (fewest, most) = call_arity_at(source, paren + 1, close);
        if counts.iter().any(|&(lo, hi)| hi.is_none_or(|hi| fewest <= hi) && most.is_none_or(|most| most >= lo))
            || tables.methods.contains(name)
            || state.api.contains(name)
            || !own_name(text, start, end)
            || (void && trim_space(args) == "void")
            || tables.bodies.binary_search_by_key(&start, |body| body.head).is_ok()
            || lambda_shadows(source, name, start, false)
            || names_a_type(source, paren)
            || declares(unit, start, name.len())
            || !dead_code(unit, state).checks_counts(start)
            || in_default_argument(unit, start)
            || in_assigned_index(unit, start)
            || is_left_of_an_assigned_index(source, end)
            || types.get_or_init(type_names).contains(name)
            || in_unread_initializer(unit, start)
            || text[..start].trim_end().ends_with('~')
            || rebound(unit, state, name, start)
        {
            continue;
        }
        if let Some(body) = tables.body_around(start) {
            if has_parameter(text, body, name) {
                continue;
            }
            let shadows =
                local_shadows.entry(body.start).or_insert_with(|| local_lambda_shadows(source, body.start, body.end));
            if shadows.get(name).is_some_and(|found| found.iter().any(|&(a, b)| a < start && start < b)) {
                continue;
            }
        }
        if !no_function_takes(unit, start, (fewest, most)) {
            continue;
        }
        let (file, line) = unit.at(unit.line_of(start));
        let got = arity_text(fewest, most);
        if !seen.insert((Shared::clone(file), line, name, got.clone())) {
            continue;
        }
        let mut message = arity_message(name, counts, &got);
        if let (1, Some([first, ..])) = (counts.len(), state.file_scope.get(name).map(Vec::as_slice)) {
            message += &format!(" (declared at {}:{})", first.file, first.line);
        }
        let is_unchecked = takes_anything(unit, start);
        if is_unchecked {
            message += UNCHECKED;
        }
        out.push(Finding::new("arity", file, line, message).with_advisory(is_unchecked || !has_entry_point(unit)));
    }
    out
}

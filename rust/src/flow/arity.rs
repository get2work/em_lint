use super::args::{arity_message, arity_of, arity_text, call_arity, split_params, Arity};
use super::dead::{dead_code, in_default_argument, names_a_type};
use super::decls::{further_declarations, loop_scope_declarations};
use super::lambda::{lambda_definitions, lambda_shadows};
use super::offsets::{call_at, matching_bracket, own_name, paren_end, skip_space, skip_space_back};
use super::tables::{call_heads, tables, Body, Tables};
use super::words::word_index;
use crate::base::opinion::no_function_takes;
use crate::base::{
    brace_scopes, byte_at, closing_paren, declaration_type, has_entry_point, innermost, is_space, py_strip, type_heads,
    word_end, BraceScope, Finding, HashMap, HashSet, ScopeKind, Shared, State, Text, Unit, IDENT, PARAM_DECL,
};
use crate::names::{declares, enclosing, in_assigned_index, in_unread_initializer, name_role, Role};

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

struct Scopes(Vec<BraceScope>);

fn all_literals(args: &str) -> bool {
    !args.contains(|c: char| {
        c == '_' || c.is_alphabetic() && !matches!(c, 'x' | 'X' | 'f' | 'F' | 'u' | 'U' | 'l' | 'L')
    })
}

fn in_parameters(unit: &Unit, at: usize) -> bool {
    let text = unit.text.as_str();
    let indirect = |open| {
        let close = paren_end(text, open + 1);
        let before = text[open + 1..at].trim_end();
        before.strip_suffix("const").unwrap_or(before).trim_end().ends_with(['*', '&'])
            && matches!(byte_at(text, skip_space(text, close + 1, text.len())), b'(' | b'[')
    };
    enclosing(unit, at).is_some_and(|open| byte_at(text, open) == b'(' && !indirect(open))
}

pub fn visible_everywhere(unit: &Unit, name: &str, site: usize) -> bool {
    let scopes = &unit.cached(|| Scopes(brace_scopes(&unit.text))).0;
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

pub fn rebound(unit: &Unit, state: &State, name: &str, at: usize) -> bool {
    let text = unit.text.as_str();
    let scopes = &unit.cached(|| Scopes(brace_scopes(text))).0;
    let chain = |at: usize| std::iter::successors(innermost(scopes, at), |&k| scopes[k].parent);
    let kind = |k: usize| scopes[k].kind;
    let body = |at: usize| tables(unit, state).bodies.iter().rev().find(|body| body.start < at && at < body.end);
    let args = call_at(text, at + name.len()).map_or("", |open| &text[open..paren_end(text, open)]);
    let count = call_arity(args);
    let in_initializers = || {
        let start = text[..at].rfind([';', '{', '}']).map_or(0, |k| k + 1);
        let mut colons = text[start..at].match_indices(':').map(|(k, _)| start + k);
        let is_single = |k: usize| byte_at(text, k + 1) != b':' && text[..k].trim_end().ends_with(')');
        text[start..at].contains("::") && colons.any(is_single)
    };
    let out_of_line =
        body(at).is_some_and(|body| text[..skip_space_back(text, body.head)].ends_with("::")) || in_initializers();
    let derived = |k: usize| {
        let head = &text[..scopes[k].open];
        head[head.rfind([';', '{', '}']).map_or(0, |i| i + 1)..].contains(':')
    };
    let in_type = |owner: usize| {
        let mut types = chain(at).filter(|&k| kind(k) == ScopeKind::Type);
        out_of_line || types.any(|k| k == owner || derived(k))
    };
    let in_namespace = out_of_line || chain(at).any(|k| kind(k) == ScopeKind::Namespace);
    let sites = word_index(&unit.text).sites(name);
    sites.filter(|&site| site != at && declares(unit, site, name.len())).any(|site| {
        let scope = innermost(scopes, site);
        if in_parameters(unit, site) && scope.is_none_or(|k| kind(k) != ScopeKind::Block) {
            let close = enclosing(unit, site).map_or(text.len(), |open| paren_end(text, open + 1));
            let head = &text[close.min(text.len())..];
            return site < at
                && head.find([';', '{']).is_some_and(|i| {
                    let body = close + i;
                    byte_at(text, body) == b'{' && at < matching_bracket(text, body, b'{', b'}', text.len())
                });
        }
        let Some(k) = scope else { return false };
        let friend = || {
            let before = &text[..site];
            let statement = &before[before.rfind([';', '{', '}']).map_or(0, |i| i + 1)..];
            statement.split(is_space).any(|word| word == "friend")
        };
        let fits = || {
            let Some(open) = call_at(text, site + name.len()) else {
                return in_namespace || text.contains("using");
            };
            let (low, high) = arity_of(&text[open..paren_end(text, open)]);
            let found_by_arguments = !all_literals(args) || in_namespace || text.contains("using");
            let taken = high.is_none_or(|high| count.0 <= high) && count.1.is_none_or(|most| most >= low);
            taken && found_by_arguments
        };
        match kind(k) {
            ScopeKind::Block => site < at && scopes[k].open < at && at < scopes[k].close,
            ScopeKind::Type if friend() => fits(),
            ScopeKind::Type => in_type(k),
            ScopeKind::Namespace => fits(),
            ScopeKind::Enum => false,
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
        let args = &text[paren + 1..paren_end(text, paren + 1)];
        let (fewest, most) = call_arity(args);
        if counts.iter().any(|&(lo, hi)| hi.is_none_or(|hi| fewest <= hi) && most.is_none_or(|most| most >= lo))
            || tables.methods.contains(name)
            || state.api.contains(name)
            || !own_name(text, start, end)
            || (void && py_strip(args) == "void")
            || tables.bodies.binary_search_by_key(&start, |body| body.head).is_ok()
            || lambda_shadows(source, name, start, false)
            || names_a_type(text, paren)
            || declares(unit, start, name.len())
            || !dead_code(unit, state).checks_counts(start)
            || in_default_argument(unit, start)
            || in_assigned_index(unit, start)
            || is_left_of_an_assigned_index(source, end)
            || type_heads(source).iter().any(|head| &text[head.name.0..head.name.1] == name)
            || in_unread_initializer(unit, start)
            || text[..start].trim_end().ends_with('~')
            || rebound(unit, state, name, start)
        {
            continue;
        }
        let inside = tables.bodies.iter().filter(|body| body.start < start && start < body.end);
        if let Some(body) = inside.min_by_key(|body| body.end - body.start) {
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
        out.push(Finding::new("arity", file, line, message).with_advisory(!has_entry_point(unit)));
    }
    out
}

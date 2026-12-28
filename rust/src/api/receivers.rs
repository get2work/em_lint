use std::borrow::Cow;
use std::collections::BTreeSet;

use super::catalog::{FUNCTIONS, METHODS};
use super::patterns::{
    ANY_IMPORT, BINDINGS, CAPTURE_END, DECLTYPE_HEAD, DECLTYPE_NAME, FACTORY, LOCAL_IMPORT, MACRO, RECEIVER_DECL,
    RECEIVER_UNSAFE, STD_CONSTRUCTOR, TYPE_ALIAS, TYPE_SHADOW, USING_NAME, USING_NAMESPACE,
};
use super::table::{function, has_methods, method, Arity, Function, Method};
use super::text::{
    accesses, balanced_arguments, call_heads, clear_receiver_args, joined_names, looks_like_declaration, member_bounds,
    names_in, own_api_name, qualified_name, range_intersects, Access,
};
use crate::base::{
    byte_at, trim_space_end, trim_space_start, word_start, HashMap, HashSet, Match, State, Text, TextIndex, Unit,
    BRACKET, CALL_HEAD, FUNC_DEF, IDENT, LAMBDA_BODY_TAIL, NOT_A_TYPE, PLAIN_DECLARATORS, SEPARATOR_BRACE_OR_SEMICOLON,
};
use crate::flow::{
    first_word, further_declarations, matching_bracket, param_spans, paren_end, parse_flow_statement, skip_space,
    split_params, tables, Body,
};
use crate::syntax::discarded_possible;

pub(super) struct Shadows<'a> {
    pub known: &'a HashSet<String>,
    pub more: HashSet<&'a str>,
}

impl Shadows<'_> {
    pub fn contains(&self, name: &str) -> bool {
        self.known.contains(name) || self.more.contains(name)
    }
}

pub(super) fn defined_macros(text: &str) -> HashSet<&str> {
    if !text.contains("define") {
        return HashSet::default();
    }
    MACRO.find_iter(text).filter_map(|m| m.get(1)).collect()
}

pub(super) fn control_heads(text: &str, from: usize, to: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
    memchr::memchr_iter(b'(', &text.as_bytes()[from..to]).filter_map(move |at| {
        let end = trim_space_end(&text[..from + at]).len();
        let start = word_start(text, end);
        let control = matches!(&text[start..end], "for" | "catch" | "if" | "while" | "switch");
        (control && start >= from).then_some((start, from + at + 1))
    })
}

pub(super) fn type_shadows(text: &str) -> impl Iterator<Item = &str> {
    let mut starts: Vec<usize> =
        SHADOW_WORDS.iter().flat_map(|word| memchr::memmem::find_iter(text.as_bytes(), word)).collect();
    starts.sort_unstable();
    let mut free = 0;
    starts.into_iter().filter_map(move |at| {
        let m = TYPE_SHADOW.match_at(text, at).filter(|_| at >= free)?;
        free = m.end();
        (1..=4).find_map(|group| m.get(group))
    })
}

const SHADOW_WORDS: &[&str] = &["struct", "class", "enum", "union", "typename", "namespace", "using", "typedef"];

struct ReceiverTypes<'a> {
    blocked: HashMap<&'a str, usize>,
    namespaces: BTreeSet<String>,
    named: HashMap<&'a str, BTreeSet<String>>,
    aliases: HashMap<&'a str, String>,
    defined: HashSet<String>,
    safe_imports: bool,
    macros: &'a HashSet<&'a str>,
    shadows: &'a Shadows<'a>,
}

impl<'a> ReceiverTypes<'a> {
    fn new(unit: &'a Unit, bodies: &[Body], macros: &'a HashSet<&'a str>, shadows: &'a Shadows<'a>) -> Self {
        let text: &str = &unit.text;
        let terminals: HashSet<&str> = FUNCTIONS
            .iter()
            .filter(|one| one.result.is_some())
            .map(|one| one.name.rsplit("::").next().unwrap_or(one.name))
            .collect();
        let mut found = ReceiverTypes {
            blocked: HashMap::default(),
            namespaces: BTreeSet::new(),
            named: HashMap::default(),
            aliases: HashMap::default(),
            defined: bodies
                .iter()
                .filter(|body| terminals.contains(body.name.as_str()))
                .map(|body| qualified_name(text, body.head, &body.name).0)
                .collect(),
            safe_imports: false,
            macros,
            shadows,
        };
        for name in type_shadows(text) {
            *found.blocked.entry(name).or_default() += 1;
        }
        let mut count = 0;
        for (_, statement) in unit.statements() {
            if trim_space_start(statement).starts_with("using") {
                if let Some(m) = USING_NAMESPACE.fullmatch(statement) {
                    found.namespaces.insert(joined_names(&m[1]));
                    count += 1;
                    continue;
                }
                if let Some(m) = USING_NAME.fullmatch(statement) {
                    if let Some(name) = m.get(2) {
                        found.named.entry(name).or_default().insert(joined_names(&m[1]));
                    }
                    count += 1;
                    continue;
                }
                if let Some(m) = TYPE_ALIAS.fullmatch(statement) {
                    if let (true, Some(alias)) = (clear_receiver_args(m.name("args")), m.get(1)) {
                        found.aliases.insert(alias, joined_names(&m[2]));
                    }
                    continue;
                }
            }
            if trim_space_end(statement).ends_with(')') {
                if let Some((start, end)) = call_heads(statement).next() {
                    let name = &statement[start..end];
                    if terminals.contains(name) {
                        found.defined.insert(qualified_name(statement, start, name).0);
                    }
                }
            }
        }
        found.safe_imports = found.namespaces.len() <= 1 && count == ANY_IMPORT.find_iter(text).count();
        if !found.safe_imports {
            for m in LOCAL_IMPORT.find_iter(text) {
                if let Some(name) = m.get(1) {
                    *found.blocked.entry(name).or_default() += 1;
                }
            }
        }
        found
    }

    fn hidden(&self, key: &str) -> bool {
        let mut parts = key.split("::");
        self.blocked.contains_key(parts.next().unwrap_or(""))
            || (!self.macros.is_empty() && key.split("::").any(|part| self.macros.contains(part)))
    }

    fn visible<T>(
        &self,
        spelling: &str,
        shadowed: impl Fn(&str) -> bool,
        find: impl Fn(&str) -> Option<T>,
    ) -> Option<T> {
        let qualified = |namespace: &String| format!("{namespace}::{spelling}");
        if let Some(found) = find(spelling) {
            let clear = spelling.contains("::")
                || (!shadowed(spelling)
                    && !self.named.contains_key(spelling)
                    && !self.namespaces.iter().any(|namespace| find(&qualified(namespace)).is_some()));
            return (clear && !self.hidden(spelling)).then_some(found);
        }
        if !self.safe_imports || self.blocked.contains_key(spelling) || shadowed(spelling) {
            return None;
        }
        let mut choices = self.named.get(spelling).cloned().unwrap_or_default();
        choices.extend(self.namespaces.iter().map(qualified));
        let key = choices.pop_first().filter(|key| choices.is_empty() && key.contains("::") && !self.hidden(key))?;
        find(&key)
    }

    fn catalogued(&self, spelling: &str) -> Option<&'static str> {
        self.visible(spelling, |_| false, owner_of)
    }

    fn receiver(&self, spelling: &str) -> Option<&'static str> {
        self.catalogued(spelling).or_else(|| {
            let target = self.aliases.get(spelling)?;
            let plain = !self.aliases.contains_key(target.as_str())
                && self.blocked.get(spelling) == Some(&1)
                && !self.macros.contains(spelling)
                && !self.named.contains_key(spelling)
                && !has_methods(spelling);
            if plain {
                self.catalogued(target)
            } else {
                None
            }
        })
    }

    fn factory(&self, spelling: &str) -> Option<(&'static str, &'static [Arity])> {
        let found: &Function = self.visible(spelling, |name| self.shadows.contains(name), function)?;
        let result = found.result?;
        (!self.defined.contains(found.name) && self.receiver(result).is_some()).then_some((result, found.ranges))
    }
}

fn owner_of(name: &str) -> Option<&'static str> {
    let k = METHODS.partition_point(|one| one.owner < name);
    METHODS.get(k).map(|one| one.owner).filter(|owner| *owner == name)
}

struct LocalDecl<'t> {
    name: &'t str,
    at: usize,
    end: usize,
    typed: Option<Match<'t>>,
}

impl<'t> LocalDecl<'t> {
    fn new(m: Match<'t>, typed: bool) -> Option<LocalDecl<'t>> {
        let (at, _) = m.name_span("name")?;
        Some(LocalDecl { name: m.name("name")?, at, end: m.end(), typed: typed.then_some(m) })
    }
}

fn local_decl(text: &str, start: usize, end: usize) -> Option<LocalDecl<'_>> {
    if let Some(m) = RECEIVER_DECL.match_in(text, start, end) {
        if &m["type"] == "auto" || !NOT_A_TYPE.contains(&m["type"]) {
            return LocalDecl::new(m, true);
        }
    }
    let head = DECLTYPE_HEAD.match_in(text, start, end)?;
    let close = matching_bracket(text, head.end() - 1, b'(', b')', end);
    if close >= end {
        return None;
    }
    LocalDecl::new(DECLTYPE_NAME.match_in(text, close + 1, end)?, false)
}

fn is_indirect(decl: &Match, text: &str) -> bool {
    decl["ref"].contains('*') || matches!(byte_at(text, decl.end()), b'[' | b'(')
}

fn receiver_type(
    decl: &Match,
    text: &Text,
    end: usize,
    types: &ReceiverTypes,
    factories: bool,
) -> Option<&'static str> {
    let args = decl.name("args");
    if is_indirect(decl, text) || !clear_receiver_args(args) {
        return None;
    }
    let kind = joined_names(&decl["type"]);
    if kind != "auto" {
        return types.receiver(&kind);
    }
    if !factories || args.is_some() || types.macros.contains("auto") {
        return None;
    }
    let call = FACTORY.match_in(text, decl.end(), end)?;
    let (owner, ranges) = types.factory(&joined_names(&call[1]))?;
    let close = paren_end(text, call.end());
    if close >= end || byte_at(text, skip_space(text, close + 1, end)) != b';' {
        return None;
    }
    let bounds = member_bounds(text, call.end(), close, types.macros)?;
    ranges.iter().any(|&range| range_intersects(bounds, range)).then_some(owner)
}

struct MemberView(Option<Text>);

impl TextIndex for MemberView {
    fn build(text: &Text) -> MemberView {
        if !text.contains('#') {
            return MemberView(None);
        }
        let mut view = String::with_capacity(text.len());
        let (mut continued, mut brackets) = (false, false);
        for (i, line) in text.split('\n').enumerate() {
            if i > 0 {
                view.push('\n');
            }
            if continued || trim_space_start(line).starts_with('#') {
                brackets = brackets || BRACKET.is_match(line);
                view.extend(std::iter::repeat_n(' ', line.len()));
                continued = trim_space_end(line).ends_with('\\');
            } else {
                view.push_str(line);
                continued = false;
            }
        }
        MemberView(Some(if brackets { Text::new(view) } else { Text::with_brackets_of(view, text) }))
    }
}

fn member_text(unit: &Unit) -> &Text {
    unit.text.index::<MemberView>().0.as_ref().unwrap_or(&unit.text)
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Step {
    Leave,
    Enter,
    Bind,
    Invoke,
}

struct Event<'t> {
    at: usize,
    step: Step,
    name: &'t str,
    owner: Option<&'static str>,
    member: &'t str,
    member_at: usize,
}

impl<'t> Event<'t> {
    fn new(at: usize, step: Step) -> Event<'t> {
        Event { at, step, name: "", owner: None, member: "", member_at: 0 }
    }

    fn bind(at: usize, name: &'t str, owner: Option<&'static str>) -> Event<'t> {
        Event { name, owner, ..Event::new(at, Step::Bind) }
    }

    fn invoke(call: Access, text: &'t str) -> Event<'t> {
        let (name, member) = (call.object(text), call.member(text));
        Event { name, member, member_at: call.method, ..Event::new(call.start, Step::Invoke) }
    }
}

type Scope<'t> = HashMap<&'t str, Option<&'static str>>;

fn bind<'t>(scope: &mut Scope<'t>, name: &'t str, owner: Option<&'static str>) {
    scope.entry(name).and_modify(|known| *known = None).or_insert(owner);
}

pub(super) type Sites = HashMap<usize, &'static Method>;

pub(super) fn member_sites<'a>(
    unit: &'a Unit,
    bodies: &[Body],
    macros: &'a HashSet<&'a str>,
    shadows: &'a Shadows<'a>,
) -> Sites {
    let methods: HashSet<&str> = METHODS.iter().map(|one| one.name).filter(|name| !macros.contains(name)).collect();
    let source = member_text(unit);
    let text: &str = source;
    let (mut sites, mut types) = (Sites::default(), None);
    for body in bodies {
        let (start, end) = (body.start, body.end);
        let calls: Vec<Access> = accesses(text, start + 1, end, true)
            .filter(|call| {
                methods.contains(call.member(text))
                    && !macros.contains(call.object(text))
                    && own_api_name(text, call.start, call.name_end)
                    && !looks_like_declaration(text, unit.starts[unit.line_of(call.start)], call.start)
            })
            .collect();
        if calls.is_empty() || !balanced_arguments(&text[start..=end]) {
            continue;
        }
        let Some(opening) = text.get(body.head..start).and_then(|head| head.find('(')) else {
            continue;
        };
        let opening = body.head + opening + 1;
        let types: &ReceiverTypes = types.get_or_insert_with(|| ReceiverTypes::new(unit, bodies, macros, shadows));
        let targets: HashSet<&str> = calls.iter().map(|call| call.object(text)).collect();
        let mut parameters = Scope::default();
        for part in split_params(&text[opening..paren_end(text, opening)], true, false) {
            if let Some(decl) = RECEIVER_DECL.match_(part) {
                if let Some(name) = decl.name("name").filter(|name| targets.contains(name)) {
                    bind(&mut parameters, name, receiver_type(&decl, &Text::new(part), part.len(), types, false));
                }
            }
        }
        let mut events: Vec<Event> = calls.iter().map(|&call| Event::invoke(call, text)).collect();
        declaration_events(source, body, &targets, types, &mut events);
        control_events(source, body, &targets, &mut events);
        barrier_events(text, body, macros, &mut events);
        // Stable: declarations of one name at one offset keep the order in which they were found.
        events.sort_by_key(|event| (event.at, event.step));
        run_events(events, parameters, &mut sites);
    }
    sites
}

fn declaration_events<'t>(
    source: &'t Text,
    body: &Body,
    targets: &HashSet<&str>,
    types: &ReceiverTypes,
    events: &mut Vec<Event<'t>>,
) {
    let (text, start, end): (&str, _, _) = (source, body.start, body.end);
    for token in SEPARATOR_BRACE_OR_SEMICOLON.find_iter_in(text, start, end) {
        if token.start() != start && token.byte() != b';' {
            events.push(Event::new(token.start(), if token.byte() == b'{' { Step::Enter } else { Step::Leave }));
        }
        let Some(decl) = local_decl(text, token.end(), end) else {
            continue;
        };
        if targets.contains(decl.name) {
            let owner = decl.typed.as_ref().and_then(|typed| receiver_type(typed, source, end, types, true));
            events.push(Event::bind(decl.at, decl.name, owner));
        }
        if byte_at(text, decl.end) != b';' {
            for (extra, at) in further_declarations(source, decl.end) {
                if targets.contains(extra) && at < end {
                    events.push(Event::bind(at, extra, None));
                }
            }
        }
    }
    for binding in BINDINGS.find_iter_in(text, start, end) {
        let listed = binding.get(1).filter(|names| !names.is_empty()).or_else(|| binding.get(2)).unwrap_or("");
        for name in names_in(listed).filter(|name| targets.contains(name)) {
            events.push(Event::bind(binding.start(), name, None));
        }
    }
}

fn control_events<'t>(source: &'t Text, body: &Body, targets: &HashSet<&str>, events: &mut Vec<Event<'t>>) {
    let (text, end): (&str, _) = (source, body.end);
    for (start, inside) in control_heads(text, body.start, end) {
        let Some(decl) = local_decl(text, inside, end) else {
            continue;
        };
        let close = paren_end(text, inside);
        let mut names = vec![decl.name];
        if decl.end < close {
            let further = further_declarations(source, decl.end).into_iter();
            names.extend(further.filter(|&(_, at)| at < close).map(|(name, _)| name));
        }
        if !names.iter().any(|name| targets.contains(name)) {
            continue;
        }
        let first = if text[start..].starts_with("catch") { close + 1 } else { start };
        let stop = parse_flow_statement(source, first, end, 0, false).next;
        events.extend([Event::new(start, Step::Enter), Event::new(stop, Step::Leave)]);
        events.extend(names.into_iter().map(|name| Event::bind(decl.at, name, None)));
    }
}

fn barrier_events<'t>(text: &'t str, body: &Body, macros: &HashSet<&str>, events: &mut Vec<Event<'t>>) {
    let end = body.end;
    // An unnamed binding ends every lookup: a capture or a macro may rename whatever is outside.
    for capture in CAPTURE_END.find_iter_in(text, body.start + 1, end) {
        let mut tail = capture.end();
        if tail < end && byte_at(text, tail) == b'(' {
            tail = matching_bracket(text, tail, b'(', b')', end) + 1;
        }
        if tail < end {
            let left = LAMBDA_BODY_TAIL.match_in(text, tail, end).map_or(end, |m| m.end());
            if left < end && byte_at(text, left) == b'{' {
                events.push(Event::bind(left, "", None));
            }
        }
    }
    if macros.is_empty() {
        return;
    }
    for call in CALL_HEAD.find_iter_in(text, body.start, end).filter(|call| macros.contains(&call[1])) {
        events.extend([
            Event::new(call.start(), Step::Enter),
            Event::bind(call.start(), "", None),
            Event::new(paren_end(text, call.end()), Step::Leave),
        ]);
    }
}

fn run_events<'t>(events: Vec<Event<'t>>, parameters: Scope<'t>, sites: &mut Sites) {
    let mut scopes = vec![parameters];
    for event in events {
        match event.step {
            Step::Leave if scopes.len() == 1 => break,
            Step::Leave => {
                scopes.pop();
            }
            Step::Enter => scopes.push(Scope::default()),
            Step::Bind => {
                if let Some(scope) = scopes.last_mut() {
                    bind(scope, event.name, event.owner);
                }
            }
            Step::Invoke => {
                let scope = scopes.iter().rev().find(|scope| scope.contains_key(event.name) || scope.contains_key(""));
                let owner = scope.and_then(|scope| scope.get(event.name).copied().flatten());
                if let Some(found) = owner.and_then(|owner| method(owner, event.member)) {
                    sites.insert(event.member_at, found);
                }
            }
        }
    }
}

pub(super) struct ReceiverSite {
    pub access: Access,
    pub owner: String,
}

struct ReceiverSites(Vec<ReceiverSite>);

pub(super) fn receiver_sites<'s>(unit: &Unit, state: &'s State) -> &'s [ReceiverSite] {
    &state.cached(|| ReceiverSites(local_member_sites(unit, &tables(unit, state).bodies))).0
}

fn direct_receiver<'t>(decl: &Match<'t>, text: &'t str, end: usize) -> Option<Cow<'t, str>> {
    if decl.name("args").is_some() || is_indirect(decl, text) {
        return None;
    }
    let kind = decl.name("type")?;
    if kind != "auto" {
        return IDENT.fullmatch(kind).map(|_| Cow::Borrowed(kind));
    }
    let call = STD_CONSTRUCTOR.match_in(text, decl.end(), end)?;
    if !clear_receiver_args(call.name("args")) {
        return None;
    }
    let close = paren_end(text, call.end());
    let complete = close < end && byte_at(text, skip_space(text, close + 1, end)) == b';';
    complete.then(|| Cow::Owned(joined_names(&call[1])))
}

fn local_member_sites(unit: &Unit, bodies: &[Body]) -> Vec<ReceiverSite> {
    let mut out = Vec::new();
    if unit.statements().any(|(_, statement)| first_word(trim_space_start(statement)) == "using") {
        return out;
    }
    let source = member_text(unit);
    let text: &str = source;
    let macros = defined_macros(&unit.text);
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        let Some((name_start, _)) = FUNC_DEF.match_(head).and_then(|m| m.span(2)) else {
            continue;
        };
        let name_at = offset + statement.len() - head.len() + name_start;
        let Ok(k) = bodies.binary_search_by_key(&name_at, |body| body.head) else {
            continue;
        };
        let (start, end) = (bodies[k].start, bodies[k].end);
        if bodies.get(k + 1).is_some_and(|next| next.head < end) {
            continue;
        }
        let calls: Vec<Access> = accesses(text, start + 1, end, false)
            .filter(|call| {
                !macros.contains(call.object(text))
                    && !macros.contains(call.member(text))
                    && own_api_name(text, call.start, call.name_end)
            })
            .collect();
        if calls.is_empty()
            || RECEIVER_UNSAFE.is_match(statement)
            || control_heads(statement, 0, statement.len()).next().is_some()
            || discarded_possible(statement)
        {
            continue;
        }
        let opening = text[name_at..start].find('(').map_or(0, |at| name_at + at + 1);
        let close = paren_end(text, opening);
        let mut unique: HashMap<&str, Option<usize>> = HashMap::default();
        let mut uses = calls.iter().map(|call| call.start).peekable();
        for word in IDENT.find_iter_in(text, opening, end) {
            while uses.next_if(|&at| at < word.start()).is_some() {}
            if uses.peek() != Some(&word.start()) {
                let at = Some(word.start());
                unique.entry(word.as_str()).and_modify(|known| *known = None).or_insert(at);
            }
        }
        let mut owners: HashMap<usize, Option<Cow<str>>> = HashMap::default();
        for (a, b) in param_spans(text, opening, close, true, false) {
            if let Some(decl) = RECEIVER_DECL.match_in(text, a, b) {
                if let Some((at, _)) = decl.name_span("name") {
                    owners.insert(at, direct_receiver(&decl, text, b));
                }
            }
        }
        let mut depth = 0i64;
        for token in SEPARATOR_BRACE_OR_SEMICOLON.find_iter_in(text, start, end) {
            match token.byte() {
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            if depth != 1 {
                continue;
            }
            let Some(decl) = RECEIVER_DECL.match_in(text, token.end(), end) else {
                continue;
            };
            let Some((at, _)) = decl.name_span("name") else {
                continue;
            };
            let owner = direct_receiver(&decl, text, end);
            if PLAIN_DECLARATORS.match_in(text, decl.end(), end).is_some() {
                for (_, at) in further_declarations(source, decl.end()) {
                    owners.insert(at, owner.clone());
                }
            }
            owners.insert(at, owner);
        }
        for call in calls {
            let Some(&Some(at)) = unique.get(call.object(text)) else {
                continue;
            };
            let Some(Some(owner)) = owners.get(&at).filter(|_| at < call.start) else {
                continue;
            };
            if !macros.contains(&**owner) && unique.get(&**owner) != Some(&None) {
                out.push(ReceiverSite { access: call, owner: owner.to_string() });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::patterns;

    patterns! {
        CONTROL_DECL = [r"\b(?:for|catch|if|while|switch)\s*\("];
    }

    #[test]
    fn scanners_find_what_the_patterns_find() {
        for text in [
            "for(if (1if(\u{e9}if (else if\n(iffy(while (x) switch(((catch\u{3000}(",
            "struct class A; using B = C; typedef struct D E; namespace F::G { } namespace H = I;",
            "typedef enum enum class typename T; unionx union U; using\n V=1; typedef struct {} W; xusing Y = 1;",
        ] {
            let heads: Vec<_> = CONTROL_DECL.find_iter(text).map(|m| m.range()).collect();
            assert_eq!(control_heads(text, 0, text.len()).collect::<Vec<_>>(), heads);
            let names: Vec<_> =
                TYPE_SHADOW.find_iter(text).filter_map(|m| (1..=4).find_map(|group| m.get(group))).collect();
            assert_eq!(type_shadows(text).collect::<Vec<_>>(), names);
        }
    }

    #[test]
    fn directives_are_blank_in_the_member_view() {
        let text = Text::new("a\n #line 1 \"é\"\nb # c\n#define X( \\\n y\nz");
        let MemberView(Some(view)) = MemberView::build(&text) else { panic!() };
        assert_eq!(view.len(), text.len());
        assert_eq!(view.split('\n').map(str::trim_end).collect::<Vec<_>>(), ["a", "", "b # c", "", "", "z"]);
    }
}

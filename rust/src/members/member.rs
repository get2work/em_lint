use std::cell::{OnceCell, RefCell};

use super::class_table::{ClassId, Method};
use super::hierarchy::{Ambiguity, Hierarchy};
use super::patterns::{EXPLICIT_CALL, SEVERAL_BASES, TYPE_WORD};
use super::reads::{reads_value, Scope};
use super::types::is_declared_twice;
use crate::api::found_as_method;
use crate::base::opinion::{is_in_template, is_received_by, takes_anything};
use crate::base::{
    back_token, brace_scopes, byte_at, char_before, closing_paren, constexpr_arms, has_entry_point, in_span, innermost,
    is_word_char, member_accesses, slice, trim_space, trim_space_end, trim_space_start, typed_names, unchecked_spans,
    uninstantiated_spans, without_spaces, word_end, word_sites, BraceScope, Finding, HashMap, HashSet, State, Text,
    TextIndex, Unit, BODY_AFTER, BRACE, IDENT, NUMERIC, TYPE_BODY,
};
use crate::calls::{calls_literal_char, calls_literal_float, calls_literal_int, calls_literal_string};
use crate::decl::signature_types;
use crate::deep_expr::dexpr_zero_match;
use crate::flow::{
    ambiguous_defaults, arity_message, arity_of, arity_text, call_arity, call_at, dead_code,
    is_left_of_an_assigned_index, lambda_shadows, matching_bracket, own_name, param_spans, paren_end, scope_types,
    skip_space, tables, Arity, Body, Tables,
};
use crate::names::{in_assigned_index, in_unread_default, name_role, name_sites, Role};

pub(super) fn is_converted(kind: &str) -> bool {
    kind == "char" || NUMERIC.contains(kind)
}

fn is_directly_in(text: &str, scopes: &[BraceScope], at: usize, class: usize) -> bool {
    let mut around = innermost(scopes, at);
    while let Some(scope) = around.map(|k| &scopes[k]).filter(|scope| scope.open != class) {
        let head = text[..scope.open].rfind([';', '{', '}']).map_or(0, |k| k + 1);
        if TYPE_WORD.is_match(&text[head..scope.open]) {
            return false;
        }
        around = scope.parent;
    }
    around.is_some()
}

fn same_block(text: &str, declared: usize, at: usize) -> bool {
    let mut depth = 0usize;
    BRACE.find_iter_in(text, declared, at).all(|brace| {
        let opens = brace.byte() == b'{';
        let ended = !opens && depth == 0;
        depth = if opens { depth + 1 } else { depth.saturating_sub(1) };
        !ended
    })
}

struct Bindings<'a> {
    unit: &'a Unit,
    state: &'a State,
    returns: &'a str,
    head: usize,
    end: usize,
    types: OnceCell<HashMap<&'a str, Vec<&'a str>>>,
    sites: OnceCell<HashMap<&'a str, Vec<usize>>>,
    read: OnceCell<HashSet<usize>>,
    unread: RefCell<HashMap<&'a str, usize>>,
}

impl<'a> Bindings<'a> {
    fn new(unit: &'a Unit, state: &'a State, body: &'a Body) -> Self {
        Bindings {
            unit,
            state,
            returns: body.ret.trim_end_matches('&'),
            head: body.head,
            end: body.end,
            types: OnceCell::new(),
            sites: OnceCell::new(),
            read: OnceCell::new(),
            unread: RefCell::default(),
        }
    }

    fn text(&self) -> &'a str {
        &self.unit.text
    }

    fn types(&self, name: &str) -> &[&'a str] {
        self.types.get_or_init(|| scope_types(&self.text()[self.head..self.end])).get(name).map_or(&[], Vec::as_slice)
    }

    fn sites(&self, name: &str) -> &[usize] {
        self.sites.get_or_init(|| name_sites(self.text(), self.head, self.end)).get(name).map_or(&[], Vec::as_slice)
    }

    fn is_read(&self, site: usize) -> bool {
        let read = || {
            let body = &self.text()[self.head..self.end];
            let typed = typed_names(body).filter(|one| &body[one.kind.0..one.kind.1] != "auto");
            typed.map(|one| self.head + one.name.0).collect()
        };
        self.read.get_or_init(read).contains(&site)
    }

    fn first_unread(&self, name: &'a str) -> usize {
        if let Some(&known) = self.unread.borrow().get(name) {
            return known;
        }
        let binds = |site: usize| !self.is_read(site) && name_role(self.unit, site, name.len()) == Role::Binding;
        let first = self.sites(name).iter().copied().find(|&site| binds(site)).unwrap_or(self.end);
        self.unread.borrow_mut().insert(name, first);
        first
    }

    fn one_binding(&self, name: &'a str, at: usize) -> bool {
        self.first_unread(name) >= at
    }

    fn sure_receiver(&self, name: &'a str, at: usize) -> bool {
        !lambda_shadows(&self.unit.text, name, at, true) && self.one_binding(name, at)
    }

    fn unfit_type(&self, name: &'a str, at: usize, want: &str) -> Option<&'a str> {
        let &[kind] = self.types(name) else { return None };
        let fits = if want == "std::string" { !is_converted(kind) } else { kind != "std::string" };
        if fits {
            return None;
        }
        self.sure_type(name, at)
    }

    fn sure_type(&self, name: &'a str, at: usize) -> Option<&'a str> {
        let &[kind] = self.types(name) else { return None };
        if self.state.file_scope.contains_key(name)
            || lambda_shadows(&self.unit.text, name, at, false)
            || !self.one_binding(name, at)
        {
            return None;
        }
        let text = self.text();
        let declared: Vec<usize> =
            self.sites(name).iter().copied().filter(|&site| site < at && self.is_read(site)).collect();
        let indirect = |site: usize| {
            back_token(self.unit, site).is_some_and(|i| byte_at(text, i) == b'*')
                || matches!(byte_at(text, skip_space(text, site + name.len(), self.end)), b'[' | b'(')
        };
        if declared.iter().any(|&site| indirect(site)) || !declared.iter().any(|&site| same_block(text, site, at)) {
            return None;
        }
        Some(kind)
    }
}

impl Scope for Bindings<'_> {
    fn returns(&self) -> &str {
        self.returns
    }

    fn span(&self) -> (usize, usize) {
        (self.head, self.end)
    }

    fn unbound(&self, at: usize, end: usize) -> bool {
        let name = &self.text()[at..end];
        self.types(name).is_empty() && self.first_unread(name) == self.end
    }

    fn local_type(&self, at: usize, end: usize) -> Option<&str> {
        self.sure_type(&self.text()[at..end], at)
    }
}

fn argument_mismatch(scope: &Bindings, params: &str, start: usize, stop: usize) -> Option<String> {
    let unit = scope.unit;
    let spans = param_spans(&unit.text, start, stop, true, true);
    for (number, ((a, b), want)) in spans.into_iter().zip(signature_types(params)).enumerate() {
        let want = want.strip_suffix('&').unwrap_or(&want);
        let want = want.strip_prefix("const").unwrap_or(want);
        let value = trim_space(slice(&unit.source_text, a, b));
        if !is_converted(want) && want != "std::string" || dexpr_zero_match(value) {
            continue;
        }
        let (got, what) = if calls_literal_string(value) {
            if want == "bool" {
                continue;
            }
            ("std::string", "a string literal".to_owned())
        } else if calls_literal_int(value) || calls_literal_float(value).is_some() {
            ("number", "a number".to_owned())
        } else {
            let got = if matches!(value, "true" | "false") {
                Some("bool")
            } else if calls_literal_char(value) {
                Some("char")
            } else if IDENT.fullmatch(value).is_some() {
                scope.unfit_type(value, a, want)
            } else {
                None
            };
            let Some(got) = got else { continue };
            (got, format!("`{got}`"))
        };
        if (got == "std::string") != (want == "std::string") {
            return Some(format!("arg {}: cannot pass {what} where `{want}` is expected", number + 1));
        }
    }
    None
}

struct Problem {
    message: String,
    missing: bool,
    is_closed: bool,
}

struct Access<'a> {
    kind: &'a str,
    member: &'a str,
    call: Option<usize>,
}

struct Rule<'a> {
    unit: &'a Unit,
    state: &'a State,
    tables: &'a Tables,
    hierarchy: OnceCell<Hierarchy<'a>>,
    twice: RefCell<HashMap<&'a str, bool>>,
    out: Vec<Finding>,
}

impl<'a> Rule<'a> {
    fn hierarchy(&self) -> &Hierarchy<'a> {
        self.hierarchy.get_or_init(|| Hierarchy::new(self.unit))
    }

    fn is_declared_twice(&self, kind: &'a str) -> bool {
        *self.twice.borrow_mut().entry(kind).or_insert_with(|| is_declared_twice(self.unit, kind))
    }

    fn declared_at(&self, method: &Method) -> String {
        let (file, line) = self.unit.at(self.unit.line_of(method.at));
        format!(" (declared at {file}:{line})")
    }

    fn report(&mut self, at: usize, access: Option<(usize, &str)>, message: String, missing: bool, sure: bool) {
        let (unit, state) = (self.unit, self.state);
        let discarded =
            || constexpr_arms(&unit.text).iter().any(|arm| arm.start <= at && at < arm.end && arm.live == Some(false));
        let dead = dead_code(unit, state);
        let checked = if missing { dead.looks_up_members(at) } else { dead.checks_types(at) };
        if !checked
            || in_span(uninstantiated_spans(unit, state), at)
            || !sure && in_span(unchecked_spans(unit, state), at)
            || !missing && discarded()
            || in_assigned_index(unit, at)
            || in_unread_default(unit, state, at)
            || is_in_template(unit, at) && !dead.is_generic(at)
            || is_left_of_an_assigned_index(&unit.text, word_end(&unit.text, at))
            || access.is_some_and(|(member, kind)| !is_received_by(unit, member, kind, missing))
        {
            return;
        }
        let (file, line) = unit.at(unit.line_of(at));
        self.out.push(Finding::new("member", file, line, message));
    }

    fn own_method_problem(&self, access: &Access, call: usize, scope: &Bindings) -> Option<String> {
        let &Access { kind, member, .. } = access;
        let hierarchy = self.hierarchy();
        let class = hierarchy.table.class(hierarchy.table.id(kind)?);
        let own = class.members.get(member).filter(|own| class.complete && !own.is_field)?;
        let [method] = own.methods.as_slice() else { return None };
        if ambiguous_defaults(method.params) {
            return None;
        }
        let (lo, hi) = arity_of(method.params);
        let close = paren_end(&self.unit.text, call).min(scope.end);
        let (fewest, most) = call_arity(slice(&self.unit.text, call, close));
        if most != Some(fewest) || fewest < lo || hi.is_some_and(|hi| fewest > hi) {
            return None;
        }
        let bad = argument_mismatch(scope, method.params, call, close)?;
        if hierarchy.defaults_out_of_line(Some(kind), member) {
            return None;
        }
        Some(format!("{kind}.{member}() {bad}{}", self.declared_at(method)))
    }

    fn inherited_problem(&self, access: &Access, scope: &Bindings) -> Option<Problem> {
        let &Access { kind, member, call } = access;
        let generated = matches!(member, "to_bytes" | "from_bytes") && self.unit.source_text.contains("serialize");
        let missing = |missing: bool, is_closed: bool| {
            if call.is_some() && (generated || found_as_method(member)) {
                return None;
            }
            let what = if call.is_some() { format!("no method `{member}()`") } else { format!("no field `{member}`") };
            Some(Problem { message: format!("{what} on type `{kind}`"), missing, is_closed })
        };
        let hierarchy = self.hierarchy();
        let Some(id) = hierarchy.table.id(kind) else { return missing(true, false) };
        let (found, complete) = hierarchy.inherited_member(id, member);
        if !complete && hierarchy.may_inherit(kind, member) {
            return None;
        }
        let &[found] = found.as_slice() else {
            return if found.is_empty() { missing(true, complete) } else { None };
        };
        if !found.public {
            return missing(true, true);
        }
        let base = hierarchy.table.class(found.class);
        let own = base.members.get(member)?;
        let Some(call) = call else {
            return if own.is_field { None } else { missing(true, true) };
        };
        if own.methods.is_empty() {
            return if own.field_type.is_some_and(|kind| NUMERIC.contains(kind)) { missing(false, true) } else { None };
        }
        let declared_kind = (!base.key.contains('<')).then_some(&*base.key);
        if own.methods.iter().any(|method| ambiguous_defaults(method.params))
            || hierarchy.defaults_out_of_line(declared_kind, member)
        {
            return None;
        }
        let mut counts: Vec<Arity> = Vec::new();
        for method in &own.methods {
            let count = if trim_space(method.params) == "void" { (0, Some(0)) } else { arity_of(method.params) };
            if !counts.contains(&count) {
                counts.push(count);
            }
        }
        let close = paren_end(&self.unit.text, call).min(scope.end);
        let (fewest, most) = call_arity(slice(&self.unit.text, call, close));
        let only = if let [method] = own.methods.as_slice() { Some(method) } else { None };
        let place = only.map_or(String::new(), |method| self.declared_at(method));
        if !counts.iter().any(|&(lo, hi)| hi.is_none_or(|hi| fewest <= hi) && most.is_none_or(|most| most >= lo)) {
            let message = arity_message(&format!("{kind}.{member}"), &counts, &arity_text(fewest, most));
            return Some(Problem { message: message + &place, missing: false, is_closed: true });
        }
        if most != Some(fewest) {
            return None;
        }
        let bad = argument_mismatch(scope, only?.params, call, close)?;
        Some(Problem { message: format!("{kind}.{member}() {bad}{place}"), missing: false, is_closed: true })
    }

    fn check_body(&mut self, body: &'a Body) {
        let (unit, text): (&Unit, &str) = (self.unit, &self.unit.text);
        let scope = Bindings::new(unit, self.state, body);
        let accesses = &unit.text.index::<Accesses>().0;
        let from = accesses.partition_point(|access| access[0] < body.start);
        for &[start, name_end, member_at, end] in accesses[from..].iter().take_while(|access| access[0] < body.end) {
            let (name, member) = (&text[start..name_end], &text[member_at..end]);
            if !own_name(text, start, start + name.len()) {
                continue;
            }
            let &[kind] = scope.types(name) else { continue };
            if self.is_declared_twice(kind) {
                continue;
            }
            if text[skip_space(text, end, body.end)..].starts_with("::") {
                continue;
            }
            let call = EXPLICIT_CALL.match_at(text, end).map(|m| m.end()).or_else(|| call_at(text, end));
            let access = Access { kind, member, call };
            if kind.contains('<') {
                let table = &self.hierarchy().table;
                let Some(class) = table.id(&without_spaces(kind)).map(|id| table.class(id)) else { continue };
                if !class.complete || !class.bases.is_empty() || class.members.contains_key(member) {
                    continue;
                }
            } else {
                let Some(mentioned) = self.tables.members.get(kind) else { continue };
                let hierarchy = self.hierarchy();
                let id = hierarchy.table.id(kind);
                if let Some((id, ambiguity)) = id.and_then(|id| Some((id, hierarchy.ambiguity(id, member)?))) {
                    let mixed = ambiguity.mixed;
                    if !scope.sure_receiver(name, start)
                        || mixed && (call.is_some() || !reads_value(unit, self.state, &scope, start, end))
                    {
                        continue;
                    }
                    let message = self.ambiguous_access(id, &access, name, ambiguity);
                    self.report(start, Some((member_at, kind)), message, false, !mixed);
                    continue;
                }
                if mentioned.contains(member) {
                    let what = call.and_then(|call| self.own_method_problem(&access, call, &scope));
                    let is_sure = |_: &String| scope.sure_receiver(name, start) && !takes_anything(unit, member_at);
                    if let Some(what) = what.filter(is_sure) {
                        self.report(start, Some((member_at, kind)), what, false, false);
                    }
                    continue;
                }
            }
            let problem = self.inherited_problem(&access, &scope);
            let is_sure = |problem: &Problem| {
                scope.sure_receiver(name, start) && (problem.missing || !takes_anything(unit, member_at))
            };
            if let Some(problem) = problem.filter(is_sure) {
                // The backtick matters: a mismatch of a literal is reported in unchecked code too.
                let sure = !problem.message.contains(" cannot pass `");
                let count = self.out.len();
                self.report(start, Some((member_at, kind)), problem.message, problem.missing, sure);
                if let Some(told) = self.out.get_mut(count) {
                    told.advisory = !problem.is_closed && !has_entry_point(unit);
                }
            }
        }
    }

    fn ambiguous_access(&self, id: ClassId, access: &Access, name: &str, ambiguity: Ambiguity) -> String {
        let table = &self.hierarchy().table;
        let member = access.member;
        let called = access.call.is_some();
        let used = if called { format!("{}.{member}()", table.class(id).key) } else { format!("{name}.{member}") };
        let how = if called || ambiguity.mixed { "declared by" } else { "reachable through" };
        let (first, second) = (&table.class(ambiguity.first).key, &table.class(ambiguity.second).key);
        format!("`{used}` is ambiguous - `{member}` is {how} both `{first}` and `{second}`")
    }

    fn implicit_ambiguous_members(&mut self) {
        let (unit, text): (&Unit, &str) = (self.unit, &self.unit.text);
        if !SEVERAL_BASES.is_match(text) {
            return;
        }
        let hierarchy = self.hierarchy();
        let mut spans: Vec<(usize, usize, usize, ClassId)> = Vec::new();
        for (offset, statement) in unit.statements() {
            let head = trim_space_start(statement);
            let Some(m) = TYPE_BODY.match_(head) else { continue };
            if let Some(id) = hierarchy.table.id(&m[1]).filter(|&id| hierarchy.may_be_ambiguous(id)) {
                let start = offset + statement.len() - head.len();
                spans.push((start, start + m.end() - 1, offset + statement.len(), id));
            }
        }
        if spans.is_empty() {
            return;
        }
        let scopes = brace_scopes(text);
        let declared: HashSet<&str> =
            hierarchy.table.classes().iter().flat_map(|class| class.members.keys().copied()).collect();
        let dead: Vec<(usize, usize)> = constexpr_arms(&unit.text)
            .iter()
            .filter(|arm| arm.live == Some(false))
            .map(|arm| (arm.start, arm.end))
            .collect();
        let mut out = Vec::new();
        for body in &self.tables.bodies {
            let before = spans.partition_point(|&(start, ..)| start < body.head);
            let Some(&(_, open, stop, owner)) = before.checked_sub(1).and_then(|k| spans.get(k)) else { continue };
            if body.head >= stop {
                continue;
            }
            let mut ambiguous: Vec<(&str, Vec<usize>, Ambiguity)> = name_sites(text, body.head, body.end)
                .into_iter()
                .filter(|(member, _)| declared.contains(member))
                .filter_map(|(member, mut sites)| {
                    sites.retain(|&at| !char_before(text, at).is_some_and(is_word_char));
                    Some((member, sites, hierarchy.ambiguity(owner, member)?))
                })
                .filter(|(_, _, ambiguity)| !ambiguity.mixed)
                .collect();
            ambiguous.sort_unstable_by_key(|&(member, _, _)| member);
            let mut seen = HashSet::default();
            for (member, sites, ambiguity) in ambiguous {
                let role = |at: usize| name_role(unit, at, member.len());
                if sites.iter().any(|&at| role(at) == Role::Binding) {
                    continue;
                }
                for at in sites {
                    if at < body.start || dead.iter().any(|&(a, b)| a <= at && at < b) {
                        continue;
                    }
                    if !behind_this(text, at) && role(at) != Role::Use || call_at(text, at + member.len()).is_some() {
                        continue;
                    }
                    if !is_directly_in(text, &scopes, at, open) {
                        continue;
                    }
                    let (file, line) = unit.at(unit.line_of(at));
                    if seen.insert((file, line, member)) {
                        let first = &hierarchy.table.class(ambiguity.first).key;
                        let second = &hierarchy.table.class(ambiguity.second).key;
                        let message = format!(
                            "`this->{member}` is ambiguous - `{member}` is reachable through both `{first}` and \
                             `{second}`"
                        );
                        out.push(Finding::new("member", file, line, message));
                    }
                }
            }
        }
        self.out.append(&mut out);
    }
}

fn behind_this(text: &str, at: usize) -> bool {
    let before = &text[..at];
    let code = trim_space_end(before);
    // More space than this hides `this->` from the rule: it looks back eight characters.
    code.ends_with("this->") && before[code.len()..].chars().count() <= 2
}

struct Accesses(Vec<[usize; 4]>);

impl TextIndex for Accesses {
    fn build(text: &Text) -> Self {
        Accesses(member_accesses(text).collect())
    }
}

/// The instantiated operators of class templates; `tables` reads only functions with a plain name.
fn operator_bodies(unit: &Unit, state: &State) -> Vec<Body> {
    let text: &str = &unit.text;
    let dead = dead_code(unit, state);
    let found = word_sites(text, |word| word == "operator", 0).filter_map(|word| {
        if !dead.in_class_template(word.start) {
            return None;
        }
        let after = text[word.end()..].trim_start();
        let after = after.strip_prefix("()").unwrap_or(after);
        let open = text.len() - after.len() + after.find(['(', ';', '{', '}'])?;
        if byte_at(text, open) != b'(' {
            return None;
        }
        let start = BODY_AFTER.match_at(text, closing_paren(&unit.text, open) + 1)?.end() - 1;
        let end = matching_bracket(text, start, b'{', b'}', text.len());
        let body = Body { ret: String::new(), name: word.text.to_string(), head: word.start, start, end };
        dead.checks_types(start + 1).then_some(body)
    });
    found.collect()
}

pub fn rule_member(unit: &Unit, state: &State) -> Vec<Finding> {
    let tables = tables(unit, state);
    let operators = operator_bodies(unit, state);
    let mut rule = Rule { unit, state, tables, hierarchy: OnceCell::new(), twice: RefCell::default(), out: Vec::new() };
    for body in tables.bodies.iter().chain(&operators) {
        rule.check_body(body);
    }
    rule.implicit_ambiguous_members();
    rule.out
}

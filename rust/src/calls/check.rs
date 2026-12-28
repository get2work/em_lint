use std::borrow::Cow;

use super::facts::{aliases, functions, globals, types, ClosedTypes, Globals, Signature};
use super::patterns::CALLS_CONSTRUCT_HEAD;
use super::scopes::{directive_lines, Reader, Scopes};
use super::text::{
    calls_literal_char, calls_literal_float, calls_literal_int, calls_literal_string, canonical, is_calls_numeric,
    is_calls_string, is_name, split_args, strip_parens, Aliases,
};
use crate::base::opinion::refuses_arguments;
use crate::base::{
    closing_brace, closing_paren, in_span, span_index, trim_space, trim_space_start, HashSet, Shared, State, Unit,
    IDENT,
};
use crate::deep_expr::dexpr_zero_match;
use crate::flow::{call_at, dead_code, in_default_argument, names_a_type, own_name, rebound, tables};
use crate::names::{in_assigned_index, is_declared_inside};

struct Call<'a> {
    at: usize,
    name: &'a str,
    overloads: &'a [Signature],
    arguments: Vec<(usize, usize)>,
    line: usize,
}

impl Call<'_> {
    fn fitting(&self) -> impl Iterator<Item = &Signature> {
        self.overloads.iter().filter(|one| one.accepts(self.arguments.len()))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Fit {
    Yes,
    No,
    Unknown,
}

struct Facts<'a> {
    aliases: &'a Aliases<'a>,
    types: &'a ClosedTypes<'a>,
    globals: &'a Globals<'a>,
}

impl Facts<'_> {
    fn lookup<'s>(&'s self, name: &str, scopes: &'s Scopes) -> Option<Cow<'s, str>> {
        if let Some(kind) = scopes.find(name) {
            return kind.as_deref().map(|kind| canonical(kind, self.aliases));
        }
        let mut kinds = self.globals.get(name)?.iter().filter(|kind| !kind.is_empty());
        let first = canonical(kinds.next()?, self.aliases);
        kinds.all(|kind| canonical(kind, self.aliases) == first).then_some(first)
    }

    fn infer<'s>(&'s self, unit: &'s Unit, (a, b): (usize, usize), scopes: &'s Scopes) -> Option<Cow<'s, str>> {
        let value = strip_parens(&unit.source_text[a..b]);
        let masked = strip_parens(&unit.text[a..b]);
        if calls_literal_string(value) {
            return Some("std::string".into());
        }
        if calls_literal_char(value) {
            return Some("char".into());
        }
        if matches!(value, "true" | "false") {
            return Some("bool".into());
        }
        if let Some(short) = calls_literal_float(value) {
            return Some(if short { "float32" } else { "float64" }.into());
        }
        if calls_literal_int(value) {
            return Some("int64".into());
        }
        if let Some(head) = CALLS_CONSTRUCT_HEAD.match_(masked) {
            let kind = canonical(head.get(1)?, self.aliases);
            if !self.types.contains_key(&*kind) {
                return None;
            }
            let start = masked.as_ptr() as usize - unit.text.as_ptr() as usize;
            let open = start + head.end() - 1;
            let close = if head.as_str().ends_with('(') { closing_paren } else { closing_brace };
            if close(&unit.text, open) + 1 == start + masked.len() {
                return Some(kind);
            }
        }
        if let Some(name) = masked.strip_prefix('&').map(trim_space).filter(|name| is_name(name)) {
            return self.lookup(name, scopes).map(|kind| format!("{kind}*").into());
        }
        if let Some(name) = masked.strip_prefix('*').map(trim_space).filter(|name| is_name(name)) {
            return self.lookup(name, scopes)?.strip_suffix('*').map(|kind| kind.to_owned().into());
        }
        if is_name(masked) {
            self.lookup(masked, scopes)
        } else {
            None
        }
    }

    fn fit(&self, argument: &str, parameter: &str) -> Fit {
        let (argument, parameter) = (canonical(argument, self.aliases), canonical(parameter, self.aliases));
        let (argument, parameter) = (&*argument, &*parameter);
        if argument == parameter {
            return Fit::Yes;
        }
        if argument.contains(['*', '[']) || parameter.contains(['*', '[']) {
            return Fit::Unknown;
        }
        let (from_number, to_number) = (is_calls_numeric(argument), is_calls_numeric(parameter));
        let (from_string, to_string) = (is_calls_string(argument), is_calls_string(parameter));
        if from_number && to_number || from_string && to_string {
            return Fit::Yes;
        }
        if from_string && to_number || from_number && to_string {
            return Fit::No;
        }
        let closed = match (self.types.get(argument), self.types.get(parameter)) {
            (Some(from), Some(to)) => *from && *to,
            (Some(from), None) => *from && (to_number || to_string),
            (None, Some(to)) => *to && (from_number || from_string),
            (None, None) => false,
        };
        if closed {
            Fit::No
        } else {
            Fit::Unknown
        }
    }

    fn message(&self, call: &Call, kinds: &[Cow<str>]) -> String {
        let name = call.name;
        let mut fitting = call.fitting();
        if let (Some(signature), None) = (fitting.next(), fitting.next()) {
            let pairs = kinds.iter().zip(&signature.params).enumerate();
            let mut bad = pairs.filter(|(_, (kind, param))| self.fit(kind, &param.kind) == Fit::No);
            if let (Some((index, (got, param))), None) = (bad.next(), bad.next()) {
                let want = canonical(&param.kind, self.aliases);
                let label = if param.name.is_empty() { format!("#{}", index + 1) } else { param.name.clone() };
                let unrelated = self.types.contains_key(&**got) && self.types.contains_key(&*want);
                let tail = if unrelated { " - they are unrelated types" } else { "" };
                return format!("{name}() parameter '{label}': no conversion from `{got}` to `{want}`{tail}");
            }
        }
        let kinds: Vec<_> = kinds.iter().map(|kind| format!("`{kind}`")).collect();
        format!(
            "{name}() has no overload accepting argument types ({}); every local candidate has a provably \
             incompatible parameter",
            kinds.join(", ")
        )
    }
}

pub fn check_calls<'u>(unit: &'u Unit, state: &State) -> Vec<(&'u Shared<str>, usize, String)> {
    let mut out = Vec::new();
    let types = types(unit);
    let functions = functions(unit, state, &types);
    if functions.is_empty() {
        return out;
    }
    let (aliases, globals) = (aliases(unit), globals(unit));
    let facts = Facts { aliases: &aliases, types: &types, globals: &globals };
    let text: &str = &unit.text;
    let blocked = directive_lines(unit);
    let skipped = unit.statements().filter(|(_, statement)| {
        let head = trim_space_start(statement);
        head.starts_with("template") || head.starts_with("namespace")
    });
    let skipped = span_index(skipped.map(|(at, statement)| (at, at + statement.len())));
    let known = |name: &str| {
        types.contains_key(name) || aliases.contains_key(name) || is_calls_numeric(name) || is_calls_string(name)
    };
    let reader = Reader { text: &unit.text, aliases: &aliases, known: &known, past_heads: true };
    let dead = dead_code(unit, state);
    let mut declarations = None;
    let mut seen = HashSet::default();

    for body in &tables(unit, state).bodies {
        let mut calls = Vec::new();
        for m in IDENT.find_iter_in(text, body.start, body.end) {
            let (at, end, name) = (m.start(), m.end(), m.as_str());
            let Some(overloads) = functions.get(name).filter(|_| own_name(text, at, end)) else {
                continue;
            };
            let Some(open) = call_at(text, end) else {
                continue;
            };
            let line = unit.line_of(at);
            if blocked.binary_search(&line).is_ok() || in_span(&skipped, at) {
                continue;
            }
            let close = closing_paren(&unit.text, open - 1);
            if close >= text.len()
                || names_a_type(&unit.text, open - 1)
                || !dead.checks_types(at)
                || in_default_argument(unit, at)
                || in_assigned_index(unit, at)
            {
                continue;
            }
            let Some(arguments) = split_args(&unit.text, open, close) else {
                continue;
            };
            let call = Call { at, name: &text[at..end], overloads, arguments, line };
            if call.fitting().next().is_some() {
                calls.push(call);
            }
        }
        if calls.is_empty() {
            continue;
        }
        let declarations = declarations.get_or_insert_with(|| reader.declarations());
        reader.walk(body, declarations, calls.iter().map(|call| call.at), |index, scopes| {
            let call = &calls[index];
            if scopes.find(call.name).is_some() {
                return;
            }
            let kinds = call.arguments.iter().map(|&span| facts.infer(unit, span, scopes));
            let Some(kinds) = kinds.collect::<Option<Vec<_>>>() else {
                return;
            };
            let literal = |(a, b): (usize, usize), want: &str| {
                let value = strip_parens(&unit.source_text[a..b]);
                want == "bool" && calls_literal_string(value) || is_calls_string(want) && dexpr_zero_match(value)
            };
            let excluded = |signature: &Signature| {
                let pairs = kinds.iter().zip(&signature.params).zip(&call.arguments);
                pairs.into_iter().any(|((kind, param), &span)| {
                    facts.fit(kind, &param.kind) == Fit::No && !literal(span, &canonical(&param.kind, &aliases))
                })
            };
            if !call.fitting().all(excluded)
                || is_declared_inside(unit, call.name) && rebound(unit, state, call.name, call.at)
            {
                return;
            }
            if !refuses_arguments(unit, call.at) {
                return;
            }
            let (file, line) = unit.at(call.line);
            if seen.insert((unit.file_id(call.line), line, call.name, kinds.join(" "))) {
                out.push((file, line, facts.message(call, &kinds)));
            }
        });
    }
    out
}

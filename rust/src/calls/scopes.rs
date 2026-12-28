use std::borrow::Cow;

use super::text::{canonical, Aliases};
use crate::base::{
    is_space, trim_space_start, whole_declarations, HashMap, Match, Text, Unit, IDENT, KEYWORDS, LOOP_OR_CATCH,
    NOT_A_TYPE, PARAM_DECL,
};
use crate::flow::{
    call_at, further_declarations, lambda_definitions, matching_bracket, paren_end, parse_flow_statement, split_params,
    Body,
};

pub(super) type Kind<'a> = Option<Cow<'a, str>>;

pub(super) struct Reader<'a> {
    pub text: &'a Text,
    pub aliases: &'a Aliases<'a>,
    pub known: &'a dyn Fn(&str) -> bool,
    pub past_heads: bool,
}

pub(super) struct Declaration<'a> {
    at: usize,
    name: &'a str,
    kind: Kind<'a>,
}

pub(super) enum Event<'a> {
    Close,
    Open,
    Declare(&'a str, Kind<'a>),
    Call(usize),
}

impl Event<'_> {
    fn rank(&self) -> u8 {
        match self {
            Event::Close => 0,
            Event::Open => 1,
            Event::Declare(..) => 2,
            Event::Call(_) => 3,
        }
    }
}

type Events<'a> = Vec<(usize, Event<'a>)>;

pub(super) struct Scopes<'a>(Vec<HashMap<&'a str, Kind<'a>>>);

impl<'a> Scopes<'a> {
    pub fn find(&self, name: &str) -> Option<&Kind<'a>> {
        self.0.iter().rev().find_map(|scope| scope.get(name))
    }
}

impl<'a> Reader<'a> {
    fn kind(&self, raw: &'a str, indirect: &str) -> Kind<'a> {
        let kind = canonical(raw, self.aliases);
        if kind == "auto" || !(kind.starts_with("std::") || (self.known)(&kind)) {
            return None;
        }
        match indirect.matches('*').count() {
            0 => Some(kind),
            stars => Some(Cow::Owned(format!("{kind}{}", "*".repeat(stars)))),
        }
    }

    fn declared(&self, m: &Match<'a>) -> Option<Declaration<'a>> {
        let kind = self.kind(m.name("type")?, m.name("indirect").unwrap_or(""));
        Some(Declaration { at: m.name_span("name")?.0, name: m.name("name")?, kind })
    }

    pub fn declarations(&self) -> Vec<Declaration<'a>> {
        let mut out = Vec::new();
        for m in whole_declarations(self.text) {
            let raw = m.name("type").unwrap_or("");
            if raw != "auto" && NOT_A_TYPE.contains(raw) || KEYWORDS.contains(&m["name"]) {
                continue;
            }
            let Some(first) = self.declared(&m) else { continue };
            let kind = first.kind.clone();
            out.push(first);
            if self.past_heads || !self.text[m.end()..].starts_with('(') {
                let further = further_declarations(self.text, m.end()).into_iter();
                out.extend(further.map(|(name, at)| Declaration { at, name, kind: kind.clone() }));
            }
        }
        out.sort_by_key(|declaration| declaration.at);
        out
    }

    fn parameters(&self, body: &Body) -> HashMap<&'a str, Kind<'a>> {
        let text: &'a str = self.text;
        let open = IDENT.match_at(text, body.head).and_then(|m| call_at(text, m.end()));
        let span = open.map(|open| (open, paren_end(text, open))).filter(|span| span.1 < body.start);
        let Some((open, close)) = span else {
            return HashMap::default();
        };
        let parts = split_params(&text[open..close], true, false).into_iter();
        let declared = parts.filter_map(|part| self.declared(&PARAM_DECL.match_(part)?));
        declared.map(|one| (one.name, one.kind)).collect()
    }

    fn loops(&self, start: usize, end: usize, events: &mut Events<'a>) {
        let text: &'a str = self.text;
        for head in LOOP_OR_CATCH.find_iter_in(text, start, end) {
            let Some(m) = PARAM_DECL.match_at(text, head.end()) else { continue };
            let Some(first) = self.declared(&m) else { continue };
            let close = matching_bracket(text, head.end() - 1, b'(', b')', end);
            if close >= end {
                continue;
            }
            let after = parse_flow_statement(self.text, close + 1, end, 0, false).next;
            if after <= close {
                continue;
            }
            let kind = first.kind;
            events.push((head.start(), Event::Open));
            events.push((first.at, Event::Declare(first.name, kind.clone())));
            for (name, at) in further_declarations(self.text, m.end()) {
                if at < close {
                    events.push((at, Event::Declare(name, kind.clone())));
                }
            }
            events.push((after, Event::Close));
        }
    }

    fn lambdas(&self, start: usize, end: usize, events: &mut Events<'a>) {
        let slice = |span: (usize, usize)| -> &'a str { &self.text[span.0..span.1] };
        for lambda in lambda_definitions(self.text, start, end) {
            let captures = lambda.captures.iter().map(|capture| (capture.name, None));
            let params = lambda.params.iter();
            let params = params.map(|p| (p.name, self.kind(slice(p.kind), p.indirect.map_or("", slice))));
            let declared = captures.chain(params);
            events.extend(declared.map(|(name, kind)| (lambda.body, Event::Declare(slice(name), kind))));
        }
    }

    pub fn walk(
        &self,
        body: &Body,
        declarations: &[Declaration<'a>],
        calls: impl Iterator<Item = usize>,
        mut visit: impl FnMut(usize, &Scopes<'a>),
    ) {
        let (start, end) = (body.start, body.end);
        let from = declarations.partition_point(|declaration| declaration.at <= start);
        let to = declarations.partition_point(|declaration| declaration.at < end).max(from);
        let inside = declarations[from..to].iter();
        // The sort is stable: among declarations at one offset the last one pushed here wins.
        let mut events: Events = inside.map(|d| (d.at, Event::Declare(d.name, d.kind.clone()))).collect();
        for (at, byte) in self.text[start + 1..end].bytes().enumerate() {
            match byte {
                b'{' => events.push((start + 1 + at, Event::Open)),
                b'}' => events.push((start + 1 + at, Event::Close)),
                _ => {}
            }
        }
        self.loops(start + 1, end, &mut events);
        self.lambdas(start + 1, end, &mut events);
        events.extend(calls.enumerate().map(|(index, at)| (at, Event::Call(index))));
        events.sort_by_key(|(at, event)| (*at, event.rank()));

        let mut scopes = Scopes(vec![self.parameters(body)]);
        for (_, event) in events {
            match event {
                Event::Open => scopes.0.push(HashMap::default()),
                Event::Close => {
                    if scopes.0.len() > 1 {
                        scopes.0.pop();
                    }
                }
                Event::Declare(name, kind) => {
                    if let Some(scope) = scopes.0.last_mut() {
                        scope.insert(name, kind);
                    }
                }
                Event::Call(index) => visit(index, &scopes),
            }
        }
    }
}

pub(super) fn directive_lines(unit: &Unit) -> Vec<usize> {
    let (mut blocked, mut continued) = (Vec::new(), false);
    for (index, line) in unit.lines().enumerate() {
        continued |= trim_space_start(line).starts_with('#');
        if continued {
            blocked.push(index);
            continued = line.trim_end_matches(is_space).ends_with('\\');
        }
    }
    blocked
}

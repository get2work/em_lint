use super::listed::listed;
use super::undeclared::skips_names;
use crate::api::METHODS;
use crate::base::opinion::means_function;
use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{HashMap, State, Unit, KEYWORDS, NUMERIC};
use crate::flow::{dead_code, in_default_argument};
use crate::model::words::{Op, Symbol};

pub(super) struct UndefinedCall {
    pub kind: &'static str,
    pub name: String,
    pub at: usize,
    pub declared: usize,
}

type Counts = (usize, Option<usize>);

struct Declared {
    i: usize,
    scope: Vec<Symbol>,
    counts: Counts,
}

struct Call {
    i: usize,
    given: usize,
    is_member: bool,
}

#[derive(Default)]
struct Uses {
    prototypes: Vec<Declared>,
    definitions: Vec<Declared>,
    calls: Vec<Call>,
    unclear: bool,
}

struct Reader<'u> {
    unit: &'u Unit,
    tokens: &'u TokenIndex,
    facts: &'u Facts,
}

const NOT_A_FUNCTION: [&str; 10] =
    ["extern", "template", "friend", "using", "typedef", "delegate", "return", "property", "operator", "throw"];

pub(super) fn undefined_calls(unit: &Unit, state: &State) -> Vec<UndefinedCall> {
    let reader = Reader { unit, tokens: TokenIndex::of(unit), facts: Facts::of(unit) };
    let mut uses = reader.prototypes(state);
    if uses.is_empty() || crate::flow::word_index(&unit.text).sites("requires").next().is_some() {
        return Vec::new();
    }
    for i in 0..reader.tokens.len() {
        if let Some(found) = reader.tokens.name(i).and_then(|name| uses.get_mut(&name)) {
            reader.read_use(i, found);
        }
    }
    let mut out: Vec<_> =
        uses.values().filter(|uses| !uses.unclear).flat_map(|uses| reader.judge(uses, state)).collect();
    out.sort_by_key(|call| call.at);
    out
}

impl Reader<'_> {
    fn text(&self, i: usize) -> &str {
        self.tokens.word(i).map_or("", |word| self.tokens.names.text(word))
    }

    fn is_in_a_list(&self, i: usize) -> bool {
        self.tokens.parent(i).is_some_and(|open| !self.tokens.is(open, Op::OpenBrace))
    }

    fn prototypes(&self, state: &State) -> HashMap<Symbol, Uses> {
        let (tokens, mut out) = (self.tokens, HashMap::<Symbol, Uses>::default());
        for i in 0..tokens.len() {
            let Some(name) = tokens.name(i).filter(|_| tokens.is(i + 1, Op::OpenParen)) else { continue };
            if !matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type) || self.is_in_a_list(i) {
                continue;
            }
            let Some(close) = tokens.partner(i + 1) else { continue };
            let mut end = close + 1;
            while matches!(self.text(end), "const" | "override" | "noexcept") {
                end += 1;
            }
            let written = tokens.names.text(name);
            if !tokens.is(end, Op::Semicolon)
                || !self.is_result(tokens.head(i), i)
                || !self.are_parameters(i + 2, close)
                || state.api.contains(written)
                || state.macros.contains(written)
                || listed().is_anywhere(written)
                || METHODS.iter().any(|method| method.name == written)
            {
                continue;
            }
            let uses = out.entry(name).or_default();
            match self.scope(i) {
                Some(scope) => uses.prototypes.push(Declared { i, scope, counts: self.counts(i + 2, close) }),
                None => uses.unclear = true,
            }
        }
        out
    }

    fn is_result(&self, mut head: usize, name: usize) -> bool {
        let tokens = self.tokens;
        if matches!(self.text(head), "public" | "private" | "protected") {
            head += 2;
        }
        let is_type = |k: usize| {
            tokens.is_number(k)
                || tokens.is_name(k)
                || NUMERIC.contains(self.text(k))
                || matches!(self.text(k), "void" | "auto" | "const" | "static" | "inline" | "constexpr" | "virtual")
                || [Op::Scope, Op::Less, Op::Greater, Op::Comma, Op::Star, Op::Amp].iter().any(|&op| tokens.is(k, op))
        };
        let source = |k: usize| tokens.at(k);
        let before = head.checked_sub(1).map_or(0, |k| tokens.end(k));
        head < name
            && (head..name).all(is_type)
            && !tokens.is(name - 1, Op::Scope)
            && !NOT_A_FUNCTION.contains(&self.text(head))
            && !self.unit.source_text.get(before..source(name)).is_none_or(|text| text.contains("[["))
    }

    fn are_parameters(&self, start: usize, close: usize) -> bool {
        let tokens = self.tokens;
        start == close
            || self.parts(start, close).into_iter().all(|(from, to)| {
                let to = (from..to).find(|&k| tokens.is(k, Op::Assign)).unwrap_or(to);
                let is_named = to > from + 1 && tokens.is_name(to - 1) && !tokens.is(to - 2, Op::Scope);
                let first = from + usize::from(self.text(from) == "const");
                !(from..to).any(|k| tokens.is_literal(k) || tokens.is(k, Op::Dot))
                    && (is_named
                        || NUMERIC.contains(self.text(first))
                        || self.text(first) == "void"
                        || to == first + 1 && tokens.name(first).is_some_and(|name| self.facts.is_type(name)))
            })
    }

    fn parts(&self, start: usize, close: usize) -> Vec<(usize, usize)> {
        let (tokens, mut out, mut from, mut k) = (self.tokens, Vec::new(), start, start);
        while k < close {
            if tokens.is(k, Op::Comma) {
                out.push((from, k));
                from = k + 1;
            }
            let end = if tokens.is(k, Op::Less) { tokens.angle(k) } else { tokens.partner(k) };
            k = end.filter(|&end| end > k).unwrap_or(k) + 1;
        }
        if from < close {
            out.push((from, close));
        }
        out
    }

    fn counts(&self, start: usize, close: usize) -> Counts {
        let parts = self.parts(start, close);
        if parts.len() == 1 && self.text(start) == "void" && start + 1 == close {
            return (0, Some(0));
        }
        let has = |op| move |&&(from, to): &&(usize, usize)| (from..to).any(|k| self.tokens.is(k, op));
        let is_open = parts.iter().any(|part| has(Op::Ellipsis)(&part));
        (parts.iter().filter(|part| !has(Op::Assign)(part)).count(), (!is_open).then_some(parts.len()))
    }

    fn scope(&self, i: usize) -> Option<Vec<Symbol>> {
        let (tokens, mut out, mut at) = (self.tokens, Vec::new(), i);
        while let Some(brace) = tokens.parent(at) {
            at = brace;
            let head = tokens.head(brace);
            let mut names: Vec<Symbol> = match tokens.block(brace)? {
                Block::Namespace => (head..brace).filter_map(|k| tokens.name(k)).collect(),
                Block::Type if matches!(self.text(head), "struct" | "class") => vec![tokens.name(head + 1)?],
                _ => return None,
            };
            names.reverse();
            out.extend(names);
        }
        out.reverse();
        Some(out)
    }

    fn read_use(&self, i: usize, uses: &mut Uses) {
        let tokens = self.tokens;
        if uses.unclear || uses.prototypes.iter().any(|one| one.i == i) {
            return;
        }
        let is_member = tokens.is(i.wrapping_sub(1), Op::Dot) || tokens.is(i.wrapping_sub(1), Op::Arrow);
        let before = tokens.path_start(i).checked_sub(1);
        let word = before.map_or("", |k| self.text(k));
        let ends_type = before.is_some_and(|k| {
            tokens.is_name(k)
                || tokens.has_class(k, WordClass::BUILTIN)
                || matches!(word, "void" | "auto" | "const" | "string")
                || tokens.is(k, Op::CloseParen)
                    && tokens.partner(k).is_some_and(|open| self.text(open.wrapping_sub(1)) == "decltype")
        });
        let is_marked =
            before.is_some_and(|k| [Op::Star, Op::Amp, Op::And, Op::Greater].iter().any(|&op| tokens.is(k, op)));
        let close = tokens.partner(i + 1).filter(|_| tokens.is(i + 1, Op::OpenParen));
        let Some(close) = close else {
            let is_bound = tokens.parent(i).is_some_and(|open| tokens.is(open, Op::OpenBracket))
                || tokens.context(i) == Block::Enum
                || tokens.is(i + 1, Op::Less);
            let is_used = word == "using" && tokens.path_start(i) < i;
            uses.unclear |=
                !is_member && !is_used && (ends_type || is_bound || KEYWORDS.contains(word) && word != "return")
                    || is_marked && tokens.is(i + 1, Op::Assign);
            return;
        };
        let is_outside = matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type);
        if is_outside && !self.is_in_a_list(i) && (ends_type || is_marked) {
            match self.scope(i) {
                Some(mut scope) => {
                    scope.extend((tokens.path_start(i)..i).filter_map(|k| tokens.name(k)));
                    uses.definitions.push(Declared { i, scope, counts: self.counts(i + 2, close) });
                }
                None => uses.unclear = true,
            }
            return;
        }
        let declares_pointer = is_marked
            && before.and_then(|k| k.checked_sub(1)).is_some_and(|k| {
                tokens.name(k).is_some_and(|name| self.facts.is_type(name)) || tokens.has_class(k, WordClass::BUILTIN)
            });
        let is_plain = matches!(tokens.context(i), Block::Function | Block::Lambda | Block::Control | Block::Block);
        if ends_type || declares_pointer || word == "new" {
            uses.unclear = true;
        } else if is_plain && !(i + 2..close).any(|k| tokens.is(k, Op::Ellipsis)) {
            uses.calls.push(Call { i, given: self.parts(i + 2, close).len(), is_member });
        }
    }

    fn judge(&self, uses: &Uses, state: &State) -> Vec<UndefinedCall> {
        let Some(first) = uses.prototypes.first() else { return Vec::new() };
        if uses.prototypes.iter().any(|one| one.scope != first.scope) {
            return Vec::new();
        }
        let is_method = self.tokens.context(first.i) == Block::Type;
        let takes =
            |one: &Declared, given: usize| one.counts.0 <= given && one.counts.1.is_none_or(|most| given <= most);
        // Only the prototype shows the default values of `int32 f(int32 a = 1);`.
        let is_body_of = |one: &Declared, given: usize| {
            takes(one, given)
                || uses.prototypes.iter().any(|other| other.counts.1 == one.counts.1 && takes(other, given))
        };
        let calls = uses.calls.iter().filter(|call| {
            let start = self.tokens.path_start(call.i);
            let qualifier = (start < call.i).then(|| self.tokens.name(call.i - 2)).flatten();
            let is_open = |one: &Declared| qualifier.is_none() || one.scope.last() == qualifier.as_ref();
            uses.prototypes.iter().any(|one| takes(one, call.given))
                && !uses.definitions.iter().any(|one| is_open(one) && is_body_of(one, call.given))
                && (start == call.i || self.is_named_by(start, call.i, &first.scope))
                && (start < call.i || self.is_reached(call, &first.scope, is_method))
                && self.is_live(call.i, state)
                && means_function(self.unit, self.tokens.at(call.i), |at| {
                    uses.prototypes.iter().any(|one| takes(one, call.given) && self.tokens.at(one.i) == at)
                })
        });
        let found = calls.map(|call| {
            let given = uses.prototypes.iter().find(|one| takes(one, call.given)).unwrap_or(first);
            let path = first.scope.iter().map(|&name| self.tokens.names.text(name));
            let path: Vec<&str> = path.chain([self.text(call.i)]).collect();
            UndefinedCall {
                kind: if is_method { "method" } else { "function" },
                name: path.join("::"),
                at: self.tokens.at(call.i),
                declared: self.tokens.at(given.i),
            }
        });
        found.collect()
    }

    fn is_named_by(&self, start: usize, end: usize, scope: &[Symbol]) -> bool {
        let names: Vec<Symbol> = (start..end).filter_map(|k| self.tokens.name(k)).collect();
        !(start..end).any(|k| self.tokens.is(k, Op::Less)) && scope.ends_with(&names)
    }

    fn is_reached(&self, call: &Call, scope: &[Symbol], is_method: bool) -> bool {
        if call.is_member {
            return is_method;
        }
        let mut around = Vec::new();
        let mut at = call.i;
        while let Some(open) = self.tokens.parent(at) {
            at = open;
            match self.tokens.block(open) {
                Some(Block::Namespace | Block::Type) => {
                    around = self.scope(open + 1).unwrap_or_default();
                    break;
                }
                _ => continue,
            }
        }
        around.starts_with(scope)
            || !is_method && scope.len() == 1 && self.facts.opened.contains(&scope[0])
            || !is_method && self.is_used_by_name(call.i, scope)
    }

    fn is_used_by_name(&self, i: usize, scope: &[Symbol]) -> bool {
        let (tokens, name) = (self.tokens, self.tokens.name(i));
        (0..i).any(|k| {
            tokens.name(k) == name
                && tokens.path_start(k).checked_sub(1).is_some_and(|before| self.text(before) == "using")
                && self.is_named_by(tokens.path_start(k), k, scope)
        })
    }

    fn is_live(&self, i: usize, state: &State) -> bool {
        let at = self.tokens.at(i);
        let dead = dead_code(self.unit, state);
        dead.checks_types(at)
            && !dead.in_class_template(at)
            && !self.facts.in_dead_code(at)
            && !skips_names(self.unit, state, at)
            && !in_default_argument(self.unit, at)
    }
}

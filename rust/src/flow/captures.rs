use std::cell::OnceCell;

use super::dead::{dead_code, DeadCode};
use super::lambda::{lambda_definitions, LambdaDefinition};
use super::tables::tables;
use crate::api::{function, is_perception_type};
use crate::base::opinion::{is_undeclared, Meaning, Opinion};
use crate::base::tokens::{Block, Facts, TokenIndex};
use crate::base::{
    has_entry_point, in_span, merge_spans, span_index, Finding, HashMap, HashSet, SpanIndex, State, Unit,
};
use crate::model::words::{Op, Symbol};
use crate::names::{declares, name_role, unevaluated_spans, Role};

const LONGEST_HEAD: usize = 512;

struct Lambda {
    start: usize,
    body: usize,
    end: usize,
    generic: bool,
    captured: Captured,
    told: HashSet<Symbol>,
    bound: OnceCell<HashMap<Symbol, usize>>,
}

enum Captured {
    All,
    Names(Vec<Symbol>),
    Unknown,
}

#[derive(Default)]
struct Constants {
    global: HashSet<Symbol>,
}

#[derive(Clone, Copy)]
struct Local {
    name: Symbol,
    at: usize,
    depth: usize,
    scopes: usize,
    is_constant: bool,
}

#[derive(Default)]
struct Locals {
    all: Vec<Local>,
    places: HashMap<Symbol, Vec<usize>>,
}

impl Locals {
    fn add(&mut self, local: Local) {
        self.places.entry(local.name).or_default().push(self.all.len());
        self.all.push(local);
    }

    fn cut(&mut self, count: usize) {
        for local in self.all.drain(count..) {
            if let Some(places) = self.places.get_mut(&local.name) {
                places.pop();
            }
        }
    }

    fn find(&self, name: Symbol) -> Option<Local> {
        Some(self.all[*self.places.get(&name)?.last()?])
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Plain,
    Lambda,
    Class,
}

struct Scope {
    end: usize,
    kind: Kind,
    count: usize,
}

struct Walk<'u> {
    unit: &'u Unit,
    state: &'u State,
    tokens: &'u TokenIndex,
    dead: &'u DeadCode,
    unevaluated: OnceCell<SpanIndex>,
    constants: OnceCell<Constants>,
    functions: OnceCell<HashSet<Symbol>>,
    variables: OnceCell<HashSet<Symbol>>,
    lambdas: HashMap<usize, Lambda>,
    wanted: HashSet<Symbol>,
    heads: HashMap<usize, (usize, usize)>,
    out: Vec<Finding>,
}

pub fn rule_captures(unit: &Unit, state: &State) -> Vec<Finding> {
    let (tokens, dead) = (TokenIndex::of(unit), dead_code(unit, state));
    let definitions = lambda_definitions(&unit.text, 0, unit.text.len());
    let lambdas: HashMap<usize, Lambda> =
        definitions.into_iter().filter_map(|found| read_lambda(tokens, found)).map(|one| (one.start, one)).collect();
    let mut wanted: HashSet<Symbol> = HashSet::default();
    let checked = lambdas.values().filter(|one| matches!(one.captured, Captured::Names(_)));
    let mut bodies: Vec<(usize, usize)> = checked.map(|one| (one.start, one.end)).collect();
    if bodies.is_empty() {
        return Vec::new();
    }
    bodies = merge_spans(bodies);
    for &(start, end) in &bodies {
        wanted.extend((start..end).filter_map(|i| tokens.name(i)));
    }
    let mut walk = Walk {
        unit,
        state,
        tokens,
        dead,
        unevaluated: OnceCell::new(),
        constants: OnceCell::new(),
        functions: OnceCell::new(),
        variables: OnceCell::new(),
        lambdas,
        wanted,
        heads: HashMap::default(),
        out: Vec::new(),
    };
    let mut functions: Vec<(usize, usize)> = Vec::new();
    for body in &tables(unit, state).bodies {
        let (head, start, end) =
            (token_at(tokens, body.head), token_at(tokens, body.start), token_at(tokens, body.end));
        walk.heads.insert(head, (start, end));
        if functions.last().is_none_or(|&(_, last)| head > last) {
            functions.push((head, end));
        }
    }
    let mut next = 0;
    for (start, end) in functions {
        while bodies.get(next).is_some_and(|body| body.0 < start) {
            next += 1;
        }
        if bodies.get(next).is_some_and(|body| body.0 < end) {
            walk.function(start, end);
        }
    }
    walk.out
}

pub fn token_at(tokens: &TokenIndex, at: usize) -> usize {
    let (mut low, mut high) = (0, tokens.len());
    while low < high {
        let middle = (low + high) / 2;
        if tokens.at(middle) < at {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

fn read_lambda(tokens: &TokenIndex, found: &LambdaDefinition) -> Option<Lambda> {
    let start = token_at(tokens, found.start);
    let (body, end) = (token_at(tokens, found.body), token_at(tokens, found.stop));
    let close =
        tokens.partner(start).filter(|_| tokens.is(start, Op::OpenBracket) && tokens.is(body, Op::OpenBrace))?;
    Some(Lambda {
        start,
        body,
        end,
        generic: found.generic,
        captured: read_captures(tokens, start, close),
        told: HashSet::default(),
        bound: OnceCell::new(),
    })
}

fn read_captures(tokens: &TokenIndex, open: usize, close: usize) -> Captured {
    let default = tokens.is(open + 1, Op::Amp) || tokens.is(open + 1, Op::Assign);
    if default && close == open + 2 {
        return Captured::All;
    }
    captured_names(tokens, open, close).map_or(Captured::Unknown, Captured::Names)
}

fn captured_names(tokens: &TokenIndex, open: usize, close: usize) -> Option<Vec<Symbol>> {
    let (mut out, mut k) = (Vec::new(), open + 1);
    while k < close {
        if tokens.is_word(k, Symbol::THIS) || tokens.is(k, Op::Star) && tokens.is_word(k + 1, Symbol::THIS) {
            k += 1 + usize::from(tokens.is(k, Op::Star));
        } else {
            k += usize::from(tokens.is(k, Op::Amp));
            let name = tokens.name(k)?;
            k += 1;
            if tokens.is(k, Op::Assign) {
                while k < close && !tokens.is(k, Op::Comma) {
                    let end = if tokens.is(k, Op::Less) { tokens.angle(k) } else { tokens.partner(k) };
                    k = end.filter(|&end| end > k).unwrap_or(k) + 1;
                }
            }
            out.push(name);
        }
        if k < close && !tokens.is(k, Op::Comma) {
            return None;
        }
        k += 1;
    }
    Some(out)
}

fn constants(tokens: &TokenIndex) -> Constants {
    let mut out = Constants::default();
    for i in 0..tokens.len() {
        let Some(name) = tokens.name(i) else { continue };
        let first = tokens.head(i);
        let is_used = tokens.is_word(first, Symbol::USING) && tokens.is(i.wrapping_sub(1), Op::Scope);
        if is_used && tokens.is(i + 1, Op::Semicolon) {
            out.global.insert(name);
        }
        let opens_file = |up: usize| {
            tokens.is_word(up.wrapping_sub(1), Symbol::NAMESPACE) || tokens.is_word(up.wrapping_sub(3), Symbol::INLINE)
        };
        let initialized = [Op::Assign, Op::OpenBrace, Op::OpenParen].iter().any(|&op| tokens.is(i + 1, op));
        let is_visible = match tokens.context(i) {
            Block::File => true,
            Block::Namespace => tokens.parent(i).is_some_and(opens_file),
            _ => false,
        };
        let is_constant = |k| tokens.is_word(k, Symbol::CONST) || tokens.is_word(k, Symbol::CONSTEXPR);
        if initialized && is_visible && (first..i.min(first + LONGEST_HEAD)).any(is_constant) {
            out.global.insert(name);
        }
    }
    out
}

fn constant_functions(tokens: &TokenIndex) -> HashSet<Symbol> {
    const ENDS: [Op; 4] = [Op::OpenParen, Op::Assign, Op::Semicolon, Op::OpenBrace];
    let mut out = HashSet::default();
    for i in 0..tokens.len() {
        if tokens.is_word(i, Symbol::CONSTEXPR) || tokens.is_word(i, Symbol::CONSTEVAL) {
            let end = (i + 1..tokens.len()).find(|&k| ENDS.iter().any(|&op| tokens.is(k, op)));
            out.extend(end.and_then(|end| tokens.name(end - 1)));
        }
    }
    out
}

impl Walk<'_> {
    fn function(&mut self, first: usize, last: usize) {
        let tokens = self.tokens;
        let mut scopes: Vec<Scope> = Vec::new();
        let mut locals = Locals::default();
        let mut inside: Vec<usize> = Vec::new();
        for i in first..=last {
            while let Some(scope) = scopes.pop_if(|scope| scope.end < i) {
                locals.cut(scope.count);
                if scope.kind == Kind::Lambda {
                    inside.pop();
                }
            }
            let count = locals.all.len();
            let open = |end, kind| Scope { end, kind, count };
            if let Some(&(_, end)) = self.heads.get(&i) {
                scopes.push(open(end, Kind::Plain));
                continue;
            }
            if i > 0 && tokens.is(i - 1, Op::CloseBracket) {
                let start = tokens.partner(i - 1).filter(|start| self.lambdas.contains_key(start));
                if let Some(start) = start {
                    let lambda = &self.lambdas[&start];
                    scopes.push(open(lambda.end, Kind::Lambda));
                    inside.push(start);
                    let (depth, scopes) = (inside.len(), scopes.len());
                    if let Captured::Names(names) = &lambda.captured {
                        for &name in names {
                            locals.add(Local { name, at: start, depth, scopes, is_constant: false });
                        }
                    }
                }
            }
            match tokens.word(i) {
                Some(Symbol::FOR | Symbol::IF | Symbol::WHILE | Symbol::SWITCH | Symbol::CATCH) => {
                    if let Some(end) = self.controlled(i, last) {
                        scopes.push(open(end, Kind::Plain));
                    }
                    continue;
                }
                None if tokens.is(i, Op::OpenBrace) => {
                    let kind = if tokens.block(i) == Some(Block::Type) { Kind::Class } else { Kind::Plain };
                    if tokens.block(i) != Some(Block::Init) {
                        scopes.push(open(tokens.partner(i).unwrap_or(last), kind));
                    }
                    continue;
                }
                None => continue,
                _ => {}
            }
            let Some(name) = tokens.name(i).filter(|name| self.wanted.contains(name)) else { continue };
            let at = tokens.at(i);
            let size = tokens.end(i) - at;
            if declares(self.unit, at, size) {
                let is_constant = if self.is_surely_a_name(i) { self.declared(i) } else { Some(true) };
                if let Some(is_constant) = is_constant {
                    locals.add(Local { name, at: i, depth: inside.len(), scopes: scopes.len(), is_constant });
                }
                continue;
            }
            if inside.is_empty() || tokens.is(i + 1, Op::Scope) {
                continue;
            }
            let Some(local) = locals.find(name) else { continue };
            let in_class = || scopes[local.scopes..].iter().any(|scope| scope.kind == Kind::Class);
            if local.depth < inside.len() && !local.is_constant && !in_class() {
                let mut around = inside[local.depth..].iter().rev();
                let start = around.find(|start| !matches!(self.lambdas[start].captured, Captured::All)).copied();
                let in_dead_code = |start: usize| self.dead.is_uninstantiated(tokens.at(start).saturating_sub(1));
                if let Some(start) = start.filter(|&start| !in_dead_code(inside[0]) && !in_dead_code(start)) {
                    self.outside(start, &local, i);
                }
            }
        }
    }

    /// Not the type in `const S& s`, which `declares` takes for a name.
    fn is_surely_a_name(&self, i: usize) -> bool {
        const BEFORE_TYPE: [Symbol; 9] = [
            Symbol::CONST,
            Symbol::VOLATILE,
            Symbol::STATIC,
            Symbol::CONSTEXPR,
            Symbol::TYPENAME,
            Symbol::EXTERN,
            Symbol::MUTABLE,
            Symbol::INLINE,
            Symbol::FRIEND,
        ];
        let tokens = self.tokens;
        let is_behind_a_type = [Op::Star, Op::Amp, Op::Greater].iter().any(|&op| tokens.is(i.wrapping_sub(2), op));
        !(tokens.word(i.wrapping_sub(1)).is_some_and(|word| BEFORE_TYPE.contains(&word)) && !is_behind_a_type
            || [Op::Star, Op::Amp, Op::And, Op::Less, Op::Greater, Op::Scope].iter().any(|&op| tokens.is(i + 1, op))
            || tokens.is_name(i + 1))
    }

    fn controlled(&self, keyword: usize, last: usize) -> Option<usize> {
        let tokens = self.tokens;
        let mut k = keyword;
        loop {
            let open = (k + 1..k + 3).find(|&open| tokens.is(open, Op::OpenParen))?;
            k = tokens.partner(open)? + 1;
            const CONTROL: [Symbol; 4] = [Symbol::FOR, Symbol::IF, Symbol::WHILE, Symbol::SWITCH];
            if !tokens.word(k).is_some_and(|word| CONTROL.contains(&word)) {
                break;
            }
        }
        while k < last {
            if tokens.is(k, Op::OpenBrace) {
                let end = tokens.partner(k)?;
                if tokens.block(k) != Some(Block::Init) && tokens.block(k) != Some(Block::Lambda) {
                    return Some(end);
                }
                k = end;
            } else if tokens.is(k, Op::Semicolon) {
                return Some(k);
            } else if tokens.is(k, Op::CloseBrace) {
                return None;
            } else if tokens.is(k, Op::OpenParen) || tokens.is(k, Op::OpenBracket) {
                k = tokens.partner(k)?;
            }
            k += 1;
        }
        None
    }

    fn declared(&self, i: usize) -> Option<bool> {
        let tokens = self.tokens;
        let bindings = tokens.parent(i).filter(|&up| tokens.is(up, Op::OpenBracket));
        if bindings.is_some_and(|open| !self.binds(open)) {
            return None;
        }
        const TYPES: [Symbol; 4] = [Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::ENUM];
        if i > 0 && tokens.word(i - 1).is_some_and(|word| TYPES.contains(&word)) {
            return Some(true);
        }
        let place = bindings.unwrap_or(i);
        let up = tokens.parent(place).filter(|&up| tokens.is(up, Op::OpenParen));
        let mut first = tokens.head(place);
        if let Some(open) = up {
            let last = open.checked_sub(1)?;
            const HEADS: [Symbol; 5] = [Symbol::FOR, Symbol::IF, Symbol::WHILE, Symbol::SWITCH, Symbol::CATCH];
            let is_head = tokens.word(last).is_some_and(|word| HEADS.contains(&word));
            let is_parameter = self.heads.contains_key(&last)
                || tokens.is(last, Op::CloseBracket)
                    && tokens.partner(last).is_some_and(|start| self.lambdas.contains_key(&start));
            if !is_head && !is_parameter {
                return None;
            }
            let after = bindings.and_then(|open| tokens.partner(open)).unwrap_or(i) + 1;
            if tokens.is_word(last, Symbol::FOR) && tokens.is(after, Op::Colon) {
                return Some(tokens.is(after + 1, Op::OpenBrace) && !tokens.is_word(i - 1, Symbol::INT32));
            }
            if let Some(list) = bindings.filter(|_| is_head) {
                let is_asked = tokens.is_word(last, Symbol::IF) && list == open + 2 && self.is_first(open, list);
                return Some(!(is_asked && self.binds_a_pair(list)));
            }
            if is_head && !self.is_asked(last, open, i) {
                return Some(true);
            }
            if is_parameter {
                return Some(false);
            }
        } else if tokens.parent(place).is_some_and(|up| !tokens.is(up, Op::OpenBrace)) {
            return None;
        }
        first = first.min(place);
        let is_object = tokens.is_number(i + 2)
            || tokens.is_literal(i + 2)
            || self.copies_a_string(i)
            || tokens.is_word(i.wrapping_sub(2), Symbol::CONST) && self.is_computed(i);
        if tokens.is(i + 1, Op::OpenParen) && !is_object {
            return Some(true);
        }
        if place - first > LONGEST_HEAD {
            return Some(true);
        }
        if tokens.is(i - 1, Op::And) {
            let is_number = tokens.is(i + 1, Op::Assign) && tokens.is_number(i + 2) && tokens.is(i + 3, Op::Semicolon);
            let is_auto = first + 2 == i && tokens.is_word(first, Symbol::AUTO);
            let is_int = first + 2 == i && tokens.is_word(first, Symbol::INT32);
            return Some(!(is_auto && is_number || (is_auto || is_int) && self.is_called(i, Op::Semicolon)));
        }
        let has = |word| (first..place).any(|k| tokens.is_word(k, word));
        if [Symbol::CONSTEXPR, Symbol::STATIC, Symbol::EXTERN].into_iter().any(has) {
            return Some(true);
        }
        if !has(Symbol::CONST) {
            return Some(false);
        }
        if let Some(open) = bindings {
            return Some(!tokens.is(open - 1, Op::Amp) && !self.binds_a_pair(open));
        }
        Some(!self.needs_storage(i))
    }

    /// Only kinds of `const` objects the compiler refuses without a capture.
    fn needs_storage(&self, i: usize) -> bool {
        let (tokens, facts, last) = (self.tokens, Facts::of(self.unit), i - 1);
        if tokens.is(last, Op::Amp) || tokens.is(last, Op::Star) {
            return true;
        }
        let starts = |ops: &[Op]| tokens.op(i + 1).is_some_and(|op| ops.contains(&op));
        let Some(word) = tokens.word(last) else {
            const OBJECTS: [(&str, &[Op]); 5] = [
                ("map", &[Op::Assign, Op::Semicolon]),
                ("optional", &[Op::Assign]),
                ("pair", &[Op::OpenParen]),
                ("set", &[Op::Assign]),
                ("vector", &[Op::Assign, Op::OpenBrace, Op::OpenParen, Op::Semicolon]),
            ];
            let Some(k) =
                tokens.angle(last).filter(|_| tokens.is(last, Op::Greater)).and_then(|open| open.checked_sub(1))
            else {
                return false;
            };
            if !tokens.is(k.wrapping_sub(1), Op::Scope) {
                return starts(&[Op::OpenBrace]) && tokens.name(k).is_some_and(|name| facts.is_single_struct(name));
            }
            let text = tokens.text(self.unit, k);
            let is_std = tokens.is_word(k.wrapping_sub(2), Symbol::STD);
            return is_std && OBJECTS.iter().any(|&(name, ops)| name == text && starts(ops));
        };
        match word {
            Symbol::CONST => tokens.is(last - 1, Op::Star),
            Symbol::FLOAT32 | Symbol::FLOAT64 if tokens.is_number(i + 2) => {
                tokens.is(i + 1, Op::Assign) && tokens.is(i + 3, Op::Semicolon)
            }
            Symbol::STRING => {
                let is_copy = starts(&[Op::OpenParen]) && !tokens.is_literal(i + 2);
                let is_std = tokens.is_word(last.wrapping_sub(2), Symbol::STD);
                is_std && !is_copy && starts(&[Op::Assign, Op::OpenParen, Op::Semicolon])
            }
            Symbol::AUTO => self.is_float(i) || self.is_computed(i),
            Symbol::INT32 if starts(&[Op::OpenBracket]) => {
                tokens.is_number(i + 2) || tokens.is(i + 2, Op::CloseBracket)
            }
            Symbol::INT32
            | Symbol::INT64
            | Symbol::UINT32
            | Symbol::UINT64
            | Symbol::BOOL
            | Symbol::FLOAT32
            | Symbol::FLOAT64 => self.is_computed(i),
            _ if facts.is_type(word) => facts.is_single_struct(word) && starts(&[Op::Assign, Op::OpenBrace]),
            _ => match tokens.text(self.unit, last) {
                "color" | "vec3" => starts(&[Op::OpenParen]),
                "vec2" => {
                    starts(&[Op::OpenParen])
                        || starts(&[Op::Assign]) && tokens.word(i + 2) == Some(word) && tokens.is(i + 3, Op::OpenParen)
                }
                _ => false,
            },
        }
    }

    fn is_float(&self, i: usize) -> bool {
        let (tokens, value) = (self.tokens, self.tokens.text(self.unit, i + 2));
        let is_literal = tokens.is_number(i + 2) && value.contains('.') && !value.starts_with("0x");
        is_literal && tokens.is(i + 1, Op::Assign) && tokens.is(i + 3, Op::Semicolon)
    }

    fn copies_a_string(&self, i: usize) -> bool {
        let (tokens, facts) = (self.tokens, Facts::of(self.unit));
        tokens.is_word(i - 1, Symbol::STRING)
            && tokens.is(i + 3, Op::CloseParen)
            && tokens.name(i + 2).is_some_and(|name| facts.is_value(name) && !facts.is_type(name))
    }

    fn only_variables(&self) -> HashSet<Symbol> {
        const BEFORE: [Op; 5] = [Op::OpenParen, Op::OpenBrace, Op::CloseBrace, Op::Semicolon, Op::Comma];
        const TYPES: [Symbol; 3] = [Symbol::INT32, Symbol::INT64, Symbol::BOOL];
        let tokens = self.tokens;
        let is_variable = |k: usize| {
            let in_function = |up| tokens.is(up, Op::OpenParen) || tokens.block(up) == Some(Block::Function);
            let in_file = || {
                tokens.is_word(k - 1, Symbol::INT32) && tokens.is(k + 1, Op::Assign) && tokens.context(k) == Block::File
            };
            tokens.word(k - 1).is_some_and(|word| TYPES.contains(&word))
                && (k == 1 || tokens.op(k - 2).is_some_and(|op| BEFORE.contains(&op)))
                && tokens.parent(k).map_or_else(in_file, in_function)
        };
        let names = (1..tokens.len()).filter_map(|k| Some((tokens.name(k)?, k)));
        let mut out: HashSet<Symbol> = names.clone().filter(|&(_, k)| is_variable(k)).map(|one| one.0).collect();
        for (name, k) in names {
            let is_other = || !is_variable(k) && declares(self.unit, tokens.at(k), tokens.end(k) - tokens.at(k));
            if out.contains(&name) && is_other() {
                out.remove(&name);
            }
        }
        out
    }

    fn is_computed(&self, i: usize) -> bool {
        let (tokens, start) = (self.tokens, i + 2);
        let is_wrapped = tokens.is_word(i - 1, Symbol::INT32) && self.call_end(i, start).is_some();
        let ends: &[Op] = match tokens.op(i + 1) {
            Some(Op::Assign) => &[Op::Semicolon, Op::CloseParen],
            Some(Op::OpenParen) if is_wrapped => &[Op::CloseParen],
            Some(Op::OpenBrace) if is_wrapped => &[Op::CloseBrace],
            _ => return false,
        };
        let Some(mut end) = self.runtime_end(i, start) else { return false };
        let operator = match tokens.word(i - 1) {
            Some(Symbol::INT32) => Some(Op::Plus),
            Some(Symbol::BOOL) => Some(Op::Greater),
            _ => None,
        };
        if operator.is_some_and(|op| tokens.is(end, op)) && tokens.is_number(end + 1) {
            end += 2;
        }
        tokens.op(end).is_some_and(|op| ends.contains(&op))
    }

    fn runtime_end(&self, i: usize, k: usize) -> Option<usize> {
        const TYPES: [Symbol; 4] = [Symbol::INT32, Symbol::INT64, Symbol::BOOL, Symbol::AUTO];
        let tokens = self.tokens;
        if tokens.is_word(i - 1, Symbol::INT32) {
            if tokens.is_word(k, Symbol::STATIC_CAST) {
                let is_cast = tokens.is_word(k + 2, Symbol::INT32)
                    && tokens.is(k + 3, Op::Greater)
                    && tokens.is(k + 4, Op::OpenParen);
                let end = self.call_end(i, k + 5).filter(|&end| is_cast && tokens.is(end, Op::CloseParen))?;
                return Some(end + 1);
            }
            if tokens.is_word(k, Symbol::STD) && tokens.text(self.unit, k + 2) == "abs" {
                let is_negative = tokens.is(k + 3, Op::OpenParen) && tokens.is(k + 4, Op::Minus);
                return (is_negative && tokens.is_number(k + 5) && tokens.is(k + 6, Op::CloseParen)).then_some(k + 7);
            }
        }
        let is_variable = || {
            tokens.word(i - 1).is_some_and(|word| TYPES.contains(&word))
                && tokens
                    .name(k)
                    .is_some_and(|name| self.variables.get_or_init(|| self.only_variables()).contains(&name))
        };
        self.call_end(i, k).or_else(|| is_variable().then_some(k + 1))
    }

    fn call_end(&self, i: usize, k: usize) -> Option<usize> {
        const CLOCKS: [&str; 3] = ["_ms", "_ns", "_us"];
        let tokens = self.tokens;
        let name = tokens.name(k).filter(|_| tokens.is(k + 1, Op::OpenParen))?;
        let close = k + 2 + usize::from(tokens.is_number(k + 2));
        let facts = Facts::of(self.unit);
        let is_host = || {
            let text = tokens.text(self.unit, k);
            [Symbol::INT64, Symbol::UINT64, Symbol::AUTO].iter().any(|&word| tokens.is_word(i - 1, word))
                && close == k + 2
                && function(text).is_some()
                && CLOCKS.iter().any(|end| text.ends_with(end))
        };
        let is_runtime = (facts.returns.contains_key(&name) || is_host())
            && !facts.is_type(name)
            && !facts.is_value(name)
            && !self.functions.get_or_init(|| constant_functions(tokens)).contains(&name);
        (is_runtime && tokens.is(close, Op::CloseParen)).then_some(close + 1)
    }

    fn is_called(&self, i: usize, last: Op) -> bool {
        self.tokens.is(i + 1, Op::Assign) && self.call_end(i, i + 2).is_some_and(|end| self.tokens.is(end, last))
    }

    fn is_asked(&self, keyword: usize, open: usize, i: usize) -> bool {
        let tokens = self.tokens;
        let is_int = tokens.is_word(i - 1, Symbol::INT32);
        let is_number = i == open + 2 && is_int;
        match tokens.word(keyword) {
            Some(Symbol::FOR | Symbol::CATCH) => true,
            Some(Symbol::IF) => {
                let is_const = i == open + 3 && is_int && tokens.is_word(open + 1, Symbol::CONST);
                let is_true = i == open + 2
                    && tokens.is_word(i - 1, Symbol::BOOL)
                    && tokens.is(i + 1, Op::Assign)
                    && tokens.is_word(i + 2, Symbol::TRUE)
                    && tokens.is(i + 3, Op::CloseParen);
                self.is_first(open, i) || is_true || (is_number || is_const) && self.is_called(i, Op::CloseParen)
            }
            Some(Symbol::WHILE) => is_number && self.is_called(i, Op::CloseParen),
            Some(Symbol::SWITCH) => is_number && self.is_first(open, i),
            _ => false,
        }
    }

    fn is_first(&self, open: usize, i: usize) -> bool {
        let tokens = self.tokens;
        let close = tokens.partner(open).unwrap_or(open);
        (i + 1..close).any(|k| tokens.parent(k) == Some(open) && tokens.is(k, Op::Semicolon))
    }

    fn binds_a_pair(&self, open: usize) -> bool {
        let tokens = self.tokens;
        tokens.partner(open).is_some_and(|close| {
            tokens.is(close + 1, Op::Assign)
                && tokens.is_word(close + 2, Symbol::STD)
                && tokens.text(self.unit, close + 4) == "make_pair"
                && tokens.is(close + 5, Op::OpenParen)
        })
    }

    fn binds(&self, open: usize) -> bool {
        let last = open.wrapping_sub(1);
        let by_reference = self.tokens.is(last, Op::Amp);
        self.tokens.is_word(last.wrapping_sub(usize::from(by_reference)), Symbol::AUTO)
    }

    fn outside(&mut self, start: usize, local: &Local, i: usize) {
        let (unit, tokens) = (self.unit, self.tokens);
        let lambda = &self.lambdas[&start];
        let (body, end) = (lambda.body, lambda.end);
        let (name, Captured::Names(names)) = (local.name, &lambda.captured) else { return };
        let is_read = self.dead.looks_up_names(tokens.at(local.at));
        if names.contains(&name) || i < body || lambda.told.contains(&name) || !is_read {
            return;
        }
        let at = tokens.at(i);
        let unevaluated = || span_index(merge_spans(unevaluated_spans(&unit.text)));
        if in_span(self.unevaluated.get_or_init(unevaluated), at) || self.dead.is_discarded(at) && lambda.generic {
            return;
        }
        let role = |i: usize| name_role(unit, tokens.at(i), tokens.end(i) - tokens.at(i));
        if role(i) != Role::Use {
            return;
        }
        let text = tokens.text(unit, i);
        let bound = || {
            let names = (start..end).filter_map(|k| Some((tokens.name(k)?, k)));
            let mut out: HashMap<Symbol, usize> = HashMap::default();
            for (name, k) in names.filter(|&(name, k)| self.wanted.contains(&name) && role(k) == Role::Binding) {
                out.entry(name).or_insert(k);
            }
            out
        };
        const AFTER_TYPE: [Op; 7] = [Op::Star, Op::Amp, Op::And, Op::OpenParen, Op::OpenBrace, Op::Less, Op::Greater];
        let facts = Facts::of(unit);
        let is_enum = facts.enums.contains_key(&name);
        let ends = tokens.is(i + 1, Op::Semicolon);
        let hides_enum =
            || ends && (1..tokens.len()).any(|k| tokens.name(k) == Some(name) && tokens.is_word(k - 1, Symbol::ENUM));
        let is_hidden =
            facts.is_single_struct(name) && !is_enum && tokens.op(i + 1).is_none_or(|op| op == Op::OpenParen);
        let may_be_type = !is_hidden && tokens.op(i + 1).is_none_or(|op| AFTER_TYPE.contains(&op));
        let constants = self.constants.get_or_init(|| constants(tokens));
        let unsure = constants.global.contains(&name)
            || !ends && is_perception_type(text)
            || (may_be_type || is_enum && !hides_enum()) && facts.is_type(name)
            || self.state.macros.contains(text)
            || self.starts_in_own_initializer(local.at, start)
            || lambda.bound.get_or_init(bound).get(&name).is_some_and(|&first| first < i);
        if let Some(lambda) = self.lambdas.get_mut(&start) {
            lambda.told.insert(name);
        }
        let is_captured = || {
            let first = tokens.at(start);
            Opinion::of(unit).is_none_or(|known| matches!(*known.at(at), Meaning::Local(declared) if declared < first))
        };
        if !unsure && is_captured() {
            let (file, line) = unit.at(tokens.line(unit, i));
            let message = format!("`{text}` is not captured by this lambda; it is a local of the enclosing function");
            let advisory = !has_entry_point(unit) && self.has_an_unknown_initializer(local.at);
            self.out.push(Finding::new("scope", file, line, message).with_advisory(advisory));
        }
    }

    /// `const auto& a = LIMIT;` is a constant if the file that includes this one says so.
    fn has_an_unknown_initializer(&self, declared: usize) -> bool {
        let tokens = self.tokens;
        let mut own = (declared + 1..tokens.len()).take_while(|&k| !tokens.is(k, Op::Semicolon));
        own.any(|k| tokens.is_name(k) && is_undeclared(self.unit, tokens.at(k)))
    }

    fn starts_in_own_initializer(&self, declared: usize, start: usize) -> bool {
        let tokens = self.tokens;
        let mut k = declared + 1;
        while k < start {
            if tokens.is(k, Op::Semicolon) || tokens.is(k, Op::CloseBrace) || tokens.is(k, Op::CloseParen) {
                return false;
            }
            k = tokens.partner(k).filter(|&end| end > k && end < start).unwrap_or(k) + 1;
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<String> {
        let unit = Unit::new(text, "x.em").unwrap();
        rule_captures(&unit, &State::default()).into_iter().map(|one| one.message).collect()
    }

    #[test]
    fn locals_need_a_capture() {
        for text in [
            "void f() { int32 a = 1; auto h = []() { return a; }; }",
            "void f() { int32 a = 1; auto h = [&]() { auto k = []() { return a; }; }; }",
            "void f() { int32 a = 1; auto h = []() { auto k = [a]() { return a; }; }; }",
            "void f(const std::string& a) { auto h = [](auto x) { return a; }; }",
            "void f() { std::string a(\"x\"); auto h = []() { return a; }; }",
            "enum e_t { a }; void f() { int32 a = 1; auto h = []() { return a; }; }",
            "struct a { }; void f() { int32 a = 1; auto h = []() { return a; }; }",
            "struct S { static const int32 a = 1; void f(int32 a) { auto h = []() { return a; }; } };",
            "namespace n { const int32 a = 1; } void f() { int32 a = 1; auto h = []() { return a; }; }",
            "void f() { int32 a = 1; auto h = []() { auto k = [&]() { return a; }; }; }",
            "void f() { int32 a = 1; auto h = [](auto x) { auto k = []() { return a; }; }; }",
            "void f() { if (int32 a = 1; a > 0) { auto h = []() { return a; }; } }",
            "int32 g() { return 1; } void f() { const int32 a = g(); auto h = []() { return a; }; }",
            "void f() { const char* a = \"x\"; auto h = []() { return a; }; }",
            "void f() { for (const auto& a : v) { auto h = []() { return a; }; } }",
            "void f() { for (auto& [a, b] : m) { auto h = []() { return a; }; } }",
            "void f() { for (const int32 a : v) { auto h = []() { return a; }; } }",
            "void f() { for (auto [a, b] : m) { auto h = []() { return a; }; } }",
            "void f() { for (S& a : v) { auto h = []() { return a; }; } }",
            "int32 g() { return 1; } void f() { while (int32 a = g()) { auto h = []() { return a; }; } }",
            "int32 g() { return 1; } void f() { if (int32 a = g()) { auto h = []() { return a; }; } }",
            "int32 g() { return 1; } void f() { auto&& a = g(); auto h = []() { return a; }; }",
            "int32 g(int32 x) { return x; } void f() { const auto a = g(1); auto h = []() { return a; }; }",
            "void f(int32 p) { const int64 a = p; auto h = []() { return a; }; }",
            "void f() { const std::map<int32, int32> a; auto h = []() { return a; }; }",
            "void f() { const int32 a[2] = { 1, 2 }; auto h = []() { return a; }; }",
            "void f() { const float64 a = 1; auto h = []() { return a; }; }",
            "void f() { std::string b; std::string a(b); auto h = []() { return a; }; }",
            "namespace n { const int32 a = 1; void f() { int32 a = 1; auto h = []() { return a; }; } }",
            "struct a { }; void f() { int32 a = 1; auto h = []() { a b; }; }",
            "enum a { b }; void f() { int32 a = 1; auto h = []() { return a; }; }",
            "void f() { for (int32 a : { 1, 2 }) { auto h = []() { return a; }; } }",
            "namespace n { constexpr int32 a = 1; void f() { int32 a = 1; auto h = []() { return a; }; } }",
            "void f() { const std::vector<int32> a(3); auto h = []() { return a; }; }",
            "void f() { const std::vector<int32> a{ 1, 2 }; auto h = []() { return a; }; }",
            "void f() { const std::set<int32> a = { 1 }; auto h = []() { return a; }; }",
            "void f() { const std::string a(\"x\"); auto h = []() { return a; }; }",
            "void f() { const std::string a; auto h = []() { return a; }; }",
            "struct S { int32 v; }; void f() { const S a{ 1 }; auto h = []() { return a; }; }",
            "template<typename T> struct S { T t; }; void f() { const S<int32> a{ 1 }; auto h = []() { return a; }; }",
            "void f() { const color a(1, 2, 3, 4); auto h = []() { return a; }; }",
            "void f() { const vec2 a = vec2(1.0, 2.0); auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { const float32 a = g(); auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { const int32 a = g() + 1; auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { const int32 a = static_cast<int32>(g()); auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { const int32 a{ g() }; auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { const int32 a(g()); auto h = []() { return a; }; }",
            "void f() { const int32 a = std::abs(-2) + 1; auto h = []() { return a; }; }",
            "void f() { const auto a = time_ms(); auto h = []() { return a; }; }",
            "void f() { int32 b = 1; const bool a = b > 0; auto h = []() { return a; }; }",
            "void f() { bool b = true; const auto a = b; auto h = []() { return a; }; }",
            "int32 b = 1; void f() { const int32 a = b; auto h = []() { return a; }; }",
            "void f() { const auto [a, b] = std::make_pair(1, 2); auto h = []() { return a; }; }",
            "void f() { auto&& a = 1; auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { int32&& a = g(); auto h = []() { return a; }; }",
            "void f() { const int32 a[] = { 1, 2 }; auto h = []() { return a; }; }",
            "int32 g() { return 1; } void f() { if (const int32 a = g()) { auto h = []() { return a; }; } }",
            "void f() { if (bool a = true) { auto h = []() { return a; }; } }",
            "void f() { if (auto [a, b] = std::make_pair(1, 2); a > 0) { auto h = []() { return a; }; } }",
            "void f() { int32 a = 1; auto h = []() { int32 b = a; int32 a = 2; return b; }; }",
            "template<typename T> struct S { void f(int32 a) { auto h = []() { return a; }; } }; void g() { S<int32> s; s.f(1); }",
        ] {
            let message = "`a` is not captured by this lambda; it is a local of the enclosing function";
            assert_eq!(found(text), [message], "{text}");
        }
    }

    #[test]
    fn other_names_need_none() {
        for text in [
            "void f() { using Num = int32; auto h = [](int64 k) { return (Num)k; }; h(1); }",
            "void f() { using Num = int32; auto h = []() { std::map<Num, int32> m; return m.size(); }; h(); }",
            "void f() { using Num = int32; auto h = []() { std::array<Num, 3> m = {}; return m[0]; }; h(); }",
            "void f() { using Num = int32; auto h = []() { Num* p = new Num; delete p; }; h(); }",
            "void f() { typedef int32 Num; auto h = []() { std::vector<Num> v; return v.size(); }; h(); }",
            "void f() { struct S { int32 a; auto g() const { return [*this](int32 x) { return x + a; }; } }; }",
            "void f() { struct S { int32 a; auto g() { return [this](int32 x) { a += x; return a; }; } }; }",
            "void f() { struct S { int32 a; auto g() { return [&, this]() { return a; }; } }; }",
            "void f() { struct S { int32 a; auto g() { return [this]() { return [this]() { return a; }; }; } }; }",
            "void f() { struct S { int32 a; auto g() { return [=]() { return [this]() { return a; }; }; } }; }",
            "void f() { int32 a = 1; struct S { int32 a; auto g() { return [this]() { return a; }; } }; }",
            "int64 a(int64); void f() { int64 a(int64); auto h = []() { return a(2.5); }; }",
            "void f() { int32 a = 1; auto h = []() { struct S { int32 a; int32 g() { return a; } }; }; }",
            "void f() { int32 a = 1; struct S { void g() { auto h = []() { return a; }; } }; }",
            "int32 a; void f() { auto k = [](int32 a) { return a; }; auto h = []() { return a; }; }",
            "int32 a; void f() { for (int32 a = 0; a < 2; a++) g(a); auto h = []() { return a; }; }",
            "int32 a; void f() { auto k = [a = 1]() { return a; }; auto h = []() { return a; }; }",
            "constexpr int32 g() { return 1; } void f() { const int32 a = g(); auto h = []() { return a; }; }",
            "void f() { const auto a = 1; const bool b = true; auto h = []() { return b ? a : 2; }; }",
            "void f() { while (int32 a = g()) { auto h = []() { return a; }; } }",
            "void f() { for (auto a : { 1, 2 }) { auto h = []() { return a; }; } }",
            "void f() { auto&& a = g(); auto h = []() { return a; }; }",
            "namespace { constexpr int32 a = 1; void f() { int32 a = 1; auto h = []() { return a; }; } }",
            "namespace n { constexpr int32 a = 1; } using n::a; void f() { int32 a = 1; auto h = []() { return a; }; }",
            "enum class a { b }; void f() { int32 a = 1; auto h = []() { return a; }; }",
            "void f() { const int32 a = std::max(1, 2); auto h = []() { return a; }; }",
            "void f() { const int32 a{ 1 }; const int32 b(1); auto h = []() { return a + b; }; }",
            "void f() { static int32 a = 1; auto h = []() { return a; }; }",
            "void f() { if (const int32 a = 1; a > 0) { auto h = []() { return a; }; } }",
            "void f() { for (const int32 a = 0; a < 1;) { auto h = []() { return a; }; } }",
            "void f() { struct a { }; auto h = []() { a b; }; }",
            "void f() { const int32 b = 1; const int32 a = b; auto h = []() { return a; }; }",
            "const int32 b = 1; void f() { const int32 a = b; auto h = []() { return a; }; }",
            "void f() { const int32 a = 3; const auto b = \"x\"; auto h = []() { return b ? a : 2; }; }",
            "template<typename T> struct S { void f(int32 a) { auto h = []() { return a; }; } };",
            "template<typename T> void f(T t) { int32 a = 1; auto h = [](auto x) { auto k = []() { return a; }; }; }",
            "void f() { const int32 a = g(); auto h = []() { return a; }; }",
            "void f() { int32 a = 1; auto h = []() { return sizeof(a); }; }",
            "void f() { int32 a = 1; auto h = [](w_t w) { return w.a; }; }",
            "void f() { int32 a = 1; auto h = [=]() { return a; }; auto k = [&, b = 1]() { return a; }; }",
            "template<typename T> void f(T t) { int32 a = 1; auto h = []() { return a; }; }",
        ] {
            assert_eq!(found(text), [""; 0], "{text}");
        }
    }
}

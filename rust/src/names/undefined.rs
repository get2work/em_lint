use super::listed::listed;
use super::undeclared::skips_names;
use crate::api::METHODS;
use crate::base::opinion::{means_function, requires_body};
use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{HashMap, HashSet, State, Unit, KEYWORDS, NUMERIC};
use crate::flow::{dead_code, in_default_argument, word_index};
use crate::model::program::{DeclKind, Init, ScopeKind};
use crate::model::syntax::{ExprKind, StmtKind};
use crate::model::words::{Op, Symbol};

pub(super) struct UndefinedCall {
    pub kind: &'static str,
    pub name: String,
    pub at: usize,
    pub declared: usize,
    pub external: bool,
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
    bindings: Vec<u32>,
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
    reader.resolve_shadows(&mut uses);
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
        let first = head + usize::from(self.text(head) == "extern" && tokens.context(head) == Block::File);
        first < name
            && (first..name).all(is_type)
            && !tokens.is(name - 1, Op::Scope)
            && !NOT_A_FUNCTION.contains(&self.text(first))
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
            if !is_member && !is_used && (ends_type || is_bound || KEYWORDS.contains(word) && word != "return")
                || is_marked && tokens.is(i + 1, Op::Assign)
            {
                uses.bindings.push(tokens.at(i) as u32);
            }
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
        } else if (is_plain || self.is_in_a_list(i) && in_default_argument(self.unit, tokens.at(i)))
            && !(i + 2..close).any(|k| tokens.is(k, Op::Ellipsis))
        {
            uses.calls.push(Call { i, given: self.parts(i + 2, close).len(), is_member });
        }
    }

    fn resolve_shadows(&self, uses: &mut HashMap<Symbol, Uses>) {
        let needs_proof = |one: &&mut Uses| !one.unclear && !one.bindings.is_empty() && !one.calls.is_empty();
        let mut shadowed = uses.values_mut().filter(needs_proof).peekable();
        if shadowed.peek().is_none() {
            return;
        }
        let proof = crate::model::Analysis::wait(self.unit).ok().flatten().and_then(|model| {
            model.ask(|typer| {
                if typer.selected_prototypes.is_empty() {
                    return None;
                }
                let mut locals = HashSet::default();
                for decl in &typer.program.decls {
                    if decl.kind == DeclKind::Import {
                        return None;
                    }
                    let scope = typer.program.scope_of(decl.scope);
                    if matches!(decl.kind, DeclKind::Variable | DeclKind::Parameter | DeclKind::Binding)
                        && matches!(scope.kind, ScopeKind::Function | ScopeKind::Block)
                        && !scope.unsure
                    {
                        locals.insert(decl.at);
                    }
                }
                let program = &typer.program;
                let mut calls = HashMap::default();
                let mut direct = |expr| {
                    let ExprKind::Call { callee, .. } = program.expr_kind(expr) else { return };
                    let ExprKind::Name { path, .. } = program.expr_kind(callee) else { return };
                    let [part] = program.path(path) else { return };
                    if let Some(&declared) = typer.selected_prototypes.get(&part.at) {
                        calls.insert(part.at, declared);
                    }
                };
                for &(stmt, _) in &program.stmts {
                    match stmt {
                        StmtKind::Expr(expr) | StmtKind::Return(Some(expr)) => direct(expr),
                        StmtKind::Local(list) => {
                            for id in program.list(list) {
                                if let Init::Value(expr) = program.decl(id).init {
                                    direct(expr);
                                }
                            }
                        }
                        _ => {}
                    }
                }
                Some((locals, calls))
            })?
        });
        let (locals, calls) = proof.unwrap_or_default();
        for one in shadowed {
            let [decl] = &one.prototypes[..] else {
                one.unclear = true;
                continue;
            };
            one.unclear = !decl.scope.is_empty() || one.bindings.iter().any(|at| !locals.contains(at));
            let at = self.tokens.at(decl.i) as u32;
            one.calls.retain(|call| calls.get(&(self.tokens.at(call.i) as u32)) == Some(&at));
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
            let direct = || {
                !is_method
                    && !call.is_member
                    && start == call.i
                    && first.i < call.i
                    && !means_function(self.unit, self.tokens.at(call.i), |at| at != self.tokens.at(first.i))
                    && (requires_body(self.unit, self.tokens.at(call.i))
                        || self.in_local_lambda(call.i, state)
                        || self.in_needed_default(call.i, state))
            };
            uses.prototypes.iter().any(|one| takes(one, call.given))
                && !uses.definitions.iter().any(|one| is_open(one) && is_body_of(one, call.given))
                && (start == call.i || self.is_named_by(start, call.i, &first.scope))
                && (start < call.i || self.is_reached(call, &first.scope, is_method))
                && (self.is_live(call.i, state) || uses.bindings.is_empty() && direct())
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
                external: self.text(self.tokens.head(given.i)) == "extern",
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

    fn in_local_lambda(&self, i: usize, state: &State) -> bool {
        let tokens = self.tokens;
        let Some(brace) = tokens.parent(i).filter(|&open| tokens.block(open) == Some(Block::Lambda)) else {
            return false;
        };
        let (local, head) = (tokens.head(brace), tokens.head(i));
        tokens.context(brace) == Block::Function
            && tokens.is_word(local, Symbol::AUTO)
            && tokens.is_name(local + 1)
            && tokens.is(local + 2, Op::Assign)
            && tokens.is(local + 3, Op::OpenBracket)
            && tokens.partner(local + 3).is_some_and(|close| tokens.is(close + 1, Op::OpenParen))
            && self.facts.in_generic_lambda(tokens.at(i))
            && !self.facts.in_template(tokens.at(local))
            && self.is_live(local, state)
            && (i == head
                || i == head + 1 && tokens.is_word(head, Symbol::RETURN)
                || i == head + 3 && tokens.is_name(head + 1) && tokens.is(head + 2, Op::Assign))
    }

    fn in_needed_default(&self, i: usize, state: &State) -> bool {
        let tokens = self.tokens;
        let Some(open) = tokens.parent(i).filter(|&open| tokens.is(open, Op::OpenParen)) else { return false };
        let Some(close) = tokens.partner(open) else { return false };
        let function = open.wrapping_sub(1);
        if !tokens.is_name(function)
            || !tokens.is(i.wrapping_sub(1), Op::Assign)
            || tokens.block(close + 1) != Some(Block::Function)
            || !self.is_result(tokens.head(function), function)
            || !in_default_argument(self.unit, tokens.at(i))
            || self.facts.in_dead_code(tokens.at(i))
            || !dead_code(self.unit, state).checks_types(tokens.at(i))
            || dead_code(self.unit, state).in_class_template(tokens.at(i))
        {
            return false;
        }
        let params = self.parts(open + 1, close);
        let Some(index) = params.iter().position(|&(from, to)| from < i && i < to) else { return false };
        let (from, _) = params[index];
        if (from..i - 1).any(|k| tokens.is(k, Op::Assign)) {
            return false;
        }
        let name = self.text(function);
        word_index(&self.unit.text).name_sites(name).any(|at| {
            let call = tokens.count_before(at);
            let Some(end) = tokens.partner(call + 1).filter(|_| tokens.is(call + 1, Op::OpenParen)) else {
                return false;
            };
            if !tokens.is(end + 1, Op::Semicolon)
                || !means_function(self.unit, at, |found| found == tokens.at(function))
                || means_function(self.unit, at, |found| found != tokens.at(function))
            {
                return false;
            }
            let args = self.parts(call + 2, end);
            args.len() <= index
                && args.iter().all(|&(from, to)| from + 1 == to && tokens.is_number(from))
                && (self.in_local_lambda(call, state)
                    || tokens.context(call) == Block::Function
                        && !self.facts.in_template(at)
                        && (tokens.head(call) == call || tokens.head(call) + 2 == call && tokens.is(call - 1, Op::Dot))
                        && self.is_live(call, state))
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

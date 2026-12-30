use std::collections::hash_map::Entry;

use crate::base::opinion::{is_repeated, is_undeclared};
use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{has_entry_point, Finding, HashMap, HashSet, State, Unit};
use crate::flow::{dead_code, DeadCode};
use crate::model::words::{Op, Symbol};

const MODIFIERS: [Symbol; 10] = [
    Symbol::CONST,
    Symbol::STATIC,
    Symbol::INLINE,
    Symbol::MUTABLE,
    Symbol::CONSTEXPR,
    Symbol::VOLATILE,
    Symbol::EXTERN,
    Symbol::EXPLICIT,
    Symbol::VIRTUAL,
    Symbol::CONSTINIT,
];
const POINTERS: [Op; 3] = [Op::Star, Op::Amp, Op::And];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    File,
    Namespace,
    Unnamed,
    Class,
    Function,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Variable,
    Constant,
    Extern,
    Prototype,
    Function,
    Enumerator(Option<Symbol>),
}

struct Twice<'u> {
    unit: &'u Unit,
    tokens: &'u TokenIndex,
    dead: &'u DeadCode,
    with_enum: HashSet<Option<usize>>,
    seen: HashMap<(Option<usize>, Symbol), (Kind, usize)>,
    out: Vec<Finding>,
}

pub fn rule_twice(unit: &Unit, state: &State) -> Vec<Finding> {
    let tokens = TokenIndex::of(unit);
    let enums = tokens.blocks().filter(|one| one.1 == Block::Enum);
    let with_enum = enums.map(|(brace, _)| tokens.parent(brace)).collect();
    let dead = dead_code(unit, state);
    let mut twice = Twice { unit, tokens, dead, with_enum, seen: HashMap::default(), out: Vec::new() };
    for i in 0..tokens.len() {
        match tokens.op(i) {
            Some(Op::OpenParen) => twice.parameters(i),
            Some(Op::OpenBrace) if tokens.block(i) == Some(Block::Enum) => twice.enumerators(i),
            Some(_) => {}
            None => twice.declaration(i),
        }
    }
    twice.out
}

impl Twice<'_> {
    fn is_any(&self, i: usize, ops: &[Op]) -> bool {
        self.tokens.op(i).is_some_and(|op| ops.contains(&op))
    }

    fn is_checked(&self, i: usize) -> bool {
        let at = self.tokens.at(i);
        !self.dead.is_uninstantiated(at) && self.dead.looks_up_names(at)
    }

    fn report(&mut self, i: usize, message: String) {
        let (file, line) = self.unit.at(self.tokens.line(self.unit, i));
        self.out.push(Finding::new("redeclared", file, line, message));
    }

    fn add(&mut self, (place, brace): (Place, Option<usize>), kind: Kind, i: usize) {
        let (unit, tokens) = (self.unit, self.tokens);
        let Some(name) = tokens.name(i) else { return };
        let (first, at) = match self.seen.entry((brace, name)) {
            Entry::Vacant(new) => {
                new.insert((kind, i));
                return;
            }
            Entry::Occupied(mut known) => {
                if known.get().0 == Kind::Prototype && kind == Kind::Function {
                    known.insert((kind, i));
                    return;
                }
                *known.get()
            }
        };
        let (line, old) = (tokens.line(unit, i), tokens.line(unit, at));
        let (file, number) = unit.at(old);
        if line != old && unit.at(line) == (file, number) || !is_refused(place, first, kind) {
            return;
        }
        if [first, kind].contains(&Kind::Function) && [i, at].iter().any(|&k| self.has_a_function_type(k)) {
            return;
        }
        let is_static = |i: usize| (tokens.head(i)..i).any(|k| tokens.is_word(k, Symbol::STATIC));
        let two_fields = || (first, kind) == (Kind::Variable, Kind::Variable) && !is_static(i);
        let is_method = || matches!((first, kind), (Kind::Variable, Kind::Function) | (Kind::Function, Kind::Variable));
        let place_at = tokens.at(i);
        let in_template =
            || self.dead.in_class_template(place_at) && !(is_method() && !self.dead.in_unused_class_template(place_at));
        if self.is_checked(i) && (two_fields() || !in_template()) && is_repeated(unit, tokens.at(i)) {
            let name = tokens.text(unit, i);
            let message = if [first, kind].iter().any(|one| matches!(one, Kind::Enumerator(_))) {
                format!(
                    "`{name}` is declared twice in this scope, once as an enumerator (first declared at \
                     {file}:{number})"
                )
            } else {
                format!("redefinition of {name} (first declared at {file}:{number})")
            };
            let advisory = !has_entry_point(unit) && [i, at].iter().any(|&k| self.has_an_unknown_type(k));
            let local = place == Place::Function
                && matches!((first, kind), (Kind::Enumerator(_), Kind::Variable))
                && self.is_checked(at);
            self.report(i, message);
            if let Some(told) = self.out.last_mut() {
                told.advisory = advisory;
                if local {
                    told.add_checked_site(unit, place_at);
                }
                if place == Place::Class && (two_fields() || matches!(kind, Kind::Enumerator(_))) {
                    told.local = Some(crate::base::LocalCheck::RepeatedMember { first: at, second: i });
                }
            }
        }
    }

    fn has_an_unknown_type(&self, i: usize) -> bool {
        (self.tokens.head(i)..i).any(|k| self.tokens.is_name(k) && is_undeclared(self.unit, self.tokens.at(k)))
    }

    /// `typedef void put_t(int32); put_t put;` declares a function.
    fn has_a_function_type(&self, i: usize) -> bool {
        let (tokens, kind) = (self.tokens, i.checked_sub(1).and_then(|k| self.tokens.name(k)));
        kind.is_some()
            && !tokens.is(i + 1, Op::OpenParen)
            && (0..i).filter(|&k| tokens.name(k) == kind).any(|k| {
                let head = tokens.head(k);
                let end = (k..tokens.len()).find(|&end| tokens.is(end, Op::Semicolon)).unwrap_or(k);
                (tokens.is_word(head, Symbol::TYPEDEF) || tokens.is_word(head, Symbol::USING))
                    && (head..end).any(|k| tokens.is(k, Op::OpenParen))
            })
    }

    fn scope(&self, i: usize) -> Option<(Place, Option<usize>)> {
        let tokens = self.tokens;
        let Some(up) = tokens.parent(i) else { return Some((Place::File, None)) };
        let place = match tokens.block(up)? {
            Block::Type => Place::Class,
            Block::Namespace if tokens.is_name(up - 1) => Place::Namespace,
            Block::Namespace if tokens.is_word(up - 1, Symbol::NAMESPACE) => Place::Unnamed,
            Block::Function => Place::Function,
            _ => return None,
        };
        Some((place, Some(up)))
    }

    fn declaration(&mut self, i: usize) {
        let tokens = self.tokens;
        let mut first = tokens.head(i);
        const ACCESS: [Symbol; 3] = [Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED];
        while first < i && tokens.is(first + 1, Op::Colon) && tokens.word(first).is_some_and(|w| ACCESS.contains(&w)) {
            first += 2;
        }
        if first != i {
            return;
        }
        let Some(scope) = self.scope(i) else { return };
        let is_const = usize::from(tokens.is_word(i, Symbol::CONST));
        let is_builtin = tokens.has_class(i + is_const, WordClass::BUILTIN);
        if scope.0 == Place::Function && !(is_builtin && self.with_enum.contains(&scope.1)) {
            return;
        }
        let (mut j, mut kind) = (i, Kind::Variable);
        while let Some(word) = tokens.word(j).filter(|word| MODIFIERS.contains(word)) {
            if word == Symbol::EXTERN {
                kind = Kind::Extern;
            } else if kind == Kind::Variable && matches!(word, Symbol::CONST | Symbol::CONSTEXPR) {
                kind = Kind::Constant;
            }
            j += 1;
        }
        let Some(end) = self.type_end(j) else { return };
        j = end;
        loop {
            while self.is_any(j, &POINTERS) || tokens.is_word(j, Symbol::CONST) {
                j += 1;
            }
            if !tokens.is_name(j) {
                return;
            }
            if tokens.is(j + 1, Op::OpenParen) {
                let defines = |close: usize| {
                    const TAIL: [Symbol; 3] = [Symbol::CONST, Symbol::NOEXCEPT, Symbol::OVERRIDE];
                    tokens.is(close + 1, Op::OpenBrace) || tokens.word(close + 1).is_some_and(|w| TAIL.contains(&w))
                };
                let Some(close) = tokens.partner(j + 1).filter(|_| scope.0 != Place::Function) else { return };
                if scope.0 == Place::Class || defines(close) {
                    self.add(scope, Kind::Function, j);
                } else if matches!(scope.0, Place::File | Place::Namespace)
                    && close == j + 2
                    && tokens.is(close + 1, Op::Semicolon)
                {
                    self.add(scope, Kind::Prototype, j);
                }
                return;
            }
            if !self.is_any(j + 1, &[Op::Semicolon, Op::Assign, Op::OpenBracket, Op::Comma, Op::OpenBrace]) {
                return;
            }
            self.add(scope, kind, j);
            let mut k = j + 1;
            while k < tokens.len() && !self.is_any(k, &[Op::Comma, Op::Semicolon]) {
                k = tokens.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
            }
            if !tokens.is(k, Op::Comma) {
                return;
            }
            j = k + 1;
        }
    }

    fn type_end(&self, first: usize) -> Option<usize> {
        let tokens = self.tokens;
        if tokens.has_class(first, WordClass::BUILTIN) {
            return Some(first + 1);
        }
        let mut j = first;
        tokens.name(j)?;
        while tokens.is(j + 1, Op::Scope) && tokens.is_name(j + 2) {
            j += 2;
        }
        Some(if tokens.is(j + 1, Op::Less) { tokens.angle(j + 1)? } else { j } + 1)
    }

    fn enumerators(&mut self, brace: usize) {
        let tokens = self.tokens;
        let Some(end) = tokens.partner(brace) else { return };
        let outside = self.scope(brace);
        let head = (tokens.head(brace)..brace).find(|&k| tokens.is_word(k, Symbol::ENUM));
        let scoped = head.is_none_or(|k| [Symbol::CLASS, Symbol::STRUCT].iter().any(|&one| tokens.is_word(k + 1, one)));
        let owner = head.and_then(|k| tokens.name(k + 1 + usize::from(scoped)));
        let mut own: HashMap<Symbol, usize> = HashMap::default();
        let mut k = brace + 1;
        while k < end {
            let names = self.is_any(k - 1, &[Op::OpenBrace, Op::Comma])
                && self.is_any(k + 1, &[Op::Comma, Op::Assign, Op::CloseBrace]);
            if let Some(name) = tokens.name(k).filter(|_| names) {
                if let Some(first) = own.insert(name, k).filter(|_| is_repeated(self.unit, tokens.at(k))) {
                    let is_unused = self.dead.in_unused_class_template(tokens.at(k));
                    if outside.is_some() && self.is_checked(k) && !is_unused {
                        let name = tokens.text(self.unit, k);
                        self.report(k, format!("enumerator `{name}` is declared twice in this enum"));
                        if let Some(told) = self.out.last_mut() {
                            told.local = Some(crate::base::LocalCheck::RepeatedMember { first, second: k });
                        }
                    }
                } else if let Some(outside) = outside.filter(|_| !scoped) {
                    self.add(outside, Kind::Enumerator(owner), k);
                }
            }
            k = tokens.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
        }
    }

    fn parameters(&mut self, open: usize) {
        let tokens = self.tokens;
        let Some(close) = tokens.partner(open) else { return };
        let Some(prototype) = self.is_parameter_list(open, close) else { return };
        let mut names: Vec<(Symbol, usize)> = Vec::new();
        let (mut start, mut k) = (open + 1, open + 1);
        while k <= close {
            if k == close || tokens.is(k, Op::Comma) {
                let is_own = || {
                    let facts = Facts::of(self.unit);
                    let up = tokens.parent(open);
                    let in_class = up.is_some_and(|up| tokens.block(up) == Some(Block::Type));
                    let name = tokens.name(start).filter(|_| up.is_none() || in_class);
                    name.is_some_and(|name| {
                        facts.is_single_struct(name) || up.is_none() && facts.enums.contains_key(&name)
                    })
                };
                let sure = !prototype
                    || tokens.has_class(start, WordClass::BUILTIN)
                    || tokens.is_word(start, Symbol::CONST)
                    || tokens.is_word(start, Symbol::STD)
                    || is_own();
                let named = self.parameter_name(start, k).filter(|_| sure);
                names.extend(named.and_then(|at| Some((tokens.name(at)?, at))));
                start = k + 1;
            }
            let closing = if tokens.is(k, Op::Less) { tokens.angle(k) } else { tokens.partner(k) };
            k = closing.filter(|&end| end > k && k < close).unwrap_or(k) + 1;
        }
        names.sort_unstable();
        for pair in names.windows(2).filter(|pair| pair[0].0 == pair[1].0) {
            let at = pair[1].1;
            if self.checks_parameters(open) && is_repeated(self.unit, tokens.at(at)) {
                let name = tokens.text(self.unit, at);
                self.report(at, format!("duplicate parameter name `{name}`"));
            }
        }
    }

    fn checks_parameters(&self, open: usize) -> bool {
        let tokens = self.tokens;
        let captures = tokens.partner(open - 1).filter(|_| tokens.is(open - 1, Op::CloseBracket));
        let place = captures.map_or(tokens.at(open), |start| tokens.at(start).saturating_sub(1));
        if self.dead.is_uninstantiated(place) || !self.dead.looks_up_names(place) {
            return false;
        }
        if captures.is_some() {
            return !self.dead.is_generic(place);
        }
        let end = tokens.partner(open).unwrap_or(open);
        let body = (end + 1..end + 12).find(|&k| self.is_any(k, &[Op::OpenBrace, Op::Semicolon]));
        let body = body.filter(|&k| tokens.is(k, Op::OpenBrace));
        let head = tokens.word(tokens.head(open));
        let is_generic = head == Some(Symbol::TEMPLATE) || (open..end).any(|k| tokens.is_word(k, Symbol::AUTO));
        if is_generic || self.dead.is_generic(place) {
            return body.is_some_and(|k| self.dead.checks_types(tokens.at(k) + 1));
        }
        match head {
            Some(Symbol::DELEGATE | Symbol::TYPEDEF | Symbol::EXTERN) => false,
            Some(Symbol::FRIEND) => body.is_some(),
            _ => true,
        }
    }

    fn is_parameter_list(&self, open: usize, close: usize) -> Option<bool> {
        let tokens = self.tokens;
        let last = open.checked_sub(1)?;
        let body = || (close + 1..close + 12).find(|&k| self.is_any(k, &[Op::OpenBrace, Op::Semicolon]));
        if tokens.is(last, Op::CloseBracket) {
            return (tokens.block(body()?) == Some(Block::Lambda)).then_some(false);
        }
        let calls = tokens.is(last, Op::CloseParen)
            && tokens.partner(last) == last.checked_sub(1)
            && tokens.is_word(last.wrapping_sub(2), Symbol::OPERATOR);
        if calls {
            return (tokens.block(body()?) == Some(Block::Function)).then_some(false);
        }
        if !tokens.is_name(last) || tokens.is_certain_call(open) {
            return None;
        }
        let before = tokens.path_start(last).wrapping_sub(1);
        const ACCESS: [Symbol; 3] = [Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED];
        let labelled = tokens.word(before.wrapping_sub(1)).is_some_and(|word| ACCESS.contains(&word));
        if tokens.is(before, Op::Comma) || tokens.is(before, Op::Colon) && !labelled {
            return None;
        }
        let body = body()?;
        if tokens.is(body, Op::OpenBrace) {
            return (tokens.block(body) == Some(Block::Function)).then_some(false);
        }
        let free = matches!(tokens.context(open), Block::File | Block::Namespace | Block::Type);
        (free && tokens.parent(open).is_none_or(|up| tokens.is(up, Op::OpenBrace)) && body == close + 1).then_some(true)
    }

    fn parameter_name(&self, start: usize, end: usize) -> Option<usize> {
        const BEFORE: [Symbol; 7] = [
            Symbol::CONST,
            Symbol::VOLATILE,
            Symbol::STRUCT,
            Symbol::CLASS,
            Symbol::ENUM,
            Symbol::UNION,
            Symbol::TYPENAME,
        ];
        let tokens = self.tokens;
        let mut k = start;
        while tokens.word(k).is_some_and(|word| BEFORE.contains(&word)) {
            k += 1;
        }
        k = self.type_end(k)?;
        while self.is_any(k, &POINTERS) || tokens.is(k, Op::Ellipsis) || tokens.is_word(k, Symbol::CONST) {
            k += 1;
        }
        (k < end && tokens.is_name(k) && (k + 1 == end || tokens.is(k + 1, Op::Assign))).then_some(k)
    }
}

fn is_refused(place: Place, first: Kind, second: Kind) -> bool {
    use Kind::{Constant, Enumerator, Function, Prototype, Variable};
    use Place::{Class, File, Namespace, Unnamed};
    match (first, second) {
        // An enum that is defined twice has its own message.
        (Enumerator(one), Enumerator(two)) => one != two || one.is_none(),
        (Variable, Variable) | (Constant, Constant) => matches!(place, File | Class | Unnamed),
        (Variable, Constant) | (Constant, Variable | Enumerator(_)) => matches!(place, File | Class),
        (Enumerator(_), Constant) => place != Unnamed,
        (Variable | Constant, Function) | (Function, Variable) => place != Place::Function,
        (Function, Constant) | (Prototype, Variable) => matches!(place, File | Namespace),
        (Prototype, Constant) | (Variable | Constant, Prototype) => place == File,
        (Enumerator(_), Variable) | (Variable, Enumerator(_)) => true,
        (Enumerator(_), Function) | (Function, Enumerator(_)) => place == Class,
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<(usize, String)> {
        let unit = Unit::new(text, "x.em").unwrap();
        rule_twice(&unit, &State::default()).into_iter().map(|one| (one.line, one.message)).collect()
    }

    #[test]
    fn repeated_names() {
        let twice = |name: &str| format!("redefinition of {name} (first declared at x.em:1)");
        let parameter = "duplicate parameter name `a`".to_string();
        for (text, message) in [
            ("struct S { S() : a(1) { } int32 a;\nint32 b, *a; };", twice("a")),
            ("struct S { public: std::map<int32, b_t> a;\nprivate: int32 a() const; };", twice("a")),
            ("void f(\nconst std::map<int32, a>& a, int32 b = g(1, 2), int32* a);", parameter.clone()),
            ("struct S { public:\nS(int32 a, float64 a) : x(a) { } };", parameter.clone()),
            ("struct S { };\nvoid f(S a, S a);", parameter.clone()),
            ("void f() {\nauto h = [](auto a, auto a) { }; }", parameter.clone()),
            ("struct S {\nvoid operator()(int32 a, int32 a) { } };", parameter),
            ("uint64 a = 1;\nconst uint64 a = 1;", twice("a")),
            ("void a() { }\nint32 a = 1;", twice("a")),
            (
                "int32 a = 1;\nenum e_t { a };",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
            ("void f() { enum e_t { A,\nA }; }", "enumerator `A` is declared twice in this enum".to_string()),
            ("struct S { enum e_t { A,\nA }; };", "enumerator `A` is declared twice in this enum".to_string()),
            ("struct S { int32 a;\nstatic const int32 a = 1; };", twice("a")),
            ("struct S { static const int32 a = 1;\nvoid a() { } };", twice("a")),
            ("namespace n { const int32 a = 1;\nvoid a() { } }", twice("a")),
            ("namespace { int32 a = 1;\nvoid a() { } }", twice("a")),
            ("void a();\nint32 a = 1;", twice("a")),
            ("void a();\nconst int32 a = 1;", twice("a")),
            ("const int32 a = 1;\nvoid a();", twice("a")),
            ("namespace n { void a();\nint32 a = 1; }", twice("a")),
            ("namespace n { void a() { }\nconst int32 a = 1; }", twice("a")),
            ("namespace { int32 a = 1;\nint32 a = 2; }", twice("a")),
            ("namespace { const int32 a = 1;\nconst int32 a = 1; }", twice("a")),
            ("namespace { const int32 a = 1;\nvoid a() { } }", twice("a")),
            ("namespace { void a() { }\nint32 a = 1; }", twice("a")),
            ("namespace { enum e_t { A,\nA }; }", "enumerator `A` is declared twice in this enum".to_string()),
            (
                "template<typename T> struct S { enum e_t { A,\nA }; }; void g() { S<int32> s; }",
                "enumerator `A` is declared twice in this enum".to_string(),
            ),
            ("template<typename T> struct S { void a() { }\nint32 a; }; void g() { S<int32> s; }", twice("a")),
            ("void f(\nauto a, auto a) { } void g() { f(1, 2); }", "duplicate parameter name `a`".to_string()),
            (
                "namespace { enum e_t { a };\nint32 a = 1; }",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
            (
                "namespace n { enum e_t { a };\nconst int32 a = 1; }",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
            (
                "void f() { enum e_t { a };\nconst int32 a = 1; }",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
            (
                "void f() { enum e_t { a };\nauto a = 1; }",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
            ("void a(); void a() { }\nconst int32 a = 1;", twice("a")),
            ("int32 a = 1;\nvoid a();", twice("a")),
            ("template<typename T> struct S { static int32 a;\nint32 a; };", twice("a")),
            ("struct S { friend void f(\nint32 a, int32 a) { } };", "duplicate parameter name `a`".to_string()),
            ("struct B { }; struct S {\nvoid f(B a, B a); };", "duplicate parameter name `a`".to_string()),
            ("enum e_t { A };\nvoid f(e_t a, e_t a);", "duplicate parameter name `a`".to_string()),
            (
                "template<typename T> void f(\nT a, int32 a) { } void g() { f(1, 2); }",
                "duplicate parameter name `a`".to_string(),
            ),
            (
                "void f() { enum e_t { a };\nint32 a = 1; }",
                "`a` is declared twice in this scope, once as an enumerator (first declared at x.em:1)".to_string(),
            ),
        ] {
            assert_eq!(found(text), [(2, message)], "{text}");
        }
    }

    #[test]
    fn different_names() {
        for text in [
            "void f(const a_t, const a_t); void g(n::a, n::a); void h(a_t*, a_t*) { }",
            "struct S : B { S(int32* a, int32* b) : B(a * b), x(c * b, d * b) { } };",
            "struct S { union { int32 a; }; struct { int32 a; } b; int32 a; };",
            "enum e_t { A };\nenum e_t { A };",
            "template<typename T> struct S { void f(int32 a, int32 a) { } }; delegate void g(int32 a, int32 a);",
            "template<typename T> struct S { T a; int32 a() { return 1; } enum e_t { b }; int32 b; };",
            "template<typename T> void f(T a, int32 a) { } void g(auto a, int32 a) { }",
            "void f() { void (*g)(int32 a, int32 a) = nullptr; }",
            "int32 a(b * c, d * c);",
            "void f() { g(a * b, c * b); }",
            "namespace { int32 a; } namespace n { int32 a; }",
            "void a(); void a() { } void a();",
            "extern void f(int32 a, int32 a); using g_t = void(int32 a, int32 a);",
            "template<typename T> struct S { void m() { } int32 m; }; S<int32>* s;",
            "void f() { const int32 a = 1; { enum e_t { a }; } }",
            "template<typename T> struct S { enum e_t { A, A }; static const int32 b = 1; void b() { } };",
            "void f() { enum e_t { a }; { int32 a = 1; } b * a; }",
        ] {
            assert_eq!(found(text), [], "{text}");
        }
    }
}

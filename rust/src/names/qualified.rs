use std::cell::{OnceCell, RefCell};

use super::absent::ABSENT;
use super::heads::{is_in_typedef, is_looked_up};
use super::listed::{listed, TAKEN};
use super::roles::declares;
use super::text::last_word;
use super::undeclared::{any_enum_names, in_generic_lambda};
use super::unknown::Unknown;
use crate::api::function;
use crate::base::patterns::{Words, NUMERIC};
use crate::base::tokens::{Block, TokenIndex, WordClass};
use crate::base::{Finding, HashMap, HashSet, State, Unit};
use crate::flow::{dead_code, matching_bracket, word_index};
use crate::model::words::{Op, Symbol};

const CASTS: [Symbol; 4] = [Symbol::STATIC_CAST, Symbol::REINTERPRET_CAST, Symbol::CONST_CAST, Symbol::DYNAMIC_CAST];

/// Accepted by the compiler, but in no list.
static UNLISTED: Words = Words::new("make_format_args terminate_handler");
/// Accepted behind `using X =` and `new` only.
static HIDDEN: Words = Words::new("mutex regex lock_guard less greater");
/// Never asked, because the compiler may not survive them; every other name of the C++ library was.
static UNASKED: Words = Words::new("index_sequence_for make_index_sequence make_integer_sequence");
/// Real names of C++ and frequent inventions, for which no similar name is suggested.
static REFUSED: Words = Words::new(include_str!("refused.txt"));

pub(super) fn is_std_name(name: &str) -> bool {
    listed().has("std", name) || UNLISTED.contains(name) || HIDDEN.contains(name)
}

pub(crate) fn absent_from_std(name: &str) -> bool {
    !name.starts_with('_') && !is_std_name(name) && !UNASKED.contains(name) && !listed().has("", name)
}

pub(crate) fn refused_std(name: &str) -> bool {
    REFUSED.contains(name) && absent_from_std(name)
}

fn is_host_function(name: &str) -> bool {
    listed().has("", name) && !listed().is_type(name) && !listed().is_space(name) && function(name).is_some()
}

fn is_refused(name: &str) -> bool {
    listed().is_refused(name) || name.strip_prefix("std::").is_some_and(|name| REFUSED.contains(name))
}

pub(crate) fn is_absent(owner: &str, member: &str, argument: &str) -> bool {
    let is_refused = |only: &[&str]| only.is_empty() || only.contains(&argument);
    ABSENT.iter().any(|&(of, name, only)| (of, name) == (owner, member) && is_refused(only))
}

pub fn rule_qualified_name(unit: &Unit, state: &State) -> Vec<Finding> {
    let unknown = Unknown::new(unit, state);
    if !unknown.is_ready() {
        return Vec::new();
    }
    let own_spaces = own_spaces(unknown.tokens);
    let aliases = inner_aliases(&unknown);
    let mut names = Names {
        unknown,
        own_spaces,
        aliases,
        enumerators: any_enum_names(&unit.text).collect(),
        plain_classes: HashMap::default(),
        only_used: RefCell::default(),
        default_fields: OnceCell::new(),
    };
    names.read_suffixes();
    for i in 0..names.unknown.tokens.len() {
        names.read(i);
    }
    names.unknown.findings()
}

fn own_spaces(tokens: &TokenIndex) -> HashSet<Symbol> {
    let mut out = HashSet::default();
    for i in (0..tokens.len()).filter(|&i| tokens.is_word(i, Symbol::NAMESPACE)) {
        if tokens.is_word(i.wrapping_sub(1), Symbol::USING) {
            continue;
        }
        let mut k = i + 1;
        while let Some(name) = tokens.name(k) {
            out.insert(name);
            k += if tokens.is(k + 1, Op::Scope) { 2 } else { break };
        }
    }
    out
}

struct Alias {
    scope: Vec<Symbol>,
    target: String,
}

fn inner_aliases(unknown: &Unknown) -> HashMap<Symbol, Alias> {
    let (tokens, facts) = (unknown.tokens, unknown.facts);
    let (mut out, mut declared) = (HashMap::default(), HashMap::<Symbol, usize>::default());
    for i in (0..tokens.len()).filter(|&i| tokens.is_word(i, Symbol::NAMESPACE)) {
        if tokens.is_word(i.wrapping_sub(1), Symbol::USING) {
            continue;
        }
        let Some(name) = tokens.name(i + 1) else { continue };
        for name in (i + 1..=tokens.path_end(i + 1)).filter_map(|k| tokens.name(k)) {
            *declared.entry(name).or_default() += 1;
        }
        let around = std::iter::successors(tokens.parent(i), |&open| tokens.parent(open));
        let around: Vec<usize> = around.collect();
        let is_plain = around.iter().all(|&open| {
            tokens.block(open) == Some(Block::Namespace) && tokens.is_word(tokens.head(open), Symbol::NAMESPACE)
        });
        let end = tokens.path_end(i + 3);
        if around.is_empty() || !is_plain || !tokens.is(i + 2, Op::Assign) || !tokens.is(end + 1, Op::Semicolon) {
            continue;
        }
        let names = |&open: &usize| (tokens.head(open)..open).filter_map(|k| tokens.name(k)).collect::<Vec<_>>();
        let scope: Vec<Symbol> = around.iter().rev().flat_map(names).collect();
        let target = (i + 3..=end).map(|k| tokens.text(unknown.unit, k)).collect();
        let alias = Alias { scope, target };
        if out.get(&name).is_some_and(|old: &Alias| old.scope == alias.scope && old.target == alias.target) {
            *declared.entry(name).or_default() -= 1;
        }
        out.insert(name, alias);
    }
    out.retain(|name, alias| {
        declared.get(name) == Some(&1)
            && !alias.scope.is_empty()
            && !facts.is_type(*name)
            && !facts.is_value(*name)
            && !facts.returns.contains_key(name)
            && !unknown.is_added(unknown.text(*name))
    });
    out
}

struct Names<'u> {
    unknown: Unknown<'u>,
    own_spaces: HashSet<Symbol>,
    aliases: HashMap<Symbol, Alias>,
    enumerators: HashSet<&'u str>,
    plain_classes: HashMap<Symbol, bool>,
    only_used: RefCell<HashMap<(Symbol, Use), bool>>,
    default_fields: OnceCell<HashSet<usize>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Use {
    Called,
    WithList,
    BehindScope,
}

impl Names<'_> {
    fn read_suffixes(&mut self) {
        let (tokens, facts) = (self.unknown.tokens, self.unknown.facts);
        let follows_literal = |i: usize| {
            i > 0
                && tokens.is_literal(i - 1)
                && tokens.end(i - 1) == tokens.at(i)
                && !tokens.is_word(i.wrapping_sub(2), Symbol::OPERATOR)
        };
        let suffixes = (1..tokens.len()).filter(|&i| follows_literal(i) && tokens.is_name(i));
        let mut declared = None;
        for i in suffixes {
            let Some(name) = tokens.name(i) else { continue };
            let text = self.unknown.text(name);
            if !text.starts_with('_')
                || !facts.is_complete()
                || self.unknown.is_added(text)
                || self.unknown.listed.is_anywhere(text)
                || self.unknown.is_skipped(i)
                || facts.in_generic_lambda(tokens.at(i))
                || !matches!(tokens.context(i), Block::Function | Block::Lambda | Block::Block | Block::Control)
            {
                continue;
            }
            let others = declared.get_or_insert_with(|| {
                (0..tokens.len())
                    .filter(|&k| !follows_literal(k))
                    .filter_map(|k| tokens.word(k))
                    .collect::<HashSet<_>>()
            });
            let specialized = std::iter::successors(tokens.parent(i), |&up| tokens.parent(up)).any(|open| {
                let head = tokens.head(open);
                tokens.is_word(head, Symbol::TEMPLATE) && tokens.is(head + 2, Op::Greater)
            });
            if !specialized && !others.contains(&name) {
                self.unknown.tell(i, format!("undefined function `{text}`"), true, None);
            }
        }
    }

    fn is_result(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let next = self.chain_end(i) + 1;
        let has_body = tokens.is(next, Op::OpenBrace) && tokens.block(next) == Some(Block::Function);
        tokens.is(i.wrapping_sub(1), Op::Arrow)
            && tokens.is(i.wrapping_sub(2), Op::CloseParen)
            && matches!(tokens.context(i), Block::File | Block::Namespace | Block::Type)
            && (has_body || tokens.is(next, Op::Semicolon))
            && !dead_code(self.unknown.unit, self.unknown.state).in_class_template(tokens.at(i))
            && !self.is_word(tokens.head(i), Symbol::TEMPLATE)
    }

    fn is_global_std(&self, i: usize) -> bool {
        let (tokens, before) = (self.unknown.tokens, i.wrapping_sub(2));
        self.is_word(i, Symbol::STD)
            && tokens.is(i.wrapping_sub(1), Op::Scope)
            && !tokens.is_name(before)
            && !tokens.is(before, Op::Greater)
    }

    /// A function takes `using namespace std::x;` with an unknown `x`.
    fn is_directive_in_code(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        self.is_word(i.wrapping_sub(1), Symbol::NAMESPACE)
            && self.is_word(i.wrapping_sub(2), Symbol::USING)
            && !matches!(tokens.context(i), Block::File | Block::Namespace)
    }

    fn is_word(&self, i: usize, word: Symbol) -> bool {
        self.unknown.tokens.is_word(i, word)
    }

    fn read(&mut self, i: usize) {
        self.read_global_type(i);
        self.read_own_member(i);
        self.read_alias(i);
        self.read_absent(i);
        let (tokens, facts) = (self.unknown.tokens, self.unknown.facts);
        let before = tokens.op(i.wrapping_sub(1));
        let (Some(root), Some(member), false) = (
            tokens.name(i).filter(|_| tokens.is(i + 1, Op::Scope)),
            tokens.word(i + 2),
            matches!(before, Some(Op::Scope | Op::Dot | Op::Arrow)) && !self.is_result(i) && !self.is_global_std(i),
        ) else {
            return;
        };
        let (space, name) = (self.unknown.text(root), self.unknown.text(member));
        let is_space = self.own_spaces.contains(&root);
        let is_own = is_space || facts.is_type(root);
        let is_std = space == "std" && !is_own;
        let is_head = is_std && is_looked_up(tokens, i);
        if is_std && self.is_member_declaration(i) && absent_from_std(name) && !self.unknown.is_added(name) {
            self.unknown.tell(i, format!("unknown type `std::{name}`"), true, None);
            return;
        }
        if !is_head && !(is_std && is_in_typedef(tokens, i)) && self.is_unread(i) || self.is_directive_in_code(i) {
            return;
        }
        if !is_own && !self.unknown.is_type(root) && !self.unknown.listed.has("", space) {
            self.read_unknown_root(i, space);
        } else if !is_own && is_host_function(space) && tokens.is(i + 3, Op::OpenParen) && self.is_live(i) {
            if self.is_only_used(root, Use::Called) {
                self.unknown.tell(i, format!("undefined function `{space}::{name}`"), true, None);
            }
        } else if space == "std" && !is_own {
            self.read_std(i, name, is_head);
        } else if !is_own && self.unknown.listed.is_complete(space) {
            self.read_listed(i, space, i + 2);
        } else if let Some(names) = facts.enums.get(&root).filter(|_| !is_space) {
            if !names.contains(&member) && !self.unknown.is_added(name) && self.is_read(i, i + 2, true) {
                self.tell(i, space, i + 2, true, None);
            }
        } else if is_space && !facts.is_type(root) && !tokens.is(i + 3, Op::Scope) {
            let known = self.unknown.listed.has(space, name)
                || facts.is_type(member)
                || facts.is_value(member)
                || facts.is_space(member)
                || facts.returns.contains_key(&member)
                || self.unknown.state.known.contains(name)
                || self.enumerators.contains(name)
                || self.unknown.is_added(name)
                || tokens.symbol_has_class(member, WordClass::KEYWORD);
            if !known && self.is_read(i, i + 2, false) {
                self.tell(i, space, i + 2, true, None);
            }
        }
    }

    fn is_member_declaration(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        if tokens.context(i) != Block::Type
            || !self.unknown.facts.is_complete()
            || self.unknown.is_unused(i)
            || !tokens.is_name(i + 3)
        {
            return false;
        }
        let before = i.wrapping_sub(1);
        self.is_word(before, Symbol::FRIEND)
            && tokens.is(i + 4, Op::OpenParen)
            && tokens.partner(i + 4).is_some_and(|close| tokens.is(close + 1, Op::Semicolon))
            && !self.is_in_class_template(i)
            || self.is_word(before, Symbol::TYPEDEF)
                && tokens.is(i + 4, Op::Semicolon)
                && self.is_in_class_template(i)
                && self.default_fields.get_or_init(|| self.default_member_types()).contains(&tokens.at(i))
    }

    fn default_member_types(&self) -> HashSet<usize> {
        crate::model::Analysis::wait(self.unknown.unit)
            .ok()
            .flatten()
            .and_then(|model| model.ask(|typer| typer.default_field_types()))
            .unwrap_or_default()
    }

    fn is_unread(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let head = tokens.head(i);
        let in_header = self.is_word(head, Symbol::TEMPLATE)
            && !(matches!(tokens.context(i), Block::File | Block::Namespace)
                && tokens.is(i.wrapping_sub(1), Op::Assign)
                && self.is_word(i.wrapping_sub(3), Symbol::TYPENAME));
        let outer = tokens.parent(i).filter(|&up| tokens.is(up, Op::OpenParen));
        let is_word =
            |i: Option<usize>, words: &[Symbol]| i.is_some_and(|i| words.iter().any(|&word| self.is_word(i, word)));
        in_header
            || is_word(Some(head), &[Symbol::TYPEDEF, Symbol::DELEGATE])
            || is_word(outer.map(|up| tokens.head(up)), &[Symbol::DELEGATE])
            || is_word(outer.map(|up| up.wrapping_sub(1)), &[Symbol::NOEXCEPT])
            || self.is_word(i.wrapping_sub(1), Symbol::FRIEND)
    }

    fn is_in_class_template(&self, i: usize) -> bool {
        self.unknown.tokens.context(i) == Block::Type
            && dead_code(self.unknown.unit, self.unknown.state).is_generic(self.unknown.tokens.at(i))
    }

    fn chain_end(&self, mut i: usize) -> usize {
        while self.unknown.tokens.is(i + 1, Op::Scope) && self.unknown.tokens.word(i + 2).is_some() {
            i += 2;
        }
        i
    }

    /// The compiler looks up neither the types of a scope nor enumerators in code it does not instantiate.
    fn is_read(&self, i: usize, member: usize, is_enum: bool) -> bool {
        let tokens = self.unknown.tokens;
        if !self.unknown.is_unused(i) && !self.is_in_class_template(i) {
            return true;
        }
        let next = member + 1;
        let is_type = tokens.is_name(next)
            || [Op::Less, Op::Greater, Op::Star, Op::Amp, Op::And, Op::Scope, Op::OpenBrace]
                .iter()
                .any(|&op| tokens.is(next, op))
            || self.is_word(i.wrapping_sub(1), Symbol::NEW);
        !is_enum && !is_type
    }

    fn read_unknown_root(&mut self, i: usize, space: &str) {
        let tokens = self.unknown.tokens;
        let before = i.wrapping_sub(1);
        let end = self.chain_end(i);
        let is_alias = tokens.is(before, Op::Assign) && self.is_word(i.wrapping_sub(3), Symbol::USING);
        let is_default = tokens.is(before, Op::Assign)
            && self.is_word(i.wrapping_sub(3), Symbol::TYPENAME)
            && self.is_word(tokens.head(i), Symbol::TEMPLATE);
        let is_new = self.is_word(before, Symbol::NEW) && !self.unknown.is_unused(i);
        let is_argument = tokens.is(before, Op::Less) || tokens.is(end + 1, Op::Greater);
        let is_kept = is_argument && !CASTS.contains(&tokens.word(i.wrapping_sub(2)).unwrap_or(Symbol::NONE));
        let in_specialisation = is_argument && self.is_word(tokens.head(i), Symbol::TEMPLATE);
        if self.unknown.facts.is_open
            || self.is_object_in_a_template(i, space)
            || is_alias
            || is_new
            || self.is_word(before, Symbol::USING) && self.unknown.is_unused(i)
            || in_specialisation && !is_default
            || self.is_in_class_template(i)
                && !(tokens.is_name(end + 1) && tokens.is(end + 2, Op::Semicolon))
                && !self.is_parameter_of_a_body(i, end)
            || is_kept && !is_default && self.unknown.is_unused(i)
            || self.is_assigned_element(end)
            || self.unknown.is_skipped(i) && !is_default
        {
            return;
        }
        self.unknown.tell(i, format!("unknown namespace or type `{space}`"), true, None);
    }

    /// `m::f(1)` with a parameter `m` compiles in an unused template.
    fn is_object_in_a_template(&self, i: usize, name: &str) -> bool {
        let (unit, at) = (self.unknown.unit, self.unknown.tokens.at(i));
        self.unknown.is_unused(i)
            && word_index(&unit.text).sites(name).any(|site| site < at && declares(unit, site, name.len()))
    }

    fn is_parameter_of_a_body(&self, i: usize, end: usize) -> bool {
        let tokens = self.unknown.tokens;
        let close = tokens.parent(i).filter(|&up| tokens.is(up, Op::OpenParen)).and_then(|up| tokens.partner(up));
        [Op::OpenParen, Op::Comma].iter().any(|&op| tokens.is(i - 1, op))
            && tokens.is_name(end + 1)
            && [Op::Comma, Op::CloseParen].iter().any(|&op| tokens.is(end + 2, op))
            && close.is_some_and(|close| tokens.is(close + 1, Op::OpenBrace))
    }

    fn is_named_nowhere(&self, name: Symbol) -> bool {
        let (unknown, facts) = (&self.unknown, self.unknown.facts);
        let text = unknown.text(name);
        !facts.is_open
            && !facts.is_type(name)
            && !facts.is_value(name)
            && !facts.is_space(name)
            && !facts.returns.contains_key(&name)
            && !unknown.is_foreign(text)
            && !unknown.state.known.contains(text)
            && !self.enumerators.contains(text)
    }

    fn is_live(&self, i: usize) -> bool {
        matches!(self.unknown.tokens.context(i), Block::Function | Block::Lambda | Block::Control | Block::Block)
            && !self.unknown.is_unused(i)
            && !dead_code(self.unknown.unit, self.unknown.state).is_generic(self.unknown.tokens.at(i))
            && !self.unknown.is_skipped(i)
    }

    fn read_global_type(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let Some(name) = tokens.name(i).filter(|_| i > 1 && tokens.is(i - 1, Op::Scope)) else { return };
        let is_global = tokens.op(i - 2).is_some_and(|op| matches!(op, Op::Semicolon | Op::OpenBrace | Op::CloseBrace));
        let is_variable = tokens.is_name(i + 1) && (tokens.is(i + 2, Op::Semicolon) || tokens.is(i + 2, Op::Assign));
        if is_global && is_variable && self.is_named_nowhere(name) && self.is_live(i) {
            let what = format!("unknown type `::{}`", self.unknown.text(name));
            self.unknown.tell(i, what, true, None);
        }
    }

    /// An alias of a namespace is visible in its own namespace only: `app::gu::unit_t` is refused even inside `app`.
    fn read_alias(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let start = tokens.path_start(i);
        let Some(alias) = tokens.name(i).and_then(|name| self.aliases.get(&name)) else { return };
        let names: Vec<Symbol> = (start..i).filter_map(|k| tokens.name(k)).collect();
        let head = tokens.head(i);
        let is_argument = |&k: &usize| tokens.is(k, Op::Less) && tokens.angle(k).is_some_and(|end| end > i);
        let next = self.chain_end(i) + 1;
        let element = start >= 4
            && !self.own_spaces.contains(&Symbol::STD)
            && tokens.is(start - 1, Op::Less)
            && self.is_word(start - 4, Symbol::STD)
            && tokens.is(start - 3, Op::Scope)
            && self.unknown.listed.is_type(&format!("std::{}", tokens.text(self.unknown.unit, start - 2)))
            && tokens.angle(start - 1) == Some(next)
            && tokens.is_name(next + 1)
            && tokens.is(next + 2, Op::Semicolon);
        let parameter = tokens.context(i) == Block::Type
            && tokens.is_word(start.wrapping_sub(1), Symbol::CONST)
            && tokens.is(next, Op::Amp)
            && tokens.is_name(next + 1)
            && tokens.is(next + 2, Op::CloseParen)
            && tokens.parent(i).is_some_and(|open| {
                open + 2 == start
                    && tokens.is(open, Op::OpenParen)
                    && tokens.is_name(open.wrapping_sub(1))
                    && tokens.block(next + 3) == Some(Block::Function)
            })
            && !self.is_in_class_template(i)
            && !self.unknown.is_unused(i);
        if names.is_empty()
            || !alias.scope.ends_with(&names)
            || !tokens.is(i + 1, Op::Scope)
            || [Symbol::NEW, Symbol::USING].iter().any(|&word| self.is_word(start.wrapping_sub(1), word))
            || (head..start).any(|k| is_argument(&k)) && !element
            || !(parameter || self.is_live(i) || self.is_plain_declaration(i, next) || self.is_member_type(start, next))
        {
            return;
        }
        let (name, space) = (self.unknown.text(names[names.len() - 1]), tokens.text(self.unknown.unit, i));
        let what = format!(
            "`{space}` is an alias inside `{name}` and cannot be reached as `{name}::{space}`; it stands for `{}`",
            alias.target
        );
        self.unknown.note(i, what, true, None);
    }

    fn is_member_type(&self, start: usize, next: usize) -> bool {
        let tokens = self.unknown.tokens;
        if tokens.context(start) != Block::Type
            || tokens.head(start) != start
            || self.is_in_class_template(start)
            || self.unknown.is_unused(start)
        {
            return false;
        }
        tokens.is(next, Op::Star) && tokens.is_name(next + 1) && tokens.is(next + 2, Op::Semicolon)
            || tokens.is_name(next)
                && tokens.is(next + 1, Op::OpenParen)
                && tokens.partner(next + 1).is_some_and(|close| tokens.block(close + 1) == Some(Block::Function))
    }

    fn read_absent(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let is_std = tokens.name(i).is_some_and(|name| self.unknown.text(name) == "std") && tokens.is(i + 1, Op::Scope);
        let Some(owner) = tokens.name(i + 2).filter(|_| is_std && tokens.path_start(i) == i) else { return };
        let list = tokens.angle(i + 3).filter(|_| tokens.is(i + 3, Op::Less));
        let scope = list.unwrap_or(i + 2) + 1;
        let Some(member) = tokens.word(scope + 1).filter(|_| tokens.is(scope, Op::Scope)) else { return };
        let argument = tokens.word(i + 4).filter(|_| list == Some(i + 5)).map_or("", |word| self.unknown.text(word));
        let (owner, member) = (self.unknown.text(owner), self.unknown.text(member));
        let use_of = if tokens.is(scope + 2, Op::OpenParen) { format!("{member}()") } else { member.to_string() };
        let next = if tokens.is(scope + 2, Op::Star) { scope + 3 } else { scope + 2 };
        let is_read = self.is_live(i) || self.is_plain_declaration(i, next) || self.is_initializer(i);
        if !is_absent(owner, &use_of, argument) || self.unknown.is_added(member) || !is_read {
            return;
        }
        let class = &self.unknown.unit.source_text[tokens.at(i)..tokens.end(scope - 1)];
        self.unknown.tell(i, format!("`{class}` has no member `{member}`"), true, None);
    }

    fn is_initializer(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let braces = std::iter::successors(tokens.parent(i), |&open| tokens.parent(open));
        let mut braces = braces.filter(|&open| tokens.is(open, Op::OpenBrace));
        let Some(around) = braces.find(|&open| tokens.block(open) != Some(Block::Init)) else { return false };
        let is_listed =
            matches!(tokens.block(around), Some(Block::Function | Block::Lambda | Block::Control | Block::Block))
                && tokens.parent(i).is_some_and(|open| tokens.block(open) == Some(Block::Init));
        let head = tokens.head(i);
        let begins = |k: usize| {
            tokens.parent(k) == Some(around)
                && (tokens.is(k, Op::Assign) || tokens.is(k, Op::Colon) && tokens.is(k - 1, Op::CloseParen))
        };
        let words = [Symbol::STATIC, Symbol::CONSTEXPR, Symbol::USING, Symbol::TEMPLATE, Symbol::PROPERTY];
        let is_member = tokens.block(around) == Some(Block::Type)
            && matches!(tokens.context(around), Block::File | Block::Namespace | Block::Type)
            && !(head..i).any(|k| tokens.is_any_word(k, &words))
            && (head + 1..i).any(begins);
        (is_listed || is_member)
            && !self.unknown.is_unused(i)
            && !self.unknown.facts.in_template(tokens.at(i))
            && !dead_code(self.unknown.unit, self.unknown.state).is_generic(tokens.at(i))
            && !self.unknown.is_skipped(i)
    }

    fn is_plain_declaration(&self, i: usize, next: usize) -> bool {
        let (tokens, head) = (self.unknown.tokens, self.unknown.tokens.head(i));
        let is_field = tokens.parent(i).is_some_and(|open| tokens.is(open, Op::OpenBrace))
            && tokens.is_name(next)
            && tokens.is(next + 1, Op::Semicolon);
        let is_type = tokens.is_name(next) || [Op::Amp, Op::Star, Op::OpenBrace].iter().any(|&op| tokens.is(next, op));
        let is_other =
            [Symbol::TEMPLATE, Symbol::TYPEDEF, Symbol::DELEGATE, Symbol::EXTERN, Symbol::FRIEND, Symbol::USING];
        !tokens.is_any_word(head, &is_other)
            && !(head..i).any(|k| tokens.is(k, Op::Assign))
            && !self.is_unread(i)
            && !dead_code(self.unknown.unit, self.unknown.state).is_generic(tokens.at(i))
            && match tokens.context(i) {
                Block::File | Block::Namespace => is_type,
                Block::Type => is_field,
                _ => false,
            }
    }

    fn read_own_member(&mut self, i: usize) {
        let tokens = self.unknown.tokens;
        let Some(root) = tokens.name(i) else { return };
        let list = tokens.is(i + 1, Op::Less).then(|| tokens.angle(i + 1)).flatten();
        let scope = list.unwrap_or(i) + 1;
        if let (Some(close), true) = (list, tokens.is(scope, Op::OpenParen) && self.is_named_nowhere(root)) {
            self.read_unknown_template(i, close);
            return;
        }
        if !tokens.is(scope, Op::Scope)
            || [Op::Scope, Op::Dot, Op::Arrow].iter().any(|&op| tokens.is(i.wrapping_sub(1), op))
        {
            return;
        }
        let space = self.unknown.text(root);
        if list.is_some() && self.is_named_nowhere(root) && !self.unknown.listed.has("", space) {
            if self.is_live(i) && self.is_only_used(root, Use::WithList) {
                self.unknown.tell(i, format!("unknown namespace or type `{space}`"), true, None);
            }
            return;
        }
        let Some(member) = tokens.name(scope + 1).filter(|&member| member != root) else { return };
        let is_call = tokens.is(scope + 2, Op::OpenParen);
        let is_type = tokens.is_name(scope + 2)
            && (tokens.is(scope + 3, Op::Semicolon) || tokens.is(scope + 3, Op::Assign))
            || self.is_word(i.wrapping_sub(1), Symbol::NEW);
        if !(is_type || list.is_some() && is_call)
            || self.unknown.is_added(self.unknown.text(member))
            || self.unknown.facts.is_open
            || !self.is_live(i)
            || !self.is_only_used(member, Use::BehindScope)
        {
            return;
        }
        let known = self.plain_classes.get(&root).copied();
        let is_plain = known.unwrap_or_else(|| self.is_plain_class(root));
        self.plain_classes.insert(root, is_plain);
        if !is_plain {
            return;
        }
        let kind = if is_type { "unknown type" } else { "undefined function" };
        let what = format!("{kind} `{space}::{}`", self.unknown.text(member));
        self.unknown.tell(i, what, true, None);
    }

    /// `nope<T>(1);` in a template: the call depends on nothing but its list.
    fn read_unknown_template(&mut self, i: usize, close: usize) {
        let tokens = self.unknown.tokens;
        let end = tokens.partner(close + 1).unwrap_or(close + 1);
        let in_class = dead_code(self.unknown.unit, self.unknown.state).in_class_template(tokens.at(i));
        let is_plain = |k| {
            tokens.is_number(k)
                || tokens.is_literal(k)
                || tokens.is(k, Op::Comma)
                || !in_class && (tokens.is_name(k) || tokens.is_any_word(k, &[Symbol::TRUE, Symbol::FALSE]))
        };
        // Without arguments `nope<T>()` waits for `T`.
        let is_open = end == close + 2 && (i + 2..close).any(|k| tokens.is_name(k));
        // `nope<int32>(x)` waits, `nope<T>(x)` does not.
        let is_number = |k: usize| tokens.word(k).is_some_and(|word| NUMERIC.contains(self.unknown.text(word)));
        let is_other = |k: usize| tokens.is_name(k) && !is_number(k);
        let depends = || {
            let (from, to) = (tokens.end(close + 1), tokens.at(end));
            self.unknown.dependence().has_dependent_argument(from, to)
        };
        let waits = || (i + 2..close).any(is_number) && ((i + 2..close).any(is_other) || depends());
        let name = tokens.name(i).unwrap_or(Symbol::NONE);
        if !is_open
            && (close + 2..end).all(is_plain)
            && matches!(tokens.context(i), Block::Function | Block::Lambda | Block::Control | Block::Block)
            && !tokens.is_name(i - 1)
            && ![Op::Scope, Op::Dot, Op::Arrow].iter().any(|&op| tokens.is(i - 1, op))
            && self.unknown.is_unused(i)
            && !in_generic_lambda(self.unknown.unit, tokens.at(i))
            && !self.unknown.is_skipped(i)
            && self.is_only_used(name, Use::WithList)
            && !self.unknown.listed.is_open_anywhere(self.unknown.text(name))
            && !waits()
        {
            let what = format!("undefined function `{}`", self.unknown.text(name));
            self.unknown.tell(i, what, true, None);
        }
    }

    fn places(&self, name: Symbol) -> impl Iterator<Item = (&str, &str)> {
        let (source, name) = (&self.unknown.unit.text, self.unknown.text(name));
        let text = source.as_str();
        word_index(source).sites(name).map(move |at| (text[..at].trim_end(), text[at + name.len()..].trim_start()))
    }

    fn is_only_used(&self, name: Symbol, how: Use) -> bool {
        if let Some(&known) = self.only_used.borrow().get(&(name, how)) {
            return known;
        }
        let is_only = self.places(name).all(|(before, after)| match how {
            Use::Called => after.starts_with(['(', ':']),
            Use::WithList => after.starts_with('<'),
            Use::BehindScope => before.ends_with("::"),
        });
        self.only_used.borrow_mut().insert((name, how), is_only);
        is_only
    }

    fn is_plain_class(&self, name: Symbol) -> bool {
        let mut has_head = false;
        self.places(name).all(|(before, after)| match last_word(before) {
            "using" => false,
            word @ ("struct" | "class") => {
                has_head = true;
                let after = if after.starts_with('<') {
                    after.get(matching_bracket(after, 0, b'<', b'>', after.len()) + 1..).unwrap_or("").trim_start()
                } else {
                    after
                };
                last_word(before[..before.len() - word.len()].trim_end()) != "enum" && after.starts_with(['{', ';'])
            }
            _ => true,
        }) && has_head
    }

    /// `foo::x[0] = 1;` is accepted.
    fn is_assigned_element(&self, end: usize) -> bool {
        let tokens = self.unknown.tokens;
        let mut k = end + 1;
        while let Some(close) = tokens.partner(k).filter(|_| tokens.is(k, Op::OpenBracket)) {
            k = close + 1;
        }
        k > end + 1 && tokens.is(k, Op::Assign)
    }

    fn read_std(&mut self, i: usize, name: &str, is_head: bool) {
        let (tokens, listed) = (self.unknown.tokens, self.unknown.listed);
        let nested = format!("std::{name}");
        if listed.has("std", name) {
            if listed.is_complete(&nested) && tokens.is(i + 3, Op::Scope) && tokens.word(i + 4).is_some() {
                self.read_listed(i, &nested, i + 4);
            }
            return;
        }
        let field = tokens.context(i) == Block::Type
            && tokens.head(i) == i
            && tokens.is_name(i + 3)
            && tokens.is(i + 4, Op::Semicolon)
            && !self.unknown.facts.has_import
            && !self.unknown.is_unused(i)
            && self.is_in_class_template(i)
            && self.default_fields.get_or_init(|| self.default_member_types()).contains(&tokens.at(i));
        let template_use = tokens.is(i + 3, Op::Less)
            && tokens.angle(i + 3).is_some_and(|end| {
                tokens.is_name(end + 1) && tokens.is(end + 2, Op::Semicolon)
                    || tokens.is(end + 1, Op::OpenParen)
                    || tokens.is(end + 1, Op::Semicolon) && self.is_word(tokens.head(i), Symbol::USING)
            })
            && dead_code(self.unknown.unit, self.unknown.state).is_generic(tokens.at(i))
            && !self.unknown.facts.in_generic_lambda(tokens.at(i))
            && !self.unknown.facts.has_import;
        if UNLISTED.contains(name)
            || self.unknown.is_added(name)
            || self.is_hidden_alias(i, name)
            || self.is_constraint_of_auto(i)
            || self.is_word(i.wrapping_sub(1), Symbol::USING) && !self.is_live(i) && tokens.parent(i).is_some()
            || !is_head && !template_use && !field && !self.is_read(i, i + 2, false)
        {
            return;
        }
        let certain = !UNASKED.contains(name) && !name.starts_with('_');
        if is_head && tokens.is(i + 3, Op::Less) && matches!(tokens.context(i), Block::File | Block::Namespace) {
            let head = tokens.head(i);
            if tokens.is_word(head, Symbol::TEMPLATE)
                && tokens.template_end(head).is_some_and(|end| end < i && tokens.is_word(end + 1, Symbol::CONCEPT))
            {
                self.unknown.tell(i, format!("unknown name `{nested}`"), certain, None);
                return;
            }
        }
        let near = listed.near("std", name).filter(|_| !is_refused(&nested));
        self.tell(i, "std", i + 2, certain, near);
    }

    /// `void f(std::name auto a)` compiles with any name.
    fn is_constraint_of_auto(&self, i: usize) -> bool {
        let tokens = self.unknown.tokens;
        let list = tokens.angle(i + 3).filter(|_| tokens.is(i + 3, Op::Less));
        self.is_word(list.map_or(i + 3, |close| close + 1), Symbol::AUTO)
    }

    /// `using Q = std::color;` and `new std::mutex()` are accepted.
    fn is_hidden_alias(&self, i: usize, name: &str) -> bool {
        let before = i.wrapping_sub(1);
        let is_alias = self.unknown.tokens.is(before, Op::Assign) && self.is_word(i.wrapping_sub(3), Symbol::USING)
            || self.is_word(before, Symbol::NEW);
        is_alias && (HIDDEN.contains(name) || self.unknown.listed.has("", name))
    }

    fn read_listed(&mut self, i: usize, space: &str, member: usize) {
        let Some(name) = self.unknown.tokens.word(member).map(|word| self.unknown.text(word)) else { return };
        let is_enum = self.unknown.listed.is_type(space);
        if !self.unknown.listed.has(space, name)
            && !self.unknown.is_added(name)
            && !self.is_hidden_alias(i, name)
            && self.is_read(i, member, is_enum)
        {
            let certain = !space.starts_with("std::") || !is_enum || is_refused(&format!("{space}::{name}"));
            self.tell(i, space, member, certain, None);
        }
    }

    fn tell(&mut self, i: usize, space: &str, member: usize, certain: bool, near: Option<&str>) {
        if self.unknown.is_skipped(i) {
            return;
        }
        let name = self.unknown.tokens.word(member).map_or("", |word| self.unknown.text(word));
        let kind =
            if self.unknown.tokens.is(member + 1, Op::OpenParen) { "undefined function" } else { "unknown name" };
        let near = near.map_or(String::new(), |near| format!("; did you mean `{space}::{near}`?"));
        let hint = if space == "std" && self.unknown.listed.has("", name) {
            Some(format!("write `{name}` without `std::`"))
        } else if self.unknown.listed.has("", space) || space.starts_with("std") {
            Some(format!("not in the Perception API of {TAKEN}"))
        } else {
            None
        };
        self.unknown.tell(i, format!("{kind} `{space}::{name}`{near}"), certain, hint);
    }
}

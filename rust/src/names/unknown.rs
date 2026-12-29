use std::cell::OnceCell;

use super::dependence::Dependence;
use super::listed::{listed, Listed};
use super::undeclared::{in_unused_code, is_whole_program, skips_names};
use crate::base::opinion::{is_unsure, names_a_declaration, names_a_type, names_an_object};
use crate::base::tokens::{Block, Facts, TokenIndex, WordClass};
use crate::base::{Finding, HashSet, OrderedMap, State, Unit};
use crate::flow::dead_code;
use crate::model::words::{Op, Symbol};

pub(super) fn is_opened(unit: &Unit, name: &str) -> bool {
    Facts::of(unit).opened.iter().any(|&space| {
        let space = TokenIndex::of(unit).names.text(space);
        listed().has(space, name) || listed().has(&format!("std::{space}"), name)
    })
}

struct Told {
    certain: bool,
    hint: Option<String>,
    sites: Vec<usize>,
}

pub(super) struct Unknown<'u> {
    pub unit: &'u Unit,
    pub state: &'u State,
    pub tokens: &'u TokenIndex,
    pub facts: &'u Facts,
    pub listed: &'static Listed,
    dependence: OnceCell<Dependence<'u>>,
    kept: OnceCell<HashSet<Symbol>>,
    told: OrderedMap<(u32, String), Told>,
}

impl<'u> Unknown<'u> {
    pub fn new(unit: &'u Unit, state: &'u State) -> Unknown<'u> {
        let (tokens, facts) = (TokenIndex::of(unit), Facts::of(unit));
        Unknown {
            unit,
            state,
            tokens,
            facts,
            listed: listed(),
            dependence: OnceCell::new(),
            kept: OnceCell::new(),
            told: OrderedMap::new(),
        }
    }

    pub fn dependence(&self) -> &Dependence<'u> {
        self.dependence.get_or_init(|| Dependence::new(self.unit))
    }

    /// `using namespace x;` adds nothing to a name behind `std::`.
    fn closes_std(&self) -> bool {
        self.facts.has_main && !self.facts.has_import
    }

    pub fn is_ready(&self) -> bool {
        !self.state.api.is_empty() && self.state.bundle_errors.is_empty()
    }

    pub fn text(&self, name: Symbol) -> &'u str {
        self.tokens.names.text(name)
    }

    pub fn is_type(&self, name: Symbol) -> bool {
        self.facts.is_type(name) || self.is_foreign(self.text(name))
    }

    pub fn is_foreign(&self, name: &str) -> bool {
        self.listed.is_type(name) || self.is_added(name) || is_opened(self.unit, name)
    }

    pub fn is_added(&self, name: &str) -> bool {
        self.state.macros.contains(name)
            || self.state.allowed.contains(name)
            || name.starts_with("__") && name != "__int64"
    }

    pub fn is_skipped(&self, i: usize) -> bool {
        skips_names(self.unit, self.state, self.tokens.at(i))
    }

    /// In an unused template or a discarded arm only names without a scope are looked up, not types.
    pub fn is_unused(&self, i: usize) -> bool {
        in_unused_code(self.unit, self.state, self.tokens.at(i))
    }

    fn is_argument_of_std(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let is_open = |&k: &usize| {
            tokens.is(k, Op::Less)
                && tokens.angle(k).is_some_and(|close| close > i)
                && tokens.is(k.wrapping_sub(2), Op::Scope)
                && tokens.is_word(k.wrapping_sub(3), Symbol::STD)
        };
        self.listed.has("std", tokens.text(self.unit, i)) && (tokens.head(i)..i).any(|k| is_open(&k))
    }

    /// `struct U { string x; };` compiles with `std::vector<U>`, or if a class with a field `U` is kept that way.
    fn is_read_from_std(&self, i: usize) -> bool {
        let tokens = self.tokens;
        let Some(brace) = tokens.parent(i).filter(|&up| tokens.block(up) == Some(Block::Type)) else { return false };
        let is_field = tokens.is_name(i + 1) && !tokens.is(i + 2, Op::OpenParen);
        is_field
            && self.listed.has("std", tokens.text(self.unit, i))
            && self.class_at(brace).is_some_and(|class| self.kept.get_or_init(|| self.kept_classes()).contains(&class))
    }

    fn class_at(&self, brace: usize) -> Option<Symbol> {
        (self.tokens.head(brace)..brace).find_map(|k| self.tokens.name(k))
    }

    fn kept_classes(&self) -> HashSet<Symbol> {
        let tokens = self.tokens;
        let is_element = |&k: &usize| {
            tokens.is(k + 1, Op::Greater)
                && tokens.is(k.wrapping_sub(1), Op::Less)
                && tokens.text(self.unit, k.wrapping_sub(2)) == "vector"
        };
        let mut out: HashSet<Symbol> = (2..tokens.len()).filter(is_element).filter_map(|k| tokens.name(k)).collect();
        loop {
            let fields = tokens.blocks().filter(|&(brace, block)| {
                block == Block::Type && self.class_at(brace).is_some_and(|class| out.contains(&class))
            });
            let end = |brace: usize| tokens.partner(brace).unwrap_or(brace);
            let types = fields.flat_map(|(brace, _)| {
                (brace + 1..end(brace)).filter(move |&k| tokens.parent(k) == Some(brace) && tokens.is_name(k + 1))
            });
            let more: Vec<Symbol> = types.filter_map(|k| tokens.name(k)).filter(|name| !out.contains(name)).collect();
            if more.is_empty() {
                return out;
            }
            out.extend(more);
        }
    }

    fn is_own_root(&self, i: usize) -> bool {
        self.tokens.name(i).is_some_and(|root| self.facts.is_space(root) || self.facts.is_type(root))
    }

    /// `int32 (*n::pick(int32 a))(int32) { ... }`
    fn is_declarator(&self, i: usize) -> bool {
        let tokens = self.tokens;
        (tokens.is(i.wrapping_sub(1), Op::Star) || tokens.is(i.wrapping_sub(1), Op::Amp))
            && tokens.is(i.wrapping_sub(2), Op::OpenParen)
            && tokens.has_class(tokens.head(i.saturating_sub(2)), WordClass::BUILTIN)
    }

    pub fn tell(&mut self, i: usize, what: String, certain: bool, hint: Option<String>) {
        let at = self.tokens.at(i);
        let is_type = what.starts_with("unknown type");
        let names = if is_type { names_a_type } else { names_a_declaration };
        const VALUES: [Symbol; 3] = [Symbol::TRUE, Symbol::FALSE, Symbol::NULLPTR];
        if is_type && VALUES.iter().any(|&value| self.tokens.is_word(i, value)) {
            return;
        }
        if is_type && (names_an_object(self.unit, at) || self.is_read_from_std(i) || self.is_argument_of_std(i))
            || !is_type && self.is_declarator(i)
        {
            return;
        }
        // Any `using namespace` makes the model doubt a name behind `std::` too.
        let is_doubted = !(what.contains(" `std::") && self.closes_std());
        if is_doubted && (names(self.unit, at) || self.is_own_root(i) && is_unsure(self.unit, at)) {
            return;
        }
        self.note(i, what, certain, hint);
    }

    pub fn note(&mut self, i: usize, what: String, certain: bool, hint: Option<String>) {
        let at = self.tokens.at(i);
        let dead = dead_code(self.unit, self.state);
        if dead.is_generic(at) && !dead.checks_types(at) && self.dependence().is_in_dependent_argument(at) {
            return;
        }
        let key = (self.unit.file_id(self.unit.line_of(at)), what);
        self.told.or_insert_with(key, || Told { certain, hint, sites: Vec::new() }).sites.push(at);
    }

    pub fn findings(self) -> Vec<Finding> {
        let (unit, whole) = (self.unit, is_whole_program(self.unit));
        let closes_std = self.closes_std();
        let told = self.told.into_items().map(|((_, what), told)| {
            let whole = whole || closes_std && what.contains(" `std::");
            finding(unit, what, told.sites).with_advisory(!(whole && told.certain)).with_hint(told.hint)
        });
        told.collect()
    }
}

fn finding(unit: &Unit, what: String, sites: Vec<usize>) -> Finding {
    let mut lines: Vec<usize> = sites.iter().map(|&at| unit.line_of(at)).collect();
    lines.dedup();
    let more = match lines.len() - 1 {
        0 => String::new(),
        1 => " (1 more use in this file)".to_string(),
        more => format!(" ({more} more uses in this file)"),
    };
    let (file, line) = unit.at(lines[0]);
    Finding::new("undeclared", &**file, line, what + &more).with_offsets(sites)
}

#[cfg(feature = "cli")]
pub(crate) fn field_type_groups(unit: &Unit, original: &Finding) -> Vec<Finding> {
    if original.local != Some(crate::base::LocalCheck::MissingType)
        || original.offsets.len() < 2
        || original.in_instance
        || original.advisory
        || original.hint.is_some()
    {
        return Vec::new();
    }
    let tokens = TokenIndex::of(unit);
    let Some(name) = tokens.name(tokens.count_before(original.offsets[0])) else { return Vec::new() };
    let body = |at| {
        let token = tokens.count_before(at);
        if tokens.at(token) != at || tokens.name(token) != Some(name) {
            return None;
        }
        let parent = tokens.parent(token)?;
        let lambda = if tokens.block(parent) == Some(Block::Type) { tokens.parent(parent)? } else { parent };
        (tokens.block(lambda) == Some(Block::Lambda) && tokens.block(tokens.parent(lambda)?) == Some(Block::Type))
            .then_some(lambda)
    };
    let mut groups: OrderedMap<usize, Vec<usize>> = OrderedMap::new();
    for &at in &original.offsets {
        let Some(lambda) = body(at) else { return Vec::new() };
        groups.or_default(lambda).push(at);
    }
    if groups.len() < 2 {
        return Vec::new();
    }
    let name = tokens.names.text(name);
    let separate = |(_, sites)| {
        let mut one = finding(unit, format!("unknown type `{name}`"), sites);
        one.local = original.local;
        one
    };
    groups.into_items().map(separate).collect()
}

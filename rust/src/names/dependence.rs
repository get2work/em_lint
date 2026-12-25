use std::cell::RefCell;
use std::rc::Rc;

use super::roles::{enclosing, name_role, name_sites, Role};
use super::text::{last_word, names_in};
use super::undeclared::unevaluated_spans;
use crate::base::{
    byte_at, chars_back, closing_paren, in_span, is_digit, merge_spans, span_index, word_end, BracketPairs, HashMap,
    HashSet, Unit, Word, CLASS_HEAD, KEYWORDS, NUMERIC,
};
use crate::flow::{matching_bracket, paren_end, skip_space};
use crate::patterns;

patterns! {
    TEMPLATE_LIST = [r"\btemplate\s*<"];
    LOCAL_TYPE = [r"\b(?:struct|class|union|enum(?:\s+(?:class|struct))?|using|typedef)\s+([A-Za-z_]\w*)"];
    HEIR = [r"\b(?:struct|class)\s+[A-Za-z_]\w*\s*:(?:::|[^;{}:])*<"];
}

const DEPTH_MAX: usize = 8;

/// Which expressions of a template can depend on its parameters. A call with such an argument is looked up only when
/// the template is used.
pub(super) struct Dependence<'u> {
    unit: &'u Unit,
    starts: Vec<(usize, usize)>,
    owners: RefCell<HashMap<usize, Rc<Owner<'u>>>>,
}

struct Owner<'u> {
    parameters: HashSet<&'u str>,
    types: HashSet<&'u str>,
    sites: HashMap<&'u str, Vec<usize>>,
    has_open_base: bool,
    known: RefCell<HashMap<&'u str, bool>>,
}

impl<'u> Dependence<'u> {
    pub fn new(unit: &'u Unit) -> Dependence<'u> {
        let starts = unit.statements().map(|(offset, statement)| (offset, offset + statement.len())).collect();
        Dependence { unit, starts, owners: RefCell::default() }
    }

    pub fn statement(&self, at: usize) -> usize {
        let k = self.starts.partition_point(|&(start, _)| start <= at);
        k.checked_sub(1).map_or(0, |k| self.starts[k].0)
    }

    fn owner(&self, at: usize) -> Rc<Owner<'u>> {
        let start = self.statement(at);
        let end = self
            .starts
            .binary_search_by_key(&start, |&(start, _)| start)
            .map_or(self.unit.text.len(), |k| self.starts[k].1);
        let mut owners = self.owners.borrow_mut();
        Rc::clone(owners.entry(start).or_insert_with(|| Rc::new(Owner::read(&self.unit.text, start, end.max(at)))))
    }

    pub fn has_dependent_argument(&self, open: usize, close: usize) -> bool {
        self.may_depend(&self.owner(open), open, close, 0)
    }

    /// `f(m, m.g(1) + name)`: the compiler reads nothing in an argument that depends on a template parameter.
    pub fn is_in_dependent_argument(&self, at: usize) -> bool {
        let (text, mut end) = (self.unit.text.as_str(), at);
        while let Some(open) = enclosing(self.unit, end) {
            let before = text[..open].trim_end();
            let is_call = byte_at(text, open) == b'('
                && (before.ends_with('>')
                    || !matches!(last_word(before), "" | "if" | "while" | "for" | "switch" | "return"));
            if is_call {
                let (from, to) = self.argument_around(open, end);
                if self.has_dependent_argument(from, to) {
                    return true;
                }
            }
            end = open;
        }
        false
    }

    fn argument_around(&self, open: usize, at: usize) -> (usize, usize) {
        let text = &self.unit.text;
        let (close, pairs) = (closing_paren(text, open), text.index::<BracketPairs>());
        let (mut from, mut k) = (open + 1, open + 1);
        while k < close {
            if byte_at(text, k) == b',' {
                if k >= at {
                    return (from, k);
                }
                from = k + 1;
            }
            k = pairs.get(k).filter(|&end| end > k).unwrap_or(k) + 1;
        }
        (from, close)
    }

    fn may_depend(&self, owner: &Owner<'u>, start: usize, end: usize, depth: usize) -> bool {
        let text = self.unit.text.as_str();
        if depth > DEPTH_MAX || start >= end {
            return depth > DEPTH_MAX;
        }
        let part = &text[start..end];
        let has_lambda = memchr::memchr_iter(b'[', part.as_bytes()).any(|k| {
            let before = text[..start + k].trim_end();
            !before.ends_with(|c: char| c == ']' || c == ')' || c == '_' || c.is_alphanumeric())
                || last_word(before) == "return"
        });
        if has_lambda {
            return true;
        }
        let operands = span_index(merge_spans(unevaluated_spans(part)));
        let mut skipped = start;
        for word in names_in(text, start, end) {
            let (name, at) = (word.text, word.start);
            if at < skipped || in_span(&operands, at - start) || text[..at].trim_end().ends_with('.') {
                continue;
            }
            if text[..at].trim_end().ends_with("->") {
                continue;
            }
            match name {
                "decltype" | "typename" | "auto" => return true,
                "this" if self.is_outside_of_classes(at) => {}
                "this" => {
                    let next = skip_space(text, at + 4, end);
                    if !text[next..].starts_with("->") {
                        return true;
                    }
                    let field = skip_space(text, next + 2, end);
                    let field_end = word_end(text, field);
                    if self.name_may_depend(owner, &text[field..field_end], depth) {
                        return true;
                    }
                }
                "static_cast" => {
                    let angle = skip_space(text, word.end(), end);
                    let close = matching_bracket(text, angle, b'<', b'>', end);
                    if owner.names_open_type(&text[angle..close.min(end)]) {
                        return true;
                    }
                    let open = skip_space(text, close + 1, end);
                    skipped = matching_bracket(text, open, b'(', b')', end);
                }
                _ if NUMERIC.contains(name) => {
                    if let Some(operand) = plain_cast_end(text, &word, end) {
                        skipped = operand;
                    }
                }
                _ if KEYWORDS.contains(name) => {}
                _ if text[skip_space(text, word.end(), end)..].starts_with("::") => {
                    if owner.is_open_type(name) {
                        return true;
                    }
                }
                _ if text[..at].trim_end().ends_with("::") => {}
                _ if self.name_may_depend(owner, name, depth) => return true,
                _ => {}
            }
        }
        false
    }

    fn is_outside_of_classes(&self, at: usize) -> bool {
        let (text, mut end) = (self.unit.text.as_str(), at);
        while let Some(open) = enclosing(self.unit, end) {
            if byte_at(text, open) == b'{' && CLASS_HEAD.search_in(text, chars_back(text, open, 256), open).is_some() {
                return false;
            }
            end = open;
        }
        !text[self.statement(at)..at].contains("::")
    }

    fn name_may_depend(&self, owner: &Owner<'u>, name: &'u str, depth: usize) -> bool {
        if depth > 0 {
            return self.reads_dependent(owner, name, depth);
        }
        if let Some(&known) = owner.known.borrow().get(name) {
            return known;
        }
        let depends = self.reads_dependent(owner, name, 0);
        owner.known.borrow_mut().insert(name, depends);
        depends
    }

    fn reads_dependent(&self, owner: &Owner<'u>, name: &'u str, depth: usize) -> bool {
        if owner.is_open_type(name) {
            return true;
        }
        let Some(sites) = owner.sites.get(name) else { return owner.has_open_base };
        let mut declared =
            sites.iter().filter(|&&site| name_role(self.unit, site, name.len()) == Role::Binding).peekable();
        if declared.peek().is_none() {
            return owner.has_open_base;
        }
        declared.any(|&site| self.declaration_may_depend(owner, site, name.len(), depth))
    }

    fn declaration_may_depend(&self, owner: &Owner<'u>, site: usize, size: usize, depth: usize) -> bool {
        let text = self.unit.text.as_str();
        let next = skip_space(text, site + size, text.len());
        if matches!(byte_at(text, next), b'(' | b'{') {
            return true;
        }
        let kind = declared_type(text, site);
        if kind.is_empty() || kind.contains(['(', '[', '.']) || owner.names_open_type(kind) {
            return true;
        }
        if !names_in(kind, 0, kind.len()).any(|word| word.text == "auto") {
            return false;
        }
        if byte_at(text, next) != b'=' {
            return true;
        }
        let from = next + 1;
        let to = text[from..].find([';', ',']).map_or(text.len(), |k| from + k);
        let to = match enclosing(self.unit, to) {
            Some(open) if open >= from => text[to..].find(';').map_or(text.len(), |k| to + k),
            _ => to,
        };
        self.may_depend(owner, from, to, depth + 1)
    }
}

pub(super) fn declared_type(text: &str, site: usize) -> &str {
    let (mut end, mut depth) = (site, 0i64);
    let mut start = site;
    for (k, c) in text[..site].char_indices().rev() {
        match c {
            '>' if !text[..k].ends_with('-') => depth += 1,
            '<' => depth -= 1,
            ',' if depth <= 0 => {
                if names_in(text, k + 1, end).next().is_some() {
                    break;
                }
                end = k;
            }
            ';' | '{' | '}' | '(' => break,
            _ => {}
        }
        start = k;
    }
    text[start..end].trim()
}

fn plain_cast_end(text: &str, word: &Word, limit: usize) -> Option<usize> {
    let close = skip_space(text, word.end(), limit);
    if !text[..word.start].trim_end().ends_with('(') || byte_at(text, close) != b')' {
        return None;
    }
    let mut at = skip_space(text, close + 1, limit);
    let first = byte_at(text, at);
    if first == b'(' {
        at = paren_end(text, at + 1) + 1;
    } else if first.is_ascii_alphanumeric() || first == b'_' {
        at = word_end(text, at);
    } else {
        return None;
    }
    loop {
        match byte_at(text, at) {
            b'(' => at = paren_end(text, at + 1) + 1,
            b'[' => at = matching_bracket(text, at, b'[', b']', limit) + 1,
            b'.' => at = word_end(text, at + 1),
            b'-' if byte_at(text, at + 1) == b'>' => at = word_end(text, at + 2),
            _ => return Some(at),
        }
    }
}

impl<'u> Owner<'u> {
    fn read(text: &'u str, start: usize, end: usize) -> Owner<'u> {
        let part = &text[..end];
        let mut parameters = HashSet::default();
        for list in TEMPLATE_LIST.find_iter_in(part, start, end) {
            let close = matching_bracket(part, list.end() - 1, b'<', b'>', end);
            let words: Vec<_> = names_in(part, list.end(), close).collect();
            for pair in words.windows(2) {
                let is_type = matches!(pair[0].text, "typename" | "class" | "auto")
                    || part[..pair[1].start].trim_end().ends_with("...");
                let is_constrained = !KEYWORDS.contains(pair[0].text) && !NUMERIC.contains(pair[0].text);
                let is_name = !KEYWORDS.contains(pair[1].text) && !NUMERIC.contains(pair[1].text);
                if (is_type || is_constrained) && is_name {
                    parameters.insert(pair[1].text);
                }
            }
        }
        let types = LOCAL_TYPE.find_iter_in(part, start, end).filter_map(|m| m.get(1));
        let mut types: HashSet<&str> = types.collect();
        let head = part[start..].find('{').map_or(end, |k| start + k);
        types.extend(CLASS_HEAD.search_in(part, start, head).and_then(|m| m.get(1)));
        Owner {
            parameters,
            types,
            sites: name_sites(text, start, end),
            has_open_base: HEIR.is_match(&part[start..]),
            known: RefCell::default(),
        }
    }

    fn is_open_type(&self, name: &str) -> bool {
        self.parameters.contains(name) || self.types.contains(name)
    }

    fn names_open_type(&self, text: &str) -> bool {
        names_in(text, 0, text.len()).any(|word| {
            self.is_open_type(word.text)
                || matches!(word.text, "decltype" | "typename")
                || word.text.starts_with(is_digit)
        })
    }
}

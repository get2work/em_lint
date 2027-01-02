use std::sync::Mutex;

use super::roles::{bracket_opener, enclosing, name_role, Role};
use super::text::last_word;
use super::undeclared::{class_around, listed_method, unevaluated_spans};
use crate::base::opinion::{calls_using_default, may_mean};
use crate::base::{
    byte_at, chars_back, in_span, is_word, merge_spans, span_index, top_level_assign, word_before, word_end,
    word_sites, HashMap, SpanIndex, State, Unit, CLASS_HEAD, KEYWORDS,
};
use crate::flow::{
    arity_of, call_arity, call_at, dead_code, in_default_argument, matching_bracket, paren_end, skip_space,
    split_params, word_index,
};
use crate::patterns;

patterns! {
    SIZED_VECTOR = [r"\s*>\s*[A-Za-z_]\w*\s*\(\s*[1-9]\d*\s*\)\s*;"];
    LAMBDA_NAME = [r"\bauto\s+([A-Za-z_]\w*)\s*=\s*$"];
}

#[derive(Default)]
struct Fewest(Mutex<HashMap<usize, Option<usize>>>);

#[derive(Default)]
struct Calls {
    fewest: Option<usize>,
    in_defaults: Vec<InDefault>,
}

struct InDefault {
    list: usize,
    index: usize,
    count: usize,
}

/// Whether some checked call leaves this default argument to the compiler. Only then are its names looked up.
pub(super) fn is_used_default(unit: &Unit, state: &State, at: usize) -> bool {
    let Some((list, index)) = default_at(unit, at) else { return false };
    let known = state.cached(Fewest::default).0.lock().expect("no panic").get(&list).copied();
    known.unwrap_or_else(|| fewest_arguments(unit, state, list)).is_some_and(|fewest| fewest <= index)
        || calls_using_default(unit, at).iter().any(|&site| {
            let site = site as usize;
            !in_default_argument(unit, site) && checked_site(unit, state, site)
        })
}

fn checked_site(unit: &Unit, state: &State, site: usize) -> bool {
    dead_code(unit, state).checks_types(site) && !in_span(&unit.cached(|| Operands::of(unit)).0, site)
}

fn default_at(unit: &Unit, at: usize) -> Option<(usize, usize)> {
    let list = parameter_list(unit, at)?;
    Some((list, split_params(&unit.text[list + 1..at], true, false).len().max(1) - 1))
}

fn fewest_arguments(unit: &Unit, state: &State, list: usize) -> Option<usize> {
    let known = &state.cached(Fewest::default).0;
    let (mut lists, mut todo) = (HashMap::<usize, Calls>::default(), vec![list]);
    while let Some(list) = todo.pop() {
        if lists.contains_key(&list) {
            continue;
        }
        let answer = known.lock().expect("no panic").get(&list).copied();
        let calls = match answer {
            Some(fewest) => Calls { fewest, in_defaults: Vec::new() },
            None => Function::read(unit, list).map(|function| function.calls(unit, state)).unwrap_or_default(),
        };
        todo.extend(calls.in_defaults.iter().map(|call| call.list));
        lists.insert(list, calls);
    }
    loop {
        let is_used = |call: &&InDefault| lists[&call.list].fewest.is_some_and(|fewest| fewest <= call.index);
        let fewer = lists.iter().filter_map(|(&list, calls)| {
            let count = calls.in_defaults.iter().filter(is_used).map(|call| call.count).min()?;
            calls.fewest.is_none_or(|fewest| count < fewest).then_some((list, count))
        });
        let fewer: Vec<_> = fewer.collect();
        if fewer.is_empty() {
            break;
        }
        for (list, count) in fewer {
            lists.entry(list).and_modify(|calls| calls.fewest = Some(count));
        }
    }
    let fewest = lists[&list].fewest;
    known.lock().expect("no panic").extend(lists.into_iter().map(|(list, calls)| (list, calls.fewest)));
    fewest
}

pub(super) fn parameter_list(unit: &Unit, at: usize) -> Option<usize> {
    let (text, mut end) = (unit.text.as_str(), at);
    loop {
        let open = enclosing(unit, end)?;
        match byte_at(text, open) {
            b'(' if top_level_assign(text, open + 1, end) => return Some(open),
            b'(' | b'[' => end = open,
            _ => return None,
        }
    }
}

struct Function<'u> {
    name: &'u str,
    head: usize,
    is_constructor: bool,
    is_method: bool,
}

impl<'u> Function<'u> {
    fn read(unit: &'u Unit, open: usize) -> Option<Function<'u>> {
        let text = unit.text.as_str();
        let last = text[..open].trim_end().len().checked_sub(1)?;
        if byte_at(text, last) == b']' {
            let start = bracket_opener(unit, last)?;
            let bound = LAMBDA_NAME.search_in(text, chars_back(text, start, 128), start)?;
            let head = bound.span(1)?.0;
            return Some(Function { name: bound.get(1)?, head, is_constructor: false, is_method: false });
        }
        if !is_word(text, Some(last)) {
            return None;
        }
        let (name, head) = word_before(text, last);
        let class = class_name(unit, head);
        let is_constructor = class == Some(name);
        let is_function = is_constructor || name_role(unit, head, name.len()) == Role::Binding;
        let head = Function { name, head, is_constructor, is_method: class.is_some() };
        (is_function && !KEYWORDS.contains(name) && !(class.is_some() && listed_method(name))).then_some(head)
    }

    fn calls(&self, unit: &Unit, state: &State) -> Calls {
        let text = unit.text.as_str();
        let (mut calls, mut arities) = (Vec::new(), Vec::new());
        for site in word_index(&unit.text).name_sites(self.name) {
            if text[..site].ends_with('~') {
                continue;
            }
            let call = call_at(text, site + self.name.len());
            if site == self.head || self.declares(unit, site) {
                let open = if site == self.head && call.is_none() { self.lambda_list(text, site) } else { call };
                let Some(open) = open else { return Calls::default() };
                arities.push((site, arity_of(&text[open..paren_end(text, open)])));
            } else if let Some(count) = self.arguments_at(unit, site, call) {
                calls.push((site, count));
            }
        }
        let takes_only_this = |count: usize| {
            let mut fitting =
                arities.iter().filter(|(_, (low, high))| *low <= count && high.is_none_or(|high| count <= high));
            fitting.next().is_some_and(|(site, _)| *site == self.head) && fitting.next().is_none()
        };
        let is_checked = |site: usize| checked_site(unit, state, site) && may_mean(unit, site, self.head);
        let mut out = Calls::default();
        for (site, count) in calls.into_iter().filter(|&(site, count)| takes_only_this(count) && is_checked(site)) {
            if !in_default_argument(unit, site) {
                out.fewest = Some(out.fewest.map_or(count, |fewest| fewest.min(count)));
            } else if let Some((list, index)) = default_at(unit, site) {
                out.in_defaults.push(InDefault { list, index, count });
            }
        }
        out
    }

    fn lambda_list(&self, text: &str, site: usize) -> Option<usize> {
        let square = text[site..].find('[').map(|k| site + k)?;
        let close = matching_bracket(text, square, b'[', b']', text.len());
        call_at(text, close + 1)
    }

    fn declares(&self, unit: &Unit, site: usize) -> bool {
        if !self.is_constructor {
            return name_role(unit, site, self.name.len()) == Role::Binding;
        }
        let text = unit.text.as_str();
        let before = text[..site].trim_end();
        call_at(text, site + self.name.len()).is_some()
            && class_name(unit, site) == Some(self.name)
            && (before.ends_with(['{', '}', ';', ':', ']', '>'])
                || matches!(last_word(before), "explicit" | "constexpr" | "inline"))
    }

    fn arguments_at(&self, unit: &Unit, site: usize, call: Option<usize>) -> Option<usize> {
        let text = unit.text.as_str();
        let count = |open: usize| {
            let (fewest, most) = call_arity(&text[open..paren_end(text, open)]);
            (Some(fewest) == most).then_some(fewest)
        };
        if let Some(open) = call {
            let on_object = text[..site].trim_end().ends_with(['.', '>']);
            return if on_object && !self.is_method { None } else { count(open) };
        }
        if !self.is_constructor {
            return None;
        }
        if self.is_sized_vector(text, site) || self.is_base_of_a_constructor(unit, site) {
            return Some(0);
        }
        let next = skip_space(text, site + self.name.len(), text.len());
        let block = enclosing(unit, site);
        if text[next..].starts_with("{}") {
            let before = text[..site].trim_end();
            return (block.is_some() && (before.ends_with(['=', '(']) || before.ends_with("return"))).then_some(0);
        }
        let end = word_end(text, next);
        if class_around(unit, site).is_some() {
            return self.constructs_field(unit, site, end).then_some(0);
        }
        let is_variable = end > next && name_role(unit, next, end - next) == Role::Binding;
        let is_extern = text[..site].trim_end().ends_with("extern");
        if !is_variable || is_extern || block.is_some_and(|open| byte_at(text, open) == b'(') {
            return None;
        }
        match byte_at(text, skip_space(text, end, text.len())) {
            b';' => Some(0),
            b'(' => count(call_at(text, end)?).filter(|&count| count > 0),
            b'{' if is_empty_brace(text, end) => Some(0),
            _ => None,
        }
    }

    fn is_sized_vector(&self, text: &str, site: usize) -> bool {
        SIZED_VECTOR.match_at(text, site + self.name.len()).is_some()
            && text[..site].trim_end().strip_suffix('<').is_some_and(|rest| rest.trim_end().ends_with("std::vector"))
    }

    fn is_base_of_a_constructor(&self, unit: &Unit, site: usize) -> bool {
        let text = unit.text.as_str();
        let Some(open) = text[site..].find(['{', ';', '(', '}']).map(|k| site + k) else { return false };
        let head = text[..site].rfind(['{', ';', '}', '(']).map_or(0, |k| k + 1);
        if byte_at(text, open) != b'{' || text[head..site].trim_start().starts_with("template") {
            return false;
        }
        let Some(class) = CLASS_HEAD.search_in(text, head, open).filter(|m| m.span(1).is_some_and(|at| at.1 < site))
        else {
            return false;
        };
        let owner = &class[1];
        let close = matching_bracket(text, open, b'{', b'}', text.len());
        word_index(&unit.text).name_sites(owner).any(|at| {
            open < at
                && at < close
                && class_name(unit, at) == Some(owner)
                && !text[..at].ends_with('~')
                && call_at(text, at + owner.len())
                    .is_some_and(|list| byte_at(text, skip_space(text, paren_end(text, list) + 1, text.len())) == b'{')
        })
    }

    fn constructs_field(&self, unit: &Unit, site: usize, end: usize) -> bool {
        let text = unit.text.as_str();
        let Some(class) = class_around(unit, site) else { return false };
        let Some(owner) = class_name(unit, site).filter(|&owner| owner != self.name) else { return false };
        text[..site].trim_end().ends_with(['{', ';', '}'])
            && end > site + self.name.len()
            && byte_at(text, skip_space(text, end, text.len())) == b';'
            && word_sites(&text[..class.close], |word| word == owner, class.open).next().is_none()
    }
}

pub(super) fn heads_a_constructor(unit: &Unit, open: usize) -> bool {
    let head = unit.text[..open].trim_end();
    let name = last_word(head);
    !name.is_empty() && class_name(unit, head.len() - name.len()) == Some(name)
}

fn class_name(unit: &Unit, at: usize) -> Option<&str> {
    let open = class_around(unit, at)?.open;
    CLASS_HEAD.search_in(&unit.text, chars_back(&unit.text, open, 256), open)?.get(1)
}

fn is_empty_brace(text: &str, at: usize) -> bool {
    let inside = text[at..].trim_start().strip_prefix('{');
    inside.is_some_and(|inside| inside.trim_start().starts_with('}'))
}

struct Operands(SpanIndex);

impl Operands {
    fn of(unit: &Unit) -> Operands {
        Operands(span_index(merge_spans(unevaluated_spans(&unit.text))))
    }
}

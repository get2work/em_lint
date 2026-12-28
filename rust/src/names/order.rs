use std::collections::BTreeSet;

use super::roles::declares;
use super::text::shown;
use crate::base::opinion::is_declared_later;
use crate::base::{
    has_entry_point, identifiers, split_space, trim_space_start, uses, word_sites, Declared, Finding, HashMap, HashSet,
    Match, State, Unit, CONST_DEFINITION, CONST_HEAD, DECL, EXTERN_CONST_DECL, KEYWORDS, MORE_DECL, TEMPLATE_HEAD,
};
use crate::decl::split_declarators;
use crate::flow::{first_word, matching_bracket, paren_end, skip_space, word_index};

fn template_params(head: &str) -> HashSet<&str> {
    let mut names = HashSet::default();
    let Some(m) = TEMPLATE_HEAD.match_(head) else { return names };
    for part in m.get(1).unwrap_or("").split(',') {
        names.extend(identifiers(part, 0, part.len()).last().map(|word| word.text));
    }
    let rest = &head[m.end()..];
    let Some(open) = rest.find('(') else { return names };
    let types = names.clone();
    let args = &rest[open + 1..];
    for part in args[..paren_end(args, 0)].split(',') {
        let mut words: Vec<_> = identifiers(part, 0, part.len()).map(|word| word.text).collect();
        let last = words.pop();
        if words.iter().any(|word| types.contains(word)) {
            names.extend(last);
        }
    }
    names
}

/// The compiler reads its body like that of a plain function: what is declared further down is visible.
fn is_full_specialization(head: &str) -> bool {
    let open = head["template".len()..].trim_start();
    open.strip_prefix('<').is_some_and(|rest| rest.trim_start().starts_with('>'))
}

fn declared_inside(text: &str) -> HashSet<&str> {
    let mut names = HashSet::default();
    for line in text.split('\n').skip(1) {
        if !matches!(first_word(line.trim_start()), "return" | "throw" | "else" | "delete" | "new" | "case" | "goto") {
            names.extend(DECL.match_(line).and_then(|m| m.get(1)));
        }
        if line.contains('=') {
            names.extend(MORE_DECL.find_iter(line).filter_map(|m| m.get(1)));
        }
    }
    names
}

fn dependent_call(text: &str, name: &str, dependent: &HashSet<&str>) -> bool {
    word_sites(text, |word| word == name, 0).any(|word| {
        let start = skip_space(text, word.end(), text.len());
        // `template<int64 N> constexpr int64 a = f<N>();` reads `f` at once, the body of a function does not.
        let has_list = text[start..].starts_with('<') && text[..word.start].contains('{');
        let end = if has_list { matching_bracket(text, start, b'<', b'>', text.len()) + 1 } else { start };
        let open = skip_space(text, end.min(text.len()), text.len());
        text[open..].starts_with('(')
            && identifiers(text, start, paren_end(text, open + 1)).any(|word| dependent.contains(word.text))
    })
}

fn is_opened_before(unit: &Unit, name: &str, before: usize) -> bool {
    let is_opening = |at: usize| unit.text[..at].trim_end().ends_with("using");
    word_index(&unit.text).sites("namespace").any(|at| at < before && is_opening(at))
        && word_index(&unit.text).sites(name).any(|at| at < before && declares(unit, at, name.len()))
}

struct Reads<'u> {
    unit: &'u Unit,
    #[cfg(all(feature = "model", feature = "decl"))]
    early: super::later::EarlyNames<'u>,
}

impl<'u> Reads<'u> {
    #[cfg(all(feature = "model", feature = "decl"))]
    fn new(unit: &'u Unit, state: &'u State) -> Reads<'u> {
        Reads { unit, early: super::later::EarlyNames::new(unit, state) }
    }

    #[cfg(not(all(feature = "model", feature = "decl")))]
    fn new(unit: &'u Unit, _: &'u State) -> Reads<'u> {
        Reads { unit }
    }

    fn first(&self, name: &str, start: usize, end: usize) -> Option<usize> {
        let mut sites = word_index(&self.unit.text).sites(name).filter(|&at| start <= at && at < end);
        #[cfg(all(feature = "model", feature = "decl"))]
        return sites.find(|&at| self.early.reads(name, start, at));
        #[cfg(not(all(feature = "model", feature = "decl")))]
        sites.next()
    }
}

#[derive(PartialEq, Eq, Hash)]
struct ConstKey<'u> {
    file: u32,
    name: &'u str,
    kind: String,
    arrays: String,
}

struct ConstDeclarations<'u> {
    externs: HashMap<ConstKey<'u>, Vec<usize>>,
    definitions: HashMap<ConstKey<'u>, Vec<usize>>,
}

impl<'u> ConstDeclarations<'u> {
    fn new(unit: &'u Unit) -> ConstDeclarations<'u> {
        let mut out = ConstDeclarations { externs: HashMap::default(), definitions: HashMap::default() };
        for (offset, text) in unit.statements() {
            let head = trim_space_start(text);
            let (target, m) = if let Some(m) = EXTERN_CONST_DECL.fullmatch(head) {
                (&mut out.externs, m)
            } else if let Some(m) = CONST_DEFINITION.match_(head) {
                (&mut out.definitions, m)
            } else {
                continue;
            };
            let file = unit.file_id(unit.line_of(offset + text.len() - head.len()));
            target.entry(const_key(file, &m)).or_default().push(offset);
        }
        out
    }

    fn makes_visible(&self, file: u32, name: &str, before: usize, after: usize) -> bool {
        self.externs.iter().any(|(key, places)| {
            key.file == file
                && key.name == name
                && places.iter().any(|&at| at < before)
                && self.definitions.get(key).is_some_and(|places| places.iter().any(|&at| at >= after))
        })
    }
}

fn const_key<'u>(file: u32, m: &Match<'u>) -> ConstKey<'u> {
    ConstKey {
        file,
        name: m.get(2).unwrap_or(""),
        kind: split_space(&m[1]).collect(),
        arrays: split_space(&m[3]).collect(),
    }
}

pub fn rule_order(unit: &Unit, state: &State) -> Vec<Finding> {
    let (mut out, mut consts) = (Vec::new(), None);
    let reads = Reads::new(unit, state);
    for (offset, text) in unit.statements() {
        let head = trim_space_start(text);
        if !head.starts_with("template") {
            continue;
        }
        let end = offset + text.len();
        let start = unit.line_of(offset);
        let file = unit.at(start).0;
        let names: BTreeSet<&str> = identifiers(text, 0, text.len())
            .map(|word| word.text)
            .filter(|name| state.file_scope.contains_key(*name) && !KEYWORDS.contains(name))
            .collect();
        if names.is_empty() || is_full_specialization(head) {
            continue;
        }
        let (dependent, inside) = (template_params(head), declared_inside(text));
        for name in names {
            let declared_here = || {
                let mut sites = word_sites(text, |word| word == name, 0);
                sites.any(|word| declares(unit, offset + word.start, name.len()))
            };
            if dependent.contains(name) || inside.contains(name) || declared_here() {
                continue;
            }
            let here = |d: &&Declared| d.file == *file;
            let mut declared = state.file_scope.get(name).into_iter().flatten().filter(here);
            let Some(first) = declared.next() else { continue };
            if first.offset < end || declared.any(|d| d.offset < end) || dependent_call(text, name, &dependent) {
                continue;
            }
            let consts = consts.get_or_insert_with(|| ConstDeclarations::new(unit));
            if consts.makes_visible(unit.file_id(start), name, offset, end) {
                continue;
            }
            if is_opened_before(unit, name, offset) {
                continue;
            }
            let Some(used) = reads.first(name, offset, end) else { continue };
            if !is_declared_later(unit, used) {
                continue;
            }
            let name = shown(unit, name);
            let message = format!(
                "`{name}` is not declared and does not depend on a template parameter - a name used in a template must \
                 be visible where the template is defined (declared at {file}:{}, below this template)",
                first.line
            );
            let (used_in, line) = unit.at(unit.line_of(used));
            out.push(Finding::new("order", used_in, line, message).with_advisory(!has_entry_point(unit)));
        }
    }
    out
}

pub fn rule_const_order(unit: &Unit, _state: &State) -> Vec<Finding> {
    let (mut out, mut consts) = (Vec::new(), Vec::new());
    let mut order: HashMap<&str, usize> = HashMap::default();
    for (offset, text) in unit.statements() {
        let head = trim_space_start(text);
        if CONST_HEAD.match_(head).is_none() || !head.split_once('=').is_some_and(|(before, _)| !before.contains('(')) {
            continue;
        }
        for (name, init) in split_declarators(head) {
            if !KEYWORDS.contains(name) {
                order.entry(name).or_insert(offset);
                consts.push((name, offset, init));
            }
        }
    }
    for (name, offset, init) in consts {
        let (file, line) = unit.at(unit.line_of(offset));
        for (used, _, _) in uses(init) {
            if KEYWORDS.contains(used) || used == name {
                continue;
            }
            let Some(&other) = order.get(used).filter(|&&other| other > offset) else { continue };
            let (other_file, other_line) = unit.at(unit.line_of(other));
            let (name, used) = (shown(unit, name), shown(unit, used));
            let message = format!(
                "`{name}` is initialized from `{used}`, which is defined later in flatten order \
                 ({other_file}:{other_line}) - file-scope consts initialize in include order, so `{used}` is still \
                 empty here"
            );
            out.push(Finding::new("const-order", file, line, message));
        }
    }
    out
}

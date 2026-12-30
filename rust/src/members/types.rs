use std::cell::RefCell;
use std::sync::Mutex;

use super::patterns::{ANY_TYPEDEF, ANY_TYPE_DECL};
use crate::api::is_api_type;
use crate::base::opinion::names_an_object;
use crate::base::{
    byte_at, has_entry_point, in_span, innermost, scopes_of, statement_start, trim, trim_space_start, type_heads,
    word_end, word_sites, BraceScope, BracketPairs, Finding, HashMap, HashSet, ScopeKind, State, Text, TextIndex, Unit,
    CLASS_HEAD, DELEGATE_DECL, NUMERIC, NUM_INIT, RET_NUM, RET_STR, STR_INIT, TEMPLATE_HEAD, TYPE_DECL, USING_DECL,
};
use crate::deep_expr::dexpr_zero_match;
use crate::flow::{nested_bodies, skip_space, tables, word_index};
use crate::names::{any_enum_names, declares, last_word, name_role, Role};

#[derive(Default)]
struct Given {
    names: HashSet<String>,
    are_all: bool,
}

#[derive(Default)]
struct GivenByClass(Mutex<HashMap<usize, Given>>);

impl TextIndex for GivenByClass {
    fn build(_: &Text) -> Self {
        GivenByClass::default()
    }
}

/// The compiler never looks at `std::string s = 2;` if every constructor of the class gives `s` another value.
pub fn is_always_given(text: &Text, at: usize, name: &str) -> bool {
    let scopes = scopes_of(text);
    let Some(k) = innermost(scopes, at).filter(|&k| scopes[k].kind == ScopeKind::Type) else { return false };
    let mut known = text.index::<GivenByClass>().0.lock().expect("no panic");
    let given = known.entry(k).or_insert_with(|| given_by_all(text, scopes, k));
    given.are_all || given.names.contains(name)
}

fn given_by_all(text: &Text, scopes: &[BraceScope], k: usize) -> Given {
    let class = &scopes[k];
    let nothing = Given::default();
    let head = statement_start(text, class.open);
    let Some(owner) = CLASS_HEAD.search_in(text, head, class.open).and_then(|m| m.get(1)) else { return nothing };
    let pairs = text.index::<BracketPairs>();
    let (mut from, mut names) = (class.open, None::<HashSet<String>>);
    let mut found = false;
    let result = |names: Option<HashSet<String>>, found: bool| Given {
        are_all: found && names.is_none(),
        names: names.unwrap_or_default(),
    };
    while let Some(word) = word_sites(&text[..class.close], |word| word == owner, from).next() {
        from = word.start + owner.len();
        let open = skip_space(text, from, class.close);
        if byte_at(text, open) != b'(' || innermost(scopes, word.start) != Some(k) || text[..word.start].ends_with('~')
        {
            continue;
        }
        let Some(close) = pairs.get(open) else { return result(names, true) };
        found = true;
        let Some((given, end)) = given_from(text, pairs, close + 1) else { return result(names, true) };
        from = end;
        let given = match given {
            Initializers::All => continue,
            Initializers::None => return nothing,
            Initializers::Of(given) if given.contains(owner) => continue,
            Initializers::Of(given) => given,
        };
        names = Some(match names {
            Some(names) => names.into_iter().filter(|name| given.contains(name.as_str())).collect(),
            None => given.into_iter().map(String::from).collect(),
        });
    }
    result(names, found)
}

enum Initializers<'t> {
    All,
    None,
    Of(HashSet<&'t str>),
}

fn given_from<'t>(text: &'t str, pairs: &BracketPairs, at: usize) -> Option<(Initializers<'t>, usize)> {
    let mut at = skip_space(text, at, text.len());
    match byte_at(text, at) {
        b'{' => return Some((Initializers::None, at)),
        b'=' if text[at + 1..].trim_start().starts_with("default") => return Some((Initializers::None, at)),
        b'=' => return Some((Initializers::All, at)),
        b':' => {}
        _ => return None,
    }
    let mut given = HashSet::default();
    loop {
        at = skip_space(text, at + 1, text.len());
        let end = word_end(text, at);
        given.insert(&text[at..end]);
        at = skip_space(text, pairs.get(skip_space(text, end, text.len()))? + 1, text.len());
        if byte_at(text, at) != b',' {
            return Some((Initializers::Of(given), at));
        }
    }
}

fn is_in_raw_text(unit: &Unit, line: usize) -> bool {
    let written = unit.src(line);
    let at = unit.starts[line] + written.len() - written.trim_start().len();
    unit.text.as_bytes().get(at) != unit.source_text.as_bytes().get(at)
}

fn has_own_suffix(value: &str) -> bool {
    !value.starts_with('"') && value.contains('_')
}

pub fn rule_type_literal(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut out = Vec::new();
    let mut report = |line: usize, got: &str, want: &str, why: String| {
        let (file, at) = unit.at(line);
        let message = format!("no viable conversion from `{got}` to `{want}` - {why}");
        out.push(Finding::new("type-literal", file, at, message));
    };
    for i in 0..unit.line_count() {
        let line = unit.src(i);
        if !line.contains('=') {
            continue;
        }
        let Some(init) = STR_INIT.match_(line).or_else(|| NUM_INIT.match_(line)) else { continue };
        let (want, name, value) = (&init[1], &init[2], &init[3]);
        if dexpr_zero_match(value) || want == "bool" || has_own_suffix(value) || is_in_raw_text(unit, i) {
            continue;
        }
        let is_array = init.span(2).is_some_and(|(_, end)| line[end..].trim_start().starts_with('['));
        if is_array && matches!(want, "uint8" | "int8") {
            continue;
        }
        let at = unit.starts[i] + init.span(2).map_or(0, |(at, _)| at);
        if is_always_given(&unit.text, at, name) {
            continue;
        }
        let got = if value.starts_with('"') { "std::string" } else { "int64" };
        let shown = value.char_indices().nth(24).map_or(value, |(end, _)| &value[..end]);
        report(i, got, want, format!("`{name}` is declared `{want}` and initialized from {shown}"));
    }
    for body in &tables(unit, state).bodies {
        let want = body.ret.trim_end_matches('&');
        let numeric = NUMERIC.contains(want) && want != "bool";
        if !numeric && want != "std::string" {
            continue;
        }
        let mut nested = None;
        for i in unit.line_of(body.start)..=unit.line_of(body.end) {
            let line = unit.src(i);
            let returned = if numeric { RET_STR.match_(line) } else { RET_NUM.match_(line) };
            let Some((a, b)) = returned.and_then(|m| m.span(1)) else { continue };
            if dexpr_zero_match(&line[a..b]) || has_own_suffix(&line[a..b]) || is_in_raw_text(unit, i) {
                continue;
            }
            let at = unit.starts[i] + a;
            let nested = nested.get_or_insert_with(|| nested_bodies(&unit.text, body.start, body.end));
            if in_span(nested, at) {
                continue;
            }
            let got = if numeric { "std::string" } else { "int64" };
            report(i, got, want, format!("`{}()` returns `{want}`", body.name));
        }
    }
    out
}

fn first_declarations(unit: &Unit) -> HashMap<&str, usize> {
    let mut out = HashMap::default();
    for m in ANY_TYPE_DECL.find_iter(&unit.text) {
        if let Some(name) = m.get(1).or_else(|| m.get(2)) {
            out.entry(name).or_insert_with(|| unit.line_of(m.start()));
        }
    }
    for m in ANY_TYPEDEF.find_iter(&unit.text) {
        if let Some(name) = m.get(2) {
            let line = unit.line_of(m.start());
            out.entry(name).and_modify(|first| *first = line.min(*first)).or_insert(line);
        }
    }
    out
}

fn types_of_namespaces(unit: &Unit) -> HashMap<&str, usize> {
    let mut out = HashMap::default();
    let scopes = scopes_of(&unit.text);
    for head in type_heads(&unit.text) {
        let mut around = innermost(scopes, head.at);
        let is_in_space = around.is_some();
        while let Some(k) = around.filter(|&k| scopes[k].kind == ScopeKind::Namespace) {
            around = scopes[k].parent;
        }
        if is_in_space && around.is_none() {
            out.entry(&unit.text[head.name.0..head.name.1]).or_insert_with(|| unit.line_of(head.at));
        }
    }
    out
}

fn templates_of_the_file(unit: &Unit) -> HashMap<&str, usize> {
    let mut out = HashMap::default();
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        let Some(list) = TEMPLATE_HEAD.match_(head) else { continue };
        let rest = trim_space_start(&head[list.end()..]);
        if let Some(name) = TYPE_DECL.match_(rest).and_then(|m| m.get(1)) {
            out.entry(name).or_insert_with(|| unit.line_of(offset + statement.len() - rest.len()));
        }
    }
    out
}

/// `tag_t<int32> t;` above `template<typename T> struct tag_t { };`. The compiler accepts such a base class.
fn uses_a_later_template(unit: &Unit, at: usize, name: &str) -> bool {
    let text = unit.text.as_str();
    let start = text[..at].rfind([';', '{', '}']).map_or(0, |k| k + 1);
    let head = text[start..at].trim_start();
    let in_bases = ["struct", "class", "template"].iter().any(|word| head.starts_with(word));
    !in_bases && !text[..at].trim_end().ends_with("::") && text[at + name.len()..].trim_start().starts_with('<')
}

fn names_a_later_type(text: &str, at: usize, name: &str) -> bool {
    let (before, after) = (text[..at].trim_end(), text[at + name.len()..].trim_start());
    if let Some(alias) = before.strip_suffix('=') {
        let statement = alias.rfind([';', '{', '}']).map_or(0, |k| k + 1);
        return after.starts_with(';') && trim(statement, &alias[statement..]).1.trim_start().starts_with("using ");
    }
    let end = word_end(after, 0);
    (before.is_empty() || before.ends_with([';', '{', '}', '(', ',']))
        && after.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        && after[end..].trim_start().starts_with([';', '=', ',', ')', '('])
}

fn declares_a_type(text: &Text, at: usize, name: &str) -> bool {
    let mut before = text[..at].trim_end();
    while let Some(path) = before.strip_suffix("::") {
        let path = path.trim_end();
        let path = path.strip_suffix('>').and_then(|_| path.rfind('<')).map_or(path, |open| path[..open].trim_end());
        before = path[..path.len() - last_word(path).len()].trim_end();
    }
    let after = text[at + name.len()..].trim_start();
    match last_word(before) {
        "struct" | "class" | "union" | "interface" | "enum" => after.starts_with(['{', ':', '<', ',', '>', '=']),
        "using" => after.starts_with('='),
        "typename" => after.starts_with([',', '>', '=']),
        _ => {
            let start = statement_start(text, at);
            after.starts_with([';', ',']) && text[start..at].trim_start().starts_with("typedef ")
        }
    }
}

pub(super) fn is_declared_twice(unit: &Unit, kind: &str) -> bool {
    let kind = kind.split('<').next().unwrap_or(kind).trim_end();
    let name = &kind[kind.rfind(':').map_or(0, |k| k + 1)..];
    unit.per_name::<DeclaredTwice, _>(name, || {
        word_index(&unit.text).sites(name).filter(|&at| declares_a_type(&unit.text, at, name)).nth(1).is_some()
    })
}

struct DeclaredTwice;
struct TemplateParameter;

fn is_template_parameter(unit: &Unit, name: &str) -> bool {
    let text = unit.text.as_str();
    unit.per_name::<TemplateParameter, _>(name, || {
        word_index(&unit.text).sites(name).any(|at| {
            let before = text[..at].trim_end().trim_end_matches('.').trim_end();
            matches!(last_word(before), "typename" | "class")
                && text[at + name.len()..].trim_start().starts_with([',', '>', '='])
        })
    })
}

/// Whether the word is also a parameter, field, function, enumerator or label of the file, which hides the type.
fn is_other_name(unit: &Unit, name: &str) -> bool {
    let text = unit.text.as_str();
    any_enum_names(text).any(|one| one == name)
        || word_index(&unit.text).sites(name).any(|at| {
            const BEFORE_A_TYPE: [&str; 10] =
                ["struct", "class", "union", "interface", "enum", "using", "delegate", "const", "static", "constexpr"];
            let (before, after) = (last_word(text[..at].trim_end()), text[at + name.len()..].trim_start());
            let ends_a_name = after.starts_with([';', '=', ',', ')', '(', '{', '[', ']', ':'])
                || after.starts_with('>') && !before.is_empty();
            !BEFORE_A_TYPE.contains(&before)
                && ends_a_name
                && (declares(unit, at, name.len()) || name_role(unit, at, name.len()) == Role::Label)
        })
}

fn references_later_type(unit: &Unit, state: &State, site: usize, name: &str, line: usize) -> bool {
    struct Elaborated;
    let first = || {
        word_index(&unit.text).sites(name).find(|&at| {
            matches!(last_word(unit.text[..at].trim_end()), "struct" | "class" | "union" | "enum" | "interface")
        })
    };
    unit.text[site + name.len()..].trim_start().starts_with('&')
        && !crate::api::is_global_name(name)
        && !state.allowed.contains(name)
        && state.bundle_errors.is_empty()
        && crate::names::is_whole_program(unit)
        && crate::base::opinion::Opinion::of(unit)
            .and_then(|known| known.later_reference(site))
            .is_some_and(|at| unit.line_of(at) == line)
        && unit.per_name::<Elaborated, _>(name, first).is_none_or(|at| at > site)
}

#[cfg(all(feature = "model", feature = "decl"))]
fn opened_later(unit: &Unit) -> HashMap<usize, usize> {
    use crate::model::program::{DeclKind, Found, Program, ScopeKind};
    use crate::model::syntax::TypeNode;

    let Some(model) = crate::model::Analysis::wait(unit).ok().flatten() else { return HashMap::default() };
    model
        .ask(|typer| {
            let p = &typer.program;
            let file = p.scope_of(Program::FILE);
            let mut out = HashMap::default();
            if file.unsure || file.opened.is_empty() {
                return out;
            }
            for &node in &p.type_nodes {
                let TypeNode::Named { path, scope } = node else { continue };
                let &[part] = p.path(path) else { continue };
                if path.global
                    || part.args.is_some()
                    || p.scope_of(scope).kind != ScopeKind::Block
                    || p.find_path(path, scope, &typer.library) != Found::Nothing
                {
                    continue;
                }
                let Found::Decl(id) = p.find(&[part.name], false, Program::FILE, u32::MAX, &typer.library) else {
                    continue;
                };
                let ty = p.decl(id);
                if ty.kind == DeclKind::Class
                    && ty.templates.is_empty()
                    && ty.at > part.at
                    && file.opened.iter().any(|&(space, at)| space == ty.scope && at > ty.at)
                {
                    out.insert(part.at as usize, ty.at as usize);
                }
            }
            out
        })
        .unwrap_or_default()
}

#[cfg(all(feature = "model", feature = "decl"))]
fn signature_uses(unit: &Unit, state: &State) -> HashMap<usize, usize> {
    use crate::base::tokens::{Block, Facts, TokenIndex};
    use crate::model::words::{Op, Symbol};

    let mut out = HashMap::default();
    let (tokens, facts) = (TokenIndex::of(unit), Facts::of(unit));
    if !facts.is_complete() || !state.bundle_errors.is_empty() || state.api.is_empty() {
        return out;
    }
    let mut first = HashMap::default();
    let mut candidates = Vec::new();
    let mut opens = false;
    for i in 0..tokens.len() {
        opens |= tokens.is_word(i, Symbol::USING) && tokens.is_word(i + 1, Symbol::NAMESPACE);
        let Some(name) = tokens.name(i).filter(|&name| facts.is_type(name)) else { continue };
        let before = i.wrapping_sub(1);
        if tokens.is_any_word(before, &[Symbol::CLASS, Symbol::STRUCT, Symbol::UNION, Symbol::ENUM, Symbol::INTERFACE])
            && !matches!(tokens.op(i + 1), Some(Op::Greater | Op::Comma | Op::Assign))
            || tokens.is_word(before, Symbol::USING)
            || tokens.is_word(tokens.head(i), Symbol::DELEGATE) && tokens.is(i + 1, Op::OpenParen)
        {
            first.entry(name).or_insert(tokens.at(i));
        } else if !first.contains_key(&name) && matches!(tokens.context(i), Block::File | Block::Type | Block::Function)
        {
            candidates.push((name, i));
        }
    }
    let mut later = None;
    for (name, i) in candidates {
        let Some(&declared) = first.get(&name) else { continue };
        let (text, site) = (tokens.names.text(name), tokens.at(i));
        if facts.is_space(name)
            || facts.is_value(name)
            || state.macros.contains(text)
            || state.allowed.contains(text)
            || is_api_type(text)
            || crate::api::is_global_name(text)
        {
            continue;
        }
        let before = i.wrapping_sub(1);
        let context = tokens.context(i);
        let argument = matches!(tokens.op(before), Some(Op::Less | Op::Comma))
            && matches!(tokens.op(i + 1), Some(Op::Greater | Op::Comma));
        let caught = tokens.is_word(before, Symbol::CONST) && tokens.is_word(i.wrapping_sub(3), Symbol::CATCH);
        let opened = opens
            && context == Block::Function
            && (argument || caught)
            && !facts.in_template(site)
            && !facts.in_dead_code(site)
            && later.get_or_insert_with(|| opened_later(unit)).get(&site) == Some(&declared);
        let prototype = context == Block::File
            && tokens.is(before, Op::OpenParen)
            && tokens.head(before) == i.wrapping_sub(3)
            && !is_template_parameter(unit, text)
            && tokens.is_name(i.wrapping_sub(2))
            && tokens.is_word(i.wrapping_sub(3), Symbol::VOID)
            && tokens.is(i + 1, Op::Amp)
            && tokens.is_name(i + 2)
            && tokens.is(i + 3, Op::CloseParen)
            && tokens.is(i + 4, Op::Semicolon)
            && tokens.context(tokens.count_before(declared)) == Block::File;
        let size = tokens.is(before, Op::OpenParen)
            && tokens.is_word(i.wrapping_sub(2), Symbol::SIZEOF)
            && tokens.is(i + 1, Op::CloseParen);
        let default = matches!(context, Block::File | Block::Type)
            && (size || tokens.is(i + 1, Op::OpenBrace))
            && tokens.is(if size { i.wrapping_sub(3) } else { before }, Op::Assign)
            && tokens.parent(if size { i - 2 } else { i }).is_some_and(|open| {
                tokens.is(open, Op::OpenParen)
                    && tokens.is_name(open.wrapping_sub(1))
                    && tokens.partner(open).is_some_and(|close| tokens.block(close + 1) == Some(Block::Function))
            })
            && tokens.context(tokens.count_before(declared)) == Block::File
            && !facts.in_template(site)
            && !is_template_parameter(unit, text);
        let signature = context == Block::File
            && (tokens.is(i + 1, Op::Amp) || tokens.is(i + 1, Op::Less) || tokens.is_name(i + 1))
            && crate::base::opinion::Opinion::of(unit).and_then(|known| known.later_reference(site)) == Some(declared);
        if signature || opened || (prototype || default) && !is_other_name(unit, text) {
            out.insert(site, declared);
        }
    }
    out
}

pub fn rule_type_order(unit: &Unit, state: &State) -> Vec<Finding> {
    let mut types: HashMap<(u32, &str), usize> = HashMap::default();
    let mut first: HashMap<&str, usize> = HashMap::default();
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        let found = [&TYPE_DECL, &USING_DECL, &DELEGATE_DECL].iter().find_map(|pattern| pattern.match_(head));
        if let Some(name) = found.and_then(|m| m.get(1)).filter(|&name| name != "alignas") {
            let line = unit.line_of(offset + statement.len() - head.len());
            types.entry((unit.file_id(line), name)).or_insert(unit.at(line).1);
            first.entry(name).or_insert(line);
        }
    }
    let mut out = Vec::new();
    let (in_spaces, templates) = (types_of_namespaces(unit), templates_of_the_file(unit));
    #[cfg(all(feature = "model", feature = "decl"))]
    let signatures = signature_uses(unit, state);
    #[cfg(not(all(feature = "model", feature = "decl")))]
    let signatures = HashMap::<usize, usize>::default();
    if types.is_empty() && in_spaces.is_empty() && templates.is_empty() && signatures.is_empty() {
        return out;
    }
    let mut anywhere = None;
    #[cfg(all(feature = "model", feature = "decl"))]
    let makes_a_local = |at: usize| {
        use crate::base::tokens::{Block, Facts, TokenIndex};
        use crate::model::words::Op;

        let (tokens, facts) = (TokenIndex::of(unit), Facts::of(unit));
        let i = tokens.count_before(at);
        facts.is_complete()
            && facts.opened.is_empty()
            && tokens.context(i) == Block::Function
            && tokens.head(i) == i
            && tokens.is_name(i + 1)
            && tokens.is(i + 2, Op::OpenParen)
            && !facts.in_template(at)
            && !facts.in_dead_code(at)
            && !facts.in_generic_lambda(at)
    };
    #[cfg(not(all(feature = "model", feature = "decl")))]
    let makes_a_local = |_: usize| false;
    let others: RefCell<HashMap<&str, bool>> = RefCell::default();
    let is_other = |name| {
        let known = others.borrow().get(name).copied();
        known.unwrap_or_else(|| {
            let answer = is_other_name(unit, name);
            others.borrow_mut().insert(name, answer);
            answer
        })
    };
    #[cfg(all(feature = "model", feature = "decl"))]
    let reads_type = |at: usize| crate::names::reads_type_early(unit, at);
    #[cfg(not(all(feature = "model", feature = "decl")))]
    let reads_type = |_: usize| true;
    for i in 0..unit.line_count() {
        let ((file, at), id) = (unit.at(i), unit.file_id(i));
        for (name, column, _) in unit.line_uses(i) {
            let below = |line: usize| {
                line > i
                    && !NUMERIC.contains(name)
                    && !is_api_type(name)
                    && !is_template_parameter(unit, name)
                    && (names_a_later_type(&unit.text, unit.starts[i] + column, name)
                        || references_later_type(unit, state, unit.starts[i] + column, name, line))
            };
            let site = unit.starts[i] + column;
            let same_line =
                first.get(name) == Some(&i) && !is_api_type(name) && references_later_type(unit, state, site, name, i);
            let signature = signatures.get(&site);
            let declared = match (signature, types.get(&(id, name))) {
                (Some(&later), _) => unit.at(unit.line_of(later)),
                _ if same_line && !is_template_parameter(unit, name) => (file, at),
                (_, Some(&declared)) if at < declared => {
                    let before = unit.text[..site].trim_end();
                    let is_member = before.ends_with('.') || before.ends_with("->");
                    if is_member
                        || is_template_parameter(unit, name)
                        || is_other(name) && !names_a_later_type(&unit.text, site, name)
                    {
                        continue;
                    }
                    (file, declared)
                }
                (_, Some(_)) => continue,
                (_, None) => {
                    let known = first.get(name).or_else(|| in_spaces.get(name)).filter(|&&line| below(line));
                    let is_later = |line: &&usize| {
                        **line > i
                            && !NUMERIC.contains(name)
                            && !is_api_type(name)
                            && (uses_a_later_template(unit, site, name)
                                || makes_a_local(site) && !is_other(name) && !is_template_parameter(unit, name))
                    };
                    match known.or_else(|| templates.get(name).filter(is_later)) {
                        Some(&line) => (unit.at(line).0, unit.at(line).1),
                        None => continue,
                    }
                }
            };
            let (home, declared) = declared;
            let anywhere = anywhere.get_or_insert_with(|| first_declarations(unit));
            if signature.is_none() && anywhere.get(name).is_some_and(|&line| line < i || line == i && !same_line)
                || NUMERIC.contains(name)
                || names_an_object(unit, unit.starts[i] + column)
                || !reads_type(unit.starts[i] + column)
            {
                continue;
            }
            let message = format!(
                "`{name}` is used before its declaration - a type is visible only below where it is declared, so declare \
                 it above this use (declared at {home}:{declared})"
            );
            let finding = Finding::new("type-order", file, at, message).with_advisory(!has_entry_point(unit));
            out.push(if signature.is_some() { finding.with_offsets(vec![site]) } else { finding });
        }
    }
    out
}

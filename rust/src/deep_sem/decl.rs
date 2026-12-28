use std::borrow::Cow;
use std::rc::Rc;

use crate::base::{char_count, is_digit, is_space, split_space, trim_space, trim_space_end, trim_space_start};
use crate::calls::{calls_using_alias, is_calls_numeric};
use crate::deep_expr::{deep_split, dexpr_int_match, dexpr_tokens, dexpr_zero_match, is_integer};
use crate::flow::matching_bracket;

use super::scan::{
    after_paren, before_equals, before_initializer, declared_name, decltype_open, find_name, has_word, is_name,
    last_name, name_at, operator_at, replace_words, template_open, word_end,
};
use super::types::{Aliases, DFunction, DValue, Fields, Known, Ty};

pub(super) fn longer(text: &str, limit: usize) -> bool {
    text.len() > limit && char_count(text) > limit
}

pub(super) fn is_numeric(kind: &str) -> bool {
    is_calls_numeric(kind)
}

const TYPE_LIMIT: usize = 512;

pub(super) fn ds_type(raw: &str, aliases: &dyn Aliases, known: Known) -> Ty {
    nested_type(raw, aliases, known, 0)
}

fn nested_type(raw: &str, aliases: &dyn Aliases, known: Known, depth: usize) -> Ty {
    if raw.is_empty() || depth > 8 || longer(raw, TYPE_LIMIT) {
        return Ty::EMPTY;
    }
    let text = spaced(raw);
    let Some(parts) = TypeParts::parse(&text) else {
        return Ty::EMPTY;
    };
    let name = if let Some(inner) = parts.inner {
        let count = match parts.name {
            "std::pair" | "std::map" | "std::unordered_map" => 2,
            "std::vector" | "std::list" | "std::deque" | "std::set" | "std::unordered_set" | "std::optional"
            | "std::stack" | "std::queue" => 1,
            _ => return Ty::EMPTY,
        };
        let Some(items) = deep_split(inner).filter(|items| items.len() == count) else {
            return Ty::EMPTY;
        };
        let mut full = String::with_capacity(text.len() + 8);
        full.push_str(parts.name);
        for (i, item) in items.iter().enumerate() {
            let kind = nested_type(item, aliases, known, depth + 1);
            if kind.is_empty() {
                return Ty::EMPTY;
            }
            full.push(if i == 0 { '<' } else { ',' });
            full.push_str(&kind);
        }
        full.push('>');
        Ty::from(full)
    } else {
        match aliases.alias(parts.name) {
            Some(target) => target,
            None if parts.name == "auto" || known(parts.name) => Ty::from(parts.name),
            None => Ty::EMPTY,
        }
    };
    if name.is_empty() {
        return name;
    }
    if name.ends_with('&') {
        if !parts.stars.is_empty() {
            return Ty::EMPTY;
        }
        if parts.reference == "&" || parts.reference == "&&" && !name.ends_with("&&") {
            return Ty::from(format!("{}&", name.trim_end_matches('&')));
        }
        return name;
    }
    if parts.konst && name.ends_with('*') {
        return Ty::EMPTY; // top-level const on a pointer alias is not pointee const
    }
    let prefix = if parts.konst && !name.starts_with("const ") { "const " } else { "" };
    if prefix.len() + char_count(&name) + parts.stars.len() + parts.reference.len() > TYPE_LIMIT {
        return Ty::EMPTY;
    }
    if prefix.is_empty() && parts.stars.is_empty() && parts.reference.is_empty() {
        return name;
    }
    Ty::from([prefix, &name, parts.stars, parts.reference].concat())
}

fn spaced(raw: &str) -> Cow<'_, str> {
    if !raw.contains(is_space) {
        return Cow::Borrowed(raw);
    }
    let punctuation = |c: char| matches!(c, '<' | '>' | ',' | '*' | '&');
    let colons = |text: &str, rest: &str| text.len() - rest.len();
    let (mut out, mut glued) = (String::with_capacity(raw.len()), true);
    for word in split_space(raw) {
        if !glued && !word.starts_with(punctuation) && colons(word, word.trim_start_matches(':')) < 2 {
            out.push(' ');
        }
        out.push_str(word);
        let run = colons(word, word.trim_end_matches(':'));
        glued = word.ends_with(punctuation) || run > 0 && run % 2 == 0;
    }
    Cow::Owned(out)
}

struct TypeParts<'t> {
    konst: bool,
    name: &'t str,
    inner: Option<&'t str>,
    stars: &'t str,
    reference: &'t str,
}

impl<'t> TypeParts<'t> {
    fn parse(text: &'t str) -> Option<TypeParts<'t>> {
        let (mut konst, mut rest) = match text.strip_prefix("const ") {
            Some(rest) => (true, rest),
            None => (false, text),
        };
        let start = if rest.starts_with("std::") { 5 } else { 0 };
        let end = word_end(rest, start, rest.len());
        if end == start {
            return None;
        }
        let name = &rest[..end];
        rest = &rest[end..];
        let mut inner = None;
        if let Some(open) = rest.strip_prefix('<') {
            let close = open.rfind('>')?;
            inner = Some(&open[..close]);
            rest = &open[close + 1..];
        }
        if let Some(after) = rest.strip_prefix(" const") {
            konst = true;
            rest = after;
        }
        let reference = rest.trim_start_matches('*');
        let stars = &rest[..rest.len() - reference.len()];
        matches!(reference, "" | "&" | "&&").then_some(TypeParts { konst, name, inner, stars, reference })
    }
}

pub(super) fn ds_value(kind: &Ty, named: bool) -> DValue {
    let bare = kind.trim_end_matches('&');
    let reference = match kind.len() - bare.len() {
        0 => "",
        1 => "&",
        _ => "&&",
    };
    if kind.is_empty() {
        return DValue::unknown();
    }
    let lvalue = named || reference == "&";
    let object = bare.strip_prefix("const ").filter(|_| !bare.ends_with('*'));
    let konst = object.is_some_and(|object| lvalue || !is_numeric(object));
    let object = object.unwrap_or(bare);
    let object = if object.len() == kind.len() { kind.clone() } else { Ty::from(object) };
    DValue { decl_ref: Some(if named { reference } else { "" }), ..DValue::new(object, lvalue, konst) }
}

pub(super) fn ds_bad_return(dest: &str, src: &str, expr: &str, is_function: &dyn Fn(&str) -> bool) -> bool {
    if is_numeric(dest) && dest != "bool" {
        return src.ends_with('*') || matches!(src, "std::string" | "std::wstring" | "std::string_view");
    }
    if !dest.ends_with('*') || !is_integer(src) {
        return false;
    }
    let Some(all) = dexpr_tokens(expr) else {
        return false;
    };
    let token = |i: usize| all.tokens.get(i).copied().unwrap_or("");
    let (mut start, mut end) = (0, all.tokens.len().saturating_sub(2));
    while start < end {
        if token(start) == "(" && all.end_of(start) == Some(end - 1) {
            start += 1;
            end -= 1;
        } else if matches!(token(start), "+" | "-") {
            start += 1;
        } else {
            break;
        }
    }
    if start + 1 == end {
        let number = token(start).to_lowercase().replace('\'', "");
        return dexpr_int_match(&number) && !dexpr_zero_match(&number);
    }
    if !is_function(token(start)) {
        return false;
    }
    let mut opening = start + 1;
    if token(opening) == "<" {
        opening = (opening + 1..end).find(|&i| token(i) == "(").unwrap_or(end);
    }
    token(opening) == "(" && all.end_of(opening).is_some_and(|close| close + 1 == end)
}

pub(super) fn ds_decl(text: &str, aliases: &dyn Aliases, known: Known, unnamed: bool) -> (Ty, Ty) {
    let text = replace_words(text, &["extern", "inline", "static", "consteval", "constinit"], "");
    let text = trim_space(&text);
    if unnamed {
        let kind = ds_type(text, aliases, known);
        if !kind.is_empty() {
            return (kind, Ty::EMPTY);
        }
    }
    match last_name(text) {
        Some((start, end)) if start > 0 && !trim_space_end(&text[..start]).ends_with("::") => {
            (ds_type(&text[..start], aliases, known), Ty::from(&text[start..end]))
        }
        _ => (Ty::EMPTY, Ty::EMPTY),
    }
}

pub(super) fn ds_opaque_name(text: &str) -> Option<Ty> {
    let mut text = Cow::Borrowed(text);
    while let Some(open) = text.strip_prefix("alignas").and_then(|_| text.find('(')) {
        text = Cow::Owned(trim_space_start(after_paren(&text, open)).to_string());
    }
    if let Some(open) = decltype_open(&text) {
        text = Cow::Owned(format!("decltype {}", after_paren(&text, open)));
    }
    let head = replace_words(
        before_initializer(&text),
        &["static", "extern", "constexpr", "const", "volatile", "typename"],
        " ",
    );
    declared_name(trim_space(&head)).map(Ty::from)
}

pub(super) fn ds_alias(text: &str, aliases: &dyn Aliases, known: Known) -> Option<Option<(Ty, Ty)>> {
    if let Some((name, target)) = calls_using_alias(text) {
        return Some(Some((Ty::from(name), ds_type(target, aliases, known))));
    }
    let (kind, name) = ds_decl(text.strip_prefix("typedef ")?, aliases, known, false);
    Some((!name.is_empty()).then_some((name, kind)))
}

pub(super) fn ds_fields(body: &str, aliases: &dyn Aliases, known: Known) -> Option<Fields> {
    if body.contains(['(', ')', '{', '}', '[', ']'])
        || ["operator", "friend", "property", "static", "mutable"].iter().any(|word| has_word(body, word))
    {
        return None;
    }
    let mut fields = Fields::default();
    for statement in body.split(';') {
        let statement = trim_space(without_access(statement));
        if statement.is_empty() {
            continue;
        }
        let parts = deep_split(statement)?;
        let (kind, name) = ds_decl(before_equals(parts.first()?), aliases, known, false);
        if name.is_empty() || kind.is_empty() || kind == "auto" {
            return None;
        }
        for part in &parts[1..] {
            let name = trim_space(before_equals(part));
            if kind.ends_with(['*', '&']) || !is_name(name) {
                return None;
            }
            fields.insert(Ty::from(name), kind.clone());
        }
        fields.insert(name, kind);
    }
    Some(fields)
}

fn without_access(statement: &str) -> &str {
    let text = trim_space_start(statement);
    let label = ["public", "protected", "private"].iter().find_map(|word| text.strip_prefix(word));
    label.and_then(|rest| trim_space_start(rest).strip_prefix(':')).unwrap_or(statement)
}

struct WithTemplates<'a> {
    aliases: &'a dyn Aliases,
    names: &'a [Ty],
}

impl Aliases for WithTemplates<'_> {
    fn alias(&self, name: &str) -> Option<Ty> {
        match self.names.iter().find(|own| own.as_str() == name) {
            Some(own) => Some(own.clone()),
            None => self.aliases.alias(name),
        }
    }
}

fn template_name(param: &str) -> Option<&str> {
    let rest = param.strip_prefix("class").or_else(|| param.strip_prefix("typename"))?;
    let name = trim_space_start(rest);
    (name.len() < rest.len() && is_name(name)).then_some(name)
}

pub(super) fn ds_signature(
    head: &str,
    args: &str,
    aliases: &dyn Aliases,
    known: Known,
    body: (usize, usize),
    offset: usize,
) -> Option<DFunction> {
    let (mut templates, mut defaults): (Vec<Ty>, Vec<Ty>) = (Vec::new(), Vec::new());
    let mut head = head;
    if let Some(open) = template_open(head) {
        let stop = matching_bracket(head, open, b'<', b'>', head.len());
        let items = deep_split(&head[open + 1..stop.max(open + 1)])?;
        if items.is_empty() || items.len() > 32 {
            return None;
        }
        for item in items {
            let param = before_equals(item);
            let name = template_name(trim_space(param))?;
            if templates.iter().any(|known| known.as_str() == name) {
                return None;
            }
            let mut default = Ty::EMPTY;
            if param.len() < item.len() {
                default = ds_type(&item[param.len() + 1..], &WithTemplates { aliases, names: &templates }, known);
                if default.is_empty() {
                    return None;
                }
            }
            templates.push(Ty::from(name));
            defaults.push(default);
        }
        head = trim_space_start(head.get(stop + 1..).unwrap_or(""));
    }
    let named = templates.len();
    let operator = operator_at(head).map(|(_, at)| at);
    let declared = replace_words(&head[..operator.unwrap_or(head.len())], &["constexpr"], "");
    let (result, mut name) = {
        let aliases = WithTemplates { aliases, names: &templates };
        ds_decl(&declared, &aliases, known, false)
    };
    if result.is_empty() || name.is_empty() {
        return None;
    }
    if let Some(at) = operator {
        name = Ty::from(format!("{name}{}", &head[at..at + 1]));
    }
    let mut parts = match trim_space(args) {
        "" | "void" => Vec::new(),
        _ => deep_split(args)?,
    };
    if parts.len() > 128 {
        return None;
    }
    let variadic = parts.last() == Some(&"...");
    if variadic {
        parts.pop();
    }
    let (mut params, mut names, mut minimum) = (Vec::with_capacity(parts.len()), Vec::with_capacity(parts.len()), 0);
    for item in parts {
        let whole = before_equals(item);
        let stripped = trim_space(whole);
        let out = stripped.strip_prefix("out").filter(|rest| rest.starts_with(is_space)).map(trim_space_start);
        let aliases = WithTemplates { aliases, names: &templates[..named] };
        let (mut kind, name) = ds_decl(out.unwrap_or(whole), &aliases, known, true);
        if kind.is_empty() || kind == "void" {
            return None;
        }
        if has_word(&kind, "auto") {
            let invented = Ty::from(format!("__auto_{}", params.len()));
            if templates.contains(&invented) {
                return None;
            }
            kind = Ty::from(replace_words(&kind, &["auto"], &invented).as_ref());
            templates.push(invented);
            defaults.push(Ty::EMPTY);
        }
        if whole.len() == item.len() {
            minimum = params.len() + 1;
        }
        if out.is_some() && !kind.ends_with('&') {
            kind = Ty::from(format!("{kind}&"));
        }
        names.push(name);
        params.push(kind);
    }
    Some(DFunction {
        name,
        params: params.into(),
        names: names.into(),
        result,
        minimum,
        variadic,
        templates: templates.into(),
        defaults: defaults.into(),
        body,
        offset,
    })
}

pub(super) type Identity = (Rc<[Ty]>, bool, usize);

pub(super) fn ds_identity(func: &DFunction) -> Identity {
    let types = func.params.iter().map(|param| {
        let shown = if param.ends_with(['*', '&']) { param } else { param.strip_prefix("const ").unwrap_or(param) };
        if func.templates.is_empty() {
            return if shown.len() == param.len() { param.clone() } else { Ty::from(shown) };
        }
        let (mut out, mut at) = (String::with_capacity(shown.len()), 0);
        while let Some((start, end)) = find_name(shown, at, shown.len()) {
            out.push_str(&shown[at..start]);
            match func.templates.iter().rposition(|name| name.as_str() == &shown[start..end]) {
                Some(place) => out.push_str(&format!("@{place}")),
                None => out.push_str(&shown[start..end]),
            }
            at = end;
        }
        out.push_str(&shown[at..]);
        Ty::from(out)
    });
    (types.collect(), func.variadic, func.templates.len())
}

pub(super) fn is_lower_name(text: &str) -> bool {
    text.starts_with(|c: char| c.is_ascii_lowercase()) && name_at(text, 0, text.len()) == Some(text.len())
}

pub(super) fn is_number(text: &str) -> bool {
    !text.is_empty() && text.chars().all(is_digit)
}

pub(super) fn word_among(text: &str, at: usize, end: usize, words: &[&str]) -> Option<usize> {
    let stop = name_at(text, at, end)?;
    words.contains(&&text[at..stop]).then_some(stop)
}

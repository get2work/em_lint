use super::facts::{globals, Globals};
use super::patterns::{INTRINSICS_CAST_ATOM, INTRINSICS_CONSTRUCT_HEAD, INTRINSICS_C_CAST_HEAD, INTRINSICS_MACRO};
use super::scopes::{directive_lines, Reader, Scopes};
use super::text::{calls_literal_float, calls_namespace_functions, is_name, split_args, strip_parens, Aliases};
use crate::base::opinion::mixes_floats;
use crate::base::{
    byte_at, char_before, closing_paren, in_span, is_word_char, span_index, trim_space, trim_space_end,
    trim_space_start, Finding, OrderedMap, Shared, SpanIndex, State, Unit, TYPE_BODY,
};
use crate::flow::{call_at, dead_code, matching_bracket, tables, Body};

const BUILTINS: [&str; 5] = ["int32", "int64", "uint64", "float32", "float64"];
const MESSAGE: &str = "no matching function template for call to `std::max` - template argument deduction failed for \
                       every candidate: `T` is deduced as both `float32` and `float64`. Name the type \
                       (`std::max<float32>(...)` or `std::max<float64>(...)`) or convert one argument.";

fn is_builtin(name: &str) -> bool {
    BUILTINS.contains(&name)
}

struct Call {
    at: usize,
    arguments: [(usize, usize); 2],
    line: usize,
}

pub(super) fn std_calls(text: &str) -> impl Iterator<Item = (usize, &str, usize)> {
    text.match_indices("std").filter_map(move |(at, word)| {
        let rest = trim_space_start(&text[at + word.len()..]).strip_prefix("::").map(trim_space_start)?;
        let name = rest.get(..3).filter(|name| matches!(*name, "min" | "max"))?;
        let after = trim_space_start(&rest[3..]);
        let word_before = char_before(text, at).is_some_and(is_word_char);
        (!word_before).then_some((at, name, text.len() - after.len()))
    })
}

fn lookup<'s>(name: &str, scopes: &'s Scopes, globals: &'s Globals) -> Option<&'s str> {
    if let Some(kind) = scopes.find(name) {
        return kind.as_deref();
    }
    let mut kinds = globals.get(name)?.iter().filter(|kind| is_builtin(kind));
    let first = kinds.next()?;
    kinds.next().is_none().then_some(first)
}

pub(super) fn explicit_type(value: &str) -> Option<&str> {
    let closes = |value: &str, open: usize| {
        value.as_bytes().get(open) == Some(&b'(')
            && matching_bracket(value, open, b'(', b')', value.len()) == value.len() - 1
    };
    if let Some(m) = INTRINSICS_CONSTRUCT_HEAD.match_(value) {
        return m.get(1).filter(|_| closes(value, m.end() - 1));
    }
    let m = INTRINSICS_C_CAST_HEAD.match_(value)?;
    let operand = trim_space(&value[m.end()..]);
    m.get(1).filter(|_| INTRINSICS_CAST_ATOM.fullmatch(operand).is_some() || closes(operand, 0))
}

fn argument_type<'s>(value: &'s str, scopes: &'s Scopes, globals: &'s Globals) -> Option<&'s str> {
    let value = strip_parens(value);
    if let Some(short) = calls_literal_float(value) {
        return Some(if short { "float32" } else { "float64" });
    }
    explicit_type(value).or_else(|| is_name(value).then(|| lookup(value, scopes, globals)).flatten())
}

pub(super) fn macro_max(source: &str) -> bool {
    INTRINSICS_MACRO.find_iter(source).any(|m| &m[1] == "max")
}

fn touches_max(unit: &Unit) -> bool {
    macro_max(&unit.source_text)
        || unit.statements().any(|(_, statement)| {
            let head = trim_space_start(statement);
            let declared = &head[..head.find('{').unwrap_or(head.len())];
            head.starts_with("namespace std") && calls_namespace_functions(head).contains("max")
                || std_calls(declared)
                    .find(|call| byte_at(declared, call.2) == b'(')
                    .is_some_and(|call| call.1 == "max")
        })
}

fn is_method(text: &str, body: &Body, types: &SpanIndex) -> bool {
    let opened = types.starts.partition_point(|&start| start < body.start);
    opened > 0 && body.start < types.ends[opened - 1] || trim_space_end(&text[..body.head]).ends_with("::")
}

pub fn check_intrinsics<'u>(unit: &'u Unit, state: &State) -> Vec<(&'u Shared<str>, usize, String)> {
    intrinsic_sites(unit, state)
        .into_items()
        .map(|((file, line), finding)| (&unit.files[file as usize], line, finding.message))
        .collect()
}

pub(crate) fn intrinsic_sites(unit: &Unit, state: &State) -> OrderedMap<(u32, usize), Finding> {
    let mut out = OrderedMap::default();
    let text: &str = &unit.text;
    let unqualified = |at: usize| char_before(text, at) != Some(':');
    let sites: Vec<_> = std_calls(text).filter(|call| call.1 == "max" && unqualified(call.0)).collect();
    if sites.is_empty() || touches_max(unit) {
        return out;
    }
    let spans = |wanted: fn(&str) -> bool| {
        let found = unit.statements().filter(|(_, statement)| wanted(trim_space_start(statement)));
        span_index(found.map(|(at, statement)| (at, at + statement.len())))
    };
    let templates = spans(|head| head.starts_with("template"));
    let types = spans(|head| TYPE_BODY.match_(head).is_some());
    let (blocked, globals, aliases) = (directive_lines(unit), globals(unit), Aliases::default());
    let reader = Reader { text: &unit.text, aliases: &aliases, known: &is_builtin, past_heads: false };
    let mut declarations = None;
    for body in &tables(unit, state).bodies {
        let inside = sites.partition_point(|site| site.0 < body.start)..sites.partition_point(|site| site.0 < body.end);
        if inside.is_empty() || is_method(text, body, &types) {
            continue;
        }
        let calls = sites[inside].iter().filter_map(|&(at, _, behind)| {
            let open = call_at(text, behind)?;
            let close = closing_paren(&unit.text, open - 1);
            let line = unit.line_of(at);
            if close >= body.end
                || dead_code(unit, state).is_uninstantiated(at)
                || dead_code(unit, state).is_generic(at)
                || blocked.binary_search(&line).is_ok()
                || in_span(&templates, at)
            {
                return None;
            }
            let arguments = split_args(&unit.text, open, close)?.try_into().ok()?;
            Some(Call { at, arguments, line })
        });
        let calls: Vec<Call> = calls.collect();
        if calls.is_empty() {
            continue;
        }
        let declarations = declarations.get_or_insert_with(|| reader.declarations());
        reader.walk(body, declarations, calls.iter().map(|call| call.at), |index, scopes| {
            let call = &calls[index];
            let [left, right] = call.arguments.map(|(a, b)| argument_type(&text[a..b], scopes, &globals));
            if (left, right) == (Some("float32"), Some("float64")) && mixes_floats(unit, call.at) {
                let (file, line) = unit.at(call.line);
                let key = (unit.file_id(call.line), line);
                let finding = out.or_insert_with(key, || Finding::new("intrinsics", file, line, MESSAGE));
                finding.add_checked_site(unit, call.at);
            }
        });
    }
    out
}

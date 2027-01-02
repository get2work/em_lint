use super::json::Json;
use super::text::Console;
use crate::api::{render_range, Arity, Source, FUNCTIONS, METHODS};
use crate::base::{trim_space, RULES};

const RULE_DESCRIPTIONS: &[(&str, &str)] = &[
    ("pragma", "recommend #pragma once in included source files"),
    ("cycle", "report unresolved includes and include cycles"),
    ("balance", "find unbalanced braces, parentheses, and brackets"),
    ("separator", "find missing or empty separators and empty assignments"),
    (
        "undeclared",
        if cfg!(feature = "model") {
            "flag unknown names (advisory without a main, with possible imports or near a real std name); in a file \
             with main, calls to functions, unbound externs or methods declared but never defined are errors"
        } else {
            "flag unknown names (strict with --deep or explicit selection; possible imports, unknown \
             lower-case values and called functions, externs or methods never defined always advisory)"
        },
    ),
    ("order", "find names used too early inside same-file templates"),
    ("const-order", "find file-scope constants initialized before their dependencies"),
    ("redeclared", "find duplicate file-scope and namespace declarations and definitions"),
    ("stmt", "find statements missing a terminating semicolon and unsupported u/U/u8 literal prefixes"),
    ("switch", "find duplicate case and default labels in one switch"),
    ("arity", "find free-function and known method calls with an impossible argument count"),
    ("member", "find missing or ambiguous members and calls to scalar fields on a known struct or class"),
    ("type-literal", "find string and numeric literals used with incompatible types"),
    ("type-order", "find types used before their declarations in include order"),
    ("delegate-ref", "find unsafe floating-point reference parameters in delegates"),
    ("tuple-param", "find unsafe string or reference parameters in tuple-returning functions"),
    ("scope", "find same-scope redeclarations and locals used before their declaration or after their block"),
    ("return", "find incompatible returns and proven non-void fallthrough, through loops and switches"),
    ("call-type", "find calls whose known argument types match no overload"),
    ("intrinsics", "find evidence-backed invalid intrinsic call shapes"),
    ("api-arity", "find host API calls with an undocumented argument count"),
    ("inference", "check inferred types for incompatible uses"),
    ("template", "check supported template instantiations"),
    ("overload", "check calls against known overloads"),
];

const TYPE_DESCRIPTIONS: &[(&str, &str)] = &[
    ("convert", "find values that cannot become the wanted type in an initialization, assignment, cast or return"),
    ("operand", "find operators, conditions, subscripts, loops and calls on types that do not support them"),
    ("const", "find changes to const objects and references that would allow them"),
    ("access", "find uses of private and protected members from outside"),
    ("class", "find invalid classes, overrides, abstract objects, impossible copies and member initializers"),
    ("constant", "find missing or wrong compile-time values, false static_asserts and format strings that do not fit"),
    ("declaration", "find invalid default arguments, operators, specifiers, attributes, template parameters and main"),
    ("literal", "find escapes the compiler does not know and characters or numbers that do not fit"),
];

pub const DEEP_RULES: &[&str] = &["inference", "template", "overload"];
pub const TYPE_RULES: &[&str] = if cfg!(feature = "model") {
    &["convert", "operand", "const", "access", "class", "constant", "declaration", "literal"]
} else {
    &[]
};
pub const TYPE_CHECKED_RULES: &[&str] = &[
    "member",
    "arity",
    "api-arity",
    "call-type",
    "return",
    "undeclared",
    "order",
    "redeclared",
    "stmt",
    "switch",
    "scope",
];
pub const CLOSURE_RULES: &[&str] = &["pragma", "cycle"];
pub const ADVISORY_RULES: &[&str] = &["pragma", "const-order", "delegate-ref", "tuple-param"];
pub const DIRECT_RULES: &[&str] = &[
    "cycle",
    "balance",
    "separator",
    "redeclared",
    "stmt",
    "switch",
    "arity",
    "type-literal",
    "intrinsics",
    "api-arity",
];

pub fn auto_advisory(rule: &str) -> bool {
    ADVISORY_RULES.contains(&rule) || rule == "undeclared" && !cfg!(feature = "model") || DEEP_RULES.contains(&rule)
}

pub fn cli_rules() -> Vec<&'static str> {
    RULES.iter().chain(DEEP_RULES).chain(TYPE_RULES).copied().collect()
}

fn descriptions() -> impl Iterator<Item = &'static (&'static str, &'static str)> + Clone {
    RULE_DESCRIPTIONS.iter().chain(TYPE_DESCRIPTIONS.iter().take(TYPE_RULES.len()))
}

fn rule_list(
    raw: Option<&str>,
    option: &str,
    default: &[&'static str],
    known: &[&'static str],
) -> Result<Vec<&'static str>, String> {
    let Some(raw) = raw else {
        return Ok(default.to_vec());
    };
    let parts: Vec<&str> = raw.split(',').map(trim_space).collect();
    if parts.iter().any(|part| part.is_empty()) {
        return Err(format!("{option} must name at least one rule and may not contain an empty item"));
    }
    let (mut rules, mut unknown) = (Vec::new(), Vec::new());
    for part in parts {
        match known.iter().find(|name| **name == part) {
            Some(name) if rules.contains(name) => {}
            Some(name) => rules.push(*name),
            None => unknown.push(part),
        }
    }
    if unknown.is_empty() {
        return Ok(rules);
    }
    Err(format!("unknown rule(s): {} in {option}; known: {}", unknown.join(" "), known.join(" ")))
}

pub fn parse_rule_option(
    raw: Option<&str>,
    option: &str,
    default: &[&'static str],
) -> Result<Vec<&'static str>, String> {
    rule_list(raw, option, default, RULES)
}

pub fn parse_cli_rules(raw: Option<&str>, option: &str, default: &[&'static str]) -> Result<Vec<&'static str>, String> {
    rule_list(raw, option, default, &cli_rules())
}

pub fn list_rules(console: &mut Console, json: bool) -> i32 {
    if json {
        let severity = |advisory: bool| Json::from(if advisory { "advisory" } else { "error" });
        let rules = descriptions()
            .map(|&(name, description)| {
                Json::Object(vec![
                    ("name", name.into()),
                    ("description", description.into()),
                    ("default_severity", severity(auto_advisory(name))),
                    ("deep_severity", severity(ADVISORY_RULES.contains(&name))),
                    ("default", Json::Bool(true)),
                    ("deep_only", Json::Bool(false)),
                    ("stdin_bundle", Json::Bool(!CLOSURE_RULES.contains(&name))),
                ])
            })
            .collect();
        super::write_json(console, vec![("rules", Json::List(rules))], Vec::new(), Some(2));
        return 0;
    }
    let width = descriptions().map(|(name, _)| name.len()).max().unwrap_or(0);
    for (name, description) in descriptions() {
        let label = if auto_advisory(name) { "(advisory) " } else { "" };
        console.print(&format!("{name:<width$}  {label}{description}"));
    }
    0
}

pub fn list_api(console: &mut Console, json: bool) -> i32 {
    const NOTICE: &str = "Documented API arity checks only; coverage is not exhaustive. \
                          Member checks require a known receiver.";

    let sorted = |ranges: &[Arity]| {
        let mut ranges = ranges.to_vec();
        ranges.sort_by_key(|&(low, high)| (low, high.is_none(), high));
        ranges
    };
    let free: Vec<(String, Vec<Arity>)> =
        FUNCTIONS.iter().map(|function| (function.name.to_owned(), sorted(function.ranges))).collect();
    let mut members: Vec<(String, Vec<Arity>)> =
        METHODS.iter().map(|method| (format!("{}.{}", method.owner, method.name), sorted(method.ranges))).collect();
    members.sort();
    let count = |of: fn(Source) -> bool| {
        (FUNCTIONS.iter().filter(|f| of(f.source)).count(), METHODS.iter().filter(|m| of(m.source)).count())
    };
    let (enma, perception) = (count(Source::is_enma), count(Source::is_perception));

    if json {
        let counts = |(free, members)| Json::Object(vec![("free", Json::Int(free)), ("members", Json::Int(members))]);
        let payload = vec![
            ("notice", NOTICE.into()),
            ("totals", counts((free.len(), members.len()))),
            ("by_source", Json::Object(vec![("enma", counts(enma)), ("perception", counts(perception))])),
            ("free", listing(&free)),
            ("members", listing(&members)),
        ];
        super::write_json(console, payload, Vec::new(), None);
        return 0;
    }
    console.print(NOTICE);
    for (label, items, enma, perception) in
        [("Free functions", &free, enma.0, perception.0), ("Members", &members, enma.1, perception.1)]
    {
        console.print(&format!("{label}: {} (Enma: {enma}, Perception: {perception})", items.len()));
        for (name, ranges) in items {
            let ranges: Vec<String> = ranges.iter().map(|&range| render_range(range)).collect();
            console.print(&format!("  {name}: {}", ranges.join(", ")));
        }
    }
    0
}

fn listing(items: &[(String, Vec<Arity>)]) -> Json<'_> {
    let pair = |&(low, high): &Arity| Json::List(vec![Json::Int(low), high.map_or(Json::Null, Json::Int)]);
    Json::Object(
        items.iter().map(|(name, ranges)| (name.as_str(), Json::List(ranges.iter().map(pair).collect()))).collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_rule_is_described_once_in_order() {
        let described: Vec<&str> = descriptions().map(|(name, _)| *name).collect();
        assert_eq!(described, cli_rules());
    }
}

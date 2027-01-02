use std::cell::OnceCell;

use memchr::{memchr, memmem};

use super::dead::dead_code;
use super::lambda::{lambda_definitions, lambda_ranges};
use super::offsets::{ident_end, matching_bracket, skip_space, word_here};
use super::statement::Flow;
use super::tables::{return_token, tables, Body, BracePairs};
use super::words::word_index;
use crate::base::opinion::{is_undeclared, Opinion};
use crate::base::{
    byte_at, closing_brace, closing_paren, has_entry_point, in_span, inner_spans, statement_start, trim_space,
    word_sites, word_start, Finding, SpanIndex, State, Text, TextIndex, Unit, BODY_TAIL,
};
use crate::members::{lambda_called, returns_value};

fn return_values(text: &str, start: usize, end: usize) -> Vec<(usize, &str)> {
    let bytes = &text.as_bytes()[..end];
    let (mut out, mut at) = (Vec::new(), start);
    while let Some(found) = bytes.get(at..).and_then(|rest| memmem::find(rest, b"return")).map(|i| at + i) {
        let value = found + "return".len();
        at = value;
        if !word_here(text, found, "return") {
            continue;
        }
        let Some(stop) = memchr(b';', &bytes[value..]).map(|i| value + i) else {
            break;
        };
        out.push((found, trim_space(&text[value..stop])));
        at = stop + 1;
    }
    out
}

fn is_qualified_name(name: &str) -> bool {
    let mut parts = name.split("::");
    parts.next().is_some_and(|first| ident_end(first, 0, first.len()) == Some(first.len()))
        && parts.all(|part| !part.is_empty() && part.chars().all(crate::base::is_word_char))
}

// The compiler lets only a `main()` outside every namespace and type end without its `return`.
fn entry_point(text: &str, head: usize, start: usize) -> bool {
    let head_text = &text[..start];
    let skip = |at: usize| skip_space(head_text, at, start);
    if !head_text[head..].starts_with("main") {
        return false;
    }
    let open = skip(head + "main".len());
    if byte_at(head_text, open) != b'(' {
        return false;
    }
    let mut close = skip(open + 1);
    if head_text[close..].starts_with("void") {
        close = skip(close + "void".len());
    }
    byte_at(head_text, close) == b')'
        && !head_text[close..].contains('{')
        && text[..head].bytes().fold(0i64, |depth, b| depth + i64::from(b == b'{') - i64::from(b == b'}')) == 0
}

struct InnerBraces(Vec<(usize, Option<usize>)>);

impl TextIndex for InnerBraces {
    fn build(text: &Text) -> Self {
        let braces = &text.index::<BracePairs>().0;
        let is_inner = |&at: &usize| {
            let before = text[..at].trim_end();
            let arrow = before.strip_suffix("=>").is_some_and(|before| before.trim_end().ends_with(')'));
            arrow || heads_a_type(&before[statement_start(text, before.len())..])
        };
        let inner = memchr::memchr_iter(b'{', text.as_bytes()).filter(is_inner);
        InnerBraces(inner.map(|at| (at, braces.get(&at).copied())).collect())
    }
}

pub fn nested_bodies(text: &Text, start: usize, end: usize) -> SpanIndex {
    let mut spans = lambda_ranges(text, start, end);
    let InnerBraces(all) = text.index();
    let inner = all[all.partition_point(|&(at, _)| at <= start)..].iter().take_while(|&&(at, _)| at < end);
    spans.extend(inner.map(|&(at, close)| (at, close.map_or(end, |close| close.min(end)))));
    inner_spans(spans)
}

fn heads_a_type(head: &str) -> bool {
    let is_outside = |at: usize| {
        let depth = |b| i32::from(matches!(b, b'(' | b'[')) - i32::from(matches!(b, b')' | b']'));
        head[..at].bytes().map(depth).sum::<i32>() == 0
    };
    word_sites(head, |word| matches!(word, "struct" | "class" | "union"), 0).any(|word| is_outside(word.start))
        && is_outside(head.len())
        && !head.match_indices('=').any(|(at, _)| is_outside(at))
}

/// The file that includes this one can declare the called function as `[[noreturn]]`.
fn may_stop_elsewhere(unit: &Unit, start: usize, end: usize) -> bool {
    !has_entry_point(unit) && word_sites(&unit.text[..end], |_| true, start).any(|word| is_undeclared(unit, word.start))
}

fn stops_by_attribute(unit: &Unit, start: usize, end: usize) -> bool {
    struct Stops(Vec<usize>);
    let Stops(sites) = unit.cached(|| {
        let names: crate::base::HashSet<_> = noreturn_functions(unit).collect();
        if names.is_empty() {
            return Stops(Vec::new());
        }
        let text = unit.text.as_str();
        let sites = word_sites(text, |word| names.contains(word), 0).filter(|word| {
            let next = skip_space(text, word.end(), text.len());
            let Some(stop) = ident_end(text, next, text.len()) else { return true };
            byte_at(text, skip_space(text, stop, text.len())) != b';'
                || !text[statement_start(&unit.text, word.start)..word.start].trim().is_empty()
        });
        Stops(sites.map(|word| word.start).collect())
    });
    sites.get(sites.partition_point(|&at| at < start)).is_some_and(|&at| at < end)
}

fn noreturn_functions(unit: &Unit) -> impl Iterator<Item = &str> {
    let text = unit.text.as_str();
    let mut from = 0;
    unit.source_text.match_indices("noreturn").filter_map(move |(at, _)| {
        if at < from {
            return None;
        }
        from = text.len();
        let open = at + text.get(at..)?.find('(')?;
        from = open + 1;
        let end = text[..open].trim_end().len();
        let start = word_start(text, end);
        (start < end).then(|| &text[start..end])
    })
}

fn follows_a_template_head(text: &Text, name: usize) -> bool {
    let start = statement_start(text, name);
    let Some(rest) = text[start..name].trim_start().strip_prefix("template") else { return false };
    let open = skip_space(text, name - rest.len(), name);
    let rest = text[(matching_bracket(text, open, b'<', b'>', name) + 1).min(name)..name].trim_start();
    rest.is_empty() || rest.starts_with("explicit")
}

fn operator_bodies(unit: &Unit, state: &State) -> Vec<Body> {
    let dead = dead_code(unit, state);
    let text = unit.text.as_str();
    let mut out = Vec::new();
    let mut add = |ret: &str, name: &str, head: usize, start: usize| {
        if byte_at(text, start) == b'{' && !dead.in_class_template(start) {
            let end = closing_brace(&unit.text, start);
            out.push(Body { ret: ret.trim().to_string(), name: name.trim().to_string(), head, start, end });
        }
    };
    #[cfg(all(feature = "model", feature = "names", feature = "decl"))]
    {
        use crate::base::tokens::TokenIndex;
        use crate::model::words::Op;

        let tokens = TokenIndex::of(unit);
        for i in 1..tokens.len() {
            if !tokens.is(i, Op::OpenParen)
                || !tokens.is(i + 1, Op::Amp)
                || !tokens.is_name(i + 2)
                || !tokens.is(i + 3, Op::OpenParen)
            {
                continue;
            }
            let Some(close) = tokens.partner(i) else { continue };
            let mut next = close + 1;
            while tokens.is(next, Op::OpenBracket) {
                let Some(end) = tokens.partner(next) else { break };
                next = end + 1;
            }
            if next > close + 1 && tokens.is(next, Op::OpenBrace) && tokens.partner(i + 3) == Some(close - 1) {
                add(tokens.text(unit, i - 1), tokens.text(unit, i + 2), tokens.at(i + 2), tokens.at(next));
            }
        }
    }
    for head in word_index(&unit.text).sites("operator") {
        let after = head + "operator".len();
        let symbols = skip_space(text, after, text.len());
        let from = if text[symbols..].starts_with("()") { symbols + 2 } else { symbols };
        let Some(open) = text[from..].find('(').map(|k| from + k) else { continue };
        let name = &text[head..open];
        let statement = statement_start(&unit.text, head);
        let before = text[statement..head].trim_end();
        if text[statement..head].trim_start().starts_with("template")
            || before.ends_with(['.', '=', ',', '('])
            || name.contains([';', '{', '\n'])
        {
            continue;
        }
        let is_conversion = text[symbols..].starts_with(|c: char| c.is_ascii_alphabetic());
        let word = &text[symbols..ident_end(text, symbols, text.len()).unwrap_or(symbols)];
        if matches!(word, "new" | "delete" | "co_await") {
            continue;
        }
        let ret = if is_conversion { &text[symbols..open] } else { return_token(before) };
        let tail = BODY_TAIL.match_at(text, closing_paren(&unit.text, open) + 1).map_or(text.len(), |m| m.end());
        add(ret, name, head, tail);
    }
    for at in word_index(&unit.text).sites("auto") {
        let skip = |at| skip_space(text, at, text.len());
        let head = skip(at + "auto".len());
        let Some(end) = ident_end(text, head, text.len()) else { continue };
        let open = skip(end);
        if byte_at(text, open) != b'(' {
            continue;
        }
        let arrow = skip(closing_paren(&unit.text, open) + 1);
        if !text.get(arrow..).is_some_and(|tail| tail.starts_with("->")) {
            continue;
        }
        let result = skip(arrow + 2);
        if let Some(stop) = ident_end(text, result, text.len()) {
            add(&text[result..stop], &text[head..end], head, skip(stop));
        }
    }
    for head in word_index(&unit.text).sites("property") {
        let Some(open) = text[head..].find(['{', ';', '(']).map(|k| head + k) else { continue };
        let words = text[head + "property".len()..open].trim();
        let name = &words[word_start(words, words.len())..];
        let mut accessor = skip_space(text, open + 1, text.len());
        if word_here(text, accessor, "set") {
            let body = skip_space(text, accessor + 3, text.len());
            accessor = skip_space(text, matching_bracket(text, body, b'{', b'}', text.len()) + 1, text.len());
        }
        if byte_at(text, open) == b'{' && word_here(text, accessor, "get") {
            add(&words[..words.len() - name.len()], name, accessor, skip_space(text, accessor + 3, text.len()));
        }
    }
    out
}

fn fallthrough(unit: &Unit, flow: &Flow, body: &Body) -> Option<Finding> {
    if flow.with_result(&body.ret).block(body.start + 1, body.end, 0, false).0 != Some(true)
        || stops_by_attribute(unit, body.start, body.end)
        || Opinion::of(unit).is_some_and(|known| !known.gives_a_value(body.head))
    {
        return None;
    }
    let (file, line) = unit.at(unit.line_of(body.head));
    let name = &body.name;
    let message = format!("control reaches the end of `{name}` without a `return`, and it returns a value");
    let hint = format!("add a `return` with a value before the closing `}}` of `{name}`");
    let advisory = may_stop_elsewhere(unit, body.start, body.end);
    let finding = Finding::new("return", file, line, message).with_offsets(vec![body.start + 1]);
    Some(finding.with_hint(Some(hint)).with_advisory(advisory))
}

fn bare_return(unit: &Unit, at: usize, name: &str) -> Finding {
    let (file, line) = unit.at(unit.line_of(at));
    let message = format!("non-void function `{name}` must return a value");
    Finding::new("return", file, line, message).with_offsets(vec![at])
}

#[cfg(feature = "model")]
fn specializations(unit: &Unit, flow: &Flow, out: &mut Vec<Finding>) {
    use super::statement::Prefix;

    if !has_entry_point(unit) || !unit.text.contains("template") {
        return;
    }
    let Ok(Some(model)) = crate::model::Analysis::wait(unit) else { return };
    let Some(obligations) = model.ask(crate::model::typer::specialization::returns) else { return };
    let mut prefixes = crate::base::HashMap::default();
    for mut one in obligations {
        let body = &mut one.body;
        let Some(known) = Opinion::of(unit).filter(|known| known.gives_a_value(body.head)) else { continue };
        let call = if one.demands.is_empty() {
            None
        } else {
            let Some(demand) = one.demands.iter().find(|demand| {
                let start = demand.caller + 1;
                let prefix = prefixes
                    .entry(start)
                    .or_insert_with(|| Prefix::new(start, closing_brace(&unit.text, demand.caller)));
                flow.completes_before(prefix, demand.statement) == Some(true)
                    && !stops_by_attribute(unit, start, demand.statement)
            }) else {
                continue;
            };
            body.name.push_str(&demand.suffix);
            Some(demand.site)
        };
        let mut finding = if let Some(at) = one.bare {
            if !known.returns_from(at, body.head)
                || flow.block(body.start + 1, at, 0, false).0 != Some(true)
                || stops_by_attribute(unit, body.start, at)
            {
                continue;
            }
            bare_return(unit, at, &body.name)
        } else {
            let Some(finding) = fallthrough(unit, flow, body) else { continue };
            finding
        };
        finding.local = Some(crate::base::LocalCheck::SpecializedReturn {
            head: body.head,
            body: body.start,
            bare: one.bare.is_some(),
            call,
        });
        out.push(finding);
    }
}

pub fn rule_return(unit: &Unit, state: &State) -> Vec<Finding> {
    let text: &str = &unit.text;
    let flow = Flow::for_returns(unit);
    let mut out = Vec::new();
    for body in tables(unit, state).bodies.iter().chain(&operator_bodies(unit, state)) {
        let (ret, name) = (body.ret.as_str(), &body.name);
        if ret == "auto" {
            if !Opinion::of(unit).is_some_and(|known| known.gives_a_value(body.head))
                || word_index(&unit.text).sites_between("constexpr", body.start, body.end).next().is_some()
            {
                continue;
            }
        } else if matches!(ret.trim_end_matches(['*', '&']), "auto" | "default" | "delete")
            || ret.is_empty()
            || !(is_qualified_name(ret)
                || ret.ends_with([')', '*', '&'])
                || ret.ends_with('>') && !follows_a_template_head(&unit.text, body.head))
        {
            continue;
        }
        let dead = dead_code(unit, state);
        let opinion = || Opinion::of(unit);
        let lambdas = OnceCell::new();
        let is_in_lambda = |at: usize| {
            let read = || inner_spans(lambda_ranges(&unit.text, body.start + 1, body.end));
            in_span(lambdas.get_or_init(read), at)
        };
        let is_named = |value: &str| ident_end(value, 0, value.len()) == Some(value.len());
        for (at, value) in return_values(text, body.start + 1, body.end) {
            let is_wrong = || match ret {
                "void" if (is_named(value) || value.starts_with('{')) && !is_in_lambda(at) => {
                    opinion().is_some_and(|known| known.returns_too_much(at, body.head))
                }
                "void" => false,
                _ => {
                    value.is_empty() && {
                        opinion()
                            .is_none_or(|known| known.returns_from(at, body.head) && known.gives_a_value(body.head))
                    }
                }
            };
            if dead.checks_types(at) && is_wrong() {
                let mut finding = if ret == "void" {
                    let (file, line) = unit.at(unit.line_of(at));
                    let message = format!("void function `{name}` must not return a value");
                    Finding::new("return", file, line, message).with_offsets(vec![at])
                } else {
                    bare_return(unit, at, name)
                };
                if value.is_empty() && word_here(text, body.head, "get") {
                    finding.local = Some(crate::base::LocalCheck::GetterReturn(body.start));
                } else if value.is_empty() {
                    finding.local = Some(crate::base::LocalCheck::BareReturn(body.start));
                }
                out.push(finding);
            }
        }
        if ret == "void" || entry_point(text, body.head, body.start) || !dead.checks_types(body.start) {
            continue;
        }
        out.extend(fallthrough(unit, &flow, body));
    }
    #[cfg(feature = "model")]
    specializations(unit, &flow, &mut out);
    for lambda in lambda_definitions(&unit.text, 0, text.len()) {
        if flow.block(lambda.body + 1, lambda.stop, 0, false).0 == Some(true)
            && returns_value(unit, lambda)
            && dead_code(unit, state).checks_types(lambda.start)
            && (!lambda.generic || lambda_called(unit, state, lambda))
            && !stops_by_attribute(unit, lambda.body, lambda.stop)
            && Opinion::of(unit).is_none_or(|known| known.asks_for_a_value(lambda.start))
        {
            let (file, line) = unit.at(unit.line_of(lambda.start));
            let message = "control reaches the end of this lambda without a `return`, and it returns a value";
            let hint = "return a value on every path".to_string();
            let advisory = may_stop_elsewhere(unit, lambda.body, lambda.stop);
            let mut finding = Finding::new("return", file, line, message).with_offsets(vec![lambda.start]);
            if !lambda.generic {
                finding.local = Some(crate::base::LocalCheck::LambdaResult);
            }
            out.push(finding.with_hint(Some(hint)).with_advisory(advisory));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn return_statements() {
        let text = "return a; xreturn; return\n;return return c; return ;return d";
        assert_eq!(return_values(text, 0, text.len()), [(0, "a"), (19, ""), (27, "return c"), (44, "")]);
    }

    #[cfg(feature = "model")]
    #[test]
    fn inferred_return_checks_only_the_constexpr_keyword() {
        for (prefix, count) in [
            ("int32 regular_count = 0;", 1),
            ("int32 constexpr_count = 0;", 1),
            ("int32 is_constexpr = 0;", 1),
            ("/* constexpr */ auto s = \"constexpr\";", 1),
            ("constexpr int32 k = 0;", 0),
        ] {
            let text = format!("auto f(bool b) {{ {prefix} if (b) {{ return 1; }} }} int64 main() {{ return 0; }}");
            let unit = Unit::new(&text, "x.em").unwrap();
            assert_eq!(rule_return(&unit, &State::default()).len(), count, "{prefix}");
        }
    }

    #[test]
    fn lambda_return_evidence() {
        for (head, body, count) in [
            ("[]()", "if constexpr (! true) { return 1; }", 0),
            ("[]()", "if constexpr (!true) return 1;", 0),
            ("[]()", "if constexpr ((!/* gap */true)) { return 1; }", 0),
            ("[]()", "if constexpr (! false) {} else { return 1; }", 0),
            ("[]()", "if constexpr (!true) { if constexpr (true) return 1; }", 0),
            ("[]()", "if constexpr (true) { if constexpr (!false) {} else return 1; }", 0),
            ("[]()", "if constexpr (! true && false) return 1;", 0),
            ("[]() -> int32", "if constexpr (! true) { return 1; }", 1),
            ("[]() -> int32", "if constexpr (! false) {} else return 1;", 1),
            ("[](bool b)", "if constexpr (!false) { if (b) return 1; }", 1),
            ("[](bool b)", "if constexpr (!true) {} else if (b) return 1;", 1),
            ("[](bool b)", "if constexpr (!true) return 1; if (b) return 2;", 1),
        ] {
            let text = format!("int64 main() {{ auto f = {head} {{ {body} }}; return 0; }}");
            let unit = Unit::new(&text, "x.em").unwrap();
            assert_eq!(rule_return(&unit, &State::default()).len(), count, "{text}");
        }
    }

    #[test]
    fn return_types() {
        assert!(is_qualified_name("std::size_t"));
        assert!(!is_qualified_name("std::"));
        assert!(!is_qualified_name("vector<int32>"));
    }

    #[test]
    fn entry_points() {
        let is_main = |text: &str| entry_point(text, text.find("main").unwrap(), text.rfind('{').unwrap());
        assert!(is_main("int32 main() {"));
        assert!(is_main("int32 main ( void ) const {"));
        assert!(!is_main("int32 main(int32 a) {"));
        assert!(!is_main("namespace a { int32 main() {"));
    }
}

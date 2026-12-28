use super::parser::deep_infer;
use super::template::{is_scalar, parse, Failure, LIMIT};
use super::tokens::{ident_len, longer_than, over_budget};
use crate::base::{is_space, is_word_char, masked, strip_comments, trim_space, trim_space_start, HashMap};
use crate::deep_sem::{DMatch, DValue, StructTable, Ty};

const MAX_REASONS: usize = 8;

type Values = HashMap<Ty, DValue>;

pub fn deep_validate_instance(matched: &DMatch, body: &str, structs: &StructTable) -> Vec<String> {
    let func = &matched.func;
    let mut reasons = Vec::new();
    if func.templates.is_empty() || body.is_empty() || over_budget(body) {
        return reasons;
    }
    let Ok(plain) = strip_comments(body) else {
        return reasons;
    };
    let mut body = trim_space(&plain);
    if let Some(inner) = body.strip_prefix('{').and_then(|rest| rest.strip_suffix('}')) {
        body = inner;
    }
    let Ok(code_mask) = masked(body) else {
        return reasons;
    };
    if branches(&code_mask) {
        return reasons;
    }
    let mut env = Values::default();
    let mut dependent: Vec<Ty> = func.templates.to_vec();
    for ((name, param), raw) in func.names.iter().zip(matched.params.iter()).zip(func.params.iter()) {
        if name.is_empty() {
            continue;
        }
        let Ok(value) = variable(param) else {
            return reasons;
        };
        env.insert(name.clone(), value);
        match parse(raw, &func.templates) {
            Ok(pattern) if pattern.depends(&func.templates) => dependent.push(name.clone()),
            Ok(_) => {}
            Err(_) => return reasons,
        }
    }

    let mut start = 0;
    for (end, _) in code_mask.match_indices(';') {
        let text = trim_space(&body[start..end]);
        let code = trim_space(&code_mask[start..end]);
        start = end + 1;
        if !words(code).any(|word| dependent.iter().any(|name| *name == word)) {
            continue;
        }
        let (head, local) = statement_head(code);
        match expression(&text[head..], &env, structs) {
            Ok(value) => {
                if let Some(local) = local.filter(|_| !value.kind.is_empty()) {
                    let local = Ty::from(local);
                    env.insert(local.clone(), DValue::new(value.kind, true, code.starts_with("const")));
                    dependent.push(local);
                }
            }
            Err(Failure::Unknown(_)) => {}
            Err(Failure::Mismatch(reason)) => {
                reasons.push(reason);
                if reasons.len() == MAX_REASONS {
                    break;
                }
            }
        }
    }
    let mut seen = Vec::with_capacity(reasons.len());
    for reason in reasons {
        if !seen.contains(&reason) {
            seen.push(reason);
        }
    }
    seen
}

fn branches(masked: &str) -> bool {
    masked.contains(['{', '}', '#'])
        || masked.contains("=>")
        || masked.split(|c| !is_word_char(c)).any(|word| {
            matches!(word, "if" | "else" | "requires" | "for" | "while" | "switch" | "using" | "typedef" | "extern")
        })
}

fn words(code: &str) -> impl Iterator<Item = &str> {
    let mut rest = code;
    std::iter::from_fn(move || {
        rest = &rest[rest.find(|c: char| c.is_ascii_alphabetic() || c == '_')?..];
        let (word, tail) = rest.split_at(ident_len(rest));
        rest = tail;
        Some(word)
    })
}

fn statement_head(code: &str) -> (usize, Option<&str>) {
    let behind = |rest: &str| code.len() - rest.len();
    if let Some(rest) = code.strip_prefix("return") {
        return if rest.starts_with(is_word_char) { (0, None) } else { (behind(trim_space_start(rest)), None) };
    }
    let declaration = || {
        let rest = code.strip_prefix("const").and_then(spaces).unwrap_or(code);
        let rest = rest.strip_prefix("auto").and_then(spaces)?;
        let (name, rest) = rest.split_at(ident_len(rest));
        let rest = trim_space_start(rest).strip_prefix('=')?;
        (!name.is_empty()).then(|| (behind(trim_space_start(rest)), Some(name)))
    };
    declaration().unwrap_or((0, None))
}

fn spaces(text: &str) -> Option<&str> {
    text.starts_with(is_space).then(|| trim_space_start(text))
}

fn variable(kind: &str) -> Result<DValue, Failure> {
    let node = parse(kind, &[])?;
    Ok(DValue::new(node.spell_plain(), true, node.konst))
}

fn operand(text: &str, env: &Values, structs: &StructTable) -> Result<DValue, Failure> {
    let text = trim_space(text);
    let (root, mut rest) = text.split_at(ident_len(text));
    let Some(root) = env.get(root) else {
        if text.contains('(') {
            return Ok(DValue::unknown());
        }
        let known = |name: &str| structs.contains_key(name);
        return Ok(deep_infer(text, env, &mut |_, _, _| DValue::unknown(), &known));
    };
    let mut value = root.clone();
    while let Some((arrow, field, tail)) = member(rest) {
        let mut kind = value.kind.as_str();
        if arrow {
            let Some(pointee) = kind.strip_suffix('*') else {
                return Ok(DValue::unknown());
            };
            kind = pointee.strip_prefix("const ").unwrap_or(pointee);
        }
        if matches!(field, "operator" | "template" | "to_bytes" | "from_bytes")
            || field.starts_with("__")
            || crate::api::found_as_method(field)
            || trim_space_start(tail).starts_with("::")
        {
            return Ok(DValue::unknown());
        }
        let fields = structs.get(kind);
        let typ = fields.and_then(|fields| fields.get(field));
        if is_scalar(kind) || (fields.is_some() && typ.is_none()) {
            return Err(Failure::Mismatch(format!("no member `{field}` on type `{kind}`")));
        }
        let Some(typ) = typ else {
            return Ok(DValue::unknown());
        };
        value = variable(typ)?;
        rest = tail;
    }
    Ok(if rest.is_empty() { value } else { DValue::unknown() })
}

fn member(text: &str) -> Option<(bool, &str, &str)> {
    let text = trim_space_start(text);
    let (arrow, rest) = match text.strip_prefix("->") {
        Some(rest) => (true, rest),
        None => (false, text.strip_prefix('.')?),
    };
    let rest = trim_space_start(rest);
    let (field, tail) = rest.split_at(ident_len(rest));
    (!field.is_empty()).then_some((arrow, field, tail))
}

fn expression(text: &str, env: &Values, structs: &StructTable) -> Result<DValue, Failure> {
    if longer_than(text, LIMIT) {
        return Ok(DValue::unknown());
    }
    let mask = |text: &str| masked(text).map_err(|_| Failure::Unknown("lexical error"));
    let mut text = text;
    let mut code = mask(text)?;
    if code.starts_with('(') && code.ends_with(')') && code.matches('(').count() == 1 {
        text = trim_space(&text[1..text.len() - 1]);
        code = mask(text)?;
    }
    let nested = ['(', ')', '[', ']', '?', ':', ',', '=', '<', '>', '!', '~'];
    if !code.contains(nested) {
        let mut operators = code.match_indices(['+', '*', '/', '%', '&', '|', '^', '-']);
        if let (Some((at, op)), None) = (operators.next(), operators.next()) {
            if at > 0 {
                let a = operand(&text[..at], env, structs)?.kind;
                let b = operand(&text[at + 1..], env, structs)?.kind;
                let closed = |kind: &Ty| structs.contains_key(kind.as_str());
                if (closed(&a) || closed(&b)) && [&a, &b].into_iter().all(|kind| closed(kind) || is_scalar(kind)) {
                    return Err(Failure::Mismatch(format!("operator `{op}` is not defined for `{a}` and `{b}`")));
                }
                return Ok(DValue::unknown());
            }
        }
    }
    operand(text, env, structs)
}

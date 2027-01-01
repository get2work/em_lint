use super::directive::Fault;
use super::lexical::{closed, column, plain, program, Part};
use super::macros::{ppm_params, PpMacros};
use super::session::Direct;
use super::token::{count_newlines, is_id, ppm_scan, Text, PPM_TOKEN_LIMIT};
use super::PpError;
use crate::base::Finding;

struct Definition<'a> {
    before: &'a str,
    name: &'a str,
    function: bool,
    after: &'a str,
}

fn definition<'a>(raw: &'a str, macros: &PpMacros) -> Option<Definition<'a>> {
    let (before, tail) = raw.split_once('#')?;
    let (line, after) = tail.split_once('\n')?;
    let (tokens, _) = ppm_scan(line, 1, PPM_TOKEN_LIMIT, &[]).ok()?;
    let [op, token, body @ ..] = tokens.as_slice() else { return None };
    let Text::Ref(name) = token.text else { return None };
    if &*op.text != "define"
        || !is_id(name)
        || name.len() > 60
        || matches!(name, "main" | "_Pragma")
        || !macros.defined(name)
        || !closed(body, macros, Part::Definition)
        || body.iter().filter(|t| matches!(&*t.text, "#" | "##")).count() > 1
    {
        return None;
    }
    let function = body.first().is_some_and(|t| &*t.text == "(" && t.gap.is_empty());
    if function && ppm_params(&tokens[1..], None).ok()?.0.iter().any(|param| !is_id(param)) {
        return None;
    }
    Some(Definition { before, name, function, after })
}

pub(super) fn invocation(
    error: &PpError,
    raw: &str,
    text: &str,
    file: &str,
    macros: &PpMacros,
    direct: &Direct,
) -> Option<Finding> {
    let PpError::Value { message, line: Some(line), fault: Some(fault) } = error else { return None };
    let rule = match fault {
        Fault::Arguments if direct.arity => "arity",
        Fault::Paste { .. } if direct.definitions => "declaration",
        _ => return None,
    };
    if !plain(raw) {
        return None;
    }
    let Definition { before, name, function, after } = definition(raw, macros)?;
    if !function
        || after.contains('#')
        || !(after == text || text.strip_suffix('\n') == Some(after))
        || !before.trim().is_empty() && !before.trim_end().ends_with([';', '}'])
    {
        return None;
    }
    let code = [before, "\n", after].concat();
    let (tokens, _) = ppm_scan(&code, 1, PPM_TOKEN_LIMIT, &[]).ok()?;
    let at = tokens.iter().position(|t| &*t.text == name)?;
    if tokens[at].line != *line
        || tokens.get(at + 1).is_none_or(|t| &*t.text != "(")
        || !program(&code, file, &tokens, macros, Part::Invocation(at))
    {
        return None;
    }
    let offset = tokens[..at].iter().map(|t| t.text.len() + t.gap.len()).sum::<usize>() + tokens[at].gap.len();
    let col = column(&code[..offset]);
    Some(Finding::new(rule, file, *line as usize, format!("{message}{} (column {col})", fault.note())))
}

pub(super) fn redefinition(raw: &str, file: &str, line: i64, macros: &PpMacros, message: &str) -> Option<Finding> {
    if !plain(raw) {
        return None;
    }
    let first = definition(raw, macros)?;
    let second = definition(first.after, macros)?;
    if !first.before.trim().is_empty()
        || !second.before.trim().is_empty()
        || first.name != second.name
        || second.after.contains('#')
        || count_newlines(raw) - count_newlines(second.after) != line
    {
        return None;
    }
    let (tokens, _) = ppm_scan(second.after, line + 1, PPM_TOKEN_LIMIT, &[]).ok()?;
    if !program(second.after, file, &tokens, macros, Part::Program) {
        return None;
    }
    let col = column(second.before);
    Some(Finding::new("declaration", file, line as usize, format!("{message} (column {col})")))
}

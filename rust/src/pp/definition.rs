use super::lexical::{closed, column, plain, program, Part};
use super::macros::{ppm_params, PpMacros};
use super::text::repr;
use super::token::{count_newlines, is_id, ppm_scan, PPM_TOKEN_LIMIT};
use crate::base::Finding;

pub(crate) enum Issue {
    Duplicate(String),
    Stringize,
    Paste,
}

impl Issue {
    pub(super) fn message(&self) -> String {
        match self {
            Self::Duplicate(word) => format!("duplicate macro parameter {}", repr(word)),
            Self::Stringize => "# must be followed by a macro parameter".to_owned(),
            Self::Paste => "## requires two operands".to_owned(),
        }
    }

    pub(super) fn diagnose(&self, raw: &str, file: &str, line: i64, arg: &str, macros: &PpMacros) -> Option<Finding> {
        if !plain(raw) {
            return None;
        }
        let hash = raw.find('#')?;
        let before = &raw[..hash];
        let end = raw[hash..].find('\n').map_or(raw.len(), |length| hash + length);
        if count_newlines(before) + 1 != line
            || raw[end..].contains('#')
            || !before.trim().is_empty() && !before.trim_end().ends_with([';', '}'])
        {
            return None;
        }
        let (tokens, _) = ppm_scan(arg, line, 65_536, &[]).ok()?;
        let name = &*tokens.first()?.text;
        let open = tokens.get(1)?;
        if !is_id(name) || name.len() > 60 || &*open.text != "(" || !open.gap.is_empty() {
            return None;
        }
        let repeated = match self {
            Self::Duplicate(word) => Some(word.as_str()),
            _ => None,
        };
        let (params, start) = ppm_params(&tokens, repeated).ok()?;
        if params.iter().any(|param| !is_id(param)) || !closed(&tokens, macros, Part::Definition) {
            return None;
        }
        let body = &tokens[start..];
        let operators = body.iter().filter(|t| matches!(&*t.text, "#" | "##")).count();
        if operators != usize::from(repeated.is_none())
            || matches!(self, Self::Paste) && body.len() == 1
            || tokens[1..].iter().any(|t| &*t.text == name || &*t.text == "...")
        {
            return None;
        }
        let code = [before, &raw[end..]].concat();
        if !macros.leaves_unchanged(&code) {
            return None;
        }
        let (tokens, _) = ppm_scan(&code, 1, PPM_TOKEN_LIMIT, &[]).ok()?;
        if tokens.iter().any(|t| &*t.text == name) || !program(&code, file, &tokens, macros, Part::Program) {
            return None;
        }
        let message = format!("`#define {name}`: {} (column {})", self.message(), column(before));
        Some(Finding::new("declaration", file, line as usize, message))
    }
}

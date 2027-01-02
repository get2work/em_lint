use super::directive::site;
use super::lexical::{closed, plain, quoted_word, Part};
use super::macros::{ppm_params, PpMacros, VA_ARGS, VA_OPT};
use super::text::repr;
use super::token::{is_id, is_number, ppm_scan, PpmToken};
use crate::base::Finding;

pub(crate) enum Issue {
    Name,
    Empty,
    Parameter(usize),
    Separator(usize),
    Reserved,
    NotLast,
    Named,
    Duplicate(String),
    Stringize,
    Paste,
    Variadic(String),
    Group,
    Nested,
}

impl Issue {
    pub(super) fn message(&self) -> String {
        match self {
            Self::Name => "expected macro name after #define".to_owned(),
            Self::Empty | Self::Reserved | Self::Parameter(_) => "expected macro parameter name or ...".to_owned(),
            Self::NotLast => "... must be the last macro parameter".to_owned(),
            Self::Named | Self::Separator(_) => "expected comma or ) in macro parameter list".to_owned(),
            Self::Duplicate(word) => format!("duplicate macro parameter {}", repr(word)),
            Self::Stringize => "# must be followed by a macro parameter".to_owned(),
            Self::Paste => "## requires two operands".to_owned(),
            Self::Variadic(word) => format!("{word} requires a variadic macro"),
            Self::Group => "expected ( after __VA_OPT__".to_owned(),
            Self::Nested => "nested __VA_OPT__ is not allowed".to_owned(),
        }
    }

    fn reason(&self) -> String {
        match self {
            Self::Empty => "empty macro parameter".to_owned(),
            Self::Reserved => "reserved macro parameter name".to_owned(),
            Self::Named => "named variadic macro parameter; use ... and __VA_ARGS__".to_owned(),
            _ => self.message(),
        }
    }

    fn definition<'a>(&self, tokens: &'a [PpmToken]) -> Option<&'a str> {
        let name = &*tokens.first()?.text;
        let open = tokens.get(1)?;
        if !is_id(name) || name.len() > 60 || name.contains("__") || tokens[1..].iter().any(|t| &*t.text == name) {
            return None;
        }
        if &*open.text != "(" || !open.gap.is_empty() {
            if !matches!(self, Self::Variadic(_)) {
                return None;
            }
            return match &tokens[1..] {
                [word] if &*word.text == VA_ARGS => Some(name),
                [word, left, value, right]
                    if &*word.text == VA_OPT
                        && &*left.text == "("
                        && &*right.text == ")"
                        && !value.text.contains("__")
                        && (is_id(&value.text) || value.text.bytes().all(|b| b.is_ascii_digit())) =>
                {
                    Some(name)
                }
                _ => None,
            };
        }
        let (params, start) = ppm_params(tokens, Some(self)).ok()?;
        if params.iter().any(|param| !is_id(param) && !(matches!(self, Self::Parameter(_)) && quoted_word(param))) {
            return None;
        }
        let body = &tokens[start..];
        let operators = body.iter().filter(|t| matches!(&*t.text, "#" | "##")).count();
        let variadic = matches!(self, Self::Group | Self::Nested | Self::Named | Self::NotLast);
        if operators != usize::from(matches!(self, Self::Stringize | Self::Paste))
            || matches!(self, Self::Paste) && body.len() == 1
            || tokens.iter().filter(|t| &*t.text == "...").count() != usize::from(variadic)
        {
            return None;
        }
        let mut special = 0;
        for (i, token) in tokens.iter().enumerate().filter(|(_, t)| t.text.contains("__")) {
            match &*token.text {
                VA_ARGS | VA_OPT if i < start && matches!(self, Self::Reserved) => {}
                VA_ARGS if matches!(self, Self::Variadic(_)) => {}
                VA_OPT if matches!(self, Self::Group) || tokens.get(i + 1).is_some_and(|t| &*t.text == "(") => {}
                _ => return None,
            }
            special += 1;
        }
        let expected = match self {
            Self::Reserved | Self::Variadic(_) | Self::Group => 1,
            Self::Nested => 2,
            _ => 0,
        };
        (special == expected).then_some(name)
    }

    pub(super) fn diagnose(&self, raw: &str, file: &str, line: i64, arg: &str, macros: &PpMacros) -> Option<Finding> {
        if raw.len() > 16_384
            || raw.contains('\\')
            || matches!(self, Self::Duplicate(_) | Self::Stringize | Self::Paste) && !plain(raw)
        {
            return None;
        }
        let (tokens, _) = ppm_scan(arg, line, 65_536, &[]).ok()?;
        if !closed(&tokens, macros, Part::Definition) {
            return None;
        }
        let quoted = arg.contains(['"', '\'']);
        if quoted {
            let value = |t: &PpmToken| !t.gap.is_empty() && t.text.bytes().all(|b| b.is_ascii_digit());
            let at = match self {
                Self::Name if tokens.len() <= 2 && tokens.get(1).is_none_or(value) => 0,
                Self::Parameter(at) => *at,
                _ => return None,
            };
            let word = &*tokens.get(at)?.text;
            if !(quoted_word(word)
                || at == 0 && matches!(word.as_bytes(), [b'\'', c, b'\''] if c.is_ascii_alphanumeric()))
                || tokens.iter().enumerate().any(|(i, t)| i != at && t.text.contains(['"', '\'']))
            {
                return None;
            }
        }
        let name = if matches!(self, Self::Name) {
            if arg.contains('#') || arg.contains("__") || tokens.first().is_some_and(|t| is_number(&t.text)) {
                return None;
            }
            None
        } else {
            Some(self.definition(&tokens)?)
        };
        let needs_newline = quoted
            || tokens.is_empty()
            || matches!(self, Self::Separator(_))
            || matches!(self, Self::Variadic(_)) && tokens.get(1).is_some_and(|t| &*t.text != "(")
            || matches!(self, Self::Group) && tokens.last().is_some_and(|t| &*t.text == VA_OPT);
        let (col, _) = site(raw, file, line, macros, false, name, needs_newline)?;
        let head = name.map_or_else(|| "#define".to_owned(), |name| format!("#define {name}"));
        let message = format!("`{head}`: {} (column {col})", self.reason());
        Some(Finding::new("declaration", file, line as usize, message))
    }
}

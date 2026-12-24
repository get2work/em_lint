use std::borrow::Cow;

use super::kinds::{
    binary, builtin, canonical, cast, dexpr_member, fixed, is_cast, is_integer, is_number, is_prelude_template,
    is_prelude_type, object, precedence, qualify, unary, NULL_TYPE,
};
use super::number::{dexpr_zero_match, number_type};
use super::tokens::{dexpr_tokens, Tokens};
use crate::deep_sem::{Aliases, DValue, Env, Known, NoNames, Resolve, Ty};

const MAX_DEPTH: usize = 48;
const MAX_ANGLES: usize = 24;
const UNARY: u8 = 12;

pub(super) struct Parser<'t, 'e> {
    pub t: Tokens<'t>,
    pub env: &'e dyn Env,
    pub aliases: &'e dyn Aliases,
    known: Option<Known<'e>>,
    resolve: Option<Resolve<'e>>,
    pub i: usize,
}

pub fn deep_infer(expr: &str, env: &dyn Env, resolve: Resolve, known: Known) -> DValue {
    infer(expr, env, resolve, known).unwrap_or_default()
}

fn infer(expr: &str, env: &dyn Env, resolve: Resolve, known: Known) -> Option<DValue> {
    let mut p = Parser::new(expr, env, &NoNames, Some(known), Some(resolve))?;
    let value = p.expr(0, 0)?;
    p.t.at(p.i).is_empty().then_some(value)
}

fn is_name(token: &str) -> bool {
    // A prefixed literal such as L"x" also starts with a letter.
    token.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && !token.ends_with(['"', '\''])
}

impl<'t, 'e> Parser<'t, 'e> {
    pub fn new(
        text: &'t str,
        env: &'e dyn Env,
        aliases: &'e dyn Aliases,
        known: Option<Known<'e>>,
        resolve: Option<Resolve<'e>>,
    ) -> Option<Self> {
        Some(Parser { t: dexpr_tokens(text)?, env, aliases, known, resolve, i: 0 })
    }

    fn name(&self, mut i: usize) -> Option<(Cow<'t, str>, usize)> {
        let start = i;
        if self.t.at(i) == "::" {
            i += 1;
        }
        if !is_name(self.t.at(i)) {
            return None;
        }
        i += 1;
        while self.t.at(i) == "::" && is_name(self.t.at(i + 1)) {
            i += 2;
        }
        let name = if i == start + 1 { self.t.at(start).into() } else { self.t.tokens[start..i].concat().into() };
        Some((name, i))
    }

    fn is_type(&self, name: &str, full: &str) -> bool {
        if self.env.has(name) {
            return false;
        }
        let Some(known) = self.known else { return true };
        known(name) || known(full) || if name == full { is_prelude_type(name) } else { is_prelude_template(name) }
    }

    pub fn type_at(&self, i: usize, depth: usize) -> Option<(String, usize)> {
        let mut konst = self.t.at(i) == "const";
        let (name, mut i) = self.name(i + usize::from(konst))?;
        let name = canonical(&name);
        let mut full = name.to_string();
        if self.t.at(i) == "<" {
            let (args, end) = self.angles(i, depth + 1)?;
            full = specialization(name, &args);
            i = end;
        }
        let alias = self.aliases.alias(name).filter(|_| !self.env.has(name));
        if let Some(alias) = alias {
            if full != name || alias.is_empty() || (alias.ends_with('&') && matches!(self.t.at(i), "*" | "&" | "&&")) {
                return None;
            }
            full = alias.to_string();
        } else if !self.is_type(name, &full) {
            return None;
        }
        if self.t.at(i) == "const" {
            konst = true;
            i += 1;
        }
        let mut kind = qualify(full, konst);
        while self.t.at(i) == "*" {
            kind.push('*');
            i += 1;
            if self.t.at(i) == "const" {
                kind.push_str(" const");
                i += 1;
            }
        }
        if matches!(self.t.at(i), "&" | "&&") {
            kind.push_str(self.t.at(i));
            i += 1;
        }
        Some((kind, i))
    }

    pub fn angles(&self, mut i: usize, depth: usize) -> Option<(Vec<Ty>, usize)> {
        if depth > MAX_ANGLES {
            return None;
        }
        let mut args = Vec::new();
        loop {
            i += 1;
            let token = self.t.at(i);
            let extent = !token.is_empty() && token.bytes().all(|b| b.is_ascii_digit());
            if extent && (depth > 0 || self.known.is_none()) {
                args.push(Ty::from(token));
                i += 1;
            } else {
                let (kind, end) = self.type_at(i, depth)?;
                args.push(Ty::from(kind));
                i = end;
            }
            match self.t.at(i) {
                ">" => return Some((args, i + 1)),
                "," => {}
                _ => return None,
            }
        }
    }

    fn arguments(&mut self, depth: usize) -> Option<Vec<DValue>> {
        let end = self.t.end_of(self.i)?;
        self.i += 1;
        let mut args = Vec::new();
        if self.i != end {
            loop {
                args.push(self.expr(depth + 1, 0)?);
                if self.i == end {
                    break;
                }
                if self.t.at(self.i) != "," {
                    return None;
                }
                self.i += 1;
            }
        }
        self.i += 1;
        Some(args)
    }

    fn named_value(&self, name: &str) -> Option<DValue> {
        if let Some(value) = self.env.value(name) {
            let Some(kind) = self.aliases.alias(&value.kind) else {
                return Some(value);
            };
            if kind.is_empty() || kind.ends_with('&') {
                return None;
            }
            let object = object(&kind);
            return Some(DValue::new(object.kind, value.lvalue, value.konst || object.konst));
        }
        Some(match name {
            "true" | "false" => fixed("bool"),
            "null" | "nullptr" => fixed(NULL_TYPE),
            "__va_count" => fixed("int64"),
            _ => DValue::unknown(),
        })
    }

    fn call_or_name(&mut self, depth: usize) -> Option<DValue> {
        let (name, i) = self.name(self.i)?;
        self.i = i;
        let name = &*name;
        let mut explicit = Vec::new();
        if self.t.at(i) == "<" && !self.env.has(name) {
            if let Some((types, end)) = self.angles(i, usize::from(is_prelude_template(name))) {
                if matches!(self.t.at(end), "(" | "{") {
                    explicit = types;
                    self.i = end;
                }
            }
        }
        if !matches!(self.t.at(self.i), "(" | "{") {
            return self.named_value(name);
        }
        let brace = self.t.at(self.i) == "{";
        let args = if brace {
            self.i = self.t.end_of(self.i)? + 1;
            Vec::new()
        } else {
            self.arguments(depth)?
        };
        if self.env.has(name) {
            return Some(DValue::unknown());
        }
        if let Some(kind) = self.aliases.alias(name) {
            if brace || kind.is_empty() || !explicit.is_empty() || kind.ends_with("&&") || args.len() > 1 {
                return None;
            }
            return Some(cast(&kind));
        }
        let plain = canonical(name);
        let full = if explicit.is_empty() { Cow::from(plain) } else { specialization(plain, &explicit).into() };
        if self.is_type(plain, &full) {
            if !brace && is_number(&full) && args.len() > 1 {
                return Some(DValue::unknown());
            }
            return Some(DValue::of(&*full));
        }
        if brace {
            return Some(DValue::unknown());
        }
        if is_cast(name) || matches!(name, "noexcept" | "__is_class" | "__is_base_of" | "__va_arg") {
            return Some(builtin(name, &args, &explicit));
        }
        let tail = self.t.at(self.i);
        if precedence(tail) == 0 && !matches!(tail, "" | "," | ")" | "]" | "." | "->" | "[" | "++" | "--" | "?" | ":") {
            return None;
        }
        let result = self.resolve.as_mut()?(name, &args, &explicit);
        Some(if result.kind.is_empty() { builtin(name, &args, &explicit) } else { result })
    }

    fn layout(&mut self, depth: usize) -> Option<DValue> {
        let op = self.t.at(self.i);
        self.i += 1;
        if self.t.at(self.i) == "(" {
            let end = self.t.end_of(self.i)?;
            if let Some((kind, _)) = self.type_at(self.i + 1, 0).filter(|&(_, pos)| pos == end) {
                self.i = end + 1;
                return (object(kind.trim_end_matches('&')).kind != "void").then(|| fixed("uint64"));
            }
        }
        if op == "alignof" {
            return None;
        }
        let operand = self.expr(depth + 1, UNARY)?;
        let sized = !operand.kind.is_empty() && operand.kind != "void";
        Some(if sized { fixed("uint64") } else { DValue::unknown() })
    }

    fn primary(&mut self, depth: usize) -> Option<DValue> {
        let i = self.i;
        let token = self.t.at(i);
        match token {
            "sizeof" | "alignof" => return self.layout(depth),
            "(" => {
                let end = self.t.end_of(i)?;
                let cast_kind = self.type_at(i + 1, 0).filter(|&(_, pos)| pos == end);
                self.i += 1;
                if let Some((kind, _)) = cast_kind {
                    self.i = end + 1;
                    self.expr(depth + 1, UNARY)?;
                    return Some(cast(&kind));
                }
                let value = self.expr(depth + 1, 0)?;
                if self.i != end {
                    return None;
                }
                self.i += 1;
                return Some(value);
            }
            "+" | "-" | "!" | "~" | "*" | "&" | "++" | "--" => {
                self.i += 1;
                return Some(unary(token, &self.expr(depth + 1, UNARY)?));
            }
            "{" => {
                self.i = self.t.end_of(i)? + 1;
                return Some(DValue::unknown());
            }
            _ => {}
        }
        if token.ends_with('"') {
            let wide = token.starts_with('L');
            while self.t.at(self.i).ends_with('"') {
                if self.t.at(self.i).starts_with('L') != wide {
                    return None;
                }
                self.i += 1;
            }
            return Some(fixed(if wide { "const wchar*" } else { "const char*" }));
        }
        if token.starts_with('\'') || token.starts_with("L'") {
            if !is_single_char(token) {
                return None;
            }
            self.i += 1;
            return Some(fixed(if token.starts_with('L') { "wchar" } else { "char" }));
        }
        if token.starts_with(|c: char| c.is_ascii_digit() || c == '.') {
            self.i += 1;
            return number_type(token).map(fixed);
        }
        self.call_or_name(depth)
    }

    fn pointer_zero(&self, value: DValue, other: &DValue, mut start: usize, mut end: usize) -> DValue {
        if is_integer(&value.kind) && (other.kind.ends_with('*') || other.kind == NULL_TYPE) {
            while self.t.at(start) == "(" && self.t.end_of(start).is_some_and(|close| close + 1 == end) {
                start += 1;
                end -= 1;
            }
            if end == start + 1 && dexpr_zero_match(self.t.at(start)) {
                return fixed(NULL_TYPE);
            }
        }
        value
    }

    fn operator(&self) -> &'t str {
        let (op, i) = (self.t.at(self.i), self.i);
        if op == ">" && self.t.at(i + 1) == ">" && self.t.starts[i + 1] == self.t.starts[i] + 1 {
            return ">>";
        }
        op
    }

    pub fn expr(&mut self, depth: usize, minimum: u8) -> Option<DValue> {
        if depth > MAX_DEPTH {
            return None;
        }
        let start = self.i;
        let mut value = self.primary(depth)?;
        loop {
            let op = self.t.at(self.i);
            match op {
                "." | "->" => {
                    if op == "->" {
                        value = unary("*", &value);
                    }
                    let (member, i) = self.name(self.i + 1)?;
                    self.i = i;
                    value = if self.t.at(i) == "(" {
                        dexpr_member(&value, &member, &self.arguments(depth)?)
                    } else {
                        DValue::unknown()
                    };
                }
                "[" => value = dexpr_member(&value, "[]", &self.arguments(depth)?),
                "++" | "--" => {
                    self.i += 1;
                    value = DValue::of(unary(op, &value).kind);
                }
                _ => break,
            }
        }
        loop {
            let op = self.operator();
            let level = precedence(op);
            if level < minimum.max(1) {
                break;
            }
            let pos = self.i;
            self.i += if op == ">>" { 2 } else { 1 };
            let mut right = self.expr(depth + 1, level + 1)?;
            if matches!(op, "==" | "!=") {
                value = self.pointer_zero(value, &right, start, pos);
                right = self.pointer_zero(right, &value, pos + 1, self.i);
            }
            value = binary(op, &value, &right);
        }
        if minimum == 0 && self.t.at(self.i) == "?" {
            self.i += 1;
            let arm = self.i;
            let left = self.expr(depth + 1, 0)?;
            if self.t.at(self.i) != ":" {
                return None;
            }
            let colon = self.i;
            self.i += 1;
            let right = self.expr(depth + 1, 0)?;
            let left = self.pointer_zero(left, &right, arm, colon);
            let right = self.pointer_zero(right, &left, colon + 1, self.i);
            let is_written = |from: usize, to: usize| {
                to == from + 1 && self.t.at(from).starts_with(|c: char| c.is_ascii_digit())
            };
            // `a == 1 ? 1 : a` is an `int32` for an `int64 a`, and so is `b ? 0 : p` for a pointer `p`.
            value = if left.kind != right.kind && (is_written(arm, colon) || is_written(colon + 1, self.i)) {
                DValue::unknown()
            } else {
                binary("?:", &left, &right)
            };
        }
        Some(value)
    }
}

fn specialization(name: &str, args: &[Ty]) -> String {
    let mut full = String::with_capacity(name.len() + 2 + args.iter().map(|arg| arg.len() + 1).sum::<usize>());
    full.push_str(name);
    for (i, arg) in args.iter().enumerate() {
        full.push(if i == 0 { '<' } else { ',' });
        full.push_str(arg);
    }
    full.push('>');
    full
}

fn is_single_char(token: &str) -> bool {
    let token = token.strip_prefix('L').unwrap_or(token);
    let Some(inner) = token.strip_prefix('\'').and_then(|rest| rest.strip_suffix('\'')) else {
        return false;
    };
    let mut chars = inner.chars();
    match (chars.next(), chars.next()) {
        (Some('\\'), Some('x')) => {
            let digits = chars.as_str();
            !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit())
        }
        (Some('\\'), Some(c)) => "abfnrtv0?'\"\\".contains(c) && chars.next().is_none(),
        (Some(c), None) => !matches!(c, '\'' | '\\'),
        _ => false,
    }
}

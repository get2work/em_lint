use std::rc::Rc;

use super::kinds::is_container;
use super::tokens::{ident_len, longer_than};
use crate::base::is_space;
use crate::deep_sem::{DFunction, DMatch, DValue, Ty};

pub(super) const LIMIT: usize = 2048;
const DEPTH: usize = 20;

pub(super) enum Failure {
    Unknown(&'static str),
    Mismatch(String),
}
use Failure::{Mismatch, Unknown};

type Outcome<T> = Result<T, Failure>;

pub enum Deduced {
    Ok(DMatch),
    NoMatch(String),
    Unknown(&'static str),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Node {
    pub name: Ty,
    parts: Vec<Node>,
    pub konst: bool,
    reference: &'static str,
}

impl Node {
    fn outer(&self, konst: bool, reference: &'static str) -> Node {
        Node { name: self.name.clone(), parts: self.parts.clone(), konst, reference }
    }

    pub fn spell(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    pub fn spell_plain(&self) -> String {
        self.outer(false, "").spell()
    }

    fn write(&self, out: &mut String) {
        if self.name == "*" {
            self.parts[0].write(out);
            out.push_str(if self.konst { "* const" } else { "*" });
        } else {
            if self.konst {
                out.push_str("const ");
            }
            out.push_str(&self.name);
            for (i, part) in self.parts.iter().enumerate() {
                out.push(if i == 0 { '<' } else { ',' });
                part.write(out);
            }
            if !self.parts.is_empty() {
                out.push('>');
            }
        }
        out.push_str(self.reference);
    }

    pub fn depends(&self, names: &[Ty]) -> bool {
        names.contains(&self.name) || self.parts.iter().any(|part| part.depends(names))
    }
}

pub(super) fn is_scalar(name: &str) -> bool {
    if matches!(name, "bool" | "char" | "wchar" | "float32" | "float64") {
        return true;
    }
    let name = name.strip_prefix(['a', 'u']).unwrap_or(name);
    matches!(name, "int8" | "int16" | "int32" | "int64")
}

fn canonical(name: &str) -> &str {
    match name {
        "int" | "int32_t" => "int32",
        "float" => "float32",
        "double" => "float64",
        "wchar_t" => "wchar",
        "size_t" | "uintptr_t" | "uint64_t" => "uint64",
        "ptrdiff_t" | "intptr_t" | "int64_t" => "int64",
        "int8_t" => "int8",
        "int16_t" => "int16",
        "uint8_t" => "uint8",
        "uint16_t" => "uint16",
        "uint32_t" => "uint32",
        _ => name,
    }
}

struct TypeParser<'a> {
    tokens: Vec<&'a str>,
    i: usize,
    names: &'a [Ty],
}

pub(super) fn parse(text: &str, names: &[Ty]) -> Outcome<Node> {
    if text.is_empty() || longer_than(text, LIMIT) {
        return Err(Unknown("unknown or oversized template type"));
    }
    if text.bytes().filter(|&b| b == b'*').count() > DEPTH {
        return Err(Unknown("pointer nesting budget"));
    }
    let mut p = TypeParser { tokens: type_tokens(text), i: 0, names };
    let result = p.parse(0)?;
    if p.i < p.tokens.len() {
        return Err(Unknown("unsupported declarator"));
    }
    Ok(result)
}

fn type_tokens(text: &str) -> Vec<&str> {
    let mut tokens = Vec::with_capacity(8);
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        let len = match ident_len(rest) {
            0 if rest.starts_with("::") || rest.starts_with("&&") => 2,
            0 => c.len_utf8(),
            len => len,
        };
        if !is_space(c) {
            tokens.push(&rest[..len]);
        }
        rest = &rest[len..];
    }
    tokens
}

impl TypeParser<'_> {
    fn take(&mut self, token: &str) -> bool {
        let found = self.tokens.get(self.i) == Some(&token);
        self.i += usize::from(found);
        found
    }

    fn parse(&mut self, depth: usize) -> Outcome<Node> {
        if depth > DEPTH {
            return Err(Unknown("template type nesting budget"));
        }
        let konst = self.take("const");
        let start = self.i;
        loop {
            let token = self.tokens.get(self.i).copied().unwrap_or("");
            let reserved =
                matches!(token, "const" | "volatile" | "typename" | "decltype" | "auto" | "true" | "false" | "nullptr");
            if reserved || ident_len(token) == 0 {
                return Err(Unknown("unsupported template type"));
            }
            self.i += 1;
            if !self.take("::") {
                break;
            }
            if self.is_parameter(self.tokens[start]) {
                return Err(Unknown("dependent qualified name"));
            }
        }
        let joined;
        let mut name = self.tokens[start];
        if self.i > start + 1 {
            joined = self.tokens[start..self.i].concat();
            name = &joined;
        }
        let mut parts = Vec::new();
        if self.take("<") {
            let trait_like = name.starts_with("std::") && (name.ends_with("_t") || name.ends_with("_v"));
            if trait_like || self.is_parameter(name) {
                return Err(Unknown("template-template or trait argument"));
            }
            loop {
                parts.push(self.parse(depth + 1)?);
                if self.take(">") {
                    break;
                }
                if !self.take(",") || parts.len() >= 32 {
                    return Err(Unknown("unsupported template argument list"));
                }
            }
        } else if !self.is_parameter(name) {
            name = canonical(name);
        }
        let name = Ty::from(name);
        let konst = konst || self.take("const");
        let mut node = Node { name, parts, konst, reference: "" };
        while self.take("*") {
            let konst = self.take("const");
            node = Node { name: Ty::of("*"), parts: vec![node], konst, reference: "" };
        }
        if self.take("&") {
            node.reference = "&";
        } else if self.take("&&") {
            node.reference = "&&";
        }
        Ok(node)
    }

    fn is_parameter(&self, name: &str) -> bool {
        self.names.iter().any(|parameter| *parameter == name)
    }
}

type Bound = Vec<(Ty, Node)>;

fn lookup<'b>(bound: &'b Bound, name: &str) -> Option<&'b Node> {
    bound.iter().find(|(bound_name, _)| *bound_name == name).map(|(_, node)| node)
}

fn apply(pattern: &Node, bound: &Bound) -> Outcome<Node> {
    let node = if let Some(value) = lookup(bound, &pattern.name) {
        let reference = match (value.reference, pattern.reference) {
            ("&", _) | (_, "&") => "&",
            ("", own) => own,
            (inner, _) => inner,
        };
        value.outer(value.konst || (pattern.konst && value.reference.is_empty()), reference)
    } else {
        let parts = pattern.parts.iter().map(|part| apply(part, bound)).collect::<Outcome<Vec<_>>>()?;
        if pattern.name == "*" && !parts[0].reference.is_empty() {
            return Err(Mismatch("substitution forms a pointer to a reference".to_string()));
        }
        Node { name: pattern.name.clone(), parts, konst: pattern.konst, reference: pattern.reference }
    };
    if node.name == "void" && !node.reference.is_empty() {
        return Err(Mismatch("substitution forms a reference to void".to_string()));
    }
    Ok(node)
}

fn expand(pattern: &Node, bound: &Bound) -> Outcome<Node> {
    // Parsed again to apply the depth and length limits to the composed type.
    parse(&apply(pattern, bound)?.spell(), &[])
}

fn mismatch<T>(text: impl Into<String>) -> Outcome<T> {
    Err(Mismatch(text.into()))
}

fn deduce(pattern: &Node, actual: &Node, infer: &[Ty], bound: &mut Bound, exact: bool) -> Outcome<()> {
    if !pattern.depends(infer) {
        if exact && apply(pattern, bound)? != *actual {
            return mismatch("fixed type differs inside template argument");
        }
        return Ok(());
    }
    let bare;
    let mut actual = actual;
    if !pattern.reference.is_empty() {
        if pattern.reference != actual.reference {
            return mismatch("reference type differs inside template argument");
        }
        bare = actual.outer(actual.konst, "");
        actual = &bare;
    }
    if exact && pattern.konst && !actual.konst {
        return mismatch("expected const inside template argument");
    }
    if infer.contains(&pattern.name) {
        let name = &pattern.name;
        let value = actual.outer(actual.konst && !pattern.konst, actual.reference);
        match lookup(bound, name) {
            None => bound.push((name.clone(), value)),
            Some(old) if *old != value => {
                return mismatch(format!("{name} deduced as both {} and {}", old.spell(), value.spell()));
            }
            Some(_) => {}
        }
        return Ok(());
    }
    if pattern.name != actual.name {
        if pattern.name == "*"
            || actual.name == "*"
            || is_scalar(&actual.name)
            || (pattern.name.starts_with("std::") && actual.name.starts_with("std::"))
        {
            return mismatch(format!("{} does not match {}", actual.spell(), pattern.spell()));
        }
        return Err(Unknown("possible base or alias template"));
    }
    if pattern.parts.len() != actual.parts.len() {
        return Err(Unknown("class template defaults unavailable"));
    }
    if !actual.reference.is_empty() || (actual.konst && !pattern.konst) {
        return mismatch("incompatible template argument qualifiers");
    }
    for (part, other) in pattern.parts.iter().zip(&actual.parts) {
        deduce(part, other, infer, bound, exact || pattern.name != "*")?;
    }
    Ok(())
}

pub fn deep_instantiate(func: &Rc<DFunction>, args: &[DValue], explicit: &[Ty]) -> Deduced {
    let names = &func.templates;
    if [names.len(), explicit.len(), func.params.len(), args.len()].into_iter().any(|len| len > 64) {
        return Deduced::Unknown("template argument budget");
    }
    if names
        .iter()
        .enumerate()
        .any(|(i, name)| names[..i].contains(name) || name.is_empty() || ident_len(name) != name.len())
        || (!func.defaults.is_empty() && func.defaults.len() != names.len())
        || func.params.iter().any(|param| param.contains("..."))
    {
        return Deduced::Unknown("unsupported template parameters");
    }
    if explicit.len() > names.len() {
        return Deduced::NoMatch("too many explicit template arguments".to_string());
    }
    if args.len() < func.minimum || (!func.variadic && args.len() > func.params.len()) {
        return Deduced::NoMatch("argument count outside parameter range".to_string());
    }
    match complete(func, args, explicit) {
        Ok(found) => Deduced::Ok(found),
        Err(Mismatch(reason)) => Deduced::NoMatch(reason),
        Err(Unknown(reason)) => Deduced::Unknown(reason),
    }
}

fn complete(func: &Rc<DFunction>, args: &[DValue], explicit: &[Ty]) -> Outcome<DMatch> {
    let names = &func.templates;
    let mut bound: Bound = Vec::with_capacity(names.len());
    for (name, text) in names.iter().zip(explicit) {
        bound.push((name.clone(), parse(text, &[])?));
    }
    let infer = &names[explicit.len()..];
    let patterns = func.params.iter().map(|param| parse(param, names)).collect::<Outcome<Vec<_>>>()?;
    for (pattern, arg) in patterns.iter().zip(args) {
        if pattern.depends(infer) {
            deduce_argument(pattern, arg, infer, &mut bound)?;
        }
    }
    for (i, name) in names.iter().enumerate() {
        if lookup(&bound, name).is_some() {
            continue;
        }
        let Some(default) = func.defaults.get(i).filter(|default| !default.is_empty()) else {
            return mismatch(format!("cannot deduce template parameter {name}"));
        };
        let default = parse(default, names)?;
        if default.depends(&names[i..]) {
            return Err(Unknown("unresolved template default"));
        }
        let value = expand(&default, &bound)?;
        bound.push((name.clone(), value));
    }
    let params = patterns.iter().map(|pattern| expand(pattern, &bound)).collect::<Outcome<Vec<_>>>()?;
    if params.iter().any(|param| param.name == "void") {
        return mismatch("parameter has type void after substitution");
    }
    let result = if func.result == "auto" {
        func.result.clone()
    } else {
        Ty::from(expand(&parse(&func.result, names)?, &bound)?.spell())
    };
    let spelled = |name: &Ty| lookup(&bound, name).map(|node| Ty::from(node.spell())).unwrap_or_default();
    Ok(DMatch {
        func: Rc::clone(func),
        params: params.iter().map(|param| Ty::from(param.spell())).collect(),
        result,
        bindings: names.iter().map(|name| (name.clone(), spelled(name))).collect(),
    })
}

fn deduce_argument(pattern: &Node, arg: &DValue, infer: &[Ty], bound: &mut Bound) -> Outcome<()> {
    let referenced = !pattern.reference.is_empty();
    if referenced
        && !arg.lvalue
        && matches!(arg.kind.as_str(), "const char*" | "const wchar*")
        && !is_container(&pattern.name)
    {
        return Err(Unknown("possible array literal at a reference"));
    }
    let mut actual = parse(&arg.kind, &[])?;
    if !actual.reference.is_empty() || actual.name == "void" {
        return Err(Unknown("unsupported argument type"));
    }
    actual.konst = referenced && (actual.konst || arg.konst);
    let forwarding = pattern.reference == "&&" && !pattern.konst && infer.contains(&pattern.name);
    if forwarding && arg.lvalue {
        actual.reference = "&";
    } else if pattern.reference == "&&" && arg.lvalue {
        return mismatch(format!("{} cannot deduce from an lvalue", pattern.spell()));
    } else if pattern.reference == "&" && !pattern.konst && !arg.lvalue {
        return mismatch(format!("{} needs an lvalue", pattern.spell()));
    }
    deduce(&pattern.outer(pattern.konst, ""), &actual, infer, bound, false)
}

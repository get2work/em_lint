use std::cmp::Ordering;
use std::rc::Rc;

use super::kinds::{is_number, NULL_TYPE};
use super::tokens::{ident_len, longer_than};
use crate::base::{trim_space, trim_space_end, trim_space_start};
use crate::deep_sem::{DMatch, DValue, Ty};

pub enum Ranked {
    Ok(usize),
    NoMatch,
    Ambiguous,
    Unknown,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Rank {
    Exact,
    Qualification,
    Promotion,
    Standard,
    Bool,
    User,
    Dots,
}

enum Conversion {
    Is(Rank),
    Reject,
    Unknown,
}
use Conversion::{Is, Reject};

struct Binding {
    rank: Rank,
    reference: &'static str,
    readonly: bool,
}

struct Shell<'a> {
    base: &'a str,
    pointee: Option<bool>,
    konst: bool,
    reference: &'static str,
}

#[derive(PartialEq, Eq)]
struct Shape<'a> {
    head: &'a str,
    parts: Vec<Shape<'a>>,
}

struct Pattern<'a> {
    reference: &'static str,
    konst: bool,
    shape: Shape<'a>,
}

struct Viable<'a> {
    index: usize,
    matched: &'a DMatch,
    bindings: Vec<Binding>,
    patterns: Vec<Option<Pattern<'a>>>,
}

fn character_of(string: &str) -> Option<&'static str> {
    match string {
        "std::string" | "std::string_view" => Some("char"),
        "std::wstring" => Some("wchar"),
        _ => None,
    }
}

fn is_leaf(name: &str) -> bool {
    is_number(name) || character_of(name).is_some() || name == NULL_TYPE
}

fn invariant_arity(name: &str) -> Option<usize> {
    match name {
        "std::vector" | "std::deque" | "std::list" | "std::set" | "std::unordered_set" => Some(1),
        "std::map" | "std::unordered_map" => Some(2),
        _ => None,
    }
}

fn nested_arity(name: &str) -> Option<usize> {
    match name {
        "std::pair" => Some(2),
        "std::optional" | "*" | "const" => Some(1),
        _ => invariant_arity(name),
    }
}

fn parse(text: &str) -> Option<Shell<'_>> {
    if text.is_empty() || longer_than(text, 512) {
        return None;
    }
    let mut text = trim_space(text);
    let mut reference = "";
    for suffix in ["&&", "&"] {
        if let Some(rest) = text.strip_suffix(suffix) {
            (text, reference) = (trim_space_end(rest), suffix);
            break;
        }
    }
    if let Some(rest) = text.strip_prefix("out ") {
        (text, reference) = (trim_space_start(rest), "&");
    }
    let mut konst = text.ends_with(" const") || text.ends_with("*const");
    if konst {
        text = trim_space_end(&text[..text.len() - 5]);
    }
    let pointer = text.ends_with('*');
    if pointer {
        text = trim_space_end(&text[..text.len() - 1]);
    }
    let mut qualified = true;
    if let Some(rest) = text.strip_prefix("const ") {
        text = trim_space_start(rest);
    } else if let Some(rest) = text.strip_suffix(" const") {
        text = trim_space_end(rest);
    } else {
        qualified = false;
    }
    if !pointer {
        konst |= qualified;
    }
    if matches!(text, "" | "auto" | "const" | "volatile") || (text == "void" && !pointer) || !is_spelling(text) {
        return None;
    }
    Some(Shell { base: text, pointee: pointer.then_some(qualified), konst, reference })
}

fn is_spelling(text: &str) -> bool {
    let mut rest = text;
    loop {
        let len = ident_len(rest);
        if len == 0 {
            return false;
        }
        rest = &rest[len..];
        match rest.strip_prefix("::") {
            Some(tail) => rest = tail,
            None => break,
        }
    }
    let inner = rest.strip_prefix('<').and_then(|rest| rest.strip_suffix('>'));
    rest.is_empty() || inner.is_some_and(|inner| !inner.is_empty() && !inner.contains(['(', ')', '[', ']']))
}

fn container(text: &str) -> Option<Shape<'_>> {
    fn known(shape: &Shape) -> bool {
        if shape.parts.is_empty() {
            return is_leaf(shape.head);
        }
        nested_arity(shape.head) == Some(shape.parts.len()) && shape.parts.iter().all(known)
    }

    invariant_arity(text.split('<').next()?)?;
    pattern(text, &[]).map(|pattern| pattern.shape).filter(known)
}

fn convert(source: &Shell, target: &Shell, arg: &DValue) -> Conversion {
    let (src, sp, dst, dp) = (source.base, source.pointee, target.base, target.pointee);
    if src == dst && sp == dp {
        return Is(Rank::Exact);
    }
    if src.contains('<') || dst.contains('<') {
        let left = if sp.is_none() { container(src) } else { None };
        let right = if dp.is_none() { container(dst) } else { None };
        match (&left, &right) {
            (Some(left), Some(right)) => return if left == right { Is(Rank::Exact) } else { Reject },
            (Some(_), None) if is_leaf(dst) => return Reject,
            (None, Some(_)) if is_leaf(src) => return Reject,
            _ => {}
        }
    }
    if let Some(sp) = sp {
        if let Some(dp) = dp {
            return if sp && !dp {
                Reject
            } else if src == dst {
                Is(Rank::Qualification)
            } else if dst == "void" {
                Is(Rank::Standard)
            } else if src == "void" || (is_number(src) && is_number(dst)) {
                Reject
            } else {
                Conversion::Unknown
            };
        }
        return if dst == "bool" {
            Is(Rank::Bool)
        } else if is_number(dst) || dst == NULL_TYPE {
            Reject
        } else if character_of(dst) == Some(src) {
            Is(Rank::User)
        } else {
            Conversion::Unknown
        };
    }
    if src == NULL_TYPE {
        return if dp.is_some() {
            Is(Rank::Standard)
        } else if is_number(dst) {
            Reject
        } else {
            Conversion::Unknown
        };
    }
    if is_number(src) {
        if dp.is_some() || dst == NULL_TYPE {
            // A literal zero is a null pointer constant, and the kind alone does not show it.
            let maybe_zero = !arg.lvalue && matches!(src, "int32" | "uint32" | "int64" | "uint64");
            return if maybe_zero { Conversion::Unknown } else { Reject };
        }
        if is_number(dst) {
            let small = matches!(src, "bool" | "char" | "wchar" | "int8" | "uint8" | "int16" | "uint16");
            let promotes = (small && dst == "int32") || (src == "float32" && dst == "float64");
            return Is(if promotes { Rank::Promotion } else { Rank::Standard });
        }
    }
    if character_of(src).is_some() {
        if dp.is_none() && src == "std::string" && dst == "std::string_view" {
            return Is(Rank::User);
        }
        if dp.is_some() || is_number(dst) || character_of(dst).is_some() {
            return Reject;
        }
    }
    Conversion::Unknown
}

fn bind(arg: &DValue, source: &Shell, target: Option<Shell>) -> Result<Binding, bool> {
    let target = target.ok_or(false)?;
    let rank = match convert(source, &target, arg) {
        Is(rank) => rank,
        Reject => return Err(true),
        Conversion::Unknown => return Err(false),
    };
    let (reference, readonly) = (target.reference, target.konst);
    if !reference.is_empty() {
        let exact = rank == Rank::Exact;
        let drops_const = exact && (source.konst || arg.konst) && !readonly;
        let moves_lvalue = exact && reference == "&&" && arg.lvalue;
        let needs_lvalue = reference == "&" && !readonly && (!arg.lvalue || !exact);
        if drops_const || moves_lvalue || needs_lvalue {
            return Err(true);
        }
    }
    Ok(Binding { rank, reference, readonly })
}

fn compare(a: &Binding, b: &Binding) -> Ordering {
    a.rank.cmp(&b.rank).then_with(|| {
        if a.reference.is_empty() || b.reference.is_empty() {
            Ordering::Equal
        } else if a.reference != b.reference {
            if a.reference == "&&" {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        } else {
            a.readonly.cmp(&b.readonly)
        }
    })
}

fn pattern<'a>(text: &'a str, names: &[Ty]) -> Option<Pattern<'a>> {
    let (shell, shape) = shape(text, names, 0)?;
    Some(Pattern { reference: shell.reference, konst: shell.konst, shape })
}

fn wrap<'a>(head: &'static str, part: Shape<'a>) -> Shape<'a> {
    Shape { head, parts: vec![part] }
}

fn shape<'a>(text: &'a str, names: &[Ty], depth: usize) -> Option<(Shell<'a>, Shape<'a>)> {
    let shell = parse(text)?;
    if depth >= 8 {
        return None;
    }
    let base = shell.base;
    let is_parameter = |name: &str| names.iter().any(|parameter| *parameter == name);
    let mut shape = if let Some((head, inner)) = base.split_once('<') {
        let inner = inner.strip_suffix('>')?;
        if is_parameter(head) {
            return None;
        }
        let mut parts = Vec::new();
        let (mut start, mut level) = (0, 0);
        for (i, b) in inner.bytes().chain(*b",").enumerate() {
            match b {
                b',' if level == 0 => {
                    let (part, shape) = self::shape(&inner[start..i], names, depth + 1)?;
                    if parts.len() >= 32 || !part.reference.is_empty() {
                        return None;
                    }
                    parts.push(if part.konst { wrap("const", shape) } else { shape });
                    start = i + 1;
                }
                b'<' => level += 1,
                b'>' => level -= 1,
                _ => {}
            }
        }
        if level != 0 {
            return None;
        }
        Shape { head, parts }
    } else if is_parameter(base) {
        wrap("?", Shape { head: base, parts: Vec::new() })
    } else {
        Shape { head: base, parts: Vec::new() }
    };
    if let Some(konst) = shell.pointee {
        shape = wrap("*", if konst { wrap("const", shape) } else { shape });
    }
    Some((shell, shape))
}

fn accepts_all(general: &[&Pattern], specific: &[&Pattern]) -> bool {
    type Bound<'s, 'a> = Vec<(&'a str, &'s Shape<'a>)>;

    fn accepts<'s, 'a>(g: &'s Shape<'a>, s: &'s Shape<'a>, bound: &mut Bound<'s, 'a>) -> bool {
        if g.head == "?" {
            let name = g.parts[0].head;
            return match bound.iter().find(|(bound_name, _)| *bound_name == name) {
                Some((_, value)) => *value == s,
                None => {
                    bound.push((name, s));
                    true
                }
            };
        }
        g.head == s.head
            && g.parts.len() == s.parts.len()
            && g.parts.iter().zip(&s.parts).all(|(g, s)| accepts(g, s, bound))
    }

    let mut bound = Vec::new();
    general.iter().zip(specific).all(|(g, s)| {
        if !accepts(&g.shape, &s.shape, &mut bound) {
            return false;
        }
        if g.reference.is_empty() || s.reference.is_empty() || g.shape.head != s.shape.head || s.konst {
            return true;
        }
        !g.konst && !(g.reference == "&" && s.reference == "&&" && s.shape.head == "?")
    })
}

fn better(left: &Viable, right: &Viable) -> Option<bool> {
    let (a, b) = (&left.matched.func, &right.matched.func);
    if Rc::ptr_eq(a, b) && !a.templates.is_empty() {
        return None;
    }
    let mut strict = false;
    for (x, y) in left.bindings.iter().zip(&right.bindings) {
        match compare(x, y) {
            Ordering::Greater => return Some(false),
            Ordering::Less => strict = true,
            Ordering::Equal => {}
        }
    }
    if strict {
        return Some(true);
    }
    if a.templates.is_empty() || b.templates.is_empty() {
        return Some(!b.templates.is_empty());
    }
    let ap = left.patterns.iter().map(Option::as_ref).collect::<Option<Vec<_>>>()?;
    let bp = right.patterns.iter().map(Option::as_ref).collect::<Option<Vec<_>>>()?;
    if ap.len() != bp.len() {
        return None;
    }
    Some(accepts_all(&bp, &ap) && !accepts_all(&ap, &bp))
}

pub fn deep_rank(matches: &[DMatch], args: &[DValue]) -> Ranked {
    let count = args.len();
    if count > 128 {
        return Ranked::Unknown;
    }
    let sources: Option<Vec<Shell>> = args.iter().map(|arg| parse(&arg.kind)).collect();
    let mut viable = Vec::new();
    for (index, matched) in matches.iter().enumerate() {
        if index >= 128 {
            return Ranked::Unknown;
        }
        let (func, params) = (&matched.func, &matched.params);
        if count < func.minimum || (count > params.len() && !func.variadic) {
            continue;
        }
        let Some(sources) = &sources else {
            return Ranked::Unknown;
        };
        let mut bindings = Vec::with_capacity(count);
        let (mut rejected, mut unmodelled) = (false, false);
        for (i, (arg, source)) in args.iter().zip(sources).enumerate() {
            let binding = match params.get(i) {
                None => Ok(Binding { rank: Rank::Dots, reference: "", readonly: false }),
                Some(param) => bind(arg, source, parse(param)),
            };
            match binding {
                Ok(binding) => bindings.push(binding),
                Err(true) => rejected = true,
                Err(false) => unmodelled = true,
            }
        }
        if rejected {
            continue;
        }
        if unmodelled {
            return Ranked::Unknown;
        }
        let mut patterns = Vec::new();
        if !func.templates.is_empty() {
            if func.templates.len() > 128 {
                return Ranked::Unknown;
            }
            patterns = func.params.iter().take(count).map(|param| pattern(param, &func.templates)).collect();
        }
        viable.push(Viable { index, matched, bindings, patterns });
    }
    if viable.is_empty() {
        return Ranked::NoMatch;
    }

    if viable.len().pow(2) * count.max(1) > 262144 {
        return Ranked::Unknown;
    }
    // Reference-vs-value ties are not transitive: a beaten candidate can still block another one.
    let mut uncertain = false;
    'candidates: for candidate in &viable {
        let mut unresolved = false;
        for other in viable.iter().filter(|other| other.index != candidate.index) {
            match better(candidate, other) {
                Some(false) => continue 'candidates,
                Some(true) => {}
                None => unresolved = true,
            }
        }
        if !unresolved {
            return Ranked::Ok(candidate.index);
        }
        uncertain = true;
    }
    if uncertain {
        Ranked::Unknown
    } else {
        Ranked::Ambiguous
    }
}

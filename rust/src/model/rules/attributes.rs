use super::{decimal, formation, kinds, DECLARATION};
use crate::base::{HashMap, HashSet, LocalCheck, LocalPart};
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Init, Live, Program, ScopeKind};
use crate::model::tokens::TokenKind;
use crate::model::typer::Typer;
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    UNKNOWN DECLARATION, "`[[{name}]]` is no attribute of {name2}";
    NO_OPERAND DECLARATION, "`[[{name}]]` takes no value in parentheses";
    FUNCTION_NO_OPERAND DECLARATION, "`[[{name}]]` takes no value in parentheses";
    OPERAND DECLARATION, "`[[{name}]]` needs a value in parentheses";
    ALIGNMENT DECLARATION, "an alignment must be a power of two and at most 4096, not {number}";
    LAYOUT_PARAMETER DECLARATION, "cannot lay out `{name}`: `[[{name2}]]` needs a plain number, not a template parameter";
    OVERLAPS DECLARATION, "`{name}` at offset {number} overlaps the field `{name2}`";
    OVERLAPS_BASE DECLARATION, "`{name}` at offset {number} overlaps the base class `{name2}`";
    OVERLAPS_TABLE DECLARATION, "`{name}` at offset {number} overlaps the first 8 bytes, which hold the pointer for the virtual functions";
    NUMBER_WANTED DECLARATION, "`[[{name}]]` needs a plain number, not a name or a calculation";
    LAYOUT DECLARATION, "`[[{name}]]` applies to a type or a field, not to {name2}";
}

const PLAIN: &[&str] = &[
    "nodiscard",
    "maybe_unused",
    "deprecated",
    "noreturn",
    "carries_dependency",
    "likely",
    "unlikely",
    "fallthrough",
    "assume",
];
const CLASS: &[&str] = &["packed", "align", "reflect", "serialize", "no_vtable"];
const FUNCTION: &[&str] = &["inline", "noinline", "noopt", "noescape", "dll"];
const FIELD: &[&str] = &["align", "offset", "no_unique_address"];

#[derive(Clone, Copy, PartialEq)]
enum Target {
    Class,
    Union,
    Enum,
    Statement,
    Function(DeclId),
    Field(DeclId),
    Variable,
}

struct Attribute {
    at: u32,
    name: String,
    operand: Option<String>,
}

impl Typer {
    pub(in crate::model) fn noreturn_functions(&self) -> HashSet<DeclId> {
        let p = &self.program;
        let tokens = &p.tokens;
        let mut functions = HashSet::default();
        if !tokens.source.contains("noreturn") {
            return functions;
        }
        for id in self.all_decls() {
            let d = p.decl(id);
            if d.kind != DeclKind::Function
                || d.live != Live::Always
                || !d.templates.is_empty()
                || d.arguments.is_some()
                || d.constraint.is_some()
                || d.flags.has(Flags::SPECIALIZED)
                || !matches!(p.scope_of(d.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            {
                continue;
            }
            let head = self.head_of(d);
            let start = head.checked_sub(1).map_or(0, |k| tokens.get(k).end);
            let Some(gap) = tokens.source.get(start as usize..tokens.get(head).at as usize) else { continue };
            if gap.contains("[[") && read(gap, start).iter().any(|a| a.name == "noreturn" && a.operand.is_none()) {
                functions.insert(id);
            }
        }
        functions
    }
}

pub(super) fn check(typer: &mut Typer) {
    if memchr::memmem::find(typer.program.tokens.source.as_bytes(), b"[[").is_none() {
        return;
    }
    let mut end = 0;
    let mut offsets: HashMap<DeclId, i64> = HashMap::default();
    let mut decls: Vec<(u32, DeclId)> = typer.all_decls().map(|id| (typer.program.decl(id).at, id)).collect();
    decls.sort_unstable();
    for k in 0..=typer.program.tokens.len() {
        let token = typer.program.tokens.get(k);
        let gap = typer.program.tokens.source.get(end as usize..token.at as usize).unwrap_or("");
        if gap.contains("[[") {
            let list = read(gap, end);
            if k > 0 && matches!(typer.program.tokens.name(k - 1), Some(Symbol::STRUCT | Symbol::CLASS)) {
                let is_wrong = |one: &&Attribute| {
                    one.name == "align" && one.operand.as_ref().is_some_and(|text| is_calculated(typer, text.trim()))
                };
                if let Some(at) = list.iter().find(is_wrong).map(|one| one.at) {
                    let name = typer.program.tokens.names.add("align");
                    typer.refuse_name(at, &NUMBER_WANTED, name);
                }
            }
            let starts = k == 0
                || [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| typer.program.tokens.is(k - 1, op));
            let is_first = k > 1
                && typer.program.tokens.is(k - 1, Op::Colon)
                && matches!(
                    typer.program.tokens.name(k - 2),
                    Some(Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED)
                );
            if let Some(target) = target(typer, &decls, k).filter(|_| starts || is_first) {
                for one in &list {
                    if starts {
                        attribute(typer, one, target);
                    } else if let Target::Field(id) = target {
                        let member = typer.program.decl(id);
                        let scope = typer.program.scope_of(member.scope);
                        if scope.owner.is_some_and(|id| typer.is_plain_class(id)) && unknown_name(one) {
                            attribute(typer, one, target);
                        }
                    }
                }
                let offset = list.iter().find(|one| matches!(target, Target::Field(_)) && one.name == "offset");
                if let Some(offset) = offset.and_then(|one| whole_number(one.operand.as_ref()?.trim())) {
                    if let Some(&(_, id)) = decls.get(decls.partition_point(|&(one, _)| one <= token.at)) {
                        offsets.insert(id, offset);
                    }
                }
            }
        }
        end = token.end;
    }
    let mut classes: Vec<DeclId> =
        offsets.keys().filter_map(|&id| typer.program.scope_of(typer.program.decl(id).scope).owner).collect();
    classes.sort_unstable();
    classes.dedup();
    for class in classes {
        overlaps(typer, class, &offsets);
    }
}

pub(super) fn formed_layout(typer: &mut Typer, class: DeclId, object: DeclId) {
    let Some(inner) = typer.program.decl(class).inner else { return };
    let Some(param) = typer.program.list(typer.program.decl(class).templates).next() else { return };
    let at = typer.program.decl(object).at;
    let mut placed = std::collections::BTreeMap::new();
    for id in typer.members_of(class) {
        let p = &typer.program;
        let field = *p.decl(id);
        let k = typer.token_of(&field);
        if field.kind != DeclKind::Field
            || field.scope != inner
            || field.flags != Flags::default()
            || k < 2
            || field.init != Init::None
            || !p.tokens.is(k + 1, Op::Semicolon)
            || !(p.tokens.is(k - 2, Op::OpenBrace) || p.tokens.is(k - 2, Op::Semicolon))
        {
            return;
        }
        let Some(n) = p.tokens.name(k - 1).and_then(|name| formation::scalar(p, name)) else {
            return;
        };
        let start = p.tokens.get(k - 2).end;
        let Some(gap) = p.tokens.source.get(start as usize..p.tokens.get(k - 1).at as usize) else { return };
        if !gap.trim_start().starts_with("[[") || !gap.trim_end().ends_with("]]") || gap.contains('/') {
            return;
        }
        let attributes = read(gap, start);
        let [one] = attributes.as_slice() else { return };
        if !matches!(one.name.as_str(), "offset" | "align") {
            return;
        }
        let Some(operand) = one.operand.as_deref().map(str::trim) else { return };
        let parameter = p.decl(param);
        if parameter.kind == DeclKind::ValueParameter
            && p.tokens.names.text(parameter.name) == operand
            && p.scope_of(inner).named(parameter.name).next().is_none()
        {
            let name = typer.program.tokens.names.add(&one.name);
            formation::use_site(typer, at, &LAYOUT_PARAMETER, Parts { names: [field.name, name], ..Parts::default() });
            return;
        }
        if one.name != "offset" {
            return;
        }
        let Some(offset) = whole_number(operand).filter(|&v| v >= 0) else { return };
        let Some((size, _)) = layout(typer, QTy::number(n), 0) else { return };
        let Some(end) = offset.checked_add(size) else { return };
        if let Some((_, &(until, other))) = placed.range(..end).next_back() {
            if offset < until {
                formation::use_site(
                    typer,
                    at,
                    &OVERLAPS,
                    Parts { names: [field.name, other], numbers: [offset, 0], ..Parts::default() },
                );
                return;
            }
        }
        placed.insert(offset, (end, field.name));
    }
}

fn is_calculated(typer: &Typer, operand: &str) -> bool {
    let in_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let is_digit = |c: char| c.is_ascii_digit();
    let is_plain = operand.starts_with(is_digit) && operand.chars().all(in_word);
    if operand.is_empty() || is_plain || operand.starts_with('+') || operand.contains(['\'', '"']) {
        return false;
    }
    let names = operand.split(|c| !in_word(c)).filter(|word| !word.is_empty() && !word.starts_with(is_digit));
    let program = &typer.program;
    names.into_iter().all(|word| {
        let Some(name) = program.tokens.names.find(word) else { return false };
        let mut kinds = program.decls.iter().filter(|decl| decl.name == name).map(|decl| decl.kind).peekable();
        let is_known = name.is_reserved() || kinds.peek().is_some();
        is_known && kinds.all(|kind| !matches!(kind, DeclKind::TypeParameter | DeclKind::ValueParameter))
    })
}

fn whole_number(text: &str) -> Option<i64> {
    let digits = text.trim_end_matches(['u', 'U', 'l', 'L']);
    match digits.get(..2) {
        Some("0x" | "0X") => i64::from_str_radix(&digits[2..], 16).ok(),
        Some("0b" | "0B") => i64::from_str_radix(&digits[2..], 2).ok(),
        _ if digits.starts_with('0') => i64::from_str_radix(digits, 8).ok(),
        _ => decimal(digits),
    }
}

fn explicit_base(typer: &mut Typer, class: DeclId, offsets: &HashMap<DeclId, i64>) -> Option<(i64, i64)> {
    let bases = typer.plain_bases(class)?;
    let &[base] = bases.as_slice() else { return None };
    if is_virtual(typer, class) || !typer.is_plain_class(base) || !has_plain_layout(typer, base) {
        return None;
    }
    let tokens = &typer.program.tokens;
    let name = typer.token_of(typer.program.decl(base));
    let start = name.checked_sub(2).map_or(0, |k| tokens.get(k).end);
    let open = tokens.get(name + 1);
    if !tokens.is(name + 1, Op::OpenBrace)
        || !matches!(tokens.name(name.checked_sub(1)?), Some(Symbol::CLASS | Symbol::STRUCT))
        || tokens.source.get(start as usize..open.at as usize)?.contains("[[")
    {
        return None;
    }
    let (mut end, mut widest) = (0, 1);
    for id in typer.members_of(base) {
        let decl = typer.program.decl(id);
        if decl.kind != DeclKind::Field || decl.flags.has(Flags::BIT_FIELD.with(Flags::STATIC)) {
            return None;
        }
        let offset = *offsets.get(&id)?;
        let ty = typer.declared(id);
        if !matches!(typer.types.kind(ty.id), TyKind::Number(_)) {
            return None;
        }
        let (size, align) = layout(typer, ty, 0)?;
        if offset < end || offset % align != 0 {
            return None;
        }
        end = offset.checked_add(size)?;
        widest = widest.max(align);
    }
    Some((end.checked_add(widest - 1)? / widest * widest, widest))
}

/// Where a field without an offset goes after a step back is not certain.
fn overlaps(typer: &mut Typer, class: DeclId, offsets: &HashMap<DeclId, i64>) {
    if !typer.is_plain_class(class) || !has_plain_members(typer, class) {
        return;
    }
    let mut placed: Vec<(Symbol, i64, i64)> = Vec::new();
    let mut end = 0;
    let has_table = is_virtual(typer, class);
    let Some((first, _)) = before_fields(typer, class, 0).or_else(|| explicit_base(typer, class, offsets)) else {
        return;
    };
    if first > 0 {
        placed.push((Symbol::NONE, 0, first));
        end = first;
    }
    for id in typer.members_of(class) {
        let decl = *typer.program.decl(id);
        if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
            continue;
        }
        let ty = typer.declared(id);
        let Some((size, align)) = extent(typer, ty, 0).filter(|_| !decl.flags.has(Flags::BIT_FIELD)) else { return };
        let start = match offsets.get(&id) {
            Some(&offset) => offset,
            None if placed.iter().any(|&(.., to)| to > end) => return,
            None => {
                let Some(next) = end.checked_add(align - 1) else { return };
                next / align * align
            }
        };
        let Some(next) = start.checked_add(size) else { return };
        end = next;
        let over = placed.iter().find(|&&(_, from, to)| start < to && from < end);
        if let Some(&(name, ..)) = over.filter(|_| offsets.contains_key(&id)) {
            let base = typer.plain_bases(class).unwrap_or_default().first().map(|&base| typer.program.decl(base).name);
            let kind = match (name, has_table) {
                (Symbol::NONE, true) => &OVERLAPS_TABLE,
                (Symbol::NONE, false) => &OVERLAPS_BASE,
                _ => &OVERLAPS,
            };
            let names = [decl.name, if name == Symbol::NONE { base.unwrap_or(name) } else { name }];
            typer.refuse_member(&decl, decl.at, kind, Parts { names, numbers: [start, 0], ..Parts::default() });
            return;
        }
        placed.push((decl.name, start, end));
    }
}

fn is_virtual(typer: &Typer, class: DeclId) -> bool {
    typer.members_of(class).iter().any(|&id| typer.program.decl(id).flags.has(Flags::VIRTUAL))
}

fn has_plain_members(typer: &Typer, class: DeclId) -> bool {
    !typer.program.decl(class).flags.has(Flags::UNION)
        && !typer.program.bases_of(class).iter().any(|base| base.is_virtual)
        && typer.unnamed_unions(class).is_empty()
        && typer
            .members_of(class)
            .iter()
            .all(|&id| !matches!(typer.program.decl(id).kind, DeclKind::Unsure | DeclKind::Using))
}

fn before_fields(typer: &mut Typer, class: DeclId, depth: u32) -> Option<(i64, i64)> {
    let bases = typer.plain_bases(class)?;
    if bases.is_empty() {
        return Some(if is_virtual(typer, class) { (8, 8) } else { (0, 1) });
    }
    if is_virtual(typer, class) {
        return None;
    }
    let (mut end, mut widest) = (0, 1);
    for base in bases {
        let ty = typer.type_of_class(base);
        let (size, align) = extent(typer, ty, depth + 1)?;
        end = (end + align - 1) / align * align + size;
        widest = widest.max(align);
    }
    Some((end, widest))
}

const EXTENTS: &[(&str, i64, i64)] = &[
    ("color", 4, 1),
    ("mat4", 128, 8),
    ("quat", 32, 8),
    ("std::shared_ptr", 16, 8),
    ("std::string", 24, 8),
    ("std::unique_ptr", 16, 8),
    ("std::vector", 24, 8),
    ("vec2", 16, 8),
    ("vec3", 24, 8),
    ("vec4", 32, 8),
];

fn extent(typer: &mut Typer, ty: QTy, depth: u32) -> Option<(i64, i64)> {
    match typer.types.kind(ty.id) {
        TyKind::Array(element, Some(count)) => {
            let (size, align) = extent(typer, element, depth + 1)?;
            Some((size.checked_mul(i64::try_from(count).ok()?)?, align))
        }
        TyKind::Enum(Owner::Script(id)) => match typer.program.decl(id).ty {
            Some(of) => {
                let of = typer.resolve(of);
                layout(typer, of, depth)
            }
            None => Some((4, 4)),
        },
        TyKind::Class(Owner::Library(k), _) => {
            let name = typer.library.type_name(k);
            EXTENTS.iter().find(|one| one.0 == name).map(|&(_, size, align)| (size, align))
        }
        TyKind::Class(..) => {
            let class = typer.plain_class(ty).filter(|&class| depth < 8 && typer.is_plain_class(class))?;
            if !has_plain_members(typer, class) || is_marked(typer, class) {
                return None;
            }
            let (mut end, mut widest) = before_fields(typer, class, depth + 1)?;
            for id in typer.members_of(class) {
                let decl = *typer.program.decl(id);
                if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
                    continue;
                }
                let ty = typer.declared(id);
                let (size, align) = extent(typer, ty, depth + 1).filter(|_| !decl.flags.has(Flags::BIT_FIELD))?;
                end = (end + align - 1) / align * align + size;
                widest = widest.max(align);
            }
            Some(((end + widest - 1) / widest * widest, widest))
        }
        _ => layout(typer, ty, depth),
    }
}

fn has_plain_layout(typer: &Typer, class: DeclId) -> bool {
    let decl = typer.program.decl(class);
    typer.program.bases_of(class).is_empty()
        && !decl.flags.has(Flags::UNION)
        && typer.unnamed_unions(class).is_empty()
        && typer.members_of(class).iter().all(|&id| {
            let member = typer.program.decl(id);
            !member.flags.has(Flags::VIRTUAL) && !matches!(member.kind, DeclKind::Unsure | DeclKind::Using)
        })
}

pub(super) fn layout(typer: &mut Typer, ty: QTy, depth: u32) -> Option<(i64, i64)> {
    match typer.types.kind(ty.id) {
        TyKind::Pointer(_) => Some((8, 8)),
        TyKind::Array(element, Some(count)) => {
            let (size, align) = layout(typer, element, depth + 1)?;
            Some((size.checked_mul(i64::try_from(count).ok()?)?, align))
        }
        TyKind::Number(number) => {
            let size = i64::from(number.bits()).max(8) / 8;
            Some((size, size))
        }
        TyKind::Class(..) => {
            let class = typer.plain_class(ty).filter(|&class| depth < 8 && typer.is_plain_class(class))?;
            let head = typer.program.tokens.at_offset(typer.program.decl(class).at);
            let plain_head =
                matches!(typer.program.tokens.name(head.checked_sub(1)?), Some(Symbol::STRUCT | Symbol::CLASS));
            if !plain_head || !has_plain_layout(typer, class) || is_marked(typer, class) {
                return None;
            }
            let (mut end, mut widest) = (0, 1);
            for id in typer.members_of(class) {
                let decl = *typer.program.decl(id);
                if decl.kind != DeclKind::Field || decl.flags.has(Flags::STATIC) {
                    continue;
                }
                let ty = typer.declared(id);
                let (size, align) = layout(typer, ty, depth + 1).filter(|_| !decl.flags.has(Flags::BIT_FIELD))?;
                if end % align != 0 {
                    return None;
                }
                end += size;
                widest = widest.max(align);
            }
            (end > 0 && end % widest == 0).then_some((end, widest))
        }
        _ => None,
    }
}

fn is_marked(typer: &Typer, class: DeclId) -> bool {
    let tokens = &typer.program.tokens;
    let name = tokens.at_offset(typer.program.decl(class).at);
    let inherited =
        tokens.is(name + 1, Op::Colon) && tokens.name(name + 2).is_some() && tokens.is(name + 3, Op::OpenBrace);
    let Some(end) = tokens.partner(name + if inherited { 3 } else { 1 }) else { return true };
    let start = name.checked_sub(2).map_or(0, |before| tokens.get(before).at);
    let text = tokens.source.get(start as usize..tokens.get(end).end as usize).unwrap_or("[[");
    text.contains("[[") || text.contains("alignas")
}

fn read(gap: &str, start: u32) -> Vec<Attribute> {
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(open) = gap[from..].find("[[") {
        let inside = from + open + 2;
        let Some(length) = gap[inside..].find("]]") else { break };
        let text = &gap[inside..inside + length];
        from = inside + length + 2;
        let trimmed = text.trim();
        let name: String =
            trimmed.chars().take_while(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | ':')).collect();
        let rest = trimmed[name.len()..].trim();
        let operand = rest.strip_prefix('(').and_then(|rest| rest.strip_suffix(')'));
        if !name.is_empty() && (rest.is_empty() || operand.is_some()) {
            out.push(Attribute { at: start + inside as u32, name, operand: operand.map(str::to_string) });
        }
    }
    out
}

fn target(typer: &Typer, decls: &[(u32, DeclId)], start: u32) -> Option<Target> {
    let tokens = &typer.program.tokens;
    let mut k = start;
    match tokens.name(k)? {
        Symbol::STRUCT | Symbol::CLASS => return Some(Target::Class),
        Symbol::ENUM => return Some(Target::Enum),
        Symbol::UNION => return Some(Target::Union),
        Symbol::NAMESPACE | Symbol::USING | Symbol::TYPEDEF | Symbol::TEMPLATE => return None,
        word if tokens.names.text(word) == "interface" => return None,
        _ => {}
    }
    let first = tokens.get(start).at;
    loop {
        match tokens.get(k).kind {
            TokenKind::Op(Op::Semicolon | Op::OpenBrace | Op::Assign | Op::Colon) | TokenKind::End => return None,
            TokenKind::Name(_) => {
                let at = tokens.get(k).at;
                let next = tokens.get(k + 1).kind;
                let ends = matches!(
                    next,
                    TokenKind::Op(
                        Op::OpenParen
                            | Op::Semicolon
                            | Op::Assign
                            | Op::OpenBracket
                            | Op::Comma
                            | Op::OpenBrace
                            | Op::Colon
                    )
                );
                if ends && at > first {
                    return kind_at(typer, decls, at);
                }
            }
            _ => {}
        }
        k += 1;
    }
}

fn kind_at(typer: &Typer, decls: &[(u32, DeclId)], at: u32) -> Option<Target> {
    let (_, id) = decls.get(decls.partition_point(|&(one, _)| one < at)).filter(|(one, _)| *one == at)?;
    let decl = typer.program.decl(*id);
    let scope = typer.program.scope_of(decl.scope).kind;
    Some(match decl.kind {
        DeclKind::Function => Target::Function(*id),
        DeclKind::Field => Target::Field(*id),
        DeclKind::Variable if matches!(scope, ScopeKind::File | ScopeKind::Namespace) => Target::Variable,
        DeclKind::Variable if scope == ScopeKind::Block => Target::Statement,
        _ => return None,
    })
}

pub(super) fn specialized_field(typer: &Typer, member: &Decl) -> Option<LocalCheck> {
    let program = &typer.program;
    let scope = program.scope_of(member.scope);
    let owner = program.decl(scope.owner?);
    if member.kind == DeclKind::Field
        && program.extent == Extent::Whole
        && program.stuck.is_empty()
        && !scope.unsure
        && owner.scope == Program::FILE
        && owner.templates.is_empty()
        && owner.flags.has(Flags::SPECIALIZED)
    {
        return Some(LocalCheck::Declaration { part: LocalPart::FieldAttribute, made: Some(scope.local_object?) });
    }
    None
}

fn unknown_name(one: &Attribute) -> bool {
    one.operand.is_none() && ![PLAIN, CLASS, FIELD, FUNCTION].iter().any(|names| names.contains(&one.name.as_str()))
}

fn attribute(typer: &mut Typer, one: &Attribute, target: Target) {
    let (names, word) = match target {
        Target::Class => (CLASS, "a class"),
        Target::Union => (CLASS, "a union"),
        Target::Enum => (&[][..], "an enum"),
        Target::Statement => (&[][..], "a statement"),
        Target::Function(_) => (FUNCTION, "a function"),
        Target::Field(_) => (FIELD, "a field"),
        Target::Variable => (&[][..], "a variable"),
    };
    let name = typer.program.tokens.names.add(&one.name);
    let word = typer.program.tokens.names.add(word);
    let both = Parts { names: [name, word], ..Parts::default() };
    let text = one.name.as_str();
    let known = PLAIN.contains(&text)
        || matches!(target, Target::Enum | Target::Statement)
            && [CLASS, FUNCTION, FIELD].iter().any(|names| names.contains(&text))
        || target == Target::Enum && text.contains(':');
    let on_object = target == Target::Variable && matches!(text, "align" | "offset" | "reflect")
        || matches!(target, Target::Enum | Target::Statement) && text == "align";
    if on_object || text == "packed" && matches!(target, Target::Variable | Target::Enum | Target::Statement) {
        return typer.refuse(one.at, &LAYOUT, both);
    }
    if known
        || target == Target::Variable
            && text != "inline"
            && [CLASS, FUNCTION, FIELD].iter().any(|names| names.contains(&text))
    {
        return;
    }
    if !names.contains(&text) {
        if let Target::Field(id) | Target::Function(id) = target {
            let member = *typer.program.decl(id);
            if unknown_name(one)
                && member.templates.is_empty()
                && member.arguments.is_none()
                && !member.flags.has(Flags::FRIEND)
                && !typer.is_qualified(&member)
                && typer.token_of(&member) == typer.program.tokens.at_offset(one.at) + 1
            {
                let before = typer.reports.len();
                typer.refuse_member(&member, one.at, &UNKNOWN, both);
                if let Some(check) = specialized_field(typer, &member) {
                    if let Some(report) = typer.reports.get_mut(before) {
                        report.local = Some(check);
                    }
                }
                return;
            }
        }
        return typer.refuse(one.at, &UNKNOWN, both);
    }
    let bare: &[&str] = match target {
        Target::Class => &["packed", "no_vtable", "reflect", "serialize"],
        Target::Union => &["packed"],
        Target::Function(_) => &["inline", "noinline", "noopt"],
        _ => &[],
    };
    if bare.contains(&text) && one.operand.is_some() {
        let kind = if matches!(target, Target::Function(_)) { &FUNCTION_NO_OPERAND } else { &NO_OPERAND };
        return typer.refuse(one.at, kind, both);
    }
    let takes_number = target == Target::Class && text == "align"
        || matches!(target, Target::Field(_)) && matches!(text, "align" | "offset");
    if !takes_number {
        return;
    }
    let layout = |typer: &mut Typer, kind, parts| match target {
        Target::Field(id) => {
            let field = *typer.program.decl(id);
            typer.refuse_member(&field, one.at, kind, parts);
        }
        _ => typer.refuse(one.at, kind, parts),
    };
    let Some(operand) = one.operand.as_deref().map(str::trim) else {
        return layout(typer, &OPERAND, both);
    };
    let field = matches!(target, Target::Field(_));
    if field && operand.is_empty() {
        return layout(typer, &OPERAND, both);
    }
    let signed = text == "offset" && operand.strip_prefix('+').and_then(|s| decimal(s.trim_start())).is_some();
    if field && signed || is_calculated(typer, operand) {
        return typer.refuse(one.at, &NUMBER_WANTED, both);
    }
    if text == "offset" {
        return;
    }
    let number = decimal(operand).or_else(|| {
        if field
            && operand.contains('\'')
            && operand.split('\'').all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()))
        {
            decimal(&operand.replace('\'', ""))
        } else {
            None
        }
    });
    let is_wrong = |number: i64| number == 0 || number & (number - 1) != 0 || number > 4096;
    if let Some(number) = number.filter(|&number| number >= 0 && is_wrong(number)) {
        layout(typer, &ALIGNMENT, Parts { numbers: [number, 0], ..Parts::default() });
    }
}

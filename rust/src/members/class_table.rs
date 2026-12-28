use std::borrow::Cow;

use super::patterns::{BASE_SPEC, NOT_A_MEMBER, POINTER_FIELD, SPECIALIZATION_BODY, TYPEDEF_ALIAS, TYPE_ALIAS};
use super::text::find_word;
use crate::base::{
    byte_at, further_names, is_space, split_statements, trim_space, trim_space_start, without_spaces, HashMap, HashSet,
    Unit, ACCESS_LABEL, BLOCK_DECL_WORDS, PARAM_DECL, TEMPLATE_HEAD, TYPE_BODY,
};
use crate::decl::type_definition_counts;
use crate::flow::{first_word, head_params, paren_end, split_params};

pub type ClassId = usize;

#[derive(Clone, Copy, Debug)]
pub struct Method<'u> {
    pub params: &'u str,
    pub at: usize,
}

#[derive(Debug, Default)]
pub struct Member<'u> {
    pub is_method: bool,
    pub is_field: bool,
    pub field_type: Option<&'u str>,
    pub methods: Vec<Method<'u>>,
    pub public: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Base {
    pub class: ClassId,
    pub is_virtual: bool,
    pub public: bool,
}

#[derive(Debug)]
pub struct Class<'u> {
    pub key: Cow<'u, str>,
    pub members: HashMap<&'u str, Member<'u>>,
    pub bases: Vec<Base>,
    pub complete: bool,
}

#[derive(Debug, Default)]
pub struct ClassTable<'u> {
    classes: Vec<Class<'u>>,
    ids: HashMap<Cow<'u, str>, ClassId>,
}

impl<'u> ClassTable<'u> {
    pub fn id(&self, key: &str) -> Option<ClassId> {
        self.ids.get(key).copied()
    }

    pub fn class(&self, id: ClassId) -> &Class<'u> {
        &self.classes[id]
    }

    pub fn classes(&self) -> &[Class<'u>] {
        &self.classes
    }
}

pub fn pointer_field(text: &str) -> Option<((usize, usize), usize)> {
    let found = POINTER_FIELD.match_(text)?;
    Some((found.span(1)?, found.end()))
}

fn is_special(part: &str, name: &str) -> bool {
    let mut at = part;
    loop {
        let bare = trim_space_start(at.strip_prefix('~').unwrap_or(at));
        if bare.strip_prefix(name).is_some_and(|rest| trim_space_start(rest).starts_with('(')) {
            return true;
        }
        let word = ["explicit", "constexpr", "inline", "virtual"].iter().find_map(|word| at.strip_prefix(word));
        match word {
            Some(rest) if rest.starts_with(is_space) => at = trim_space_start(rest),
            _ => break,
        }
    }
    let head = part.find(['(', ')', '{', '}']).unwrap_or(part.len());
    find_word(part, "operator", 0, head).is_some()
}

struct Head<'u> {
    key: Cow<'u, str>,
    name: &'u str,
    end: usize,
    bases: &'u str,
}

pub fn class_table(unit: &Unit) -> ClassTable<'_> {
    let text = unit.text.as_str();
    let counts = type_definition_counts(text);
    let mut table = ClassTable::default();
    let (mut templates, mut partial) = (HashSet::default(), HashSet::default());
    let mut raw = Vec::new();
    for (offset, statement) in unit.statements() {
        let mut head = trim_space_start(statement);
        let template = TEMPLATE_HEAD.match_(head);
        if let Some(template) = &template {
            head = trim_space_start(&head[template.end()..]);
        }
        let found = if let Some(spec) = SPECIALIZATION_BODY.match_(head) {
            let name = spec.get(1).unwrap_or("");
            if !template.is_some_and(|template| trim_space(&template[1]).is_empty()) {
                partial.insert(name);
                continue;
            }
            let key = format!("{name}<{}>", without_spaces(&spec[2])).into();
            Head { key, name, end: spec.end(), bases: spec.get(3).unwrap_or("") }
        } else {
            let Some(body) = TYPE_BODY.match_(head) else { continue };
            let (name, end) = (body.get(1).unwrap_or(""), body.end());
            if counts.get(name) != Some(&1) {
                continue;
            }
            if template.is_some() {
                templates.insert(name);
            }
            let bases = head[..end - 1].split_once(':').map_or("", |(_, bases)| bases);
            Head { key: name.into(), name, end, bases }
        };
        if let Some(id) = table.id(&found.key) {
            table.classes[id].complete = false;
            continue;
        }
        let public = first_word(head) == "struct";
        raw.push((public, found.bases.trim_start_matches(':')));
        let body_at = offset + statement.len() - head.len() + found.end;
        let last = head.chars().next_back().map_or(0, char::len_utf8);
        let body = head.get(found.end..head.len() - last).unwrap_or("");
        let (members, complete) = read_body(body, body_at, found.name, public);
        table.ids.insert(found.key.clone(), table.classes.len());
        table.classes.push(Class { key: found.key, members, bases: Vec::new(), complete });
    }
    let aliases = class_aliases(text, &table);
    for (id, (public, clause)) in raw.into_iter().enumerate() {
        if trim_space(clause).is_empty() {
            continue;
        }
        for part in split_params(clause, true, false) {
            match read_base(trim_space(part), public, &table, &aliases, &templates, &partial) {
                Some(base) => table.classes[id].bases.push(base),
                None => table.classes[id].complete = false,
            }
        }
    }
    table
}

fn read_body<'u>(body: &'u str, body_at: usize, class: &str, mut public: bool) -> (HashMap<&'u str, Member<'u>>, bool) {
    let mut members: HashMap<&str, Member> = HashMap::default();
    let mut complete = true;
    for (part_at, statement) in split_statements(body) {
        let at = body_at + part_at + statement.len() - trim_space_start(statement).len();
        let mut part = trim_space(statement);
        while let Some(access) = ACCESS_LABEL.match_(part) {
            public = part.starts_with("public");
            part = trim_space_start(&part[access.end()..]);
        }
        let word = first_word(part);
        if part.is_empty()
            || is_special(part, class)
            || NOT_A_MEMBER.match_(part).is_some()
            || matches!(word, "struct" | "class") && part.ends_with('}')
        {
            continue;
        }
        if let Some((name, params)) = head_params(part) {
            let member = members.entry(name).or_default();
            member.is_method = true;
            member.methods.push(Method { params, at });
            member.public |= public;
            continue;
        }
        let field = if BLOCK_DECL_WORDS.contains(word) || matches!(word, "using" | "friend") {
            None
        } else {
            PARAM_DECL.match_(part)
        };
        if let Some(field) = field {
            let names: Vec<&str> = field.name("name").into_iter().chain(further_names(part, field.end())).collect();
            let plain = field.name("indirect").is_none() && byte_at(part, field.end()) != b'[' && names.len() == 1;
            let field_type = field.name("type").filter(|_| plain);
            for name in names {
                let member = members.entry(name).or_default();
                member.is_field = true;
                member.field_type = field_type;
                member.public |= public;
            }
        } else if let Some(((start, end), args)) = pointer_field(part) {
            let args = &part[args..];
            let member = members.entry(&part[start..end]).or_default();
            member.is_field = true;
            member.field_type = None;
            member.methods.push(Method { params: &args[..paren_end(args, 0)], at });
            member.public |= public;
        } else {
            complete = false;
        }
    }
    (members, complete)
}

fn class_aliases<'u>(text: &'u str, table: &ClassTable) -> HashMap<&'u str, &'u str> {
    let mut found: HashMap<&str, Option<&str>> = HashMap::default();
    for (pattern, name, target) in [(&TYPE_ALIAS, 1, 2), (&TYPEDEF_ALIAS, 2, 1)] {
        for m in pattern.find_iter(text) {
            if let (Some(name), Some(target)) = (m.get(name), m.get(target)) {
                found.entry(name).and_modify(|old| *old = None).or_insert(Some(target));
            }
        }
    }
    found
        .into_iter()
        .filter(|(name, _)| table.id(name).is_none())
        .filter_map(|(name, target)| Some((name, target?)))
        .collect()
}

fn read_base(
    part: &str,
    public: bool,
    table: &ClassTable,
    aliases: &HashMap<&str, &str>,
    templates: &HashSet<&str>,
    partial: &HashSet<&str>,
) -> Option<Base> {
    let base = BASE_SPEC.fullmatch(part)?;
    let mut name = base.get(4)?;
    let mut args = base.get(5).unwrap_or("");
    let mut met = HashSet::default();
    while let Some(target) = aliases.get(name).filter(|_| args.is_empty()) {
        if !met.insert(name) {
            break;
        }
        let alias = BASE_SPEC.fullmatch(target)?;
        name = alias.get(4)?;
        args = alias.get(5).unwrap_or("");
    }
    let args = without_spaces(args);
    let special = if args.is_empty() { None } else { table.id(&format!("{name}{args}")) };
    let class = match special {
        Some(id) => id,
        None if args.is_empty() == templates.contains(name) || partial.contains(name) => return None,
        None => table.id(name)?,
    };
    let access = base.get(2).map(trim_space);
    Some(Base {
        class,
        is_virtual: base.get(1).is_some() || base.get(3).is_some(),
        public: access.map_or(public, |access| access == "public"),
    })
}

use super::catalog::{FUNCTIONS, HOST_NAMES, METHODS, NAMESPACES, TERMINALS, TYPES};

pub type Arity = (usize, Option<usize>);

pub struct Function {
    pub name: &'static str,
    pub ranges: &'static [Arity],
    pub result: Option<&'static str>,
    pub source: Source,
    pub overloads: &'static [Overload],
}

pub struct Method {
    pub owner: &'static str,
    pub name: &'static str,
    pub ranges: &'static [Arity],
    pub result: Option<&'static str>,
    pub source: Source,
    pub overloads: &'static [Overload],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Source {
    Enma,
    Perception,
    Both,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Form {
    Value,
    Reference,
    Rvalue,
    Pointer,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypeUse {
    pub name: &'static str,
    pub constant: bool,
    pub form: Form,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Param {
    pub name: &'static str,
    pub kind: TypeUse,
    pub default: bool,
}

pub struct Overload {
    pub templates: &'static [&'static str],
    pub params: &'static [Param],
    pub variadic: bool,
    pub constant: bool,
    pub result: TypeUse,
}

pub struct HostType {
    pub name: &'static str,
    pub reserved: bool,
    pub in_catalog: bool,
    pub all_methods: bool,
    pub all_fields: bool,
    pub fields: &'static [Value],
    pub enumerators: &'static [&'static str],
}

pub struct Namespace {
    pub name: &'static str,
    pub complete: bool,
    pub constants: &'static [Value],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Value {
    pub name: &'static str,
    pub kind: TypeUse,
}

impl Source {
    pub fn is_enma(self) -> bool {
        self != Source::Perception
    }

    pub fn is_perception(self) -> bool {
        self != Source::Enma
    }
}

fn find<T>(table: &'static [T], name: &str, key: fn(&T) -> &'static str) -> Option<&'static T> {
    table.binary_search_by(|item| key(item).cmp(name)).ok().map(|k| &table[k])
}

pub fn function(name: &str) -> Option<&'static Function> {
    find(FUNCTIONS, name, |one| one.name)
}

pub fn method(owner: &str, name: &str) -> Option<&'static Method> {
    let k = METHODS.binary_search_by(|one| (one.owner, one.name).cmp(&(owner, name))).ok()?;
    Some(&METHODS[k])
}

pub fn host_type(name: &str) -> Option<&'static HostType> {
    find(TYPES, name, |one| one.name)
}

pub fn has_methods(owner: &str) -> bool {
    let k = METHODS.partition_point(|one| one.owner < owner);
    METHODS.get(k).is_some_and(|one| one.owner == owner)
}

pub fn is_host_name(name: &str) -> bool {
    HOST_NAMES.binary_search(&name).is_ok()
}

pub fn is_perception_type(name: &str) -> bool {
    host_type(name).is_some_and(|one| one.reserved)
}

pub fn is_api_type(name: &str) -> bool {
    host_type(name).is_some_and(|one| one.in_catalog)
}

pub(super) fn is_terminal(name: &str) -> bool {
    TERMINALS.binary_search(&name).is_ok()
}

pub(super) fn is_namespace(name: &str) -> bool {
    NAMESPACES.iter().any(|one| one.name == name || one.name.split("::").any(|part| part == name))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tables_are_sorted_without_duplicates() {
        assert!(FUNCTIONS.is_sorted_by(|a, b| a.name < b.name));
        assert!(METHODS.is_sorted_by(|a, b| (a.owner, a.name) < (b.owner, b.name)));
        assert!(TYPES.is_sorted_by(|a, b| a.name < b.name));
        assert!(NAMESPACES.is_sorted_by(|a, b| a.name < b.name));
        assert!(HOST_NAMES.is_sorted_by(|a, b| a < b));
        assert!(TERMINALS.is_sorted_by(|a, b| a < b));
    }

    #[test]
    fn looks_up_entries() {
        assert_eq!(function("std::clamp").map(|one| one.ranges), Some(&[(3, Some(4))][..]));
        assert_eq!(function("print").map(|one| one.source), Some(Source::Both));
        assert_eq!(method("sound_t", "play").and_then(|one| one.result), Some("sound_inst_t"));
        assert!(method("sound_t", "pla").is_none() && function("").is_none());
        assert!(has_methods("cpu_t") && !has_methods("cpu") && !has_methods("zzz"));
        assert!(is_perception_type("ui_anchor") && !is_api_type("ui_anchor") && is_api_type("uc_prot"));
    }
}

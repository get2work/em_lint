use super::table::{Arity, Function, HostType, Method, Namespace, Overload, Source, Value};

type Names = &'static [&'static str];

pub const fn f(
    name: &'static str,
    ranges: &'static [Arity],
    result: Option<&'static str>,
    source: Source,
    overloads: &'static [Overload],
) -> Function {
    Function { name, ranges, result, source, overloads }
}

pub const fn m(
    owner: &'static str,
    name: &'static str,
    ranges: &'static [Arity],
    result: Option<&'static str>,
    source: Source,
    overloads: &'static [Overload],
) -> Method {
    Method { owner, name, ranges, result, source, overloads }
}

pub const fn h(
    name: &'static str,
    reserved: bool,
    in_catalog: bool,
    all_methods: bool,
    all_fields: bool,
    fields: &'static [Value],
    enumerators: Names,
) -> HostType {
    HostType { name, reserved, in_catalog, all_methods, all_fields, fields, enumerators }
}

pub const fn n(name: &'static str, complete: bool, constants: &'static [Value]) -> Namespace {
    Namespace { name, complete, constants }
}

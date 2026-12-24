use std::collections::HashMap;
use std::rc::Rc;

use super::*;
use crate::deep_sem::{DFunction, DMatch, DValue, StructTable, Ty};

type Values = crate::base::HashMap<Ty, DValue>;

fn tys(items: &[&str]) -> Rc<[Ty]> {
    items.iter().map(|&item| Ty::from(item)).collect()
}

fn values() -> Values {
    [
        ("i", DValue::new("int32", true, false)),
        ("k", DValue::new("int32", true, true)),
        ("p", DValue::new("int32*", true, false)),
        ("s", DValue::new("std::string", true, true)),
        ("v", DValue::new("std::vector<S>", true, false)),
    ]
    .into_iter()
    .map(|(name, value)| (Ty::from(name), value))
    .collect()
}

fn known(name: &str) -> bool {
    matches!(name, "S" | "Box")
}

fn infer(text: &str) -> DValue {
    let mut resolve = |name: &str, args: &[DValue], _: &[Ty]| {
        if name == "same" {
            args[0].clone()
        } else {
            DValue::unknown()
        }
    };
    deep_infer(text, &values(), &mut resolve, &known)
}

fn kinds(cases: &[(&str, &str)]) {
    for (text, kind) in cases {
        assert_eq!(infer(text).kind, *kind, "{text}");
    }
}

#[test]
fn numbers_take_the_narrowest_type() {
    kinds(&[
        ("2147483647", "int32"),
        ("2147483648", "int64"),
        ("0x80000000", "uint32"),
        ("0xffffffffffffffff", "uint64"),
        ("9223372036854775808", ""),
        ("18446744073709551615u", "uint64"),
        ("18446744073709551616u", ""),
        ("1ll", "int64"),
        ("1l", "int32"),
        ("1'000", "int32"),
        ("1''0", ""),
        ("08", ""),
        ("1.e5", "float64"),
        (".5f", "float32"),
        ("3.4028235e38f", "float32"),
        ("340282356779733661637539395458142568448.0f", ""),
        ("1e309", ""),
        ("0x1.fffffffffffff7p1023", "float64"),
        ("0x1.fffffffffffff8p1023", ""),
        ("0x0p99999999999999999999", "float64"),
        ("0x1p-99999999999999999999", "float64"),
        ("0xe+1", ""),
    ]);
}

#[test]
fn expressions_keep_kind_category_and_const() {
    kinds(&[
        ("i + 1.0f", "float32"),
        ("p + i", "int32*"),
        ("p - p", "int64"),
        ("p == 0", "bool"),
        ("i ? p : 0", ""),
        ("i ? 0 : p", ""),
        ("i ? p : p", "int32*"),
        ("s + \"x\"", "std::string"),
        ("(float)i / 2", "float32"),
        ("same<int>(p)", "int32*"),
        ("Box<int>(1)", "Box<int32>"),
        ("i < k", "bool"),
        ("v[0]", "S"),
        ("s.size()", "int64"),
        ("sizeof(int) >> 1", "uint64"),
        ("std::vector<std::vector<int>>()", "std::vector<std::vector<int32>>"),
        ("i +", ""),
        ("(i]", ""),
        ("s & 1", ""),
    ]);
    assert_eq!(infer("s[0]"), DValue::new("char", true, true));
    assert_eq!(infer("&k"), DValue::of("const int32*"));
    assert_eq!(infer("i++"), DValue::of("int32"));
    assert_eq!(infer("++i"), DValue::new("int32", true, false));
}

#[test]
fn nesting_beyond_the_budget_is_unknown() {
    let nested = |depth: usize| format!("{}i{}", "(".repeat(depth), ")".repeat(depth));
    assert_eq!(infer(&nested(48)).kind, "int32");
    assert_eq!(infer(&nested(49)).kind, "");
}

#[test]
fn assertions_are_proven_or_left_open() {
    let env: Values = values()
        .into_iter()
        .chain([
            (Ty::from("max"), DValue::new("uint64", true, true)),
            (Ty::from("ref"), DValue { decl_ref: Some("&"), ..DValue::new("int32", true, false) }),
        ])
        .collect();
    let constants: HashMap<Ty, i128> =
        [(Ty::from("max"), (1 << 64) - 1), (Ty::from("k"), -5), (Ty::from("wide"), 1 << 64)].into();
    let aliases: crate::base::HashMap<Ty, Ty> = [(Ty::from("Id"), Ty::from("int32"))].into_iter().collect();
    for (condition, want) in [
        ("max == 0xffffffffffffffff", Some(true)),
        ("k < 0", Some(true)),
        ("k < 0u", None),
        ("wide > 0", None),
        ("!(sizeof(Id) == 4), \"why\"", Some(false)),
        ("!1 == 0", None),
        ("sizeof(\"abc\") == 4", Some(true)),
        ("sizeof(R\"x(a\\n)x\") == 4", Some(true)),
        ("sizeof(void) == 1", None),
        ("010 == 8", Some(true)),
        ("std::is_same_v<decltype(ref), int&>", Some(true)),
        ("std::is_same_v<decltype(i), int&>", Some(false)),
        ("std::is_same_v<decltype((i)), int&>", Some(true)),
        ("same(1)", None),
    ] {
        let source = format!("static_assert({condition})");
        assert_eq!(deep_static_assert(&source, &env, &aliases, &known, &constants), want, "{condition}");
    }
}

#[test]
fn arguments_split_only_at_certain_commas() {
    for (text, want) in [
        ("", Some(vec![])),
        ("a, f(b, c)", Some(vec!["a", "f(b, c)"])),
        ("std::map<int, S>, 1", Some(vec!["std::map<int, S>", "1"])),
        ("a < b, c > d", Some(vec!["a < b", "c > d"])),
        ("a < b, c > (d)", None),
        ("a ? b : c, d", Some(vec!["a ? b : c", "d"])),
        ("a ? b, c : d", Some(vec!["a ? b, c : d"])),
        ("a,, b", None),
        ("a,", None),
        ("'\u{e9}', \"\u{e9},\" ", Some(vec!["'\u{e9}'", "\"\u{e9},\""])),
    ] {
        assert_eq!(deep_split(text), want, "{text}");
    }
}

fn function(templates: &[&str], params: &[&str], defaults: &[&str]) -> Rc<DFunction> {
    Rc::new(DFunction {
        name: Ty::of("f"),
        params: tys(params),
        names: tys(&["a", "b", "c"][..params.len()]),
        result: Ty::of("auto"),
        minimum: params.len(),
        variadic: false,
        templates: tys(templates),
        defaults: tys(defaults),
        body: (0, 0),
        offset: 0,
    })
}

fn instantiate(func: &Rc<DFunction>, args: &[DValue], explicit: &[&str]) -> String {
    match deep_instantiate(func, args, &tys(explicit)) {
        Deduced::Ok(found) => found.params.join("; "),
        Deduced::NoMatch(why) => why,
        Deduced::Unknown(why) => format!("unknown: {why}"),
    }
}

#[test]
fn templates_deduce_from_the_arguments() {
    let (value, name) = (DValue::of, |kind: &'static str| DValue::new(kind, true, false));
    let one = |param: &str, arg: DValue| instantiate(&function(&["T"], &[param], &[]), &[arg], &[]);
    assert_eq!(one("const T&", value("int32")), "const int32&");
    assert_eq!(one("T&&", name("S")), "S&");
    assert_eq!(one("T&", value("S")), "T& needs an lvalue");
    assert_eq!(one("std::vector<T>", name("std::vector<S*>")), "std::vector<S*>");
    assert_eq!(one("T*", name("int32")), "int32 does not match T*");
    assert_eq!(one("Box<T>", name("S")), "unknown: possible base or alias template");
    assert_eq!(one("const T&", value("const char*")), "unknown: possible array literal at a reference");
    let both = function(&["T"], &["T", "T"], &[]);
    let args = [value("int32"), value("float32")];
    assert_eq!(instantiate(&both, &args, &[]), "T deduced as both int32 and float32");
    assert_eq!(instantiate(&both, &args, &["double"]), "float64; float64");
    let defaulted = function(&["T", "U"], &["T", "U*"], &["", "Box<T>"]);
    assert_eq!(instantiate(&function(&["T", "U"], &["T"], &["", "T"]), &args[..1], &[]), "int32");
    assert_eq!(instantiate(&defaulted, &[value("S"), value("S*")], &[]), "S; S*");
}

#[test]
fn bodies_report_missing_members_once() {
    let fields = [("x", "int32"), ("next", "S*")];
    let fields = fields.into_iter().map(|(name, kind)| (Ty::from(name), Ty::from(kind))).collect();
    let structs: StructTable = [(Ty::from("S"), Rc::new(fields))].into_iter().collect();
    let check = |kind: &str, body: &str| {
        let func = function(&["T"], &["T"], &[]);
        let matched = DMatch { func, params: tys(&[kind]), result: Ty::EMPTY, bindings: Rc::from([]) };
        deep_validate_instance(&matched, body, &structs)
    };
    assert_eq!(check("S", "{ auto n = a.next; n->y; return n->y; }"), ["no member `y` on type `S`"]);
    assert_eq!(check("int32", "{ return a.x; }"), ["no member `x` on type `int32`"]);
    assert_eq!(check("S", "{ return a.x + a; }"), ["operator `+` is not defined for `int32` and `S`"]);
    assert_eq!(
        check("S", "{ auto \u{e9} = '\u{e9}'; auto e\u{e9} = a; return e\u{e9}.y; }"),
        ["no member `y` on type `S`"]
    );
    assert!(check("S", "{ if (a.y) return a.y; }").is_empty());
    assert!(check("S", "{ return f(a.y); }").is_empty());
}

fn rank(functions: &[Rc<DFunction>], params: &[&[&str]], args: &[DValue]) -> String {
    let matches: Vec<_> = functions
        .iter()
        .zip(params)
        .map(|(func, params)| DMatch {
            func: Rc::clone(func),
            params: tys(params),
            result: Ty::EMPTY,
            bindings: Rc::from([]),
        })
        .collect();
    match deep_rank(&matches, args) {
        Ranked::Ok(best) => best.to_string(),
        Ranked::NoMatch => "no match".to_string(),
        Ranked::Ambiguous => "ambiguous".to_string(),
        Ranked::Unknown => "unknown".to_string(),
    }
}

#[test]
fn the_unique_best_overload_wins() {
    let plain = |params: &[&[&str]], arg: DValue| {
        let functions: Vec<_> = params.iter().map(|params| function(&[], params, &[])).collect();
        rank(&functions, params, &[arg])
    };
    let name = |kind: &'static str| DValue::new(kind, true, false);
    assert_eq!(plain(&[&["int64"], &["int32"]], name("int8")), "1");
    assert_eq!(plain(&[&["int64"], &["float32"]], name("int8")), "ambiguous");
    assert_eq!(plain(&[&["const S&"], &["S&"]], name("S")), "1");
    assert_eq!(plain(&[&["const S&"], &["S&&"]], DValue::of("S")), "1");
    assert_eq!(plain(&[&["S"], &["S&"]], name("S")), "ambiguous");
    assert_eq!(plain(&[&["int32*"]], name("int32")), "no match");
    assert_eq!(plain(&[&["int32*"]], DValue::of("int32")), "unknown");
    assert_eq!(plain(&[&["std::vector<float32>"]], name("std::vector<int32>")), "no match");
    let general = function(&["T"], &["T"], &[]);
    let special = function(&["T"], &["std::vector<T>"], &[]);
    let exact: &[&str] = &["std::vector<int32>"];
    let arg = [name("std::vector<int32>")];
    assert_eq!(rank(&[general.clone(), special], &[exact, exact], &arg), "1");
    assert_eq!(rank(&[general.clone(), function(&[], exact, &[])], &[exact, exact], &arg), "1");
    assert_eq!(rank(&[general.clone(), general], &[exact, exact], &arg), "unknown");
}

#[test]
fn zero_literals() {
    for text in ["0", "0x0", "0b0", "0'0", "00u", "0LLu"] {
        assert!(dexpr_zero_match(text), "{text}");
    }
    for text in ["", "0x", "0''0", "0lul", "0f", "10"] {
        assert!(!dexpr_zero_match(text), "{text}");
    }
}

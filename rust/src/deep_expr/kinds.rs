use crate::deep_sem::{DValue, Ty};

pub(super) const NULL_TYPE: &str = "std::nullptr_t";

pub fn is_integer(kind: &str) -> bool {
    matches!(
        kind,
        "bool" | "char" | "wchar" | "int8" | "int16" | "int32" | "int64" | "uint8" | "uint16" | "uint32" | "uint64"
    )
}

pub(super) fn is_number(kind: &str) -> bool {
    is_integer(kind) || matches!(kind, "float32" | "float64")
}

pub(super) fn is_prelude_type(kind: &str) -> bool {
    is_number(kind)
        || matches!(
            kind,
            "void"
                | "aint8"
                | "aint16"
                | "aint32"
                | "aint64"
                | "std::nullptr_t"
                | "std::string"
                | "std::wstring"
                | "std::string_view"
                | "std::any"
        )
}

pub(super) fn is_container(name: &str) -> bool {
    name.strip_prefix("std::").is_some_and(|name| {
        matches!(
            name,
            "vector"
                | "array"
                | "deque"
                | "list"
                | "stack"
                | "queue"
                | "map"
                | "unordered_map"
                | "set"
                | "unordered_set"
        )
    })
}

pub(super) fn is_prelude_template(name: &str) -> bool {
    is_container(name)
        || name.strip_prefix("std::").is_some_and(|name| {
            matches!(
                name,
                "optional"
                    | "pair"
                    | "tuple"
                    | "variant"
                    | "unique_ptr"
                    | "shared_ptr"
                    | "weak_ptr"
                    | "initializer_list"
            )
        })
}

pub(super) fn canonical(name: &str) -> &str {
    match name {
        "int" => "int32",
        "float" => "float32",
        "double" => "float64",
        "wchar_t" => "wchar",
        _ => name,
    }
}

pub(super) fn is_cast(name: &str) -> bool {
    matches!(name, "static_cast" | "reinterpret_cast" | "const_cast" | "dynamic_cast" | "std::bit_cast" | "__bit_cast")
}

fn is_math(name: &str, arity: usize) -> bool {
    match arity {
        1 => matches!(
            name,
            "sin"
                | "cos"
                | "tan"
                | "asin"
                | "acos"
                | "atan"
                | "sinh"
                | "cosh"
                | "tanh"
                | "asinh"
                | "acosh"
                | "atanh"
                | "sqrt"
                | "cbrt"
                | "exp"
                | "log"
                | "log2"
                | "log10"
                | "floor"
                | "ceil"
                | "round"
                | "fabs"
        ),
        2 => matches!(name, "atan2" | "pow" | "hypot" | "fmod" | "fmin" | "fmax" | "copysign" | "nextafter"),
        3 => name == "lerp",
        _ => false,
    }
}

pub(super) fn precedence(op: &str) -> u8 {
    match op {
        "||" => 1,
        "&&" => 2,
        "|" => 3,
        "^" => 4,
        "&" => 5,
        "==" | "!=" => 6,
        "<" | ">" | "<=" | ">=" => 7,
        "<=>" => 8,
        "<<" | ">>" => 9,
        "+" | "-" => 10,
        "*" | "/" | "%" => 11,
        _ => 0,
    }
}

pub(super) fn fixed(kind: &'static str) -> DValue {
    DValue::of(Ty::of(kind))
}

fn is_void_pointer(kind: &str) -> bool {
    matches!(kind, "void*" | "const void*")
}

fn is_text(kind: &str) -> bool {
    matches!(kind, "std::string" | "std::wstring" | "std::string_view")
}

fn common(a: &str, b: &str) -> &'static str {
    if !is_number(a) || !is_number(b) {
        return "";
    }
    for kind in ["float64", "float32", "uint64", "int64", "uint32"] {
        if kind == a || kind == b {
            return kind;
        }
    }
    "int32"
}

pub(super) fn object(kind: &str) -> DValue {
    if kind.ends_with("* const") {
        return DValue::new(&kind[..kind.len() - 6], true, true);
    }
    match kind.strip_prefix("const ") {
        Some(rest) if !kind.ends_with('*') => DValue::new(rest, true, true),
        _ => DValue::new(kind, true, false),
    }
}

pub(super) fn cast(kind: &str) -> DValue {
    let mut value = object(kind.trim_end_matches('&'));
    if kind.ends_with("&&") {
        value.lvalue = false;
    } else if !kind.ends_with('&') {
        value.lvalue = false;
        value.konst &= !(is_number(&value.kind) || value.kind.ends_with('*'));
    }
    value
}

pub(super) fn qualify(kind: String, konst: bool) -> String {
    if !konst || kind.ends_with('&') || kind.ends_with("* const") {
        kind
    } else if kind.ends_with('*') {
        kind + " const"
    } else if kind.starts_with("const ") {
        kind
    } else {
        format!("const {kind}")
    }
}

fn address(value: &DValue) -> DValue {
    if value.kind.is_empty() || !value.lvalue || value.kind.ends_with(']') {
        return DValue::unknown();
    }
    DValue::of(qualify(value.kind.to_string(), value.konst) + "*")
}

pub(super) fn unary(op: &str, value: &DValue) -> DValue {
    let kind = value.kind.as_str();
    if kind.is_empty() {
        return DValue::unknown();
    }
    let pointer = kind.ends_with('*');
    match op {
        "&" => return address(value),
        "*" if pointer && !is_void_pointer(kind) => return object(&kind[..kind.len() - 1]),
        _ => {}
    }
    if !pointer && !is_number(kind) && kind != NULL_TYPE {
        return DValue::unknown();
    }
    match op {
        "!" => fixed("bool"),
        "+" if pointer => DValue::of(value.kind.clone()),
        "+" | "-" => fixed(common(kind, kind)),
        "~" if is_integer(kind) => fixed(common(kind, kind)),
        "++" | "--" if value.lvalue && !value.konst && kind != "bool" && kind != NULL_TYPE => value.clone(),
        _ => DValue::unknown(),
    }
}

pub(super) fn binary(op: &str, left: &DValue, right: &DValue) -> DValue {
    let (mut a, mut b) = (&left.kind, &right.kind);
    if a.is_empty() || b.is_empty() {
        return DValue::unknown();
    }
    if op == "?:" && a == b {
        let both = left.lvalue && right.lvalue;
        return DValue::new(a.clone(), both, both && (left.konst || right.konst));
    }
    let comparison = matches!(op, "==" | "!=" | "<" | ">" | "<=" | ">=");
    let shared = common(a, b);
    if !shared.is_empty() {
        let float = shared.starts_with("float");
        return match op {
            "<=>" if float => fixed("std::partial_ordering"),
            "<=>" => fixed("std::strong_ordering"),
            "&&" | "||" => fixed("bool"),
            _ if comparison => fixed("bool"),
            "%" | "&" | "|" | "^" | "<<" | ">>" if float => DValue::unknown(),
            "<<" | ">>" => fixed(common(a, a)),
            _ => fixed(shared),
        };
    }
    for (string, letter, pointers) in
        [("std::string", "char", ["const char*", "char*"]), ("std::wstring", "wchar", ["const wchar*", "wchar*"])]
    {
        if *a != string && *b != string {
            continue;
        }
        let other = if *b == string { a } else { b };
        if *other == string || pointers.contains(&other.as_str()) {
            if comparison {
                return fixed("bool");
            }
            if matches!(op, "+" | "?:") {
                return fixed(string);
            }
        }
        if op == "+" && *other == letter {
            return fixed(string);
        }
    }
    let testable = |kind: &str| is_number(kind) || kind.ends_with('*') || kind == NULL_TYPE;
    if matches!(op, "&&" | "||") && testable(a) && testable(b) {
        return fixed("bool");
    }
    if a.ends_with('*') && b.ends_with('*') {
        if comparison {
            return fixed("bool");
        }
        if op == "-" && a == b && !is_void_pointer(a) {
            return fixed("int64");
        }
        if op == "?:" && !a.ends_with("**") && !b.ends_with("**") {
            let x = a.strip_prefix("const ").unwrap_or(a);
            let y = b.strip_prefix("const ").unwrap_or(b);
            if x == y || x == "void*" || y == "void*" {
                let konst = x.len() != a.len() || y.len() != b.len();
                let target = if x == y { x } else { "void*" };
                return DValue::of(if konst { format!("const {target}") } else { target.to_string() });
            }
        }
    }
    if *a == NULL_TYPE || *b == NULL_TYPE {
        let other = if *b == NULL_TYPE { a } else { b };
        if other.ends_with('*') || *other == NULL_TYPE {
            match op {
                "?:" => return DValue::of(other.clone()),
                "==" | "!=" => return fixed("bool"),
                _ => {}
            }
        }
    }
    if op == "+" && is_integer(a) {
        (a, b) = (b, a);
    }
    if matches!(op, "+" | "-") && a.ends_with('*') && !is_void_pointer(a) && is_integer(b) {
        return DValue::of(a.clone());
    }
    DValue::unknown()
}

pub(super) fn builtin(name: &str, args: &[DValue], explicit: &[Ty]) -> DValue {
    let n = args.len();
    let nothing = DValue::unknown();
    let first = args.first().unwrap_or(&nothing);
    let kind = first.kind.as_str();
    if is_cast(name) && explicit.len() == 1 && n == 1 {
        return cast(&explicit[0]);
    }
    if (matches!(name, "std::min" | "std::max") && n == 2) || (name == "std::clamp" && n == 3) {
        if explicit.len() == 1 && !explicit[0].ends_with('&') {
            return DValue::new(object(&explicit[0]).kind, true, true);
        }
        if explicit.is_empty()
            && (is_number(kind) || matches!(kind, "std::string" | "std::wstring"))
            && args.iter().all(|arg| arg.kind == first.kind)
        {
            return DValue::new(first.kind.clone(), true, true);
        }
    }
    if !explicit.is_empty() {
        return DValue::unknown();
    }
    if let Some(short) = name.strip_prefix("std::") {
        if (1..=3).contains(&n) && args.iter().all(|arg| is_number(&arg.kind)) {
            if is_math(short, n) {
                let is_single = args.iter().all(|arg| arg.kind.as_str() == "float32");
                return fixed(if is_single { "float32" } else { "float64" });
            }
            if n == 1 && matches!(short, "isnan" | "isfinite" | "isinf") {
                return fixed("bool");
            }
            if n == 1 && short == "abs" && matches!(kind, "int32" | "int64" | "float64") {
                return DValue::of(first.kind.clone());
            }
        }
    }
    if matches!(kind, "aint8" | "aint16" | "aint32" | "aint64") && first.lvalue {
        let arity = match name {
            "__atomic_load" => 1,
            "__atomic_xchg" | "__atomic_xadd" => 2,
            "__atomic_cmpxchg" => 3,
            _ => 0,
        };
        if arity == n {
            return DValue::of(&kind[1..]);
        }
    }
    if n == 1 {
        match name {
            "std::move" => return DValue::new(first.kind.clone(), false, first.konst),
            "std::as_const" if first.lvalue && !kind.is_empty() => return DValue::new(first.kind.clone(), true, true),
            "std::addressof" => return address(first),
            _ => {}
        }
    }
    if name == "std::format" && matches!(kind, "std::string" | "std::string_view" | "const char*" | "char*") {
        return fixed("std::string");
    }
    if n == 1 {
        match name {
            "std::to_string" if is_number(kind) || matches!(kind, "std::string" | "char*" | "const char*") => {
                return fixed("std::string")
            }
            "std::to_wstring" if is_number(kind) => return fixed("std::wstring"),
            "std::size" if is_sized(kind) => return fixed("int64"),
            "__va_arg" => return fixed("int64"),
            "__is_class" | "noexcept" => return fixed("bool"),
            _ => {}
        }
    }
    if n == 2 && name == "__is_base_of" {
        return fixed("bool");
    }
    if n == 0
        && matches!(
            name,
            "__asm_rdtsc" | "__simd_has_avx" | "__simd_has_avx2" | "__simd_has_avx512" | "__simd_has_avx512bw"
        )
    {
        return fixed("int64");
    }
    if (1..=3).contains(&n)
        && matches!(kind, "std::string" | "std::wstring" | "const char*" | "const wchar*" | "char*" | "wchar*")
    {
        return fixed(match name {
            "std::stoi" | "std::stol" => "int32",
            "std::stoll" => "int64",
            "std::stoul" => "uint32",
            "std::stoull" => "uint64",
            "std::stof" if n < 3 => "float32",
            "std::stod" if n < 3 => "float64",
            _ => "",
        });
    }
    DValue::unknown()
}

fn is_sized(kind: &str) -> bool {
    is_text(kind) || (kind.ends_with('>') && kind.split('<').next().is_some_and(is_container))
}

pub fn dexpr_member(value: &DValue, name: &str, args: &[DValue]) -> DValue {
    let kind = value.kind.as_str();
    if args.is_empty() && is_sized(kind) {
        match name {
            "size" => return fixed("int64"),
            "empty" => return fixed("bool"),
            _ => {}
        }
    }
    if is_text(kind) {
        let wide = kind == "std::wstring";
        match (name, args.len()) {
            ("length", 0) => return fixed("int64"),
            ("c_str", 0) if kind != "std::string_view" => {
                return fixed(if wide { "const wchar*" } else { "const char*" })
            }
            ("substr", 1 | 2) => return DValue::of(value.kind.clone()),
            ("[]", 1) => {
                let konst = value.konst || kind == "std::string_view";
                return DValue::new(Ty::of(if wide { "wchar" } else { "char" }), true, konst);
            }
            _ => {}
        }
    }
    let indexed = args.len() == 1 && is_integer(&args[0].kind);
    let element = kind.strip_prefix("std::vector<").and_then(|rest| rest.strip_suffix('>'));
    if let Some(element) = element {
        if (matches!(name, "[]" | "at") && indexed) || (matches!(name, "front" | "back") && args.is_empty()) {
            return DValue::new(element, true, value.konst);
        }
    }
    if name == "[]" && kind.ends_with('*') && indexed {
        return unary("*", value);
    }
    DValue::unknown()
}

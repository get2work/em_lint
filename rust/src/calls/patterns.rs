crate::patterns! {
    pub CALLS_LITERAL_INT = [r"[+-]?(?:0[xX][0-9A-Fa-f]+|0[bB][01]+|\d+)"];
    pub CALLS_LITERAL_FLOAT = [r"[+-]?(?:(?:\d+\.\d*|\.\d+)(?:[eE][+-]?\d+)?|\d+[eE][+-]?\d+)([fF]?)"];
    pub CALLS_LITERAL_STRING: S = [r#""(?:[^"\\]|\\.)*""#];
    pub CALLS_LITERAL_CHAR: S = [r"'(?:[^'\\]|\\.)*'"];
    pub(super) CALLS_CONSTRUCT_HEAD = [CONSTRUCT_NAME, r"[({]"];
    pub CALLS_CONSTRUCT: S = [CONSTRUCT_NAME, r"(?:\{.*\}|\(.*\))"];
    pub CALLS_USING_ALIAS: S = [r"^using\s+([A-Za-z_]\w*)\s*=\s*([^;]+?)\s*;?\s*$"];
    pub CALLS_VALUE_DECL: S = [
        r"^(?:(?:const|constexpr|static|inline|mutable)\s+)*",
        r"((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()]*>)?\s*[*&]{0,2})\s+",
        r"([A-Za-z_]\w*)\s*(?=[=;{])",
    ];
    pub ALIAS_TARGET = [r"(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:<[^;{}()]*>)?[*&]*"];
    pub PARAM_NAME = [r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*$"];
    pub CONVERSION = [r"\boperator\s+[A-Za-z_]"];
    pub INTRINSICS_C_CAST_HEAD: S = [r"\(\s*", INTRINSICS_TYPE, r"\s*\)"];
    pub INTRINSICS_CONSTRUCT_HEAD: S = [INTRINSICS_TYPE, r"\s*\("];
    pub INTRINSICS_CAST_ATOM = [
        r"[+-]?\s*(?:[A-Za-z_]\w*|0[xX][0-9A-Fa-f]+|0[bB][01]+|\d+(?:\.\d*)?(?:[eE][+-]?\d+)?[fF]?)",
    ];
    pub INTRINSICS_MACRO: M = [r"^\s*#\s*define\s+(min|max)\b"];
}

const CONSTRUCT_NAME: &str = r"([A-Za-z_]\w*(?:::\w+)*)\s*";
const INTRINSICS_TYPE: &str = r"(int32|int64|uint64|float32|float64)";

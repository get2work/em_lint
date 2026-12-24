use crate::patterns;

patterns! {
    pub LOCAL_TYPE = [r"\b(?:struct|class|union)\b"];
    pub TYPE_WORD = [r"\b(?:struct|class|union|interface)\b"];
    pub BOUND_LAMBDA = [r"\bauto\s+([A-Za-z_]\w*)\s*=\s*\Z"];
    pub SPECIALIZATION_BODY = [r"^(?:struct|class)\s+([A-Za-z_]\w*)\s*<([^<>{};]*)>\s*(:[^{]*)?\{"];
    pub BASE_SPEC: S = [r"(virtual\s+)?(public\s+|protected\s+|private\s+)?(virtual\s+)?([A-Za-z_]\w*)(\s*<.*>)?"];
    pub TYPE_ALIAS = [r"\busing\s+([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*(?:\s*<[^;{}]*>)?)\s*;"];
    pub TYPEDEF_ALIAS =
        [r"\btypedef\s+(?:struct\s+|class\s+)?([A-Za-z_]\w*(?:\s*<[^;{}]*>)?)\s+([A-Za-z_]\w*)\s*;"];
    pub NOT_A_MEMBER = [r"using\s+[A-Za-z_]\w*\s*=|(?:typedef|friend)\b"];
    pub POINTER_FIELD =
        [r"[A-Za-z_][\w:]*(?:\s*<[^;{}()]*>)?[\s*&]*\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\("];
    pub TYPE_BASES =
        [r"\b(?:struct|class|interface)\s+([A-Za-z_]\w*)(?:\s*<[^;{}()]*>)?\s*(?::(?!:)([^;{}]*))?\{"];
    pub ANY_ALIAS = [r"\busing\s+([A-Za-z_]\w*)\s*=([^;{}]*);"];
    pub ANY_TYPEDEF = [r"\btypedef\b([^;{}]*?)\b([A-Za-z_]\w*)\s*;"];
    pub OUT_OF_LINE_DEFAULT = [r"(?:(?<!\w)([A-Za-z_]\w*)|>)\s*::\s*([A-Za-z_]\w*)\s*\(|[;{}=]"];
    pub EXPLICIT_CALL = [r"\s*<[^;{}()]*>\s*\("];
    pub BUILTIN_OPERATION = [r"(?:\+\+|--|(?:[-+*/%]=?|[<>]=?|[=!]=)\s*\d[\w.]*)\s*(?:[;,)\]}:?]|&&|\|\|)"];
    pub TERNARY_TAIL = [r":\s*\d[\w.]*\s*;"];
    pub ASSIGNED_NAME = [r"\s*(?:(?:const|static)\s+)*(?:([A-Za-z_]\w*)\s+)?([A-Za-z_]\w*)\s*"];
    pub USING_IMPORT = [r"\busing\s+(?:namespace\b|[\w:\s]+;)"];
    pub ANY_TYPE_DECL = [
        r"\b(?:struct|class|union|using)\s+(?!(?:enum|class|struct|namespace)\b)([A-Za-z_]\w*)",
        r"(?=\s*(?:[:{;=]))|\benum(?:\s+(?:class|struct))?\s+(?!(?:class|struct)\b)([A-Za-z_]\w*)(?=\s*[:{;])",
    ];
    pub SEVERAL_BASES = [r"\b(?:struct|class)\s+\w+\s*:[^;{]*,"];
}

use crate::patterns;

const QUALIFIED: &str = r"[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*";
const DECL_PREFIX: &str = r"\s*(?:(?:const|constexpr|static|mutable|volatile)\s+)*";
const TYPE_ARGS: &str = r"(?P<args>\s*<[\w:,*&\s<>]+>)?";
const DECL_NAME: &str = r"(?P<name>[A-Za-z_]\w*)\s*(?=$|[()=;,\[{:])";

patterns! {
    pub MACRO: M = [r"^[ \t]*#[ \t]*define[ \t]+([A-Za-z_]\w*)\b"];
    pub NAMESPACE_DEF = [r"\bnamespace\s+((?:[A-Za-z_]\w*\s*::\s*)*[A-Za-z_]\w*)\s*\{"];
    pub USING_NAMESPACE = [r"^\s*using\s+namespace\s+((?:[A-Za-z_]\w*\s*::\s*)*[A-Za-z_]\w*)\s*;?\s*$"];
    pub USING_NAME = [r"^\s*using\s+((?:[A-Za-z_]\w*\s*::\s*)+([A-Za-z_]\w*))\s*;?\s*$"];
    pub TEMPLATE_INTEGER = [r"(?:0[xX][0-9A-Fa-f]+|\d+)[uUlL]*$"];
    pub TEMPLATE_NAME = [r"[A-Za-z_]\w*(?:\s*::\s*[A-Za-z_]\w*)*$"];
    pub PACK_OR_BRACKET = [r"[][(){}]|\.\.\.(?=\s*(?:,|$))"];
    pub RECEIVER_DECL = [DECL_PREFIX, r"(?P<type>", QUALIFIED, r")", TYPE_ARGS, r"(?:\s+const)?(?:(?P<ref>\s*[*&]+\s*)|\s+)", DECL_NAME];
    pub DECLTYPE_HEAD = [DECL_PREFIX, r"decltype\s*\("];
    pub DECLTYPE_NAME = [r"(?:\s*const\b)?\s*[*&]*\s*", DECL_NAME];
    pub CAPTURE_END = [r"\]\s*(?:<[\w,\s.]+>\s*)?"];
    pub FACTORY = [r"=\s*(", QUALIFIED, r")\s*\("];
    pub TYPE_ALIAS = [r"\s*using\s+([A-Za-z_]\w*)\s*=\s*(", QUALIFIED, r")", TYPE_ARGS, r"\s*;?\s*"];
    pub TYPE_SHADOW = [r"\b(?:struct|class|enum|union|typename)\s+([A-Za-z_]\w*)|\bnamespace\s+([A-Za-z_]\w*)\s*(?=[={]|::)|\busing\s+([A-Za-z_]\w*)\s*=|\btypedef\s+[^;{}]*?\b([A-Za-z_]\w*)\s*;"];
    pub LOCAL_IMPORT = [r"\busing\s+(?:[A-Za-z_]\w*\s*::\s*)+([A-Za-z_]\w*)\s*;"];
    pub ANY_IMPORT = [r"\busing\b(?!\s+[A-Za-z_]\w*\s*=)"];
    pub BINDINGS = [r"\bauto\s*&*\s*(?:\(([^)]*)\)|\[([^\]]*)\])"];
    pub EMPTY_ARG = [r"^\s*,|,\s*(?:,|$)"];
    pub CHAIN = [r"\s*\.\s*([A-Za-z_]\w*)\s*\("];
    pub RECEIVER_UNSAFE = [r"\b(?:namespace|using|struct|class|enum|union|typename|typedef|template)\b|\[|(?<!:):(?!:)"];
    pub STD_CONSTRUCTOR = [r"=\s*(std\s*::\s*[A-Za-z_]\w*)", TYPE_ARGS, r"\s*\("];
    pub POINTER_CALL = [r"\(\s*\*\s*([A-Za-z_]\w*)\s*\)\s*\("];
    pub STD_NAMESPACE = [r"\bnamespace\s+std\b"];
    pub QUALIFIER = [r"\b(\w+)\s*::"];
    pub NAMED_TYPE = [r"\b(?:struct|class|enum|using)\s+(\w+)"];
    pub TYPE_NAME_LIST = [r"\b(?:delegate|typedef)\b[^;{}]*"];
    pub AFTER_PARAMS_COMMA = [r"\)[^;{}]*,"];
}

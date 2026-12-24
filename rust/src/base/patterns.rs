use std::sync::OnceLock;

use super::maps::HashSet;
use crate::patterns;

pub struct Words {
    list: &'static str,
    set: OnceLock<HashSet<&'static str>>,
}

impl Words {
    pub const fn new(list: &'static str) -> Words {
        Words { list, set: OnceLock::new() }
    }

    pub fn contains(&self, word: &str) -> bool {
        self.set.get_or_init(|| self.iter().collect()).contains(word)
    }

    pub fn iter(&self) -> impl Iterator<Item = &'static str> {
        self.list.split_ascii_whitespace()
    }
}

pub const RULES: &[&str] = &[
    "pragma",
    "cycle",
    "balance",
    "separator",
    "undeclared",
    "order",
    "const-order",
    "redeclared",
    "stmt",
    "switch",
    "arity",
    "member",
    "type-literal",
    "type-order",
    "delegate-ref",
    "tuple-param",
    "scope",
    "return",
    "call-type",
    "intrinsics",
    "api-arity",
];

pub const RAW_PREFIXES: &[&str] = &["R", "LR", "uR", "UR", "u8R"];
pub const LITERAL_PREFIXES: &[&str] = &["L", "R", "LR", "uR", "UR", "u8R"];
pub const OPEN: &str = "([{";
pub const CLOSE: &str = ")]}";
pub const LINE_NUMBER_DIGITS_MAX: usize = 64;
pub const FLOW_DEPTH_MAX: usize = 64;
pub const CONTINUES: &str = r#"+-*/%=<>!&|^~?:,.([{;}#\""#;
pub const FLOAT_REF: &[&str] = &["float32&", "float64&"];
pub const OPERAND_BEFORE: &str = r"=(,[{;}+-/%!~^|?:<>*&";

pub static UNSUPPORTED_PREFIXES: Words = Words::new("U UR u u8 u8R uR");
pub static API_RULES: Words = Words::new("api-arity arity call-type scope undeclared");
pub static BLOCK_DECL_WORDS: Words = Words::new("class enum namespace struct union");
pub static BLOCK_HEAD_WORDS: Words = Words::new("defer do else try");
pub static BLOCK_TAIL_WORDS: Words = Words::new("const final mutable noexcept override");
pub static KEYWORDS: Words = Words::new(
    "alignas alignof auto bool break case catch char class const const_cast constexpr continue decltype default \
    defer delegate delete do dynamic_cast else enum explicit false final float32 float64 for friend goto if \
    inline int16 int32 int64 int8 mutable mutex namespace new noexcept nullptr offsetof operator override \
    private protected public reinterpret_cast requires return sizeof static static_assert static_cast string \
    struct switch template this throw true try typedef typename uint16 uint32 uint64 uint8 union using virtual \
    void wchar while wstring",
);
pub static NOT_A_STATEMENT_HEAD: Words = Words::new(
    "break case catch class continue default defer delegate do else enum for if namespace private protected \
    public return static_assert struct switch template throw try union using while",
);
pub static NUMERIC: Words = Words::new("bool float32 float64 int16 int32 int64 int8 uint16 uint32 uint64 uint8");
pub static NOT_A_TYPE: Words = Words::new(
    "alignof auto break case catch class const constexpr continue decltype default defer delegate delete do else \
    enum explicit final for friend goto if inline mutable namespace new offsetof operator override private \
    protected public return sizeof static static_assert struct switch template this throw try typedef typename \
    union using virtual while",
);
pub static FUNCTION_MODIFIERS: Words =
    Words::new("constexpr explicit final friend inline mutable override static virtual");
pub static EXPRESSION_WORDS: Words = Words::new(
    "and bitand bitor case co_await co_return co_yield compl defer delete do else in new not or return throw xor",
);
pub static UNEVALUATED: Words = Words::new("alignof decltype noexcept sizeof typeid");
pub static CONTROL_WORDS: Words = Words::new("for if return switch while");
pub static CALL_AFTER_WORDS: Words =
    Words::new("and case co_await co_return co_yield defer do else not or return throw");
pub static UNCHECKED_RULES: Words = Words::new("api-arity arity call-type type-literal");

pub const SYNTAX_NUMBER_BODY: &str = r"(?:0[xX](?:(?:[0-9A-Fa-f](?:'?[0-9A-Fa-f])*(?:\.(?:[0-9A-Fa-f](?:'?[0-9A-Fa-f])*)?)?|\.[0-9A-Fa-f](?:'?[0-9A-Fa-f])*)[pP][+-]?[0-9](?:'?[0-9])*|[0-9A-Fa-f](?:'?[0-9A-Fa-f])*)(?:[A-Za-z_]\w*)?|0[bB][01](?:'?[01])*(?:[A-Za-z_]\w*)?|(?:[0-9](?:'?[0-9])*(?:\.(?:[0-9](?:'?[0-9])*)?)?|\.[0-9](?:'?[0-9])*)(?:[eE][+-]?[0-9](?:'?[0-9])*)?(?:[A-Za-z_]\w*)?)";
pub const DECL_PAIR: &str = r"(?:(?:const|constexpr|static|inline|mutable|explicit|virtual)\s+)*(?P<type>(?!template\b)(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)(?:\s*<(?:[^;{}()]|\((?:[^;{}()]|\([^;{}()]*\))*\))*>)?(?:\s+const\b)?(?:(?P<indirect>\s*[*&]+\s*(?:const\b\s*)?)|\s+)(?P<name>[A-Za-z_]\w*)\s*";
pub const ATTR_ONE: &str = r"[A-Za-z_][\w:]*\s*(?:\((?:[^()]|\([^()]*\))*\))?";
pub const TEMPLATE_PREFIX: &str =
    r"template\s*<((?:[^<>()]|\((?:[^()]|\([^()]*\))*\)|<(?:[^<>()]|<[^<>]*>|\([^()]*\))*>)*)>";
pub const LAMBDA_TYPE: &str = r"(?:typename|class)\s+[A-Za-z_]\w*";
pub const CONST_TYPE: &str = r"((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()\n]*>)?\s*[*&]{0,2})";
pub const CONST_ARRAYS: &str = r"((?:\s*\[[^\]\n]*\])*)";
pub const PP_NUMBER: &str = r"(?:[0-9]|\.[0-9])(?:[eEpP][+-]|[\w.'])*";
pub const NUM_TYPES: &str = r"bool|float32|float64|int16|int32|int64|int8|uint16|uint32|uint64|uint8";
patterns! {
    pub PRAGMA_ONCE = [r"^\s*#\s*pragma\s+once\b"];
    pub LEX_START = [r#"[\"'/]"#];
    pub LINE_MARK = [r#"^#line[^\S\r\n]+(\d+)(?:[^\S\r\n]+"([^"]+)")?[^\S\r\n]*\r?$"#];
    pub LINE_MARK_CODE = [r"^#line[^\S\r\n]+\d"];
    pub INCLUDE_CANDIDATE: M = [r"^[^\S\r\n]*#[^\S\r\n]*include"];
    pub INCLUDE_DIRECTIVE = [r"^\s*#\s*include(?!\w)"];
    pub EXACT_INCLUDE = [r#"^\s*#\s*include\s+"([^"\r\n]+)"\s*$"#];
    pub IDENT = [r"[A-Za-z_]\w*"];
    pub UPPER = [r"[A-Z][A-Z0-9_]{2,}"];
    pub NOT_NEWLINE = [r"[^\n]"];
    pub BRACKETS = [r"[(){}\[\];]"];
    pub BRACKET = [r"[(){}\[\]]"];
    pub BRACE = [r"[{}]"];
    pub SYNTAX_TOKEN = [SYNTAX_NUMBER_BODY, r"|[A-Za-z_]\w*|::|->|=>|==|!=|<<=?|<=|>=|&&|\|\||[^\s]"];
    pub SYNTAX_NUMBER = [SYNTAX_NUMBER_BODY, r"$"];
    pub IDENT_OR_NUMBER = [r"([A-Za-z_]\w*)|", PP_NUMBER];
    pub EMPTY_ASSIGNMENT = [r"(?<![=!<>])=(?!=)(?:\s|[+\-!~*&])*(?:(?P<end>[,;)\]}=])|(?P<eof>\Z))"];
    pub SEPARATOR_BRACE_CANDIDATE = [r"}\s*{"];
    pub SEPARATOR_EMPTY_CANDIDATE = [r"(?:[{(,]\s*,|,\s*\))"];
    pub SEPARATOR_NUMBER_CANDIDATE = [r"(?<![\w'.])(?P<left>", SYNTAX_NUMBER_BODY, r")(?P<gap>\s+)(?P<right>", SYNTAX_NUMBER_BODY, r")(?![\w'.])"];
    pub SEPARATOR_BRACE_OR_SEMICOLON = [r"[{};]"];
    pub ATTRIBUTE = [r"\[\[\s*", ATTR_ONE, r"(?:\s*,\s*", ATTR_ONE, r")*\s*\]\]"];
    pub DECL = [r"^\s*(?:(?:const|static|inline|mutable|explicit|virtual)\s+)*(?:[\w:]+(?:\s*<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*(?=[(=;,{])"];
    pub MORE_DECL = [r",\s*([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*=(?!=)"];
    pub TEMPLATE_HEAD = [r"^", TEMPLATE_PREFIX];
    pub PARAM_DECL = [r"\s*", DECL_PAIR, r"(?=$|[)\[;,]|=(?!=)|:(?!:))"];
    pub STMT_DECL: M = [r"(?:^|(?<=[;{}]))[ \t]*(?:", TEMPLATE_PREFIX, r"\s*)?", DECL_PAIR, r"(?=[(;,\[\{]|=(?!=))"];
    pub ACCESS_LABEL = [r"(?:public|protected|private)\s*:\s*"];
    pub ACCESS_METHOD = [r"\b(?:public|protected|private)\s*:\s*", DECL_PAIR, r"(?=\()"];
    pub PLAIN_DECLARATORS = [r"(?:,\s*[A-Za-z_]\w*\s*)+;"];
    pub NEXT_DECL = [r"\s*[*&]*\s*([A-Za-z_]\w*)\s*(?=$|[(;,\[{]|=(?!=))"];
    pub DECL_DELIMITER = [r"<[\w:,*&\s<>]*>|[,;(){}\[\]]"];
    pub LOOP_OR_CATCH = [r"\b(?:for|catch)\s*\("];
    pub LAMBDA_HEAD = [r"(?:(?<![\w)\]])|(?<=\breturn))\[(?=\s*[&=\]A-Za-z_])"];
    pub LAMBDA_CAPTURE = [r"\s*&?\s*(?P<name>[A-Za-z_]\w*)\s*(?:(?P<init>=(?!=))|\Z)"];
    pub LAMBDA_TYPES = [r"\s*<\s*(?P<types>", LAMBDA_TYPE, r"(?:\s*,\s*", LAMBDA_TYPE, r")*)\s*>"];
    pub LAMBDA_BODY_TAIL = [r"\s*(?:(?:mutable|noexcept|constexpr)\b\s*)*(?:->\s*(?:decltype\s*\((?:[^(){};]|\([^(){};]*\))*\)\s*|[\w:<>,*&\s]+))?"];
    pub ADDRESS_ARG = [r"[(,]\s*&\s*([A-Za-z_]\w*)\s*(?=[,)])"];
    pub TUPLE_DECL = [r"^\s*\([\w:<>,\s*&]*\)\s+([A-Za-z_]\w*)\s*\("];
    pub INLINE_TUPLE_DECL = [r"\([\w:<>\s*&]*,[\w:<>,\s*&]*\)\s*([A-Za-z_]\w*)\s*\("];
    pub BEFORE_TUPLE_DECL: M = [r"(?:^|[;{}])[ \t]*(?:(?:public|protected|private)\s*:\s*)?(?:", TEMPLATE_PREFIX, r"\s*)?(?:(?:static|inline|constexpr|virtual)\s+)*\Z"];
    pub TYPE_DECL = [r"^\s*(?:struct|class|enum(?:\s+(?:class|struct))?)\s+(?!(?:class|struct)\b)([A-Za-z_]\w*)\b(?!\s*(?:<[^;{}]*>\s*)?::)"];
    pub USING_DECL = [r"^\s*using\s+(?!(?:namespace|enum)\b)([A-Za-z_]\w*)\b(?!\s*::)"];
    pub USING_NAME: M = [r"^[ \t]*using\s+(?:typename\s+)?(?:[A-Za-z_]\w*\s*(?:<[^;<>]*>)?\s*::\s*)+([A-Za-z_]\w*)\s*;"];
    pub DELEGATE_DECL = [r"^\s*delegate\s+[\w:<>,\s*&]+?([A-Za-z_]\w*)\s*\("];
    pub ENUM_BODY = [r"\benum\s+(?:[\w:]+\s*)?(?::\s*[\w:]+\s*)?\{([^}]*)\}"];
    pub BINDING = [r"\bauto\s*\(([^)]*)\)"];
    pub FUNCTION_POINTER = [r"\(\s*[*&]\s*([A-Za-z_]\w*)\s*\)\s*\("];
    pub FUNC_DEF = [r"^((?:[\w:]+(?:\s*<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+|\([\w:<>,\s*&]*\)\s+)([A-Za-z_]\w*)\s*\("];
    pub CONST_HEAD = [r"^const\s"];
    pub EXTERN_CONST_DECL = [r"^extern\s+const\s+", CONST_TYPE, r"\s+([A-Za-z_]\w*)", CONST_ARRAYS, r"\s*$"];
    pub CONST_DEFINITION = [r"^const\s+", CONST_TYPE, r"\s+([A-Za-z_]\w*)", CONST_ARRAYS, r"\s*="];
    pub DECLARATOR = [r"([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*="];
    pub TYPE_BODY = [r"^(?:struct|class)\s+([A-Za-z_]\w*)\s*(?::[^{]*)?\{"];
    pub MEMBER_FN = [r"^\s+(?:(?:const|static|inline|mutable|explicit|virtual|override)\s+)*(?:[\w:]+(?:\s*<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+([A-Za-z_]\w*)\s*\("];
    pub CALL_HEAD = [r"([A-Za-z_]\w*)\s*\("];
    pub MEMBER_ACCESS = [r"([A-Za-z_]\w*)\s*\.\s*([A-Za-z_]\w*)"];
    pub BODY_TAIL = [r"\s*(?:const|override|noexcept)?\s*"];
    pub TUPLE_ANY: M = [r"^[ \t]*\([\w:<>,\s*&]*\)\s+([A-Za-z_]\w*)\s*\("];
    pub CAST_FN = [r"reinterpret_cast\s*<\s*(?:u?int64|void\s*\*)\s*>\s*\(\s*([A-Za-z_]\w*)\s*\)"];
    pub TYPED_NAME: M = [r"(?:^|[(,;{]|\s)(?:const\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*(?:\s*<[^;{}()\n]*>)?)\s*[*&]{0,2}\s+([A-Za-z_]\w*)\s*(?=[=;,)\[:{]|$)"];
    pub STR_INIT = [r"^\s*(?:(?:const|static|mutable)\s+)*(", NUM_TYPES, r#")\s+([A-Za-z_]\w*)\s*(?:\[[^\]]*\])?\s*=\s*(\"(?:[^\"\\]|\\.)*\")\s*;\s*$"#];
    pub NUM_INIT = [r"^\s*(?:(?:const|static|mutable)\s+)*(std::string)\s+([A-Za-z_]\w*)\s*=\s*(-?\d[\w.]*)\s*;\s*$"];
    pub RET_STR = [r#"^\s*return\s+(\"(?:[^\"\\]|\\.)*\")\s*;\s*$"#];
    pub RET_NUM = [r"^\s*return\s+(-?\d[\w.]*)\s*;\s*$"];
    pub RETURN_STMT = [r"\breturn\b([^;]*);"];
    pub PROTOTYPE = [r"(?:extern\s+)?", DECL_PAIR, r"\((?P<params>[^(){};]*)\)\s*"];
    pub UNNAMED_PARAM = [r"\s*(?:const\s+)?(?P<type>[A-Za-z_][\w:]*)(?:\s*<[^;{}()]*>)?[\s*&]*"];
    pub BODY_AFTER = [r"\s*(?:(?:const|noexcept|override|final|mutable)\b\s*)*(?:->[^{};=]*)?\{"];
    pub AUTO_PARAM = [r"[(,]\s*(?:const\s+)?auto\b"];
    pub SCOPE_NAMESPACE = [r"(?:^|[\s;])(inline\s+)?namespace(?:\s+([A-Za-z_][\w:]*))?\s*$"];
    pub SCOPE_TYPE = [r"\b(?:struct|class|union|enum)\b"];
    pub CAST = [r"\(\s*(?:const\s+)?[A-Za-z_][\w:]*[\s*&]*\)"];
    pub OUT_OF_LINE = [r"(?<![\w:])[A-Za-z_]\w*\s*(?:<[^;{}()]*>)?\s*::\s*~?[A-Za-z_][\w:]*\s*\("];
    pub DLL_ATTRIBUTE = [r"(?:\[\[|,)\s*dll\s*\("];
    pub IF_CONSTEXPR = [r"\bif\s+constexpr\s*\("];
    pub WORD = [r"\w+"];
    pub PLAIN_CALL_TAIL = [r"\s*(?:<[^;{}()]*>)?\s*\("];
    pub CONSTEXPR_BOOL = [r"\bconstexpr\s+bool\s+([A-Za-z_]\w*)\s*=\s*(true|false)\s*;"];
    pub TEMPLATE_WORDS = [r"\btemplate\s*<(?=([^<>]*))"];
    pub CURLY = [r"[{}]"];
    pub CLASS_HEAD = [r"\b(?:struct|class)\s+([A-Za-z_]\w*)[^;{}()]*\Z"];
}

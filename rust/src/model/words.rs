macro_rules! ops {
    ($($name:ident $text:literal)*) => {
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
        pub enum Op { $($name),* }

        impl Op {
            pub const ALL: &'static [Op] = &[$(Op::$name),*];

            pub fn text(self) -> &'static str {
                match self { $(Op::$name => $text),* }
            }

            pub fn read(text: &str) -> Option<Op> {
                match text { $($text => Some(Op::$name),)* _ => None }
            }
        }
    };
}

ops! {
    Plus "+" Minus "-" Star "*" Slash "/" Percent "%" Amp "&" Pipe "|" Caret "^" Tilde "~" Not "!"
    Assign "=" Less "<" Greater ">" Equal "==" NotEqual "!=" LessEqual "<=" GreaterEqual ">=" Spaceship "<=>"
    And "&&" Or "||" ShiftLeft "<<" ShiftRight ">>"
    PlusAssign "+=" MinusAssign "-=" StarAssign "*=" SlashAssign "/=" PercentAssign "%="
    AmpAssign "&=" PipeAssign "|=" CaretAssign "^=" ShiftLeftAssign "<<=" ShiftRightAssign ">>="
    Increment "++" Decrement "--" Arrow "->" ArrowStar "->*" Dot "." DotStar ".*" Scope "::"
    Comma "," Semicolon ";" Colon ":" Question "?" Ellipsis "..."
    OpenParen "(" CloseParen ")" OpenBracket "[" CloseBracket "]" OpenBrace "{" CloseBrace "}"
    FatArrow "=>" Hash "#" At "@" Dollar "$" Backslash "\\"
    Call "()" Index "[]"
}

impl Op {
    pub fn without_assign(self) -> Option<Op> {
        Some(match self {
            Op::PlusAssign => Op::Plus,
            Op::MinusAssign => Op::Minus,
            Op::StarAssign => Op::Star,
            Op::SlashAssign => Op::Slash,
            Op::PercentAssign => Op::Percent,
            Op::AmpAssign => Op::Amp,
            Op::PipeAssign => Op::Pipe,
            Op::CaretAssign => Op::Caret,
            Op::ShiftLeftAssign => Op::ShiftLeft,
            Op::ShiftRightAssign => Op::ShiftRight,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Symbol(pub u32);

macro_rules! words {
    (reserved: $($name:ident $text:literal)* ; known: $($other:ident $word:literal)*) => {
        #[allow(non_camel_case_types, clippy::upper_case_acronyms)]
        #[repr(u32)]
        enum Place { $($name,)* ReservedEnd, $($other,)* OtherEnd }

        impl Symbol {
            $(pub const $name: Symbol = Symbol(Place::$name as u32);)*
            $(pub const $other: Symbol = Symbol(Place::$other as u32);)*
            const RESERVED: u32 = Place::ReservedEnd as u32;
            const OPERATORS: u32 = Place::OtherEnd as u32;
        }

        pub(super) const WORDS: &[&str] = &[$($text,)* "", $($word,)*];
    };
}

words! {
    reserved:
    ALIGNAS "alignas" ALIGNOF "alignof" ASM "asm" AUTO "auto" BOOL "bool" BREAK "break" CASE "case" CATCH "catch"
    CHAR "char" CLASS "class" CO_AWAIT "co_await" CO_RETURN "co_return" CO_YIELD "co_yield" CONCEPT "concept" CONST "const" CONST_CAST "const_cast" CONSTEVAL "consteval"
    CONSTEXPR "constexpr" CONSTINIT "constinit" CONTINUE "continue" DECLTYPE "decltype" DEFAULT "default"
    DELETE "delete" DO "do" DYNAMIC_CAST "dynamic_cast" ELSE "else" ENUM "enum" EXPLICIT "explicit" EXPORT "export"
    EXTERN "extern" FALSE "false" FOR "for" FRIEND "friend" GOTO "goto" IF "if" INLINE "inline" MUTABLE "mutable"
    NAMESPACE "namespace" NEW "new" NOEXCEPT "noexcept" NULLPTR "nullptr" OPERATOR "operator" PRIVATE "private"
    PROTECTED "protected" PUBLIC "public" REGISTER "register" REINTERPRET_CAST "reinterpret_cast"
    REQUIRES "requires" RETURN "return" SIZEOF "sizeof" STATIC "static" STATIC_ASSERT "static_assert"
    STATIC_CAST "static_cast" STRUCT "struct" SWITCH "switch" TEMPLATE "template" THIS "this"
    THREAD_LOCAL "thread_local" THROW "throw" TRUE "true" TRY "try" TYPEDEF "typedef" TYPEID "typeid"
    TYPENAME "typename" UNION "union" USING "using" VIRTUAL "virtual" VOID "void" VOLATILE "volatile" WHILE "while"
    INT8 "int8" INT16 "int16" INT32 "int32" INT64 "int64" UINT8 "uint8" UINT16 "uint16" UINT32 "uint32"
    UINT64 "uint64" FLOAT32 "float32" FLOAT64 "float64" WCHAR "wchar"
    AINT8 "aint8" AINT16 "aint16" AINT32 "aint32" AINT64 "aint64"
    ;
    known:
    NONE "<none>" CONSTRUCTOR "<constructor>" DESTRUCTOR "<destructor>" CONVERSION "<conversion>"
    INT "int" FLOAT "float" DOUBLE "double" WCHAR_T "wchar_t" NULL "null"
    INT8_T "int8_t" INT16_T "int16_t" INT32_T "int32_t" INT64_T "int64_t"
    UINT8_T "uint8_t" UINT16_T "uint16_t" UINT32_T "uint32_t" UINT64_T "uint64_t"
    SIZE_T "size_t" PTRDIFF_T "ptrdiff_t" INTPTR_T "intptr_t" UINTPTR_T "uintptr_t"
    MATCH "match" DEFER "defer" PROPERTY "property" DELEGATE "delegate" INTERFACE "interface" IMPORT "import"
    OFFSETOF "offsetof" OVERRIDE "override" FINAL "final" OUT "out"
    STD "std" MAIN "main" BEGIN "begin" END "end" STRING "string" INITIALIZER_LIST "initializer_list"
    MOVE "move" FORWARD "forward" NULLPTR_T "nullptr_t" WILDCARD "_"
}

impl Symbol {
    pub fn is_reserved(self) -> bool {
        self.0 < Symbol::RESERVED
    }

    pub const fn operator(op: Op) -> Symbol {
        Symbol(Symbol::OPERATORS + op as u32)
    }

    pub fn as_operator(self) -> Option<Op> {
        Op::ALL.get(self.0.checked_sub(Symbol::OPERATORS)? as usize).copied()
    }
}

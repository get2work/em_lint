#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
mod adjacent;
mod balance;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
mod jumps;
pub(crate) mod scan;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
mod semicolon;
mod separator;
#[cfg(feature = "names")]
mod stmt;
mod switch;
#[cfg(all(test, feature = "names"))]
mod tests;

#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
pub use adjacent::rule_adjacent;
pub use balance::rule_balance;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
pub use jumps::rule_jumps;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
pub use semicolon::rule_semicolon;
pub use separator::rule_separator;
#[cfg(feature = "names")]
pub use stmt::{rule_stmt, unsupported_prefixes, PATTERNS};
pub use switch::{discarded_possible, rule_switch};

use crate::base::Words;

pub static DECL_START: Words =
    Words::new("struct class enum namespace template using typedef void return if for while");
pub static NOT_A_VARIABLE: Words = Words::new(
    "struct class enum namespace template using typedef void return if for while else do switch case default break \
     continue try catch throw defer union public private protected delegate static_assert extern const constexpr friend \
     import export",
);
pub static WORD_OPERATORS: Words = Words::new("and or not bitand bitor xor compl and_eq or_eq xor_eq not_eq");
pub static PREFIX_WORDS: Words =
    Words::new("and or not bitand bitor xor compl and_eq or_eq xor_eq not_eq sizeof alignof new delete");
pub static RESULT_WORDS: Words = Words::new("return throw co_return co_yield co_await");

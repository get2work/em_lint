mod assertion;
mod instance;
mod kinds;
mod number;
mod parser;
mod rank;
mod template;
#[cfg(test)]
mod tests;
mod tokens;

pub use assertion::{deep_split, deep_static_assert};
pub use instance::deep_validate_instance;
pub use kinds::{dexpr_member, is_integer};
pub use number::{dexpr_int_match, dexpr_zero_match};
pub use parser::deep_infer;
pub use rank::{deep_rank, Ranked};
pub use template::{deep_instantiate, Deduced};
pub use tokens::{dexpr_tokens, Tokens};

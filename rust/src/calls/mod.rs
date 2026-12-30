mod check;
mod facts;
mod intrinsics;
pub mod patterns;
mod scopes;
#[cfg(test)]
mod tests;
mod text;

pub use check::check_calls;
pub use intrinsics::check_intrinsics;
pub(crate) use intrinsics::intrinsic_sites;
pub use text::{
    calls_literal_char, calls_literal_float, calls_literal_int, calls_literal_string, calls_namespace_functions,
    calls_using_alias, is_calls_numeric, CALLS_NUMERIC,
};

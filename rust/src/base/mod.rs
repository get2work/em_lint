mod brackets;
mod cache;
#[cfg(feature = "flow")]
mod declared;
mod entry;
mod finding;
#[cfg(feature = "flow")]
mod generic;
mod lex;
mod maps;
#[cfg(feature = "flow")]
mod nesting;
#[cfg(feature = "flow")]
pub mod opinion;
mod pattern;
pub mod patterns;
#[cfg(feature = "flow")]
mod scopes;
mod spelled;
mod statements;
#[cfg(test)]
mod tests;
mod text;
#[cfg(all(feature = "model", feature = "names", feature = "decl"))]
pub mod tokens;
mod unicode;
mod unit;

pub use brackets::*;
pub use cache::{Cache, Shared};
#[cfg(feature = "flow")]
pub use declared::{
    declarations, declared_names, dll_attribute, file_scope, head_is_extern, prototype_heads, PrototypeHead,
};
pub use entry::has_entry_point;
pub use finding::{Finding, LintError, LintInputError, LocalCheck, LocalPart, Obligation, StripError};
#[cfg(all(feature = "flow", feature = "members"))]
pub(crate) use generic::in_discarded_return_arm;
#[cfg(all(feature = "flow", feature = "names"))]
pub use generic::unchecked_spans;
#[cfg(feature = "flow")]
pub use generic::{
    called_bodies, constexpr_arms, discardable_spans, generic_bodies, in_discarded_arm, unchecked_lines,
    uninstantiated_spans, CalledBodies, ConstexprArm, GenericBody, UncheckedLines,
};
pub use lex::{lex, literal_ranges, mask_attributes, mask_literals, masked, strip_comments, LexKind};
pub use maps::{HashMap, HashSet, OrderedMap, OrderedSet};
#[cfg(feature = "flow")]
pub use nesting::{closing_angle, closing_brace, closing_paren, statement_openers, statement_start};
pub use pattern::{escape, Flags, Match, Matches, Pattern};
pub use patterns::*;
#[cfg(feature = "flow")]
pub use scopes::{
    back_token, brace_scopes, innermost, is_word, opening_paren, plain_call, scopes_of, template_type_before,
    top_level_assign, word_before, word_sites, BraceScope, ScopeKind,
};
pub use spelled::{member_accesses, typed_names, TypedName};
pub use statements::*;
pub use text::*;
pub use unicode::*;
pub use unit::{Declared, HostNames, IncludedFile, State, Unit, UnitError};

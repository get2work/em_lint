mod absent;
mod defaults;
mod dependence;
#[cfg(all(feature = "model", feature = "decl"))]
mod heads;
#[cfg(all(feature = "model", feature = "decl"))]
mod homes;
#[cfg(all(feature = "model", feature = "decl"))]
mod inherited;
#[cfg(all(feature = "model", feature = "decl"))]
mod later;
#[cfg(all(feature = "model", feature = "decl"))]
mod listed;
mod methods;
mod order;
mod prototypes;
#[cfg(all(feature = "model", feature = "decl"))]
mod qualified;
mod roles;
#[cfg(test)]
mod tests;
mod text;
#[cfg(all(feature = "model", feature = "decl"))]
mod types;
mod undeclared;
#[cfg(all(feature = "model", feature = "decl"))]
mod undefined;
#[cfg(all(feature = "model", feature = "decl"))]
mod unknown;

#[cfg(all(feature = "model", feature = "decl"))]
pub use later::reads_type_early;
pub use order::{rule_const_order, rule_order};
#[cfg(all(feature = "model", feature = "decl"))]
pub use qualified::rule_qualified_name;
#[cfg(all(feature = "model", feature = "decl"))]
pub(crate) use qualified::{absent_from_std, is_absent, refused_std};
pub use roles::{bracket_opener, declares, enclosing, is_declared_inside, name_role, name_sites, Role};
pub(crate) use text::last_word;
#[cfg(all(feature = "model", feature = "decl"))]
pub use types::rule_unknown_type;
pub use undeclared::{
    any_enum_names, in_assigned_index, in_open_arm, in_unread_default, in_unread_initializer, is_whole_program,
    rule_undeclared, unevaluated_spans,
};
#[cfg(all(feature = "model", feature = "cli"))]
pub(crate) use unknown::field_type_groups;

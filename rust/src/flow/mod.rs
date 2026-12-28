mod args;
#[cfg(all(feature = "names", feature = "members"))]
mod arity;
#[cfg(all(feature = "model", feature = "names", feature = "members", feature = "api"))]
mod captures;
#[cfg(all(feature = "names", feature = "members"))]
mod dead;
mod decls;
mod lambda;
mod offsets;
#[cfg(feature = "members")]
mod returns;
#[cfg(all(feature = "names", feature = "members"))]
mod scope;
mod statement;
mod tables;
mod words;

#[cfg(feature = "calls")]
pub(crate) use args::has_angles;
pub use args::{
    ambiguous_defaults, arg_counts_at, arity_message, arity_of, arity_text, call_arity, call_arity_at, param_spans,
    split_params, split_params_at, Arity,
};
#[cfg(all(feature = "names", feature = "members"))]
pub use arity::{is_left_of_an_assigned_index, rebound, rule_arity, visible_everywhere, UNCHECKED};
#[cfg(all(feature = "model", feature = "names", feature = "members", feature = "api"))]
pub use captures::{rule_captures, token_at};
#[cfg(all(feature = "names", feature = "members"))]
pub use dead::{dead_code, in_default_argument, names_a_type, DeadCode};
pub use decls::{
    further_declarations, parameter_declarations, parameters_between, scope_types, semantic_types, SemanticTypes,
};
pub use lambda::{
    lambda_definitions, lambda_ranges, lambda_shadows, Capture, LambdaDefinition, LambdaParam, ScopedDecl,
};
pub(crate) use offsets::bisect_right;
pub use offsets::{call_at, first_word, line_delta, matching_bracket, own_name, paren_end, skip_space, word_here};
#[cfg(feature = "members")]
pub use returns::{nested_bodies, rule_return};
#[cfg(all(feature = "names", feature = "members"))]
pub use scope::rule_scope;
pub use statement::{close_of, parse_flow_statement, statement_tail, Statement};
pub(crate) use statement::{constexpr_literal, unwrapped};
pub use tables::{head_params, tables, Body, Tables};
pub use words::{word_index, WordIndex};

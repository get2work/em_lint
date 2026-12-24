mod abi;
mod class_table;
mod hierarchy;
mod lambda;
mod member;
pub mod patterns;
mod reads;
#[cfg(test)]
mod tests;
mod text;
mod types;

pub use abi::{rule_delegate_ref, rule_tuple_param};
pub use class_table::{class_table, pointer_field, Base, Class, ClassId, ClassTable, Member, Method};
pub use hierarchy::{Ambiguity, Hierarchy, Inherited};
pub use lambda::{lambda_called, returns_value};
pub use member::rule_member;
pub use types::{is_always_given, rule_type_literal, rule_type_order};

use crate::base::{has_entry_point, Finding, State, Unit};
use crate::calls::{check_calls, check_intrinsics};

pub fn rule_call_type(unit: &Unit, state: &State) -> Vec<Finding> {
    let found = check_calls(unit, state);
    let advisory = !has_entry_point(unit);
    let finding = |(file, line, message)| Finding::new("call-type", file, line, message).with_advisory(advisory);
    found.into_iter().map(finding).collect()
}

pub fn rule_intrinsics(unit: &Unit, state: &State) -> Vec<Finding> {
    let found = check_intrinsics(unit, state);
    found.into_iter().map(|(file, line, message)| Finding::new("intrinsics", file, line, message)).collect()
}

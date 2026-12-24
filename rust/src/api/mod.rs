mod build;
mod catalog;
mod check;
mod imports;
mod members;
mod names;
mod patterns;
mod receivers;
mod table;
mod text;

pub use catalog::{FUNCTIONS, HOST_NAMES, METHODS, NAMESPACES, TYPES};
pub use check::{prepare_api_rules, rule_api_arity};
pub use imports::{api_bare_names, global_imports, resolve, GlobalImports};
pub use members::user_receiver_findings;
pub use names::{found_as_method, is_global_name, is_host_enumerator, is_key_name};
pub use table::{
    function, host_type, is_api_type, is_host_name, is_perception_type, method, Arity, Form, Function, HostType,
    Method, Namespace, Overload, Param, Source, TypeUse, Value,
};
pub use text::{angle_end, range_intersects, render_range};

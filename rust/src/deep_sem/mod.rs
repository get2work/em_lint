mod decl;
mod engine;
mod index;
mod log;
mod scan;
mod scope;
#[cfg(test)]
mod tests;
mod types;

use crate::base::{Finding, HashMap, Unit};
use crate::names::is_whole_program;

use engine::Semantics;
use index::Model;
use log::Log;

pub use log::DeepReport;
pub use types::{Aliases, DFunction, DMatch, DValue, Env, Fields, Known, NoNames, Resolve, StructTable, Ty};

pub struct DeepInput<'a> {
    pub api: &'a dyn Fn(&str) -> bool,
    pub api_present: bool,
    pub known: &'a dyn Fn(&str) -> bool,
    pub bundle_errors: bool,
    pub existing: &'a [Finding],
}

pub fn deep_analyze(unit: &Unit, input: &DeepInput) -> (Vec<Finding>, DeepReport) {
    let mut log = Log::new(unit);
    let model = Model::build(unit, input, &mut log);
    let mut analysis = Semantics::new(&model, log);
    analysis.run();
    let Log { findings, report, .. } = analysis.log;
    let found = findings.into_iter().map(|((file, line, rule, message), offsets)| {
        let open = message.starts_with("undeclared identifier `") && !is_whole_program(unit);
        Finding::new(rule, &*file, line, message).with_advisory(open).with_offsets(offsets)
    });
    let mut found = found.collect();
    drop_repeated(&mut found, input.existing);
    (found, report)
}

pub fn drop_repeated(findings: &mut Vec<Finding>, existing: &[Finding]) {
    let mut prior: HashMap<(&str, usize), Vec<&Finding>> = HashMap::default();
    for item in existing {
        prior.entry((&item.file, item.line)).or_default().push(item);
    }
    findings.retain(|one| {
        let told = prior.get(&(one.file.as_str(), one.line));
        !told.is_some_and(|items| items.iter().any(|item| is_duplicate(&one.message, item)))
    });
}

fn is_duplicate(message: &str, existing: &Finding) -> bool {
    let quoted = |text: &str| text.split('`').nth(1).unwrap_or("").to_string();
    let told = existing.message.as_str();
    match existing.rule {
        "redeclared" => {
            message.starts_with("duplicate definition of ")
                && told.starts_with(&format!("`{}` is already declared", quoted(message)))
        }
        "stmt" => {
            told.contains(" prefix is not supported")
                && message.starts_with(&format!("undeclared identifier `{}", quoted(told)))
        }
        "member" => {
            let field = quoted(told);
            message.contains(&format!("no member `{}`", field.strip_suffix("()").unwrap_or(&field)))
        }
        _ => false,
    }
}

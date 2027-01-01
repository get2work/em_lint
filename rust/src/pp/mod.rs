mod condition;
mod definition;
mod directive;
mod input;
mod lexical;
mod lines;
mod macro_use;
mod macros;
mod paths;
mod session;
#[cfg(test)]
mod tests;
mod text;
mod token;

#[cfg(feature = "cli")]
pub(crate) use input::prepare;
pub use input::{build, decode_utf8_sig, input_path, pp_source, rule_cycle, rule_pragma, Source};
pub use paths::strerror;
pub use session::OpenBranches;

use crate::base::LintInputError;

pub(crate) enum PpError {
    Value { message: String, line: Option<i64>, fault: Option<directive::Fault> },
    Input(LintInputError),
    Definition(definition::Issue),
}

impl PpError {
    fn new(message: impl Into<String>) -> Self {
        PpError::Value { message: message.into(), line: None, fault: None }
    }

    fn directive(fault: directive::Fault, message: impl Into<String>) -> Self {
        PpError::Value { message: message.into(), line: None, fault: Some(fault) }
    }

    fn invocation(fault: directive::Fault, message: String, line: i64) -> Self {
        PpError::Value { message, line: Some(line), fault: Some(fault) }
    }

    fn at(message: impl Into<String>, line: i64) -> Self {
        PpError::Value { message: message.into(), line: Some(line), fault: None }
    }

    fn message(self) -> String {
        match self {
            PpError::Value { message, .. } => message,
            PpError::Input(error) => error.to_string(),
            PpError::Definition(issue) => issue.message(),
        }
    }

    fn located(self, name: &str, line: i64) -> LintInputError {
        match self {
            PpError::Value { message, line: at, .. } => {
                LintInputError::new(format!("{name}:{}", at.unwrap_or(line)), message)
            }
            PpError::Input(error) => error,
            PpError::Definition(issue) => LintInputError::new(format!("{name}:{line}"), issue.message()),
        }
    }
}

mod condition;
mod input;
mod lines;
mod macros;
mod paths;
mod pytext;
mod session;
#[cfg(test)]
mod tests;
mod token;

pub use input::{build, decode_utf8_sig, input_path, pp_source, rule_cycle, rule_pragma, Source};
pub use paths::strerror;
pub use session::OpenBranches;

use crate::base::LintInputError;

pub(crate) enum PpError {
    Value { message: String, line: Option<i64> },
    Input(LintInputError),
}

impl PpError {
    fn new(message: impl Into<String>) -> Self {
        PpError::Value { message: message.into(), line: None }
    }

    fn at(message: impl Into<String>, line: i64) -> Self {
        PpError::Value { message: message.into(), line: Some(line) }
    }

    fn message(self) -> String {
        match self {
            PpError::Value { message, .. } => message,
            PpError::Input(error) => error.to_string(),
        }
    }

    fn located(self, name: &str, line: i64) -> LintInputError {
        match self {
            PpError::Value { message, line: at } => {
                LintInputError::new(format!("{name}:{}", at.unwrap_or(line)), message)
            }
            PpError::Input(error) => error,
        }
    }
}

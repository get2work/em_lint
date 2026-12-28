use std::process::ExitCode;
use std::thread;

use em_lint::cli::{self, Console};

mod update;

// The nesting limits of the rules allow more than the default stack holds.
const STACK: usize = 512 << 20;

fn main() -> ExitCode {
    if std::env::var_os("RUST_BACKTRACE").is_none() {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let argv: Vec<String> = std::env::args_os().skip(1).map(|word| word.to_string_lossy().into_owned()).collect();
    let run = move || {
        let mut console = Console::standard();
        if let Some(code) = update::explicit(&argv, &mut console) {
            return code;
        }
        let code = cli::main(env!("CARGO_BIN_NAME"), &argv, &mut console);
        if matches!(code, 0 | 1) {
            update::notify(&argv, &mut console);
        }
        code
    };
    let code = match thread::Builder::new().stack_size(STACK).spawn(run) {
        Ok(thread) => thread.join().unwrap_or(2),
        Err(error) => {
            eprintln!("error: cannot start: {error}");
            2
        }
    };
    ExitCode::from(u8::try_from(code).unwrap_or(2))
}

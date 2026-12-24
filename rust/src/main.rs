use std::path::Path;
use std::process::ExitCode;
use std::thread;

use em_lint::cli::{self, Console};

// The nesting limits of the rules allow more than the default stack holds.
const STACK: usize = 512 << 20;

fn main() -> ExitCode {
    if std::env::var_os("RUST_BACKTRACE").is_none() {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let mut words = std::env::args_os().map(|word| word.to_string_lossy().into_owned());
    let program = words.next().unwrap_or_default();
    let argv: Vec<String> = words.collect();
    let run = move || {
        let name = Path::new(&program).file_name().unwrap_or_default();
        cli::main(&name.to_string_lossy(), &argv, &mut Console::standard())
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

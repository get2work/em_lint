# em_lint sources

This crate builds the `em_lint` command. See the [main README](../README.md) for installation and usage.

## Layout

| Module in `src` | Content |
|---|---|
| `base` | text and its indexes, lexing, `Unit`, `State`, `Finding`, patterns, scopes, generic bodies |
| `pp` | preprocessor, includes, rules `pragma` and `cycle` |
| `syntax`, `decl` | rules about brackets, separators, statements, `switch` and declarations |
| `names` | rules about unknown names and the order of names |
| `flow` | argument lists, lambdas, statements, rules such as `arity`, `scope` and `return` |
| `members` | class table, rules about members and types |
| `calls` | call types and intrinsics |
| `api` | host catalogs, rule `api-arity` |
| `deep_sem`, `deep_expr` | rules `inference`, `template` and `overload` |
| `model` | type model: reads the program, gives expressions their types and reports what does not fit |
| `forms` | checks for forms of syntax and declarations that the compiler refuses |
| `cli` | options, running the checks, text and JSON output, self-test |
| `update` | optional version checks and explicit installation in the command-line binary |

The library always includes `base`. The other library modules are Cargo features enabled by default. The binary's `main.rs` handles explicit update commands before calling `cli::main` and checks for interactive notices afterwards. See [Updates](../README.md#updates) for requirements and the opt-out.

## Build and test

With current stable Rust, run in this folder:

```console
cargo build --release --locked
cargo test --locked
```

The program is `target/release/em_lint` (`em_lint.exe` on Windows). Format with `cargo fmt`; the settings are in `rustfmt.toml`.

| Test file | Content |
|---|---|
| `tests/accepted.txt` | programs that must give no error |
| `tests/rejected.txt` | programs that must keep a finding, with its line and rule in the heading |
| `tests/plain/cases.txt` | programs marked `accepts` or `rejects`, with the compiler message and the expected findings |

`tests/verdicts.rs` runs the first two and `tests/plain.rs` the third. Unit tests are beside the code. `tests/cli.rs`, `tests/command.rs`, `tests/include_order.rs` and `tests/update.rs` exercise the CLI and include handling. Normal tests run without a live compiler or update service. Updater unit tests supply release metadata and simulate downloads and Cargo; they do not install a release.

`tests/readme.rs` checks the main README against the built program's `--help` and `--list-rules --json`. The first command checks without writing. The second updates the generated sections:

```console
cargo test --locked --test readme
cargo test --locked --test readme -- --ignored --exact refresh_readme
```

## Conventions

- **Errors need proof.** A finding is an error only if the compiler was seen to refuse that form in that place. If another part of a program could change the result, it is a warning. Before an error is reported, these check it:
  - `base/opinion.rs`: the older rules read the text; they report only what the parsed program does not contradict.
  - `cli/places.rs` with `cli/proven.txt`: for each message, the places (such as an unused template or a `defer` block) where the compiler accepted or refused it.
  - `cli/check.rs`: in a file without `main`, what the including file can change becomes a warning.
- **Stable interface.** Rule names, JSON (`schema` 1, additions only), exit codes and options stay compatible.
- **No unsafe code.** The crate forbids it.
- **Nothing panics on input.** `LintError` has one variant for each way a run can end as incomplete.
- **Offsets are bytes.** Convert to characters where a length or a limit is compared or shown (`char_count`, `chars_back`).
- **Masking keeps bytes in place.** A literal becomes one `0` per byte, so `source_text` and `text` share their offsets. Where masked text is printed or compared, use `Text::shown(part)`: it has one `0` per character. `chars_back` counts characters if it is given the `Text`, not a `&str`.
- **Indexes** are types that implement `TextIndex`. `text.index::<T>()` builds one on first use and lends it. `Unit::cached` and `State::cached` do the same for values per unit and per run. There is no global state.
- **Not found** is `None`, not -1.
- **Order of output.** `OrderedMap` and `OrderedSet` keep the order of insertion. The order of `HashMap` and `HashSet` must not reach the output.
- **Characters.** `is_space`, `is_word_char`, `is_decimal` and `is_printable` use character sets that differ from Rust's own functions.

## Patterns

`patterns!` declares regular expressions. `base/pattern.rs` runs them with our own backtracking matcher instead of the `regex` crate because:

- many patterns need look-around, a back-reference, or a start and end position with visible context;
- `\w`, `\s`, `\b`, `$` and empty matches behave differently in `regex`;
- patterns are compiled on first use at little cost, which matters for small files.

After 2,000 retries at one place the matcher remembers which states failed, so that heavy backtracking ends soon. Patterns with a back-reference or more than two repeats of a body that can be empty are the exception. Unsupported syntax panics when a pattern is first used, so every pattern needs a test that uses it.

## Command line details

- `--rules inference` or `--rules overload` alone can miss a wrong type that `convert` or `call-type` reports in a normal run.
- The program writes UTF-8.
- `__DATE__` and `__TIME__` are in UTC.

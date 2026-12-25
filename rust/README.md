# em_lint sources

The linter, written in Rust. `../em_lint.py` starts the built program. It began as a port of an earlier Python version, called "the reference" here. That version was removed; it is in the git history (commit 9c6d31a, `reference/em_lint.py`).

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

Each module except `base` is a cargo feature. All of them are on by default.

## Build and test

Run in this folder:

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

`tests/verdicts.rs` runs the first two and `tests/plain.rs` the third. Unit tests are beside the code.

## Conventions

- **Errors need proof.** A finding is an error only if the compiler was seen to refuse that form in that place. If another part of a program could change the result, it is a warning. Before an error is reported, these check it:
  - `base/opinion.rs`: the older rules read the text; they report only what the parsed program does not contradict.
  - `cli/places.rs` with `cli/proven.txt`: for each message, the places (such as an unused template or a `defer` block) where the compiler accepted or refused it.
  - `cli/check.rs`: in a file without `main`, what the including file can change becomes a warning.
- **Stable interface.** Rule names, JSON (`schema` 1, additions only), exit codes and options stay compatible.
- **No unsafe code.** The crate forbids it.
- **Nothing panics on input.** `LintError` has one variant for each way a run can end as incomplete.
- **Offsets are bytes.** The reference counts characters. Convert where a length or a limit is compared or shown (`char_count`, `chars_back`).
- **Masking keeps bytes in place.** A literal becomes one `0` per byte, so `source_text` and `text` share their offsets. Where masked text is printed or compared, use `Text::shown(part)`: it has one `0` per character. `chars_back` counts characters if it is given the `Text`, not a `&str`.
- **Indexes** are types that implement `TextIndex`. `text.index::<T>()` builds one on first use and lends it. `Unit::cached` and `State::cached` do the same for values per unit and per run. There is no global state.
- **Not found** is `None`, not -1.
- **Order of output.** `OrderedMap` and `OrderedSet` keep the order of insertion. The order of `HashMap` and `HashSet` must not reach the output.
- **Characters.** `is_space`, `is_word_char`, `is_decimal`, `is_printable`, and `py_strip` use Python's character sets, which differ from Rust's own functions.

## Patterns

`patterns!` declares regular expressions, many of them with the same source as in the reference. `base/pattern.rs` runs them with the behaviour of Python's `re`. It is our own backtracking matcher instead of the `regex` crate because:

- many patterns need look-around, a back-reference, or a start and end position with visible context;
- `\w`, `\s`, `\b`, `$` and empty matches differ between Python and `regex`;
- patterns are compiled on first use at little cost, which matters for small files.

After 2,000 retries at one place the matcher remembers which states failed, so that heavy backtracking ends soon. Patterns with a back-reference or more than two repeats of a body that can be empty are the exception. Unsupported syntax panics when a pattern is first used, so every pattern needs a test that uses it.

## Differences from the reference

The program has more rules and reports more. It is not meant to give the same output.

- A normal run reports more errors: wrong types, unknown names in a file with `main`, and the findings of the rules `convert`, `operand`, `const`, `access`, `class`, `constant`, `declaration` and `literal`. The reference does not know these rule names.
- In a file without `main`, whatever the including file can change is a warning, also with `--deep` or `--rules`: unknown names, calls that fit no declaration, wrong argument counts of host functions, unknown base classes, `#if` conditions that cannot be evaluated and `#error` lines that a macro can switch off. The reference reports errors or ends as incomplete.
- In a file with `main`, a function or method that is called but has no body is an error. The reference only warns.
- `--rules inference` or `--rules overload` alone can miss a wrong type that `convert` or `call-type` reports in a normal run.
- `--json` lists more rules and has `analysis.limits`. `--list-rules` shows `undeclared` as an error by default.
- `--self-test` runs other cases.
- The program writes UTF-8. `em_lint.py` converts the output to the encoding Python uses.
- `__DATE__` and `__TIME__` are in UTC. The reference uses local time.
- There is no recursion limit as in Python. Much input that the reference rejects as too deeply nested is analyzed. The limits for nested namespaces and template arguments are the same.

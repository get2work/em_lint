# em_lint

`em_lint` is an offline static linter for EnmaScript (`.em` files). It finds many mistakes before you compile: syntax errors, unknown names, wrong types, wrong argument counts and more.

It only reads source files. It never runs a script and does not need the Enma compiler. A script of 142 files and 116,000 lines takes about 0.6 seconds. A clean result is no guarantee that a script compiles.

## Install

The linter is a Rust program. You need a current stable Rust toolchain to build it.

Install it from the repository:

```console
cargo install --git https://github.com/get2work/em_lint --locked em_lint
em_lint main.em
```

Or build it in a checkout and start it with `em_lint.py` (Python 3.10 or newer):

```console
git clone https://github.com/get2work/em_lint
cd em_lint/rust
cargo build --release --locked
cd ..
python em_lint.py main.em
```

`em_lint.py` contains no checks. It starts the program and passes on the arguments, the output and the exit code. It takes the first program it finds:

1. the one named in `EM_LINT_PROGRAM`
2. `bin/` beside `em_lint.py`
3. `rust/target/release/` beside `em_lint.py`
4. `PATH`

If there is none, it says so and exits with 2. A copy of `em_lint.py` alone does not work without an installed program.

The examples below use `em_lint`. In a checkout, `python em_lint.py` takes the same arguments.

## Run

```console
em_lint main.em
em_lint --deep main.em
em_lint --deep --json main.em
```

Without an entry file, `main.em` in the current directory is checked. Included files are read and checked with it.

| Exit | `status` | `complete` | Meaning |
| --- | --- | --- | --- |
| 0 | `complete` | `true` | No errors. There may be warnings. |
| 1 | `findings` | `true` | The checks finished and found errors. |
| 2 | `incomplete` | `false` | Invalid input or an incomplete check. |

## Errors and warnings

An **error** makes the exit code 1. A **warning** never does. In text output, errors go to stdout and warnings go to stderr.

A normal run already reports certain type errors and similar mistakes as errors. Less certain findings are warnings. `--deep` turns the findings of `inference`, `template` and `overload` into errors and shows a severity and a confidence for each finding.

`pragma`, `const-order`, `delegate-ref` and `tuple-param` are always warnings.

## Files with and without `main`

**Run `em_lint` on the entry file**, the one that defines `main`. It is checked as a whole program, together with everything it includes.

A file without `main` is treated as a part of a program. What the including file can change is only a warning there: names, overloads, base classes and macros.

| Finding | With `main` | Without `main` |
| --- | --- | --- |
| Unknown function, value or type | error | warning |
| A call that fits no declaration of a function outside a class, by count or type | error | warning |
| Wrong argument count of a host function | error | warning |
| Unknown base class, or a missing member of a class with such a base | error | warning |
| `#if` condition that cannot be evaluated, or an `#error` that a macro can switch off | incomplete (exit 2) | warning |
| A value of the wrong type, such as `int32 v = text;` | error | error |

This also holds with `--deep`. An `#error` that is always reached and an include that is not found end with exit 2 in both.

Unknown names can also be warnings, or stay unreported, when a file uses `import` or `using namespace`, because the linter does not read imported modules.

In a file with `main`, a function or method that is declared and called but has no body is an error.

## Command reference

<!-- generated: help -->

```text
usage: em_lint.py [OPTIONS] [ENTRY.em | --bundle FILE | -]
       em_lint.py --list-rules [--json] | --list-api [--json]
       em_lint.py --version [--json] | --self-test

Offline EnmaScript checks. Certain errors block; other semantic checks run as warnings.

common:
  ENTRY.em         entry file (default: ./main.em), or - for UTF-8 stdin
  --deep           treat inference, template and overload findings as errors;
                   show severity and confidence
  --json           write one JSON result with diagnostics to stdout
  --quiet          hide all text summaries, keep findings and warnings

input:
  --bundle FILE    check a flattened bundle
  --root DIR       fallback include root for disk entries
  -D NAME[=VALUE]  define a macro (repeatable)
  -E, --expand     preprocess only, with #line markers (accepts -D)

rule selection:
  --rules LIST     run only comma-separated rules; semantic rules imply --deep
  --skip LIST      skip comma-separated rules
  --allow NAME     allow a bare host symbol (repeatable)

info:
  --list-rules     list rules and descriptions
  --list-api       list documented API arity checks (partial coverage)
  --version        show the linter version
  --self-test      run built-in smoke tests
  -h, --help       show this help message and exit

Examples:
  python em_lint.py main.em
  python em_lint.py --deep --json main.em

Exit: 0 no blocking findings, 1 blocking findings, 2 invalid or incomplete.
Warnings never block. Possible imports always warn.
```

<!-- /generated: help -->

`--diagnostics` shows severity and confidence without changing which findings are errors.

## Input options

- A relative `ENTRY` is looked up in the current directory first. With `--root DIR`, a missing relative entry is then looked up in `DIR`.
- A quoted include is looked up beside the including file first, then in the entry directory, or in `DIR` if you give `--root DIR`. Put `#pragma once` in included files.
- `--root` only changes where files are looked up. It does not restrict which files are read.
- `--bundle FILE` and `-` (stdin) check source that is already flattened into one text. They reject `#include` and skip the rules `pragma` and `cycle`.
- `-D NAME[=VALUE]` defines a macro. `-E` prints the preprocessed source with `#line` markers and runs no checks.
- `--rules LIST` runs only the named rules (one mistake can fit several rules, and only one of them may report it) and `--skip LIST` leaves rules out. Both take names separated by commas. Naming `inference`, `template` or `overload` in `--rules` implies `--deep` for them.
- `--allow NAME` (repeatable) tells the linter that the host provides `NAME`. It also lets your script declare a type with the name of a host type. It does not add an argument count check for `NAME`.

## JSON output

`--json` writes one JSON object to stdout.

```console
em_lint --deep --json main.em
```

`complete: true` includes exit code 1. Use the exit code or `status` to decide whether a file passed.

- `schema`: the integer `1`.
- `status`, `complete`: see the table under [Run](#run).
- `findings`: the errors, each with `rule`, `file`, `line` and `message`.
- `hint`: optional text on an entry of `findings` or `diagnostics`, present only when the repair is certain. Do not rely on it being there.
- `warnings`, `problems`: arrays of strings. Problems are the reasons a run is incomplete.
- `diagnostics`: errors and warnings, each with `severity` (`error` or `warning`), `confidence` (`low`, `medium` or `high`), `rule`, `file`, `line` and `message`. `file` and `line` can be `null` for a warning without a known place. Confidence is an estimate made by rules, not a guarantee.
- `rules`, `skipped_rules`: the rules that ran and the rules that were left out.
- `files`, `lines`, `ms`: number of files and lines, and the time taken in milliseconds.
- `analysis`: `performed`, `mode` (`auto` or `deep`), the counts `inferred`, `instantiated`, `resolved` and `unresolved`, a `notice`, and the lists `reasons` and `limits`. It can be `null` for an incomplete run.

## Rules

`--list-rules` lists the rules. `--list-rules --json` adds their severities and whether they apply to stdin and bundles.

<!-- generated: rules -->

| Rule | Default | `--deep` | Stdin / bundle | Description |
| --- | --- | --- | --- | --- |
| `pragma` | advisory | advisory | no | recommend #pragma once in included source files |
| `cycle` | error | error | no | report unresolved includes and include cycles |
| `balance` | error | error | yes | find unbalanced braces, parentheses, and brackets |
| `separator` | error | error | yes | find missing or empty separators and empty assignments |
| `undeclared` | error | error | yes | flag unknown names (always advisory without a main, with possible imports, near a real std name, and for called functions, externs or methods never defined) |
| `order` | error | error | yes | find names used too early inside same-file templates |
| `const-order` | advisory | advisory | yes | find file-scope constants initialized before their dependencies |
| `redeclared` | error | error | yes | find duplicate file-scope and namespace declarations and definitions |
| `stmt` | error | error | yes | find statements missing a terminating semicolon and unsupported u/U/u8 literal prefixes |
| `switch` | error | error | yes | find duplicate case and default labels in one switch |
| `arity` | error | error | yes | find free-function and known method calls with an impossible argument count |
| `member` | error | error | yes | find missing or ambiguous members and calls to scalar fields on a known struct or class |
| `type-literal` | error | error | yes | find string and numeric literals used with incompatible types |
| `type-order` | error | error | yes | find types used above their same-file declarations |
| `delegate-ref` | advisory | advisory | yes | find unsafe floating-point reference parameters in delegates |
| `tuple-param` | advisory | advisory | yes | find unsafe string or reference parameters in tuple-returning functions |
| `scope` | error | error | yes | find same-scope redeclarations and locals used before their declaration or after their block |
| `return` | error | error | yes | find incompatible returns and proven non-void fallthrough, through loops and switches |
| `call-type` | error | error | yes | find calls whose known argument types match no overload |
| `intrinsics` | error | error | yes | find evidence-backed invalid intrinsic call shapes |
| `api-arity` | error | error | yes | find host API calls with an undocumented argument count |
| `inference` | advisory | error | yes | check inferred types for incompatible uses |
| `template` | advisory | error | yes | check supported template instantiations |
| `overload` | advisory | error | yes | check calls against known overloads |
| `convert` | error | error | yes | find values that cannot become the wanted type in an initialization, assignment, cast or return |
| `operand` | error | error | yes | find operators, conditions, subscripts, loops and calls on types that do not support them |
| `const` | error | error | yes | find changes to const objects and references that would allow them |
| `access` | error | error | yes | find uses of private and protected members from outside |
| `class` | error | error | yes | find invalid classes, overrides, abstract objects, impossible copies and member initializers |
| `constant` | error | error | yes | find missing or wrong compile-time values, false static_asserts and format strings that do not fit |
| `declaration` | error | error | yes | find invalid default arguments, operators, specifiers, attributes, template parameters and main |
| `literal` | error | error | yes | find escapes the compiler does not know and characters or numbers that do not fit |

<!-- /generated: rules -->

## Example

This initializer lacks a comma:

```cpp
const std::map<std::string, std::string> labels = {
    { "play", "Play / Jouer" },
    { "settings", "Settings / Paramètres" }
    { "quit", "Quit / Quitter" },
};
```

The finding points to the entry after the missing comma:

```text
main.em:4: separator: expected `,` before `{` - this sibling braced initializer entry starts here
  hint: add a comma between the entries
```

## Host API argument counts

The linter knows the argument counts of many EnmaScript and Perception functions and methods. To check only those:

```console
em_lint --rules api-arity main.em
```

Here the declared type of `v` shows that `push_back` needs one argument:

```cpp
void example(std::vector<int32>& v) { v.push_back(); }
```

A call that the linter cannot resolve is skipped. The list is not complete; print it with `--list-api` or `--list-api --json`.

## How it was tested

- All rules ran on more than 90,000 programs that the real Enma compiler had accepted or refused (compile runs only). The aim is that the linter reports no error for code the compiler accepts, and reports what the compiler refuses. It does not fully reach that aim: it misses some mistakes, and a wrong error is possible.
- `rust/tests` holds small programs with their expected results: programs that must give no error, and programs that must keep their finding. Run them with `cargo test --locked` in `rust`.
- `tests/` holds the Python tests of the command line, of `em_lint.py` and of the reference version. Run them from the repository root, after building the program:

```console
python -B -m unittest discover -s tests -p "test_*.py"
python em_lint.py --self-test
```

The compiler is not part of this repository, so the comparison with it cannot be repeated from here alone.

## Limits

- `em_lint` is not a compiler. It does not cover the whole language. Compile and test your script as well.
- It analyzes templates only where it can resolve them. What it cannot resolve may go unreported.
- It does not read imported modules.
- It checks `[[dll(...)]] extern` declarations for syntax and names only. The compiler also needs FFI permission from the host, which most scripts do not have.
- If you find an error for code that compiles, please report it with a small example.

## Reference version

`reference/em_lint.py` is the earlier linter, written in Python with the standard library only. It has fewer rules and is much slower on large scripts. It stays in the repository for comparison. See [rust/README.md](rust/README.md) for the differences.

## Development

[rust/README.md](rust/README.md) describes the sources. After you change the help text or the rules, run `python tests/sync_readme.py` to update the generated parts of this file. `python tests/sync_readme.py --check` only checks them.

`python tests/export_fixtures.py OUT_DIR` writes the test programs of the reference version and the examples of this file to `OUT_DIR`, with a JSON list, so that they can be compiled.

## License

`em_lint` is licensed under the [MIT license](LICENSE).

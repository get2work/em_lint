# em_lint

A Rust command-line linter for EnmaScript (`.em`). Catch syntax errors, unknown names, wrong argument counts and type mismatches without running your script or installing the Enma compiler.

## Quick start

To build from `main`, install [current stable Rust and Cargo](https://rustup.rs/) and run:

```console
cargo install --git https://github.com/get2work/em_lint --branch main --locked em_lint
```

**Prefer a manual download?** The [latest release](https://github.com/get2work/em_lint/releases/latest) has two x64 builds. Neither needs Rust or Cargo to run.

| Archive | Check the archive's SHA-256 digest | Executable |
| --- | --- | --- |
| [Windows x64](https://github.com/get2work/em_lint/releases/latest/download/em_lint-windows-x64.zip) | PowerShell: `Get-FileHash -Algorithm SHA256 em_lint-windows-x64.zip` | `em_lint.exe` |
| [Linux x64](https://github.com/get2work/em_lint/releases/latest/download/em_lint-linux-x64.tar.gz) | `sha256sum em_lint-linux-x64.tar.gz` | `em_lint` |

Compare the digest with the line for your archive in [SHA256SUMS.txt](https://github.com/get2work/em_lint/releases/latest/download/SHA256SUMS.txt) from the same release. Extract only if they match. On Linux, run `chmod +x em_lint` if needed.

Make sure the executable's directory is on `PATH`. Cargo normally uses `~/.cargo/bin` on Linux or `%USERPROFILE%\.cargo\bin` on Windows. After changing `PATH`, restart your terminal and any editor or agent that runs the linter.

From your script's project directory, check the installation and lint your entry file:

```console
em_lint --version
em_lint --self-test
em_lint main.em
```

Use the file that defines `main`. The linter follows `#include` for you. Checking an included file alone can miss errors because names and macros may come from the rest of the program.

## Reading a finding

Save this as `main.em` in an empty directory:

```cpp
const std::map<std::string, std::string> labels = {
    { "play", "Play" },
    { "settings", "Settings" }
    { "quit", "Quit" },
};

int64 main() { return 0; }
```

Run `em_lint --quiet main.em`. The command exits with 1 and prints:

```text
main.em:4: separator: expected `,` before `{` - this sibling braced initializer entry starts here
  hint: add a comma between the entries
```

Line 4 is where the next entry starts. Add a comma **after the closing brace on line 3**, then rerun `em_lint --quiet main.em`. It should exit with 0 and print nothing.

## Common commands

| Command | When to use it |
| --- | --- |
| `em_lint --root . src/main.em` | Search the project root as a fallback for quoted includes. |
| `em_lint --bundle flattened.em` | Check a single, already flattened file with no `#include` directives. |
| `em_lint --deep main.em` | Treat `inference`, `template` and `overload` findings as errors and show confidence. |
| `em_lint --deep --json main.em` | Get one JSON object on stdout for an editor, agent or CI job. |
| `em_lint --help` | Show command-line help. |

## Lint exit codes and JSON

| Exit | `status` | `complete` | What to do |
| --- | --- | --- | --- |
| 0 | `complete` | `true` | No blocking errors. Review any warnings. |
| 1 | `findings` | `true` | Fix the errors and run again. |
| 2 | `incomplete` | `false` | **Not a pass.** Read `problems` and resolve the input or check failure. |

Check the exit code or `status`, not `complete` alone. With `--json` (schema `1`), `diagnostics` includes errors and warnings with `severity`, `rule`, `file`, `line` and `message`. `file` and `line` can be `null` when the location is unknown. Some entries also include a `hint`.

**For a coding agent**, adapt the entry path in this instruction:

> After editing `.em` files, run `em_lint --json --root . main.em` from the project root. Fix errors and rerun on exit 1. If the command is missing or exits 2, report the check as incomplete. Report warnings separately.

## Updates

Linting works offline. **Set `EM_LINT_NO_UPDATE=1` to disable automatic checks** (`$env:EM_LINT_NO_UPDATE='1'` in PowerShell or `export EM_LINT_NO_UPDATE=1` in a Linux shell). This does not disable explicit update commands.

- `em_lint --version` or `em_lint --version --json` reports the installed version locally.
- `em_lint --check-update` compares it with the package version in `rust/Cargo.toml` on GitHub's `main` branch, which can be ahead of the latest release. A successful check exits 0 whether or not an update exists. With `--json`, read `current`, `latest` and `update_available`. On failure the command exits 2; `latest` and `update_available` are `null` and `problems` explains why.
- `em_lint --update` runs the same check and, only for a newer version, builds from `main` with Cargo, checks the version and runs `--self-test` before replacing the running executable. Use this command alone, without `--json`. It needs a writable installation directory and current stable Rust with Cargo in an absolute directory on `PATH`. Windows also requires hard links and keeps the previous executable at the path printed on stderr until you remove it after all old processes exit.

Version checks use system `curl` (`C:\Windows\System32\curl.exe` or `/usr/bin/curl`) over HTTPS. They request only the public manifest, not your scripts or paths. Interactive disk linting can check once every 24 hours and print a notice on stderr. It never installs anything automatically. A failed automatic check is silent and doesn't change the lint result. Stdin, redirected streams, `--quiet`, `--json` linting, `--expand` and recognized CI environments skip automatic checks.

**Manual updates:** Follow the [download and checksum steps](#quick-start), replace the executable on `PATH`, then run `em_lint --self-test`. To reinstall from source without the updater, run:

```console
cargo install --git https://github.com/get2work/em_lint --branch main --locked --force em_lint
```

## Reference

<details>
<summary>Command-line help</summary>

<!-- generated: help -->

```text
usage: em_lint [OPTIONS] [ENTRY.em | --bundle FILE | -]
       em_lint --list-rules [--json] | --list-api [--json]
       em_lint --version [--json] | --self-test
       em_lint --check-update [--json] | --update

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

updates:
  --check-update   check GitHub for a newer version without installing
  --update         build and install a newer version with Cargo
  Interactive disk checks can notify once a day. Set EM_LINT_NO_UPDATE=1 to opt out.
  Manual downloads: https://github.com/get2work/em_lint/releases/latest

Examples:
  em_lint main.em
  em_lint --deep --json main.em

Exit: 0 no blocking findings, 1 blocking findings, 2 invalid or incomplete.
Warnings never block. Possible imports always warn.
```

<!-- /generated: help -->

</details>

<details>
<summary>Rules and severities</summary>

Run `em_lint --list-rules --json` for this table as data, or `em_lint --list-api` for the supported API argument counts. Advisory findings are warnings.

<!-- generated: rules -->

| Rule | Default | `--deep` | Stdin / bundle | Description |
| --- | --- | --- | --- | --- |
| `pragma` | advisory | advisory | no | recommend #pragma once in included source files |
| `cycle` | error | error | no | report unresolved includes and include cycles |
| `balance` | error | error | yes | find unbalanced braces, parentheses, and brackets |
| `separator` | error | error | yes | find missing or empty separators and empty assignments |
| `undeclared` | error | error | yes | flag unknown names (advisory without a main, with possible imports or near a real std name); in a file with main, calls to functions, unbound externs or methods declared but never defined are errors |
| `order` | error | error | yes | find names used too early inside same-file templates |
| `const-order` | advisory | advisory | yes | find file-scope constants initialized before their dependencies |
| `redeclared` | error | error | yes | find duplicate file-scope and namespace declarations and definitions |
| `stmt` | error | error | yes | find statements missing a terminating semicolon and unsupported u/U/u8 literal prefixes |
| `switch` | error | error | yes | find duplicate case and default labels in one switch |
| `arity` | error | error | yes | find free-function and known method calls with an impossible argument count |
| `member` | error | error | yes | find missing or ambiguous members and calls to scalar fields on a known struct or class |
| `type-literal` | error | error | yes | find string and numeric literals used with incompatible types |
| `type-order` | error | error | yes | find types used before their declarations in include order |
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

</details>

<details>
<summary>Includes, fragments and limits</summary>

- Quoted includes resolve beside the including file first, then in the entry directory or the supplied `--root`. The root is a fallback, not a sandbox.
- Stdin (`-`) and `--bundle` reject `#include` and skip `pragma` and `cycle`. Use a disk entry for a multi-file project.
- With `main`, unknown names and calls to declared but undefined functions or methods can block. Without `main`, context-dependent findings may warn or stay silent, even with `--deep`.
- The linter doesn't read imported modules, resolve every template or verify host permissions. A clean check doesn't guarantee compilation.

</details>

<details>
<summary>Build from a checkout or try a CI build</summary>

From the repository root, run `cargo install --path rust --locked`. See the [developer guide](rust/README.md) for tests and project layout.

For a build from a specific commit, sign in to GitHub and open a successful [tests run](https://github.com/get2work/em_lint/actions/workflows/tests.yml) on `main`. Download `portable-windows-latest` or `portable-ubuntu-latest` if still available. Inside the artifact, compare the archive's digest with its accompanying `.sha256` file, then extract the executable as for a manual install.

</details>

## Support

[Report a problem](https://github.com/get2work/em_lint/issues) with `em_lint --version`, the command you ran, a minimal example and the expected and actual results. Remove private code and paths first.

[Changelog](CHANGELOG.md) · [MIT license](LICENSE)

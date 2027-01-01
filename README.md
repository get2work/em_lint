# em_lint

`em_lint` is a command-line linter for EnmaScript (`.em`) projects that use Perception. Run it offline from your editor or in CI to catch syntax errors, unknown names, wrong argument counts and type mismatches without running your script or installing the Enma compiler.

The linter checks only part of the language and API. A clean result doesn't guarantee that your script will compile.

## Quick start

Windows and Linux x64 builds run without Rust or Cargo. Already have `em_lint`? See [Updates](#updates).

### Windows x64 installer

For a new install, paste this line into **Command Prompt or PowerShell**. It uses built-in Windows PowerShell 5.1 and runs [this installer](https://github.com/get2work/em_lint/blob/3efb8d35921bfb8dd238220c4ac9ddbe60dbc556/install.ps1) in memory only after its bytes match the SHA-256 pinned here. No `.ps1` file is saved.

```console
powershell.exe -NoProfile -Command "Set-Variable ErrorActionPreference Stop; [Net.ServicePointManager]::SecurityProtocol='Tls12'; Set-Variable bytes (iwr -UseBasicParsing 'https://raw.githubusercontent.com/get2work/em_lint/3efb8d35921bfb8dd238220c4ac9ddbe60dbc556/install.ps1').RawContentStream.ToArray(); if ((Get-FileHash -InputStream ([IO.MemoryStream]::new((Get-Variable bytes -ValueOnly)))).Hash -ne '3b6aae393479add9f4999aba0ca05b095fc4b90e887c24480eabd15d043c637c') { throw 'Installer SHA-256 mismatch' }; & ([scriptblock]::Create([Text.Encoding]::UTF8.GetString((Get-Variable bytes -ValueOnly))))"
```

You trust this README for the installer and the project's latest stable GitHub release for **both** the executable and its checksum. The installer verifies the checksum and installs `em_lint.exe` in `%LOCALAPPDATA%\Programs\em_lint\bin` without replacing an existing installation. Press Enter to leave `PATH` unchanged, or answer **y** to add that directory to your user `PATH`, then sign out and back in.

**Prefer no script?** In an empty directory, download the standalone binary and checksums with `curl.exe` 7.83+ from either shell:

```console
curl.exe -q -fL --fail-early --no-clobber --proto =https -O "https://github.com/get2work/em_lint/releases/latest/download/{em_lint-windows-x64.exe,SHA256SUMS.txt}"
```

On success, follow [Manual install](#manual-install) starting at step 1 **before running the binary**. If either command is blocked or the release has only archives, use the full manual instructions below.

### Manual install

Open the [latest stable release](https://github.com/get2work/em_lint/releases/latest). Download `SHA256SUMS.txt` and **one** file from the same release:

| Platform | Standalone binary | Archive | Installed name |
| --- | --- | --- | --- |
| Windows x64 | `em_lint-windows-x64.exe` | `em_lint-windows-x64.zip` | `em_lint.exe` |
| Linux x64 | `em_lint-linux-x64` | `em_lint-linux-x64.tar.gz` | `em_lint` |

1. Run `Get-FileHash -Algorithm SHA256 em_lint-windows-x64.exe` in PowerShell or `sha256sum em_lint-linux-x64` on Linux. Substitute the archive name if you downloaded one.
2. Compare the digest with the line for that exact filename in `SHA256SUMS.txt`. **Stop if they differ or the line is missing.**
3. Rename the standalone binary to the installed name above, or extract the archive. On Linux, run `chmod +x em_lint`. Put the executable in a directory on `PATH`, such as `~/.local/bin` on Linux.

### Check the installation

```console
em_lint --version
em_lint --self-test
```

### Use it yourself

From your project root, lint the **entry file** (the file that defines `main`), not individual includes. Both modes check the entry and follow all active `#include` directives. Neither scans every `.em` file in the folder.

| Default | Stricter (`--deep`) |
| --- | --- |
| `em_lint --root . main.em` | `em_lint --deep --root . main.em` |

Both modes run semantic checks. `--deep` shows confidence and turns `inference`, `template` and `overload` warnings into blocking errors. Other warnings stay warnings.

For quoted includes, `em_lint` looks beside the file containing the `#include` first, then in the entry file's directory. `--root .` changes that fallback to the current working directory. `--deep` neither requires nor sets `--root`.

- If `main.em` is at the project root, `em_lint main.em` is enough for the default check.
- If `src/main.em` includes files relative to the project root, use `em_lint --deep --root . src/main.em` for the stricter check.
- Run `em_lint flattened.em` just as you would for any standalone `.em` file. The optional `--bundle` flag rejects active `#include` directives instead of following them.

Fix any errors and rerun the same command.

### Prompt for your AI

```text
After editing .em files, run this from the project root:
em_lint --deep --json --root . main.em
Replace main.em with the path to the file that defines main.
Exit 0: no blocking errors. Exit 1: fix the errors and rerun.
Exit 2 or command missing: explain why the check is incomplete. Don't report a pass.
Report warnings separately. Don't compile or run the script unless I ask.
```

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

## Did `em_lint` miss an error?

If Perception rejects a script that `em_lint` didn't flag, [open a GitHub issue](https://github.com/get2work/em_lint/issues/new) so we can reproduce and fix the missed check. Include:

- The exact Perception compiler error, its file, line and column, and your Perception version if known.
- The output of `em_lint --version`, the command you ran and its output. If it printed nothing, say so.
- If safe to share, the smallest runnable `.em` example that reproduces the error, with any required includes or definitions.

Issues are public. Redact private code, paths and credentials from both the example and the output before posting.

## Common commands

| Command | When to use it |
| --- | --- |
| `em_lint --root . src/main.em` | Check a nested entry with project-relative includes in default mode. |
| `em_lint --bundle flattened.em` | Check a single, already flattened file with no `#include` directives. |
| `em_lint --deep main.em` | Run the stricter check with the default include search. |
| `em_lint --deep --json main.em` | Get one JSON object on stdout for an editor, agent or CI job. |
| `em_lint --help` | Show command-line help. |

## Lint exit codes and JSON

| Exit | `status` | `complete` | What to do |
| --- | --- | --- | --- |
| 0 | `complete` | `true` | No blocking errors. Review any warnings. |
| 1 | `findings` | `true` | Fix the errors and run again. |
| 2 | `incomplete` | `false` | **Not a pass.** Read `problems` and resolve the input or check failure. |

Check the exit code or `status`, not `complete` alone. With `--json` (schema `1`), `diagnostics` includes errors and warnings with `severity`, `rule`, `file`, `line` and `message`. `file` and `line` can be `null` when the location is unknown. Some entries also include a `hint`.

A malformed exponent such as `28e` or a duplicate macro parameter can stop linting with a blocking error (exit 1) before type checks run. `"complete": true` doesn't mean every rule ran. Fix the error and rerun the linter. Unresolved includes still yield `incomplete` (exit 2).

## Updates

Run `em_lint --update` to update in place. There's no need to reinstall. The updater uses GitHub's **latest stable release** (`vX.Y.Z`), not `main`.

| Command | What it does |
| --- | --- |
| `em_lint --check-update` | Check without installing. Add `--json` for `current`, `latest` and `update_available`. |
| `em_lint --update` | On Windows and Linux x64, download the binary and `SHA256SUMS.txt` from the same release tag and verify the digest. No Cargo required. |
| `em_lint --update --source` | Build that release tag instead, using [stable Rust and Cargo](https://rustup.rs/). Cargo must be in an absolute directory on `PATH`. |

If no binary is available for your platform, use `--update --source`; the updater never switches to Cargo automatically. Both install commands act only on a newer release. They check its version and run `--self-test` before replacing the running executable. The installation directory must be writable. Windows also requires hard links and keeps a backup at the path printed on stderr. Remove it after all old processes exit.

A successful check exits 0 whether or not an update exists. A failed check exits 2; in JSON, `latest` and `update_available` are `null` and `problems` explains why. Only the check supports `--json`, not the install commands.

**Offline use:** Linting works offline and never installs updates automatically. Interactive disk linting can check once every 24 hours and print a notice on stderr. Automatic checks fail silently and never change the lint result. Stdin, redirected streams, `--quiet`, `--json` linting, `--expand` and recognized CI environments skip them.

Set `EM_LINT_NO_UPDATE=1` to disable automatic checks (`$env:EM_LINT_NO_UPDATE='1'` in PowerShell or `export EM_LINT_NO_UPDATE=1` on Linux). Explicit update commands still work. CLI update checks use system `curl` (`C:\Windows\System32\curl.exe` or `/usr/bin/curl`) over HTTPS to request release metadata without sending scripts or paths.

## Testing v0.4.8

Before updating the package version, we ran this release's linter code offline on **139,987 stored programs** with the default rules and compared the results with recorded compiler verdicts.

- **89,585 rejected by the compiler:** `em_lint` reported blocking errors for **86,832 (96.93%)**, 371 more than in v0.4.6. It missed 2,405. The remaining 348 checks were incomplete and don't count as detections.
- **50,402 accepted by the compiler:** We observed no false blocking errors. Of these programs, 89 needed a second check with `--root` to resolve includes.

These results describe this benchmark, not accuracy on every script. Separately, 892 Rust tests passed and 2 were ignored. The stress test harness recorded no faults in 6,716 runs.

## Reference

<details>
<summary>Command-line help</summary>

<!-- generated: help -->

```text
usage: em_lint [OPTIONS] [ENTRY.em | --bundle FILE | -]
       em_lint --list-rules [--json] | --list-api [--json]
       em_lint --version [--json] | --self-test
       em_lint --check-update [--json] | --update [--source]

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
  --check-update   check GitHub for a newer stable release without installing
  --update         verify and install a newer prebuilt binary (Windows and Linux x64)
  --source         with --update, build the release with Cargo instead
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

With [stable Rust and Cargo](https://rustup.rs/), run `cargo install --path rust --locked` from the repository root. To install a published tag without a checkout, replace `vX.Y.Z` with the release tag:

```console
cargo install --git https://github.com/get2work/em_lint --tag vX.Y.Z --locked em_lint
```

Cargo normally installs to `~/.cargo/bin` on Linux or `%USERPROFILE%\.cargo\bin` on Windows. See the [developer guide](rust/README.md) for tests and project layout.

For a build from a specific commit, sign in to GitHub and open a successful [tests run](https://github.com/get2work/em_lint/actions/workflows/tests.yml) on `main`. Download `portable-windows-latest` or `portable-ubuntu-latest` if still available. Inside the artifact, compare the binary or archive digest with its accompanying `.sha256` file, then follow the [manual install](#manual-install) steps to rename or extract the executable.

</details>

## Support

[GitHub issues](https://github.com/get2work/em_lint/issues) · [Changelog](CHANGELOG.md) · [MIT license](LICENSE)

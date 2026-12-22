# em_lint

`em_lint` is a fast, offline static linter that catches common EnmaScript mistakes before a full compile.

## Quick start

With Python 3.10+, all you need is [em_lint.py](em_lint.py). It uses only the standard library and never executes EnmaScript.

```console
python em_lint.py main.em
python em_lint.py --deep main.em
```

Both commands run the same checks, including function and API argument counts. Omit the entry file to lint `main.em` in the current directory.

| Check or output | Default (auto) | `--deep` |
| --- | --- | --- |
| Inference, template instantiation, overload resolution | Warnings | Errors |
| Unknown names | Warnings | Errors unless possibly imported |
| Text diagnostics | Location, rule, message | Also severity and confidence |

## For agents / CI

Use strict checks and parse a single JSON object from stdout:

```console
python em_lint.py --deep --json main.em
```

| Exit | `status` | `complete` | Meaning |
| --- | --- | --- | --- |
| 0 | `complete` | `true` | No blocking findings. Warnings may remain. |
| 1 | `findings` | `true` | Checks finished and found errors. |
| 2 | `incomplete` | `false` | Invalid input or incomplete check. Read `problems`. |

**`complete: true` includes exit 1.** Use the exit code or `status` to decide whether lint passed.

Lint report fields:

- `schema`: integer `1`. `status` and `complete` are described above.
- `findings`: blocking errors, each with `rule`, `file`, `line` and `message`.
- `hint`: optional string on a `findings` or `diagnostics` entry, present only when the repair is certain. Don’t rely on it being there.
- `warnings` and `problems`: arrays of strings. Warnings are advisory; problems prevent completion.
- `diagnostics`: errors and warnings, each with `severity` (`error` or `warning`), `confidence` (`low`, `medium` or `high`), `rule`, `file`, `line` and `message`. A warning without a known location can have `null` for `file` and `line`. Confidence is a rule-based estimate, not a guarantee.
- `rules` and `skipped_rules`: arrays of effective and skipped rule names. `files` and `lines` are counts; `ms` is elapsed time in milliseconds.
- `analysis`: `performed` (boolean), `mode` (`auto` or `deep`), counts `inferred`, `instantiated`, `resolved` and `unresolved`, a `notice` string and optional `reasons` (strings). `performed` is false if no semantic rules were selected. `analysis` can be `null` on incomplete runs.

## Command reference

<!-- generated: help -->

```text
usage: em_lint.py [OPTIONS] [ENTRY.em | --bundle FILE | -]
       em_lint.py --list-rules [--json] | --list-api [--json]
       em_lint.py --version [--json] | --self-test

Offline EnmaScript checks. Semantic checks run automatically as warnings.

common:
  ENTRY.em         entry file (default: ./main.em), or - for UTF-8 stdin
  --deep           treat inference, template, overload and undeclared findings as errors
                   (except possible imports); show severity and confidence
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

## Rules

`--list-rules --json` lists each rule’s name, description, default and deep severity, whether it runs by default or only with `--deep`, and whether it applies to stdin and bundles.

<!-- generated: rules -->

| Rule | Default | `--deep` | Stdin / bundle | Description |
| --- | --- | --- | --- | --- |
| `pragma` | advisory | advisory | no | recommend #pragma once in included source files |
| `cycle` | error | error | no | report unresolved includes and include cycles |
| `balance` | error | error | yes | find unbalanced braces, parentheses, and brackets |
| `separator` | error | error | yes | find missing or empty separators and empty assignments |
| `undeclared` | advisory | error | yes | flag unknown names (strict with --deep or explicit selection; possible imports, unknown lower-case values and called functions, externs or methods never defined always advisory) |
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

<!-- /generated: rules -->

## Worked example

For example, this self-contained initializer is missing a comma:

```cpp
const std::map<std::string, std::string> labels = {
    { "play", "Play / Jouer" },
    { "settings", "Settings / Paramètres" }
    { "quit", "Quit / Quitter" },
};
```

The finding points to the next sibling entry:

```text
main.em:4: separator: expected `,` before `{` - this sibling braced initializer entry starts here
  hint: add a comma between the entries
```

Add a comma after the `Settings / Paramètres` entry on line 3. A `hint` line (and a `hint` field in `--json`) appears only when the repair is certain.

## API coverage

To check only API argument counts (arity), run:

```console
python em_lint.py --rules api-arity main.em
```

`api-arity` reports calls whose argument count falls outside every documented range for the matching API. For example, the declared type of `v` lets the linter tell that `push_back` expects one argument but got none:

```cpp
void example(std::vector<int32>& v) { v.push_back(); }
```

This static check skips ambiguous or unsupported calls. It doesn’t verify argument types or runtime availability. It also follows a documented result type through a call chain, such as `get_key_state(1).down(1)`. Argument counts and types are not checked in an `if constexpr` arm that may be discarded, or in a template nothing calls, because the compiler doesn’t check them there either.

List the built-in inventory as text or JSON:

```console
python em_lint.py --list-api
python em_lint.py --list-api --json
```

The inventory covers free functions, qualified names and methods, but it isn’t exhaustive. Ranges include both endpoints. Only arguments inside the call’s parentheses count, not template arguments or the receiver.

## Preprocessing and deep analysis

Both default lint and `--deep` expand macros, select active conditional branches, and honor include guards.

```console
python em_lint.py -DDEBUG=1 main.em
python em_lint.py -DDEBUG=1 -E main.em
```

`-D` defines a macro without changing strictness. Repeat it for more macros. The first command lints the active branch. `-E` only prints expanded source with `#line` markers, without running checks.

Analysis is static and bounded. It instantiates supported function templates only for concrete calls it can resolve, not every possible type or runtime value. Unknown conversions and unsupported constructs may remain unresolved.

Both modes report semantic counts under `analysis` with `--json`. A nonzero `unresolved` count alone does not cause a failing exit status.

## Input and rule selection

- A relative `ENTRY` is looked up in the current working directory first. With `--root DIR`, a missing relative entry then falls back to `DIR`.
- Quoted includes resolve beside the including file first, then from the fallback root: the entry directory by default, or `--root DIR` when supplied. Put `#pragma once` in included modules.
- `--root` changes lookup only. It does not restrict file access to that directory.
- `--bundle FILE` and stdin (`-`) check already-flattened input. Both reject live includes and skip the closure-only `pragma` and `cycle` rules. Use `python em_lint.py -` for stdin, not `--bundle -`.
- `--rules LIST` selects only the named rules; `--skip LIST` removes rules. Both accept comma-separated names. Selecting `inference`, `template` or `overload` explicitly implies `--deep` for the selected rules.
- Repeat `--allow NAME` to permit extra bare host names. This doesn’t add a signature for `api-arity`.

## Warnings and exit status

`pragma`, `const-order`, `delegate-ref` and `tuple-param` never block. Semantic warnings in auto mode do not replace blocking errors. `--deep` makes semantic findings and unknown names blocking (exit 1). Selecting `undeclared` explicitly also makes unknown names blocking. A name that might come from an unindexed import still produces a warning, and so do `function 'X' is declared at F:L but never defined` and `method 'S::m' is declared at F:L but never defined`: the host may register natives the linter can't see.

Text mode sends warnings to stderr. `--quiet` hides all summaries but keeps findings and warnings. `--diagnostics` still shows severity and confidence without changing strictness. See [For agents / CI](#for-agents--ci) for exit codes and JSON fields.

## Scope

Checks cover selected syntax, lexical scope, returns, free-call arity, and some EnmaScript and Perception API calls. Neither mode covers the full language or reproduces the compiler’s behavior. A clean result does not replace compiling and testing.

Unknown lower-case value names (`int32 y = missing;`) only warn, even with `--deep`, once per file, and are judged only in a file that defines `main` and has no `import` or `using namespace`; a file without `main` is treated as a fragment whose globals may come from the file that includes it. A prototype, a plain `extern` or an in-class method that is called but never defined only warns, because the host may register a native under that signature.

The linter checks `[[dll(...)]] extern` declarations for syntax and names only; the compiler also requires host FFI permission, which most scripts don’t have.

## Tests

CI runs the optional standard-library CLI tests in `tests/`. To run them locally from the standalone repository root:

```console
python -B -m unittest discover -s tests -p "test_*.py"
```

Run `python em_lint.py --self-test` for the built-in smoke checks. After changing help or rule metadata, run `python tests/sync_readme.py` to regenerate the marked sections above. `python tests/sync_readme.py --check` checks for drift without writing; CI runs it through the test suite.

Run `python tests/export_fixtures.py _scratch/fixtures` to export the test, README and self-test fixtures with a JSON manifest for compiler validation. Fixtures marked `ffi` need host FFI permission to compile, so their `compile_proof` names control variants that carry the compile proof instead.

## License

`em_lint` is licensed under the [MIT license](LICENSE).

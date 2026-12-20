# em_lint

`em_lint` is a fast, offline static linter that catches common EnmaScript mistakes before a full compile.

## Quick start

The standalone [em_lint.py](em_lint.py) requires Python 3.10+ and uses only the standard library. There are no external dependencies.

Pass your entry file to run the default checks. Deep analysis is opt-in, and the linter never executes EnmaScript.

```console
python em_lint.py main.em
python em_lint.py --self-test
```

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
```

Add a comma after the `Settings / Paramètres` entry on line 3.

## Useful commands

```console
python em_lint.py main.em --json
python em_lint.py --rules separator,api-arity main.em
python em_lint.py - < main.em
```

The last form uses POSIX-shell redirection; `-` reads one flattened script from stdin. Use `python em_lint.py -`, not `--bundle -`.

## API coverage

To check only API argument counts (arity), run:

```console
python em_lint.py --rules api-arity main.em
```

`api-arity` reports calls whose argument count falls outside every documented range for the matching API. For example, the declared type of `v` lets the linter tell that `push_back` expects one argument but got none:

```cpp
void example(std::vector<int32>& v) { v.push_back(); }
```

This static check skips ambiguous or unsupported calls. It doesn’t verify argument types or runtime availability.

List the built-in inventory as text or JSON:

```console
python em_lint.py --list-api
python em_lint.py --list-api --json
```

The inventory covers free functions, qualified names and methods, but it isn’t exhaustive. Ranges include both endpoints. Only arguments inside the call’s parentheses count, not template arguments or the receiver.

## Preprocessing and deep analysis

Both default lint and `--deep` expand macros, select active conditional branches, and honor include guards.

```console
python em_lint.py --deep main.em
python em_lint.py -DDEBUG=1 -E main.em
```

`--deep` adds semantic checks for type inference, template instantiation, and overload resolution. When linting, `-D` implies `--deep`. Repeat `-D` to define more macros.

`-E` only prints expanded source with `#line` markers. The second command defines `DEBUG` as `1` without running checks.

Analysis is static and bounded. It instantiates supported function templates only for concrete calls it can resolve, not every possible type or runtime value. Unknown conversions and unsupported constructs may remain unresolved.

`--deep --json` reports `inferred`, `instantiated`, `resolved`, and `unresolved` counts under `analysis`. A nonzero `unresolved` count alone does not cause a failing exit status.

## Command reference

```text
python em_lint.py [OPTIONS] [ENTRY]
```

- A relative `ENTRY` is looked up in the current working directory first. With `--root DIR`, a missing relative entry then falls back to `DIR`.
- Quoted includes resolve beside the including file first, then from the fallback root: the entry directory by default, or `--root DIR` when supplied. Put `#pragma once` in included modules.
- `--bundle FILE` and stdin (`-`) check already-flattened input. Both reject live includes and skip the closure-only `pragma` and `cycle` rules.
- `--rules LIST` selects rules; `--skip LIST` removes rules. Both accept comma-separated names. `--list-rules` prints the available names.
- Repeat `--allow NAME` to permit extra bare host names. This doesn’t add a signature for `api-arity`.
- `--quiet` hides the clean summary; `--json` emits machine-readable output; `--self-test` runs smoke checks.

## Warnings and exit status

`pragma`, `const-order`, `delegate-ref`, and `tuple-param` give advice without failing lint. Review warnings on stderr in text mode or in the `warnings` array with `--json`.

Unknown external names also produce warnings in normal mode. Use `--rules undeclared` for stricter name checking.

- `0`: Selected checks completed without blocking findings. Warnings may remain.
- `1`: One or more checks reported errors.
- `2`: Invalid input or an incomplete check, such as unreadable source, an invalid include, or an empty rule selection.

## Scope

Checks cover selected syntax, lexical scope, returns, free-call arity, and some EnmaScript and Perception API calls. Neither mode covers the full language or reproduces the compiler’s behavior. A clean result does not replace compiling and testing.

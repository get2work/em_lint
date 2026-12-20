# em_lint

`em_lint` is a fast, offline static linter that catches common EnmaScript mistakes before a full compile.

## Quick start

Pass your entry file to [em_lint.py](em_lint.py). The default run uses the same 20 checks, skips deep analysis, and never executes EnmaScript.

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

## Opt-in deep analysis

```console
python em_lint.py --deep main.em
python em_lint.py -DDEBUG=1 -E main.em
```

`--deep` preprocesses the source before linting and adds checks for type inference, template instantiation, and overload resolution. When linting, `-D` implies `--deep`. Repeat `-D` to define more macros.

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
- Repeat `--allow NAME` to permit extra bare host functions. `--quiet` hides the clean summary; `--json` emits machine-readable output; `--self-test` runs smoke checks.

Exit status `0` means a complete, clean check; `1` means findings; `2` means invalid input or an incomplete check. Unreadable source, an invalid include, and an empty effective rule selection all exit `2`.

## Scope

Checks cover selected syntax, lexical scope, returns, free-call arity, and some EnmaScript and Perception API calls. Neither mode covers the full language or reproduces the compiler’s behavior. A clean result does not replace compiling and testing.

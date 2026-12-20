# em_lint

`em_lint` is a fast, offline static linter that catches common EnmaScript mistakes before a full compile.

## Quick start

Run [em_lint.py](em_lint.py) from anywhere and pass your entry file. It needs only Python 3.10+ and the standard library, reads source without executing EnmaScript, and does not require Perception.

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

Rules cover selected syntax, lexical scope, returns, free-call arity, and documented EnmaScript and Perception API calls; API coverage is selective. The linter does not fully expand macros, infer dynamic types, instantiate every template, or reproduce overload ranking, so a clean result is an early gate rather than a replacement for compiling and testing.

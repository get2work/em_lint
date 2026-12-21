# Changelog

## 0.2.0 (Unreleased)

Changes since `5da1ca3`:

- **Exit-code change:** `--deep` now treats unknown names as `undeclared` errors (exit 1 instead of 0). Possible imports still warn. Use `--allow NAME` for known host symbols.
- Default lint now runs inference, template and overload checks as warnings without replacing blocking errors. `--deep` makes them errors and shows severity and confidence. Explicitly selecting a semantic rule still implies `--deep`.
- `--json` now includes `schema: 1` and `diagnostics`. Lint reports include `analysis` by default, with `mode` set to `auto` or `deep`. `--diagnostics` still works for text output.
- With no input, lint looks for `main.em` in the current directory. `-D` defines macros without enabling `--deep`.
- Grouped `--help` and added `--list-rules --json`. Long options require exact names (`--d` remains an alias for `--deep`). CI checks the generated README reference.
- `--version` prints `em_lint 0.2.0`.
- Argument counting now reads delimiter tokens, keeping commas inside nested generics separate from parameter separators. It distinguishes template brackets from operators such as `<=` and `<<` in default expressions.
- Semantic analysis now infers field types in expressions like `rows[i].id` for vectors of known structs and uses captured locals to infer types inside simple `[&]()` lambdas.
- Semantic analysis distinguishes supported container specializations when ranking overloads, including nested containers.
- Name checks no longer mistake exponents, suffixes or hexadecimal digits in numeric literals for identifiers.
- Name checks treat the wide-literal prefix `L` (and `LR`) as part of the string or char literal, so `L"a"` no longer reports `undefined symbol 'L000'`. Only `L` is recognised because Enma has no `u`, `U` or `u8` literals, so `U"a"` is still the name `U` followed by a string.
- `undeclared` recognizes attributed `extern` prototypes such as `[[dll(...)]] extern uint32 ticks();`.
- `redeclared` reports function definitions and initialized variable definitions repeated by repeated unguarded includes, even when both copies map to the same file and line. Prototypes, types, `extern`, `typedef` and `namespace` heads are not reported.
- `stmt` reports a missing semicolon after a struct or class definition, including at end of file.
- `stmt` catches a missing semicolon after an initialized declaration on the same line as the opening `{`.
- `switch` reports repeated simple `case` labels and duplicate `default` labels within one switch.
- `arity` checks user-defined methods on explicitly typed receivers, accounting for overloads, defaults and variadic parameters.
- `member` flags calls to scalar fields and no longer treats method parameters as members.
- `api-arity` and `--list-api` cover `register_routine` (two arguments) and `unregister_routine` (one).
- `api-arity` recognizes `auto` receivers initialized by direct standard-library constructors such as `std::vector<int32>()`.
- Optional standard-library CLI tests in `tests/` run in CI. Only `em_lint.py` is needed at runtime.
- Added the [MIT license](LICENSE) for `em_lint`.

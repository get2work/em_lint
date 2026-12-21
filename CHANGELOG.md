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
- Name checks treat the wide-literal prefix `L` (and `LR`) as part of the string or char literal, so `L"a"` no longer reports `undefined symbol 'L000'`. Unknown-name messages show the name as written (`UTF"a"` reports `UTF`, not `UTF000`).
- `undeclared` recognizes attributed `extern` prototypes such as `[[dll(...)]] extern uint32 ticks();`.
- `undeclared` warns about plain calls of a function that only has file-scope prototypes, with the message `function 'ticks' is declared but never defined` on each call line rather than the prototype line. This warning is always advisory, even under `--deep` or `--rules undeclared`, because the host may register natives the linter can't see; it never changes the exit code. A plain call is `ticks(...)` after `;` or a brace in a body, `(`, an argument `,`, `=`, `return`, `!`, `&&`, `||`, `?`, `:`, a control head, a cast or an operator. If the name appears any other way (a declaration of any kind, a definition, `&ticks`, `::ticks()`, an argument without a call, a default argument, a member access, a macro), or the file has an out-of-line `X::f() { }` body or `decltype`, the name is not reported at all. Calls inside a template or `auto`-parameter function count only when that function is reached by plain calls, and a name used anywhere inside an `if constexpr` statement is not reported. A plain `extern` prototype, or one with an attribute other than `dll`, keeps the blocking 0.1.x `undefined function 'ticks'` findings on the prototype line and every call line, and this check adds warnings only for the calls those miss. A `[[dll(...)]]` prototype is bound by the host and never reported; `dll(` inside a string or another attribute's arguments does not count.
- `redeclared` reports function definitions and variable definitions repeated by repeated unguarded includes, even when both copies map to the same file and line. This includes uninitialized file- and namespace-scope variables such as `std::vector<int32> items;` and struct, class or enum definitions. Copies included into different namespaces are separate and not reported. Prototypes, forward declarations, `extern`, `typedef` and `namespace` heads are not reported.
- `stmt` reports a missing semicolon after a struct or class definition, including at end of file.
- `stmt` catches a missing semicolon after an initialized declaration on the same line as the opening `{`.
- `stmt` reports the `u`, `U` and `u8` literal prefixes (and `uR`, `UR`, `u8R`), which Enma does not support, unless a macro has that name. `U"a"` is now one blocking `stmt` error instead of an `undeclared` warning for `U000`.
- `stmt` reports a missing semicolon before a string or char literal on the next line of the same file, after a number, name or call. Adjacent string literals still concatenate without a finding.
- `stmt` no longer reports a member-call chain continued on the next line (`.append("b")`) after an expression ending in `)` or `]`: an assignment, a `return`, a member access, a plain call or subscript, or another chain line. After a declarator such as `S t`, `S t(1)` or `S t[2]`, or a statement with a top-level comma such as `S a = n(), b(1)`, the line is still reported.
- `switch` reports repeated simple `case` labels and duplicate `default` labels within one switch.
- `arity` checks user-defined methods on explicitly typed receivers, accounting for overloads, defaults and variadic parameters.
- `member` flags calls to scalar fields and no longer treats method parameters as members.
- `member` follows public inheritance through several levels and multiple public bases, including a base such as `A<int32>` when the class template `A` is defined in the closure. Private or protected bases, and templates it can't find, still don't contribute members.
- `api-arity` and `--list-api` cover `register_routine` (two arguments) and `unregister_routine` (one).
- `api-arity` recognizes `auto` receivers initialized by direct standard-library constructors such as `std::vector<int32>()`.
- Optional standard-library CLI tests in `tests/` run in CI. Only `em_lint.py` is needed at runtime.
- Added the [MIT license](LICENSE) for `em_lint`.

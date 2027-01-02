# Changelog

## 0.4.10 (2027-01-02)

### Fixed

The linter no longer reports these false errors:

- Errors in a class, template or function that nothing uses, when unrelated code only shares its name. That can be a method, field, variable, enumerator or a member of another namespace. For example, calling a method named `box` no longer counts as a use of an unused class template `box`.
- `stmt`: a qualified template such as `std::pair<A, B>` in an initializer or default argument beside a variable named `pair`. The same goes for `::two<A, B>()` beside a variable named `two` and for a lambda result type such as `-> map<A, B> {`.
- `call-type`: calls of a delegate field, parameter or variable that has the same name as a function.
- `undeclared`: functions and other names that your code adds to `namespace std` after `using namespace std;`.
- `stmt`: a calculated size in an expression, such as `std::array<T, N + 1>{}`.

## 0.4.9 (2027-01-02)

### Fixed

The linter no longer reports these false errors:

- `stmt`, `undeclared` and `member`: `List<int64> all;` when a method, field, variable, parameter, enumerator or function named `List` is nearer than the class template.
- `undeclared`: a host name without its namespace inside that namespace, such as `get_text_size` in `namespace render { ... }`. The same goes for `vk`, `kernel` and `std`.

Thanks to @313xx for both fixes ([#1](https://github.com/get2work/em_lint/pull/1)).

### New lint checks

- `return` catches more missing return values in explicit function template specializations and in methods called on partially specialized classes.
- When a call uses a default argument, the linter catches more unknown names, missing members and incompatible arguments in the default expression.
- `order` catches more uses of a concept before its definition. `declaration` can flag a missing `...` in a parameter type when the program calls the variadic function template.
- An unmatched `#endif`, an `#elif` after `#else` or a missing comma between macro parameters can now produce a blocking error (exit 1) instead of an incomplete check (exit 2).

## 0.4.8 (2027-01-01)

### New lint checks

- The linter can now report malformed `#if` expressions, invalid `#line` directives and wrong argument counts in macro calls as blocking errors (exit 1) instead of incomplete checks (exit 2).
- `undeclared` catches more missing namespace qualifiers, such as the missing `std::` on the inner `vector` in `std::vector<vector<int32>>`.
- `call-type` checks more smart pointer arguments passed to lambdas and delegates. It also catches more template deduction failures inside `noexcept`, such as `noexcept(std::max(1, "a"))`.
- `class` catches invalid `auto` fields in more class template specializations when the program creates an object of that type.

## 0.4.6 (2027-01-01)

### New lint checks

- `call-type` catches more invalid constructor calls in initializer lists, including pairs and variants in vectors and maps.
- `call-type` checks more smart pointer conversions and catches more cases where `std::make_shared` forwards an argument the constructor can't accept.
- `call-type` reports more cases where the compiler can't deduce template arguments, including calls inside `std::sort` callbacks and `std::format` calls that use map keys.

### Fixed

- Library builds with individual Cargo features now pull in the other features they need.

## 0.4.5 (2027-01-01)

### New lint checks

- `call-type` catches more invalid constructor conversions involving smart pointers and variants, including in initializer lists for containers of pairs.
- `call-type` reports more calls where template arguments can't be deduced. `api-arity` catches more library calls with the wrong number of arguments.
- `member` flags calls such as `panel.paint()` when `panel` is a function and you meant `panel().paint()`.

### Fixed

- The linter preserves more independent template and type inference diagnostics on the same line.

## 0.4.4 (2026-12-30)

### New lint checks

- A malformed number such as `28e` or a duplicate macro parameter can now stop linting with an error (exit 1) before type checks run. Fix the error and rerun the linter.
- `call-type` catches more constructor calls with incompatible smart pointers and more cases where a nested call prevents template argument deduction.
- `constant` suggests splitting large `std::format` calls that may hit the compiler's nesting limit. This is only a warning, even with `--deep`.

### Fixed

- `--allow NAME` still permits a clash with a host name but no longer hides conflicting declarations of that name in your own code.

## 0.4.3 (2026-12-29)

### New lint checks

- `undeclared` catches more calls to an overload that has no definition, even when another overload has a body.
- The linter checks more default arguments used by calls to function templates and distinguishes property reads from writes when checking getters and setters. For example, it can report a bare `return;` in a non-void getter without flagging it in the setter.

### Fixed

- `--allow NAME` now covers more missing parameter types and names in `sizeof`, `decltype` and `typeid`. Allowing a local variable's name no longer hides a missing constructor definition.

### Documentation

- The [Windows x64 installation instructions](README.md#windows-x64-installer) now include a single command for Command Prompt or PowerShell that verifies the installer's SHA-256 before running it.

## 0.4.2 (2026-12-28)

### Changed

- Update checks now use GitHub's latest stable release instead of `main`. On Windows and Linux x64, `em_lint --update` downloads the binary and `SHA256SUMS.txt` from that release tag, verifies the digest and checks the version and `--self-test` before replacing the executable. Cargo is no longer required. Use `em_lint --update --source` to build the same tag with Cargo instead.
- **Upgrading from 0.4.1:** [Install 0.4.2 manually](README.md#manual-install) once, replacing the executable on `PATH`. Alternatively, 0.4.1's `em_lint --update` can build from `main` with Cargo. Binary updates start with 0.4.2.

### Added

- Standalone `em_lint-windows-x64.exe` and `em_lint-linux-x64` alongside the ZIP and tar.gz archives.
- A [Windows x64 PowerShell installer](README.md#windows-x64-installer) for new per-user installations. It changes the user `PATH` only with confirmation.

### New lint checks

- `stmt` catches anonymous namespaces inside functions, missing separators in enums and switch labels such as `case 0 ... 3:`. `return` catches more paths that reach the end of a function with an inferred or trailing return type.
- `class` and `declaration` catch more errors in local classes, including a constructor that initializes the same field twice in a discarded `if constexpr` branch.
- `constant` reports negative or fractional `std::array` sizes and more false `static_assert` tests involving `std::is_convertible_v` or the type of a conditional expression.
- `undeclared` catches calls to an undefined overload even when another overload has a body. `member` catches `buffer->items[0]` when binding a reference and `buffer` is an object rather than a pointer.
- `operand` and `const` catch incompatible algorithms and iterators, such as sorting a `std::list` or using `std::fill` to overwrite set keys. `convert` catches assignments such as a `color` to a `json_value`.
- `call-type` catches more functions, function pointers and delegates passed instead of values, such as `log_base(8.0, radix)` instead of `log_base(8.0, radix())`.

## 0.4.1 (2026-12-28)

### Breaking changes

- `em_lint` is now a standalone Rust command. [Install it on `PATH`](README.md#quick-start) and run `em_lint main.em`. For integrations, invoke `em_lint --json main.em` as a subprocess, read stdout and check the exit code.
- A normal run reports more errors: wrong types, unknown names in a file with `main`, and the findings of the new rules. A script that passed 0.3.0 can now exit with 1.
- `--rules inference` and `--rules overload` alone report less: `convert` and `call-type` now report wrong types in assignments and calls. Leave `--rules` out, or name these rules too.
- Lint the entry file that defines `main`. In a whole program, unknown lower-case values and calls to declared but undefined functions, unbound externs or methods can be `undeclared` errors. In a fragment without `main`, findings that depend on the including file may warn or stay silent, even with `--deep`.

### Added

- [Manual downloads](https://github.com/get2work/em_lint/releases/latest) for Windows and Linux x64, with SHA-256 checksums.
- `--check-update` checks the package version on `main` using system `curl` and supports `--json`. Only an explicit `em_lint --update` builds a newer version with Cargo and replaces the executable after verification.
- Interactive checks of files on disk can show an update notice on stderr at most once a day. Set `EM_LINT_NO_UPDATE=1` to disable automatic checks. See [Updates](README.md#updates) for requirements and manual alternatives.
- A type model and eight rules: `convert`, `operand`, `const`, `access`, `class`, `constant`, `declaration` and `literal`. The linter now reports many more of the mistakes the Enma compiler refuses.
- Checks run on several threads.
- Use `em_lint --version --json` to read the installed version. The CLI tests now run in Rust. CI runs them and checks the installed command on `PATH` on Windows and Linux.
- `call-type` reports some calls returned from `main` where the compiler cannot check `requires { a.size(); }` even with another overload: an unconstrained template or a function that needs an integer-to-floating-point conversion.
- Smart pointer checks catch `p.reset(nullptr)` on a `std::shared_ptr`, ambiguous local declarations such as `std::unique_ptr<Item> p(0);` and attempts to fill a vector of unique pointers with `nullptr`.
- Constructor checks catch more wrong arguments for single-field records, such as `std::make_unique<Row>(1.5)` for a `std::string` field, and some string literals forwarded to constructor templates by `std::make_unique` or `emplace_back`.
- `call-type` catches more template deduction failures involving delegate results or members of `operator()` results. It also checks calls such as `f(std::move(n))` when `n` is a local `int32` and `f` expects `T*`, `std::vector<T>` or `std::pair<T, U>`.
- `stmt` reports syntax of other languages: `name: std::string;` in a class, `std::vector<(int64, bool)>`, `goto case 1;` in methods and lambdas, `= [1.0, 2.0]` and `t[::-1]`, and `defer { … }` outside a function.
- `call-type` checks more calls of the host and of `std`: `true` or a number for a host enum (`keybind_t.bind`, `cpu_t.reg_write64`), text for the font of `get_text_size`, `std::get<T>` of a type the variant does not hold, `std::get<3>` of three parts, and an own function called `get`, whose results the compiler counts as those of `std::get`.
- `operand` and `convert` know the iterators of `std::find` and of constant maps (`it == -1`, `"found " + it`), that `v[1, 2]` is `v[2]`, and that `vec3 + vec2` is no vector.
- `constant` knows that functions of the host and of `std` such as `pow`, `floor` and `min` are not `constexpr`, and that fields of parameters, references and `size()` of a `const` array or string are known only at run time.
- `class` reports copies of `sound_t`, `cpu_t`, `lock_guard` and other host types that cannot be copied, also as a result and inside containers, and objects of classes that leave an inherited pure method open.
- `scope` reports a lambda with an `auto` parameter that uses a captured variable and is handed to a template method of another class: the compiler does not find the variable there.
- `convert` reports names that a `T&&` parameter cannot take: a field declared below the method, or a variable of another namespace.
- `declaration` reports `[[offset(…)]]` and `[[align(…)]]` with a name or a calculation, overlapping fields with hexadecimal offsets, class templates without their arguments (`const Ring& r`, then `r.items`), and `V& v = pool.get<V>(1);` where `get` is a method that is no template.
- `undeclared` reports an alias of a namespace used from outside its own namespace, members that a class template of `std` does not have, functions of a namespace called without it, and unknown exceptions such as `std::out_of_bounds`.
- `member` reports methods called without an object (`Noise::sample()`), fields used in a lambda that captures no `this`, members of literals and arrays, and `create_dropdown`, `add_row` and `title` of host types that do not have them.
- `access` reports private fields read inside larger expressions, such as `"x" + std::to_string(a.b)`.
- `literal` reports an unknown suffix (`60.0_cm`).
- New checks: fields and constants that a `T&&` parameter cannot take, elements and loop variables that cannot be returned as a reference, bit-fields without an address, doubled constructors and destructors, classes whose size is not known yet, `static_assert` that is false for the given arguments, loops over mixed lists, `json_value` set to an unsigned number, unknown host methods, and constructors of host types.
- Very long files and deeply nested calls, template types and `if` statements without braces are checked faster.
- Every name behind `std::` that Enma does not have is an error, also behind `::std::`, in typedefs, delegates, `std::numbers`, `std::filesystem` and `std::this_thread`; `using namespace std;` no longer turns it into a warning.
- Concepts, `requires`, `std::enable_if` and constrained `auto` are evaluated: a call or class whose arguments do not satisfy them is an error.
- `constexpr` functions are evaluated for `static_assert`, `case` labels, array bounds and `consteval` calls, with overflow, division by zero and reads behind the end of an array.
- Broken syntax is found wherever the parser of the type model stops: `expected ... before ...`.
- Declared but never defined: constructors, destructors, operators, conversions, virtual methods and static fields that are used.
- Copies of objects that cannot be copied are found in loops, returns, arguments, lambdas and container methods, and containers of such objects as parameters by value.
- Private types and constructors, methods without an object, types and namespaces in front of a `.`, classes used above their definition, missing arguments behind `make_unique`, `make_shared` and `emplace`, and deleted overloads are reported.
- Host types such as frames, key states, sounds and controls have no operators; colors, key states and JSON values are no numbers.
- `std::format` reports pointers and containers, `match` without values is no value, and `*=` and `/=` on vectors are reported.
- `operand` checks more sums of named variables, such as `auto x = v + m;` for a vector and a map, and `v += p;` for a vector and a pair.
- `access` reports `Base::value` for a protected field in a derived method, not an ordinary inherited read of `value`.
- New checks for class templates: a type or an invalid constant in an integer parameter pack, and a temporary used to initialize an unrelated class with no constructor or conversion to make it fit.
- `convert` can report `auto [a, b] = row;` when the local or parameter `row` is declared through a `using` alias of `std::tuple`. Writing the tuple type directly works.
- `call-type` reports simple `requires` clauses that the compiler cannot decide for a lambda, such as `requires(T x) { x(1); }`, and more failures to deduce a type from an overloaded `operator()`, such as `std::max(f(1), f(2))`.
- `std::format` checks some `auto` variables whose type the compiler gets wrong or cannot deduce: `2 * d.rate` with a `float64` property, or a template call whose result type is an alias template instance.
- `type-order` follows include order for reference parameters and return types of free function definitions. `undeclared` finds more calls to functions without a body in generic lambdas and in default arguments that a call uses.
- `declaration` reports some tuple aliases at the start of a file, such as `using Entry = std::tuple<int64, std::string>;`, even if unused. `class` checks initializers in parentheses (`int64 count(3);`) also on static fields and in class templates.
- `call-type` reports delegates passed instead of numbers to host functions such as `add_days`, and temporaries such as `std::initializer_list<int32>{1, 2, 3}`.
- `std::format` checks keys and values from loops over maps declared through an alias, and calculations such as `std::atan2(y, x)` on names bound to several results of a function.
- `operand` checks more comparisons, sums and indices, such as a map compared to a vector and a fractional array index in `std::to_string`. `convert` and `call-type` catch more wrong values for containers, such as a pointer for `std::array` or a number for `std::optional<std::string>`.
- `class` reports more invalid declarations in local classes, such as a destructor with parameters in an unused generic lambda or a non-static `constexpr` field in a discarded `if constexpr` branch.
- `class` reports a bit-field followed by another field in the same declaration, fields that use a nested class before its first declaration, and calls such as `A::go()` from a static method when `go` needs an object.
- `declaration` reports `using std::numbers;` at file scope. To bring the names of the namespace into scope, write `using namespace std::numbers;`.
- `constant` checks more `static_assert` tests on the type of a local `auto` variable initialized with `?:` or a call to `std::pow`, `std::fmin` or `std::fmod` with mixed integer and `float32` arguments.
- `call-type` reports more failures to deduce argument types in `std::format`, `std::make_pair`, `std::make_tuple` and single-argument function templates. For example, pass `ec.value()` from a `std::error_code` to `std::format` through an `int32` variable instead of directly.
- `call-type` reports `std::string s(3, "a");` instead of `std::string s(3, 'a');` and a local `std::optional<std::string>` constructed from a scoped enumerator. `convert` and `call-type` also catch some initializers that set several fields by name in a class with an inherited constructor.
- `call-type` catches more deduction failures in calls from `main` to free function templates, such as `put(0.5)` when the only parameter is `decltype(T())`, or two `std::string` variables passed to `f(T a, decltype(a) b)`.
- `call-type` reports `std::make_pair({}, 1)`, `std::make_tuple({1})` and some calls to `std::format` with a field of an object bound to one of several return values.
- `class` catches more copies that need a deleted `A(const A&)` even when `A(A&)` exists, including some arguments and lambda captures by value.
- Constructor checks catch more missing arguments after `using Base::Base;`, private default constructors of base classes and ambiguous calls such as `P p(1);` when a constrained `P(T)` and an unconstrained `P(const T&)` match equally well.
- `convert` and `call-type` check more braced initializers, including a number instead of a scoped enum in a map entry, two strings in a vector of integers and a fractional vector size.
- `operand` catches more invalid indices, such as `items[1]++` when `operator[]` expects a string, and some comparisons where the only operator is a friend defined in a template base class.
- `call-type` reports ambiguous calls such as `std::sin(c)` and `std::pow(c, 2)` for an unscoped enum `c`, and mistakes such as `println(read_value)` instead of `println(read_value())`. `class` catches more calls that select a deleted overload.
- New declaration checks include `enum Color;` without an underlying type, a file-level `using` declaration for a class declared later, and more duplicate method definitions. `class` reports `new F()` and `catch (F e)` when `F` has only a forward declaration.
- `const` reports `const auto& [a, b] = f();` when `f` returns two separate values, and `auto& r = std::move(v[0]);` for a vector of numbers. `convert` catches more invalid casts, such as `static_cast<int64>(&callback)` for a function.

### Fixed

The linter no longer reports these false errors:

- `--deep` no longer guesses a common numeric type for `flag ? 1 + 2 : x` when `x` is an `int64` variable. That guess could make `inference` reject a valid `static_assert` on the type of an `auto` variable.
- `call-type`: calls of an own function with a reference parameter and the name of a host function, such as `void log(int64& counter)`, were ambiguous; `std::format` refused a pair or an optional that has its own `to_string`.
- `intrinsics` took a global `float32` for a variable of the same name in a namespace, a field, or one declared in a condition or by a structured binding.
- `operand` and `const`: `Base& b = flag ? k1 : k2;`, a comma expression returned by reference, and `switch` with only a `default` on a class with `operator==`.
- `convert`: functions that differ only by an enum and its number, lambdas that return only `nullptr`, and default arguments that no call uses.
- `separator` and `declaration`: the plain name of a class template inside a class derived from it (`struct Slot : Cell<int64> { Cell copy(); };`).
- `type-literal` read own literals (`7_s`) as numbers, and lines inside raw strings as code. `member` judged the methods of a nested class as those of the outer one. `undeclared` took a call through a function pointer field for a method without a body.
- `call-type`: `std::unique_ptr<B>` or `std::shared_ptr<B>` for an owner of a base class, a parameter `decltype(a) b` of a template, and delegates given to host functions such as `hour(getter)`.
- `access`: `friend T;` in a class template, and friend classes of a class with a private base.
- `member`: a base named with its arguments, such as `m.Sink<int64>::put(3)`.
- `call-type`: two number types for one template parameter, when one comes from an own function with the name of a function of the host or of `std`, such as `larger(sum(whole), sum(parts))`.
- `operand`: `delete size;` for a field, a global variable or an element that is no pointer compiles and is now a warning. For a local variable or a parameter it is still an error.
- `undeclared`, `arity` and `call-type` inside `sizeof`, `decltype`, `typeid` and `noexcept`, such as `sizeof(1 + nope(1))`: the compiler looks up only a part of these operands.
- `convert`: a `T&&` parameter takes a field that is declared below the method, if any enumerator has its name.
- `operand`: a string literal or a pointer as the index of an own `operator[](int64)`.
- `member`: unknown members of `std::vector<T>` and other templates of `std` in a discarded `if constexpr` arm.
- `undeclared`: in templates nothing uses and in discarded `if constexpr` arms, a name that an enumerator or a class of `std` also has (`size x;`), and `nope_t f();` inside a function.
- `arity` and `call-type`: calls of a function that is declared as `(int64, int64) f(...)`. The compiler does not check their arguments when `f` has no overload, so a wrong count is a warning.
- `convert`: bodies of templates with a constraint when it is not clear which overload is chosen, and an element, a field or a calculation assigned to a pointer (`p = table[i];`).
- `literal`: an unknown suffix in a generic lambda that is never called.
- `operand`: the index of an element that is only named, bound or changed, such as `spent[phase] += e` with an `enum class`, and the second index of `new int64[2][3]`.
- `declaration` and `operand`: `Box<char>` with `template<std::integral T> struct Box`, `void f(std::name auto a)`, and `make_format_args` behind `using namespace std`.
- `stmt`: a `requires { ... }` behind the parameters of a template.
- `call-type`: `std::max(1, f(2))` and similar calls when `f` has two overloads of `operator()` and the other numeric argument determines the shared type.
- In files without `main`, the linter could assume a bound of one for `wchar_t s[] = {L"abc"};` or a `bool` result for `||` with an unknown operand.
- In files without `main`, more findings that depend on the including file are warnings, also those in files that hold only a part of a function, a class or a list.

### Changes to existing rules

- `undeclared` knows a function returning a tuple that does not start its line (`namespace n { (int64, bool) p(int64 k) {…} }`); its calls were undefined functions.
- `redeclared` compares tuple return types element by element as they are spelled, and a prototype with its definition. `w_t const*` is `const w_t*`, and the `const` of a parameter itself (`w_t* const p`, `const int64 n`) no longer makes an overload.
- `undeclared` and the other rules read `w_t const* f(int64 n);` and `w_t* const p` as declarations.
- `member` reports a `std::string` passed where a class's own or inherited method takes a number, and the reverse, for literals and for variables of one certain type. The method must have exactly one signature.
- `member` no longer reports wrong counts, arguments, called fields or ambiguous fields in a discarded `if constexpr` arm, nor anything in a template that surely nothing instantiates: the compiler accepts them. Missing members in a discarded arm outside a template are still reported.
- `member` reports a read of `d.size` when one base has a field and another a method of that name. `d.size = 1`, `d.size()`, `&d.size` and binding it to a reference compile and are not reported.
- `redeclared` reports a type or alias at file scope with the name of a host type (`struct button_t {…};`, `using color = int32;`). `--allow NAME` turns it off for one name.
- `return` reports a lambda that returns a value but can end without a `return`, also inside `main`. Void lambdas, generic lambdas nothing calls, and uninstantiated or discarded code are not reported.

## 0.3.0

Changes since `70c02bc` (0.2.0). Language facts come from compile-only probes of the Enma compiler.

- `--version` prints `em_lint 0.3.0`.
- Faster analysis of large inputs: rules share per-text bracket, declaration, lambda, class and template indexes, one scan of the text finds the uses of all templates, generic lambdas and `constexpr bool` constants instead of one scan per name, and the per-line name index is stored compactly and released once read. Peak memory is about 12% above 0.2.0 (136 against 121 MB on a 107k-line bundle). Diagnostics are unchanged by this.
- `undeclared` knows the documented Zydis functions `zydis_nop_fill`, `zydis_mnemonic_to_string`, `zydis_register_to_string`, `zydis_encode_absolute`, `zydis_disasm`, `push_bytes`, `zydis_decoded_to_request`, and the host types `layer_t`, `frame_t`, `cpu_t`, `uc_prot`, `zydis_req_t`, `zydis_builder_t` and `colorpicker_t`; `layer_t()` is no longer an undefined function.
- `api-arity` and `--list-api` cover 74 more host functions and 125 more host methods (Unicorn, Zydis, process, kernel, window, network, render readback, layer taskbar), with compiler-confirmed counts. Counts are sets: `cpu_t.start` takes 2 or 4 arguments. The template members `proc_t.__rvm`/`__wvm` have no count.
- `api-arity` follows documented result types through call chains: `get_key_state(1).down(1)`, `load_sound("a.wav").play(0.5)`, `s.play(...).stop(1)`. An unknown method on `key_state_t`, whose methods are all documented, is `no method \`pressed()\` on type \`key_state_t\``. A user function with the factory's name turns this off.
- `undeclared` recognizes `[[dll(...)]]` in an attribute list that spans lines (`[[nodiscard,` / `dll(...)]]`, `[[dll("a",` / `"b")]]`), and an attribute whose arguments span lines is no longer read as a call.
- `inference` reports member access directly on a variable declared with a scalar type or as `auto k = <literal>` (`int32 k = 1; k.a();`) in a discarded `if constexpr` arm outside a template, which the compiler rejects. Any other receiver there (`f(1).a()`, `s.v.a()`, `auto k = f(1)`) compiles and is not reported. The arms of a literal `if constexpr (true|false)` outside a template are now analysed.
- `stmt` no longer reports a leading `.name(` line inside an open argument list (`g2(` / `k, s.a()` / `.w());`). A missing `;` is still reported.
- `undeclared` no longer warns "declared but never defined" for a local paren-initialised with a template type (`std::array<int32, 2> ticks(o);`, in its own block only), or for a template called only from a generic lambda stored in a variable that is never used again. A direct call inside such a lambda still warns, and so does a call through a generic lambda that is called.
- `redeclared` no longer reports reopening a namespace (`namespace A {…} namespace A {…}`, nested or with overloads split across blocks). The same variable, function signature, type or constructor-initialised object (`S s(1);`) defined in two blocks of one namespace, or twice in one block, is reported with its own name, and so is an alias of two different types.
- `redeclared` accepts a repeated prototype or forward declaration (`struct Node;` and its definition, one prototype in two headers), a repeated delegate and an alias that says the same again. It reports a prototype that changes only the return type or gives a default argument twice. `w_t` and `ui::w_t` inside `namespace ui`, `auto f(int64 a) -> int64` and `int64 const` are read as the types they name; two spellings that cannot be compared with certainty are not reported. A repeated prototype with a trailing return type or `noexcept`, and overloads that return a tuple, are no longer redefinitions. `enum class A` and `enum struct A` declare `A`: two scoped enums are no longer a redefinition of `class`.
- `arity`, `api-arity`, `call-type` and `type-literal` skip lines that lie wholly in a discarded `if constexpr` arm (condition exactly `true`/`false`, optionally parenthesised, or a `constexpr bool` declared once with one of them) or in a template or `auto`-parameter function nothing calls, directly or through a called generic lambda. Any other condition (`!false`, `sizeof(T) == 4`, `N == 1`) is checked on both arms. Unknown names, scalar member access and syntax are still checked there.
- A plain `extern` prototype (no attribute) that is never used is no longer an `undeclared` error. Each use without a definition is the advisory `function 'f' is declared at F:L but never defined`, as for a prototype; 0.2.0 reported an error on the declaration and on every call line. A use the compiler never evaluates - in a discarded `if constexpr` arm, a template or `auto`-parameter function nothing calls, or a `sizeof`/`alignof`/`typeid`/`noexcept`/`decltype` operand - is not reported.
- `undeclared` warns for a never-defined prototype called in an `if constexpr` arm the compiler keeps. Only a `false` arm (the `else` of `true`) is skipped; an arm of any other condition (`sizeof(int32) == 4`) is checked, so the discarded one of a non-literal condition can get a false warning. A `constexpr bool` decides arms only when declared once at file or namespace scope and not shadowed by a template parameter of its name.
- The never-defined advisory for a prototype is not reported at all when the file has `decltype`, an out-of-line `X::f() { }` body, or a template or `auto`-parameter function together with `sizeof`, `alignof`, `typeid` or `noexcept(` anywhere: those name calls the compiler never evaluates, or resolve in a scope the linter does not model. So a prototype called in an instantiated template's `if constexpr (sizeof(T) == 4)` arm is a known miss. Inside a template or `auto`-parameter function a call counts only when that function is reached by plain calls.
- `undeclared` warns `method 'S::m' is declared at F:L but never defined` for a call (`s.m()`, `S::m()`, `m()` or `this->m()` in an inline method) of an in-class prototype nothing defines, including a static method, a method that hides a base's, and a class template's (`S<int32>::m`). An overload set, `using B::m;`, a virtual method, an out-of-class definition, or a call in an unevaluated operand turns it off.
- `return` follows loops and switches by reachability: a `while` or `for` on any condition but `true`/`1` (`!false`, `1 == 1` and `i < n` included), an infinite loop left by a `break` of its own that control can reach, a `switch` without `default`, or one left by such a `break` or by its last label's statements, reaches the end of a non-void function. `for(;;)`, `while (true)` without such a break, and `do { return …; } while (x)` do not. A `break` after a `return`, `throw` or `continue` (`case 0: return 2; break;`) counts for nothing, and one inside a loop or switch without braces belongs to that loop or switch. A labelled statement (`done: return 0;`) and a `goto` are no longer read as falling through. The file-scope `main()` may end without a `return`, as the compiler allows; 0.2.0 reported it. A lambda that ends without its `return` is a known miss.
- `member` reports `` `d.v` is ambiguous - `v` is reachable through both `L` and `R` `` (also `` `D.get()` `` and an implicit `this->v` in a method) for a member two non-virtual bases provide. Qualified access `d.L::v`, virtual bases and a full specialisation used as a base (`struct D : A<int32>`) are no longer false errors; the specialisation's own members replace the primary's (`no field \`x\` on type \`A<int32>\``). A local, parameter, capture or structured binding of the member's name hides it.
- `member` checks a call of an inherited method against its declaration when exactly one fully read base provides it: `D.step() expects 1 argument(s), got 3 (declared at F:L)`, and a string or number literal the only signature cannot take. Defaults, overloads and packs are respected. 0.2.0 reported every inherited method that takes arguments, and every inherited field that is not a number, as missing. A wrong argument that is not a literal is not reported.
- `scope` reports `undefined symbol 'x' - it is declared later in this block` for a local used above its declaration in the same block, unless a global, namespace member, macro or import could be the name meant. A name declared later in a nested block (an `if`, `switch`, `while` or enum body) is not that local, and a structured binding, a parameter of a local prototype, function pointer or lambda, or a goto label is not a use of it.
- `undeclared` warns about an unknown lower-case name used as a value, once per file at its first use (`undefined symbol 'x' (3 more uses in this file)`), for example `f(missing)`, `int32 y = missing;`, `missing.size()` or an unqualified `vk` key such as `x`. It is always advisory, even with `--deep`, because declarator recognition cannot be proven complete. Only a unit with `main`, without `import` or `using namespace`, is judged; every declared, member, host, macro and template name is known, and so are function-pointer parameters, range-loop variables and names a declarator-like statement introduces.
- `-E` expands an object-like macro written directly before a quote: with `#define u "pre"`, `u"a"` becomes `"pre" "a"` as the compiler reads it, so a flattened bundle compiles. `return u8"a";` no longer adds an `undeclared identifier \`u8000\`` to the prefix error.
- `arity` names the declaration a free-function call was checked against: `f() expects 1 argument(s), got 2 (declared at F:L)`.
- Findings may carry a `hint` with a certain repair (`add \`;\` at the end of the statement before this line`, `add a comma between the entries`, a missing `return`, a never-defined function). In `--json` it is an optional field of `findings` and `diagnostics` entries; text output prints it on an indented `hint:` line. No other field or rule ID changed.
- `member` looks through a base named by an alias (`using Base = A;`, `typedef A Base;`), by an alias of an alias or of a template instance (`using AI = A<int32>;`), or by a qualified name (`ns::W`). `alignas(...)`, `requires`, `noexcept(...)` and `using ns::name;` are no longer read as unknown functions or types.
- `member` does not report a field and a method of the same name reached through two bases: `d.size = 1` and `d.size()` compile. The compiler does reject a read such as `int32 n = d.size;`, which is a known miss. Two fields or two methods are reported.
- `stmt` accepts a `.name` line after any expression that can take it (`int64 r = b` / `.x;`, `b` / `.go();`, `v[0]` / `.size()`). After a declarator without an initializer (`S t` / `.go();`) the missing `;` is still reported.
- `api-arity` accepts counts the compiler fills with default arguments or iterator overloads: `std::string` and `std::wstring` `substr()` and the three-argument `find` family, `std::string.assign(s)`, `std::wstring` `append` and `insert`, `std::string_view` `find`, `rfind` and `compare`, `std::vector.insert(pos, n, value)`, range `erase` on lists, maps and sets, `std::reverse`, `std::find_if`, `std::accumulate` and `std::binary_search`. `render::color_from_rgba32` and `std::error_condition.default_error_condition` are gone from the catalog: the compiler has neither.
- `call-type` accepts a string literal for a `bool` parameter, as the compiler does. A literal integer `0` (`0x0`, `0L`) is accepted for a `std::string` in `call-type`, `type-literal` and `inference`: `text(0)`, `std::string s = 0;` and `return 0;` compile. Any other number is still reported. `type-order` no longer reports a type that a namespace or type above declares too.
- Fixed a hang on short malformed input: eight words separated by runs of spaces before a `;` could run for minutes. Deep diamond inheritance, long runs of small functions and many calls of inherited methods no longer take exponential or quadratic time.

## 0.2.0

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
- CI now runs the command-line tests.
- Added the [MIT license](LICENSE) for `em_lint`.

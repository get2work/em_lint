use super::macros::{pp_predefines, PpMacros};
use super::{pp_source, Source};

fn expand(text: &str) -> Result<String, String> {
    let source = Source { text: Some(text), ..Source::default() };
    let (raw, ..) = pp_source(&source, &[], &mut Vec::new()).map_err(|error| error.to_string())?;
    Ok(raw.strip_prefix("#line 1 \"<text>\"\n").unwrap_or(&raw).to_string())
}

fn holds(expression: &str) -> Result<bool, String> {
    Ok(expand(&format!("#if {expression}\nyes\n#endif\n"))?.contains("yes"))
}

#[test]
fn expansion_keeps_lines_and_spacing() {
    for (text, expected) in [
        ("#define F(x, ...) #x x __VA_OPT__(__VA_ARGS__)\nF(a\n, b,\nc) d\n", "\n\"a\" a\n b,\nc d\n"),
        ("#define CAT(a, b) a##b\nCAT(x, 1)CAT(,)y\n", "\nx1 y\n"),
        ("#define f(x) x f\nf(f)(1)\n", "\nf f(1)\n"),
        ("#define N 1\nN\\\nN N\n", "\nNN\n 1\n"),
        ("#define D(x) x x\nD(R\"(a\nb)\")\n", "\nR\"(a\nb)\" \"a\\nb\"\n"),
        ("#define u \"p\"\nu\"a\"\n", "\n\"p\" \"a\"\n"),
        ("R'c' x\n", "R 'c' x\n"),
        ("a /* b\n */ c\n", "a  \n c\n"),
        ("_Pragma(\"pack\") x\n", "  x\n"),
    ] {
        let found = expand(text);
        assert_eq!(found.as_deref(), Ok(expected), "{text}");
    }
}

#[test]
fn an_empty_source_is_named_like_any_other() {
    let entry = std::env::temp_dir().join("t.em");
    let source = Source { entry: Some(&entry), text: Some("// nothing"), ..Source::default() };
    let error = super::build(&source, false, &[]).err().expect("nothing to check");
    assert!(error.to_string().starts_with("t.em:1: source is empty"), "{error}");
}

#[test]
fn macros_of_an_including_file_only_warn() {
    let build = |text: &str| {
        let source = Source { text: Some(text), ..Source::default() };
        super::build(&source, false, &[]).map(|(_, state)| state.pp_warnings).map_err(|error| error.to_string())
    };
    let part = "int32 f() { return 1; }\n";
    let program = "int64 main() { return 0; }\n";
    for (head, is_open) in [
        ("#if VERSION >= 3\n#else\n#error old\n#endif\n", true),
        ("#ifndef APP\n#error part\n#endif\n", true),
        ("#if AT_LEAST(3, 1)\n#endif\n", true),
        ("#define NEW AT_LEAST(3, 1)\n#if NEW\n#endif\n", true),
        ("#ifndef V\n#define V 2\n#endif\n#if V < 3\n#error old\n#endif\n", true),
        ("#ifndef PART_EM\n#define PART_EM\n#error never\n#endif\n", false),
        ("#define V 2\n#if V < 3\n#error old\n#endif\n", false),
        ("#undef V\n#ifndef V\n#error old\n#endif\n", false),
        ("#error old\n", false),
        ("#if 1(\n#endif\n", false),
    ] {
        let found = build(&format!("{head}{part}"));
        assert_eq!(found.as_ref().is_ok_and(|warnings| warnings.len() == 1), is_open, "{head} {found:?}");
        let whole = build(&format!("{head}{program}"));
        let strict = expand(&format!("{head}{program}"));
        assert_eq!(whole.err(), strict.err(), "{head}");
        assert!(expand(&format!("{head}{part}")).is_err(), "{head}");
    }
}

#[test]
fn a_part_without_a_chosen_branch_is_no_error() {
    for (text, is_part) in [
        ("#if WIDE\nint32 f() { return 1; }\n#endif\n", true),
        ("#if WIDE\nint64 main() { return 0; }\n#endif\n", false),
        ("#if 0\nint32 f() { return 1; }\n#endif\n", false),
    ] {
        let source = Source { text: Some(text), ..Source::default() };
        let found = super::build(&source, false, &[]).map(|(_, state)| state.pp_warnings.len());
        assert_eq!(found.ok(), is_part.then_some(1), "{text}");
    }
}

#[test]
fn lexical_errors_still_stop_the_preprocessor_and_public_build() {
    for (word, message) in [
        ("8e-", "invalid number: 8e-"),
        ("_Pragma", "expected _Pragma(\"text\")"),
        ("08", "invalid number: 08"),
        ("0B102", "invalid number: 0B102"),
        ("0x1p", "invalid number: 0x1p"),
        ("1uul", "invalid number: 1uul"),
        ("1.5u", "invalid number: 1.5u"),
        ("`", "invalid token: '`'"),
    ] {
        let text = format!("int64 main() {{\n    {word};\n    return 0;\n}}\n");
        let source = Source { text: Some(&text), ..Source::default() };
        let expected = format!("<text>:2: {message}");
        assert_eq!(expand(&text).unwrap_err(), expected);
        for deep in [false, true] {
            assert_eq!(super::build(&source, deep, &[]).err().unwrap().to_string(), expected);
        }
    }
}

#[test]
fn errors_name_the_place() {
    for (text, expected) in [
        ("x\n1'000w\n", "<text>:2: invalid number: 1000w"),
        ("x\n1'_0\n", "<text>:2: invalid number: 1'_0"),
        ("x\na...08\n", "<text>:2: invalid number: 08"),
        ("#define F(x) x\nF(\nF(1)", "<text>:2: unterminated call to macro 'F'"),
        ("/*\n*/ /*\n", "<text>:2: unterminated block comment"),
        ("x \"\n", "<text>:1: unterminated string literal"),
        ("#if 1\n", "<text>:1: unterminated conditional; expected #endif"),
        ("#if (1\n#endif\n", "<text>:1: missing ')' in #if"),
        ("\u{e9}\n", "<text>:1: invalid token: '\u{e9}'"),
        ("#line 7 \"q\"\n\n#error e\n", "q:8: #error e"),
    ] {
        assert_eq!(expand(text).unwrap_err(), expected, "{text}");
    }
}

#[test]
fn conditions_and_comments_go_on_behind_an_include() {
    let root = std::env::current_exe().expect("a path").with_extension("includes");
    std::fs::create_dir_all(&root).expect("writable");
    let expand = |entry: &str, included: &str| {
        let path = root.join("entry.em");
        std::fs::write(&path, entry).expect("writable");
        std::fs::write(root.join("part.em"), included).expect("writable");
        let source = Source { entry: Some(&path), root: Some(&root), ..Source::default() };
        let (raw, ..) = pp_source(&source, &[], &mut Vec::new()).map_err(|error| error.to_string())?;
        Ok(raw.lines().filter(|line| !line.starts_with("#line")).flat_map(str::split_whitespace).collect::<String>())
    };
    for (entry, included, expected) in [
        ("#include \"part.em\"\n#else\nb\n#endif\nc\n", "#if 1\na\n", Ok("ac")),
        ("#include \"part.em\"\nb\n#endif\nc\n", "a\n#if 0\n", Ok("ac")),
        ("#if 1\n#include \"part.em\"\nb\n#endif\nc\n", "a\n#else\nd\n", Ok("ac")),
        ("#include \"part.em\"\nb */ c\n", "a /* d\n", Ok("ac")),
        ("#include \"part.em\"\nb\n", "a\n#if 1\n", Err("part.em:2: unterminated conditional; expected #endif")),
        ("#include \"part.em\"\nb\n", "a\n/* d", Err("part.em:2: unterminated block comment")),
        ("#include \"part.em\"\nb\n", "#endif\n", Err("part.em:1: unmatched #endif")),
    ] {
        let found: Result<String, String> = expand(entry, included);
        assert_eq!(found.as_deref().map_err(String::as_str), expected, "{entry} {included}");
    }
}

#[test]
fn conditions_use_64_bits() {
    for (expression, expected) in [
        ("LLONG_MIN / -1 == LLONG_MIN", true),
        ("18446744073709551615 * 18446744073709551615 == 1", true),
        ("-1 < 0u", false),
        ("-7 / 2 == -3 && -7 % 2 == -1", true),
        ("(1 ? -1 : 0u) > 0", true),
        ("0 && 1 / 0", false),
        ("-1 >> 63 == -1", true),
        ("'\\xff' == -1", true),
        ("defined INT_MAX && !defined(NO)", true),
    ] {
        assert_eq!(holds(expression), Ok(expected), "{expression}");
    }
    assert!(holds("1 << -1").is_ok());
    assert!(holds("18446744073709551616").is_err());
}

#[test]
fn text_reported_as_unchanged_is_unchanged() {
    let mut macros = PpMacros::new();
    for (name, value) in pp_predefines() {
        assert!(macros.define(&format!("{name} {value}"), 1, &[]).is_ok());
    }
    let mut unchanged = 0;
    let pieces = [
        "a",
        "R",
        "u8",
        "L",
        "1",
        "0x1F",
        "08",
        ".5",
        "1'0",
        "'c'",
        "\"s\"",
        "R\"(r\n)\"",
        "\"s\"_x",
        ".",
        "..",
        "...",
        "-",
        ">",
        "/",
        "*",
        "INT_MAX",
        " ",
        "\n",
        "#",
        "\\",
        "\u{e9}",
        "\"",
        "_Pragma",
        "e+",
    ];
    for a in pieces {
        for b in pieces {
            for c in pieces {
                let text = [a, b, c].concat();
                if macros.leaves_unchanged(&text) {
                    unchanged += 1;
                    let found = macros.expand(&text, "f", 1, false, &[]);
                    assert_eq!(found.ok().as_deref(), Some(&*text));
                }
            }
        }
    }
    assert!(unchanged > 4000, "{unchanged}");
}

#[test]
fn argument_nesting_ends_at_the_limit() {
    let nested = |depth| format!("#define F(x) x\n{}1{}\n", "F(".repeat(depth), ")".repeat(depth));
    assert!(expand(&nested(96)).is_ok());
    assert_eq!(expand(&nested(97)).unwrap_err(), "<text>:2: macro argument nesting limit exceeded");
}

#[test]
fn odd_directives_the_compiler_accepts() {
    for text in [
        "#define 5 1\n",
        "#define 5\n",
        "#define 5km 1\n",
        "#define 1.5 1\n",
        "#define 5(a) a\n",
        "#define __VA_ARGS__ 1\n",
        "#define __VA_OPT__ 1\n",
        "#define F(1) 1\nF(2)\n",
        "#define F(a, b) a ## ## b\nF(x, y)\n",
        "#define F(...) __VA_OPT__(## 1)\nF(2)\n",
        "#define F(...) __VA_OPT__(1 ##)\nF(2)\n",
        "int64 __VA_ARGS__ = 1;\n",
        "#undef 5\n#undef __VA_ARGS__\n#undef A B\n#undef (A)\n",
        "#define __LINE__ 5\n#define __COUNTER__ 1\n",
        "#line 5\"a\"\n#line 5 \"\"\n#line 1'0\n#line 5 \"a\\\\\"\n",
        "#pragma once x\n#pragma once()\n",
    ] {
        assert!(expand(text).is_ok(), "{text}: {:?}", expand(text));
    }
    for text in ["#pragma it's\n", "_Pragma(L\"x\") int64 a = 1;\n"] {
        assert!(expand(text).is_ok(), "{text}: {:?}", expand(text));
    }
    let raw = "a = R\"\"(x\"y)\"\" + \"R\"\"(\" ;\n";
    assert_eq!(expand(raw).as_deref(), Ok("a = R\"(x\"y)\" + \"R\"\"(\" ;\n"));
    assert_eq!(expand("#define F(a) a\nx F(\n#define G 2\n1);\nG\n").as_deref(), Ok("\nx\n\n 1;\n2\n"));
    assert_eq!(expand("#define F(a, /* c\nd */ b) a + b\nF(1, 2)\n").as_deref(), Ok("\n\n1 + 2\n"));
    assert!(holds("1 << 70").is_ok());
    for expression in ["'\\101' == 65", "'\\12' == 10", "1 and 1", "0 or 1", "not 0"] {
        assert_eq!(holds(expression), Ok(true), "{expression}");
    }
}

#[test]
fn malformed_definitions_remain_input_errors_for_build_and_expansion() {
    for (definition, cause) in [
        ("M(x, x) x", "duplicate macro parameter 'x'"),
        ("M(a, a, b b)", "duplicate macro parameter 'a'"),
        ("M(a) #b", "# must be followed by a macro parameter"),
        ("M(a) a ##", "## requires two operands"),
    ] {
        let text = format!("\n#define {definition}\nvoid main() {{}}\n");
        let source = Source { text: Some(&text), ..Source::default() };
        let expected = format!("<text>:2: {cause}");
        assert_eq!(expand(&text).unwrap_err(), expected);
        for deep in [false, true] {
            assert_eq!(super::build(&source, deep, &[]).err().unwrap().to_string(), expected);
        }
    }
}

#[test]
fn directive_errors_still_stop_build_and_expansion() {
    for (directive, cause) in [
        ("#if 1 = 2\n#endif", "unexpected token in #if at column 3: '='"),
        ("#endif", "unmatched #endif"),
        ("#if 08\n#endif", "invalid number: 08"),
        ("#if '\\x123'\n#endif", "character constant out of range in #if"),
        ("#define N __VA_ARGS__", "__VA_ARGS__ requires a variadic macro"),
        ("#define F(x y) 2", "expected comma or ) in macro parameter list"),
        ("#define F(\"word\") 1", "expected macro parameter name or ..."),
        ("#if defined(2)\n#endif", "expected a macro name after defined in #if"),
        ("#if 1 ? 2\nint64 n;\n#endif", "missing ':' in #if"),
        ("#if 1 / 0\n#endif", "division by zero in #if"),
        ("#if 1.5\n#endif", "floating-point literal not allowed in #if: '1.5'"),
        ("#ifndef A B\n#endif", "#ifndef expects one macro name"),
        ("#undef", "#undef expects one macro name"),
        ("#line 0", "expected #line N [\"file\"] with decimal N in 1..2147483647"),
        ("#define F(x...) x", "expected comma or ) in macro parameter list"),
        ("#define F(..., x) x", "... must be the last macro parameter"),
        ("#define F(__VA_ARGS__) 1", "expected macro parameter name or ..."),
        ("#define F(...) __VA_OPT__ 1", "expected ( after __VA_OPT__"),
    ] {
        let text = format!("\n{directive}\nvoid main() {{}}\n");
        let source = Source { text: Some(&text), ..Source::default() };
        let expected = format!("<text>:2: {cause}");
        assert_eq!(expand(&text).unwrap_err(), expected);
        for deep in [false, true] {
            assert_eq!(super::build(&source, deep, &[]).err().unwrap().to_string(), expected);
        }
    }
}

#[test]
fn macro_use_stays_strict_for_build_and_expansion() {
    for (definition, use_site, cause) in [
        ("M(x,y) 1", "int64 n = M(1);", "wrong argument count for macro 'M'"),
        ("M(x) 1", "int64 n = M(1,2);", "too many arguments for macro 'M'"),
        ("M(x,y) x ## y", "int64 n = M(+,1);", "## does not form a single token: '+1'"),
        ("M(x,y) x ## y", "int64 n = M(\"a\",b);", "## does not form a single token: '\"a\"b'"),
        ("M 1", "#define M 2", "incompatible redefinition of macro 'M'"),
    ] {
        let text = format!("#define {definition}\n\n{use_site}\nvoid main() {{}}\n");
        let source = Source { text: Some(&text), ..Source::default() };
        let expected = format!("<text>:3: {cause}");
        assert_eq!(expand(&text).unwrap_err(), expected);
        for deep in [false, true] {
            assert_eq!(super::build(&source, deep, &[]).err().unwrap().to_string(), expected);
        }
    }
}

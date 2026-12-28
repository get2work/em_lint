use super::*;

fn found(source: &str, flags: Flags, text: &str) -> Vec<(usize, usize)> {
    Pattern::dynamic(source.to_string(), flags).find_iter(text).map(|m| m.range()).collect()
}

fn first(source: &str, text: &str) -> Option<(usize, usize)> {
    found(source, Flags::NONE, text).first().copied()
}

#[test]
fn every_pattern_compiles() {
    for (name, pattern) in patterns::PATTERNS {
        assert!(pattern.search("").is_none_or(|m| m.range() == (0, 0)), "{name}");
    }
}

#[test]
fn empty_matches_advance() {
    assert_eq!(found("a*", Flags::NONE, "baac"), [(0, 0), (1, 3), (3, 3), (4, 4)]);
    assert_eq!(found("a|", Flags::NONE, "ab"), [(0, 1), (1, 1), (2, 2)]);
    assert_eq!(found("(?:a|\\b)*", Flags::NONE, "a a"), [(0, 1), (1, 1), (2, 3), (3, 3)]);
    assert_eq!(Pattern::dynamic("x*".into(), Flags::NONE).sub("axb", |_, out| out.push('-')), "-a--b-");
}

#[test]
fn anchors_at_line_and_search_boundaries() {
    assert_eq!(first("a$", "a\n"), Some((0, 1)));
    assert_eq!(first(r"a\Z", "a\n"), None);
    assert_eq!(first("a$", "a\n\n"), None);
    assert_eq!(found("^a", Flags::M, "a\na"), [(0, 1), (2, 3)]);
    let start = Pattern::dynamic("^a".into(), Flags::NONE);
    assert!(start.match_at("ba", 1).is_none());
    let word = Pattern::dynamic(r"\bb".into(), Flags::NONE);
    assert!(word.match_at("ab", 1).is_none());
    assert_eq!(Pattern::dynamic("a$".into(), Flags::NONE).match_in("ab", 0, 1).map(|m| m.range()), Some((0, 1)));
}

#[test]
fn look_around_and_references() {
    assert_eq!(first(r"(?<![=!<>])=(?!=)", "== a=b"), Some((4, 5)));
    assert_eq!(first(r#"R"([^\s()\\"]{0,16})\((.*)\)\1""#, r#"R"x(a)")x""#), Some((0, 10)));
    let nested = Pattern::dynamic(r"<(?=([^<>]*))".into(), Flags::NONE);
    assert_eq!(nested.search("a<b c>").and_then(|m| m.span(1)), Some((2, 5)));
    let last = Pattern::dynamic("(?:(a)|b)*".into(), Flags::NONE);
    assert_eq!(last.match_("ab").and_then(|m| m.span(1)), Some((0, 1)));
}

#[test]
fn character_classes_and_repeats() {
    assert_eq!(first(r"\s+", "a\u{1c}\u{a0}b"), Some((1, 4)));
    assert_eq!(found(r"\w+", Flags::NONE, "\u{e9}\u{301}x"), [(0, 2), (4, 5)]);
    assert_eq!(found(r"\w+", Flags::A, "\u{e9}x"), [(2, 3)]);
    assert_eq!(first(r"[^a]", "a\u{4e2d}"), Some((1, 4)));
    assert_eq!(first("(?<=\u{e9})", "\u{e9}"), Some((2, 2)));
    assert_eq!(first("(){,}", ""), Some((0, 0)));
    assert_eq!(first("a{,2}b{}", "aaab{}"), Some((1, 6)));
}

#[test]
fn a_long_repeat_needs_no_stack() {
    let text = " ".repeat(2_000_000);
    assert_eq!(first(r"(?:\s|[+])*x", &text[..20_000]), None);
    assert_eq!(first(r"(?:\s|[+])*", &text), Some((0, text.len())));
}

#[test]
fn a_hopeless_repeat_ends() {
    let text = "template<class T> ".repeat(300);
    assert_eq!(first(r"^(?:[\w:]+(?:<[^;{}()]*>)?(?:\s*[*&]+)?\s+)+(\w+)\s*(?=[(=])", &text), None);
    assert_eq!(first(r"(?:a|ab|b)*c", &"ab".repeat(3000)), None);
    assert_eq!(first(r"(?:a|ab|b)*c", &("ab".repeat(3000) + "dabc")), Some((6001, 6004)));
}

#[test]
fn many_digit_separators() {
    let number = "1'0".repeat(200_000);
    assert_eq!(strip_comments(&number).unwrap(), number);
    assert!(strip_comments(&(number + "'")).is_err());
}

#[test]
fn a_masked_literal_counts_characters() {
    let unit = Unit::new("f(v<U\"\u{4e2d}\u{e9}\">, b);", "a.em").unwrap();
    let text = &unit.text;
    assert_eq!(text.as_str(), "f(v<U0000000>, b);");
    assert_eq!(text.shown(&text[2..13]), "v<U0000>");
    assert_eq!(text.shown("v<0>"), "v<0>");
    assert_eq!(chars_back(text, 13, 7), 3);
    assert_eq!(chars_back(text, 12, 99), 0);
}

#[test]
fn repr_quotes_and_escapes() {
    assert_eq!(repr("it's"), "\"it's\"");
    assert_eq!(repr("'\"\\\t\u{1}\u{e9}\u{200b}\u{e0001}"), "'\\'\"\\\\\\t\\x01\u{e9}\\u200b\\U000e0001'");
}

#[test]
fn masking_keeps_offsets() {
    let unit = Unit::new("string s = L\"\u{4e2d}{\"; // \u{e9}\n[[dll(\"a]]\")]] int32 b;\n", "a.em").unwrap();
    assert_eq!(unit.source_text.len(), unit.text.len());
    assert_eq!(unit.line(0), "string s = 0000000;");
    assert_eq!(unit.line(1).trim(), "int32 b;");
    assert_eq!(unit.statements().count(), 2);
}

#[test]
fn literals_and_comments() {
    let error = |text: &str| strip_comments(text).unwrap_err().0;
    assert_eq!(error("\na = \"x"), "line 2: unterminated string literal");
    assert_eq!(error("R\"01234567890123456(x)\""), "line 1: malformed raw string literal");
    assert_eq!(error("a // b \\ \nc"), "line 1: // comment ends in a backslash (continues onto the next line)");
    assert_eq!(strip_comments("a /* x */ /* y */b/*z*/c").unwrap(), "a b c");
    assert_eq!(strip_comments("1'000 /*\n*/ 'a'").unwrap(), "1'000\n 'a'");
}

#[test]
fn ordered_map_preserves_insertion_order() {
    let mut map: OrderedMap<&str, i32> = OrderedMap::new();
    for (key, value) in [("b", 1), ("a", 2), ("b", 3)] {
        map.insert(key, value);
    }
    assert_eq!(map.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), [("b", 3), ("a", 2)]);
    map.remove("b");
    *map.or_default("b") += 5;
    assert_eq!(map.iter().map(|(k, v)| (*k, *v)).collect::<Vec<_>>(), [("a", 2), ("b", 5)]);
}

#[test]
fn unicode_whitespace_and_character_offsets() {
    assert_eq!(trim_space("\u{1f} a\u{3000}"), "a");
    assert_eq!(slice("a\u{4e2d}b", 2, 99), "\u{4e2d}b");
    assert_eq!(chars_back("\u{4e2d}\u{4e2d}b", 7, 2), 3);
}

#[test]
#[cfg(feature = "flow")]
fn declarations_beside_each_other_are_the_same() {
    let text = "template<typename T> struct S { T a; };\nauto (x, y) = f(1);\nint32 g(S<int32> b, int32 c = 1) { }\n"
        .repeat(50);
    let unit = Unit::new(&text, "a.em").expect("a readable unit");
    let (names, table) = declarations(&unit);
    assert_eq!(names, declared_names(&unit));
    assert!(names.contains("b"), "{names:?}");
    let alone = file_scope(&unit);
    assert!(table.iter().eq(alone.iter()) && table.contains_key("g"));
}

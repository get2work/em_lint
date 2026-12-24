use memchr::memchr2_iter;

use super::unit::Unit;
use crate::patterns;

patterns! {
    ENTRY_POINT = [r"(?<![\w:.])main\s*\([^()]*\)\s*\{"];
}

struct EntryPoint(bool);

/// Whether the file is a program: `main` at file level, not in a class or a named namespace.
pub fn has_entry_point(unit: &Unit) -> bool {
    unit.cached(|| EntryPoint(ENTRY_POINT.find_iter(&unit.text).any(|m| !in_a_scope(&unit.text, m.start())))).0
}

fn in_a_scope(text: &str, at: usize) -> bool {
    let mut open = Vec::new();
    for i in memchr2_iter(b'{', b'}', &text.as_bytes()[..at]) {
        if text.as_bytes()[i] == b'{' {
            open.push(i);
        } else {
            open.pop();
        }
    }
    open.into_iter().any(|brace| heads_a_scope(text, brace) && is_closed(text, brace))
}

fn heads_a_scope(text: &str, brace: usize) -> bool {
    let start = text[..brace].rfind([';', '{', '}']).map_or(0, |k| k + 1);
    let mut words = text[start..brace].split(|c: char| !c.is_alphanumeric() && c != '_');
    words.any(|word| matches!(word, "struct" | "class" | "union" | "interface" | "namespace"))
}

fn is_closed(text: &str, brace: usize) -> bool {
    let mut depth = 0;
    memchr2_iter(b'{', b'}', &text.as_bytes()[brace..]).any(|i| {
        depth += if text.as_bytes()[brace + i] == b'{' { 1 } else { -1 };
        depth == 0
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_main_at_file_level_makes_a_program() {
        for (text, wanted) in [
            ("int64 main() { return 0; }", true),
            ("namespace n { void f() { } } void main() { }", true),
            ("struct S { int64 main() { return 0; } };", false),
            ("namespace n { int64 main() { return 0; } }", false),
            ("namespace n { struct S { }; }\nint64 main()\n{ return 0; }", true),
            ("struct S { int32 v;\nint64 main() { return 0; }", true),
            ("void f() { if (true) {\nint64 main() { return 0; }", true),
            ("void f() { s.main(); }", false),
            ("std::string s = \"main() {\";", false),
        ] {
            assert_eq!(has_entry_point(&Unit::new(text, "t.em").expect("a readable unit")), wanted, "{text}");
        }
    }
}

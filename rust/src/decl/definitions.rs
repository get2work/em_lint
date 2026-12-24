use crate::base::{byte_at, HashMap};
use crate::syntax::scan::{ident_end, word_offsets};

use super::types::skip_spaces;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeDefinition<'a> {
    pub start: usize,
    pub end: usize,
    pub name: &'a str,
}

fn definition<'a>(text: &'a str, at: usize, size: usize, body: &mut usize) -> Option<TypeDefinition<'a>> {
    let name = skip_spaces(text, at + size);
    if name == at + size {
        return None;
    }
    let end = ident_end(text, name)?;
    let mut open = skip_spaces(text, end);
    if byte_at(text, open) == b':' && byte_at(text, open + 1) != b':' {
        if *body < open {
            let rest = &text.as_bytes()[open..];
            *body = memchr::memchr3(b';', b'{', b'}', rest).map_or(text.len(), |i| open + i);
        }
        open = *body;
    }
    (byte_at(text, open) == b'{').then(|| TypeDefinition { start: at, end: open + 1, name: &text[name..end] })
}

pub fn type_definitions(text: &str) -> Vec<TypeDefinition<'_>> {
    let mut heads: Vec<(usize, usize)> = ["struct", "class"]
        .iter()
        .flat_map(|word| word_offsets(text, word, 0, text.len()).map(|at| (at, word.len())))
        .collect();
    heads.sort_unstable();
    let (mut out, mut body): (Vec<TypeDefinition>, usize) = (Vec::new(), 0);
    for (at, size) in heads {
        if out.last().is_none_or(|last| last.end <= at) {
            out.extend(definition(text, at, size, &mut body));
        }
    }
    out
}

pub fn type_definition_at_start(text: &str) -> Option<TypeDefinition<'_>> {
    let size = ["struct", "class"].iter().find(|word| text.starts_with(**word))?.len();
    definition(text, 0, size, &mut 0)
}

pub fn type_definition_counts(text: &str) -> HashMap<&str, usize> {
    let mut counts = HashMap::default();
    for one in type_definitions(text) {
        *counts.entry(one.name).or_insert(0) += 1;
    }
    counts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heads() {
        let text =
            "struct A {}; class B : A { struct C\n{} }; struct D; xstruct E {} struct F::G {} class H : struct I {";
        let found: Vec<_> = type_definitions(text).iter().map(|one| one.name).collect();
        assert_eq!(found, ["A", "B", "C", "H"]);
        assert_eq!(type_definition_at_start("struct A : B<int32> {x").map(|one| (one.name, one.end)), Some(("A", 21)));
        assert_eq!(type_definition_at_start("structA {"), None);
    }
}

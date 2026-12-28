use crate::base::{
    trim_space, trim_space_start, Finding, HashSet, State, Unit, CAST_FN, DELEGATE_DECL, FLOAT_REF, TUPLE_ANY,
};
use crate::decl::param_types;
use crate::flow::{paren_end, split_params, tables};

fn float_reference(types: &[String]) -> Option<&String> {
    types.iter().find(|kind| FLOAT_REF.contains(&kind.replace("const", "").as_str()))
}

pub fn rule_delegate_ref(unit: &Unit, state: &State) -> Vec<Finding> {
    let text = unit.text.as_str();
    let mut out = Vec::new();
    for (offset, statement) in unit.statements() {
        let head = trim_space_start(statement);
        if !head.starts_with("delegate") {
            continue;
        }
        let Some(m) = DELEGATE_DECL.match_(head) else { continue };
        let (name, open) = (&m[1], m.end());
        let types = param_types(&head[open..paren_end(head, open)]);
        let Some(bad) = float_reference(&types) else { continue };
        let (file, line) = unit.at(unit.line_of(offset + statement.len() - head.len()));
        let message = format!(
            "delegate `{name}` takes a `{bad}` parameter - a float reference reaches the bound function as garbage; take \
             it by value or return it"
        );
        out.push(Finding::new("delegate-ref", file, line, message));
    }
    let sigs = &tables(unit, state).sigs;
    let mut seen = HashSet::default();
    for m in CAST_FN.find_iter(text) {
        let name = m.get(1).unwrap_or("");
        for types in sigs.get(name).into_iter().flatten() {
            let Some(bad) = float_reference(types) else { continue };
            let line = unit.line_of(m.start());
            let (file, number) = unit.at(line);
            if !seen.insert((unit.file_id(line), number, name)) {
                continue;
            }
            let message = format!(
                "`{name}` is bound as a delegate here and takes a `{bad}` parameter - a float reference reaches it as \
                 garbage; take it by value or return it"
            );
            out.push(Finding::new("delegate-ref", file, number, message));
        }
    }
    out
}

pub fn rule_tuple_param(unit: &Unit, _: &State) -> Vec<Finding> {
    let text = unit.text.as_str();
    let mut out = Vec::new();
    for head in TUPLE_ANY.find_iter(text) {
        let params = split_params(&text[head.end()..paren_end(text, head.end())], true, false);
        let Some(bad) = params.into_iter().find(|part| part.contains('&') || part.contains("string")) else { continue };
        let (file, line) = unit.at(unit.line_of(head.start()));
        let message = format!(
            "`{}` returns a tuple and takes `{}` - a `std::string`, `const&` or `&` parameter of a tuple-returning \
             function reaches the body as garbage; return a struct",
            &head[1],
            trim_space(bad)
        );
        out.push(Finding::new("tuple-param", file, line, message));
    }
    out
}

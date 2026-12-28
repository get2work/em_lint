use std::rc::Rc;

use crate::api::is_perception_type;
use crate::base::opinion::is_repeated;
use crate::base::{
    char_count, trim_space, without_spaces, Finding, HashMap, HashSet, Shared, State, Unit, FUNC_DEF, IDENT, KEYWORDS,
    NUMERIC, USING_NAME,
};
use crate::flow::{first_word, split_params};
use crate::syntax::scan::{has_ident, ident_end};
use crate::syntax::DECL_START;

use super::heads::{
    alias_head, constructor_arg, declaration_kind, defined_type, function_head, is_namespace, namespace_statements,
    uninitialized_variable, Kind, Statement,
};
use super::types::{const_first, type_tokens};

type Path<'t> = Vec<&'t str>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Detail {
    Nothing,
    Forward,
    Alias(Option<String>),
    Delegate,
    Proto { returns: Returns, defaults: Vec<bool> },
}

type Returns = (Vec<String>, bool);

#[derive(Clone, Debug)]
struct Seen {
    file: Shared<str>,
    at: usize,
    offset: usize,
    detail: Detail,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum SlotKind {
    Declared(Kind),
    Prototype,
}

#[derive(Default)]
struct Types<'t> {
    targets: HashMap<&'t str, Option<String>>,
    declared: HashSet<Path<'t>>,
    aliases: HashSet<Path<'t>>,
    imported: HashSet<&'t str>,
}

impl<'t> Types<'t> {
    fn new(statements: &[Statement<'t>]) -> Self {
        let mut types = Types::default();
        for (name, target) in statements.iter().filter_map(|one| alias_head(one.head)) {
            let target = types.expand(&without_spaces(target));
            let known = types.targets.entry(name).or_insert_with(|| target.clone());
            if *known != target {
                *known = None;
            }
        }
        types
    }

    fn expand(&self, target: &str) -> Option<String> {
        let mut out = String::new();
        let (mut size, mut at, mut plain) = (0, 0, 0);
        while at < target.len() {
            let Some(end) = ident_end(target, at) else {
                at += target[at..].chars().next().map_or(1, char::len_utf8);
                continue;
            };
            size += char_count(&target[plain..at]);
            out.push_str(&target[plain..at]);
            let word = &target[at..end];
            let word = match self.targets.get(word) {
                Some(known) => known.as_deref()?,
                None => word,
            };
            if size > 1000 {
                return None;
            }
            size += char_count(word);
            out.push_str(word);
            (at, plain) = (end, end);
        }
        out.push_str(&target[plain..]);
        Some(out)
    }

    fn returned(&self, text: Option<&str>, path: &[&str]) -> Returns {
        match text {
            Some("") | None => (Vec::new(), text.is_some()),
            // Unlike a plain return type, `(id_t, bool)` is not `(int64, bool)` after `using id_t = int64;`.
            Some(tuple) if tuple.starts_with('(') => self.return_type(tuple, path, true),
            Some(text) => match self.expand(text) {
                Some(text) => self.return_type(&text, path, false),
                None => (Vec::new(), false),
            },
        }
    }

    fn return_type(&self, text: &str, path: &[&str], aliases: bool) -> Returns {
        let mut sure = true;
        let tokens: Vec<String> = type_tokens(text)
            .into_iter()
            .map(|token| {
                if !has_ident(token) || NUMERIC.contains(token) || matches!(token, "void" | "const") {
                    return token.to_string();
                }
                let name: Vec<&str> = token.trim_start_matches(':').split("::").collect();
                let outermost = if token.starts_with("::") { 0 } else { path.len() };
                let found = (0..=outermost).rev().map(|k| [&path[..k], &name].concat()).find(|full| {
                    self.declared.contains(full.as_slice()) || aliases && self.aliases.contains(full.as_slice())
                });
                let last = name.last().copied().unwrap_or("");
                // `std::size_t` may be another name of `uint64`.
                sure = sure
                    && !self.imported.contains(last)
                    && (found.is_some() || name[0] == "std" && !last.ends_with("_t"));
                match found {
                    Some(full) => format!("::{}", full.join("::")),
                    None => token.to_string(),
                }
            })
            .collect();
        let tokens: Vec<&str> = tokens.iter().map(String::as_str).collect();
        (const_first(&tokens).into_iter().map(str::to_string).collect(), sure)
    }
}

/// `int32 const` and `const int` are the same type.
fn one_spelling(target: &str) -> String {
    const SAME: [(&str, &str); 3] = [("int", "int32"), ("float", "float32"), ("double", "float64")];
    let tokens: Vec<&str> = type_tokens(target)
        .into_iter()
        .map(|token| SAME.iter().find(|(name, _)| *name == token).map_or(token, |(_, same)| *same))
        .collect();
    const_first(&tokens).join(" ")
}

fn already_declared(name: &str, first: &Seen) -> String {
    format!(
        "`{name}` is already declared at {}:{} with the same parameter types, so this declaration redeclares it",
        first.file, first.at
    )
}

fn redefinition(name: &str, file: &str, at: usize) -> String {
    format!("redefinition of {name} (first declared at {file}:{at})")
}

fn prototype_differs(name: &str, new: (&Returns, &[bool]), old: (&Returns, &[bool]), first: &Seen) -> Option<String> {
    let ((returns, sure), (returned, known)) = (new.0, old.0);
    if returns != returned {
        return (*sure && *known).then(|| already_declared(name, first));
    }
    new.1.iter().zip(old.1).any(|(new, old)| *new && *old).then(|| {
        format!("default argument of `{name}` is specified again (first declared at {}:{})", first.file, first.at)
    })
}

fn redeclared_what(name: &str, kind: Kind, detail: &Detail, first: &Seen) -> Option<String> {
    let said = &first.detail;
    if let (Detail::Proto { returns, defaults }, Detail::Proto { returns: old, defaults: before }) = (detail, said) {
        return prototype_differs(name, (returns, defaults), (old, before), first);
    }
    let spelled = |detail: &Detail| matches!(detail, Detail::Alias(_) | Detail::Delegate);
    let unknown = Detail::Alias(None);
    if spelled(detail) && spelled(said) && (*detail == unknown || *said == unknown) {
        return None;
    }
    match kind {
        Kind::Type => {
            if (*detail == Detail::Forward || *said == Detail::Forward) && !spelled(detail) && !spelled(said) {
                return None;
            }
            let is_plain = |detail: &Detail| match detail {
                Detail::Alias(Some(text)) => {
                    let rest = text.replace("const", "");
                    NUMERIC.contains(rest.trim_end_matches(['*', '&'])) || rest == "std::string"
                }
                _ => true,
            };
            if spelled(detail) && spelled(said) && !(is_plain(detail) && is_plain(said)) {
                return None;
            }
            let same = spelled(detail) && detail == said;
            (!same).then(|| redefinition(&format!("struct/class '{name}'"), &first.file, first.at))
        }
        Kind::Func => Some(already_declared(name, first)),
        _ => Some(redefinition(name, &first.file, first.at)),
    }
}

fn repeated_includes<'t>(
    unit: &Unit,
    statements: &[Statement<'t>],
    variables: &mut HashSet<&'t str>,
    out: &mut Vec<Finding>,
) {
    let mut plain: HashMap<(u32, usize, bool, &str, usize), usize> = HashMap::default();
    for one in statements {
        let variable = uninitialized_variable(one.head);
        variables.extend(variable);
        let body = || defined_type(one.head).filter(|_| one.head.ends_with('}'));
        let Some(name) = variable.or_else(body) else { continue };
        let index = unit.line_of(one.offset);
        let (file, at) = unit.at(index);
        if *plain.entry((unit.file_id(index), at, variable.is_some(), name, one.path)).or_insert(index) != index {
            let what = if variable.is_some() { name.to_string() } else { format!("struct/class '{name}'") };
            out.push(Finding::new("redeclared", file, at, redefinition(&what, file, at)));
        }
    }
}

pub fn rule_redeclared(unit: &Unit, state: &State) -> Vec<Finding> {
    let (mut out, mut variables) = (Vec::new(), HashSet::default());
    let (statements, paths) = namespace_statements(unit);
    let shown: Vec<_> = statements.iter().map(|one| unit.text.shown(one.head)).collect();
    let statements: Vec<_> =
        statements.iter().zip(&shown).map(|(one, head)| Statement { head: head.as_ref(), ..*one }).collect();
    repeated_includes(unit, &statements, &mut variables, &mut out);
    let mut types = Types::new(&statements);
    let is_alias = |one: &&Statement| one.head.starts_with("typedef") || one.head.starts_with("using");
    let aliases = statements.iter().filter(is_alias).filter(|one| one.head.contains('('));
    let function_types: HashSet<&str> = aliases.flat_map(|one| IDENT.find_iter(one.head)).map(|m| m.as_str()).collect();
    let mut keys: HashMap<(&str, Option<Vec<String>>), usize> = HashMap::default();
    let mut seen: HashMap<(SlotKind, usize, usize), Rc<Seen>> = HashMap::default();
    let mut defined: HashMap<(usize, usize), &str> = HashMap::default();
    let mut differing: HashSet<(usize, usize)> = HashSet::default();
    let mut hosted: HashSet<(u32, usize)> = HashSet::default();
    let place = |offset: usize| {
        let index = unit.line_of(offset);
        (index, unit.at(index))
    };
    let mut previous = "";
    for &Statement { offset, head, path } in &statements {
        let is_constrained = previous.starts_with("template") && previous.contains("requires");
        previous = head;
        if head.starts_with("template") || is_namespace(head) {
            continue;
        }
        if head.starts_with("using") {
            let ended = format!("{head};");
            if let Some((start, end)) = USING_NAME.match_(&ended).and_then(|m| m.span(1)) {
                types.imported.insert(&head[start..end]);
            }
        }
        let scope = &paths[path];
        let mut declaration = declaration_kind(head);
        if let Some((name, kind, _)) = &declaration {
            if path == 0 && is_perception_type(name) && !state.allowed.contains(*name) {
                let (index, (file, at)) = place(offset);
                let alias = if *kind == Kind::Alias { alias_head(head) } else { None };
                let what = match alias {
                    Some((_, target)) => (type_tokens(target).last() != Some(name)).then(|| {
                        format!(
                            "`{name}` is already declared as a host type, so it cannot also be declared as a type alias \
                             here"
                        )
                    }),
                    None => (*kind == Kind::Type && defined_type(head).is_some() && head.ends_with('}'))
                        .then(|| format!("redefinition of struct/class '{name}' - a host type has this name")),
                };
                if let Some(what) = what.filter(|_| hosted.insert((unit.file_id(index), at))) {
                    let hint = "rename it, or move it into its own namespace".to_string();
                    out.push(Finding::new("redeclared", file, at, what).with_hint(Some(hint)));
                }
            }
        }
        if declaration.is_none() && path != 0 {
            declaration = uninitialized_variable(head).map(|name| (name, Kind::Var, None));
        }
        let Some((name, mut kind, mut parameters)) = declaration else { continue };
        if KEYWORDS.contains(name) || (kind == Kind::Func && !head.contains('{')) {
            continue;
        }
        if matches!(kind, Kind::Func | Kind::Proto) && (is_constrained || head.contains("requires")) {
            continue;
        }
        let (returns, params) = if kind == Kind::Proto { function_head(head, name) } else { (None, "") };
        let constructs = |arg: &&str| constructor_arg(arg) || variables.contains(trim_space(arg));
        if !params.is_empty() && split_params(params, true, false).iter().any(constructs) {
            (kind, parameters) = (Kind::Var, None);
        }
        let declares_type = |head| {
            let word = first_word(head);
            DECL_START.contains(word) || word == "extern"
        };
        let mut detail = Detail::Nothing;
        match kind {
            Kind::Var | Kind::Const => {
                variables.insert(name);
                if function_types.contains(first_word(head)) || path != 0 && declares_type(head) {
                    continue;
                }
            }
            Kind::Proto => {
                let returns = types.returned(returns.as_deref(), scope);
                detail = Detail::Proto {
                    returns,
                    defaults: split_params(params, true, false).into_iter().map(|one| one.contains('=')).collect(),
                };
            }
            Kind::Alias => {
                let Some((_, target)) = alias_head(head) else { continue };
                types.aliases.insert([&scope[..], &[name]].concat());
                (kind, detail) = (Kind::Type, Detail::Alias(types.expand(&without_spaces(&one_spelling(target)))));
            }
            Kind::Delegate => (kind, detail) = (Kind::Type, Detail::Delegate),
            Kind::Type if !head.contains('{') => detail = Detail::Forward,
            Kind::Type | Kind::Func => {}
        }
        if kind == Kind::Type && !matches!(detail, Detail::Alias(_)) {
            types.declared.insert([&scope[..], &[name]].concat());
        }
        let mut key_of = |key: (_, _)| {
            let next = keys.len();
            *keys.entry(key).or_insert(next)
        };
        let key = key_of((name, parameters));
        // Separate expansions can have the same mapped location but distinct flattened lines.
        let (index, (file, at)) = place(offset);
        let here = Rc::new(Seen { file: Shared::clone(file), at, offset, detail });
        let slot = (SlotKind::Declared(kind), key, path);
        let mut report = |what: String| {
            let written = IDENT.find_iter_in(&unit.text, offset, unit.text.len()).find(|word| word.as_str() == name);
            if written.is_none_or(|word| is_repeated(unit, word.start())) {
                out.push(Finding::new("redeclared", file, at, what));
            }
        };
        if kind == Kind::Func {
            defined.entry((key, path)).or_insert(head);
        }
        let other = if kind == Kind::Func { Kind::Proto } else { Kind::Func };
        if matches!(kind, Kind::Func | Kind::Proto) && !differing.contains(&(key, path)) {
            if let Some(first) = seen.get(&(SlotKind::Declared(other), key, path)) {
                let definition =
                    if kind == Kind::Func { head } else { defined.get(&(key, path)).copied().unwrap_or("") };
                let definition = types.returned(function_head(definition, name).0.as_deref(), scope);
                let what = match (&here.detail, &first.detail) {
                    (Detail::Proto { returns, .. }, _) => {
                        prototype_differs(name, (returns, &[]), (&definition, &[]), first)
                    }
                    (_, Detail::Proto { returns, .. }) => {
                        prototype_differs(name, (&definition, &[]), (returns, &[]), first)
                    }
                    _ => None,
                };
                if let Some(what) = what {
                    differing.insert((key, path));
                    seen.entry(slot).or_insert(here);
                    report(what);
                    continue;
                }
            }
        }
        let Some(first) = seen.get(&slot).map(Rc::clone) else {
            seen.insert(slot, Rc::clone(&here));
            let plain = key_of((name, None));
            let other = match kind {
                Kind::Proto => {
                    let other = seen.get(&(SlotKind::Declared(Kind::Var), plain, path)).map(Rc::clone);
                    seen.entry((SlotKind::Prototype, plain, path)).or_insert(here);
                    other
                }
                Kind::Var => seen.get(&(SlotKind::Prototype, plain, path)).map(Rc::clone),
                _ => None,
            };
            if let Some(other) = other.filter(|other| (&other.file, other.at) != (file, at)) {
                report(redefinition(name, &other.file, other.at));
            }
            continue;
        };
        if (&first.file, first.at) == (file, at) {
            if path != 0 && kind != Kind::Func && unit.line_of(first.offset) != index {
                continue;
            }
            if kind == Kind::Func {
                if !head.ends_with('}') {
                    continue;
                }
            } else if matches!(kind, Kind::Type | Kind::Proto) || FUNC_DEF.match_(head).is_some() || declares_type(head)
            {
                continue;
            }
        }
        if let Some(what) = redeclared_what(name, kind, &here.detail, &first) {
            differing.insert((key, path));
            report(what);
        } else if kind == Kind::Type && first.detail == Detail::Forward {
            seen.insert(slot, here);
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn found(text: &str) -> Vec<(usize, String)> {
        let unit = Unit::new(text, "x.em").unwrap();
        rule_redeclared(&unit, &State::default()).into_iter().map(|f| (f.line, f.message)).collect()
    }

    #[test]
    fn repeated_declarations() {
        let same = "`f` is already declared at x.em:1 with the same parameter types, so this declaration redeclares it";
        let cases = [
            ("int32 f(S const* a) { }\nint32 f(const S* b) { }", same),
            ("int32 f(int32);\nint64 f(int32 a) { }", same),
            (
                "void f(int32 a = 1);\nvoid f(int32 a = 1);",
                "default argument of `f` is specified again (first declared at x.em:1)",
            ),
            ("const int32 A = 1;\nconst int32 A = 2;", "redefinition of A (first declared at x.em:1)"),
            ("struct S { };\nusing S = int32;", "redefinition of struct/class 'S' (first declared at x.em:1)"),
            ("int32 f = 1;\nint32 f(int64);", "redefinition of f (first declared at x.em:1)"),
            ("\nclass vec2 { };", "redefinition of struct/class 'vec2' - a host type has this name"),
        ];
        for (text, message) in cases {
            assert_eq!(found(text), [(2, message.to_string())], "{text}");
        }
        for text in [
            "struct S; struct S { }; struct S;",
            "using a = int32; using b = a; using b = int32;",
            "namespace x { int32 g; }\nnamespace y { int32 g; }",
            "std::size_t f(); uint64 f();",
            "template<class T> void f() { }\ntemplate<class T> void f() { }",
        ] {
            assert!(found(text).is_empty(), "{text}");
        }
    }

    #[test]
    fn literals_count_characters() {
        assert!(found("void f(v<\"é\"> a) { }\nvoid f(v<\"ab\"> a) { }").is_empty());
        assert!(found("void f(int32 a[sizeof(\"é\")]) { }\nvoid f(int32 a[sizeof(\"ab\")]) { }").is_empty());
    }

    #[test]
    fn interfaces_are_types() {
        assert!(found("interface A { };\ninterface B : A { };\ninterface C : A { };").is_empty());
        let twice = "redefinition of struct/class 'A' (first declared at x.em:1)".to_string();
        assert_eq!(found("interface A { };\ninterface A { };"), [(2, twice)]);
    }

    #[test]
    fn nesting_limit_of_the_reference() {
        let nested = |depth: usize| format!("{}int32 g;{}", "namespace a { ".repeat(depth), " }".repeat(depth));
        assert!(found(&nested(991)).is_empty());
        let stopped = std::panic::catch_unwind(|| found(&nested(992))).unwrap_err();
        assert_eq!(stopped.downcast_ref(), Some(&crate::base::LintError::Recursion));
    }

    #[test]
    fn aliases_are_written_out() {
        let text = "using a = int32; using b = v<a>; using c = b*; using a = int64;";
        let unit = Unit::new(text, "x.em").unwrap();
        let (statements, _) = namespace_statements(&unit);
        let types = Types::new(&statements);
        assert_eq!(types.expand("c&").as_deref(), Some("v<int32>*&"));
        assert_eq!(types.expand("a"), None);
        assert_eq!(types.expand("1é"), Some("1é".to_string()));
    }

    #[test]
    fn return_types_are_looked_up_from_the_inside_out() {
        let mut types = Types::default();
        types.declared.insert(vec!["x", "w_t"]);
        assert_eq!(types.return_type("w_t const*", &["x", "y"], false).0, ["const", "::x::w_t", "*"]);
        assert_eq!(types.return_type("::w_t", &["x"], false), (vec!["::w_t".to_string()], false));
        assert_eq!(types.returned(Some(""), &[]), (vec![], true));
        assert_eq!(types.returned(None, &[]), (vec![], false));
    }
}

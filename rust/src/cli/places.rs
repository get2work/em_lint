mod arms;
mod local;
mod obligations;

use std::ops::Range;
use std::sync::{Arc, Mutex, OnceLock};

use super::rules::ADVISORY_RULES;
use crate::api::is_global_name;
use crate::base::opinion::{is_demanded, may_mean, other_default_calls};
use crate::base::tokens::{Block, TokenIndex};
use crate::base::{constexpr_arms, Finding, HashMap, Unit};
use crate::model::words::{Op, Symbol};

macro_rules! places {
    ($($name:ident)*) => { places!(@ 0u32, $($name)*); };
    (@ $n:expr, $name:ident $($rest:ident)*) => { const $name: u64 = 1 << ($n); places!(@ $n + 1, $($rest)*); };
    (@ $n:expr,) => { };
}

places! {
    ACCESSOR_TYPE ACCESSOR_LAMBDA DEAD_ARM_IN_FIELD FIELD_LAMBDA_UNUSED NAMESPACE_NAME_IN_CODE NAMESPACE_NAME_IN_TEMPLATE USING_NAMESPACE_IN_CODE USING_NAME_IN_CODE ASSIGNED_INDEX
    FUNCTION_HEAD CLASS_HEAD FULL_HEAD PARTIAL_HEAD
    TEMPLATE_UNUSED FULL_FUNCTION
    CLASS_UNUSED CLASS_USED CLASS_METHOD_UNUSED
    FULL_UNUSED FULL_USED FULL_METHOD_UNUSED FULL_METHOD_USED
    PARTIAL_UNUSED PARTIAL_USED PARTIAL_METHOD_UNUSED PARTIAL_METHOD_USED
    GENERIC_LAMBDA_UNUSED LOCAL_MEMBER LOCAL_METHOD SETTER GETTER FIELD_LAMBDA
    DEFAULT_UNUSED DEFAULT_USED UNEVALUATED DEAD_ARM DEAD_ARM_IN_TEMPLATE CONSTEVAL_ARM OPEN_ARM BEHIND_RETURN DEFER_BEHIND_RETURN WRITTEN_INSIDE UNREAD_OPERAND
    SPECIAL_END
    CLASS_METHOD_USED TEMPLATE_USED GENERIC_LAMBDA_USED IN_DEFER MATCH_ARM FREE METHOD METHOD_UNUSED STATIC_METHOD
    CONSTRUCTOR DESTRUCTOR LAMBDA CLASS_BODY NESTED FILE
}

const SPECIAL: u64 = SPECIAL_END - 1;
const COMBINED: u64 = SPECIAL | IN_DEFER | MATCH_ARM | NESTED;
const EVERYWHERE: [&str; 3] = ["balance", "cycle", "literal"];
const PARSED: [&str; 2] = ["stmt", "separator"];
const KEY_LENGTH: usize = 90;
const SUGGESTION: &str = "; did you mean _?";
const DEPTH: u32 = 6;
const TEMPLATES: u64 = TEMPLATE_UNUSED | TEMPLATE_USED | CLASS_METHOD_UNUSED | CLASS_METHOD_USED;
const PRIMARY: u64 = TEMPLATES | CLASS_UNUSED | CLASS_USED | PARTIAL;
const PARTIAL: u64 = PARTIAL_UNUSED | PARTIAL_USED | PARTIAL_METHOD_UNUSED | PARTIAL_METHOD_USED;
const ACCESSORS: u64 = ACCESSOR_TYPE | GETTER | SETTER;
/// Where the compiler does not look for a mistake: `defer { int32 a; int32 a; }` compiles.
const UNASKED: [(&str, &str, u64); 3] = [
    ("scope", "_ is already declared ", IN_DEFER | DEFER_BEHIND_RETURN | MATCH_ARM | LOCAL_METHOD | LOCAL_MEMBER),
    ("declaration", "an alignment must be a power of two and ", PRIMARY | ACCESSORS | FULL_UNUSED | FULL_METHOD_UNUSED),
    ("redeclared", "_ is declared twice in this scope", PRIMARY | ACCESSORS | LOCAL_METHOD),
];
const LEAVE: [Symbol; 5] = [Symbol::RETURN, Symbol::THROW, Symbol::BREAK, Symbol::CONTINUE, Symbol::GOTO];

const PROVEN: &str = include_str!("proven.txt");

#[derive(Default)]
struct Answers {
    accepted: u64,
    refused: Vec<u64>,
    /// For a message of the parser, which skips nothing: every combination of these places.
    parsed: u64,
}

impl Answers {
    fn prove(&self, places: u64) -> bool {
        places & self.accepted == 0
            && (places & SPECIAL == 0
                || self.refused.contains(&(places & COMBINED))
                || self.parsed != 0 && places & COMBINED & !self.parsed == 0)
    }

    fn proves_checked(&self, scopes: &Places, finding: &Finding, places: u64, arms: &Range<usize>) -> bool {
        if matches!(finding.local, Some(crate::base::LocalCheck::FieldChoice { .. })) {
            return places & self.accepted == 0
                && self.parsed == 0
                && !finding.in_instance
                && self.refused.contains(&FULL_METHOD_USED)
                && self.prove(FULL_METHOD_USED)
                && self.prove(FREE)
                && matches!(scopes.checked_place(finding, places, arms), Some(FIELD_LAMBDA | FULL_USED));
        }
        (places & (LOCAL_MEMBER | LOCAL_METHOD) != 0
            || matches!(
                finding.local,
                Some(
                    crate::base::LocalCheck::AccessorBody { nested: true, .. }
                        | crate::base::LocalCheck::NestedAccessor(_)
                        | crate::base::LocalCheck::AccessorQuery(_)
                )
            ))
            && places & self.accepted == 0
            && self.parsed == 0
            && !self.refused.is_empty()
            && !finding.in_instance
            && !matches!(
                finding.local,
                Some(crate::base::LocalCheck::Formation { .. } | crate::base::LocalCheck::Syntax { .. })
            )
            && scopes.checked_place(finding, places, arms).is_some_and(|site| self.refused.contains(&site))
    }

    fn proves_operand(&self, scopes: &Places, finding: &Finding, places: u64) -> bool {
        let &[offset] = finding.offsets.as_slice() else { return false };
        if places & self.accepted != 0
            || self.parsed != 0
            || self.refused.is_empty()
            || finding.in_instance
            || !crate::base::has_entry_point(scopes.unit)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let site = scopes.token(offset);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(offset));
        if **file != finding.file || line != finding.line || tokens.at(site) != offset {
            return false;
        }
        if finding.rule == "literal" {
            let Some(word) = site.checked_sub(2) else { return false };
            let Some(body) = tokens.parent(word) else { return false };
            let Some((number, suffix)) = tokens.text(scopes.unit, site).split_once('_') else { return false };
            return places == FREE | UNREAD_OPERAND
                && self.prove(FREE)
                && tokens.is_number(site)
                && number.bytes().all(|c| c.is_ascii_digit())
                && !suffix.is_empty()
                && suffix.bytes().all(|c| c.is_ascii_alphanumeric())
                && tokens.head(word) + 1 == word
                && tokens.is_word(word.wrapping_sub(1), Symbol::RETURN)
                && tokens.is_any_word(word, &[Symbol::NOEXCEPT, Symbol::SIZEOF])
                && tokens.is(word + 1, Op::OpenParen)
                && tokens.partner(word + 1) == Some(site + 1)
                && tokens.is(site + 2, Op::Semicolon)
                && scopes.block(body) == Some(Block::Function)
                && scopes.of(word, DEPTH) == FREE
                && scopes.reached_operand(offset);
        }
        let Some(crate::base::LocalCheck::Formation { demand, at }) = finding.local else { return false };
        let word = scopes.token(demand as usize);
        if offset != at as usize || tokens.at(word) != demand as usize {
            return false;
        }
        if places == DEFAULT_USED | UNEVALUATED {
            return finding.rule == "undeclared"
                && self.prove(DEFAULT_USED)
                && self.prove(UNEVALUATED)
                && tokens.parent(site).is_some_and(|up| tokens.is_word(up.wrapping_sub(1), Symbol::NOEXCEPT))
                && tokens.is_name(word)
                && tokens.is(word + 1, Op::OpenParen)
                && scopes.of(word, DEPTH) == FREE;
        }
        let outer = scopes.of(word, DEPTH);
        matches!(outer, FREE | METHOD)
            && self.prove(outer)
            && (places == outer | UNREAD_OPERAND || places == outer | UNEVALUATED)
            && tokens.is_word(word, Symbol::NOEXCEPT)
            && tokens.is(word + 1, Op::OpenParen)
            && tokens.partner(word + 1).is_some_and(|end| word + 1 < site && site < end)
    }

    fn proves_query_formation(&self, scopes: &Places, finding: &Finding, places: u64, arms: &Range<usize>) -> bool {
        let Some(crate::base::LocalCheck::Formation { demand, at }) = finding.local else { return false };
        if places & self.accepted != 0
            || self.parsed != 0
            || self.refused.is_empty()
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || !crate::base::has_entry_point(scopes.unit)
        {
            return false;
        }
        let token = scopes.token(at as usize);
        let site = scopes.token(demand as usize);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let formed = places == CLASS_BODY | CLASS_USED
            || places == FREE | LOCAL_MEMBER
            || places == FREE | GENERIC_LAMBDA_UNUSED
            || places == FREE | GENERIC_LAMBDA_USED
            || places == FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA
                && scopes.checked_place(finding, places, arms) == Some(FIELD_LAMBDA);
        formed
            && line == finding.line
            && **file == finding.file
            && scopes.tokens.at(token) == at as usize
            && scopes.tokens.at(site) == demand as usize
            && scopes.of(site, DEPTH) == FREE
            && self.prove(FREE)
    }

    fn proves_selected_declaration(
        &self,
        scopes: &Places,
        finding: &Finding,
        places: u64,
        arms: &Range<usize>,
    ) -> bool {
        let Some(crate::base::LocalCheck::SelectedDeclaration { test, selected, start, end, at }) = finding.local
        else {
            return false;
        };
        if places != FREE | OPEN_ARM
            || places & self.accepted != 0
            || self.parsed != 0
            || self.refused.is_empty()
            || !self.prove(FREE)
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || !(start..end).contains(&at)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let first = scopes.token(test as usize);
        let token = scopes.token(at as usize);
        let Some(open) = tokens.parent(token) else { return false };
        let Some(close) = tokens.partner(open) else { return false };
        let Some(paren) = first.checked_sub(1).and_then(|k| tokens.partner(k)) else { return false };
        let branch = if selected { Some(paren) } else { tokens.partner(paren + 1).map(|end| end + 1) };
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        **file == finding.file
            && line == finding.line
            && tokens.at(token) == at as usize
            && tokens.at(first) == test as usize
            && tokens.is_word(first, Symbol::SIZEOF)
            && open > 0
            && branch == Some(open - 1)
            && tokens.is(open, Op::OpenBrace)
            && (selected || tokens.is_word(open - 1, Symbol::ELSE))
            && *arms == (tokens.end(open - 1)..tokens.end(close))
            && tokens.at(open) < start as usize
            && tokens.at(close) >= end as usize
            && scopes.of(first - 1, DEPTH) == FREE
    }

    fn proves_constraint(&self, scopes: &Places, finding: &Finding, places: u64) -> bool {
        let Some(crate::base::LocalCheck::ConstraintName { body, at }) = finding.local else { return false };
        if finding.rule != "undeclared"
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || places & self.accepted != 0
            || !self.refused.contains(&FUNCTION_HEAD)
            || !crate::base::has_entry_point(scopes.unit)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let name = scopes.token(at as usize);
        let open = scopes.token(body as usize);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let Some(word) = finding.unknown_value.as_deref() else { return false };
        let owner = std::iter::successors(Some(name), |&k| tokens.parent(k).filter(|&up| tokens.is(up, Op::OpenParen)))
            .last()
            .unwrap_or(name);
        **file == finding.file
            && line == finding.line
            && tokens.at(name) == at as usize
            && tokens.at(open) == body as usize
            && name < open
            && tokens.is_word(name, Symbol::STD)
            && tokens.is(name + 1, Op::Scope)
            && tokens.is(name + 3, Op::Less)
            && tokens.is(name + 5, Op::Greater)
            && tokens.text(scopes.unit, name + 2) == word
            && finding.message == format!("unknown name `std::{word}`")
            && scopes.block(open) == Some(Block::Function)
            && tokens.parent(owner) == tokens.parent(open)
            && (places == FUNCTION_HEAD | UNEVALUATED && tokens.parent(open).is_none()
                || places == CLASS_BODY | CLASS_UNUSED | FUNCTION_HEAD
                    && tokens.parent(open).is_some_and(|up| scopes.block(up) == Some(Block::Type)))
    }

    fn proves_definition(&self, scopes: &Places, finding: &Finding, places: u64, key: &str) -> bool {
        let Some(crate::base::LocalCheck::DefinitionLookup { body, site, at }) = finding.local else { return false };
        if finding.rule != "undeclared"
            || key != "_ is not declared"
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || places & self.accepted != 0
            || self.parsed != 0
            || !self.refused.contains(&TEMPLATE_UNUSED)
            || !crate::base::has_entry_point(scopes.unit)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let open = scopes.token(body as usize);
        let anchor = scopes.token(site as usize);
        let token = scopes.token(at as usize);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let written = tokens.text(scopes.unit, token);
        let name = written.find('_').filter(|_| tokens.is_number(token)).map_or(written, |k| &written[k..]);
        if **file != finding.file
            || line != finding.line
            || tokens.at(open) != body as usize
            || tokens.at(anchor) != site as usize
            || tokens.at(token) != at as usize
            || finding.unknown_value.as_deref() != Some(name)
            || finding.message != format!("`{name}` is not declared")
            || scopes.block(open) != Some(Block::Function)
        {
            return false;
        }
        if open == anchor {
            return places == PARTIAL_METHOD_UNUSED | METHOD_UNUSED
                && tokens.parent(token) == Some(open)
                && tokens.parent(open).is_some_and(|class| scopes.block(class) == Some(Block::Type));
        }
        if tokens.parent(anchor) != Some(open) || scopes.of(anchor, DEPTH) & self.accepted != 0 {
            return false;
        }
        if tokens.is(anchor, Op::OpenBrace) {
            let branch = if tokens.is_number(token) { DEAD_ARM_IN_TEMPLATE } else { OPEN_ARM };
            return tokens.parent(token) == Some(anchor)
                && scopes.block(anchor) == Some(Block::Control)
                && places == FREE | TEMPLATE_USED | branch;
        }
        let query = FREE | TEMPLATE_USED | UNREAD_OPERAND;
        (places == query || places == query | UNEVALUATED)
            && tokens.is_word(anchor, Symbol::SIZEOF)
            && tokens.is_word(anchor.wrapping_sub(1), Symbol::RETURN)
            && tokens.is(anchor + 1, Op::OpenParen)
            && tokens
                .partner(anchor + 1)
                .is_some_and(|end| anchor + 1 < token && token < end && tokens.is(end + 1, Op::Semicolon))
            && tokens.parent(token).is_some_and(|up| {
                up == anchor + 1 || tokens.is(up, Op::OpenParen) && tokens.parent(up) == Some(anchor + 1)
            })
    }

    fn proves_return(&self, scopes: &Places, finding: &Finding, places: u64) -> bool {
        let Some(crate::base::LocalCheck::SpecializedReturn { head, body, bare, call }) = finding.local else {
            return false;
        };
        let &[at] = finding.offsets.as_slice() else { return false };
        let tokens = scopes.tokens;
        let open = scopes.token(body);
        let name = scopes.token(head);
        let token = scopes.token(at);
        let empty = !bare && tokens.partner(open) == Some(open + 1);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(if bare { at } else { head }));
        if finding.rule != "return"
            || finding.in_instance
            || self.parsed != 0
            || places & self.accepted != 0
            || self.refused.is_empty()
            || !self.prove(FREE)
            || !crate::base::has_entry_point(scopes.unit)
            || **file != finding.file
            || line != finding.line
            || tokens.at(open) != body
            || tokens.at(name) != head
            || head >= body
            || tokens.parent(open) != tokens.parent(name)
            || tokens.head(open) != tokens.head(name)
            || scopes.block(open) != Some(Block::Function)
            || if bare {
                tokens.at(token) != at
                    || tokens.parent(token) != Some(open)
                    || !tokens.is_word(token, Symbol::RETURN)
                    || !tokens.is(token + 1, Op::Semicolon)
            } else {
                at != body + 1
            }
        {
            return false;
        }
        let Some(site) = call else {
            return tokens.parent(open).is_none()
                && (places == FREE | FULL_FUNCTION
                    || empty && places == FILE && scopes.of(open, DEPTH) == FULL_FUNCTION);
        };
        let callee = scopes.token(site);
        let method = places & !(PARTIAL_METHOD_UNUSED | PARTIAL_METHOD_USED);
        (matches!(method, STATIC_METHOD | METHOD | METHOD_UNUSED)
            && matches!(places ^ method, PARTIAL_METHOD_UNUSED | PARTIAL_METHOD_USED)
            || empty && places == CLASS_BODY | PARTIAL_USED)
            && tokens.parent(open).is_some_and(|class| scopes.block(class) == Some(Block::Type))
            && tokens.at(callee) == site
            && tokens.word(callee) == tokens.word(name)
            && matches!(tokens.op(callee.wrapping_sub(1)), Some(Op::Scope | Op::Dot))
            && tokens.is(callee + 1, Op::OpenParen)
            && tokens.partner(callee + 1) == Some(callee + 2)
            && scopes.of(callee, DEPTH) == FREE
    }

    fn proves_link(&self, scopes: &Places, finding: &Finding, places: u64) -> bool {
        let Some(crate::base::LocalCheck::LinkDemand { body, at }) = finding.local else { return false };
        if finding.rule != "undeclared"
            || finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || places & self.accepted != 0
            || self.parsed != 0
            || !crate::base::has_entry_point(scopes.unit)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let token = scopes.token(at as usize);
        let open = scopes.token(body as usize);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let site = match scopes.block(open) {
            Some(Block::Lambda) => places == FREE | GENERIC_LAMBDA_UNUSED,
            Some(Block::Function) if scopes.is_accessor(open) => places == CLASS_BODY | GETTER,
            Some(Block::Function) if scopes.around(open) == Block::Type => {
                places == FREE | LOCAL_METHOD | METHOD_UNUSED
            }
            Some(Block::Function) => places == FREE | BEHIND_RETURN,
            _ => false,
        };
        site && **file == finding.file
            && line == finding.line
            && tokens.at(token) == at as usize
            && tokens.at(open) == body as usize
            && tokens.parent(token) == Some(open)
    }

    fn proves_default(&self, scopes: &Places, finding: &Finding, places: u64) -> bool {
        let Some(crate::base::LocalCheck::DefaultArgument { call, at }) = finding.local else { return false };
        if !finding.in_instance
            || places != FUNCTION_HEAD | DEFAULT_USED
            || places & self.accepted != 0
            || self.parsed != 0
            || self.refused.is_empty()
            || finding.offsets.as_slice() != [at as usize]
            || scopes.tokens.at(scopes.token(at as usize)) != at as usize
        {
            return false;
        }
        let checked = |call: u32| {
            let token = scopes.token(call as usize);
            scopes.tokens.at(token) == call as usize && scopes.of(token, DEPTH) == FREE
        };
        self.prove(FREE)
            && scopes.of(scopes.token(at as usize), DEPTH) == places
            && (checked(call) || other_default_calls(scopes.unit, call, at).iter().copied().any(checked))
    }

    fn proves_local_member(&self, places: u64, finding: &Finding, key: &str) -> bool {
        if places & LOCAL_MEMBER == 0
            || places & self.accepted != 0
            || finding.offsets.len() != 1
            || finding.in_instance
            || !self.refused.contains(&LOCAL_MEMBER)
        {
            return false;
        }
        let outer = places & !LOCAL_MEMBER;
        if self.parsed != 0 {
            return outer & ACCESSORS == 0
                && outer & COMBINED & !self.parsed == 0
                && finding.rule == "class"
                && matches!(
                    key,
                    "_ is _ and cannot be _"
                        | "_ cannot be both _ and _"
                        | "_ cannot be _: it is static, const or a reference"
                        | "_ is a field; _ needs _ here"
                        | "_ is the name of a constructor, which has no return type"
                        | "_ is no constructor and cannot initialize members before its body"
                        | "a constructor cannot be _, _ or _"
                        | "a destructor takes no parameters"
                );
        }
        // A local type is checked before discarding statements, but not in an accessor or another local type's field.
        let in_function =
            outer & FREE != 0 && matches!(outer & !FREE, DEAD_ARM | OPEN_ARM | FULL_FUNCTION | GENERIC_LAMBDA_UNUSED);
        if !in_function && outer != (CLASS_BODY | FIELD_LAMBDA | LAMBDA) {
            return false;
        }
        match finding.rule {
            "class" => matches!(
                key,
                "_ is a bit-field and needs an integer type, not _"
                    | "_ has # bits, but its type has only #"
                    | "_ is a reference and cannot be in a union"
                    | "_ cannot be _; only special members and comparisons can"
                    | "_ is declared static and not static with the same parameters"
                    | "_ is initialized twice"
                    | "a constructor that calls another one can initialize nothing else"
                    | "the constructor leaves the constant _ without a value"
                    | "the constructor leaves the reference _ without a target"
                    | "_ is marked _, but no base of _ has a virtual function like it"
                    | "_ cannot be overridden in _: it is _ in a base class"
                    | "_ must be _, like the function it overrides"
                    | "_ overrides a virtual function, so it cannot be deleted"
                    | "_ returns _, but the virtual function it overrides returns _"
            ),
            "declaration" => matches!(
                key,
                "_ cannot have the type _"
                    | "_ cannot be a parameter of type _"
                    | "_ needs a default value, because the parameter before it has one"
                    | "the default value of _ cannot use the parameter _"
                    | "a defaulted _ must return _, not _"
                    | "a defaulted _ must be _ and take a constant reference to _"
                    | "_ at offset # overlaps the field _"
                    | "_ needs a value in parentheses"
            ),
            _ => false,
        }
    }
}

fn proven() -> &'static HashMap<&'static str, Answers> {
    static TABLE: OnceLock<HashMap<&'static str, Answers>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mask = |text: &str| u64::from_str_radix(text, 16).unwrap_or_default();
        let read = |line: &'static str| {
            let (masks, key) = line.split_once(' ')?;
            let (masks, parsed) = masks.split_once('~').unwrap_or((masks, ""));
            let mut masks = masks.split(',').map(mask);
            Some((key, Answers { accepted: masks.next()?, refused: masks.collect(), parsed: mask(parsed) }))
        };
        PROVEN.lines().filter_map(read).collect()
    })
}

#[cfg(feature = "trace")]
pub mod trace {
    use std::cell::RefCell;

    pub struct Seen {
        pub rule: &'static str,
        pub key: String,
        pub places: u64,
        pub line: usize,
        pub column: Option<usize>,
        pub is_kept: bool,
    }

    thread_local! {
        pub static SEEN: RefCell<Vec<Seen>> = const { RefCell::new(Vec::new()) };
    }
}

/// Whether the compiler reads a place such as an unused template differs from message to message.
pub fn is_proven(unit: &Unit, finding: &Finding) -> bool {
    proof(unit, finding, true)
}

fn proof(unit: &Unit, finding: &Finding, activation: bool) -> bool {
    let is_read = EVERYWHERE.contains(&finding.rule) && !finding.message.contains("` is no suffix: ");
    if finding.advisory || is_read || ADVISORY_RULES.contains(&finding.rule) {
        return true;
    }
    let key = key(&finding.message);
    let unknown = Answers::default();
    let answers = proven().get(key.as_str()).unwrap_or(&unknown);
    let scopes = Places::new(unit);
    let mut arms = 0..usize::MAX;
    let mut places = scopes.of_finding(finding, &mut arms);
    if finding.in_instance {
        let chosen = |mask: u64| if mask == OPEN_ARM { FILE } else { mask & !OPEN_ARM };
        places = places.into_iter().map(chosen).collect();
    }
    if PARSED.contains(&finding.rule) {
        let parsed = |mask: u64| if mask & UNREAD_OPERAND == 0 { mask } else { mask & !UNREAD_OPERAND | UNEVALUATED };
        places = places.into_iter().map(parsed).collect();
    }
    // In a discarded arm the compiler knows the members of `std::string` and own classes, but not of `std::vector<T>`.
    let is_instance = finding.rule == "member" && finding.message.contains("`std::") && finding.message.contains('<');
    const DEAD: u64 = DEAD_ARM | DEAD_ARM_IN_TEMPLATE | DEAD_ARM_IN_FIELD;
    let is_asked = |places: u64| {
        places & UNREAD_OPERAND == 0
            && !(is_instance && places & DEAD != 0)
            && !UNASKED
                .iter()
                .any(|&(rule, text, silent)| rule == finding.rule && key.starts_with(text) && places & silent != 0)
    };
    let mut proofs = places.iter().enumerate().map(|(i, &places)| {
        if matches!(finding.local, Some(crate::base::LocalCheck::SpecializedReturn { .. })) {
            return activation && is_asked(places) && answers.proves_return(&scopes, finding, places);
        }
        if matches!(finding.local, Some(crate::base::LocalCheck::DefinitionLookup { .. })) {
            return answers.proves_definition(&scopes, finding, places, &key);
        }
        if places & (UNREAD_OPERAND | UNEVALUATED) != 0
            && (activation && finding.rule == "literal"
                || matches!(finding.local, Some(crate::base::LocalCheck::Formation { .. })))
            && answers.proves_operand(&scopes, finding, places)
        {
            return true;
        }
        if let Some(crate::base::LocalCheck::Syntax { part, at, .. }) = finding.local {
            if finding.offsets.as_slice() != [at as usize] {
                return false;
            }
            use crate::base::Obligation;
            if part == Obligation::TemplateHead {
                return is_asked(places) && answers.proves_syntax(&scopes, finding, places);
            }
            if matches!(
                part,
                Obligation::Guide | Obligation::SetterCapture | Obligation::LocalCapture | Obligation::DefaultUse
            ) {
                return activation && is_asked(places) && answers.proves_syntax(&scopes, finding, places);
            }
        }
        is_asked(places)
            && (answers.prove(places)
                || activation && answers.proves_syntax(&scopes, finding, places)
                || answers.proves_default(&scopes, finding, places)
                || answers.proves_constraint(&scopes, finding, places)
                || answers.proves_query_formation(&scopes, finding, places, &arms)
                || answers.proves_forward_method(&scopes, finding, places)
                || answers.proves_selected_declaration(&scopes, finding, places, &arms)
                || activation && answers.proves_branch(&scopes, finding, places, &arms, &key)
                || answers.proves_link(&scopes, finding, places)
                || answers.proves_selected_operation(&scopes, finding, places)
                || answers.proves_local_member(places, finding, &key)
                || answers.proves_checked(&scopes, finding, places, &arms)
                || answers.proves_formation(&scopes, finding, places, &key)
                || activation
                    && finding
                        .offsets
                        .get(i)
                        .is_some_and(|&at| answers.proves_initializer(&scopes, finding, places, &key, at)))
    });
    let is_kept = if finding.offsets.is_empty() { proofs.all(|proof| proof) } else { proofs.any(|proof| proof) };
    #[cfg(feature = "trace")]
    {
        if !activation {
            return is_kept;
        }
        let seen = places.iter().enumerate().filter(|(_, &places)| is_asked(places)).map(|(k, &places)| {
            let at = finding.offsets.get(k).map(|&at| (unit.line_of(at), at));
            let line = at.map_or(finding.line, |(line, _)| unit.at(line).1);
            let column = at.map(|(line, at)| at - unit.starts[line]);
            trace::Seen { rule: finding.rule, key: key.clone(), places, line, column, is_kept }
        });
        trace::SEEN.with_borrow_mut(|all| all.extend(seen));
        true
    }
    #[cfg(not(feature = "trace"))]
    is_kept
}

pub(super) fn activation_only(unit: &Unit, finding: &Finding) -> bool {
    let scopes = Places::new(unit);
    (finding.rule == "literal"
        || matches!(finding.local, Some(crate::base::LocalCheck::SpecializedReturn { .. }))
        || matches!(
            finding.local,
            Some(crate::base::LocalCheck::CommonResult { .. } | crate::base::LocalCheck::Syntax { .. })
        )
        || finding.offsets.iter().any(|&at| scopes.has_initializer(at))
        || !scopes.tokens.is_empty()
            && matches!(finding.offsets.as_slice(), &[at]
            if scopes.of(scopes.token(at), DEPTH) & (OPEN_ARM | DEAD_ARM | MATCH_ARM) != 0))
        && !proof(unit, finding, false)
}

pub(super) fn names_in(message: &str) -> Vec<(usize, &str)> {
    let called = message.match_indices("()").filter_map(|(end, _)| {
        let name = message[..end].rsplit(|c: char| !c.is_alphanumeric() && c != '_').next()?;
        Some((end - name.len(), name)).filter(|(_, name)| !name.is_empty())
    });
    let quoted = message
        .split(['`', '\''])
        .skip(1)
        .step_by(2)
        .map(|name| (name.as_ptr() as usize - message.as_ptr() as usize, name));
    let mut names: Vec<_> = quoted.chain(called).chain(redefined(message).map(|name| (0, name))).collect();
    names.sort_unstable();
    names
}

fn redefined(message: &str) -> Option<&str> {
    let name = message.strip_prefix("redefinition of ")?.split(' ').next()?;
    (!name.contains(['`', '/'])).then_some(name)
}

fn key(message: &str) -> String {
    if redefined(message).is_some() {
        return "redefinition of _".to_string();
    }
    let message =
        message.strip_suffix(" in this file)").and_then(|rest| rest.rsplit_once(" (")).map_or(message, |cut| cut.0);
    let end = [" (declared at", " (first declared at"].iter().filter_map(|mark| message.find(mark)).min();
    let is_place = |word: &&str| {
        let line = word.trim_end_matches([',', ';', ')']).rsplit_once(':');
        line.is_some_and(|(file, line)| {
            !file.is_empty() && !line.is_empty() && line.bytes().all(|c| c.is_ascii_digit())
        })
    };
    let words = message[..end.unwrap_or(message.len())].split(' ');
    let message = words.map(|word| if is_place(&word) { "_" } else { word }).collect::<Vec<_>>().join(" ");
    let mut out = String::new();
    let mut chars = message.chars().peekable();
    let mut word = String::new();
    while let Some(c) = chars.next() {
        if c == '`' || c == '\'' && !out.ends_with(char::is_alphanumeric) && word.is_empty() {
            chars.by_ref().find(|&end| end == c);
            out.push_str(&std::mem::take(&mut word));
            out.push('_');
        } else if c.is_alphanumeric() || matches!(c, '_' | ':' | '.') {
            word.push(c);
        } else {
            let called = c == '(' && !word.is_empty() && chars.peek() == Some(&')');
            out.push_str(if called { "_" } else { &word });
            word.clear();
            out.push(c);
        }
    }
    out.push_str(&word);
    let mut short = String::new();
    for c in out.chars() {
        if !c.is_ascii_digit() {
            short.push(c);
        } else if !short.ends_with('#') {
            short.push('#');
        }
    }
    let short = short.strip_suffix(SUGGESTION).unwrap_or(&short);
    short.chars().take(KEY_LENGTH).collect()
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Layer {
    token: usize,
    method: Option<usize>,
    inner: u64,
    depth: u32,
}

/// The last token before a change, whether what follows it is behind a jump, and whether a statement starts there.
type Jumps = Vec<(usize, bool, bool)>;

#[derive(Default)]
struct Known {
    locals: OnceLock<local::Checks>,
    objects: Mutex<HashMap<usize, bool>>,
    layers: Mutex<HashMap<Layer, u64>>,
    jumps: Mutex<HashMap<usize, Jumps>>,
    lines: OnceLock<HashMap<usize, Vec<usize>>>,
    words: OnceLock<HashMap<Symbol, Vec<usize>>>,
    row: Mutex<Option<(String, usize, Arc<Row>)>>,
}

struct Row {
    tokens: Vec<usize>,
    names: HashMap<Symbol, Vec<usize>>,
    after: usize,
    end: usize,
}

pub(super) struct Places<'u> {
    unit: &'u Unit,
    pub tokens: &'u TokenIndex,
    known: &'u Known,
}

struct Head {
    name: Option<usize>,
    is_class: bool,
    is_full: bool,
    is_partial: bool,
}

impl<'u> Places<'u> {
    pub fn new(unit: &'u Unit) -> Places<'u> {
        Places { unit, tokens: TokenIndex::of(unit), known: unit.cached(Known::default) }
    }

    fn reached_operand(&self, at: usize) -> bool {
        struct Exits(Option<crate::base::SpanIndex>);
        let Exits(spans) = self.unit.cached(|| {
            let model = crate::model::Analysis::wait(self.unit).ok().flatten();
            Exits(model.and_then(|m| m.ask(|typer| typer.after_exits().clone())))
        });
        spans.as_ref().is_some_and(|spans| !crate::base::in_span(spans, at))
    }

    fn of_finding(&self, finding: &Finding, arms: &mut Range<usize>) -> Vec<u64> {
        if self.tokens.is_empty() {
            return vec![FILE];
        }
        if let &[at] = finding.offsets.as_slice() {
            return vec![self.with_arms(self.token(at), DEPTH, arms)];
        }
        if !finding.offsets.is_empty() {
            return finding.offsets.iter().map(|&at| self.of(self.token(at), DEPTH)).collect();
        }
        let row = self.row(&finding.file, finding.line);
        let names = names_in(&finding.message);
        let sites = |&(_, name): &(usize, &str)| {
            let name = self.tokens.names.find(name)?;
            if let Some(sites) = row.names.get(&name) {
                return Some(sites.clone());
            }
            (row.after..row.end).find(|&i| self.tokens.name(i) == Some(name)).map(|i| vec![i])
        };
        let asserts = || {
            let is_assert = |&&i: &&usize| self.tokens.is_word(i, Symbol::STATIC_ASSERT);
            let sites: Vec<usize> = row.tokens.iter().filter(is_assert).copied().collect();
            (finding.message == "static assertion failed" && !sites.is_empty()).then_some(sites)
        };
        let chosen = names.iter().find_map(sites).or_else(asserts).unwrap_or_else(|| row.tokens.clone());
        chosen.into_iter().map(|i| self.of(i, DEPTH)).collect()
    }

    fn row(&self, file: &str, number: usize) -> Arc<Row> {
        let known = self.known.row.lock().ok().and_then(|known| {
            let (own, line, row) = known.as_ref()?;
            (own == file && *line == number).then(|| Arc::clone(row))
        });
        known.unwrap_or_else(|| {
            let tokens = self.on_line(file, number);
            let mut names: HashMap<Symbol, Vec<usize>> = HashMap::default();
            for &i in &tokens {
                if let Some(name) = self.tokens.name(i) {
                    names.entry(name).or_default().push(i);
                }
            }
            let after = tokens.last().map_or(0, |&last| last + 1);
            let ends = |&i: &usize| matches!(self.tokens.op(i), Some(Op::Semicolon | Op::OpenBrace | Op::CloseBrace));
            let is_open = after > 0 && !ends(&(after - 1));
            let end = if is_open { (after..self.tokens.len()).find(ends).unwrap_or(self.tokens.len()) } else { after };
            let row = Arc::new(Row { tokens, names, after, end });
            if let Ok(mut known) = self.known.row.lock() {
                *known = Some((file.to_string(), number, Arc::clone(&row)));
            }
            row
        })
    }

    pub fn rows<'p>(&'p self, file: &'p str, number: usize) -> impl Iterator<Item = usize> + 'p {
        let unit = self.unit;
        let lines = self.known.lines.get_or_init(|| {
            let mut lines: HashMap<usize, Vec<usize>> = HashMap::default();
            for i in 0..unit.line_count() {
                lines.entry(unit.at(i).1).or_default().push(i);
            }
            lines
        });
        lines.get(&number).into_iter().flatten().copied().filter(move |&i| **unit.at(i).0 == *file)
    }

    pub fn on_line(&self, file: &str, number: usize) -> Vec<usize> {
        let starts = &self.unit.starts;
        let start = |i: usize| starts.get(i).map_or(self.tokens.len(), |&at| self.tokens.count_before(at));
        self.rows(file, number).flat_map(|i| start(i)..start(i + 1)).collect()
    }

    fn sites(&self, word: Option<Symbol>) -> impl DoubleEndedIterator<Item = usize> + '_ {
        let words = self.known.words.get_or_init(|| {
            let mut words: HashMap<Symbol, Vec<usize>> = HashMap::default();
            for i in 0..self.tokens.len() {
                if let Some(word) = self.tokens.word(i) {
                    words.entry(word).or_default().push(i);
                }
            }
            words
        });
        word.and_then(|word| words.get(&word)).into_iter().flatten().copied()
    }

    fn token(&self, at: usize) -> usize {
        let i = self.tokens.count_before(at + 1).saturating_sub(1);
        // Attributes are no tokens; they belong to what follows them.
        if self.tokens.end(i) <= at && i + 1 < self.tokens.len() {
            i + 1
        } else {
            i
        }
    }

    fn layer(&self, layer: Layer) -> (u64, Option<Layer>) {
        let tokens = self.tokens;
        let Layer { token: mut k, mut method, mut inner, depth } = layer;
        let mut mask = 0;
        loop {
            if self.is_behind_sizeof(k) {
                mask |= UNREAD_OPERAND;
            }
            let Some(up) = tokens.parent(k).filter(|&up| !tokens.is(up, Op::OpenBrace)) else { break };
            mask |= self.in_paren(up, k, layer.token);
            k = up;
        }
        mask |= self.in_statement(k, method, depth);
        let first = self.first_word(k);
        if tokens.is_any_word(first, &[Symbol::STRUCT, Symbol::CLASS, Symbol::UNION, Symbol::ENUM]) {
            inner |= ACCESSOR_TYPE;
        }
        if k > first && self.is_code(self.around(k)) {
            mask |= match tokens.word(first) {
                Some(Symbol::NAMESPACE) => NAMESPACE_NAME_IN_CODE,
                Some(Symbol::USING) if tokens.is_word(first + 1, Symbol::NAMESPACE) => USING_NAMESPACE_IN_CODE,
                Some(Symbol::USING) if !tokens.is(first + 2, Op::Assign) => USING_NAME_IN_CODE,
                _ => 0,
            };
        }
        if self.block(k) == Some(Block::Type) {
            method = None;
        }
        let Some(brace) = tokens.parent(k) else { return (mask, None) };
        if self.is_behind(brace, k) {
            mask |= BEHIND_RETURN;
        }
        let place = self.in_brace(brace, method, depth);
        mask |= place;
        if place & (LAMBDA | GENERIC_LAMBDA_UNUSED | GENERIC_LAMBDA_USED) != 0 {
            inner |= ACCESSOR_LAMBDA;
        }
        if self.is_accessor(brace) {
            mask |= inner;
        }
        if self.block(brace) == Some(Block::Function) && self.around(brace) == Block::Type {
            method = method.or(Some(brace));
        }
        (mask, Some(Layer { token: brace, method, inner, depth }))
    }

    fn layers(&self, at: usize, depth: u32) -> u64 {
        let known = |layer: &Layer| self.known.layers.lock().ok()?.get(layer).copied();
        let (mut mask, mut passed) = (0, Vec::new());
        let mut next = Some(Layer { token: at, method: None, inner: 0, depth });
        while let Some(layer) = next {
            if let Some(found) = known(&layer) {
                mask = found;
                break;
            }
            let (own, around) = self.layer(layer);
            passed.push((layer, own));
            next = around;
        }
        if let Ok(mut known) = self.known.layers.lock() {
            for (layer, own) in passed.into_iter().rev() {
                mask |= own;
                known.insert(layer, mask);
            }
        }
        mask
    }

    fn of(&self, at: usize, depth: u32) -> u64 {
        self.with_arms(at, depth, &mut (0..usize::MAX))
    }

    fn with_arms(&self, at: usize, depth: u32, arms: &mut Range<usize>) -> u64 {
        let tokens = self.tokens;
        let mut mask = self.layers(at, depth);
        if mask & FIELD_LAMBDA != 0 && mask & (CLASS_UNUSED | FULL_UNUSED | PARTIAL_UNUSED) != 0 {
            mask |= FIELD_LAMBDA_UNUSED;
        }
        if mask & NAMESPACE_NAME_IN_CODE != 0 && mask & TEMPLATES != 0 {
            mask |= NAMESPACE_NAME_IN_TEMPLATE;
        }
        let at = tokens.at(at);
        for arm in constexpr_arms(&self.unit.text).iter().filter(|arm| (arm.start..arm.end).contains(&at)) {
            if arm.live != Some(true) {
                arms.start = arms.start.max(arm.start);
                arms.end = arms.end.min(arm.end);
            }
            mask |= match arm.live {
                Some(true) => 0,
                Some(false) if mask & FIELD_LAMBDA != 0 => DEAD_ARM_IN_FIELD,
                Some(false) if mask & TEMPLATES != 0 => DEAD_ARM_IN_TEMPLATE,
                Some(false) => DEAD_ARM,
                None => OPEN_ARM,
            };
        }
        if mask & IN_DEFER != 0 && mask & BEHIND_RETURN != 0 {
            mask = mask & !(IN_DEFER | BEHIND_RETURN) | DEFER_BEHIND_RETURN;
        }
        if mask == 0 {
            FILE
        } else {
            mask
        }
    }

    fn is_accessor(&self, brace: usize) -> bool {
        let tokens = self.tokens;
        let last = brace.wrapping_sub(1);
        let word = if tokens.is_word(last, Symbol::CONST) { last.wrapping_sub(1) } else { last };
        matches!(tokens.text(self.unit, word), "get" | "set")
            && tokens.parent(brace).is_some_and(|up| {
                tokens.is(up, Op::OpenBrace) && (tokens.head(up)..up).any(|n| tokens.is_word(n, Symbol::PROPERTY))
            })
    }

    fn block(&self, brace: usize) -> Option<Block> {
        self.tokens.block(brace).map(|block| if self.is_accessor(brace) { Block::Function } else { block })
    }

    fn around(&self, brace: usize) -> Block {
        let mut up = self.tokens.parent(brace);
        while let Some(open) = up.filter(|&open| !self.tokens.is(open, Op::OpenBrace)) {
            up = self.tokens.parent(open);
        }
        up.and_then(|open| self.block(open)).unwrap_or(Block::File)
    }

    fn is_code(&self, block: Block) -> bool {
        matches!(block, Block::Function | Block::Lambda | Block::Control | Block::Block)
    }

    fn first_word(&self, k: usize) -> usize {
        let tokens = self.tokens;
        let mut first = tokens.head(k);
        while tokens.is_any_word(first, &[Symbol::PUBLIC, Symbol::PRIVATE, Symbol::PROTECTED])
            && tokens.is(first + 1, Op::Colon)
        {
            first += 2;
        }
        first
    }

    fn in_paren(&self, open: usize, k: usize, site: usize) -> u64 {
        const OPERANDS: [Symbol; 6] =
            [Symbol::SIZEOF, Symbol::DECLTYPE, Symbol::NOEXCEPT, Symbol::ALIGNOF, Symbol::TYPEID, Symbol::REQUIRES];
        let tokens = self.tokens;
        let before = open.wrapping_sub(1);
        if tokens.is(open, Op::OpenBracket) && self.is_assigned_index(open) {
            return ASSIGNED_INDEX;
        }
        if !tokens.is(open, Op::OpenParen) {
            return 0;
        }
        if tokens.is_any_word(before, &OPERANDS) {
            let call = tokens.is_word(before, Symbol::NOEXCEPT) && self.checked_free_call(open, site);
            return if call || self.is_read(open, k) { UNEVALUATED } else { UNREAD_OPERAND };
        }
        let Some(close) = tokens.partner(open) else { return 0 };
        let is_list =
            (tokens.is_name(before) || tokens.is(before, Op::CloseBracket) || tokens.is(before, Op::CloseParen))
                && !tokens.is_certain_call(open)
                && (matches!(
                    tokens.op(close + 1),
                    Some(Op::OpenBrace | Op::Arrow | Op::FatArrow | Op::Semicolon | Op::Colon | Op::Assign)
                ) || tokens.is_any_word(
                    close + 1,
                    &[Symbol::CONST, Symbol::NOEXCEPT, Symbol::OVERRIDE, Symbol::FINAL, Symbol::MUTABLE],
                ));
        if !is_list {
            return 0;
        }
        let commas = self.level(open + 1, close).filter(|&n| tokens.is(n, Op::Comma));
        let start = commas.take_while(|&n| n < k).last().unwrap_or(open) + 1;
        let given = self.level(start, k).find(|&n| tokens.is(n, Op::Assign));
        if given.is_none_or(|given| given < start + 2) {
            return 0;
        }
        let name = if tokens.is_name(before) { Some(before) } else { self.bound_name(before) };
        let count = self.count(open, close);
        let is_short = |paren: usize| tokens.partner(paren).is_some_and(|end| self.count(paren, end) < count);
        let used = name.is_some_and(|name| self.calls(name).any(|n| is_short(n + 1)));
        if used {
            DEFAULT_USED
        } else {
            DEFAULT_UNUSED
        }
    }

    fn checked_free_call(&self, open: usize, site: usize) -> bool {
        let tokens = self.tokens;
        if !tokens.is_name(site)
            || !tokens.is(site + 1, Op::OpenParen)
            || matches!(tokens.op(site.wrapping_sub(1)), Some(Op::Dot | Op::Arrow | Op::Scope))
            || is_global_name(tokens.text(self.unit, site))
        {
            return false;
        }
        let mut level = site;
        let mut end = tokens.partner(site + 1).map_or(site, |close| close + 1);
        while let Some(parent) = tokens.parent(level) {
            loop {
                match tokens.op(end) {
                    Some(Op::Dot | Op::Arrow) if tokens.is_name(end + 1) => end += 2,
                    Some(Op::OpenBracket) => {
                        let Some(close) = tokens.partner(end) else { return false };
                        end = close + 1;
                    }
                    _ => break,
                }
            }
            if matches!(tokens.op(end), Some(Op::OpenParen | Op::Less)) {
                return false;
            }
            if parent == open {
                return true;
            }
            let before = parent.wrapping_sub(1);
            let group = tokens.is(parent, Op::OpenParen)
                && !tokens.is_name(before)
                && !matches!(tokens.op(before), Some(Op::CloseParen | Op::CloseBracket | Op::Greater));
            let index = tokens.is(parent, Op::OpenBracket) && tokens.is_name(before);
            if !group && !index {
                return false;
            }
            level = parent;
            let Some(close) = tokens.partner(parent) else { return false };
            end = close + 1;
        }
        false
    }

    /// Of `sizeof(1 + nope(2))` the compiler looks up nothing, of `sizeof(nope(2))` the function.
    fn is_read(&self, open: usize, k: usize) -> bool {
        let tokens = self.tokens;
        let word = open.wrapping_sub(1);
        let is_type = tokens.is_word(word, Symbol::DECLTYPE);
        if tokens.is_any_word(word, &[Symbol::ALIGNOF, Symbol::REQUIRES])
            || tokens.is_word(k.wrapping_sub(1), Symbol::NEW) && !is_type && !self.in_bound(open)
        {
            return true;
        }
        let behind = |at: usize| {
            let end = tokens.path_end(at) + 1;
            tokens.angle(end).filter(|_| tokens.is(end, Op::Less)).map_or(end, |close| close + 1)
        };
        let behind_call =
            |at: usize| tokens.partner(at).filter(|_| tokens.is(at, Op::OpenParen)).map(|close| close + 1);
        if tokens.is_word(word, Symbol::NOEXCEPT) {
            let next = behind_call(behind(k));
            let goes_on = next.is_some_and(|next| {
                matches!(tokens.op(next), Some(Op::Dot | Op::Arrow | Op::OpenParen | Op::OpenBracket))
            });
            return tokens.is_name(k)
                && !tokens.is(k + 1, Op::Scope)
                && !matches!(tokens.op(k.wrapping_sub(1)), Some(Op::Dot | Op::Arrow | Op::Scope))
                && !is_global_name(tokens.text(self.unit, k))
                && !goes_on;
        }
        let mut first = open + 1;
        while tokens.is_any_word(first, &[Symbol::CONST, Symbol::TYPENAME])
            || !is_type && matches!(tokens.op(first), Some(Op::Star | Op::Minus))
        {
            first += 1;
        }
        let mut end = behind(first);
        if !tokens.is_name(first) || !(first..end).contains(&k) {
            return false;
        }
        while let Some(next) = match tokens.op(end) {
            Some(Op::OpenParen) => behind_call(end),
            Some(Op::Dot | Op::Arrow) => Some(end + 2),
            Some(Op::OpenBracket) if !is_type => tokens.partner(end).map(|close| close + 1),
            Some(Op::Star | Op::Amp | Op::And) => Some(end + 1),
            _ => tokens.is_word(end, Symbol::CONST).then_some(end + 1),
        } {
            let is_pointer = !matches!(tokens.op(end), Some(Op::OpenParen | Op::Dot | Op::Arrow | Op::OpenBracket));
            if is_pointer && tokens.is_name(next) {
                return false;
            }
            end = next;
        }
        tokens.partner(open) == Some(end)
    }

    fn in_bound(&self, open: usize) -> bool {
        let mut around = std::iter::successors(self.tokens.parent(open), |&up| self.tokens.parent(up));
        around.find(|&up| !self.tokens.is(up, Op::OpenParen)).is_some_and(|up| self.tokens.is(up, Op::OpenBracket))
    }

    fn is_behind_sizeof(&self, k: usize) -> bool {
        let tokens = self.tokens;
        if self.sites(Some(Symbol::SIZEOF)).next().is_none() {
            return false;
        }
        let mut at = k;
        while let Some(before) = at.checked_sub(1) {
            if tokens.is_word(before, Symbol::SIZEOF) {
                return !tokens.is(at, Op::OpenParen);
            }
            let is_word = tokens.is_word(before, Symbol::NEW) || tokens.is_name(before) && !tokens.is_name(at);
            at = match tokens.op(before) {
                Some(Op::CloseParen | Op::CloseBracket) => tokens.partner(before).unwrap_or(0),
                Some(Op::Greater) => tokens.angle(before).unwrap_or(before),
                Some(Op::Dot | Op::Arrow | Op::Scope | Op::Star | Op::Amp | Op::Minus | Op::Not | Op::Tilde) => before,
                _ if is_word => before,
                _ => return false,
            };
        }
        false
    }

    /// Of `a[k] = 1;` the compiler does not read `k` if `a` is an array of the file.
    fn is_assigned_index(&self, open: usize) -> bool {
        let tokens = self.tokens;
        let array = open.wrapping_sub(1);
        if !tokens.is_name(array) || !tokens.partner(open).is_some_and(|close| tokens.is(close + 1, Op::Assign)) {
            return false;
        }
        let word = tokens.word(array);
        let is_type = |n: usize| {
            tokens.word(n).is_some() && !tokens.is_any_word(n, &LEAVE)
                || matches!(tokens.op(n), Some(Op::Greater | Op::Star))
        };
        let declares = |&n: &usize| tokens.is(n + 1, Op::OpenBracket) && n > 0 && is_type(n - 1);
        let mut declared = self.sites(word).filter(declares).peekable();
        declared.peek().is_some() && declared.all(|n| tokens.parent(n).is_none())
    }

    fn level(&self, start: usize, end: usize) -> impl Iterator<Item = usize> + '_ {
        let mut next = start;
        std::iter::from_fn(move || {
            let k = (next < end).then_some(next)?;
            let opens = matches!(self.tokens.op(k), Some(Op::OpenParen | Op::OpenBracket | Op::OpenBrace));
            next = self.tokens.partner(k).filter(|&close| opens && close > k).unwrap_or(k) + 1;
            Some(k)
        })
    }

    fn count(&self, open: usize, close: usize) -> usize {
        let commas = self.level(open + 1, close).filter(|&n| self.tokens.is(n, Op::Comma)).count();
        if open + 1 == close {
            0
        } else {
            commas + 1
        }
    }

    fn bound_name(&self, bracket: usize) -> Option<usize> {
        let open = self.tokens.partner(bracket)?;
        let is_bound = self.tokens.is(open.wrapping_sub(1), Op::Assign) && self.tokens.is_name(open.wrapping_sub(2));
        is_bound.then(|| open - 2)
    }

    fn calls(&self, name: usize) -> impl Iterator<Item = usize> + '_ {
        let tokens = self.tokens;
        let word = tokens.word(name);
        self.sites(word).filter(move |&n| n != name && tokens.is_certain_call(n + 1) && self.may_mean(n, name))
    }

    fn may_mean(&self, site: usize, declared: usize) -> bool {
        may_mean(self.unit, self.tokens.at(site), self.tokens.at(declared))
    }

    fn is_declared(&self, function: usize) -> bool {
        let tokens = self.tokens;
        let Some(word) = tokens.word(function) else { return true };
        self.sites(Some(word)).any(|n| tokens.is(n + 1, Op::OpenParen) && !tokens.is_certain_call(n + 1))
    }

    fn statement_end(&self, k: usize) -> usize {
        let tokens = self.tokens;
        let ends = |&n: &usize| {
            matches!(tokens.op(n), Some(Op::Semicolon | Op::CloseBrace))
                || tokens.is(n, Op::OpenBrace) && !matches!(self.block(n), Some(Block::Init | Block::Lambda))
        };
        let end = self.level(k, tokens.len()).find(ends).unwrap_or(tokens.len());
        tokens.partner(end).filter(|_| tokens.is(end, Op::OpenBrace)).unwrap_or(end)
    }

    fn body_start(&self, first: usize, is_class: bool) -> usize {
        let tokens = self.tokens;
        let starts = |&n: &usize| match tokens.op(n) {
            Some(Op::Semicolon | Op::Assign) => true,
            Some(Op::Colon) => !is_class,
            Some(Op::OpenBrace) => !tokens.is_word(n.wrapping_sub(1), Symbol::REQUIRES),
            _ => false,
        };
        let mut first = first;
        while let Some(end) = tokens.is_word(first, Symbol::TEMPLATE).then(|| tokens.template_end(first)).flatten() {
            first = end + 1;
        }
        self.level(first, tokens.len()).find(starts).unwrap_or(tokens.len())
    }

    fn template_head(&self, first: usize) -> Option<Head> {
        let tokens = self.tokens;
        let mut is_full = false;
        let mut j = first;
        while tokens.is_word(j, Symbol::TEMPLATE) {
            let close = tokens.template_end(j)?;
            is_full |= close == j + 2;
            j = close + 1;
        }
        while j < tokens.len() {
            match tokens.word(j) {
                Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION) => {
                    let name = self.level(j + 1, tokens.len()).find(|&n| tokens.is_name(n));
                    let is_partial = name.is_some_and(|name| tokens.is(name + 1, Op::Less));
                    return Some(Head { name, is_class: true, is_full, is_partial });
                }
                Some(Symbol::USING | Symbol::CONCEPT) => {
                    return Some(Head { name: Some(j + 1), is_class: false, is_full, is_partial: false });
                }
                Some(Symbol::REQUIRES) if tokens.is(j + 1, Op::OpenParen) => {
                    j = tokens.partner(j + 1)? + 1;
                    continue;
                }
                _ => {}
            }
            if matches!(tokens.op(j), Some(Op::OpenParen | Op::OpenBrace | Op::Semicolon | Op::Assign)) {
                let last = j.wrapping_sub(1);
                let open = tokens.angle(last).filter(|_| tokens.is(last, Op::Greater));
                let name = Some(open.map_or(last, |open| open.wrapping_sub(1))).filter(|&name| tokens.is_name(name));
                return Some(Head { name, is_class: false, is_full, is_partial: false });
            }
            j += 1;
        }
        None
    }

    fn file_alias_name(&self, first: usize, k: usize) -> bool {
        let tokens = self.tokens;
        if tokens.parent(k).is_some()
            || !tokens.is_name(k)
            || !tokens.is_word(k.wrapping_sub(1), Symbol::USING)
            || !tokens.is(k + 1, Op::Assign)
            || tokens.template_end(first) != k.checked_sub(2)
        {
            return false;
        }
        let end = self.statement_end(k);
        end > k + 2 && tokens.is(end, Op::Semicolon)
    }

    fn in_statement(&self, k: usize, method: Option<usize>, depth: u32) -> u64 {
        let tokens = self.tokens;
        let first = self.first_word(k);
        let mut mask = 0;
        let is_member = tokens.parent(k).is_some_and(|up| self.block(up) == Some(Block::Type));
        if is_member {
            let end = self.statement_end(first).min(tokens.len());
            let paren = self.level(first, end).find(|&n| tokens.is(n, Op::OpenParen));
            let written = paren.is_some_and(|paren| {
                tokens.is_name(paren.wrapping_sub(1)) && tokens.is(paren.wrapping_sub(2), Op::Scope)
            });
            let converts = paren.is_some_and(|paren| (first..paren).any(|n| tokens.is_word(n, Symbol::OPERATOR)));
            if written && !converts && !self.level(first, k).any(|n| tokens.is(n, Op::Assign)) {
                mask |= WRITTEN_INSIDE;
            }
        }
        if !tokens.is_word(first, Symbol::TEMPLATE)
            || k == first && tokens.is(first + 1, Op::Less) && self.is_code(self.around(first))
        {
            return mask;
        }
        let Some(head) = self.template_head(first) else { return mask | TEMPLATE_UNUSED };
        if head.name == Some(k) && !head.is_full && self.file_alias_name(first, k) {
            return mask;
        }
        if k < self.body_start(first, head.is_class) {
            return mask
                | match head {
                    Head { is_full: true, .. } => FULL_HEAD,
                    Head { is_partial: true, .. } => PARTIAL_HEAD,
                    Head { is_class: true, .. } => CLASS_HEAD,
                    _ => FUNCTION_HEAD,
                };
        }
        if !head.is_class {
            return mask
                | if head.is_full {
                    FULL_FUNCTION
                } else if self.is_used(head.name, (first, self.statement_end(k)), depth) {
                    TEMPLATE_USED
                } else {
                    TEMPLATE_UNUSED
                };
        }
        let used = head.name.is_some_and(|name| self.is_made(name, &head, method.is_none(), depth));
        let called = method.is_some_and(|body| used && (head.is_full || self.is_method_called(body, head.name)));
        let of = |unused: u64, made: u64, dead: u64, live: u64| match (method, used, called) {
            (Some(_), _, true) => live,
            (Some(_), ..) => dead,
            (None, true, _) => made,
            (None, false, _) => unused,
        };
        mask | if head.is_full {
            of(FULL_UNUSED, FULL_USED, FULL_METHOD_UNUSED, FULL_METHOD_USED)
        } else if head.is_partial {
            of(PARTIAL_UNUSED, PARTIAL_USED, PARTIAL_METHOD_UNUSED, PARTIAL_METHOD_USED)
        } else {
            of(CLASS_UNUSED, CLASS_USED, CLASS_METHOD_UNUSED, CLASS_METHOD_USED)
        }
    }

    fn is_used(&self, name: Option<usize>, own: (usize, usize), depth: u32) -> bool {
        let Some(name) = name else { return false };
        let word = self.tokens.word(name);
        let is_use = |n: usize| {
            self.tokens.is_certain_call(n + 1)
                || self.tokens.is(n + 1, Op::Less)
                    && !self.tokens.is_word(self.first_word(self.outermost(n)), Symbol::TEMPLATE)
        };
        let is_outside = |n: &usize| !(own.0..=own.1).contains(n);
        self.sites(word).filter(is_outside).any(|n| is_use(n) && self.may_mean(n, name) && self.is_live(n, depth))
    }

    fn outermost(&self, mut k: usize) -> usize {
        while let Some(up) = self.tokens.parent(k).filter(|&up| !self.tokens.is(up, Op::OpenBrace)) {
            k = up;
        }
        k
    }

    fn is_live(&self, n: usize, depth: u32) -> bool {
        const DEAD: u64 = TEMPLATE_UNUSED
            | DEAD_ARM
            | DEAD_ARM_IN_TEMPLATE
            | DEAD_ARM_IN_FIELD
            | CONSTEVAL_ARM
            | CLASS_UNUSED
            | CLASS_METHOD_UNUSED
            | PARTIAL_UNUSED
            | PARTIAL_METHOD_UNUSED
            | FULL_UNUSED
            | FULL_METHOD_UNUSED
            | GENERIC_LAMBDA_UNUSED;
        depth > 0 && self.of(n, depth - 1) & DEAD == 0
    }

    /// The methods of a full specialization are read when it is named, its fields when an object of it is made.
    fn is_full_use(&self, n: usize, makes_object: bool) -> bool {
        let tokens = self.tokens;
        let Some(next) = tokens.angle(n + 1).map(|close| close + 1) else { return false };
        let up = tokens.parent(n);
        let in_class = up.is_some_and(|up| self.block(up) == Some(Block::Type));
        if in_class && matches!(tokens.op(next), Some(Op::Star | Op::Amp | Op::And)) {
            return false;
        }
        if !makes_object {
            return true;
        }
        let first = self.first_word(self.outermost(n));
        let is_explicit = tokens.is_word(first, Symbol::TEMPLATE) && !tokens.is(first + 1, Op::Less);
        let in_paren = up.is_some_and(|up| tokens.is(up, Op::OpenParen));
        match tokens.op(next) {
            Some(Op::OpenParen | Op::OpenBrace) => true,
            Some(Op::Semicolon) => !is_explicit && !in_paren,
            None => tokens.is_name(next) && !in_paren,
            _ => false,
        }
    }

    fn is_made(&self, name: usize, head: &Head, makes_object: bool, depth: u32) -> bool {
        if head.is_full && is_demanded(self.unit, self.tokens.at(name)) {
            return true;
        }
        let tokens = self.tokens;
        let word = tokens.word(name);
        let args = |n: usize| {
            let close = tokens.angle(n + 1).filter(|_| tokens.is(n + 1, Op::Less))?;
            Some((n + 2..close).map(|n| tokens.text(self.unit, n)).collect::<Vec<_>>())
        };
        let own = args(name);
        self.sites(word).any(|n| {
            let declares = || {
                let first = self.first_word(self.outermost(n));
                tokens.is_word(first, Symbol::TEMPLATE)
                    && self.template_head(first).is_some_and(|other| other.is_class && other.name == Some(n))
            };
            let within = || {
                let mut around = std::iter::successors(tokens.parent(n), |&up| tokens.parent(up));
                around.any(|up| {
                    self.block(up) == Some(Block::Type)
                        && self.template_head(self.first_word(up)).is_some_and(|other| {
                            other.is_class && other.name.is_some_and(|name| tokens.word(name) == word)
                        })
                })
            };
            matches!(tokens.op(n + 1), Some(Op::Less | Op::OpenParen | Op::OpenBrace))
                && (!head.is_full || args(n) == own && self.is_full_use(n, makes_object))
                && !declares()
                && !within()
                && !(head.is_full && self.names_owner(n))
                && self.may_mean(n, name)
                && self.is_live(n, depth)
        })
    }

    fn owner(&self, body: usize) -> Option<usize> {
        let tokens = self.tokens;
        let mut first = self.first_word(body);
        // Behind the braces of `S<int32>::S() : a{1} {` the token index starts a new head.
        while let Some(open) =
            first.checked_sub(1).filter(|&end| tokens.is(end, Op::CloseBrace)).and_then(|end| tokens.partner(end))
        {
            if self.block(open) != Some(Block::Init) {
                break;
            }
            first = self.first_word(open);
        }
        let paren = self.level(first, body).find(|&n| tokens.is(n, Op::OpenParen))?;
        let is_scope = |n: usize| tokens.angle(n).is_some_and(|close| close < paren && tokens.is(close + 1, Op::Scope));
        let list = (first..paren).rev().find(|&n| tokens.is(n, Op::Less) && is_scope(n))?;
        list.checked_sub(1).filter(|&name| tokens.is_name(name) && !tokens.is_word(first, Symbol::TEMPLATE))
    }

    fn names_owner(&self, n: usize) -> bool {
        let ends = |&k: &usize| {
            self.tokens.is(k, Op::Semicolon) || self.tokens.is(k, Op::OpenBrace) && self.block(k) != Some(Block::Init)
        };
        let end = self.level(self.first_word(self.outermost(n)), self.tokens.len()).find(ends);
        end.is_some_and(|end| self.block(end) == Some(Block::Function) && self.owner(end) == Some(n))
    }

    fn function_name(&self, body: usize) -> (Option<usize>, bool) {
        let tokens = self.tokens;
        let first = self.first_word(body);
        if self.is_accessor(body) {
            let owner = tokens.parent(body).map(|up| up.wrapping_sub(1));
            return (owner.filter(|&name| tokens.is_name(name)), false);
        }
        let open = self.level(first, body).find(|&n| {
            tokens.is(n, Op::OpenParen) && !tokens.is_any_word(n.wrapping_sub(1), &[Symbol::ALIGNAS, Symbol::REQUIRES])
        });
        let name = open.and_then(|open| open.checked_sub(1)).filter(|&name| tokens.is_name(name));
        let typed = name.is_some_and(|name| name > first && !tokens.is(name - 1, Op::Tilde));
        let words = [Symbol::EXPLICIT, Symbol::CONSTEXPR, Symbol::INLINE, Symbol::VIRTUAL];
        let builds = name.is_some_and(|name| (first..name).all(|n| tokens.is_any_word(n, &words)));
        (name, name.is_some() && (!typed || builds))
    }

    fn is_method_called(&self, body: usize, class: Option<usize>) -> bool {
        let tokens = self.tokens;
        let (Some(name), builds) = self.function_name(body) else { return false };
        if builds {
            return class.is_some();
        }
        let word = tokens.word(name);
        let is_accessor = self.is_accessor(body);
        let (mut called, mut declared) = (false, 0);
        for n in self.sites(word).filter(|&n| n != name) {
            let before = n.wrapping_sub(1);
            let reached = matches!(tokens.op(before), Some(Op::Dot | Op::Arrow | Op::Scope));
            called |= reached
                && (is_accessor || tokens.is(n + 1, Op::OpenParen) || tokens.is(n + 1, Op::Less))
                && self.may_mean(n, name);
            declared += usize::from(!reached && tokens.is(n + 1, Op::OpenParen) && !tokens.is_certain_call(n + 1));
        }
        called && declared == 0
    }

    fn is_label(&self, n: usize) -> bool {
        let tokens = self.tokens;
        tokens.is_any_word(n, &[Symbol::CASE, Symbol::DEFAULT]) || tokens.is_name(n) && tokens.is(n + 1, Op::Colon)
    }

    fn jumps(&self, brace: usize) -> Jumps {
        let tokens = self.tokens;
        let mut out = vec![(brace, false, true)];
        let (mut starts, mut in_label, mut leaves, mut behind) = (true, false, false, false);
        for n in self.level(brace + 1, tokens.partner(brace).unwrap_or(tokens.len())) {
            if starts && self.is_label(n) {
                (in_label, leaves, behind) = (true, false, false);
            } else if starts && tokens.is_any_word(n, &LEAVE) {
                leaves = true;
            }
            behind |= leaves && tokens.is(n, Op::Semicolon);
            let ends_label = in_label && tokens.is(n, Op::Colon);
            in_label &= !ends_label;
            starts = ends_label || matches!(tokens.op(n), Some(Op::Semicolon | Op::OpenBrace));
            if out.last().is_some_and(|&(_, was_behind, started)| (was_behind, started) != (behind, starts)) {
                out.push((n, behind, starts));
            }
        }
        out
    }

    fn is_behind(&self, brace: usize, k: usize) -> bool {
        if matches!(self.tokens.block(brace), Some(Block::Init | Block::Enum)) {
            return false;
        }
        let Ok(mut known) = self.known.jumps.lock() else { return false };
        let jumps = known.entry(brace).or_insert_with(|| self.jumps(brace));
        let (_, behind, starts) = jumps[jumps.partition_point(|&(n, ..)| n < k).max(1) - 1];
        behind && !(starts && self.is_label(k))
    }

    fn in_brace(&self, brace: usize, method: Option<usize>, depth: u32) -> u64 {
        let tokens = self.tokens;
        let last = brace.wrapping_sub(1);
        let before_paren = |close: usize| {
            tokens.partner(close).filter(|_| tokens.is(close, Op::CloseParen)).map(|open| open.wrapping_sub(1))
        };
        if tokens.is_word(last, Symbol::REQUIRES)
            || before_paren(last).is_some_and(|word| tokens.is_word(word, Symbol::REQUIRES))
        {
            return UNEVALUATED;
        }
        let around = self.around(brace);
        match self.block(brace) {
            Some(Block::Control) if tokens.is(last, Op::FatArrow) => {
                let body = tokens.parent(brace).map(|up| up.wrapping_sub(1));
                let is_arm = body.and_then(before_paren).is_some_and(|word| tokens.is_word(word, Symbol::MATCH));
                if is_arm {
                    MATCH_ARM
                } else {
                    self.of_lambda(brace, last.wrapping_sub(1), around, depth)
                }
            }
            Some(Block::Control) if tokens.is_word(last, Symbol::DEFER) => IN_DEFER,
            Some(Block::Control) if self.is_consteval_arm(last) => CONSTEVAL_ARM,
            Some(Block::Lambda) => self.of_lambda(brace, last, around, depth),
            Some(Block::Function) => self.of_function(brace, around, depth),
            Some(Block::Type)
                if self.level(self.first_word(brace), brace).any(|n| tokens.is_word(n, Symbol::PROPERTY)) =>
            {
                0
            }
            Some(Block::Type) if self.is_code(around) => {
                if method.is_some() {
                    LOCAL_METHOD
                } else {
                    LOCAL_MEMBER
                }
            }
            Some(Block::Type) if around == Block::Type => NESTED,
            Some(Block::Type) if method.is_none() => CLASS_BODY,
            _ => 0,
        }
    }

    fn is_consteval_arm(&self, last: usize) -> bool {
        let tokens = self.tokens;
        let is_else = tokens.is_word(last, Symbol::ELSE);
        let word =
            if is_else { tokens.partner(last.wrapping_sub(1)).map(|open| open.wrapping_sub(1)) } else { Some(last) };
        word.is_some_and(|word| {
            tokens.is_word(word, Symbol::CONSTEVAL) && tokens.is(word.wrapping_sub(1), Op::Not) == is_else
        })
    }

    fn of_lambda(&self, brace: usize, last: usize, around: Block, depth: u32) -> u64 {
        let tokens = self.tokens;
        let first = tokens.head(brace);
        let (mut k, mut params) = (last, None);
        while k > first && k < tokens.len() {
            if tokens.is(k, Op::CloseBracket) {
                break;
            }
            if let Some(open) = tokens.partner(k).filter(|_| tokens.is(k, Op::CloseParen)) {
                let arrow = tokens.is(brace.wrapping_sub(1), Op::FatArrow);
                if arrow || matches!(tokens.op(open.wrapping_sub(1)), Some(Op::CloseBracket | Op::Greater)) {
                    params = Some(open);
                    k = open.wrapping_sub(1);
                    break;
                }
                k = open;
            }
            k = k.wrapping_sub(1);
        }
        let is_generic = params.is_some_and(|open| {
            tokens.is(open.wrapping_sub(1), Op::Greater)
                || tokens.partner(open).is_some_and(|close| (open..close).any(|n| tokens.is_word(n, Symbol::AUTO)))
        });
        let mut mask = if around == Block::Type { FIELD_LAMBDA } else { 0 };
        if !is_generic {
            return mask | LAMBDA;
        }
        let bracket = tokens.angle(k).filter(|_| tokens.is(k, Op::Greater)).map_or(k, |open| open.wrapping_sub(1));
        let end = tokens.partner(brace).unwrap_or(brace);
        let name = self.bound_name(bracket);
        let is_called = match name {
            Some(name) => self.calls(name).any(|n| !(name..=end).contains(&n) && self.is_live(n, depth)),
            None => {
                tokens.is(end + 1, Op::OpenParen)
                    || tokens
                        .parent(brace)
                        .is_some_and(|up| tokens.is_certain_call(up) && !self.is_declared(up.wrapping_sub(1)))
            }
        };
        mask |= if is_called || is_demanded(self.unit, tokens.at(brace)) {
            GENERIC_LAMBDA_USED
        } else {
            GENERIC_LAMBDA_UNUSED
        };
        mask
    }

    fn of_function(&self, brace: usize, around: Block, depth: u32) -> u64 {
        let tokens = self.tokens;
        let first = self.first_word(brace);
        if self.is_accessor(brace) {
            return if tokens.text(self.unit, first) == "set" { SETTER } else { GETTER };
        }
        let (name, builds) = self.function_name(brace);
        let params = name.map(|name| name + 1).and_then(|open| Some((open, tokens.partner(open)?)));
        let is_generic = params.is_some_and(|(open, close)| (open..close).any(|n| tokens.is_word(n, Symbol::AUTO)));
        if is_generic && !tokens.is_word(first, Symbol::TEMPLATE) {
            let own = (first, tokens.partner(brace).unwrap_or(brace));
            return if self.is_used(name, own, depth) { TEMPLATE_USED } else { TEMPLATE_UNUSED };
        }
        if around != Block::Type {
            let Some(owner) = self.owner(brace) else { return FREE };
            let head = Head { name: Some(owner), is_class: true, is_full: true, is_partial: false };
            return if self.is_made(owner, &head, false, depth) { FULL_METHOD_USED } else { FULL_METHOD_UNUSED };
        }
        if builds {
            let destroys = name.is_some_and(|name| tokens.is(name.wrapping_sub(1), Op::Tilde));
            return if destroys { DESTRUCTOR } else { CONSTRUCTOR };
        }
        if self.level(first, brace).any(|n| tokens.is_word(n, Symbol::STATIC)) {
            return STATIC_METHOD;
        }
        if self.is_method_called(brace, name) {
            METHOD
        } else {
            METHOD_UNUSED
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn places(text: &str) -> u64 {
        let unit = Unit::new(&text.replace('@', " "), "x.em").expect("readable");
        let places = Places::new(&unit);
        places.of(places.token(text.find('@').expect("a mark") + 1), DEPTH)
    }

    #[test]
    fn keys_leave_out_what_differs() {
        for (message, expected) in [
            ("`a` takes 2 argument(s), got 13", "_ takes # argument(s), got #"),
            ("undefined function 'f'; did you mean 'g'?", "undefined function _"),
            ("std.f() expects 1 argument(s)", "_() expects # argument(s)"),
            ("`a` is already declared in this block at x.em:1", "_ is already declared in this block at _"),
            ("redefinition of `a` (first declared at x.em:1)", "redefinition of _"),
            ("redefinition of a (first declared at x.em:1)", "redefinition of _"),
            ("undefined symbol 'a' (2 more uses in this file)", "undefined symbol _"),
        ] {
            assert_eq!(key(message), expected);
        }
    }

    #[test]
    fn a_combination_needs_its_own_answer() {
        let answers = Answers { accepted: LAMBDA, refused: vec![GETTER | LOCAL_METHOD, SETTER], parsed: 0 };
        for (places, expected) in [
            (FREE, true),
            (SETTER | FREE, true),
            (GETTER | FREE, false),
            (GETTER | LOCAL_METHOD | METHOD, true),
            (GETTER | LOCAL_METHOD | IN_DEFER, false),
            (SETTER | LOCAL_METHOD, false),
            (DEAD_ARM, false),
            (LAMBDA | FREE, false),
        ] {
            assert_eq!(answers.prove(places), expected, "{places:x}");
        }
        let parsed = Answers { accepted: LAMBDA, refused: Vec::new(), parsed: DEAD_ARM | GETTER | NESTED };
        assert!(parsed.prove(DEAD_ARM | FREE) && parsed.prove(DEAD_ARM | GETTER | NESTED));
        assert!(!parsed.prove(DEAD_ARM | LAMBDA) && !parsed.prove(DEAD_ARM | SETTER));
    }

    #[test]
    fn local_qualifiers_need_separate_accessor_evidence() {
        let finding = Finding::new("class", "x.em", 1, "`f` is `static` and cannot be `const`").with_offsets(vec![0]);
        let key = key(&finding.message);
        let answers = &proven()[key.as_str()];
        assert!(answers.proves_local_member(LOCAL_MEMBER | FREE | FULL_FUNCTION, &finding, &key));
        for accessor in [GETTER, SETTER] {
            let places = LOCAL_MEMBER | ACCESSOR_TYPE | accessor | CLASS_BODY;
            assert!(!answers.proves_local_member(places, &finding, &key));
        }
    }

    #[test]
    fn minimum_bit_width_needs_its_own_answer() {
        let finding = Finding::new("class", "x.em", 1, "`b` needs at least 1 bit").with_offsets(vec![0]);
        let key = key(&finding.message);
        let answers = &proven()[key.as_str()];
        assert!(answers.prove(LOCAL_MEMBER | FREE));
        for arm in [DEAD_ARM, OPEN_ARM, FULL_FUNCTION, GENERIC_LAMBDA_UNUSED] {
            assert!(!answers.proves_local_member(LOCAL_MEMBER | FREE | arm, &finding, &key));
        }
        assert!(!answers.proves_local_member(LOCAL_MEMBER | CLASS_BODY | FIELD_LAMBDA | LAMBDA, &finding, &key));
    }

    fn checked_lines(text: &str, rule: &str) -> Vec<usize> {
        let unit = Unit::new(text, "x.em").unwrap();
        let findings = crate::model::TypeCheck::start(&unit).finish(&unit, &crate::base::State::default()).unwrap();
        findings.iter().filter(|f| f.rule == rule && is_proven(&unit, f)).map(|f| f.line).collect()
    }

    #[test]
    fn definition_lookup_needs_the_exact_returned_operand() {
        use crate::base::{LocalCheck::DefinitionLookup, State};
        let source = "template<class T> int64 width(T t) { sizeof(1 + other(2)); return sizeof(!empty_row(3)); }
                      int64 main() { return width(1); }";
        let unit = Unit::new(source, "x.em").unwrap();
        let found = crate::model::TypeCheck::start(&unit).finish(&unit, &State::default()).unwrap();
        let finding = found.iter().find(|f| matches!(f.local, Some(DefinitionLookup { .. }))).unwrap();
        let Some(DefinitionLookup { body, site, at }) = finding.local else { unreachable!() };
        assert_eq!(at as usize, source.find("empty_row").unwrap());
        assert!(is_proven(&unit, finding));
        let check = |body, site, at| Some(DefinitionLookup { body, site, at });
        for local in [
            None,
            check(body + 1, site, at),
            check(body, source.find("sizeof").unwrap() as u32, at),
            check(body, site, at + 1),
        ] {
            assert!(!is_proven(&unit, &Finding { local, ..finding.clone() }));
        }
        let message = "`other` is not declared".to_string();
        assert!(!is_proven(&unit, &Finding { message, ..finding.clone() }));
        assert!(!is_proven(&unit, &Finding { rule: "operand", ..finding.clone() }));
        assert!(!is_proven(&unit, &Finding { in_instance: true, ..finding.clone() }));
        let scopes = Places::new(&unit);
        let mask = scopes.of(scopes.token(at as usize), DEPTH);
        let mut answers = Answers { accepted: UNREAD_OPERAND, refused: vec![TEMPLATE_UNUSED], parsed: 0 };
        assert!(!answers.proves_definition(&scopes, finding, mask, &key(&finding.message)));
        answers.accepted = 0;
        assert!(!answers.proves_definition(&scopes, finding, mask | BEHIND_RETURN, &key(&finding.message)));
    }

    #[test]
    fn definition_lookup_needs_a_call_before_return() {
        let check = |first: &str, second: &str| {
            let source = format!(
                "template<class T> int64 width(T t) {{ return sizeof(1 + load_row(3)); }}
                 void inspect() {{ {first} }} int64 main() {{ {second} return 0; }}"
            );
            checked_lines(&source, "undeclared")
        };
        assert!(check("", "return 0; width(7);").is_empty());
        assert_eq!(check("return; width(7);", "width(7);"), [1]);
        assert_eq!(check("width(7);", "return 0; width(7);"), [1]);
        assert_eq!(check("", "return width(7);"), [1]);
        assert!(check("return; width(7);", "auto width = [](int32 n) { return n; }; width(7);").is_empty());
    }

    #[test]
    fn definition_lookup_requires_selection_and_independence() {
        let head = "template<class T> int64 width(T t) { return sizeof(1 + load_row(3)); }";
        let check = |prefix: &str, body: &str, use_it: &str| {
            let source = format!("{prefix} {body} int64 main() {{ {use_it} return 0; }}");
            checked_lines(&source, "undeclared")
        };
        assert_eq!(check("", head, "width(7);"), [1]);
        assert!(check("", head, "").is_empty());
        assert!(check("", head, "if constexpr (false) { width(7); }").is_empty());
        assert!(check("", head, "int64 n = sizeof(width(7));").is_empty());
        assert!(check("int64 width(int32 n) { return n; }", head, "width(7);").is_empty());
        assert!(check("namespace data { int32 load_row(int32 n) { return n; } }", head, "width(7);").is_empty());
        assert!(check("", &head.replace("load_row(3)", "load_row(t)"), "width(7);").is_empty());
    }

    #[test]
    fn local_body_boundaries() {
        let check = |body: &str| checked_lines(&format!("int64 main() {{ {body} return 0; }}"), "constant");
        let overflow = "constexpr uint8 width = 300.0;";
        let member = |body: &str| format!("struct Node {{ void test() {{ {body} }} }};");
        let inside = member(&format!("if constexpr (false) {{ {overflow} }}"));
        let outer = |body: &str| format!("if constexpr (false) {{ {body} }}");
        assert!(check(&inside).is_empty());
        assert!(check(&outer(&inside)).is_empty());
        assert_eq!(check(&outer(&member(overflow))), [1]);
        let closure = |body: &str| format!("auto f = [](auto arg, auto tag) {{ {body} }};");
        assert!(check(&closure(&member(&format!("auto x = tag; {overflow}")))).is_empty());
        assert!(check(&closure(&format!("using Item = decltype(arg); {}", member(&format!("Item x; {overflow}")))))
            .is_empty());
        assert!(check(&closure(&member(overflow)).replace("[]", "[=]")).is_empty());
        assert_eq!(check(&closure(&member(overflow))), [1]);
        let adjacent = format!("{}\n{}", inside.replace("Node", "Hidden"), member(overflow));
        assert_eq!(check(&outer(&adjacent)), [2]);
    }

    #[test]
    fn local_constructor_parameters_are_not_initializers() {
        let check = |member: &str, rule| {
            let text = format!("void run() {{ return; struct L {{ {member} }}; }} int64 main() {{ return 0; }}");
            checked_lines(&text, rule)
        };
        assert!(check("L(int64 a = 1, int64 b) {}", "declaration").is_empty());
        assert!(check("L(int64 a, int64 b = a) {}", "declaration").is_empty());
        assert!(check("L(void x) {}", "declaration").is_empty());
        assert_eq!(check("L() : missing(1) {}", "class"), [1]);
    }

    #[test]
    fn invoked_default_needs_a_construction() {
        let check = |init: &str, rest: &str| {
            let text = format!("int64 main() {{ struct Row {{ int64 n = {init}; }}; {rest} return 0; }}");
            checked_lines(&text, "constant")
        };
        let call = "[]() -> int64 { constexpr uint8 width = 300.0; return 1; }()";
        for rest in [
            "",
            "Row* p;",
            "Row r{9};",
            "return 1; Row r;",
            "if constexpr (false) { Row r; }",
            "if constexpr (sizeof(int64) > 4) { Row r; }",
            "{ Row r; }",
        ] {
            assert!(check(call, rest).is_empty(), "{rest}");
        }
        assert!(check(&call.replace("[]", "[&]"), "Row r;").is_empty());
        assert!(check(&format!("{call}; Row() : n(3) {{}}"), "Row r;").is_empty());
        assert_eq!(check(call, "Row r;"), [1]);
        assert_eq!(check(call, "Row r{};"), [1]);
        let adjacent = format!("\n{{ struct Entry {{ int64 n = {call}; }}; Entry e; }}");
        assert_eq!(check(call, &adjacent), [2]);
    }

    #[test]
    fn field_choice_requires_the_invoked_default() {
        let functions = "bool flag = true; int32 narrow(int32 n) { return n; } int64 wide(int64 n) { return n; }";
        let check = |choice: &str, rest: &str| {
            let text = format!("{functions}\nint64 main() {{ struct Row {{ int64 n = []() -> int64 {{ auto f = flag ? {choice}; return 1; }}(); }}; {rest} return 0; }}");
            checked_lines(&text, "operand")
        };
        let named = "narrow : wide";
        for rest in ["", "Row* p;", "Row r{4};", "return 1; Row r;", "if constexpr (false) { Row r; }"] {
            assert!(check(named, rest).is_empty(), "{rest}");
        }
        for choice in [
            "wide : wide",
            "[](int32 n) { return; } : [](int32 n) { return; }",
            "[](auto n) { return; } : [](int64 n) { return; }",
            "[&]() { return; } : 0",
            "[](int32 n) { return n; } : [](int64 n) { return n; }",
            "[](int32 n) { } : [](int64 n) { }",
        ] {
            assert!(check(choice, "Row r;").is_empty(), "{choice}");
        }
        for choice in [named, "[](int32 n) { return; } : [](int64 n) { return; }", "[&]() { return; } : 1"] {
            assert_eq!(check(choice, "Row r;"), [2], "{choice}");
        }
    }

    #[test]
    fn field_choice_requires_the_exact_specialization() {
        let check = |rest: &str| {
            let text = format!("bool flag = true; template<class T> struct Box {{}};\ntemplate<> struct Box<int64> {{ int64 n = []() -> int64 {{ auto f = flag ? [](int32 n) {{ return; }} : [](int64 n) {{ return; }}; return 1; }}(); }};\nint64 main() {{ {rest} return 0; }}");
            checked_lines(&text, "operand")
        };
        for rest in ["", "Box<int64>* p;", "Box<int32> b;", "Box<int64> b{3};", "return 1; Box<int64> b;"] {
            assert!(check(rest).is_empty(), "{rest}");
        }
        assert_eq!(check("Box<int64> b;"), [2]);
    }

    #[test]
    fn local_declaration_needs_the_exact_specialization() {
        let check = |use_it: &str| {
            let text = format!("template<class T> struct Box {{ }}; template<> struct Box<int64> {{ void run() {{ struct Item {{ int64 f() = default; }}; }} }}; int64 main() {{ {use_it} return 0; }}");
            checked_lines(&text, "class")
        };
        for other in [
            "",
            "Box<int64>* p;",
            "Box<int32> b;",
            "if constexpr(false) { Box<int64> b; }",
            "{ Box<int64> b; }",
            "return 1; Box<int64> b;",
        ] {
            assert!(check(other).is_empty(), "{other}");
        }
        assert_eq!(check("Box<int64> b;"), [1]);
    }

    #[test]
    fn class_formation_checks_the_attribute_at_the_reported_site() {
        let text =
            "int64 main() { if constexpr(false) { struct S { [[fast]] int32 n; [[align(4)]] int32 k; }; } return 0; }";
        let unit = Unit::new(text, "x.em").unwrap();
        let mut findings = crate::model::TypeCheck::start(&unit).finish(&unit, &crate::base::State::default()).unwrap();
        let finding = findings.iter_mut().find(|f| f.rule == "declaration").unwrap();
        let scopes = Places::new(&unit);
        let mask = scopes.of_finding(finding, &mut (0..usize::MAX))[0];
        let key = key(&finding.message);
        let mut answers = Answers { accepted: DEAD_ARM, refused: proven()[key.as_str()].refused.clone(), parsed: 0 };
        assert!(!answers.proves_formation(&scopes, finding, mask, &key));
        answers.accepted = 0;
        assert!(is_proven(&unit, finding));
        assert!(answers.proves_formation(&scopes, finding, mask, &key));
        finding.offsets[0] = text.find("align").unwrap();
        assert!(!answers.proves_formation(&scopes, finding, mask, &key));
    }

    #[test]
    fn checked_place_cannot_cancel_a_veto_or_guess_a_site() {
        let text = "int64 main() { if constexpr (false) { struct Page { int32 count{1.5}; }; } return 0; }";
        let unit = Unit::new(text, "x.em").unwrap();
        let mut findings = crate::model::TypeCheck::start(&unit).finish(&unit, &crate::base::State::default()).unwrap();
        let finding = findings.iter_mut().find(|f| f.rule == "convert").unwrap();
        let scopes = Places::new(&unit);
        let mut arms = 0..usize::MAX;
        let mask = scopes.of_finding(finding, &mut arms)[0];
        let mut answers = Answers { accepted: DEAD_ARM, refused: vec![LOCAL_MEMBER], parsed: 0 };
        assert!(!answers.proves_checked(&scopes, finding, mask, &arms));
        answers.accepted = 0;
        assert!(answers.proves_checked(&scopes, finding, mask, &arms));
        let local = finding.local.take();
        assert!(!answers.proves_checked(&scopes, finding, mask, &arms));
        finding.local = local;
        finding.in_instance = true;
        assert!(!answers.proves_checked(&scopes, finding, mask, &arms));
        finding.in_instance = false;
        finding.offsets.push(0);
        assert!(!answers.proves_checked(&scopes, finding, mask, &arms));
        finding.offsets.clear();
        assert!(!answers.proves_checked(&scopes, finding, mask, &arms));
    }

    #[test]
    fn default_proof_needs_the_exact_read_and_call() {
        let head = "int32 count = 1;\ntemplate<class T> void send(T x, int32 a = count[0], int32 b = 2) { }\n";
        let program = |body: &str| format!("{head}int64 main() {{ {body} return 0; }}");
        for body in ["", "send(1, 2);", "if constexpr (false) { send(1); }", "bool b = noexcept(send(1));"] {
            assert!(checked_lines(&program(body), "operand").is_empty(), "{body}");
        }
        let text = program("send(1, 2); send(1);");
        assert_eq!(checked_lines(&text, "operand"), [2]);
        let unit = Unit::new(&text, "x.em").unwrap();
        let mut findings = crate::model::TypeCheck::start(&unit).finish(&unit, &crate::base::State::default()).unwrap();
        let finding = findings.iter_mut().find(|f| f.rule == "operand").unwrap();
        let scopes = Places::new(&unit);
        let mask = FUNCTION_HEAD | DEFAULT_USED;
        let known = &proven()[key(&finding.message).as_str()];
        let mut answers = Answers { accepted: known.accepted, refused: known.refused.clone(), parsed: known.parsed };
        assert!(answers.proves_default(&scopes, finding, mask));
        for veto in [FUNCTION_HEAD, DEFAULT_USED, FREE] {
            answers.accepted = veto;
            assert!(!answers.proves_default(&scopes, finding, mask));
        }
        answers.accepted = 0;
        assert!(!answers.proves_default(&scopes, finding, mask | UNEVALUATED));
        finding.offsets.clear();
        assert!(!answers.proves_default(&scopes, finding, mask));
    }

    #[test]
    fn every_layer_counts() {
        const MADE: &str = " int64 main() { S<int64> s; s.f(); return 0; }";
        const PRIMARY: &str = "template<class T> struct S { };";
        for (text, expected) in [
            ("@int64 a = 1;", FILE),
            ("void f() { @a; }", FREE),
            ("struct S { @a b; };", CLASS_BODY),
            ("template<class T> void f(T a) { @a; }", TEMPLATE_UNUSED | FREE),
            ("template<class T> void f(T a) { @a; } void g() { f(1); }", TEMPLATE_USED | FREE),
            ("template<class T> void f(T a) { @a; } template<class T> void g(T a) { f(a); }", TEMPLATE_UNUSED | FREE),
            ("template<class T> struct S { void f() { @a; } };", CLASS_METHOD_UNUSED | METHOD_UNUSED),
            (&format!("template<class T> struct S {{ void f() {{ @a; }} }};{MADE}"), CLASS_METHOD_USED | METHOD),
            (
                &format!("template<class T> struct S {{ void g() {{ @a; }} }};{MADE}"),
                CLASS_METHOD_UNUSED | METHOD_UNUSED,
            ),
            (&format!("{PRIMARY} template<> struct S<int64> {{ @a b; }};"), FULL_UNUSED | CLASS_BODY),
            (&format!("{PRIMARY} template<> struct S<int64> {{ @a b; }};{MADE}"), FULL_USED | CLASS_BODY),
            (&format!("{PRIMARY} template<> struct S<int32> {{ @a b; }};{MADE}"), FULL_UNUSED | CLASS_BODY),
            (&format!("{PRIMARY} template<class T> struct S<T*> {{ @a b; }};"), PARTIAL_UNUSED | CLASS_BODY),
            ("void f() { auto g = [](auto a) { @a; }; }", GENERIC_LAMBDA_UNUSED | FREE),
            ("void f() { auto g = [](auto a) { @a; }; g(1); }", GENERIC_LAMBDA_USED | FREE),
            ("void take(auto f) { } void g() { take([](auto a) { @a; }); }", GENERIC_LAMBDA_UNUSED | FREE),
            ("void g() { std::for_each(b, e, [](auto a) { @a; }); }", GENERIC_LAMBDA_USED | FREE),
            ("void f() { if consteval { @a; } }", CONSTEVAL_ARM | FREE),
            ("void f() { if consteval { } else { @a; } }", FREE),
            ("void f() { if !consteval { @a; } }", FREE),
            ("void f() { if !consteval { } else { @a; } }", CONSTEVAL_ARM | FREE),
            (
                &format!("{PRIMARY} template<> struct S<int64> {{ S(); void f(); }}; S<int64>::S() : a{{1}} {{ }} void S<int64>::f() {{ @a; }}"),
                FULL_METHOD_UNUSED,
            ),
            (&format!("{PRIMARY} template<> struct S<int64> {{ S(); }}; S<int64>::S() : a{{1}}, b{{2}} {{ @a; }}"), FULL_METHOD_UNUSED),
            (
                &format!("{PRIMARY} template<> struct S<int64> {{ void f(); }}; void S<int64>::f() {{ @a; }}{MADE}"),
                FULL_METHOD_USED,
            ),
            (&format!("{PRIMARY} S<int64> g(S<int64> a) {{ @a; }}"), FREE),
            ("void f() { struct L { @a b; }; }", LOCAL_MEMBER | FREE),
            ("void f() { struct L { void g() { @a; } }; }", LOCAL_METHOD | METHOD_UNUSED | FREE),
            ("struct S { property int64 p { get { return @a; } } };", GETTER | CLASS_BODY),
            ("struct S { property int64 p { get { return 1; } set { @a; } } };", SETTER | CLASS_BODY),
            (
                "struct S { property int64 p { get { return 1; } set { struct L { @a b; }; } } };",
                ACCESSOR_TYPE | SETTER | LOCAL_MEMBER | CLASS_BODY,
            ),
            (
                "struct S { property int64 p { get { struct L { void f() { @a; } }; return 1; } } };",
                ACCESSOR_TYPE | GETTER | LOCAL_METHOD | METHOD_UNUSED | CLASS_BODY,
            ),
            ("struct S { property int64 p { get { enum E : @int32& { a }; } } };", ACCESSOR_TYPE | GETTER | CLASS_BODY),
            ("struct S { property int64 p { get const { @a; } } };", GETTER | CLASS_BODY),
            (
                "struct S { property int64 p { get { auto l = []() { @a; }; } } };",
                ACCESSOR_LAMBDA | GETTER | LAMBDA | CLASS_BODY,
            ),
            (
                "struct S { int64 a = []() { if constexpr (false) { @a; } return 1; }(); };",
                DEAD_ARM_IN_FIELD | FIELD_LAMBDA | LAMBDA | CLASS_BODY,
            ),
            (
                "template<class T> struct S { int64 a = []() { return @a; }(); };",
                FIELD_LAMBDA_UNUSED | CLASS_UNUSED | FIELD_LAMBDA | LAMBDA | CLASS_BODY,
            ),
            ("void f() { namespace a = @b; }", NAMESPACE_NAME_IN_CODE | FREE),
            ("void f() { using namespace @b; }", USING_NAMESPACE_IN_CODE | FREE),
            ("void f() { using @b::c; }", USING_NAME_IN_CODE | FREE),
            ("void f() { using c = @b; }", FREE),
            ("@template<class T> struct S { };", CLASS_HEAD),
            ("@template<class T> void f(T a) { }", FUNCTION_HEAD),
            ("struct S { @template<class T> void f(T a) { } };", FUNCTION_HEAD | CLASS_BODY),
            ("void f() { @template<class T> struct S { }; }", FREE),
            ("void f() { template<class @T> struct S { }; }", CLASS_HEAD | FREE),
            ("void f() { if constexpr (false) { @template<> void g<int32>() { } } }", DEAD_ARM | FREE),
            (
                "template<class T> void f() { if constexpr (false) { @template<class U> struct S { }; } }",
                DEAD_ARM_IN_TEMPLATE | TEMPLATE_UNUSED | FREE,
            ),
            ("template<class T = int32, class @U> struct S { };", CLASS_HEAD),
            ("template<class T, class U = T> struct S { @a b; }; S<int32> s;", CLASS_USED | CLASS_BODY),
            (&format!("{PRIMARY} template<> struct S<int64> {{ @a b; }}; S<int64>* s;"), FULL_UNUSED | CLASS_BODY),
            (&format!("{PRIMARY} template<> struct S<int64> {{ @a b; }}; S<int64> s;"), FULL_USED | CLASS_BODY),
            (
                &format!("{PRIMARY} template<> struct S<int64> {{ void f() {{ @a; }} }}; S<int64>* s;"),
                FULL_METHOD_USED | METHOD_UNUSED,
            ),
            (
                &format!("{PRIMARY} template<> struct S<int64> {{ void f() {{ @a; }} }}; struct D {{ S<int64>* s; }};"),
                FULL_METHOD_UNUSED | METHOD_UNUSED,
            ),
            ("namespace a = @b;", FILE),
            ("void f() { [[@align]] struct L { int64 a; }; }", FREE),
            ("struct S { int64 a = []() { return @a; }(); };", FIELD_LAMBDA | LAMBDA | CLASS_BODY),
            ("void f(int64 a = @b) { }", DEFAULT_UNUSED),
            ("void f(int64 a = @b) { } void g() { f(); }", DEFAULT_USED),
            ("void f(int64 a = @b) { } void g() { f(1); }", DEFAULT_UNUSED),
            ("void f() { sizeof(@a); }", UNEVALUATED | FREE),
            ("void f() { sizeof(@a(1)); }", UNEVALUATED | FREE),
            ("void f() { sizeof(-@a(1).b); }", UNEVALUATED | FREE),
            ("void f() { sizeof(n::@a<b>*); }", UNEVALUATED | FREE),
            ("void f() { sizeof(std::vector<@a>); }", UNEVALUATED | FREE),
            ("void f() { sizeof(1 + new @a()); }", UNEVALUATED | FREE),
            ("void f() { sizeof(b(@a)); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof(1 + @a(1)); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof(@a(1) < 2); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof(@a * b); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof([]() { @a; }); }", UNREAD_OPERAND | LAMBDA | FREE),
            ("void f() { sizeof b(@a); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof b.@a(); }", UNREAD_OPERAND | FREE),
            ("void f() { sizeof(b) * @a(); }", FREE),
            ("void f() { sizeof b + @a(); }", FREE),
            ("void f() { decltype(-@a(1)) b; }", UNREAD_OPERAND | FREE),
            ("void f() { noexcept(1 + @a(1)); }", UNEVALUATED | FREE),
            ("void f() { noexcept(b(@a(1))); }", UNREAD_OPERAND | FREE),
            ("void f() { noexcept(@a(1).b()); }", UNREAD_OPERAND | FREE),
            ("void f() { noexcept(b.@a()); }", UNREAD_OPERAND | FREE),
            ("void f() { noexcept(b::@a()); }", UNREAD_OPERAND | FREE),
            ("void f() { noexcept(@sin()); }", UNREAD_OPERAND | FREE),
            ("void f() { int64 b[sizeof(new @a())]; }", UNREAD_OPERAND | FREE),
            ("void f() { if constexpr (false) { @a; } }", DEAD_ARM | FREE),
            ("void f() { return; @a; }", BEHIND_RETURN | FREE),
            ("void f() { return; g([]() { @a; }); }", BEHIND_RETURN | LAMBDA | FREE),
            ("void f() { if (a) { return; } @a; }", FREE),
            ("void f() { switch (b) { case 1: break; case 2: @a; break; } }", FREE),
            ("void f() { switch (b) { case 1: break; default: { @a; } } }", FREE),
            ("void f() { switch (b) { case 1: break; @a; case 2: break; } }", BEHIND_RETURN | FREE),
            ("void f() { switch (b) { case 1: break; case @a: break; } }", FREE),
            ("void f() { goto end; end: @a; }", FREE),
            ("template<class T> struct S<@a> { };", PARTIAL_HEAD),
            ("template<> struct S<@a> { };", FULL_HEAD),
            ("template<class T> struct S : @a { };", CLASS_HEAD),
            ("template<class T> @a f() { }", FUNCTION_HEAD),
            ("template<class T> T @read(T value) { return value; }", FUNCTION_HEAD),
            ("template<class T> using @Row = T;", FILE),
            ("template<typename T> using @Items = std::vector<T>;", FILE),
            ("template<class @T> using Row = T;", FUNCTION_HEAD),
            ("template<class T> using Row = @T;", TEMPLATE_UNUSED),
            ("template<> using @Row = int32;", FULL_HEAD),
            ("namespace data { template<class T> using @Row = T; }", FUNCTION_HEAD),
            ("void f() { template<class T> using @Row = T; }", FUNCTION_HEAD | FREE),
            ("template<class T> void f(T b) requires (@a) { }", FUNCTION_HEAD | UNEVALUATED),
            ("template<class T> constexpr bool v = @a;", TEMPLATE_UNUSED),
            ("int64 b[4]; void f() { b[@a] = 1; }", ASSIGNED_INDEX | FREE),
            ("int64 b[4]; void f() { b[0] = @a; }", FREE),
            ("int64 b[4]; void f() { int64 c = b[@a]; }", FREE),
            ("void f() { int64 b[4]; b[@a] = 1; }", FREE),
            ("struct S { int64 T::f(int64 a) { @a; } };", WRITTEN_INSIDE | METHOD_UNUSED),
            ("struct S { operator n::T() { @a; } };", METHOD_UNUSED),
            ("void f() { defer { @a; } }", IN_DEFER | FREE),
            ("void f() { match (1) { 1 => { @a; } }; }", MATCH_ARM | FREE),
        ] {
            assert_eq!(places(text), expected, "{text}");
        }
    }
}

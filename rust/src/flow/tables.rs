use memchr::memchr_iter;

use super::args::{arity_of, Arity};
use super::offsets::{first_word, name_before, paren_end, skip_space_back};
use crate::base::{
    byte_at, char_before, closing_paren, is_space, is_word_char, trim_space_start, HashMap, HashSet, OrderedMap, State,
    Text, TextIndex, Unit, BODY_TAIL, EXPRESSION_WORDS, FUNCTION_MODIFIERS, FUNC_DEF, IDENT, KEYWORDS, MEMBER_FN,
    NOT_A_STATEMENT_HEAD, TEMPLATE_HEAD, TUPLE_DECL, TYPE_BODY,
};
use crate::decl::param_types;

pub fn head_params(head: &str) -> Option<(&str, &str)> {
    let rest = TEMPLATE_HEAD.match_(head).map_or(head, |m| trim_space_start(&head[m.end()..]));
    let (end, name) = match TUPLE_DECL.match_(rest) {
        Some(m) => (m.end(), m.get(1)?),
        None => FUNC_DEF.match_(rest).and_then(|m| Some((m.end(), m.get(2)?)))?,
    };
    if KEYWORDS.contains(name) {
        return None;
    }
    let args = &rest[end..];
    Some((name, &args[..paren_end(args, 0)]))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Body {
    pub ret: String,
    pub name: String,
    pub head: usize,
    pub start: usize,
    pub end: usize,
}

pub(super) struct BracePairs(pub HashMap<usize, usize>);

impl TextIndex for BracePairs {
    const BRACKETS_ONLY: bool = true;

    fn build(text: &Text) -> Self {
        let (mut pairs, mut stack) = (HashMap::default(), Vec::new());
        for at in memchr::memchr2_iter(b'{', b'}', text.as_bytes()) {
            if text.as_bytes()[at] == b'{' {
                stack.push(at);
            } else if let Some(open) = stack.pop() {
                pairs.insert(open, at);
            }
        }
        BracePairs(pairs)
    }
}

pub(crate) fn call_heads(text: &str, space: fn(char) -> bool) -> impl Iterator<Item = (usize, usize, usize)> + '_ {
    memchr_iter(b'(', text.as_bytes()).filter_map(move |paren| {
        let end = text[..paren].trim_end_matches(space).len();
        name_before(text, end).map(|start| (start, end, paren))
    })
}

fn scan_bodies(unit: &Unit) -> Vec<Body> {
    let text: &str = &unit.text;
    let braces = &unit.text.index::<BracePairs>().0;
    let mut out = Vec::new();
    for (head, name_end, paren) in call_heads(text, is_space) {
        let name = &text[head..name_end];
        if KEYWORDS.contains(name) {
            continue;
        }
        let close = closing_paren(&unit.text, paren);
        let start = BODY_TAIL.match_at(text, close + 1).map_or(text.len(), |m| m.end());
        if byte_at(text, start) != b'{' {
            continue;
        }
        let Some(&end) = braces.get(&start) else {
            continue;
        };
        let before = &text[..skip_space_back(text, head)];
        let before = without_condition(before).unwrap_or(before);
        let line = unit.starts[unit.line_of(head)].min(unit.starts[unit.line_of(before.len())]);
        let ret = return_token(&text[line..before.len().max(line)]).to_string();
        if name == "match" && (ret.is_empty() || !is_type_ending(&ret)) {
            continue;
        }
        out.push(Body { ret, name: name.to_string(), head, start, end });
    }
    out
}

fn is_type_ending(token: &str) -> bool {
    let word = token.trim_end_matches(['>', '*', '&']);
    !EXPRESSION_WORDS.contains(token) && word.ends_with(is_word_char)
}

fn without_condition(before: &str) -> Option<&str> {
    let mut depth = 0;
    let open = before.strip_suffix(')').and_then(|_| {
        before.bytes().enumerate().rev().find(|&(_, b)| {
            depth += i32::from(b == b')') - i32::from(b == b'(');
            depth == 0
        })
    });
    let head = before[..open?.0].trim_end().strip_suffix("explicit")?;
    (!head.ends_with(is_word_char)).then_some(head)
}

pub(super) fn return_token(before: &str) -> &str {
    let mut before = before;
    loop {
        before = &before[..skip_space_back(before, before.len())];
        let mut start = before.len();
        while let Some(c) = char_before(before, start).filter(|&c| !is_space(c)) {
            start -= c.len_utf8();
        }
        let word = &before[start..];
        if word.is_empty() || !FUNCTION_MODIFIERS.contains(word) {
            return word;
        }
        before = &before[..start];
    }
}

#[derive(Default)]
pub struct Tables {
    pub arity: HashMap<String, Vec<Arity>>,
    pub sigs: HashMap<String, Vec<Vec<String>>>,
    pub methods: HashSet<String>,
    pub members: OrderedMap<String, HashSet<String>>,
    pub bodies: Vec<Body>,
    nest: Vec<Nested>,
}

struct Nested {
    start: usize,
    end: usize,
    parent: Option<usize>,
    nearest: usize,
    first: usize,
    last: usize,
}

fn nest_bodies(bodies: &[Body]) -> Vec<Nested> {
    let mut order: Vec<usize> = (0..bodies.len()).collect();
    order.sort_by_key(|&k| bodies[k].start);
    let mut out: Vec<Nested> = Vec::new();
    for k in order {
        let Body { start, end, .. } = bodies[k];
        if let Some(same) = out.last_mut().filter(|one| one.start == start) {
            same.last = same.last.max(k);
            continue;
        }
        let mut parent = out.len().checked_sub(1);
        while let Some(up) = parent.filter(|&up| out[up].end < start) {
            parent = out[up].parent;
        }
        let first = parent.map_or(k, |up| out[up].first.min(k));
        let last = parent.map_or(k, |up| out[up].last.max(k));
        out.push(Nested { start, end, parent, nearest: k, first, last });
    }
    out
}

impl Tables {
    fn nested(&self, at: usize) -> Option<&Nested> {
        let mut k = self.nest.partition_point(|one| one.start < at).checked_sub(1);
        while let Some(one) = k.map(|k| &self.nest[k]) {
            if at < one.end {
                return Some(one);
            }
            k = one.parent;
        }
        None
    }

    pub fn body_around(&self, at: usize) -> Option<&Body> {
        self.nested(at).map(|one| &self.bodies[one.nearest])
    }

    pub fn first_body_around(&self, at: usize) -> Option<&Body> {
        self.nested(at).map(|one| &self.bodies[one.first])
    }

    pub fn last_body_around(&self, at: usize) -> Option<&Body> {
        self.nested(at).map(|one| &self.bodies[one.last])
    }
}

pub fn tables<'s>(unit: &Unit, state: &'s State) -> &'s Tables {
    state.cached(|| build_tables(unit))
}

fn build_tables(unit: &Unit) -> Tables {
    let bodies = scan_bodies(unit);
    let mut out = Tables { nest: nest_bodies(&bodies), bodies, ..Tables::default() };
    for (_, statement) in unit.statements() {
        let head = trim_space_start(statement);
        if head.starts_with('#') {
            continue;
        }
        if let Some(m) = TYPE_BODY.match_(head) {
            let body = &head[m.end()..];
            let members = out.members.or_default(m[1].to_string());
            for word in IDENT.find_iter(body) {
                if !members.contains(word.as_str()) {
                    members.insert(word.as_str().to_string());
                }
            }
            for line in body.split('\n').filter(|line| line.contains('(')) {
                let Some(method) = MEMBER_FN.match_(line) else {
                    continue;
                };
                if !NOT_A_STATEMENT_HEAD.contains(first_word(trim_space_start(line))) {
                    out.methods.insert(method[1].to_string());
                }
            }
            continue;
        }
        let Some((name, params)) = head_params(head) else {
            continue;
        };
        let (arity, types) = (arity_of(params), param_types(params));
        if first_word(head) != "delegate" {
            let known = out.arity.entry(name.to_string()).or_default();
            if !known.contains(&arity) {
                known.push(arity);
            }
        }
        out.sigs.entry(name.to_string()).or_default().push(types);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heads() {
        assert_eq!(head_params("template <typename T> int32 f(T a, g(b)) {"), Some(("f", "T a, g(b)")));
        assert_eq!(head_params("(int32, bool) f(int32 a);"), Some(("f", "int32 a")));
        assert_eq!(head_params("return if (a)"), None);
        assert_eq!(head_params("int32 a = 1"), None);
    }

    #[test]
    fn return_tokens() {
        assert_eq!(return_token("  static S* "), "S*");
        assert_eq!(return_token("void *"), "*");
        assert_eq!(return_token("int32 inline constexpr "), "int32");
        assert_eq!(return_token("  "), "");
        assert_eq!(return_token("inline "), "");
        assert_eq!(without_condition("inline explicit(sizeof(A) > 4)"), Some("inline "));
        assert_eq!(without_condition("(int32, bool)"), None);
    }

    #[test]
    fn call_heads_start_like_the_pattern() {
        let found = |text| call_heads(text, is_space).collect::<Vec<_>>();
        assert_eq!(found("éab \r(1) 12(3) 1c(d(("), [(2, 4, 6), (17, 18, 18), (19, 20, 20)]);
    }
}

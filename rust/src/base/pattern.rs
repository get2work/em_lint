use std::borrow::Cow;
use std::cell::Cell;
use std::ops::{BitOr, Index};
use std::sync::{Arc, OnceLock};

use super::maps::HashMap;
use super::text::{char_at, char_before};
use super::unicode::{is_decimal, is_space, is_word_char};

#[macro_export]
macro_rules! patterns {
    ($($(#[$meta:meta])* $vis:vis $name:ident $(: $($flag:ident)|+)? = [$($part:expr),+ $(,)?];)+) => {
        $($(#[$meta])* $vis static $name: $crate::base::Pattern = $crate::base::Pattern::new(
            &[$($part),+], $crate::base::Flags::NONE$($(.and($crate::base::Flags::$flag))+)?);)+
        #[allow(dead_code)]
        pub static PATTERNS: &[(&str, &$crate::base::Pattern)] = &[$((stringify!($name), &$name)),+];
    };
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Flags(u8);

impl Flags {
    pub const NONE: Flags = Flags(0);
    pub const M: Flags = Flags(1);
    pub const S: Flags = Flags(2);
    pub const A: Flags = Flags(4);

    pub const fn and(self, other: Flags) -> Flags {
        Flags(self.0 | other.0)
    }

    pub const fn has(self, other: Flags) -> bool {
        self.0 & other.0 != 0
    }
}

impl BitOr for Flags {
    type Output = Flags;

    fn bitor(self, other: Flags) -> Flags {
        self.and(other)
    }
}

pub struct Pattern {
    parts: Cow<'static, [&'static str]>,
    owned: String,
    flags: Flags,
    program: OnceLock<Program>,
}

#[derive(Clone)]
pub struct Match<'t> {
    text: &'t str,
    groups: [(u32, u32); GROUPS],
    names: Option<Arc<[(String, usize)]>>,
}

const GROUPS: usize = 8;
const UNSET: u32 = u32::MAX;

impl<'t> Match<'t> {
    pub fn start(&self) -> usize {
        self.groups[0].0 as usize
    }

    pub fn end(&self) -> usize {
        self.groups[0].1 as usize
    }

    pub fn range(&self) -> (usize, usize) {
        (self.start(), self.end())
    }

    pub fn as_str(&self) -> &'t str {
        &self.text[self.start()..self.end()]
    }

    pub fn byte(&self) -> u8 {
        self.as_str().bytes().next().unwrap_or(0)
    }

    pub fn text(&self) -> &'t str {
        self.text
    }

    pub fn span(&self, group: usize) -> Option<(usize, usize)> {
        let &(start, end) = self.groups.get(group)?;
        (start != UNSET && end != UNSET).then_some((start as usize, end as usize))
    }

    pub fn get(&self, group: usize) -> Option<&'t str> {
        self.span(group).map(|(start, end)| &self.text[start..end])
    }

    pub fn name_span(&self, name: &str) -> Option<(usize, usize)> {
        let (_, group) = self.names.as_ref()?.iter().find(|(known, _)| known == name)?;
        self.span(*group)
    }

    pub fn name(&self, name: &str) -> Option<&'t str> {
        self.name_span(name).map(|(start, end)| &self.text[start..end])
    }
}

impl Index<usize> for Match<'_> {
    type Output = str;

    fn index(&self, group: usize) -> &str {
        self.get(group).unwrap_or("")
    }
}

impl Index<&str> for Match<'_> {
    type Output = str;

    fn index(&self, name: &str) -> &str {
        self.name(name).unwrap_or("")
    }
}

pub fn escape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        if c.is_ascii() && !c.is_ascii_alphanumeric() && c != '_' {
            out.push('\\');
        }
        out.push(c);
    }
    out
}

impl Pattern {
    pub const fn new(parts: &'static [&'static str], flags: Flags) -> Pattern {
        Pattern { parts: Cow::Borrowed(parts), owned: String::new(), flags, program: OnceLock::new() }
    }

    pub fn dynamic(source: String, flags: Flags) -> Pattern {
        Pattern { parts: Cow::Borrowed(&[]), owned: source, flags, program: OnceLock::new() }
    }

    pub fn source(&self) -> String {
        self.parts.concat() + &self.owned
    }

    pub fn flags(&self) -> Flags {
        self.flags
    }

    fn program(&self) -> &Program {
        self.program.get_or_init(|| Program::new(&self.source(), self.flags))
    }

    pub fn match_<'t>(&self, text: &'t str) -> Option<Match<'t>> {
        self.match_at(text, 0)
    }

    pub fn match_at<'t>(&self, text: &'t str, pos: usize) -> Option<Match<'t>> {
        self.program().run(text, pos, Goal::Start)
    }

    pub fn match_in<'t>(&self, text: &'t str, pos: usize, end: usize) -> Option<Match<'t>> {
        self.match_at(&text[..end.min(text.len())], pos)
    }

    pub fn search<'t>(&self, text: &'t str) -> Option<Match<'t>> {
        self.search_at(text, 0)
    }

    pub fn search_at<'t>(&self, text: &'t str, pos: usize) -> Option<Match<'t>> {
        self.program().search(text, pos, false)
    }

    pub fn search_in<'t>(&self, text: &'t str, pos: usize, end: usize) -> Option<Match<'t>> {
        self.search_at(&text[..end.min(text.len())], pos)
    }

    pub fn is_match(&self, text: &str) -> bool {
        self.search(text).is_some()
    }

    pub fn fullmatch<'t>(&self, text: &'t str) -> Option<Match<'t>> {
        self.program().run(text, 0, Goal::Whole)
    }

    pub fn fullmatch_in<'t>(&self, text: &'t str, pos: usize, end: usize) -> Option<Match<'t>> {
        self.program().run(&text[..end.min(text.len())], pos, Goal::Whole)
    }

    pub fn find_iter<'p, 't>(&'p self, text: &'t str) -> Matches<'p, 't> {
        self.find_iter_at(text, 0)
    }

    pub fn find_iter_at<'p, 't>(&'p self, text: &'t str, pos: usize) -> Matches<'p, 't> {
        Matches { program: self.program(), text, at: pos, advance: false }
    }

    pub fn find_iter_in<'p, 't>(&'p self, text: &'t str, pos: usize, end: usize) -> Matches<'p, 't> {
        self.find_iter_at(&text[..end.min(text.len())], pos)
    }

    pub fn sub<'t>(&self, text: &'t str, mut replace: impl FnMut(&Match<'t>, &mut String)) -> Cow<'t, str> {
        let (mut out, mut last) = (String::new(), 0);
        let mut found = false;
        for m in self.find_iter(text) {
            found = true;
            out.push_str(&text[last..m.start()]);
            replace(&m, &mut out);
            last = m.end();
        }
        if !found {
            return Cow::Borrowed(text);
        }
        out.push_str(&text[last..]);
        Cow::Owned(out)
    }

    pub fn split<'t>(&self, text: &'t str) -> Vec<&'t str> {
        let (mut out, mut last) = (Vec::new(), 0);
        for m in self.find_iter(text) {
            out.push(&text[last..m.start()]);
            last = m.end();
        }
        out.push(&text[last..]);
        out
    }
}

pub struct Matches<'p, 't> {
    program: &'p Program,
    text: &'t str,
    at: usize,
    advance: bool,
}

impl<'t> Iterator for Matches<'_, 't> {
    type Item = Match<'t>;

    fn next(&mut self) -> Option<Match<'t>> {
        if self.at > self.text.len() {
            return None;
        }
        let found = self.program.search(self.text, self.at, self.advance);
        match &found {
            Some(m) => {
                self.at = m.end();
                self.advance = m.start() == m.end();
            }
            None => self.at = self.text.len() + 1,
        }
        found
    }
}

#[derive(Clone, Debug)]
enum Node {
    Empty,
    Char(char),
    Set(Class),
    Cat(Vec<Node>),
    Alt(Vec<Node>),
    Repeat { node: Box<Node>, min: u32, max: u32, lazy: bool },
    Group(usize, Box<Node>),
    At(Place),
    Look { node: Box<Node>, ahead: bool, negative: bool },
    Back(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Place {
    TextStart,
    LineStart,
    TextEndOrBreak,
    LineEnd,
    TextEnd,
    Boundary,
    NotBoundary,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Range(char, char),
    Word(bool),
    Digit(bool),
    Space(bool),
}

#[derive(Clone, Debug)]
struct Class {
    ascii: [bool; 128],
    items: Vec<Kind>,
    negated: bool,
    only_ascii: bool,
}

impl Class {
    fn new(items: Vec<Kind>, negated: bool, only_ascii: bool) -> Class {
        let mut class = Class { ascii: [false; 128], items, negated, only_ascii };
        for (code, known) in class.ascii.iter_mut().enumerate() {
            let c = code as u8 as char;
            *known = class.items.iter().any(|item| item.holds(c, only_ascii)) != negated;
        }
        class
    }

    fn one(c: char) -> Class {
        Class::new(vec![Kind::Range(c, c)], false, false)
    }

    #[inline]
    fn has(&self, c: char) -> bool {
        match self.ascii.get(c as usize) {
            Some(&known) => known,
            None => self.items.iter().any(|item| item.holds(c, self.only_ascii)) != self.negated,
        }
    }

    fn has_above_ascii(&self) -> bool {
        self.negated
            || self.items.iter().any(|item| match *item {
                Kind::Range(_, last) => !last.is_ascii(),
                Kind::Word(yes) | Kind::Digit(yes) | Kind::Space(yes) => !(yes && self.only_ascii),
            })
    }
}

impl Kind {
    fn holds(self, c: char, only_ascii: bool) -> bool {
        let known = !only_ascii || c.is_ascii();
        match self {
            Kind::Range(first, last) => first <= c && c <= last,
            Kind::Word(yes) => (known && is_word_char(c)) == yes,
            Kind::Digit(yes) => (known && is_decimal(c)) == yes,
            Kind::Space(yes) => (known && is_space(c) && !(only_ascii && ('\u{1c}'..' ').contains(&c))) == yes,
        }
    }
}

struct Parser<'s> {
    source: &'s str,
    at: usize,
    flags: Flags,
    groups: usize,
    names: Vec<(String, usize)>,
}

impl Parser<'_> {
    fn fail(&self, what: &str) -> ! {
        panic!("pattern {:?} at {}: {what}", self.source, self.at)
    }

    fn peek(&self) -> Option<char> {
        self.source[self.at..].chars().next()
    }

    fn take(&mut self) -> char {
        let Some(c) = self.peek() else { self.fail("unexpected end") };
        self.at += c.len_utf8();
        c
    }

    fn eat(&mut self, text: &str) -> bool {
        let found = self.source[self.at..].starts_with(text);
        if found {
            self.at += text.len();
        }
        found
    }

    fn alternatives(&mut self) -> Node {
        let mut all = vec![self.sequence()];
        while self.eat("|") {
            all.push(self.sequence());
        }
        if all.len() == 1 {
            all.remove(0)
        } else {
            Node::Alt(all)
        }
    }

    fn sequence(&mut self) -> Node {
        let mut all = Vec::new();
        while self.peek().is_some_and(|c| c != '|' && c != ')') {
            let node = self.atom();
            let node = self.repeated(node);
            all.push(node);
        }
        match all.len() {
            0 => Node::Empty,
            1 => all.remove(0),
            _ => Node::Cat(all),
        }
    }

    fn repeated(&mut self, node: Node) -> Node {
        let before = self.at;
        let (min, max) = match self.peek() {
            Some('*') => (0, u32::MAX),
            Some('+') => (1, u32::MAX),
            Some('?') => (0, 1),
            Some('{') => match self.bounds() {
                Some(found) => found,
                None => {
                    self.at = before;
                    return node;
                }
            },
            _ => return node,
        };
        if self.at == before {
            self.at += 1;
        }
        let lazy = self.eat("?");
        if self.peek() == Some('+') {
            self.fail("possessive repeats are not supported");
        }
        Node::Repeat { node: Box::new(node), min, max, lazy }
    }

    fn bounds(&mut self) -> Option<(u32, u32)> {
        let (text, _) = self.source[self.at + 1..].split_once('}')?;
        let (low, high) = text.split_once(',').unwrap_or((text, text));
        if text.is_empty() || !low.bytes().chain(high.bytes()).all(|b| b.is_ascii_digit()) {
            return None;
        }
        self.at += text.len() + 2;
        Some((low.parse().unwrap_or(0), high.parse().unwrap_or(u32::MAX)))
    }

    fn atom(&mut self) -> Node {
        let multiline = self.flags.has(Flags::M);
        match self.take() {
            '(' => self.group(),
            '[' => self.class(),
            '.' if self.flags.has(Flags::S) => Node::Set(Class::new(Vec::new(), true, false)),
            '.' => Node::Set(Class::new(vec![Kind::Range('\n', '\n')], true, false)),
            '^' => Node::At(if multiline { Place::LineStart } else { Place::TextStart }),
            '$' => Node::At(if multiline { Place::LineEnd } else { Place::TextEndOrBreak }),
            '\\' => self.escaped(),
            '*' | '+' | '?' => self.fail("nothing to repeat"),
            c => Node::Char(c),
        }
    }

    fn escaped(&mut self) -> Node {
        if let Some(kind) = self.kind() {
            return Node::Set(Class::new(vec![kind], false, self.flags.has(Flags::A)));
        }
        match self.take() {
            'b' => Node::At(Place::Boundary),
            'B' => Node::At(Place::NotBoundary),
            'A' => Node::At(Place::TextStart),
            'Z' | 'z' => Node::At(Place::TextEnd),
            c @ '1'..='9' => Node::Back(c as usize - '0' as usize),
            c => Node::Char(self.control(c)),
        }
    }

    fn kind(&mut self) -> Option<Kind> {
        let kind = match self.peek()? {
            'w' => Kind::Word(true),
            'W' => Kind::Word(false),
            'd' => Kind::Digit(true),
            'D' => Kind::Digit(false),
            's' => Kind::Space(true),
            'S' => Kind::Space(false),
            _ => return None,
        };
        self.at += 1;
        Some(kind)
    }

    fn control(&mut self, c: char) -> char {
        match c {
            'n' => '\n',
            't' => '\t',
            'r' => '\r',
            'f' => '\u{c}',
            'v' => '\u{b}',
            'a' => '\u{7}',
            '0' => '\0',
            'x' => {
                let code = u8::from_str_radix(self.source.get(self.at..self.at + 2).unwrap_or(""), 16);
                let Ok(code) = code else { self.fail("bad \\x escape") };
                self.at += 2;
                code as char
            }
            c if c.is_ascii_alphanumeric() => self.fail("unknown escape"),
            c => c,
        }
    }

    fn class(&mut self) -> Node {
        let negated = self.eat("^");
        let mut items = Vec::new();
        let first = self.at;
        loop {
            let c = self.take();
            if c == ']' && self.at > first + 1 {
                break;
            }
            let low = if c == '\\' {
                if let Some(kind) = self.kind() {
                    items.push(kind);
                    continue;
                }
                match self.take() {
                    'b' => '\u{8}',
                    c => self.control(c),
                }
            } else {
                c
            };
            let rest = &self.source[self.at..];
            if !rest.starts_with('-') || rest.starts_with("-]") {
                items.push(Kind::Range(low, low));
                continue;
            }
            self.at += 1;
            let mut high = self.take();
            if high == '\\' {
                let c = self.take();
                high = self.control(c);
            }
            items.push(Kind::Range(low, high));
        }
        Node::Set(Class::new(items, negated, self.flags.has(Flags::A)))
    }

    fn group(&mut self) -> Node {
        let mut look = None;
        let mut number = None;
        if self.eat("?:") {
        } else if self.eat("?P<") {
            let Some((name, _)) = self.source[self.at..].split_once('>') else { self.fail("bad group name") };
            self.at += name.len() + 1;
            self.groups += 1;
            number = Some(self.groups);
            self.names.push((name.to_string(), self.groups));
        } else if self.eat("?P=") {
            let Some((name, _)) = self.source[self.at..].split_once(')') else { self.fail("bad group name") };
            self.at += name.len() + 1;
            match self.names.iter().find(|(known, _)| known == name) {
                Some(&(_, group)) => return Node::Back(group),
                None => self.fail("unknown group"),
            }
        } else if self.eat("?=") {
            look = Some((true, false));
        } else if self.eat("?!") {
            look = Some((true, true));
        } else if self.eat("?<=") {
            look = Some((false, false));
        } else if self.eat("?<!") {
            look = Some((false, true));
        } else if self.eat("?") {
            // Python takes global flags at the very start only.
            loop {
                match self.take() {
                    'm' => self.flags = self.flags | Flags::M,
                    's' => self.flags = self.flags | Flags::S,
                    'a' => self.flags = self.flags | Flags::A,
                    ')' => return Node::Empty,
                    _ => self.fail("unknown extension"),
                }
            }
        } else {
            self.groups += 1;
            number = Some(self.groups);
        }
        let node = self.alternatives();
        if !self.eat(")") {
            self.fail("missing )");
        }
        match (look, number) {
            (Some((ahead, negative)), _) => Node::Look { node: Box::new(node), ahead, negative },
            (None, Some(number)) => Node::Group(number, Box::new(node)),
            (None, None) => node,
        }
    }
}

impl Node {
    fn can_be_empty(&self) -> bool {
        match self {
            Node::Char(_) | Node::Set(_) => false,
            Node::Cat(all) => all.iter().all(Node::can_be_empty),
            Node::Alt(all) => all.iter().any(Node::can_be_empty),
            Node::Repeat { node, min, .. } => *min == 0 || node.can_be_empty(),
            Node::Group(_, node) => node.can_be_empty(),
            Node::Empty | Node::At(_) | Node::Look { .. } | Node::Back(_) => true,
        }
    }

    fn width(&self) -> Option<u32> {
        match self {
            Node::Char(_) | Node::Set(_) => Some(1),
            Node::Cat(all) => all.iter().map(Node::width).sum(),
            Node::Alt(all) => {
                let first = all.first()?.width()?;
                all.iter().all(|node| node.width() == Some(first)).then_some(first)
            }
            Node::Repeat { node, min, max, .. } => (min == max).then(|| node.width().map(|width| width * min))?,
            Node::Group(_, node) => node.width(),
            Node::Empty | Node::At(_) | Node::Look { .. } => Some(0),
            Node::Back(_) => None,
        }
    }

    fn as_class(&self) -> Option<Class> {
        match self {
            Node::Char(c) => Some(Class::one(*c)),
            Node::Set(class) => Some(class.clone()),
            _ => None,
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct Bytes(Box<[bool; 256]>);

enum Op {
    Byte(u8),
    Text(Box<[u8]>),
    Set(usize),
    Run { class: usize, min: u32, max: u32, lazy: bool, follow: Option<usize>, keep: bool },
    Split { first: usize, second: usize, first_set: Option<usize>, second_set: Option<usize> },
    Jump(usize),
    Save(usize),
    Mark(usize),
    Moved { mark: usize, exit: usize },
    At(Place),
    Look { end: usize, ahead: bool, negative: bool, width: u32 },
    Back(usize),
    Accept,
}

struct Program {
    ops: Vec<Op>,
    classes: Vec<Class>,
    sets: Vec<Bytes>,
    names: Option<Arc<[(String, usize)]>>,
    groups: usize,
    marks: usize,
    forgetful: bool,
    only_ascii: bool,
    first: Option<usize>,
    single: Option<u8>,
    before: Option<Before>,
}

#[derive(Clone)]
struct Before {
    start: bool,
    bytes: Bytes,
    single: Option<u8>,
    none: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Goal {
    Start,
    Whole,
    NotEmpty,
}

enum Retry {
    Branch { op: usize, at: usize },
    Slot { slot: usize, old: u32 },
    Shorter { op: usize, low: usize, at: usize },
    Longer { op: usize, at: usize, left: u32 },
}

thread_local! {
    static SPARE: Cell<Vec<Retry>> = const { Cell::new(Vec::new()) };
}

impl Bytes {
    fn none() -> Bytes {
        Bytes(Box::new([false; 256]))
    }

    fn add(&mut self, other: &Bytes) {
        for (mine, theirs) in self.0.iter_mut().zip(other.0.iter()) {
            *mine |= theirs;
        }
    }

    fn of_class(class: &Class) -> Bytes {
        let mut out = Bytes::none();
        out.0[..128].copy_from_slice(&class.ascii);
        out.0[128..].fill(class.has_above_ascii());
        out
    }

    fn single(&self) -> Option<u8> {
        let mut found = self.0.iter().enumerate().filter(|(_, &yes)| yes);
        match (found.next(), found.next()) {
            (Some((byte, _)), None) => Some(byte as u8),
            _ => None,
        }
    }
}

impl Program {
    fn new(source: &str, flags: Flags) -> Program {
        let mut parser = Parser { source, at: 0, flags, groups: 0, names: Vec::new() };
        let node = parser.alternatives();
        if parser.at != source.len() {
            parser.fail("unbalanced )");
        }
        assert!(parser.groups < GROUPS, "too many groups in {source:?}");
        let mut program = Program {
            ops: Vec::new(),
            classes: Vec::new(),
            sets: Vec::new(),
            names: (!parser.names.is_empty()).then(|| parser.names.into()),
            groups: parser.groups + 1,
            marks: 0,
            forgetful: true,
            only_ascii: parser.flags.has(Flags::A),
            first: None,
            single: None,
            before: None,
        };
        program.emit(&node);
        program.ops.push(Op::Accept);
        program.add_filters();
        program.forgetful = program.marks <= 2 && !program.ops.iter().any(|op| matches!(op, Op::Back(_)));
        program.first = program.next_bytes(0, 0).map(|bytes| program.keep_set(bytes));
        program.single = program.first.and_then(|set| program.sets[set].single());
        program.before = program.previous_bytes(0, 0).map(|mut before| {
            before.single = before.bytes.single();
            before.none = before.bytes == Bytes::none();
            before
        });
        program
    }

    fn keep_set(&mut self, bytes: Bytes) -> usize {
        if let Some(known) = self.sets.iter().position(|set| *set == bytes) {
            return known;
        }
        self.sets.push(bytes);
        self.sets.len() - 1
    }

    fn keep_class(&mut self, class: Class) -> usize {
        self.classes.push(class);
        self.classes.len() - 1
    }

    fn emit(&mut self, node: &Node) {
        match node {
            Node::Empty => {}
            Node::Char(c) => self.emit_text(&[*c]),
            Node::Set(class) => {
                let class = self.keep_class(class.clone());
                self.ops.push(Op::Set(class));
            }
            Node::Cat(all) => {
                let mut i = 0;
                while i < all.len() {
                    let text: Vec<char> = all[i..]
                        .iter()
                        .map_while(|node| if let Node::Char(c) = node { Some(*c) } else { None })
                        .collect();
                    if text.is_empty() {
                        self.emit(&all[i]);
                        i += 1;
                    } else {
                        self.emit_text(&text);
                        i += text.len();
                    }
                }
            }
            Node::Alt(all) => {
                let mut jumps = Vec::new();
                for (i, node) in all.iter().enumerate() {
                    if i + 1 == all.len() {
                        self.emit(node);
                        break;
                    }
                    let split = self.split();
                    self.emit(node);
                    jumps.push(self.ops.len());
                    self.ops.push(Op::Jump(0));
                    self.aim(split, split + 1, self.ops.len());
                }
                let end = self.ops.len();
                for jump in jumps {
                    self.ops[jump] = Op::Jump(end);
                }
            }
            Node::Group(group, node) => {
                self.ops.push(Op::Save(2 * group));
                self.emit(node);
                self.ops.push(Op::Save(2 * group + 1));
            }
            Node::At(place) => self.ops.push(Op::At(*place)),
            Node::Back(group) => self.ops.push(Op::Back(*group)),
            Node::Look { node, ahead, negative } => {
                let width = if *ahead { 0 } else { node.width().expect("look-behind requires a fixed width") };
                let at = self.ops.len();
                self.ops.push(Op::Accept);
                self.emit(node);
                self.ops.push(Op::Accept);
                self.ops[at] = Op::Look { end: self.ops.len(), ahead: *ahead, negative: *negative, width };
            }
            Node::Repeat { node, min, max, lazy } => {
                if let Some(class) = node.as_class() {
                    let class = self.keep_class(class);
                    self.ops.push(Op::Run { class, min: *min, max: *max, lazy: *lazy, follow: None, keep: false });
                    return;
                }
                for _ in 0..*min {
                    self.emit(node);
                }
                if *max == u32::MAX {
                    self.emit_loop(node, *lazy);
                    return;
                }
                let mark = node.can_be_empty().then_some(self.marks);
                self.marks += usize::from(mark.is_some());
                let mut splits = Vec::new();
                let mut moved = Vec::new();
                for _ in *min..*max {
                    splits.push(self.split());
                    self.ops.extend(mark.map(Op::Mark));
                    self.emit(node);
                    if let Some(mark) = mark {
                        moved.push(self.ops.len());
                        self.ops.push(Op::Moved { mark, exit: 0 });
                    }
                }
                let end = self.ops.len();
                for at in moved {
                    if let Op::Moved { exit, .. } = &mut self.ops[at] {
                        *exit = end;
                    }
                }
                for split in splits {
                    self.aim_loop(split, end, *lazy);
                }
            }
        }
    }

    fn emit_text(&mut self, text: &[char]) {
        let bytes = text.iter().collect::<String>().into_bytes();
        self.ops.push(if bytes.len() == 1 { Op::Byte(bytes[0]) } else { Op::Text(bytes.into()) });
    }

    fn emit_loop(&mut self, node: &Node, lazy: bool) {
        let split = self.split();
        if node.can_be_empty() {
            let mark = self.marks;
            self.marks += 1;
            self.ops.push(Op::Mark(mark));
            self.emit(node);
            let exit = self.ops.len() + 2;
            self.ops.push(Op::Moved { mark, exit });
        } else {
            self.emit(node);
        }
        self.ops.push(Op::Jump(split));
        self.aim_loop(split, self.ops.len(), lazy);
    }

    fn split(&mut self) -> usize {
        self.ops.push(Op::Split { first: 0, second: 0, first_set: None, second_set: None });
        self.ops.len() - 1
    }

    fn aim(&mut self, split: usize, first: usize, second: usize) {
        self.ops[split] = Op::Split { first, second, first_set: None, second_set: None };
    }

    fn aim_loop(&mut self, split: usize, exit: usize, lazy: bool) {
        if lazy {
            self.aim(split, exit, split + 1);
        } else {
            self.aim(split, split + 1, exit);
        }
    }

    fn next_bytes(&self, op: usize, depth: usize) -> Option<Bytes> {
        if depth > 100 {
            return None;
        }
        match &self.ops[op] {
            Op::Byte(byte) => {
                let mut out = Bytes::none();
                out.0[*byte as usize] = true;
                Some(out)
            }
            Op::Text(text) => {
                let mut out = Bytes::none();
                out.0[text[0] as usize] = true;
                Some(out)
            }
            Op::Set(class) => Some(Bytes::of_class(&self.classes[*class])),
            Op::Run { class, min, .. } => {
                let mut out = Bytes::of_class(&self.classes[*class]);
                if *min == 0 {
                    out.add(&self.next_bytes(op + 1, depth + 1)?);
                }
                Some(out)
            }
            Op::Split { first, second, .. } => {
                let mut out = self.next_bytes(*first, depth + 1)?;
                out.add(&self.next_bytes(*second, depth + 1)?);
                Some(out)
            }
            Op::Moved { exit, .. } => {
                let mut out = self.next_bytes(op + 1, depth + 1)?;
                out.add(&self.next_bytes(*exit, depth + 1)?);
                Some(out)
            }
            Op::Jump(to) => self.next_bytes(*to, depth + 1),
            Op::Save(_) | Op::Mark(_) | Op::At(_) => self.next_bytes(op + 1, depth + 1),
            Op::Look { end, .. } => self.next_bytes(*end, depth + 1),
            Op::Back(_) | Op::Accept => None,
        }
    }

    fn previous_bytes(&self, op: usize, depth: usize) -> Option<Before> {
        if depth > 20 {
            return None;
        }
        match &self.ops[op] {
            Op::At(Place::TextStart) => Some(Before { start: true, bytes: Bytes::none(), single: None, none: true }),
            Op::At(Place::LineStart) => {
                let mut bytes = Bytes::none();
                bytes.0[b'\n' as usize] = true;
                Some(Before { start: true, bytes, single: None, none: false })
            }
            Op::Look { ahead: false, negative: false, width: 1, .. } => {
                let mut bytes = self.next_bytes(op + 1, 0)?;
                if bytes.0[128..].contains(&true) {
                    bytes.0[128..].fill(true);
                }
                Some(Before { start: false, bytes, single: None, none: false })
            }
            Op::Split { first, second, .. } => {
                let mut out = self.previous_bytes(*first, depth + 1)?;
                let other = self.previous_bytes(*second, depth + 1)?;
                out.start |= other.start;
                out.bytes.add(&other.bytes);
                Some(out)
            }
            Op::Jump(to) => self.previous_bytes(*to, depth + 1),
            Op::Save(_) => self.previous_bytes(op + 1, depth + 1),
            _ => None,
        }
    }

    fn add_filters(&mut self) {
        for i in 0..self.ops.len() {
            match self.ops[i] {
                Op::Split { first, second, .. } => {
                    let first_set = self.next_bytes(first, 0).map(|bytes| self.keep_set(bytes));
                    let second_set = self.next_bytes(second, 0).map(|bytes| self.keep_set(bytes));
                    self.ops[i] = Op::Split { first, second, first_set, second_set };
                }
                Op::Run { class, min, max, lazy, .. } => {
                    let follow = self.next_bytes(i + 1, 0);
                    let own = Bytes::of_class(&self.classes[class]);
                    let apart =
                        follow.as_ref().is_some_and(|set| set.0.iter().zip(own.0.iter()).all(|(a, b)| !(a & b)));
                    let keep = !lazy && max == u32::MAX && (apart || matches!(self.ops[i + 1], Op::Accept));
                    let follow = follow.map(|bytes| self.keep_set(bytes));
                    self.ops[i] = Op::Run { class, min, max, lazy, follow, keep };
                }
                _ => {}
            }
        }
    }

    fn search<'t>(&self, text: &'t str, from: usize, advance: bool) -> Option<Match<'t>> {
        let bytes = text.as_bytes();
        let mut at = from.min(text.len());
        let mut goal = if advance { Goal::NotEmpty } else { Goal::Start };
        let mut failed = Failed::default();
        loop {
            at = self.candidate(bytes, at)?;
            if !text.is_char_boundary(at) {
                at += 1;
                continue;
            }
            if at != from {
                if goal == Goal::NotEmpty {
                    failed.states.clear();
                }
                goal = Goal::Start;
            }
            if let Some(found) = self.run_from(text, at, goal, &mut failed) {
                return Some(found);
            }
            at += char_at(text, at)?.len_utf8();
        }
    }

    #[inline]
    fn candidate(&self, bytes: &[u8], mut at: usize) -> Option<usize> {
        let first = self.first.map(|set| &self.sets[set].0);
        if let Some(before) = &self.before {
            loop {
                if at == 0 {
                    if before.start && first.is_none_or(|set| bytes.first().is_some_and(|&b| set[b as usize])) {
                        return Some(0);
                    }
                    at = 1;
                }
                if before.none || at > bytes.len() {
                    return None;
                }
                at = match before.single {
                    Some(byte) => at + memchr::memchr(byte, &bytes[at - 1..])?,
                    None => at + bytes[at - 1..].iter().position(|&b| before.bytes.0[b as usize])?,
                };
                match first {
                    None => return Some(at),
                    Some(set) if set[*bytes.get(at)? as usize] => return Some(at),
                    Some(_) => at += 1,
                }
            }
        }
        match (self.single, first) {
            (Some(byte), _) => Some(at + memchr::memchr(byte, &bytes[at..])?),
            (None, Some(set)) => Some(at + bytes[at..].iter().position(|&b| set[b as usize])?),
            (None, None) => Some(at),
        }
    }

    fn run<'t>(&self, text: &'t str, at: usize, goal: Goal) -> Option<Match<'t>> {
        self.run_from(text, at, goal, &mut Failed::default())
    }

    fn run_from<'t>(&self, text: &'t str, at: usize, goal: Goal, failed: &mut Failed) -> Option<Match<'t>> {
        let at = at.min(text.len());
        if let (Some(set), true) = (self.first, goal != Goal::NotEmpty) {
            if !text.as_bytes().get(at).is_some_and(|&b| self.sets[set].0[b as usize]) {
                return None;
            }
        }
        let mut few = [UNSET; 2 * GROUPS + 8];
        let mut many = Vec::new();
        let count = 2 * GROUPS + self.marks;
        let slots = if count <= few.len() {
            &mut few[..]
        } else {
            many.resize(count, UNSET);
            &mut many[..]
        };
        let mut stack = SPARE.take();
        stack.clear();
        let end = Runner { program: self, text, bytes: text.as_bytes(), start: at }.run(
            0,
            at,
            slots,
            &mut stack,
            goal,
            Some(failed),
        );
        SPARE.set(stack);
        let mut found = Match { text, groups: [(UNSET, UNSET); GROUPS], names: self.names.clone() };
        found.groups[0] = (at as u32, end? as u32);
        for group in 1..self.groups {
            found.groups[group] = (slots[2 * group], slots[2 * group + 1]);
        }
        Some(found)
    }
}

const RETRIES: usize = 2000;

#[derive(Default)]
struct Failed {
    retries: usize,
    run: Option<(usize, usize, usize)>,
    states: HashMap<(u32, u32, [u32; 2]), u32>,
    marks: [u32; 2],
}

impl Failed {
    fn read_marks(&mut self, slots: &[u32]) {
        for (mine, slot) in self.marks.iter_mut().zip(&slots[2 * GROUPS..]) {
            *mine = *slot;
        }
    }

    fn again(&mut self, op: usize, at: usize) -> bool {
        self.retries > RETRIES && self.states.insert((op as u32, at as u32, self.marks), at as u32).is_some()
    }

    fn again_down_to(&mut self, op: usize, at: usize, low: usize) -> Option<usize> {
        if self.retries <= RETRIES {
            return None;
        }
        let known = self.states.insert((op as u32, at as u32, self.marks), low as u32)?;
        if (known as usize) < low {
            self.states.insert((op as u32, at as u32, self.marks), known);
        }
        Some(known as usize)
    }
}

struct Runner<'p, 't> {
    program: &'p Program,
    text: &'t str,
    bytes: &'t [u8],
    start: usize,
}

impl Runner<'_, '_> {
    #[inline]
    fn can_follow(&self, set: Option<usize>, at: usize) -> bool {
        match set {
            None => true,
            Some(set) => self.bytes.get(at).is_some_and(|&b| self.program.sets[set].0[b as usize]),
        }
    }

    #[inline]
    fn step(&self, class: &Class, at: usize) -> Option<usize> {
        let &byte = self.bytes.get(at)?;
        if byte < 128 {
            return class.ascii[byte as usize].then_some(at + 1);
        }
        let c = char_at(self.text, at)?;
        class.has(c).then_some(at + c.len_utf8())
    }

    fn is_word(&self, c: Option<char>) -> bool {
        c.is_some_and(|c| is_word_char(c) && (c.is_ascii() || !self.program.only_ascii))
    }

    fn holds(&self, place: Place, at: usize) -> bool {
        let end = self.bytes.len();
        match place {
            Place::TextStart => at == 0,
            Place::LineStart => at == 0 || self.bytes[at - 1] == b'\n',
            Place::TextEndOrBreak => at == end || (at + 1 == end && self.bytes[at] == b'\n'),
            Place::LineEnd => at == end || self.bytes[at] == b'\n',
            Place::TextEnd => at == end,
            Place::Boundary | Place::NotBoundary => {
                let edge = self.is_word(char_before(self.text, at)) != self.is_word(char_at(self.text, at));
                edge == (place == Place::Boundary)
            }
        }
    }

    fn run(
        &self,
        mut op: usize,
        mut at: usize,
        slots: &mut [u32],
        stack: &mut Vec<Retry>,
        goal: Goal,
        failed: Option<&mut Failed>,
    ) -> Option<usize> {
        let base = stack.len();
        let mut failed = failed.filter(|_| self.program.forgetful);
        if let Some(failed) = &mut failed {
            failed.retries = 0;
        }
        let set_slot = |slots: &mut [u32], stack: &mut Vec<Retry>, slot: usize, value: usize| {
            stack.push(Retry::Slot { slot, old: slots[slot] });
            slots[slot] = value as u32;
        };
        loop {
            let mut ok = true;
            match &self.program.ops[op] {
                Op::Byte(byte) => {
                    ok = self.bytes.get(at) == Some(byte);
                    at += 1;
                    op += 1;
                }
                Op::Text(text) => {
                    ok = self.bytes[at..].starts_with(text);
                    at += text.len();
                    op += 1;
                }
                Op::Set(class) => match self.step(&self.program.classes[*class], at) {
                    Some(next) => {
                        at = next;
                        op += 1;
                    }
                    None => ok = false,
                },
                Op::Run { class, min, max, lazy, follow, keep } => {
                    let class = &self.program.classes[*class];
                    let mut count = 0;
                    let mut low = at;
                    let most = if *lazy { *min } else { *max };
                    let from = at;
                    let known = failed.as_ref().and_then(|failed| failed.run).filter(|run| run.0 == op && *min <= 1);
                    let (start, end) = known.map_or((usize::MAX, 0), |(_, start, end)| (start, end));
                    if start < at && at < end {
                        if *min == 1 {
                            low = self.step(class, at)?;
                        }
                        at = end;
                        count = 1;
                    }
                    while count < most {
                        if at == start {
                            low = if count < *min { self.step(class, at)? } else { low };
                            at = end;
                            count = 1;
                            break;
                        }
                        let Some(next) = self.step(class, at) else { break };
                        at = next;
                        count += 1;
                        if count == *min {
                            low = at;
                        }
                    }
                    if let Some(failed) = failed.as_mut().filter(|_| most == u32::MAX && at - from > 64) {
                        failed.run = Some((op, if at == end { from.min(start) } else { from }, at));
                    }
                    if count < *min {
                        ok = false;
                    } else if *lazy {
                        if max > min {
                            stack.push(Retry::Longer { op, at, left: max - min });
                        }
                        op += 1;
                    } else if *keep || at == low {
                        ok = self.can_follow(*follow, at);
                        op += 1;
                    } else {
                        stack.push(Retry::Shorter { op, low, at });
                        ok = self.can_follow(*follow, at);
                        op += 1;
                    }
                }
                Op::Split { first, second, first_set, second_set } => {
                    if let Some(failed) = failed.as_mut().filter(|_| self.program.marks > 0) {
                        failed.read_marks(slots);
                    }
                    if failed.as_mut().is_some_and(|failed| failed.again(op, at)) {
                        ok = false;
                    } else if !self.can_follow(*first_set, at) {
                        op = *second;
                    } else {
                        if self.can_follow(*second_set, at) {
                            stack.push(Retry::Branch { op: *second, at });
                        }
                        op = *first;
                    }
                }
                Op::Jump(to) => op = *to,
                Op::Save(slot) => {
                    set_slot(slots, stack, *slot, at);
                    op += 1;
                }
                Op::Mark(mark) => {
                    set_slot(slots, stack, 2 * GROUPS + mark, at);
                    op += 1;
                }
                Op::Moved { mark, exit } => {
                    op = if slots[2 * GROUPS + mark] == at as u32 { *exit } else { op + 1 };
                }
                Op::At(place) => {
                    ok = self.holds(*place, at);
                    op += 1;
                }
                Op::Look { end, ahead, negative, width } => {
                    let mut from = Some(at);
                    if !ahead {
                        for _ in 0..*width {
                            from = from.and_then(|at| Some(at - char_before(self.text, at)?.len_utf8()));
                        }
                    }
                    let mark = stack.len();
                    let found =
                        from.is_some_and(|from| self.run(op + 1, from, slots, stack, Goal::Start, None).is_some());
                    if found && *negative {
                        self.undo(slots, stack, mark);
                    }
                    ok = found != *negative;
                    op = *end;
                }
                Op::Back(group) => {
                    let (from, to) = (slots[2 * group], slots[2 * group + 1]);
                    ok = from != UNSET && to != UNSET && {
                        let text = &self.bytes[from as usize..to as usize];
                        let same = self.bytes[at..].starts_with(text);
                        at += text.len();
                        same
                    };
                    op += 1;
                }
                Op::Accept => {
                    let wanted = match goal {
                        Goal::Start => true,
                        Goal::Whole => at == self.bytes.len(),
                        Goal::NotEmpty => at != self.start,
                    };
                    if wanted {
                        // Look-arounds are final: only the old slots stay on the stack, for whoever goes back past it.
                        let mut kept = base;
                        for i in base..stack.len() {
                            if matches!(stack[i], Retry::Slot { .. }) {
                                stack.swap(kept, i);
                                kept += 1;
                            }
                        }
                        stack.truncate(kept);
                        return Some(at);
                    }
                    ok = false;
                }
            }
            if ok {
                continue;
            }
            loop {
                if stack.len() == base {
                    return None;
                }
                if let Some(failed) = &mut failed {
                    failed.retries += 1;
                    if self.program.marks > 0 {
                        failed.read_marks(slots);
                    }
                }
                match stack.pop()? {
                    Retry::Slot { slot, old } => slots[slot] = old,
                    Retry::Branch { op: next, at: from } => {
                        op = next;
                        at = from;
                        break;
                    }
                    Retry::Shorter { op: run, low, at: mut from } => {
                        let Op::Run { follow, .. } = &self.program.ops[run] else {
                            return None;
                        };
                        let mut found = false;
                        while from > low && !found {
                            from -= 1;
                            while !self.text.is_char_boundary(from) {
                                from -= 1;
                            }
                            found = self.can_follow(*follow, from);
                        }
                        if !found {
                            continue;
                        }
                        if let Some(known) = failed.as_mut().and_then(|failed| failed.again_down_to(run, from, low)) {
                            if known > low {
                                stack.push(Retry::Shorter { op: run, low, at: known });
                            }
                            continue;
                        }
                        if from > low {
                            stack.push(Retry::Shorter { op: run, low, at: from });
                        }
                        op = run + 1;
                        at = from;
                        break;
                    }
                    Retry::Longer { op: run, at: from, left } => {
                        let Op::Run { class, .. } = &self.program.ops[run] else {
                            return None;
                        };
                        let Some(next) = self.step(&self.program.classes[*class], from) else {
                            continue;
                        };
                        if left > 1 {
                            let left = if left == u32::MAX { left } else { left - 1 };
                            stack.push(Retry::Longer { op: run, at: next, left });
                        }
                        if failed.as_mut().is_some_and(|failed| failed.again(run, next)) {
                            continue;
                        }
                        op = run + 1;
                        at = next;
                        break;
                    }
                }
            }
        }
    }

    fn undo(&self, slots: &mut [u32], stack: &mut Vec<Retry>, down_to: usize) {
        while stack.len() > down_to {
            if let Some(Retry::Slot { slot, old }) = stack.pop() {
                slots[slot] = old;
            }
        }
    }
}

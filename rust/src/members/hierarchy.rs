use std::cell::{OnceCell, RefCell};
use std::collections::VecDeque;

use super::class_table::{class_table, ClassId, ClassTable};
use super::patterns::{ANY_ALIAS, ANY_TYPEDEF, OUT_OF_LINE_DEFAULT, TYPE_BASES};
use super::text::find_word;
use crate::base::{HashMap, HashSet, Unit, IDENT};
use crate::flow::close_of;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ambiguity {
    pub first: ClassId,
    pub second: ClassId,
    pub mixed: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inherited {
    pub class: ClassId,
    pub public: bool,
}

pub struct Hierarchy<'u> {
    unit: &'u Unit,
    pub table: ClassTable<'u>,
    whole: OnceCell<Vec<bool>>,
    ambiguous: RefCell<HashMap<(ClassId, String), Option<Ambiguity>>>,
    written: OnceCell<WrittenTypes<'u>>,
    may_inherit: RefCell<HashMap<(String, String), bool>>,
    out_of_line: OnceCell<HashSet<(Option<&'u str>, &'u str)>>,
}

impl<'u> Hierarchy<'u> {
    pub fn new(unit: &'u Unit) -> Self {
        Hierarchy {
            unit,
            table: class_table(unit),
            whole: OnceCell::new(),
            ambiguous: RefCell::default(),
            written: OnceCell::new(),
            may_inherit: RefCell::default(),
            out_of_line: OnceCell::new(),
        }
    }

    pub fn inherited_member(&self, kind: ClassId, member: &str) -> (Vec<Inherited>, bool) {
        let class = self.table.class(kind);
        let (mut found, mut complete) = (Vec::new(), class.complete);
        let mut met = vec![false; self.table.classes().len()];
        met[kind] = true;
        let mut queue: VecDeque<Inherited> =
            class.bases.iter().map(|base| Inherited { class: base.class, public: base.public }).collect();
        while let Some(Inherited { class: id, public }) = queue.pop_front() {
            if std::mem::replace(&mut met[id], true) {
                continue;
            }
            let class = self.table.class(id);
            complete &= class.complete;
            match class.members.get(member) {
                Some(own) => found.push(Inherited { class: id, public: public && own.public }),
                None => queue.extend(
                    class.bases.iter().map(|base| Inherited { class: base.class, public: public && base.public }),
                ),
            }
        }
        (found, complete)
    }

    fn whole(&self) -> &[bool] {
        self.whole.get_or_init(|| {
            #[derive(Clone, Copy, PartialEq)]
            enum Mark {
                New,
                Open,
                Bad,
                Good,
            }
            let classes = self.table.classes();
            let mut marks = vec![Mark::New; classes.len()];
            for root in 0..classes.len() {
                let mut path = vec![(root, 0)];
                while let Some((id, next)) = path.pop() {
                    if marks[id] == Mark::New {
                        marks[id] = if classes[id].complete { Mark::Open } else { Mark::Bad };
                    }
                    if marks[id] != Mark::Open {
                        continue;
                    }
                    let Some(base) = classes[id].bases.get(next) else {
                        marks[id] = Mark::Good;
                        continue;
                    };
                    match marks[base.class] {
                        _ if base.is_virtual => marks[id] = Mark::Bad,
                        Mark::Good => path.push((id, next + 1)),
                        Mark::New => path.extend([(id, next), (base.class, 0)]),
                        Mark::Open | Mark::Bad => marks[id] = Mark::Bad,
                    }
                }
            }
            marks.into_iter().map(|mark| mark == Mark::Good).collect()
        })
    }

    pub fn may_be_ambiguous(&self, kind: ClassId) -> bool {
        let class = self.table.class(kind);
        class.bases.len() > 1 && !class.key.contains('<') && self.whole()[kind]
    }

    pub fn ambiguity(&self, kind: ClassId, member: &str) -> Option<Ambiguity> {
        if !self.may_be_ambiguous(kind) || self.table.class(kind).members.contains_key(member) {
            return None;
        }
        let key = (kind, member.to_owned());
        if let Some(&known) = self.ambiguous.borrow().get(&key) {
            return known;
        }
        let (mut methods, mut fields) = (Vec::new(), Vec::new());
        for base in &self.table.class(kind).bases {
            let (method, field) = self.provides(base.class, member);
            if method {
                methods.push(base.class);
            }
            if field {
                fields.push(base.class);
            }
        }
        let answer = match (methods.as_slice(), fields.as_slice()) {
            (&[first, second, ..], []) | ([], &[first, second, ..]) => Some(Ambiguity { first, second, mixed: false }),
            (&[first, ..], &[second, ..]) if !methods.iter().any(|base| fields.contains(base)) => {
                Some(Ambiguity { first, second, mixed: true })
            }
            _ => None,
        };
        self.ambiguous.borrow_mut().insert(key, answer);
        answer
    }

    fn provides(&self, kind: ClassId, member: &str) -> (bool, bool) {
        let mut met = vec![false; self.table.classes().len()];
        let (mut method, mut field, mut open) = (false, false, vec![kind]);
        while let Some(id) = open.pop() {
            if std::mem::replace(&mut met[id], true) {
                continue;
            }
            let class = self.table.class(id);
            if let Some(own) = class.members.get(member) {
                method |= own.is_method;
                field |= own.is_field;
                if method && field {
                    break;
                }
            }
            open.extend(class.bases.iter().map(|base| base.class));
        }
        (method, field)
    }

    pub fn may_inherit(&self, kind: &str, member: &str) -> bool {
        let key = (kind.to_owned(), member.to_owned());
        if let Some(&known) = self.may_inherit.borrow().get(&key) {
            return known;
        }
        let answer =
            self.written.get_or_init(|| WrittenTypes::new(self.unit)).may_inherit(&self.unit.text, kind, member);
        self.may_inherit.borrow_mut().insert(key, answer);
        answer
    }

    pub fn defaults_out_of_line(&self, kind: Option<&str>, member: &str) -> bool {
        self.out_of_line.get_or_init(|| defaults_out_of_line(&self.unit.text)).contains(&(kind, member))
    }
}

struct WrittenType<'u> {
    bases: &'u str,
    body: (usize, usize),
}

struct WrittenTypes<'u> {
    types: HashMap<&'u str, Vec<WrittenType<'u>>>,
    aliases: HashMap<&'u str, Vec<&'u str>>,
}

impl<'u> WrittenTypes<'u> {
    fn new(unit: &'u Unit) -> Self {
        let text = unit.text.as_str();
        let mut written = WrittenTypes { types: HashMap::default(), aliases: HashMap::default() };
        for m in TYPE_BASES.find_iter(text) {
            written.types.entry(m.get(1).unwrap_or("")).or_default().push(WrittenType {
                bases: m.get(2).unwrap_or(""),
                body: (m.end(), close_of(&unit.text, m.end() - 1, text.len())),
            });
        }
        for (pattern, name, target) in [(&ANY_ALIAS, 1, 2), (&ANY_TYPEDEF, 2, 1)] {
            for m in pattern.find_iter(text) {
                if let (Some(name), Some(target)) = (m.get(name), m.get(target)) {
                    written.aliases.entry(name).or_default().push(target);
                }
            }
        }
        written
    }

    fn may_inherit(&self, text: &'u str, kind: &str, member: &str) -> bool {
        let of = |name: &str| self.types.get(name).map_or(&[][..], Vec::as_slice);
        let mut met = HashSet::from_iter([kind]);
        let mut open: Vec<&str> = of(kind).iter().flat_map(|written| names(written.bases)).collect();
        while let Some(name) = open.pop() {
            if name == "std" {
                return true;
            }
            if !met.insert(name) {
                continue;
            }
            for written in of(name) {
                if find_word(text, member, written.body.0, written.body.1).is_some() {
                    return true;
                }
                open.extend(names(written.bases));
            }
            for target in self.aliases.get(name).into_iter().flatten() {
                open.extend(names(target));
            }
        }
        false
    }
}

fn defaults_out_of_line(text: &str) -> HashSet<(Option<&str>, &str)> {
    let (mut found, mut pending) = (HashSet::default(), Vec::new());
    for m in OUT_OF_LINE_DEFAULT.find_iter(text) {
        match m.get(2) {
            Some(member) => pending.push((m.get(1), member)),
            None if m.byte() == b'=' => found.extend(pending.drain(..)),
            None => pending.clear(),
        }
    }
    found
}

fn names(text: &str) -> impl Iterator<Item = &str> {
    IDENT.find_iter(text).map(|m| m.as_str())
}

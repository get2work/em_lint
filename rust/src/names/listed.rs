use std::sync::OnceLock;

use crate::base::{HashMap, HashSet};

const DATA: &str = include_str!("../model/library/data.txt");
pub(super) const TAKEN: &str = "2026-12-22";

#[derive(Default)]
pub(super) struct Listed {
    spaces: HashMap<&'static str, HashSet<&'static str>>,
    complete: HashSet<&'static str>,
    types: HashSet<&'static str>,
    refused: HashSet<&'static str>,
    last: HashSet<&'static str>,
    open: HashSet<&'static str>,
    members: HashSet<&'static str>,
}

pub(super) fn listed() -> &'static Listed {
    static LISTED: OnceLock<Listed> = OnceLock::new();
    LISTED.get_or_init(Listed::read)
}

impl Listed {
    fn read() -> Listed {
        let (mut out, mut owner) = (Listed::default(), "");
        for line in DATA.lines() {
            let mut parts = line.split('\t');
            let (kind, name) = (parts.next().unwrap_or(""), parts.next().unwrap_or(""));
            match kind {
                "e" => {
                    out.spaces.entry(owner).or_default().insert(name);
                    out.open.insert(name);
                }
                "m" | "f" => drop(out.members.insert(name)),
                "X" => drop(out.refused.insert(name)),
                "N" | "V" | "A" | "F" | "C" | "E" | "T" => {
                    let (space, last) = name.rsplit_once("::").unwrap_or(("", name));
                    out.spaces.entry(space).or_default().insert(last);
                    out.last.insert(last);
                    if space.is_empty() || !matches!(kind, "F" | "T" | "N") {
                        out.open.insert(last);
                    }
                    owner = if name == "vk::codes" { "vk" } else { name };
                    if kind == "E" || kind == "N" && parts.next() == Some("+") {
                        out.complete.insert(name);
                    }
                    if matches!(kind, "C" | "E" | "T") {
                        out.types.insert(name);
                    }
                }
                _ => {}
            }
        }
        out
    }

    pub fn has(&self, space: &str, name: &str) -> bool {
        self.spaces.get(space).is_some_and(|names| names.contains(name))
    }

    pub fn is_in_std(&self, name: &str) -> bool {
        self.spaces.iter().any(|(space, names)| space.starts_with("std::") && names.contains(name))
    }

    pub fn is_member(&self, name: &str) -> bool {
        self.members.contains(name)
    }

    pub fn is_anywhere(&self, name: &str) -> bool {
        self.last.contains(name)
    }

    /// In unused code the compiler takes a bare `size` and `string`, but not `accumulate`, `false_type` or `numbers`.
    pub fn is_open_anywhere(&self, name: &str) -> bool {
        self.open.contains(name)
    }

    pub fn only_space(&self, name: &str) -> Option<&'static str> {
        if !self.is_anywhere(name) || self.has("", name) {
            return None;
        }
        let mut found = self.spaces.iter().filter(|(_, names)| names.contains(name)).map(|(space, _)| *space);
        found
            .next()
            .filter(|space| self.complete.contains(space) && !self.types.contains(space))
            .filter(|_| found.next().is_none())
    }

    pub fn is_space(&self, name: &str) -> bool {
        self.spaces.contains_key(name)
    }

    pub fn is_type(&self, name: &str) -> bool {
        self.types.contains(name)
    }

    pub fn is_complete(&self, space: &str) -> bool {
        self.complete.contains(space)
    }

    pub fn is_refused(&self, name: &str) -> bool {
        self.refused.contains(name)
    }

    pub fn near(&self, space: &str, name: &str) -> Option<&'static str> {
        let limit = if name.len() <= 4 { 1 } else { 2 };
        let names = self.spaces.get(space)?.iter().copied();
        let close = names.filter(|other| !other.starts_with("__") && other.len().abs_diff(name.len()) <= limit);
        close
            .map(|other| (slips(name.as_bytes(), other.as_bytes(), limit), other))
            .filter(|one| one.0 <= limit)
            .min()
            .map(|one| one.1)
    }
}

fn slips(a: &[u8], b: &[u8], limit: usize) -> usize {
    let (mut older, mut before): (Vec<usize>, Vec<usize>) = (Vec::new(), (0..=b.len()).collect());
    for i in 1..=a.len() {
        let mut row = vec![i];
        for j in 1..=b.len() {
            let mut cost = (before[j] + 1).min(row[j - 1] + 1).min(before[j - 1] + usize::from(a[i - 1] != b[j - 1]));
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                cost = cost.min(older[j - 2] + 1);
            }
            row.push(cost);
        }
        older = std::mem::replace(&mut before, row);
        if [&older, &before].iter().all(|row| row.iter().all(|&count| count > limit)) {
            return limit + 1;
        }
    }
    before[b.len()]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_near_names() {
        let near = |name| listed().near("std", name);
        assert_eq!(
            [near("sotr"), near("vecotr"), near("unordred_map")],
            [Some("sort"), Some("vector"), Some("unordered_map")]
        );
        assert_eq!([near("nope"), near("srt")], [None, Some("set")]);
    }

    #[test]
    fn knows_the_lists() {
        let all = listed();
        assert!(all.has("std", "vector") && all.has("std", "filesystem") && all.has("std::numbers", "pi"));
        assert!(all.has("vk", "a") && all.has("render", "clip_push") && all.has("thread_priority", "normal"));
        assert!(all.is_complete("vk") && all.is_complete("thread_priority") && !all.is_complete("std"));
        assert!(all.is_type("vec2") && all.is_type("size_t") && !all.is_type("print") && all.has("", "print"));
    }
}

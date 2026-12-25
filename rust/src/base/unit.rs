use std::marker::PhantomData;
use std::sync::Mutex;

use super::cache::{Cache, Shared};
use super::finding::LintInputError;
use super::finding::StripError;
use super::lex::{literal_ranges, mask_attributes, mask_literals, strip_comments};
use super::maps::{HashMap, HashSet, OrderedMap};
use super::patterns::{LINE_MARK, LINE_MARK_CODE, LINE_NUMBER_DIGITS_MAX};
use super::statements::{split_statements, uses, Use};
use super::text::{slice, Text};

pub struct Unit {
    pub source_text: String,
    pub text: Text,
    pub starts: Vec<usize>,
    pub literal_starts: Vec<usize>,
    pub literal_ends: Vec<usize>,
    pub depth: Vec<i32>,
    pub files: Vec<Shared<str>>,
    pub file_lines: OrderedMap<Shared<str>, Vec<usize>>,
    places: Vec<(u32, usize)>,
    has_directives: bool,
    cache: Cache,
}

struct Statements(Vec<(usize, usize)>);
struct LineUses {
    names: Vec<Use>,
    ends: Vec<usize>,
}

impl Unit {
    pub fn new(raw: &str, entry: &str) -> Result<Unit, UnitError> {
        let mut source_text = strip_comments(raw).map_err(UnitError::Strip)?;
        let mut ranges = literal_ranges(&source_text).map_err(UnitError::Strip)?;
        let masked = mask_literals(&source_text, &ranges);
        let mut text = mask_attributes(&masked);
        let mut starts = vec![0];
        starts.extend(memchr::memchr_iter(b'\n', text.as_bytes()).map(|i| i + 1));
        let line_of = |text: &'_ str, i: usize| -> (usize, usize) {
            (starts[i], starts.get(i + 1).map_or(text.len(), |next| next - 1))
        };
        let mut files: Vec<Shared<str>> = Vec::new();
        let mut file_ids: HashMap<Shared<str>, u32> = HashMap::default();
        let mut file_lines: OrderedMap<Shared<str>, Vec<usize>> = OrderedMap::new();
        let mut current: Shared<str> = entry.into();
        let mut id = u32::MAX;
        let (mut line, mut opened) = (1usize, 0i32);
        let (mut places, mut depth) = (Vec::with_capacity(starts.len()), Vec::with_capacity(starts.len()));
        let mut marks = Vec::new();
        for i in 0..starts.len() {
            let (a, b) = line_of(&source_text, i);
            let mark = if masked.as_bytes()[a..b].starts_with(b"#line") && LINE_MARK_CODE.is_match(&masked[a..b]) {
                LINE_MARK.match_(&source_text[a..b])
            } else {
                None
            };
            let mut next = line.saturating_add(1);
            if let Some(m) = &mark {
                marks.push((a, b));
                let digits = m.get(1).unwrap_or("");
                if digits.chars().count() > LINE_NUMBER_DIGITS_MAX {
                    let reason = format!("#line number exceeds {LINE_NUMBER_DIGITS_MAX} digits");
                    return Err(UnitError::Input(LintInputError::new(entry, reason)));
                }
                line = digits.parse().unwrap_or(usize::MAX);
                next = line;
                if let Some(name) = m.get(2) {
                    if *current != *name {
                        current = name.into();
                        id = u32::MAX;
                    }
                }
            }
            if id == u32::MAX {
                id = *file_ids.entry(Shared::clone(&current)).or_insert_with(|| {
                    files.push(Shared::clone(&current));
                    files.len() as u32 - 1
                });
                file_lines.or_default(Shared::clone(&current));
            }
            places.push((id, line));
            if let Some(lines) = file_lines.get_mut(&*current) {
                lines.push(i);
            }
            depth.push(opened);
            for ch in text.as_bytes()[a..b].iter() {
                opened += i32::from(matches!(ch, b'(' | b'[' | b'{')) - i32::from(matches!(ch, b')' | b']' | b'}'));
            }
            line = next;
        }
        // A rule that looks at the code in front of a name must not find the mark of an included file there.
        for &(a, b) in &marks {
            let blank = " ".repeat(b - a);
            source_text.replace_range(a..b, &blank);
            text.replace_range(a..b, &blank);
        }
        ranges.retain(|&(a, _)| {
            let k = marks.partition_point(|&(start, _)| start <= a);
            k == 0 || marks[k - 1].1 <= a
        });
        let mut wide = Vec::new();
        for &(a, b) in ranges.iter().filter(|&&(a, b)| !source_text.as_bytes()[a..b].is_ascii()) {
            wide.extend((a..b).filter(|&i| !source_text.is_char_boundary(i)));
        }
        let (literal_starts, literal_ends) = ranges.into_iter().unzip();
        let has_directives = starts.iter().any(|&start| text.as_bytes().get(start) == Some(&b'#'));
        Ok(Unit {
            source_text,
            text: Text::masked(text, wide),
            starts,
            literal_starts,
            literal_ends,
            depth,
            files,
            file_lines,
            places,
            has_directives,
            cache: Cache::default(),
        })
    }

    pub fn line_count(&self) -> usize {
        self.starts.len()
    }

    fn line_span(&self, i: usize) -> (usize, usize) {
        (self.starts[i], self.starts.get(i + 1).map_or(self.text.len(), |next| next - 1))
    }

    pub fn line(&self, i: usize) -> &str {
        let (a, b) = self.line_span(i);
        &self.text[a..b]
    }

    pub fn src(&self, i: usize) -> &str {
        let (a, b) = self.line_span(i);
        &self.source_text[a..b]
    }

    pub fn lines(&self) -> impl Iterator<Item = &str> {
        (0..self.line_count()).map(|i| self.line(i))
    }

    pub fn at(&self, i: usize) -> (&Shared<str>, usize) {
        let (file, line) = self.places[i];
        (&self.files[file as usize], line)
    }

    pub fn file_id(&self, i: usize) -> u32 {
        self.places[i].0
    }

    pub fn line_of(&self, offset: usize) -> usize {
        self.starts.partition_point(|&start| start <= offset) - 1
    }

    pub fn directive_line(&self, offset: usize) -> Option<usize> {
        let line = self.has_directives.then(|| self.line_of(offset))?;
        self.line(line).starts_with('#').then_some(line)
    }

    pub fn in_literal(&self, offset: usize) -> bool {
        let k = self.literal_starts.partition_point(|&start| start <= offset);
        k > 0 && offset < self.literal_ends[k - 1]
    }

    pub fn statements(&self) -> impl Iterator<Item = (usize, &str)> {
        let Statements(spans) = self.cached(|| {
            Statements(split_statements(&self.text).map(|(start, text)| (start, start + text.len())).collect())
        });
        spans.iter().map(|&(start, end)| (start, slice(&self.text, start, end)))
    }

    fn is_part_of_a_path(&self, i: usize, line: &str, start: usize, end: usize) -> bool {
        let at = self.starts[i];
        let before = || self.text[..at].trim_end();
        line[..start].trim().is_empty() && [".", "->", "::"].iter().any(|scope| before().ends_with(scope))
            || line[end..].trim().is_empty() && self.text[at + end..].trim_start().starts_with("::")
    }

    pub fn line_uses(&self, i: usize) -> impl Iterator<Item = (&str, usize, bool)> {
        let all = self.cached(|| {
            let mut all = LineUses { names: Vec::new(), ends: Vec::with_capacity(self.line_count()) };
            for (i, line) in self.lines().enumerate() {
                if !line.starts_with('#') {
                    let whole =
                        uses(line).filter(|&(name, at, _)| !self.is_part_of_a_path(i, line, at, at + name.len()));
                    all.names.extend(whole.map(|(name, at, call)| {
                        let end = at + name.len();
                        let is_call = call
                            || line[end..].trim().is_empty()
                                && self.text[self.starts[i] + end..].trim_start().starts_with('(');
                        Use::new(at, name.len(), is_call)
                    }));
                }
                all.ends.push(all.names.len());
            }
            all
        });
        let line = self.line(i);
        let from = if i == 0 { 0 } else { all.ends[i - 1] };
        all.names[from..all.ends[i]].iter().map(move |one| (&line[one.start()..one.end()], one.start(), one.is_call()))
    }

    pub fn cached<T: Send + Sync + 'static>(&self, build: impl FnOnce() -> T) -> &T {
        self.cache.get_or_build(build)
    }

    pub fn per_name<Q: 'static, T: Clone + Send + 'static>(&self, name: &str, ask: impl FnOnce() -> T) -> T {
        let PerName(known, _) = self.cached(|| PerName::<Q, T>(Mutex::default(), PhantomData));
        if let Some(answer) = known.lock().expect("no panic").get(name) {
            return answer.clone();
        }
        let answer = ask();
        known.lock().expect("no panic").insert(name.to_string(), answer.clone());
        answer
    }
}

struct PerName<Q, T>(Mutex<HashMap<String, T>>, PhantomData<fn() -> Q>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitError {
    Strip(StripError),
    Input(LintInputError),
}

impl From<UnitError> for super::finding::LintError {
    fn from(error: UnitError) -> Self {
        match error {
            UnitError::Strip(error) => error.into(),
            UnitError::Input(error) => error.into(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    pub file: Shared<str>,
    pub line: usize,
    pub offset: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncludedFile {
    pub name: String,
    pub is_entry: bool,
    pub has_pragma: bool,
    pub count: usize,
}

#[derive(Clone, Default)]
pub struct HostNames {
    pub builtin: Option<fn(&str) -> bool>,
    pub added: HashSet<String>,
}

impl HostNames {
    pub fn contains(&self, name: &str) -> bool {
        self.builtin.is_some_and(|known| known(name)) || self.added.contains(name)
    }

    pub fn is_empty(&self) -> bool {
        self.builtin.is_none() && self.added.is_empty()
    }
}

#[derive(Default)]
pub struct State {
    pub entry: String,
    pub source: String,
    pub api: HostNames,
    pub allowed: HashSet<String>,
    pub bundle_errors: Vec<String>,
    pub include_snapshot: Vec<IncludedFile>,
    pub pp_warnings: Vec<String>,
    pub expanded: Option<String>,
    pub known: HashSet<String>,
    pub file_scope: OrderedMap<String, Vec<Declared>>,
    pub macros: HashSet<String>,
    cache: Cache,
}

impl State {
    pub fn cached<T: Send + Sync + 'static>(&self, build: impl FnOnce() -> T) -> &T {
        self.cache.get_or_build(build)
    }
}

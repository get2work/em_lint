use super::definition::Issue;
use super::directive::Fault;
use super::text::{json_string, prefix, repr};
use super::token::{
    check_number, count_newlines, id_end, is_id, is_number, number_end, ppm_end, ppm_render, ppm_scan, Hide, PpmToken,
    Text, PPM_TOKEN_LIMIT,
};
use super::PpError;
use crate::base::{char_count, HashMap};
use std::rc::Rc;
use std::time::{SystemTime, UNIX_EPOCH};

pub(super) const VA_ARGS: &str = "__VA_ARGS__";
pub(super) const VA_OPT: &str = "__VA_OPT__";

fn is_variadic_name(text: &str) -> bool {
    text == VA_ARGS || text == VA_OPT
}

struct BodyToken {
    text: Box<str>,
    gap: Box<str>,
    param: Option<usize>,
}

impl BodyToken {
    fn is(&self, text: &str) -> bool {
        &*self.text == text
    }
}

struct Definition {
    id: u32,
    function: bool,
    params: usize,
    variadic: bool,
    body: Vec<BodyToken>,
    body_size: i64,
    options: Vec<(usize, usize)>,
}

pub(super) fn ppm_params<'t>(
    tokens: &'t [PpmToken],
    mut allowed: Option<&Issue>,
) -> Result<(Vec<&'t str>, usize), PpError> {
    let mut params: Vec<&'t str> = Vec::new();
    let mut known: HashMap<&'t str, ()> = HashMap::default();
    let mut i = 2;
    if tokens.get(i).is_some_and(|t| &*t.text == ")") {
        return Ok((params, i + 1));
    }
    while i < tokens.len() {
        let word: &str = &tokens[i].text;
        if word == "..." {
            if tokens.get(i + 1).is_some_and(|t| &*t.text == ")") {
                params.push(VA_ARGS);
                return Ok((params, i + 2));
            }
            if !matches!(allowed.take(), Some(Issue::NotLast)) || tokens.get(i + 1).is_none_or(|t| &*t.text != ",") {
                return Err(PpError::Definition(Issue::NotLast));
            }
            i += 2;
            continue;
        }
        if matches!(word, "," | ")") {
            if !matches!(allowed.take(), Some(Issue::Empty)) {
                return Err(PpError::Definition(Issue::Empty));
            }
            if word == ")" {
                return Ok((params, i + 1));
            }
            i += 1;
            continue;
        }
        let number = word.bytes().all(|byte| byte.is_ascii_digit());
        if !is_id(word) && !number && !matches!(allowed.take(), Some(Issue::Parameter(at)) if *at == i) {
            return Err(PpError::Definition(Issue::Parameter(i)));
        }
        if is_variadic_name(word) && !matches!(allowed.take(), Some(Issue::Reserved)) {
            return Err(PpError::Definition(Issue::Reserved));
        }
        if known.insert(word, ()).is_some() && !matches!(allowed.take(), Some(Issue::Duplicate(name)) if name == word) {
            return Err(PpError::Definition(Issue::Duplicate(prefix(word, 60).to_string())));
        }
        params.push(word);
        i += 1;
        if let Some(t) = tokens.get(i) {
            if &*t.text == ")" {
                return Ok((params, i + 1));
            }
            if &*t.text == "..." && tokens.get(i + 1).is_some_and(|t| &*t.text == ")") {
                if !matches!(allowed.take(), Some(Issue::Named)) {
                    return Err(PpError::Definition(Issue::Named));
                }
                return Ok((params, i + 2));
            }
            if &*t.text != "," {
                if !matches!(allowed.take(), Some(Issue::Separator(at)) if *at == i) {
                    return Err(PpError::Definition(Issue::Separator(i)));
                }
                if is_id(&t.text) && !t.gap.is_empty() {
                    continue;
                }
                if &*t.text != "=" || !tokens.get(i + 1).is_some_and(|t| t.text.bytes().all(|b| b.is_ascii_digit())) {
                    return Err(PpError::Definition(Issue::Separator(i)));
                }
                i += 2;
                match tokens.get(i).map(|t| &*t.text) {
                    Some(")") => return Ok((params, i + 1)),
                    Some(",") => {}
                    _ => return Err(PpError::Definition(Issue::Separator(i))),
                }
            }
            i += 1;
        }
    }
    Err(PpError::new("unterminated macro parameter list"))
}

impl Definition {
    fn new(tokens: &[PpmToken], id: u32) -> Result<Self, PpError> {
        let function = tokens.get(1).is_some_and(|t| &*t.text == "(" && t.gap.is_empty());
        let (params, start) = if function { ppm_params(tokens, None)? } else { (Vec::new(), 1) };
        let names = params.iter().enumerate().filter(|(_, name)| !name.starts_with(|c: char| c.is_ascii_digit()));
        let index: HashMap<&str, usize> = names.map(|(i, name)| (*name, i)).collect();
        let body: Vec<BodyToken> = tokens[start..]
            .iter()
            .map(|t| BodyToken {
                text: Box::from(&*t.text),
                gap: Box::from(&*t.gap),
                param: if index.is_empty() { None } else { index.get(&*t.text).copied() },
            })
            .collect();
        let mut macro_ = Definition {
            id,
            function,
            params: params.len(),
            variadic: params.last() == Some(&VA_ARGS),
            body_size: body.iter().map(|t| (char_count(&t.text) + char_count(&t.gap)) as i64).sum(),
            body,
            options: Vec::new(),
        };
        let stop = macro_.body.len();
        macro_.check(0, stop, false)?;
        Ok(macro_)
    }

    fn check(&mut self, start: usize, stop: usize, optional: bool) -> Result<(), PpError> {
        let mut i = start;
        while i < stop {
            let word = &self.body[i];
            let next = if i + 1 < stop { self.body.get(i + 1) } else { None };
            if word.is("##") && !optional && (i == start || next.is_none()) {
                return Err(PpError::Definition(Issue::Paste));
            }
            if word.is("#") && self.function && next.is_none_or(|t| t.param.is_none() && !t.is(VA_OPT)) {
                return Err(PpError::Definition(Issue::Stringize));
            }
            if is_variadic_name(&word.text) && !self.variadic {
                return Err(PpError::Definition(Issue::Variadic(word.text.to_string())));
            }
            if word.is(VA_OPT) {
                if optional {
                    return Err(PpError::Definition(Issue::Nested));
                }
                if next.is_none_or(|t| !t.is("(")) {
                    return Err(PpError::Definition(Issue::Group));
                }
                let mut depth = 1;
                let end = (i + 2..stop).find(|&at| {
                    depth += i32::from(self.body[at].is("(")) - i32::from(self.body[at].is(")"));
                    depth == 0
                });
                let end = end.ok_or_else(|| PpError::new("unterminated __VA_OPT__"))?;
                self.check(i + 2, end, true)?;
                self.options.push((i, end));
                i = end;
            }
            i += 1;
        }
        Ok(())
    }

    fn same_as(&self, other: &Definition) -> bool {
        self.function == other.function
            && self.params == other.params
            && self.variadic == other.variadic
            && self.body.len() == other.body.len()
            && self.body.iter().zip(&other.body).enumerate().all(|(i, (a, b))| {
                a.param == b.param
                    && (a.param.is_some() || a.text == b.text)
                    && (i == 0 || a.gap.is_empty() == b.gap.is_empty())
            })
    }
}

struct Queue<'a> {
    pushed: Vec<PpmToken<'a>>,
    rest: std::vec::IntoIter<PpmToken<'a>>,
}

impl<'a> Queue<'a> {
    fn pop(&mut self) -> Option<PpmToken<'a>> {
        self.pushed.pop().or_else(|| self.rest.next())
    }

    fn next_is(&self, text: &str) -> bool {
        self.pushed.last().or_else(|| self.rest.as_slice().first()).is_some_and(|t| &*t.text == text)
    }
}

type Tokens<'a> = Vec<PpmToken<'a>>;
type Prescans<'a> = [Option<Rc<Tokens<'a>>>];

fn hides(hide: &Hide, id: u32) -> bool {
    hide.as_ref().is_some_and(|ids| ids.binary_search(&id).is_ok())
}

fn hide_len(hide: &Hide) -> usize {
    hide.as_ref().map_or(0, |ids| ids.len())
}

fn intersection(a: &Hide, b: &Hide) -> Vec<u32> {
    let (Some(a), Some(b)) = (a, b) else {
        return Vec::new();
    };
    a.iter().copied().filter(|id| b.binary_search(id).is_ok()).collect()
}

fn union(a: &Rc<[u32]>, b: &Rc<[u32]>) -> Rc<[u32]> {
    if Rc::ptr_eq(a, b) {
        return Rc::clone(a);
    }
    let mut ids = [&**a, &**b].concat();
    ids.sort_unstable();
    ids.dedup();
    ids.into()
}

struct Expansion<'a> {
    macros: &'a PpMacros,
    filename: &'a str,
    file: Option<Rc<str>>,
    counter: u64,
    work: i64,
    chars: i64,
}

impl<'a> Expansion<'a> {
    fn charge(&mut self, line: i64, work: usize, chars: usize) -> Result<(), PpError> {
        self.work -= work as i64;
        self.chars -= chars as i64;
        if self.work < 0 || self.chars < 0 {
            return Err(PpError::at("macro expansion work limit exceeded", line));
        }
        Ok(())
    }

    fn args(
        &mut self,
        queue: &mut Queue<'a>,
        call: &PpmToken<'a>,
        macro_: &Definition,
    ) -> Result<(Vec<Tokens<'a>>, PpmToken<'a>), PpError> {
        let name = || repr(prefix(&call.text, 60));
        queue.pop();
        let mut args: Vec<Tokens<'a>> = vec![Vec::new()];
        let mut depth = 0i64;
        while let Some(t) = queue.pop() {
            self.charge(call.line, 1, 0)?;
            let kind: &str = &t.text;
            if kind == "#" && t.gap.contains('\n') && queue.next_is("include") {
                return Err(PpError::at("#include inside macro arguments", t.line));
            }
            if kind == ")" && depth == 0 {
                if macro_.params == 0 && args.len() == 1 && args[0].is_empty() {
                    args.clear();
                }
                if macro_.variadic && args.len() == macro_.params - 1 {
                    args.push(Vec::new());
                }
                if args.len() != macro_.params {
                    let message = format!("wrong argument count for macro {}", name());
                    return Err(PpError::invocation(Fault::Arguments, message, call.line));
                }
                return Ok((args, t));
            }
            if kind == "," && depth == 0 && !(macro_.variadic && args.len() == macro_.params) {
                if args.len() >= macro_.params {
                    let message = format!("too many arguments for macro {}", name());
                    return Err(PpError::invocation(Fault::Arguments, message, call.line));
                }
                args.push(Vec::new());
            } else {
                depth += i64::from(kind == "(") - i64::from(kind == ")");
                if let Some(last) = args.last_mut() {
                    last.push(t);
                }
            }
        }
        Err(PpError::at(format!("unterminated call to macro {}", name()), call.line))
    }

    fn stringize(&mut self, tokens: &[PpmToken], line: i64) -> Result<Text<'a>, PpError> {
        let mut quoted = String::from("\"");
        for (i, t) in tokens.iter().enumerate() {
            let text: &str = &t.text;
            self.charge(line, 1, 2 * char_count(text) + 1)?;
            if i > 0 && !t.gap.is_empty() {
                quoted.push(' ');
            }
            if text.contains('"') || (text.contains('\'') && !is_number(text)) {
                quoted.push_str(&text.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n"));
            } else {
                quoted.push_str(text);
            }
        }
        quoted.push('"');
        if ppm_end(&quoted, 0, line)? != quoted.len() {
            return Err(PpError::at("invalid stringized macro argument", line));
        }
        Ok(quoted.into())
    }

    fn paste(&mut self, left: PpmToken<'a>, right: PpmToken<'a>, line: i64) -> Result<PpmToken<'a>, PpError> {
        if right.text.is_empty() {
            return Ok(left);
        }
        if left.text.is_empty() {
            return Ok(PpmToken { gap: left.gap, ..right });
        }
        self.charge(line, 1, char_count(&left.text) + char_count(&right.text))?;
        let word = [&*left.text, &*right.text].concat();
        if ppm_end(&word, 0, line)? != word.len() {
            let shown = prefix(&word, 60);
            let message = format!("## does not form a single token: {}", repr(shown));
            return Err(PpError::invocation(Fault::Paste { truncated: shown.len() < word.len() }, message, line));
        }
        let hide = intersection(&left.hide, &right.hide);
        Ok(PpmToken {
            text: word.into(),
            gap: left.gap,
            line: left.line,
            hide: (!hide.is_empty()).then(|| hide.into()),
        })
    }

    fn expanded(
        &mut self,
        index: usize,
        raw: &[Tokens<'a>],
        cache: &mut Prescans<'a>,
        depth: usize,
    ) -> Result<Rc<Tokens<'a>>, PpError> {
        if let Some(done) = &cache[index] {
            return Ok(Rc::clone(done));
        }
        let done = Rc::new(self.scan(raw[index].clone(), depth + 1)?);
        cache[index] = Some(Rc::clone(&done));
        Ok(done)
    }

    #[allow(clippy::too_many_arguments)]
    fn replace(
        &mut self,
        macro_: &'a Definition,
        line: i64,
        raw: &[Tokens<'a>],
        cache: &mut Prescans<'a>,
        depth: usize,
        start: usize,
        stop: usize,
    ) -> Result<Tokens<'a>, PpError> {
        let body = &macro_.body;
        let mut result: Tokens<'a> = Vec::with_capacity(stop - start);
        let mut i = start;
        while i < stop {
            self.charge(line, 1, 0)?;
            let paste = body[i].is("##");
            while i < stop && body[i].is("##") {
                i += 1;
            }
            if i == stop {
                break;
            }
            let gap = Text::Ref(&body[i].gap);
            let stringify = macro_.function && body[i].is("#");
            if stringify {
                i += 1;
            }
            let word = &body[i];
            let mut part: Tokens<'a>;
            if word.is(VA_OPT) {
                let end = macro_.options.iter().find(|(at, _)| *at == i).map_or(stop, |(_, end)| *end);
                part = Vec::new();
                if !self.expanded(macro_.params - 1, raw, cache, depth)?.is_empty() {
                    part = self.replace(macro_, line, raw, cache, depth, i + 2, end)?;
                }
                i = end;
            } else if let Some(index) = word.param {
                part = if stringify || paste || (i + 1 < stop && body[i + 1].is("##")) {
                    raw[index].clone()
                } else {
                    self.expanded(index, raw, cache, depth)?.to_vec()
                };
            } else {
                part = vec![PpmToken::new(Text::Ref(&word.text), gap.clone(), line)];
            }
            if stringify {
                part = vec![PpmToken::new(self.stringize(&part, line)?, gap.clone(), line)];
            }
            self.charge(line, part.len(), 0)?;
            let mut part = part.into_iter();
            let first = match part.next() {
                Some(t) => PpmToken { gap, ..t },
                None => PpmToken::new(Text::Ref(""), gap, line),
            };
            match result.pop_if(|_| paste) {
                Some(left) => {
                    let pasted = self.paste(left, first, line)?;
                    result.push(pasted);
                }
                None => result.push(first),
            }
            result.extend(part);
            i += 1;
        }
        result.retain(|t| !t.text.is_empty());
        Ok(result)
    }

    fn special(&mut self, special: Special, line: i64) -> Text<'a> {
        match special {
            Special::Counter => {
                self.counter += 1;
                (self.counter - 1).to_string().into()
            }
            Special::Line => line.to_string().into(),
            Special::File => {
                let file = self.file.get_or_insert_with(|| json_string(self.filename).into());
                Text::Shared(Rc::clone(file))
            }
            Special::Date => self.macros.date().into(),
            Special::Time => self.macros.time().into(),
        }
    }

    fn scan(&mut self, tokens: Tokens<'a>, depth: usize) -> Result<Tokens<'a>, PpError> {
        if depth > 96 {
            let message = "macro argument nesting limit exceeded";
            return Err(match tokens.first() {
                Some(t) => PpError::at(message, t.line),
                None => PpError::new(message),
            });
        }
        let macros = self.macros;
        let mut result = Vec::with_capacity(tokens.len());
        let mut queue = Queue { pushed: Vec::new(), rest: tokens.into_iter() };
        let mut carry = Text::Ref("");
        while let Some(mut t) = queue.pop() {
            if !carry.is_empty() {
                let gap = std::mem::replace(&mut carry, Text::Ref(""));
                if t.gap.is_empty() {
                    t.gap = gap;
                }
            }
            if !macros.names.may_contain(t.text.as_bytes()) {
                result.push(t);
                continue;
            }
            if let Some(special) = macros.special(&t.text) {
                let value = self.special(special, t.line);
                self.charge(t.line, 1, char_count(&value))?;
                result.push(PpmToken::new(value, t.gap, t.line));
                continue;
            }
            let macro_ = match macros.defs.get(&*t.text) {
                Some(m) if !hides(&t.hide, m.id) && (!m.function || queue.next_is("(")) => m,
                _ => {
                    result.push(t);
                    continue;
                }
            };
            let (raw, mut hide) = if macro_.function {
                let (raw, close) = self.args(&mut queue, &t, macro_)?;
                (raw, intersection(&t.hide, &close.hide))
            } else {
                (Vec::new(), t.hide.as_ref().map_or(Vec::new(), |ids| ids.to_vec()))
            };
            if let Err(at) = hide.binary_search(&macro_.id) {
                hide.insert(at, macro_.id);
            }
            if hide.len() > 256 {
                return Err(PpError::at("macro rescan depth limit exceeded", t.line));
            }
            let hide: Rc<[u32]> = hide.into();
            self.charge(t.line, 1, macro_.body_size as usize)?;
            let mut cache = vec![None; raw.len()];
            let replacement = self.replace(macro_, t.line, &raw, &mut cache, depth, 0, macro_.body.len())?;
            if replacement.is_empty() {
                carry = t.gap;
                continue;
            }
            for (i, mut item) in replacement.into_iter().enumerate().rev() {
                if i == 0 {
                    item.gap = t.gap.clone();
                }
                let work = 1 + hide.len() + hide_len(&item.hide);
                self.charge(t.line, work, char_count(&item.text) + char_count(&item.gap))?;
                item.hide = Some(match &item.hide {
                    Some(ids) => union(ids, &hide),
                    None => Rc::clone(&hide),
                });
                queue.pushed.push(item);
            }
        }
        Ok(result)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Special {
    Line,
    File,
    Counter,
    Date,
    Time,
}

const SPECIAL: [(&str, Special); 5] = [
    ("__LINE__", Special::Line),
    ("__FILE__", Special::File),
    ("__COUNTER__", Special::Counter),
    ("__DATE__", Special::Date),
    ("__TIME__", Special::Time),
];

struct NameFilter([u64; 128]);

impl NameFilter {
    fn add(&mut self, name: &[u8]) {
        self.0[usize::from(name[0] & 0x7f)] |= 1 << name.len().min(63);
    }

    fn may_contain(&self, name: &[u8]) -> bool {
        name.first().is_some_and(|b| self.0[usize::from(b & 0x7f)] >> name.len().min(63) & 1 != 0)
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Start {
    Plain,
    Word,
    Digit,
    Dot,
    Slash,
    Quote,
    Other,
}

const STARTS: [Start; 256] = {
    let mut table = [Start::Other; 256];
    let plain = b" \t\x0b\x0c\n{}()[];,?:~!%^&*+-=<>|";
    let mut i = 0;
    while i < plain.len() {
        table[plain[i] as usize] = Start::Plain;
        i += 1;
    }
    i = 0;
    while i < 128 {
        let b = i as u8;
        if b.is_ascii_alphabetic() || b == b'_' {
            table[i] = Start::Word;
        } else if b.is_ascii_digit() {
            table[i] = Start::Digit;
        }
        i += 1;
    }
    table[b'.' as usize] = Start::Dot;
    table[b'/' as usize] = Start::Slash;
    table[b'"' as usize] = Start::Quote;
    table[b'\'' as usize] = Start::Quote;
    table
};

pub(super) struct PpMacros {
    defs: HashMap<Box<str>, Definition>,
    names: NameFilter,
    removed: Vec<Special>,
    next_id: u32,
    counter: u64,
    definition_budget: i64,
    work: i64,
    chars: i64,
    created: SystemTime,
}

impl PpMacros {
    pub fn new() -> Self {
        let mut names = NameFilter([0; 128]);
        for name in SPECIAL.iter().map(|(name, _)| *name).chain([VA_ARGS, VA_OPT, "_Pragma"]) {
            names.add(name.as_bytes());
        }
        PpMacros {
            defs: HashMap::default(),
            names,
            removed: Vec::new(),
            next_id: 0,
            counter: 0,
            definition_budget: 24 << 20,
            work: 24_000_000,
            chars: 128 << 20,
            created: SystemTime::now(),
        }
    }

    fn special(&self, name: &str) -> Option<Special> {
        let special = SPECIAL.iter().find(|(known, _)| *known == name)?.1;
        (!self.removed.contains(&special)).then_some(special)
    }

    fn clock(&self) -> (i64, u64) {
        let seconds = self.created.duration_since(UNIX_EPOCH).map_or(0, |d| d.as_secs());
        ((seconds / 86_400) as i64, seconds % 86_400)
    }

    fn date(&self) -> String {
        let days = self.clock().0 + 719_468;
        let era = days / 146_097;
        let of_era = days % 146_097;
        let year = (of_era - of_era / 1460 + of_era / 36_524 - of_era / 146_096) / 365;
        let of_year = of_era - (365 * year + year / 4 - year / 100);
        let shifted = (5 * of_year + 2) / 153;
        let day = of_year - (153 * shifted + 2) / 5 + 1;
        let month = (shifted + 2) % 12;
        let year = year + era * 400 + i64::from(month < 2);
        let names = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];
        format!("\"{} {day:2} {year:04}\"", names[month as usize])
    }

    fn time(&self) -> String {
        let seconds = self.clock().1;
        format!("\"{:02}:{:02}:{:02}\"", seconds / 3600, seconds / 60 % 60, seconds % 60)
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.defs.keys().map(|name| &**name)
    }

    pub fn defined(&self, name: &str) -> bool {
        self.special(name).is_some() || self.defs.contains_key(name)
    }

    pub fn undef(&mut self, name: &str) -> Result<(), PpError> {
        if let Some(special) = self.special(name) {
            self.removed.push(special);
        }
        self.defs.remove(name);
        Ok(())
    }

    pub fn define(&mut self, text: &str, line: i64, splices: &[usize]) -> Result<(), PpError> {
        let (tokens, _) = ppm_scan(text, line, 65_536, splices)?;
        let name: &str = match tokens.first() {
            Some(t) if is_id(&t.text) && !is_variadic_name(&t.text) => &t.text,
            Some(t) if t.text.starts_with(|c: char| c.is_ascii_digit()) => {
                return Definition::new(&tokens, self.next_id).map(|_| ());
            }
            Some(t) if is_variadic_name(&t.text) => return Ok(()),
            _ => return Err(PpError::Definition(Issue::Name)),
        };
        if tokens.iter().any(|t| t.gap.contains('\n')) {
            return Err(PpError::new("expected one logical #define line"));
        }
        let macro_ = Definition::new(&tokens, self.next_id)?;
        if self.special(name).is_some() {
            return Ok(());
        }
        let old = self.defs.get(name);
        if old.is_some_and(|old| !old.same_as(&macro_)) {
            let message = format!("incompatible redefinition of macro {}", repr(prefix(name, 60)));
            return Err(PpError::directive(Fault::Redefinition, message));
        }
        if old.is_none() {
            let cost = (256 + 64 * tokens.len() + char_count(text)) as i64;
            if cost > self.definition_budget {
                return Err(PpError::new("macro definition budget exceeded"));
            }
            self.definition_budget -= cost;
            self.names.add(name.as_bytes());
            self.next_id += 1;
            self.defs.insert(name.into(), macro_);
        }
        Ok(())
    }

    fn defines_prefix(&self) -> bool {
        ["u", "U", "u8"].iter().any(|name| self.defs.contains_key(*name))
    }

    fn split_prefixes<'a>(&self, tokens: Tokens<'a>) -> Tokens<'a> {
        let mut out = Vec::with_capacity(tokens.len());
        for t in tokens {
            if let Text::Ref(text) = t.text {
                let length = match text.as_bytes() {
                    [b'u', b'8', b'"' | b'\'', ..] => 2,
                    [b'u' | b'U', b'"' | b'\'', ..] => 1,
                    _ => 0,
                };
                if self.defs.get(&text[..length]).is_some_and(|m| !m.function) {
                    out.push(PpmToken::new(Text::Ref(&text[..length]), t.gap, t.line));
                    out.push(PpmToken::new(Text::Ref(&text[length..]), Text::Ref(" "), t.line));
                    continue;
                }
            }
            out.push(t);
        }
        out
    }

    pub fn expand(
        &mut self,
        text: &str,
        filename: &str,
        line: i64,
        header: bool,
        splices: &[usize],
    ) -> Result<String, PpError> {
        let scanned = ppm_scan(text, line, PPM_TOKEN_LIMIT, splices)?;
        self.expand_scanned(text, filename, line, header, splices, scanned)
    }

    pub(super) fn expand_scanned<'a>(
        &mut self,
        text: &str,
        filename: &str,
        line: i64,
        header: bool,
        splices: &[usize],
        (mut tokens, tail): (Tokens<'a>, Text<'a>),
    ) -> Result<String, PpError> {
        if self.defines_prefix() {
            tokens = self.split_prefixes(tokens);
        }
        let start_work = self.work.min(3_000_000);
        let start_chars = self.chars.min(32 << 20);
        let mut run = Expansion {
            macros: self,
            filename,
            file: None,
            counter: self.counter,
            work: start_work,
            chars: start_chars,
        };
        // An error ends the whole run, so the budgets need no update then.
        let result = run.scan(tokens, 0)?;
        let (counter, work, chars) = (run.counter, start_work - run.work, start_chars - run.chars);
        let last = line + count_newlines(text) + if header { 0 } else { splices.len() as i64 };
        let expanded = ppm_render(&result, &tail, line, last, header, text.len() + 64)?;
        drop(result);
        self.counter = counter;
        self.work -= work;
        self.chars -= chars;
        Ok(expanded)
    }

    pub fn leaves_unchanged(&self, text: &str) -> bool {
        // The limits are higher than this, whatever the text holds.
        if text.len() > PPM_TOKEN_LIMIT {
            return false;
        }
        let bytes = text.as_bytes();
        let splits = self.defines_prefix();
        let mut i = 0;
        while i < bytes.len() {
            match STARTS[usize::from(bytes[i])] {
                Start::Plain => i += 1,
                Start::Word => {
                    let end = id_end(bytes, i);
                    let word = &text[i..end];
                    let quote = bytes.get(end).copied().filter(|b| matches!(b, b'"' | b'\''));
                    let raw = matches!(word, "R" | "LR" | "uR" | "UR" | "u8R");
                    let prefix = match quote {
                        // Expansion puts a space between such a word and a character literal.
                        Some(b'\'') if raw => return false,
                        Some(_) => raw || matches!(word, "L" | "u" | "U" | "u8"),
                        None => false,
                    };
                    if prefix {
                        if splits {
                            return false;
                        }
                        match plain_literal(text, i) {
                            Some(end) => i = end,
                            None => return false,
                        }
                        continue;
                    }
                    if self.names.may_contain(word.as_bytes())
                        && (self.defs.contains_key(word)
                            || is_variadic_name(word)
                            || word == "_Pragma"
                            || self.special(word).is_some())
                    {
                        return false;
                    }
                    i = end;
                }
                Start::Dot if bytes[i..].starts_with(b"...") => i += 3,
                Start::Dot if !bytes.get(i + 1).is_some_and(u8::is_ascii_digit) => i += 1,
                Start::Digit | Start::Dot => {
                    let end = number_end(bytes, i);
                    // A quote right after a number gets a space in front.
                    if end - i > 4096 || bytes.get(end) == Some(&b'\'') {
                        return false;
                    }
                    let simple = bytes[i..end].iter().all(u8::is_ascii_digit) && (end == i + 1 || bytes[i] != b'0');
                    if !simple && check_number(&text[i..end]).is_err() {
                        return false;
                    }
                    i = end;
                }
                Start::Slash if !matches!(bytes.get(i + 1), Some(b'/' | b'*')) => i += 1,
                Start::Quote => match plain_literal(text, i) {
                    Some(end) => i = end,
                    None => return false,
                },
                Start::Slash | Start::Other => return false,
            }
        }
        true
    }
}

fn plain_literal(text: &str, at: usize) -> Option<usize> {
    let end = ppm_end(text, at, 0).ok()?;
    let word = &text[at..end];
    if word.ends_with("_Pragma") {
        return None;
    }
    let quote = word.find(['"', '\''])?;
    if word[..quote].ends_with('R') {
        // The directive reader knows more kinds of space than the macro scanner.
        let delimiter = &word[quote + 1..quote + word[quote..].find('(')?];
        if !delimiter.bytes().all(|b| b.is_ascii_graphic()) {
            return None;
        }
    }
    Some(end)
}

pub(super) fn pp_predefines() -> Vec<(String, String)> {
    let mut limits: Vec<(String, String)> = [
        ("__STDC_HOSTED__", "1"),
        ("CHAR_BIT", "8"),
        ("MB_LEN_MAX", "5"),
        ("CHAR_MIN", "(-128)"),
        ("CHAR_MAX", "127"),
        ("SCHAR_MIN", "(-128)"),
        ("SCHAR_MAX", "127"),
        ("UCHAR_MAX", "255"),
        ("SHRT_MIN", "(-32768)"),
        ("SHRT_MAX", "32767"),
        ("USHRT_MAX", "65535"),
        ("WCHAR_MIN", "0"),
        ("WCHAR_MAX", "65535"),
        ("BOOL_WIDTH", "1"),
        ("FLT_RADIX", "2"),
        ("FLT_ROUNDS", "1"),
        ("FLT_EVAL_METHOD", "0"),
        ("DECIMAL_DIG", "17"),
    ]
    .iter()
    .map(|(name, value)| (name.to_string(), value.to_string()))
    .collect();
    for (names, width) in [
        ("CHAR SCHAR UCHAR", 8),
        ("SHRT USHRT WCHAR", 16),
        ("INT UINT LONG ULONG", 32),
        ("LLONG ULLONG PTRDIFF SIZE", 64),
    ] {
        limits.extend(names.split(' ').map(|name| (format!("{name}_WIDTH"), width.to_string())));
    }
    // Writing the magnitude of the signed minimum directly would make it unsigned.
    for (name, unsigned, width) in
        [("INT", "UINT", 32), ("LONG", "ULONG", 32), ("LLONG", "ULLONG", 64), ("PTRDIFF", "SIZE", 64)]
    {
        let suffix = if width == 64 { "LL" } else { "" };
        let high = format!("{}{suffix}", (1u128 << (width - 1)) - 1);
        limits.push((format!("{name}_MIN"), format!("(-{high} - 1)")));
        limits.push((format!("{name}_MAX"), high));
        limits.push((format!("{unsigned}_MAX"), format!("{}U{suffix}", (1u128 << width) - 1)));
    }
    let suffixes =
        "DECIMAL_DIG DIG MANT_DIG MIN_EXP MIN_10_EXP MAX_EXP MAX_10_EXP HAS_SUBNORM MIN TRUE_MIN MAX EPSILON";
    let single = "9 6 24 (-125) (-37) 128 38 1 0x1p-126f 0x1p-149f 0x1.fffffep+127f 0x1p-23f";
    let double = "17 15 53 (-1021) (-307) 1024 308 1 0x1p-1022 0x1p-1074 0x1.fffffffffffffp+1023 0x1p-52";
    for (prefix, values) in [("FLT_", single), ("DBL_", double), ("LDBL_", double)] {
        let named = suffixes.split(' ').zip(values.split(' '));
        limits.extend(named.map(|(suffix, value)| (format!("{prefix}{suffix}"), value.to_string())));
    }
    limits
}

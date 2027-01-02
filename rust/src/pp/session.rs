use super::condition::pp_condition;
use super::directive::{self, Fault};
use super::input::{input_error, input_key, input_line, input_name, input_read, Resolver};
use super::lines::{next_event, pps_quote_end, Lines, QuoteEnd};
use super::macro_use;
use super::macros::PpMacros;
use super::text::{prefix, repr};
use super::token::{count_newlines, id_end, is_id, is_id_start, ppm_scan, PPM_TOKEN_LIMIT};
use super::PpError;
use crate::base::{
    char_count, has_entry_point, is_word_char, Finding, HashMap, HashSet, IncludedFile, LintInputError, Unit, IDENT,
    KEYWORDS,
};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::rc::Rc;

pub(super) const PPS_INPUT_LIMIT: usize = 32 * 1024 * 1024;
const PPS_OUTPUT_LIMIT: i64 = 16 * 1024 * 1024;
const PPS_LINE_LIMIT: i64 = 500_000;
const PPS_INCLUDE_LIMIT: usize = 16384;

fn is_pps_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\x0b' | '\x0c')
}

fn pps_identifier<'t>(text: &'t str, directive: &str) -> Result<&'t str, PpError> {
    if is_id(text) {
        Ok(text)
    } else {
        Err(PpError::directive(Fault::Identifier, format!("#{directive} expects one macro name")))
    }
}

fn pps_location(text: &str, current: &Rc<str>) -> Result<(Rc<str>, i64), PpError> {
    let malformed = |fault| PpError::directive(fault, "expected #line N [\"file\"] with decimal N in 1..2147483647");
    let bytes = text.as_bytes();
    let separates = |i: usize| bytes[i] == b'\'' && i > 0 && bytes.get(i + 1).is_some_and(u8::is_ascii_digit);
    let end = (0..bytes.len()).find(|&i| !bytes[i].is_ascii_digit() && !separates(i)).unwrap_or(bytes.len());
    let (number, rest) = text.split_at(end);
    let named = rest.trim_start_matches(is_pps_space);
    let name = if rest.is_empty() {
        None
    } else {
        let quoted = named.strip_prefix('"').and_then(|name| name.strip_suffix('"'));
        Some(quoted.filter(|name| !name.contains(['"', '\r', '\n'])).ok_or_else(|| malformed(Fault::Location))?)
    };
    let number = number.replace('\'', "");
    let digits = number.trim_start_matches('0');
    let line = if digits.len() <= 10 { digits.parse::<i64>().ok() } else { None };
    let line = line.filter(|&line| line <= 2_147_483_647).ok_or_else(|| malformed(Fault::Range))?;
    let name = name.map(|name| name.strip_suffix("\\\\").unwrap_or(name)).filter(|name| !name.is_empty());
    let name: Rc<str> = name.map_or_else(|| Rc::clone(current), Rc::from);
    if char_count(&name) > 4096 || name.ends_with('\\') {
        return Err(PpError::new("unsupported #line filename"));
    }
    Ok((name, line))
}

struct Condition {
    parent: bool,
    taken: bool,
    saw_else: bool,
    is_open: bool,
    guard: Option<(String, usize)>,
    name: Rc<str>,
    line: i64,
}

struct Snapshot {
    name: Rc<str>,
    raw: Rc<str>,
    chars: usize,
    lines: i64,
    include_count: usize,
    once: bool,
    active: u32,
}

struct Child {
    path: PathBuf,
    name: Rc<str>,
    line: i64,
}

struct Frame {
    file: usize,
    path: Option<PathBuf>,
    raw: Rc<str>,
    lines: Lines,
    name: Rc<str>,
    line: i64,
    pending: String,
    offsets: Vec<usize>,
    size: usize,
    start: i64,
    depth: i64,
    block_start: Option<(Rc<str>, i64)>,
    after_include: Option<i64>,
}

#[derive(Default)]
pub struct OpenBranches {
    pub lines: Vec<(usize, usize)>,
    /// Lines with a macro that the including file may define in another way.
    pub uses: Vec<usize>,
    pub skipped: HashSet<String>,
    pub gaps: Vec<usize>,
}

impl OpenBranches {
    pub fn holds(&self, line: usize) -> bool {
        let next = self.lines.partition_point(|&(first, _)| first <= line);
        next > 0 && line < self.lines[next - 1].1 || self.uses.binary_search(&line).is_ok()
    }
}

fn guard_name<'t>(op: &str, arg: &'t str) -> Option<&'t str> {
    let name = match op {
        "ifndef" => arg,
        "if" => arg.strip_prefix('!')?.trim_start_matches(is_pps_space).strip_prefix("defined")?,
        _ => return None,
    };
    Some(name.trim_matches(|c| is_pps_space(c) || matches!(c, '(' | ')'))).filter(|name| is_id(name))
}

fn has_entry(text: &str) -> bool {
    Unit::new(text, "").map_or(true, |unit| has_entry_point(&unit))
}

#[derive(Default)]
pub(super) struct Direct {
    pub literals: bool,
    pub conditions: bool,
    pub arity: bool,
    pub definitions: bool,
    pub findings: Vec<Finding>,
}

pub(super) struct Session<'s> {
    root: Option<PathBuf>,
    macros: &'s mut PpMacros,
    warnings: &'s mut Vec<String>,
    direct: &'s mut Direct,
    files: Vec<Snapshot>,
    by_key: HashMap<Option<OsString>, usize>,
    // Both go on across the ends of files: an included file may open what another one closes.
    conditions: Vec<Condition>,
    active: bool,
    output: String,
    remaining: i64,
    work: i64,
    lines: i64,
    includes: usize,
    resolver: Resolver,
    may_be_part: bool,
    settled: HashMap<String, bool>,
    loose: HashSet<String>,
    branches: OpenBranches,
    open_since: Option<usize>,
    counted: (usize, usize),
    late: Option<(LintInputError, usize)>,
}

struct Pragma<'t> {
    text: &'t str,
    end: usize,
}

fn pragma_operand(text: &str, at: usize) -> Option<Pragma<'_>> {
    let bytes = text.as_bytes();
    let skip = |mut at: usize| {
        while matches!(bytes.get(at), Some(b'\t'..=b'\r' | b' ')) {
            at += 1;
        }
        at
    };
    let expect = |at: usize, byte: u8| (bytes.get(at) == Some(&byte)).then_some(at + 1);
    let quote = skip(expect(skip(at), b'(')?);
    let start = expect(quote + usize::from(bytes.get(quote) == Some(&b'L')), b'"')?;
    let mut end = start;
    while *bytes.get(end)? != b'"' {
        if bytes[end] == b'\\' {
            end += 1;
        }
        if *bytes.get(end)? == b'\n' {
            return None;
        }
        end += 1;
    }
    Some(Pragma { text: &text[start..end], end: expect(skip(end + 1), b')')? })
}

fn unescape(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(c) = chars.next() {
        out.push(match chars.next_if(|&next| c == '\\' && matches!(next, '"' | '\\')) {
            Some(next) => next,
            None => c,
        });
    }
    out
}

struct Place<'p> {
    name: &'p str,
    line: i64,
}

impl<'s> Session<'s> {
    pub fn new(
        root: Option<PathBuf>,
        macros: &'s mut PpMacros,
        warnings: &'s mut Vec<String>,
        may_be_part: bool,
        direct: &'s mut Direct,
    ) -> Self {
        Session {
            root,
            macros,
            warnings,
            direct,
            files: Vec::new(),
            by_key: HashMap::default(),
            conditions: Vec::new(),
            active: true,
            output: String::new(),
            remaining: PPS_OUTPUT_LIMIT,
            work: PPS_INPUT_LIMIT as i64,
            lines: PPS_LINE_LIMIT,
            includes: 0,
            resolver: Resolver::default(),
            may_be_part,
            settled: HashMap::default(),
            loose: HashSet::default(),
            branches: OpenBranches::default(),
            open_since: None,
            counted: (0, 0),
            late: None,
        }
    }

    fn is_open_name(&self, name: &str) -> bool {
        self.settled.get(name).map_or_else(|| !self.macros.defined(name), |is_settled| !is_settled)
    }

    fn is_open(&self) -> bool {
        self.may_be_part && self.conditions.last().is_some_and(|top| top.is_open)
    }

    fn row(&mut self) -> usize {
        let (from, before) = self.counted;
        let now = before + count_newlines(&self.output[from..]) as usize;
        self.counted = (self.output.len(), now);
        now
    }

    fn mark_uses(&mut self, text: &str) {
        if self.loose.is_empty() {
            return;
        }
        let (row, mut last, mut from) = (self.row(), 0, 0);
        for word in IDENT.find_iter(text).filter(|word| self.loose.contains(word.as_str())) {
            last += count_newlines(&text[from..word.start()]) as usize;
            from = word.start();
            if self.branches.uses.last() != Some(&(row + last)) {
                self.branches.uses.push(row + last);
            }
        }
    }

    fn mark_branch(&mut self) {
        let now = self.row();
        match (self.open_since, self.active && self.is_open()) {
            (None, true) => self.open_since = Some(now),
            (Some(since), false) => {
                self.branches.lines.push((since, now));
                self.open_since = None;
            }
            _ => {}
        }
    }

    fn settle(&mut self, op: &str, arg: &str) {
        if !self.may_be_part {
            return;
        }
        let name = &arg[..id_end(arg.as_bytes(), 0)];
        let parent = self.conditions.len().checked_sub(2).is_some_and(|up| self.conditions[up].is_open);
        let guard = self.conditions.last_mut().filter(|top| {
            let guards = |(guard, at): &(String, usize)| guard == name && self.output[*at..].trim().is_empty();
            op == "define" && top.guard.as_ref().is_some_and(guards)
        });
        let is_settled = match guard {
            Some(top) => {
                top.is_open = parent;
                !parent && arg.len() == name.len()
            }
            None => !self.is_open(),
        };
        self.settled.insert(name.to_string(), is_settled);
        let body = &arg[name.len()..];
        if op == "define"
            && (!is_settled && !body.is_empty() || IDENT.find_iter(body).any(|m| self.loose.contains(m.as_str())))
        {
            self.loose.insert(name.to_string());
        } else {
            self.loose.remove(name);
        }
        self.mark_branch();
    }

    fn put_off(&mut self, at: Place, message: &str) -> Result<(), PpError> {
        if self.late.is_none() {
            let error = LintInputError::new(format!("{}:{}", at.name, at.line), message);
            self.late = Some((error, self.warnings.len()));
        }
        self.warn(at, message)
    }

    fn holds(&mut self, arg: &str, splices: &[usize], at: Place) -> Result<(bool, bool), PpError> {
        let mut read = Vec::new();
        let value = pp_condition(arg, self.macros, splices, at.name, at.line, &mut read);
        let is_open = self.may_be_part && read.iter().any(|name| self.is_open_name(name));
        match value {
            Err(PpError::Value { message, line, .. }) if is_open => {
                self.put_off(Place { line: line.unwrap_or(at.line), ..at }, &message)?;
                Ok((false, true))
            }
            value => Ok((value?, is_open)),
        }
    }

    fn emit(&mut self, text: &str) -> Result<(), PpError> {
        self.remaining -= char_count(text) as i64;
        if self.remaining < 0 {
            return Err(PpError::new("preprocessor output limit exceeded"));
        }
        self.output.push_str(text);
        Ok(())
    }

    fn emit_lines(&mut self, count: i64) -> Result<(), PpError> {
        self.remaining -= count.max(0);
        if self.remaining < 0 {
            return Err(PpError::new("preprocessor output limit exceeded"));
        }
        self.output.extend(std::iter::repeat_n('\n', count.max(0) as usize));
        Ok(())
    }

    fn warn(&mut self, at: Place, message: &str) -> Result<(), PpError> {
        if self.warnings.len() >= 4096 {
            return Err(PpError::new("preprocessor warning limit exceeded"));
        }
        self.warnings.push(format!("{}:{}: {message}", at.name, at.line));
        Ok(())
    }

    fn pragma(&mut self, arg: &str, file: usize, at: Place) -> Result<(), PpError> {
        let after = arg.trim_start_matches(is_pps_space).strip_prefix("once");
        if after.is_some_and(|after| !after.starts_with(is_word_char)) {
            self.files[file].once = true;
            return Ok(());
        }
        self.warn(at, &format!("ignored unsupported #pragma {arg}"))
    }

    fn code(
        &mut self,
        text: &str,
        splices: &[usize],
        file: usize,
        at: Place,
        include_line: Option<i64>,
    ) -> Result<(), PpError> {
        let Place { name, line } = at;
        if splices.is_empty() && self.macros.leaves_unchanged(text) {
            let chars = char_count(text) as i64;
            if chars > self.remaining {
                return Err(input_error(name, line, "preprocessor output limit exceeded"));
            }
            self.remaining -= chars;
            self.output.push_str(text);
            return Ok(());
        }
        let located = |error| match error {
            PpError::Value { message, line: at, .. } => match include_line {
                Some(at) if message.contains("unterminated call to macro") => {
                    input_error(name, at, "#include inside macro arguments")
                }
                _ => input_error(name, at.unwrap_or(line), message),
            },
            error => error,
        };
        let scanned = ppm_scan(text, line, PPM_TOKEN_LIMIT, splices).map_err(located)?;
        if self.direct.literals && file == 0 && line == 1 && splices.is_empty() {
            let raw = &*self.files[0].raw;
            if text == raw || text.strip_suffix('\n') == Some(raw) {
                if let Some(finding) = super::lexical::diagnose(text, name, self.macros, &scanned.0) {
                    self.direct.findings.push(finding);
                    return self.emit(text);
                }
            }
        }
        self.mark_uses(text);
        let expanded = match self.macros.expand_scanned(text, name, line, false, splices, scanned) {
            Ok(expanded) => expanded,
            Err(error) => {
                if file == 0 && self.conditions.is_empty() && splices.is_empty() && include_line.is_none() {
                    let raw = &self.files[0].raw;
                    if let Some(finding) = macro_use::invocation(&error, raw, text, name, self.macros, self.direct) {
                        self.direct.findings.push(finding);
                        return self.emit(text);
                    }
                }
                return Err(located(error));
            }
        };
        if char_count(&expanded) as i64 > self.remaining {
            return Err(input_error(name, line, "preprocessor output limit exceeded"));
        }
        let (mut at, mut left, mut here) = (0, 0, line);
        while let Some((start, end)) = next_event::<false>(&expanded, at) {
            at = end;
            let token = &expanded[start..end];
            let place = |left: usize| here + count_newlines(&expanded[left..start]);
            match token.as_bytes()[token.len() - 1] {
                b'"' | b'\'' => {
                    let result = match pps_quote_end(&expanded, start, end) {
                        Ok(QuoteEnd::At(end)) => Ok(end),
                        Ok(QuoteEnd::Open(_)) => Err("unterminated raw string literal"),
                        Err(message) => Err(message),
                    };
                    at = result.map_err(|message| input_error(name, place(left), message))?;
                }
                _ if token.len() > 4096 && char_count(token) > 4096 && token.contains('\'') => {
                    let message = "digit-separated number exceeds token size limit";
                    return Err(input_error(name, place(left), message));
                }
                _ if token == "_Pragma" => {
                    here = place(left);
                    let operand = pragma_operand(&expanded, at)
                        .ok_or_else(|| input_error(name, here, "expected _Pragma(\"text\")"))?;
                    self.pragma(&unescape(operand.text), file, Place { name, line: here })?;
                    self.emit(&expanded[left..start])?;
                    let breaks = count_newlines(&expanded[at..operand.end]);
                    self.emit(" ")?;
                    self.emit_lines(breaks)?;
                    here += breaks;
                    at = operand.end;
                    left = at;
                }
                b'#' | b'$' | b'`' | b'@' | b'\\' | b'/' | b'*' => {
                    let message = format!("unexpected token {} after macro expansion", repr(token));
                    return Err(input_error(name, place(left), message));
                }
                _ => {}
            }
        }
        self.emit(&expanded[left..])?;
        let closed = expanded.ends_with('\n');
        if !closed {
            self.emit_lines(1)?;
        }
        let span = count_newlines(text) + splices.len() as i64;
        let delta = span - count_newlines(&expanded) - i64::from(!closed);
        if delta > 0 {
            self.emit_lines(delta)?;
        } else if delta < 0 {
            self.emit(&input_line(line + span, name))?;
        }
        Ok(())
    }

    fn include(&mut self, arg: &str, frame: &Frame, splices: &[usize]) -> Result<PathBuf, PpError> {
        let Some(root) = self.root.clone() else {
            return Err(PpError::new("standalone input contains a live #include directive"));
        };
        let (name, line) = (&*frame.name, frame.line);
        let expanded;
        let mut arg = arg;
        if !arg.starts_with(['"', '<']) {
            expanded = self.macros.expand(arg, name, line, true, splices)?;
            arg = expanded.trim_matches(is_pps_space);
        }
        let close = match arg.as_bytes().first() {
            Some(b'"') => '"',
            Some(b'<') => '>',
            _ => '\n',
        };
        let end = arg.get(1..).and_then(|rest| rest.find([close, '\n'])).map(|at| at + 1);
        let end = end
            .filter(|&end| end > 1 && close != '\n' && !arg[end..].starts_with('\n'))
            .ok_or_else(|| PpError::new("expected #include \"file\" or <file> after macro expansion"))?;
        if !arg[end + 1..].trim_matches(is_pps_space).is_empty() {
            self.warn(Place { name, line }, "extra tokens at end of #include directive")?;
        }
        let target = arg[1..end].replace('\\', "/");
        if target.starts_with('/') || target.contains(':') || char_count(&target) > 4096 {
            return Err(PpError::new("#include path must be relative and at most 4096 characters"));
        }
        self.includes += 1;
        if self.includes > PPS_INCLUDE_LIMIT {
            return Err(PpError::new("include count limit exceeded"));
        }
        let parent = frame.path.as_deref().filter(|_| close == '"').and_then(Path::parent);
        self.resolver.resolve(&target, parent.unwrap_or(&root), &root, name, line)
    }

    fn condition(&mut self, frame: &Frame, op: &str, arg: &str, splices: &[usize]) -> Result<bool, PpError> {
        let (name, line) = (Rc::clone(&frame.name), frame.line);
        if matches!(op, "if" | "ifdef" | "ifndef") {
            if self.conditions.len() >= 4096 {
                return Err(PpError::new("conditional nesting limit exceeded"));
            }
            let parent = self.active;
            let (taken, is_open) = match op {
                _ if !parent => (false, false),
                "if" => self.holds(arg, splices, Place { name: &name, line })?,
                _ => {
                    let macro_name = pps_identifier(arg, op)?;
                    (self.macros.defined(macro_name) == (op == "ifdef"), self.is_open_name(macro_name))
                }
            };
            let is_open = is_open || self.is_open();
            let guard = guard_name(op, arg).map(|name| (name.to_string(), self.output.len()));
            self.conditions.push(Condition { parent, taken, saw_else: false, is_open, guard, name, line });
            return Ok(taken);
        }
        let Some(mut top) = self.conditions.pop() else {
            return Err(PpError::directive(Fault::Unmatched, format!("unmatched #{op}")));
        };
        if top.parent && op != "elif" && !arg.is_empty() {
            self.warn(Place { name: &name, line }, &format!("extra tokens at end of #{op} directive"))?;
        }
        if op == "endif" {
            return Ok(top.parent);
        }
        if top.saw_else {
            return Err(PpError::directive(Fault::AfterElse, format!("#{op} after #else")));
        }
        let mut take = top.parent && !top.taken;
        if take && op == "elif" {
            let (holds, is_open) = self.holds(arg, splices, Place { name: &name, line })?;
            take = holds;
            top.is_open |= is_open;
        }
        top.taken |= take;
        top.saw_else = op == "else";
        self.conditions.push(top);
        Ok(take)
    }

    fn flush(&mut self, frame: &mut Frame, include_line: Option<i64>) -> Result<(), PpError> {
        if frame.pending.is_empty() {
            return Ok(());
        }
        let at = Place { name: &frame.name, line: frame.start };
        self.code(&frame.pending, &frame.offsets, frame.file, at, include_line)?;
        frame.pending.clear();
        frame.offsets.clear();
        frame.size = 0;
        Ok(())
    }

    fn reject(&mut self, frame: &mut Frame, op: &str, arg: &str, error: PpError) -> Result<i64, PpError> {
        let found = match &error {
            PpError::Definition(issue) => {
                issue.diagnose(&frame.raw, &frame.name, frame.line, arg, self.macros).map(|finding| (finding, 0))
            }
            PpError::Value { fault: Some(Fault::Redefinition), message, .. } => {
                macro_use::redefinition(&frame.raw, &frame.name, frame.line, self.macros, message)
                    .map(|finding| (finding, 0))
            }
            _ => directive::diagnose(&error, &frame.raw, &frame.name, frame.line, op, arg, self.macros),
        };
        let Some((finding, extra)) = found else { return Err(error) };
        for _ in 0..extra {
            if frame.lines.next(&frame.raw).is_none() {
                return Err(error);
            }
        }
        self.direct.findings.push(finding);
        Ok(extra)
    }

    fn step(&mut self, frame: &mut Frame, is_entry: bool) -> Result<Option<Child>, PpError> {
        if let Some(span) = frame.after_include.take() {
            frame.line += span;
            self.emit(&input_line(frame.line, &frame.name))?;
        }
        let raw = Rc::clone(&frame.raw);
        while let Some(line) = frame.lines.next(&raw) {
            match line.block {
                None => frame.block_start = None,
                Some(at) if at >= 0 => frame.block_start = Some((Rc::clone(&frame.name), frame.line + at)),
                Some(_) => {}
            }
            let text: &str = &line.text;
            let (mut span, mut issue) = (line.span, line.issue);
            let view = text.trim_matches(is_pps_space);
            if !view.starts_with('#') {
                if self.active {
                    if let Some((at, message)) = issue {
                        return Err(input_error(&frame.name, frame.line + at, message));
                    }
                    if frame.pending.is_empty() {
                        frame.start = frame.line;
                    }
                    frame.offsets.extend(line.splices.iter().map(|at| frame.pending.len() + at));
                    frame.pending.push_str(text);
                    frame.pending.push('\n');
                    frame.depth = (frame.depth + line.balance).max(0);
                    frame.size += char_count(text) + 1;
                    // A function-like macro may take its '(' on the following line.
                    if frame.size >= 16384 && frame.depth == 0 && view.ends_with([';', '{', '}']) {
                        self.flush(frame, None)?;
                    }
                } else {
                    if self.is_open() {
                        let names = IDENT.find_iter(text).map(|name| name.as_str());
                        let names = names.filter(|name| !KEYWORDS.contains(name)).map(str::to_string);
                        self.branches.skipped.extend(names);
                        let row = self.row();
                        self.branches.gaps.push(row);
                    }
                    self.emit_lines(span)?;
                }
                frame.line += span;
                continue;
            }
            let body = view[1..].trim_start_matches(is_pps_space);
            let named = body.bytes().next().is_some_and(is_id_start);
            let op = &body[..if named { id_end(body.as_bytes(), 0) } else { 0 }];
            let arg = body[op.len()..].trim_start_matches(is_pps_space);
            let indent = text.len() - text.trim_start_matches(is_pps_space).len();
            let lead = line.splices.partition_point(|&at| at <= indent);
            let mut held = false;
            if !frame.pending.is_empty() {
                let include_line = (op == "include").then_some(frame.line + lead as i64);
                let flushed = self.flush(frame, include_line);
                held = matches!(op, "define" | "undef")
                    && matches!(&flushed, Err(PpError::Input(error)) if error.reason.contains("unterminated call to macro"));
                if !held {
                    flushed?;
                    frame.depth = 0;
                }
            }
            if held {
                frame.pending.extend(std::iter::repeat_n('\n', span as usize));
                frame.size += span as usize;
                frame.line += span;
            } else if lead > 0 {
                self.emit_lines(lead as i64)?;
                frame.line += lead as i64;
                span -= lead as i64;
                issue = issue.map(|(at, message)| (at - lead as i64, message));
            }
            let skip = text.trim_end_matches(is_pps_space).len() - arg.len();
            let splices: Vec<usize> = line.splices[lead..].iter().map(|at| at.saturating_sub(skip)).collect();
            let physical = is_entry && !held && span == 1 && issue.is_none();
            let direct = physical && self.active && self.conditions.is_empty();
            if matches!(op, "if" | "ifdef" | "ifndef" | "elif" | "else" | "endif") {
                let branch = physical
                    && matches!(op, "elif" | "else")
                    && matches!(self.conditions.as_slice(), [top] if top.parent && !top.is_open);
                match self.condition(frame, op, arg, &splices) {
                    Ok(active) => self.active = active,
                    Err(error) if self.direct.conditions && (direct || branch) && self.conditions.is_empty() => {
                        span += self.reject(frame, op, arg, error)?;
                        self.active = true;
                    }
                    Err(error) => return Err(error),
                }
                self.mark_branch();
            } else if self.active && !body.is_empty() {
                if let Some((at, message)) = issue.filter(|_| !matches!(op, "warning" | "error" | "include" | "pragma"))
                {
                    return Err(input_error(&frame.name, frame.line + at, message));
                }
                let name = Rc::clone(&frame.name);
                let place = Place { name: &name, line: frame.line };
                match op {
                    "define" => match self.macros.define(arg, frame.line, &splices) {
                        Ok(()) => self.settle(op, arg),
                        Err(error) if direct && self.direct.definitions => {
                            span += self.reject(frame, op, arg, error)?
                        }
                        Err(error) => return Err(error),
                    },
                    "undef" if arg.is_empty() || is_id(arg) => match pps_identifier(arg, op) {
                        Ok(word) => {
                            self.macros.undef(word)?;
                            self.settle(op, arg);
                        }
                        Err(error) if direct && self.direct.definitions => {
                            span += self.reject(frame, op, arg, error)?
                        }
                        Err(error) => return Err(error),
                    },
                    "undef" => {}
                    "include" => {
                        let path = self.include(arg, frame, &splices)?;
                        frame.after_include = Some(span);
                        return Ok(Some(Child { path, name, line: frame.line }));
                    }
                    "line" => {
                        let payload = self.macros.expand(arg, &name, frame.line, true, &splices)?;
                        match pps_location(payload.trim_matches(is_pps_space), &name) {
                            Ok(location) => {
                                (frame.name, frame.line) = location;
                                self.emit(&input_line(frame.line, &frame.name))?;
                                continue;
                            }
                            Err(error) if direct && self.direct.definitions && payload == arg => {
                                span += self.reject(frame, op, arg, error)?;
                            }
                            Err(error) => return Err(error),
                        }
                    }
                    "pragma" => self.pragma(arg, frame.file, place)?,
                    "warning" => self.warn(place, &format!("#warning {arg}"))?,
                    "error" if self.is_open() => self.put_off(place, &format!("#error {arg}"))?,
                    "error" => return Err(PpError::new(format!("#error {arg}"))),
                    _ => {
                        let shown = if op.is_empty() { prefix(body, 32) } else { op };
                        return Err(PpError::new(format!("unknown preprocessor directive #{shown}")));
                    }
                }
            }
            if held {
                continue;
            }
            self.emit_lines(span)?;
            frame.line += span;
        }
        if let Some((name, line)) = frame.block_start.as_ref().filter(|_| is_entry) {
            return Err(input_error(name, *line, "unterminated block comment"));
        }
        self.flush(frame, None)?;
        if let Some(open) = self.conditions.last().filter(|_| is_entry) {
            return Err(input_error(&open.name, open.line, "unterminated conditional; expected #endif"));
        }
        Ok(None)
    }

    fn load(
        &mut self,
        path: Option<&Path>,
        given: Option<(&str, Option<String>)>,
        what: &str,
    ) -> Result<usize, PpError> {
        let key = path.map(input_key);
        if let Some(&file) = self.by_key.get(&key) {
            return Ok(file);
        }
        let empty = PathBuf::new();
        let (name, text) = match given {
            Some((name, text)) => (name.to_string(), text),
            None => {
                let root = self.root.as_deref().unwrap_or(&empty);
                (input_name(path.unwrap_or(&empty), root).map_err(PpError::Input)?, None)
            }
        };
        if name.is_empty() || char_count(&name) > 4096 || name.contains(['\r', '\n', '"', '\0']) || name.ends_with('\\')
        {
            return Err(PpError::new("path cannot be represented in a #line directive"));
        }
        let text = match (text, path) {
            (Some(text), _) => text,
            (None, Some(path)) => input_read(path, what, &name)?,
            (None, None) => String::new(),
        };
        let file = self.files.len();
        self.by_key.insert(key, file);
        self.files.push(Snapshot {
            name: name.into(),
            chars: char_count(&text),
            lines: count_newlines(&text) + 1,
            raw: text.into(),
            include_count: 0,
            once: false,
            active: 0,
        });
        Ok(file)
    }

    fn open(
        &mut self,
        frames: &mut Vec<Frame>,
        path: Option<PathBuf>,
        given: Option<(&str, Option<String>)>,
        what: &str,
        origin: Place,
    ) -> Result<(), PpError> {
        let file = self.load(path.as_deref(), given, what)?;
        let snap = &mut self.files[file];
        snap.include_count += usize::from(!frames.is_empty());
        if snap.once {
            return Ok(());
        }
        if snap.active >= 2 {
            let message = format!("include cycle: {} is already being included", repr(&snap.name));
            return Err(input_error(origin.name, origin.line, message));
        }
        if frames.len() >= 2048 {
            return Err(input_error(origin.name, origin.line, "include depth limit exceeded"));
        }
        self.work -= snap.chars as i64;
        self.lines -= snap.lines;
        if self.work < 0 || self.lines < 0 {
            return Err(input_error(origin.name, origin.line, "preprocessor input work limit exceeded"));
        }
        snap.active += 1;
        let name = Rc::clone(&snap.name);
        frames.push(Frame {
            file,
            path,
            raw: Rc::clone(&snap.raw),
            lines: Lines::default(),
            name: Rc::clone(&name),
            line: 1,
            pending: String::new(),
            offsets: Vec::new(),
            size: 0,
            start: 0,
            depth: 0,
            block_start: None,
            after_include: None,
        });
        self.emit(&input_line(1, &name))
    }

    pub fn run(
        mut self,
        path: Option<PathBuf>,
        name: &str,
        text: Option<String>,
        what: &str,
    ) -> Result<(String, Vec<IncludedFile>, OpenBranches), LintInputError> {
        let result = self.read(path, name, text, what);
        if let Some((error, count)) = self.late.take() {
            let is_program = match &result {
                Ok(()) => has_entry(&self.output) || self.branches.skipped.contains("main"),
                Err(_) => self.files.iter().any(|file| has_entry(&file.raw)),
            };
            if is_program {
                self.warnings.truncate(count);
                return Err(error);
            }
        }
        result?;
        let flags = self.files.iter().enumerate().map(|(i, snap)| IncludedFile {
            name: snap.name.to_string(),
            is_entry: i == 0,
            has_pragma: snap.once,
            count: snap.include_count,
        });
        Ok((std::mem::take(&mut self.output), flags.collect(), std::mem::take(&mut self.branches)))
    }

    fn read(
        &mut self,
        path: Option<PathBuf>,
        name: &str,
        text: Option<String>,
        what: &str,
    ) -> Result<(), LintInputError> {
        let mut frames = Vec::new();
        let opened = self.open(&mut frames, path, Some((name, text)), what, Place { name, line: 1 });
        opened.map_err(|error| error.located(name, 1))?;
        loop {
            let is_entry = frames.len() == 1;
            let Some(frame) = frames.last_mut() else { break };
            let child = self.step(frame, is_entry).map_err(|error| error.located(&frame.name, frame.line))?;
            match child {
                None => {
                    self.files[frame.file].active -= 1;
                    let block = frame.block_start.take();
                    frames.pop();
                    if let Some((includer, block)) = frames.last_mut().zip(block) {
                        includer.lines.in_block = true;
                        includer.block_start = Some(block);
                    }
                }
                Some(child) => {
                    let origin = Place { name: &child.name, line: child.line };
                    self.open(&mut frames, Some(child.path), None, "included source", origin)
                        .map_err(|error| error.located(&child.name, child.line))?;
                }
            }
        }
        Ok(())
    }
}

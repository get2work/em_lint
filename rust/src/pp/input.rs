use super::macros::{pp_predefines, PpMacros};
use super::paths::{self, strerror};
use super::session::{Direct, OpenBranches, Session, PPS_INPUT_LIMIT};
use super::text::repr;
use super::token::is_id;
use super::PpError;
use crate::base::{
    char_count, trim_space, Finding, HashMap, IncludedFile, LintInputError, State, Unit, UnitError, LINE_MARK,
    PRAGMA_ONCE,
};
use std::ffi::OsString;
use std::fs::File;
use std::io::{ErrorKind, Read};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Default)]
pub struct Source<'a> {
    pub bundle: Option<&'a Path>,
    pub entry: Option<&'a Path>,
    pub root: Option<&'a Path>,
    pub text: Option<&'a str>,
}

pub(super) fn input_error(name: &str, line: i64, message: impl Into<String>) -> PpError {
    PpError::Input(LintInputError::new(format!("{name}:{line}"), message))
}

fn shown(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

pub fn input_path(value: &Path) -> Result<PathBuf, LintInputError> {
    paths::input_path(value).map_err(|error| LintInputError::new(shown(value), format!("invalid path: {error}")))
}

pub(super) fn input_key(path: &Path) -> OsString {
    paths::file_name_key(path)
}

pub(super) fn input_name(path: &Path, root: &Path) -> Result<String, LintInputError> {
    let name = paths::relpath(path, root).unwrap_or_else(|| file_name(path));
    let name = name.replace('\\', "/");
    if name.is_empty() || name.contains(['\r', '\n', '"']) {
        return Err(LintInputError::new(shown(path), "path cannot be represented in a #line directive"));
    }
    Ok(name)
}

fn file_name(path: &Path) -> String {
    path.file_name().map_or(String::new(), |name| name.to_string_lossy().into_owned())
}

fn input_normalize(raw: String, source: impl FnOnce() -> String, what: &str) -> Result<String, LintInputError> {
    if memchr::memchr(0, raw.as_bytes()).is_some() {
        let reason = format!("{what} contains an embedded NUL; expected UTF-8 text (UTF-16 input is not supported)");
        return Err(LintInputError::new(source(), reason));
    }
    let raw = if memchr::memmem::find(raw.as_bytes(), b"R\"\"(").is_some() { plain_raw_strings(&raw) } else { raw };
    if memchr::memchr(b'\r', raw.as_bytes()).is_none() {
        return Ok(raw);
    }
    Ok(raw.replace("\r\n", "\n").replace('\r', "\n"))
}

/// The compiler takes `"` for a delimiter: `R""(x)""` is `R"(x)"`.
fn plain_raw_strings(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(at) = rest.find("R\"\"(") {
        let (before, from) = rest.split_at(at);
        out.push_str(before);
        let own = !before.ends_with(|c: char| c == '"' || c == '_' || c.is_alphanumeric());
        let end = from.find(")\"\"").filter(|&end| own && !from[4..end].contains(")\""));
        let Some(end) = end else {
            out.push_str(&from[..1]);
            rest = &from[1..];
            continue;
        };
        out.push_str("R\"");
        out.push_str(&from[3..=end]);
        out.push('"');
        rest = &from[end + 3..];
    }
    out + rest
}

pub fn decode_utf8_sig(mut data: Vec<u8>) -> Result<String, (usize, &'static str)> {
    if data.starts_with(b"\xef\xbb\xbf") {
        data.drain(..3);
    }
    String::from_utf8(data).map_err(|error| {
        let start = error.utf8_error().valid_up_to();
        let reason = match (error.utf8_error().error_len(), error.as_bytes().get(start)) {
            (None, _) => "unexpected end of data",
            (_, Some(0xc2..=0xf4)) => "invalid continuation byte",
            _ => "invalid start byte",
        };
        (start, reason)
    })
}

pub(super) fn input_read(path: &Path, what: &str, name: &str) -> Result<String, PpError> {
    let fail = |reason: String| input_error(name, 1, reason);
    let file = File::open(path);
    let data = match &file {
        Ok(file) => file.metadata(),
        Err(_) => std::fs::metadata(path),
    };
    let size = match data {
        Ok(data) if data.is_file() => data.len(),
        Err(_) if !std::fs::exists(path).unwrap_or(false) => return Err(fail(format!("{what} does not exist"))),
        _ => return Err(fail(format!("{what} is not a file"))),
    };
    if size > PPS_INPUT_LIMIT as u64 {
        return Err(PpError::new(format!("{what} exceeds input size limit")));
    }
    let mut data = Vec::with_capacity(size as usize);
    file.and_then(|mut file| file.read_to_end(&mut data))
        .map_err(|error| fail(format!("cannot read {what}: {}", strerror(&error))))?;
    let raw = decode_utf8_sig(data)
        .map_err(|(start, reason)| fail(format!("{what} is not valid UTF-8 at byte {start}: {reason}")))?;
    input_normalize(raw, String::new, what).map_err(|error| fail(error.reason))
}

#[derive(Default)]
pub(super) struct Resolver {
    known: HashMap<OsString, Option<PathBuf>>,
    folders: paths::Folders,
}

impl Resolver {
    fn locate(&mut self, path: &Path, has_parent: bool) -> std::io::Result<Option<PathBuf>> {
        let key = paths::text_key(path);
        if let Some(known) = self.known.get(&key) {
            return Ok(known.clone());
        }
        let mut file = self.folders.plain_file(&key);
        if file.is_none() {
            let data = std::fs::metadata(path);
            let found = data.as_ref().is_ok_and(|data| data.is_file());
            let missing = data.is_err_and(|error| error.kind() == ErrorKind::NotFound);
            // Resolving `..` can skip a missing directory.
            if !missing || has_parent {
                file = Some(paths::realpath(path)?).filter(|file| found || file.is_file());
            }
        }
        self.known.insert(key, file.clone());
        Ok(file)
    }

    pub fn resolve(
        &mut self,
        target: &str,
        parent: &Path,
        root: &Path,
        name: &str,
        line: i64,
    ) -> Result<PathBuf, PpError> {
        for base in [parent, root] {
            let path = base.join(target);
            let file = self.locate(&path, target.contains("..")).map_err(|error| {
                let error = paths::os_error(&error, Some(&path));
                input_error(name, line, format!("invalid #include path {}: {error}", repr(target)))
            })?;
            if let Some(file) = file {
                return Ok(file);
            }
        }
        Err(input_error(name, line, format!("include does not resolve: {target}")))
    }
}

pub(super) fn input_line(number: i64, name: &str) -> String {
    format!("#line {number} \"{name}\"\n")
}

fn pps_seed(defines: &[String]) -> Result<PpMacros, LintInputError> {
    let mut macros = PpMacros::new();
    seed(&mut macros, defines).map_err(|error| LintInputError::new("<defines>:1", error.message()))?;
    Ok(macros)
}

fn seed(macros: &mut PpMacros, defines: &[String]) -> Result<(), PpError> {
    for (name, value) in pp_predefines() {
        macros.define(&format!("{name} {value}"), 1, &[])?;
    }
    let malformed = || PpError::new("expected -DNAME[=VALUE]");
    let mut size = 0;
    for (index, definition) in defines.iter().enumerate() {
        if definition.contains(['\r', '\n', '\0']) {
            return Err(malformed());
        }
        size += definition.len();
        if index >= 4096 || size > 1_048_576 {
            return Err(PpError::new("command-line definition limit exceeded"));
        }
        let (name, value) = definition.split_once('=').unwrap_or((definition, "1"));
        if !is_id(name) {
            return Err(malformed());
        }
        macros.define(&format!("{name} {value}"), 1, &[])?;
    }
    Ok(())
}

type Expanded = (String, String, Vec<IncludedFile>, OpenBranches);

pub fn pp_source(source: &Source, defines: &[String], warnings: &mut Vec<String>) -> Result<Expanded, LintInputError> {
    let mut macros = pps_seed(defines)?;
    expand_source(source, &mut macros, warnings, false, &mut Direct::default())
}

fn expand_source(
    source: &Source,
    macros: &mut PpMacros,
    warnings: &mut Vec<String>,
    may_be_part: bool,
    direct: &mut Direct,
) -> Result<Expanded, LintInputError> {
    if let Some(text) = source.text {
        let name = source.entry.map_or("<text>".to_string(), file_name);
        let at = || format!("{name}:1");
        if text.len() > PPS_INPUT_LIMIT && char_count(text) > PPS_INPUT_LIMIT {
            return Err(LintInputError::new(at(), "text input exceeds input size limit"));
        }
        let raw = text.strip_prefix('\u{feff}').unwrap_or(text).to_string();
        let raw = input_normalize(raw, at, "text input")?;
        let session = Session::new(None, macros, warnings, may_be_part, direct);
        let (raw, flags, branches) = session.run(None, &name, Some(raw), "text input")?;
        return Ok((raw, name, flags, branches));
    }
    if let Some(bundle) = source.bundle {
        let path = input_path(bundle)?;
        let name = file_name(&path);
        let session = Session::new(None, macros, warnings, may_be_part, direct);
        let (raw, flags, branches) = session.run(Some(path), &name, None, "bundle")?;
        return Ok((raw, name, flags, branches));
    }
    let Some(entry) = source.entry else {
        return Err(LintInputError::new("<input>", "entry, bundle or text is required"));
    };
    let path = input_path(entry)?;
    let search = match source.root {
        Some(root) => input_path(root)?,
        None => path.parent().unwrap_or(&path).to_path_buf(),
    };
    match std::fs::metadata(&search) {
        Err(_) => return Err(LintInputError::new(shown(&search), "root does not exist")),
        Ok(data) if !data.is_dir() => {
            return Err(LintInputError::new(shown(&search), "root is not a directory"));
        }
        Ok(_) => {}
    }
    let name = input_name(&path, &search)?;
    let session = Session::new(Some(search), macros, warnings, may_be_part, direct);
    let (raw, flags, branches) = session.run(Some(path), &name, None, "entry")?;
    Ok((raw, name, flags, branches))
}

fn input_has_code(unit: &Unit) -> bool {
    (0..unit.line_count()).any(|i| {
        let line = unit.src(i);
        !trim_space(line).is_empty() && !LINE_MARK.is_match(line) && !PRAGMA_ONCE.is_match(line)
    })
}

fn input_unit(
    raw: &str,
    name: &str,
    branches: &OpenBranches,
    warnings: &mut Vec<String>,
) -> Result<Unit, LintInputError> {
    let unit = Unit::new(raw, name).map_err(|error| match error {
        UnitError::Strip(error) => LintInputError::new(name, error.0),
        UnitError::Input(error) => error,
    })?;
    if !input_has_code(&unit) {
        let reason = "source is empty (comments, #line and #pragma once do not select code to check)";
        if branches.skipped.is_empty() || branches.skipped.contains("main") {
            return Err(LintInputError::new(format!("{name}:1"), reason));
        }
        warnings.push(format!("{name}:1: {reason}"));
    }
    Ok(unit)
}

pub fn build(source: &Source, deep: bool, defines: &[String]) -> Result<(Unit, State), LintInputError> {
    prepare(source, deep, defines, &[]).map(|(unit, state, _)| (unit, state))
}

pub(crate) fn prepare(
    source: &Source,
    deep: bool,
    defines: &[String],
    rules: &[&str],
) -> Result<(Unit, State, Vec<Finding>), LintInputError> {
    let mut macros = pps_seed(defines)?;
    let mut warnings = Vec::new();
    let mut direct = Direct {
        literals: defines.is_empty() && rules.contains(&"literal"),
        definitions: defines.is_empty() && rules.contains(&"declaration"),
        conditions: defines.is_empty() && rules.contains(&"constant"),
        arity: defines.is_empty() && rules.contains(&"arity"),
        findings: Vec::new(),
    };
    let (mut raw, name, flags, mut branches) = expand_source(source, &mut macros, &mut warnings, true, &mut direct)?;
    let shown_source = match (source.text, source.bundle.or(source.entry)) {
        (Some(_), _) => source.entry.map_or("<text>".to_string(), shown),
        (None, Some(path)) => shown(&input_path(path)?),
        (None, None) => String::new(),
    };
    if source.text.is_some() || source.bundle.is_some() {
        let frame = input_line(1, &name);
        if raw.starts_with(&frame) {
            raw.drain(..frame.len());
            for (first, end) in &mut branches.lines {
                (*first, *end) = (first.saturating_sub(1), end.saturating_sub(1));
            }
            for row in branches.uses.iter_mut().chain(&mut branches.gaps) {
                *row = row.saturating_sub(1);
            }
        }
    }
    let unit = input_unit(&raw, &name, &branches, &mut warnings)?;
    let mut state = State::default();
    state.entry = name;
    state.source = shown_source;
    state.include_snapshot = flags;
    state.pp_warnings = warnings;
    state.cached(|| branches);
    state.expanded = deep.then_some(raw);
    state.macros = macros.names().map(str::to_string).collect();
    #[cfg(feature = "api")]
    {
        state.api.builtin = Some(crate::api::is_host_name);
    }
    #[cfg(feature = "flow")]
    if direct.findings.is_empty() {
        (state.known, state.file_scope) = crate::base::declarations(&unit);
    }
    Ok((unit, state, direct.findings))
}

pub fn rule_pragma(_unit: &Unit, state: &State) -> Vec<Finding> {
    let message = "no `#pragma once` - a second include of this file compiles it twice";
    let once = state.include_snapshot.iter().filter(|file| !file.is_entry && file.count == 1 && !file.has_pragma);
    once.map(|file| Finding::new("pragma", &file.name, 1, message)).collect()
}

pub fn rule_cycle(_unit: &Unit, state: &State) -> Vec<Finding> {
    state.bundle_errors.iter().map(|error| Finding::new("cycle", &state.entry, 1, error)).collect()
}

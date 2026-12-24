use std::ffi::OsString;
use std::path::{Path, PathBuf};

pub use system::strerror;
pub(super) use system::{file_name_key, os_error, realpath, relpath, text_key, Folders};

pub(super) fn input_path(value: &Path) -> Result<PathBuf, String> {
    let absolute = if value.is_absolute() {
        value.to_path_buf()
    } else {
        std::env::current_dir().map_err(|error| os_error(&error, None))?.join(value)
    };
    realpath(&absolute).map_err(|error| os_error(&error, Some(&absolute)))
}

fn relative(path: &[&str], start: &[&str], separator: &str, same: impl Fn(&str, &str) -> bool) -> String {
    let shared = path.iter().zip(start).take_while(|(a, b)| same(a, b)).count();
    let mut parts = vec![".."; start.len() - shared];
    parts.extend(&path[shared..]);
    if parts.is_empty() {
        ".".to_string()
    } else {
        parts.join(separator)
    }
}

#[cfg(windows)]
mod system {
    use super::*;
    use crate::base::{HashMap, HashSet};
    use crate::pp::pytext::repr;
    use std::ffi::OsStr;
    use std::io;
    use std::os::windows::fs::MetadataExt;

    const VERBATIM: &str = r"\\?\";

    pub fn split_root(path: &str) -> (&str, &str, &str) {
        let bytes = path.as_bytes();
        let separator = |from: usize| path.get(from..).and_then(|rest| rest.find('\\')).map(|at| from + at);
        if bytes.starts_with(br"\\") {
            let unc = path.get(..8).is_some_and(|head| head.eq_ignore_ascii_case(r"\\?\UNC\"));
            let end = separator(if unc { 8 } else { 2 }).and_then(|server| separator(server + 1));
            match end {
                Some(end) => (&path[..end], &path[end..end + 1], &path[end + 1..]),
                None => (path, "", ""),
            }
        } else if bytes.first() == Some(&b'\\') {
            ("", &path[..1], &path[1..])
        } else if bytes.get(1) == Some(&b':') {
            let root = usize::from(bytes.get(2) == Some(&b'\\'));
            (&path[..2], &path[2..2 + root], &path[2 + root..])
        } else {
            ("", "", path)
        }
    }

    pub fn normpath(path: &str) -> String {
        let path = path.replace('/', "\\");
        let (drive, root, rest) = split_root(&path);
        let mut parts: Vec<&str> = Vec::new();
        for part in rest.split('\\') {
            match part {
                "" | "." => {}
                ".." if parts.last().is_some_and(|last| *last != "..") => {
                    parts.pop();
                }
                ".." if parts.is_empty() && !root.is_empty() => {}
                _ => parts.push(part),
            }
        }
        if drive.is_empty() && root.is_empty() && parts.is_empty() {
            return ".".to_string();
        }
        format!("{drive}{root}{}", parts.join("\\"))
    }

    fn normcase(path: &str) -> String {
        let lower = |c: char| {
            let mut lowered = c.to_lowercase();
            match (lowered.next(), lowered.next()) {
                (Some(one), None) => one,
                _ => c,
            }
        };
        path.chars().map(|c| if c == '/' { '\\' } else { lower(c) }).collect()
    }

    fn final_path(path: &str) -> io::Result<String> {
        Ok(std::fs::canonicalize(path)?.to_string_lossy().into_owned())
    }

    fn join(path: &str, tail: &str) -> String {
        if path.ends_with('\\') || tail.is_empty() {
            format!("{path}{tail}")
        } else {
            format!("{path}\\{tail}")
        }
    }

    fn split(path: &str) -> (&str, &str) {
        let (drive, root, rest) = split_root(path);
        let base = drive.len() + root.len();
        let cut = base + rest.rfind('\\').map_or(0, |at| at + 1);
        let head = base + path[base..cut].trim_end_matches('\\').len();
        (&path[..head], &path[cut..])
    }

    fn follow_links(path: &str) -> String {
        let mut path = path.to_string();
        let mut seen = HashSet::default();
        while seen.insert(normcase(&path)) {
            let Ok(target) = std::fs::read_link(&path) else {
                break;
            };
            let target = target.to_string_lossy().into_owned();
            path = if Path::new(&target).is_absolute() { target } else { normpath(&join(split(&path).0, &target)) };
        }
        path
    }

    fn resolve_missing(path: &str) -> io::Result<String> {
        const ALLOWED: [i32; 16] = [1, 2, 3, 5, 21, 32, 50, 53, 65, 67, 87, 123, 161, 1005, 1920, 1921];
        let mut path = path.to_string();
        let mut tail = String::new();
        while !path.is_empty() {
            match final_path(&path) {
                Ok(found) => return Ok(join(&found, &tail)),
                Err(error) if error.raw_os_error().is_some_and(|code| ALLOWED.contains(&code)) => {}
                Err(error) => return Err(error),
            }
            let target = follow_links(&path);
            if target != path {
                return Ok(join(&target, &tail));
            }
            let (head, name) = split(&path);
            if !head.is_empty() && name.is_empty() {
                return Ok(format!("{head}{tail}"));
            }
            tail = join(name, &tail);
            path = head.to_string();
        }
        Ok(tail)
    }

    fn needs_prefix(path: &str) -> bool {
        let reserved = |part: &str| {
            let stem = part.split(['.', ' ']).next().unwrap_or("").to_ascii_lowercase();
            matches!(stem.as_str(), "con" | "prn" | "aux" | "nul")
                || (matches!(stem.get(..3), Some("com" | "lpt")) && stem.chars().count() == 4)
        };
        path.len() >= 248 || path.split('\\').any(|part| part.ends_with(['.', ' ']) || reserved(part))
    }

    pub fn realpath(path: &Path) -> io::Result<PathBuf> {
        let mut path = normpath(&path.to_string_lossy());
        if path.eq_ignore_ascii_case("nul") {
            return Ok(r"\\.\NUL".into());
        }
        let verbatim = path.starts_with(VERBATIM);
        let (drive, root, _) = split_root(&path);
        if !verbatim && !drive.starts_with(r"\\") && (drive.is_empty() || root.is_empty()) {
            path = std::path::absolute(&path)?.to_string_lossy().into_owned();
        }
        let (resolved, failed) = match final_path(&path) {
            Ok(resolved) => (resolved, None),
            Err(error) => (resolve_missing(&path)?, error.raw_os_error()),
        };
        if resolved.starts_with(r"\\") && !resolved.starts_with(VERBATIM) && resolved.matches('\\').count() == 3 {
            return Ok(format!("{resolved}\\").into());
        }
        let Some(inner) = resolved.strip_prefix(VERBATIM).filter(|_| !verbatim) else {
            return Ok(resolved.into());
        };
        let plain = if let Some(share) = inner.strip_prefix(r"UNC\") {
            let root = if share.matches('\\').count() == 1 && !share.ends_with('\\') { "\\" } else { "" };
            format!(r"\\{share}{root}")
        } else if inner.get(1..3) == Some(r":\") {
            inner.to_string()
        } else {
            return Ok(resolved.into());
        };
        let same = !needs_prefix(&plain)
            || match final_path(&plain) {
                Ok(found) => found == resolved,
                Err(error) => error.raw_os_error() == failed,
            };
        Ok(if same { plain } else { resolved }.into())
    }

    pub fn text_key(path: &Path) -> OsString {
        normpath(&path.to_string_lossy()).into()
    }

    struct Folder {
        path: String,
        files: HashSet<String>,
    }

    #[derive(Default)]
    pub struct Folders(HashMap<String, Option<Folder>>);

    impl Folders {
        const ENTRIES_MAX: usize = 4096;

        fn read(path: &str) -> io::Result<Folder> {
            const REPARSE_POINT: u32 = 0x400;
            let files = std::fs::read_dir(path)?.take(Self::ENTRIES_MAX).flatten().filter_map(|entry| {
                let data = entry.metadata().ok()?;
                let plain = data.is_file() && data.file_attributes() & REPARSE_POINT == 0;
                entry.file_name().into_string().ok().filter(|_| plain)
            });
            let files = files.collect();
            Ok(Folder { path: realpath(Path::new(path))?.to_string_lossy().into_owned(), files })
        }

        /// `None` leaves the decision to `realpath`: another case, a short name and a link are not in the list.
        pub fn plain_file(&mut self, path: &OsStr) -> Option<PathBuf> {
            let (head, name) = split(path.to_str()?);
            if !Path::new(head).is_absolute() {
                return None;
            }
            if !self.0.contains_key(head) {
                self.0.insert(head.to_string(), Self::read(head).ok());
            }
            let folder = self.0.get(head)?.as_ref().filter(|folder| folder.files.contains(name))?;
            let file = join(&folder.path, name);
            (!file.starts_with(VERBATIM) && !needs_prefix(&file)).then(|| file.into())
        }
    }

    pub fn file_name_key(path: &Path) -> OsString {
        normcase(&path.to_string_lossy()).into()
    }

    pub fn relpath(path: &Path, start: &Path) -> Option<String> {
        let (path, start) = (path.to_string_lossy(), start.to_string_lossy());
        let (path_drive, _, path) = split_root(&path);
        let (start_drive, _, start) = split_root(&start);
        if normcase(path_drive) != normcase(start_drive) {
            return None;
        }
        let path: Vec<&str> = path.split('\\').filter(|part| !part.is_empty()).collect();
        let start: Vec<&str> = start.split('\\').filter(|part| !part.is_empty()).collect();
        Some(relative(&path, &start, "/", |a, b| normcase(a) == normcase(b)))
    }

    fn system_text(error: &io::Error) -> String {
        let text = error.to_string();
        let text = text.rfind(" (os error").map_or(&*text, |at| &text[..at]);
        text.trim_end_matches(|c: char| c <= ' ' || c == '.').to_string()
    }

    pub fn os_error(error: &io::Error, path: Option<&Path>) -> String {
        let code = error.raw_os_error().unwrap_or(0);
        let path = path.map_or(String::new(), |path| format!(": {}", repr(&path.to_string_lossy())));
        format!("[WinError {code}] {}{path}", system_text(error))
    }

    /// Python opens files through the C runtime, so its text is that of an errno, not of the system error.
    pub fn strerror(error: &io::Error) -> String {
        let text = match error.raw_os_error() {
            Some(2 | 3 | 15 | 18 | 53 | 67 | 161 | 206) => "No such file or directory",
            Some(4) => "Too many open files",
            Some(5 | 16 | 19..=36 | 65 | 82 | 83 | 108 | 132 | 158 | 167) => "Permission denied",
            Some(8) => "Not enough space",
            Some(109 | 232) => "Broken pipe",
            Some(112) => "No space left on device",
            _ => "Invalid argument",
        };
        text.to_string()
    }
}

#[cfg(any(unix, test))]
fn resolve_links(path: &[u8], mut resolved: Vec<u8>, link: impl Fn(&[u8]) -> Option<Vec<u8>>) -> Vec<u8> {
    use std::collections::HashMap;
    enum Part {
        Name(Vec<u8>),
        Resolved(Vec<u8>),
    }
    fn push(parts: &mut Vec<Part>, path: &[u8]) {
        parts.extend(path.split(|&b| b == b'/').rev().map(|name| Part::Name(name.to_vec())));
    }
    if path.first() == Some(&b'/') {
        resolved = b"/".to_vec();
    }
    let mut seen: HashMap<Vec<u8>, Option<Vec<u8>>> = HashMap::new();
    let mut rest = Vec::new();
    push(&mut rest, path);
    while let Some(part) = rest.pop() {
        let name = match part {
            Part::Name(name) => name,
            Part::Resolved(link) => {
                seen.insert(link, Some(resolved.clone()));
                continue;
            }
        };
        match name.as_slice() {
            b"" | b"." => continue,
            b".." => {
                let cut = resolved.iter().rposition(|&b| b == b'/').unwrap_or(0);
                resolved.truncate(cut.max(1));
                continue;
            }
            _ => {}
        }
        let mut next = resolved.clone();
        if next != b"/" {
            next.push(b'/');
        }
        next.extend(name);
        let Some(target) = link(&next) else {
            resolved = next;
            continue;
        };
        if let Some(known) = seen.get(&next) {
            resolved = known.clone().unwrap_or(next);
            continue;
        }
        if target.first() == Some(&b'/') {
            resolved = b"/".to_vec();
        }
        seen.insert(next.clone(), None);
        rest.push(Part::Resolved(next));
        push(&mut rest, &target);
    }
    resolved
}

#[cfg(unix)]
mod system {
    use super::*;
    use crate::pp::pytext::repr;
    use std::ffi::OsStr;
    use std::io;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};

    pub fn realpath(path: &Path) -> io::Result<PathBuf> {
        let bytes = path.as_os_str().as_bytes();
        let start = if bytes.first() == Some(&b'/') { PathBuf::new() } else { std::env::current_dir()? };
        let link = |path: &[u8]| Some(std::fs::read_link(OsStr::from_bytes(path)).ok()?.into_os_string().into_vec());
        let resolved = resolve_links(bytes, start.into_os_string().into_vec(), link);
        Ok(OsString::from_vec(resolved).into())
    }

    pub fn text_key(path: &Path) -> OsString {
        path.as_os_str().to_os_string()
    }

    #[derive(Default)]
    pub struct Folders;

    impl Folders {
        pub fn plain_file(&mut self, _path: &OsStr) -> Option<PathBuf> {
            None
        }
    }

    pub fn file_name_key(path: &Path) -> OsString {
        path.as_os_str().to_os_string()
    }

    pub fn relpath(path: &Path, start: &Path) -> Option<String> {
        let (path, start) = (path.to_string_lossy(), start.to_string_lossy());
        let parts = |text: &'_ str| -> Vec<String> {
            text.split('/').filter(|part| !part.is_empty()).map(str::to_string).collect()
        };
        let (path, start) = (parts(&path), parts(&start));
        let path: Vec<&str> = path.iter().map(String::as_str).collect();
        let start: Vec<&str> = start.iter().map(String::as_str).collect();
        Some(relative(&path, &start, "/", |a, b| a == b))
    }

    pub fn os_error(error: &io::Error, path: Option<&Path>) -> String {
        let code = error.raw_os_error().unwrap_or(0);
        let path = path.map_or(String::new(), |path| format!(": {}", repr(&path.to_string_lossy())));
        format!("[Errno {code}] {}{path}", strerror(error))
    }

    pub fn strerror(error: &io::Error) -> String {
        let text = error.to_string();
        text.rfind(" (os error").map_or(&*text, |at| &text[..at]).to_string()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn links_resolve_like_posixpath() {
        let links =
            [("/a/l", "b"), ("/a/abs", "/c"), ("/a/x", "y"), ("/a/y", "x"), ("/a/up", "../c"), ("/a/self", "self/z")];
        let link =
            |path: &[u8]| links.iter().find(|(from, _)| from.as_bytes() == path).map(|(_, to)| to.as_bytes().to_vec());
        for (path, expected) in [
            ("/a/l/f.em", "/a/b/f.em"),
            ("/a/abs/../f", "/f"),
            ("/a/x/f", "/a/x/f"),
            ("/a/up/./n//f", "/c/n/f"),
            ("/a/missing/../f", "/a/f"),
            ("/a/self/f", "/a/self/z/f"),
            ("rel/../l/f", "/a/b/f"),
            ("/..", "/"),
        ] {
            let found = resolve_links(path.as_bytes(), b"/a".to_vec(), link);
            assert_eq!(String::from_utf8_lossy(&found), expected, "{path}");
        }
    }

    #[cfg(windows)]
    #[test]
    fn windows_paths_split_like_ntpath() {
        assert_eq!(system::split_root(r"C:\a\b"), ("C:", "\\", r"a\b"));
        assert_eq!(system::split_root(r"C:a"), ("C:", "", "a"));
        assert_eq!(system::split_root(r"\\s\v\d"), (r"\\s\v", "\\", "d"));
        assert_eq!(system::split_root(r"\\?\UNC\s\v\d"), (r"\\?\UNC\s\v", "\\", "d"));
        assert_eq!(system::normpath("C:/a/./b/../../../c/"), r"C:\c");
        assert_eq!(system::normpath("a/../.."), "..");
        assert_eq!(relpath(Path::new(r"C:\A\x\f"), Path::new(r"c:\a\y")).as_deref(), Some("../x/f"));
        assert_eq!(relpath(Path::new(r"C:\a"), Path::new(r"D:\a")), None);
    }
}

pub struct CliPath {
    drive: String,
    root: String,
    tail: Vec<String>,
    windows: bool,
}

impl CliPath {
    pub fn new(path: &str) -> Self {
        Self::parse(path, cfg!(windows))
    }

    fn parse(path: &str, windows: bool) -> Self {
        let (drive, root, rest) = if windows {
            split_windows(&path.replace('/', "\\"))
        } else {
            let slashes = path.bytes().take_while(|&c| c == b'/').count();
            let root = if slashes == 2 { 2 } else { slashes.min(1) };
            (String::new(), path[..root].to_owned(), path[root..].to_owned())
        };
        let separator = if windows { '\\' } else { '/' };
        let tail = rest.split(separator).filter(|part| !part.is_empty() && *part != ".").map(str::to_owned).collect();
        CliPath { drive, root, tail, windows }
    }

    pub fn text(&self) -> String {
        let separator = if self.windows { "\\" } else { "/" };
        let tail = self.tail.join(separator);
        if !self.drive.is_empty() || !self.root.is_empty() {
            return format!("{}{}{tail}", self.drive, self.root);
        }
        if self.windows && self.tail.first().is_some_and(|part| has_drive(part)) {
            return format!(".\\{tail}");
        }
        if tail.is_empty() {
            ".".to_owned()
        } else {
            tail
        }
    }

    pub fn name(&self) -> &str {
        self.tail.last().map_or("", String::as_str)
    }

    pub fn suffix(&self) -> &str {
        let name = self.name().trim_start_matches('.');
        name.rfind('.').map_or("", |at| &name[at..])
    }
}

fn has_drive(part: &str) -> bool {
    part.chars().nth(1) == Some(':')
}

fn split_windows(path: &str) -> (String, String, String) {
    let owned = |drive: &str, root: &str, rest: &str| {
        let mut root = root.to_owned();
        if root.is_empty() && drive.starts_with('\\') && !drive.ends_with('\\') {
            let parts: Vec<&str> = drive.split('\\').collect();
            if (parts.len() == 4 && !matches!(parts[2], "" | "?" | ".")) || parts.len() == 6 {
                root.push('\\');
            }
        }
        (drive.to_owned(), root, rest.to_owned())
    };
    if path.starts_with("\\\\") {
        let unc = path.get(..8).is_some_and(|start| start.eq_ignore_ascii_case("\\\\?\\UNC\\"));
        let start = if unc { 8 } else { 2 };
        let find = |from: usize| path[from..].find('\\').map(|at| from + at);
        return match find(start).and_then(|first| find(first + 1)) {
            Some(end) => owned(&path[..end], "\\", &path[end + 1..]),
            None => owned(path, "", ""),
        };
    }
    if let Some(rest) = path.strip_prefix('\\') {
        return owned("", "\\", rest);
    }
    if has_drive(path) {
        let colon = path.find(':').map_or(0, |at| at + 1);
        let (drive, rest) = path.split_at(colon);
        return match rest.strip_prefix('\\') {
            Some(rest) => owned(drive, "\\", rest),
            None => owned(drive, "", rest),
        };
    }
    owned("", "", path)
}

#[cfg(test)]
mod tests {
    use super::CliPath;

    #[test]
    fn windows_and_posix_path_text() {
        for (path, windows, posix) in [
            ("", ".", "."),
            ("a//b/./c/", "a\\b\\c", "a/b/c"),
            ("../x", "..\\x", "../x"),
            ("/a", "\\a", "/a"),
            ("//a", "\\\\a", "//a"),
            ("///a/b", "\\\\\\a\\b", "/a/b"),
            ("c:/x/", "c:\\x", "c:/x"),
            ("c:x", "c:x", "c:x"),
            ("./c:x", ".\\c:x", "c:x"),
            ("//s/t", "\\\\s\\t\\", "//s/t"),
            ("//?/unc/s/t", "\\\\?\\unc\\s\\t\\", "//?/unc/s/t"),
        ] {
            assert_eq!(CliPath::parse(path, true).text(), windows, "{path}");
            assert_eq!(CliPath::parse(path, false).text(), posix, "{path}");
        }
    }

    #[test]
    fn suffix_ignores_leading_dots_and_directories() {
        for (path, suffix) in
            [("a.em", ".em"), ("a.b/c", ""), (".em", ""), ("..em", ""), ("a.", "."), ("x/a.b.EM/", ".EM"), ("..", "")]
        {
            assert_eq!(CliPath::parse(path, false).suffix(), suffix, "{path}");
        }
    }
}

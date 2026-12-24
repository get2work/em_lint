use std::borrow::Cow;
use std::fs::File;
use std::io::{self, IsTerminal, Write};
#[cfg(not(windows))]
use std::os::fd::AsFd;
#[cfg(windows)]
use std::os::windows::io::AsHandle;

use crate::base::is_printable;

fn push_escape(out: &mut String, c: char) {
    let code = u32::from(c);
    out.push_str(&match code {
        0..=0xff => format!("\\x{code:02x}"),
        0x100..=0xffff => format!("\\u{code:04x}"),
        _ => format!("\\U{code:08x}"),
    });
}

pub fn safe_text(value: &str) -> Cow<'_, str> {
    if value.chars().all(is_printable) {
        return Cow::Borrowed(value);
    }
    let mut out = String::with_capacity(value.len() + 8);
    for c in value.chars() {
        match c {
            '\u{8}' => out.push_str("\\b"),
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\u{c}' => out.push_str("\\f"),
            '\r' => out.push_str("\\r"),
            c if is_printable(c) => out.push(c),
            c => push_escape(&mut out, c),
        }
    }
    Cow::Owned(out)
}

pub fn repr(value: &str) -> String {
    let quote = if value.contains('\'') && !value.contains('"') { '"' } else { '\'' };
    let mut out = String::with_capacity(value.len() + 2);
    out.push(quote);
    for c in value.chars() {
        match c {
            '\t' => out.push_str("\\t"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\\' => out.push_str("\\\\"),
            c if c == quote => {
                out.push('\\');
                out.push(c);
            }
            c if is_printable(c) => out.push(c),
            c => push_escape(&mut out, c),
        }
    }
    out.push(quote);
    out
}

pub struct Console<'a> {
    out: Box<dyn Write + 'a>,
    err: Box<dyn Write + 'a>,
    crlf: bool,
    interleaved: bool,
    failure: Option<io::Error>,
}

// `io::Stdout` reports success when the handle is closed or invalid.
fn standard_output() -> io::Result<File> {
    #[cfg(windows)]
    let handle = io::stdout().as_handle().try_clone_to_owned();
    #[cfg(not(windows))]
    let handle = io::stdout().as_fd().try_clone_to_owned();
    handle.map(File::from)
}

impl<'a> Console<'a> {
    pub fn standard() -> Console<'static> {
        let interleaved = io::stdout().is_terminal();
        let mut failure = None;
        let out: Box<dyn Write> = match standard_output() {
            Ok(file) if !interleaved => Box::new(io::BufWriter::with_capacity(1 << 16, file)),
            done => {
                failure = done.err();
                Box::new(io::BufWriter::with_capacity(1 << 16, io::stdout()))
            }
        };
        Console { out, err: Box::new(io::stderr()), crlf: cfg!(windows), interleaved, failure }
    }

    pub fn new(out: impl Write + 'a, err: impl Write + 'a) -> Self {
        Console { out: Box::new(out), err: Box::new(err), crlf: false, interleaved: false, failure: None }
    }

    pub fn text(&mut self, text: &str) {
        let done = write_text(&mut self.out, text, self.crlf);
        self.failure = self.failure.take().or(done.err());
    }

    pub fn print(&mut self, line: &str) {
        self.text(&format!("{}\n", safe_text(line)));
    }

    pub fn error(&mut self, line: &str) {
        if self.interleaved {
            self.flush();
        }
        let line = format!("{}\n", safe_text(line));
        let _ = write_text(&mut self.err, &line, self.crlf);
    }

    pub fn raw(&mut self, bytes: &[u8]) -> io::Result<()> {
        let done = self.out.flush().and_then(|()| self.out.write_all(bytes)).and_then(|()| self.out.flush());
        if done.is_err() {
            self.out = Box::new(io::sink());
        }
        done
    }

    fn flush(&mut self) {
        let done = self.out.flush();
        self.failure = self.failure.take().or(done.err());
    }

    pub fn finish(&mut self) -> io::Result<()> {
        self.flush();
        self.failure.take().map_or(Ok(()), Err)
    }
}

fn write_text(target: &mut dyn Write, text: &str, crlf: bool) -> io::Result<()> {
    if crlf {
        target.write_all(text.replace('\n', "\r\n").as_bytes())
    } else {
        target.write_all(text.as_bytes())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unprintable_characters_are_escaped() {
        let text = "a\tb\u{8}\u{c}\r\n\u{1}\u{7f}\u{a0}\u{e9}\u{200b}\u{1f600}\u{e0001}\"'\\";
        assert_eq!(safe_text(text), "a\\tb\\b\\f\\r\\n\\x01\\x7f\\xa0\u{e9}\\u200b\u{1f600}\\U000e0001\"'\\");
        assert_eq!(repr(text), "'a\\tb\\x08\\x0c\\r\\n\\x01\\x7f\\xa0\u{e9}\\u200b\u{1f600}\\U000e0001\"\\'\\\\'");
        assert_eq!(repr("it's"), "\"it's\"");
    }
}

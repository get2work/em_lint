use std::fmt::Write;

#[derive(Clone, Debug, PartialEq)]
pub enum Json<'a> {
    Null,
    Bool(bool),
    Int(usize),
    Millis(f64),
    Text(&'a str),
    List(Vec<Json<'a>>),
    Object(Vec<(&'a str, Json<'a>)>),
}

impl<'a> From<&'a str> for Json<'a> {
    fn from(text: &'a str) -> Self {
        Json::Text(text)
    }
}

impl<'a> Json<'a> {
    pub fn texts<T: AsRef<str>>(items: &'a [T]) -> Self {
        Json::List(items.iter().map(|item| item.as_ref().into()).collect())
    }

    pub fn dump(&self, indent: Option<usize>) -> String {
        let mut out = String::new();
        self.write(&mut out, indent, 0);
        out
    }

    fn write(&self, out: &mut String, indent: Option<usize>, depth: usize) {
        match self {
            Json::Null => out.push_str("null"),
            Json::Bool(value) => out.push_str(if *value { "true" } else { "false" }),
            Json::Int(value) => drop(write!(out, "{value}")),
            Json::Millis(value) => drop(write!(out, "{value:.1}")),
            Json::Text(value) => write_text(out, value),
            Json::List(items) => write_items(out, indent, depth, ['[', ']'], items, |out, item| {
                item.write(out, indent, depth + 1);
            }),
            Json::Object(items) => {
                write_items(out, indent, depth, ['{', '}'], items, |out, (key, value)| {
                    write_text(out, key);
                    out.push_str(": ");
                    value.write(out, indent, depth + 1);
                });
            }
        }
    }
}

fn write_items<T>(
    out: &mut String,
    indent: Option<usize>,
    depth: usize,
    [open, close]: [char; 2],
    items: &[T],
    mut write: impl FnMut(&mut String, &T),
) {
    let new_line = |out: &mut String, depth: usize| {
        if let Some(indent) = indent {
            out.push('\n');
            out.extend(std::iter::repeat_n(' ', indent * depth));
        }
    };
    out.push(open);
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push_str(if indent.is_some() { "," } else { ", " });
        }
        new_line(out, depth + 1);
        write(out, item);
    }
    if !items.is_empty() {
        new_line(out, depth);
    }
    out.push(close);
}

fn write_text(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ' '..='~' => out.push(c),
            c => {
                for unit in c.encode_utf16(&mut [0; 2]) {
                    let _ = write!(out, "\\u{unit:04x}");
                }
            }
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn same_text_as_json_dumps() {
        let list = Json::List(vec![Json::Int(1), Json::Null]);
        let value = Json::Object(vec![
            ("a", Json::List(vec![])),
            ("b", Json::Object(vec![("c", list)])),
            ("d", Json::Bool(true)),
        ]);
        assert_eq!(value.dump(None), r#"{"a": [], "b": {"c": [1, null]}, "d": true}"#);
        let lines = ["{", "  \"a\": [],", "  \"b\": {", "    \"c\": [", "      1,", "      null", "    ]", "  },"];
        assert_eq!(value.dump(Some(2)), lines.join("\n") + "\n  \"d\": true\n}");
        assert_eq!(
            Json::from("a\tb\u{8}\u{c}\r\n\u{1}\u{7f}\u{e9}\u{1f600}\"'\\").dump(None),
            r#""a\tb\b\f\r\n\u0001\u007f\u00e9\ud83d\ude00\"'\\""#
        );
        let times = [0.05, 0.25, 12.0, 1234.56].map(Json::Millis);
        assert_eq!(Json::List(times.into()).dump(None), "[0.1, 0.2, 12.0, 1234.6]");
    }
}

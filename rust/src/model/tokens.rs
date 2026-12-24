use std::hash::BuildHasher;

use super::words::{Op, Symbol, WORDS};
use crate::base::{HashMap, Unit};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TokenKind {
    Name(Symbol),
    Number,
    Text,
    Char,
    /// `>` is always a token of its own so that template lists can close; `Tokens::operator` joins `>>` and `>=`.
    Op(Op),
    Other,
    End,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token {
    pub at: u32,
    pub end: u32,
    pub kind: TokenKind,
}

#[derive(Clone)]
pub struct Symbols {
    text: String,
    spans: Vec<(u32, u32)>,
    first: HashMap<u64, u32>,
    next: Vec<u32>,
}

impl Default for Symbols {
    fn default() -> Symbols {
        let mut names = Symbols { text: String::new(), spans: Vec::new(), first: HashMap::default(), next: Vec::new() };
        for word in WORDS {
            names.push(word);
        }
        for op in Op::ALL {
            names.push(&format!("operator{}", op.text()));
        }
        names
    }
}

impl Symbols {
    fn push(&mut self, name: &str) -> Symbol {
        let id = self.spans.len() as u32;
        let start = self.text.len() as u32;
        self.text.push_str(name);
        self.spans.push((start, self.text.len() as u32));
        let hash = self.first.hasher().hash_one(name);
        let older = self.first.insert(hash, id);
        self.next.push(older.unwrap_or(u32::MAX));
        Symbol(id)
    }

    pub fn add(&mut self, name: &str) -> Symbol {
        self.find(name).unwrap_or_else(|| self.push(name))
    }

    pub fn find(&self, name: &str) -> Option<Symbol> {
        let mut id = *self.first.get(&self.first.hasher().hash_one(name))?;
        while id != u32::MAX {
            if self.text(Symbol(id)) == name {
                return Some(Symbol(id));
            }
            id = self.next[id as usize];
        }
        None
    }

    pub fn text(&self, symbol: Symbol) -> &str {
        let (start, end) = self.spans[symbol.0 as usize];
        &self.text[start as usize..end as usize]
    }
}

#[derive(Clone, Default)]
pub struct Tokens {
    pub list: Vec<Token>,
    pub partner: Vec<u32>,
    pub names: Symbols,
    pub source: Box<str>,
}

pub const NO_PARTNER: u32 = u32::MAX;

impl Tokens {
    pub fn shared(unit: &Unit) -> &Tokens {
        unit.cached(|| Tokens::read_unit(unit))
    }

    pub fn of_unit(unit: &Unit) -> Tokens {
        Tokens::shared(unit).clone()
    }

    fn read_unit(unit: &Unit) -> Tokens {
        let literals: Vec<(u32, u32)> =
            unit.literal_starts.iter().zip(&unit.literal_ends).map(|(&a, &b)| (a as u32, b as u32)).collect();
        Tokens::read(&unit.text, &unit.source_text, &literals)
    }

    pub fn read(masked: &str, raw: &str, literals: &[(u32, u32)]) -> Tokens {
        let (bytes, source) = (masked.as_bytes(), raw.as_bytes());
        let mut out = Tokens { list: Vec::with_capacity(bytes.len() / 4), source: raw.into(), ..Tokens::default() };
        let mut open: Vec<u32> = Vec::new();
        let mut literal = literals.iter().peekable();
        let (mut i, mut line_start) = (0, true);
        while i < bytes.len() {
            if let Some(&&(start, end)) = literal.peek() {
                if i == start as usize {
                    literal.next();
                    let quote = source[i..end as usize].iter().find(|b| matches!(b, b'"' | b'\''));
                    let kind = if quote == Some(&b'\'') { TokenKind::Char } else { TokenKind::Text };
                    out.push(start, end, kind);
                    i = end as usize;
                    line_start = false;
                    continue;
                }
            }
            let c = bytes[i];
            if c == b'\n' {
                line_start = true;
                i += 1;
                continue;
            }
            if c == b' ' || c.is_ascii_control() {
                i += 1;
                continue;
            }
            if c == b'#' && line_start {
                i = memchr::memchr(b'\n', &bytes[i..]).map_or(bytes.len(), |k| i + k);
                while literal.next_if(|&&(start, _)| (start as usize) < i).is_some() {}
                continue;
            }
            line_start = false;
            let start = i;
            let end = literal.peek().map_or(bytes.len(), |&&(start, _)| start as usize);
            if c == b'_' || c.is_ascii_alphabetic() || c >= 0x80 {
                while i < end && (bytes[i] == b'_' || bytes[i].is_ascii_alphanumeric() || bytes[i] >= 0x80) {
                    i += 1;
                }
                let name = out.names.add(&masked[start..i]);
                out.push(start as u32, i as u32, TokenKind::Name(name));
                continue;
            }
            if c.is_ascii_digit() || c == b'.' && bytes[..end].get(i + 1).is_some_and(u8::is_ascii_digit) {
                i = number_end(&bytes[..end], i);
                out.push(start as u32, i as u32, TokenKind::Number);
                continue;
            }
            let single = matches!(c, b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b';' | b'>' | b'?' | b'~');
            let length = [3, 2, 1]
                .into_iter()
                .skip(if single { 2 } else { 0 })
                .find(|&n| masked.get(i..i + n).and_then(Op::read).is_some());
            let Some(length) = length else {
                i += 1;
                out.push(start as u32, i as u32, TokenKind::Other);
                continue;
            };
            let op = Op::read(&masked[i..i + length]).expect("just found");
            i += length;
            let k = out.list.len() as u32;
            out.push(start as u32, i as u32, TokenKind::Op(op));
            match op {
                Op::OpenParen | Op::OpenBracket | Op::OpenBrace => open.push(k),
                Op::CloseParen | Op::CloseBracket | Op::CloseBrace => {
                    let wanted = match op {
                        Op::CloseParen => Op::OpenParen,
                        Op::CloseBracket => Op::OpenBracket,
                        _ => Op::OpenBrace,
                    };
                    if open.last().is_some_and(|&o| out.list[o as usize].kind == TokenKind::Op(wanted)) {
                        let partner = open.pop().expect("just seen");
                        out.partner[partner as usize] = k;
                        out.partner[k as usize] = partner;
                    }
                }
                _ => {}
            }
        }
        out
    }

    fn push(&mut self, at: u32, end: u32, kind: TokenKind) {
        self.list.push(Token { at, end, kind });
        self.partner.push(NO_PARTNER);
    }

    pub fn len(&self) -> u32 {
        self.list.len() as u32
    }

    pub fn is_balanced(&self) -> bool {
        let is_bracket = |op: Op| {
            matches!(
                op,
                Op::OpenParen | Op::CloseParen | Op::OpenBrace | Op::CloseBrace | Op::OpenBracket | Op::CloseBracket
            )
        };
        self.list.iter().zip(&self.partner).all(|(token, &partner)| {
            partner != NO_PARTNER || !matches!(token.kind, TokenKind::Op(op) if is_bracket(op))
        })
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }

    pub fn get(&self, k: u32) -> Token {
        self.list.get(k as usize).copied().unwrap_or_else(|| {
            let end = self.list.last().map_or(0, |last| last.end);
            Token { at: end, end, kind: TokenKind::End }
        })
    }

    pub fn name(&self, k: u32) -> Option<Symbol> {
        match self.get(k).kind {
            TokenKind::Name(name) => Some(name),
            _ => None,
        }
    }

    pub fn is(&self, k: u32, op: Op) -> bool {
        self.get(k).kind == TokenKind::Op(op)
    }

    pub fn partner(&self, k: u32) -> Option<u32> {
        self.partner.get(k as usize).copied().filter(|&p| p != NO_PARTNER)
    }

    pub fn operator(&self, k: u32) -> Option<(Op, u32)> {
        let TokenKind::Op(op) = self.get(k).kind else { return None };
        if op != Op::Greater {
            return Some((op, 1));
        }
        let (second, third) = (self.get(k + 1), self.get(k + 2));
        let touches = |a: Token, b: Token| a.end == b.at && b.kind != TokenKind::End;
        if !touches(self.get(k), second) {
            return Some((op, 1));
        }
        Some(match second.kind {
            TokenKind::Op(Op::Assign) => (Op::GreaterEqual, 2),
            TokenKind::Op(Op::Greater) if touches(second, third) && third.kind == TokenKind::Op(Op::Assign) => {
                (Op::ShiftRightAssign, 3)
            }
            TokenKind::Op(Op::Greater) => (Op::ShiftRight, 2),
            _ => (op, 1),
        })
    }

    /// Not in `nope(1);`, `nope x;` and `nope::f();`, whatever the statement means.
    pub fn may_declare(&self, k: u32) -> bool {
        const HEADS: [Symbol; 11] = [
            Symbol::STRUCT,
            Symbol::CLASS,
            Symbol::UNION,
            Symbol::INTERFACE,
            Symbol::ENUM,
            Symbol::TYPENAME,
            Symbol::CONCEPT,
            Symbol::NAMESPACE,
            Symbol::USING,
            Symbol::DELEGATE,
            Symbol::GOTO,
        ];
        let is_any = |k: u32, ops: &[Op]| ops.iter().any(|&op| self.is(k, op));
        let before = k.checked_sub(1);
        let is_head = before.and_then(|k| self.name(k)).is_some_and(|word| HEADS.contains(&word));
        let ends = before.is_none_or(|k| is_any(k, &[Op::Semicolon, Op::CloseBrace]));
        let opens = before.is_some_and(|k| self.is(k, Op::OpenBrace));
        !(is_any(k + 1, &[Op::Scope, Op::Dot, Op::Arrow])
            || self.name(k + 1).is_some_and(|next| !next.is_reserved()) && !is_head
            || ends && !self.is(k + 1, Op::Colon)
            || opens && !is_any(k + 1, &[Op::Comma, Op::CloseBrace, Op::Assign, Op::Colon]))
    }

    pub fn at_offset(&self, offset: u32) -> u32 {
        self.list.partition_point(|token| token.at < offset) as u32
    }
}

fn number_end(bytes: &[u8], mut i: usize) -> usize {
    let hex = bytes[i] == b'0' && matches!(bytes.get(i + 1), Some(b'x' | b'X'));
    while let Some(&c) = bytes.get(i) {
        let sign = matches!(c, b'+' | b'-')
            && matches!((bytes[i - 1], hex), (b'e' | b'E', false) | (b'p' | b'P', true))
            && bytes.get(i + 1).is_some_and(u8::is_ascii_digit);
        let separator = c == b'\'' && bytes.get(i + 1).is_some_and(u8::is_ascii_alphanumeric);
        let dot = c == b'.' && bytes.get(i + 1) != Some(&b'.');
        if !(c.is_ascii_alphanumeric() || c == b'_' || dot || sign || separator) {
            break;
        }
        i += 1;
    }
    i
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::literal_ranges;
    use crate::base::mask_literals;

    fn read(text: &str) -> Tokens {
        let ranges = literal_ranges(text).unwrap();
        let literals: Vec<_> = ranges.iter().map(|&(a, b)| (a as u32, b as u32)).collect();
        Tokens::read(&mask_literals(text, &ranges), text, &literals)
    }

    fn texts(text: &str) -> Vec<String> {
        read(text).list.iter().map(|t| text[t.at as usize..t.end as usize].to_string()).collect()
    }

    #[test]
    fn splits_text() {
        assert_eq!(texts("a->b::c<<=1.5e-3f"), ["a", "->", "b", "::", "c", "<<=", "1.5e-3f"]);
        assert_eq!(texts("v<w<int32>>x"), ["v", "<", "w", "<", "int32", ">", ">", "x"]);
        assert_eq!(texts("#line 3 \"a\"\nx = L\"q\" 'c';"), ["x", "=", "L\"q\"", "'c'", ";"]);
        assert_eq!(texts("0x1F+1'000...[](){}"), ["0x1F", "+", "1'000", "...", "[", "]", "(", ")", "{", "}"]);
    }

    #[test]
    fn literals_behind_a_line_mark() {
        let tokens = read("#line 3 \"a\"\nx = \"q\";\n#line 9 \"b\"\ny = 'c';");
        let kinds: Vec<_> = tokens.list.iter().map(|token| token.kind).collect();
        assert_eq!((kinds[2], kinds[6]), (TokenKind::Text, TokenKind::Char));
    }

    #[test]
    fn literals_right_behind_a_name_or_number() {
        for (source, texts) in [("x = U\"abc\"; y = \"q\";", 2), ("3\"\" return", 1), ("a.\"b\" c 1.\"d\"e", 2)] {
            let ranges = literal_ranges(source).expect("closed literals");
            let masked = mask_literals(source, &ranges);
            let ranges: Vec<(u32, u32)> = ranges.iter().map(|&(a, b)| (a as u32, b as u32)).collect();
            let tokens = Tokens::read(&masked, source, &ranges);
            assert_eq!(tokens.list.iter().filter(|token| token.kind == TokenKind::Text).count(), texts, "{source}");
            assert!(tokens.list.windows(2).all(|pair| pair[0].end <= pair[1].at), "{source}");
        }
    }

    #[test]
    fn joins_and_pairs() {
        let tokens = read("a >>= b >> (c > d) >= e");
        let ops: Vec<_> = (0..tokens.len()).filter_map(|k| tokens.operator(k)).map(|(op, n)| (op.text(), n)).collect();
        assert_eq!(ops[..5], [(">>=", 3), (">=", 2), ("=", 1), (">>", 2), (">", 1)]);
        assert_eq!(ops[5..], [("(", 1), (">", 1), (")", 1), (">=", 2), ("=", 1)]);
        let open = (0..tokens.len()).find(|&k| tokens.is(k, Op::OpenParen)).unwrap();
        assert!(tokens.partner(open).is_some_and(|k| tokens.is(k, Op::CloseParen) && tokens.partner(k) == Some(open)));
        assert_eq!(read("( ]").partner(0), None);
    }

    #[test]
    fn numbers_words_and_operators() {
        let mut names = Symbols::default();
        assert_eq!(names.find("while"), Some(Symbol::WHILE));
        assert_eq!(names.find("std"), Some(Symbol::STD));
        assert_eq!(names.find("operator[]"), Some(Symbol::operator(Op::Index)));
        assert_eq!(Symbol::operator(Op::Index).as_operator(), Some(Op::Index));
        assert!(Symbol::WHILE.is_reserved() && !Symbol::STD.is_reserved() && Symbol::STD.as_operator().is_none());
        let own = names.add("own");
        assert_eq!((names.add("own"), names.text(own)), (own, "own"));
        assert!(!own.is_reserved() && own.as_operator().is_none());
    }
}

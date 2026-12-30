use crate::base::tokens::{Block, TokenIndex};
use crate::base::{HashMap, HashSet};
use crate::model::words::{Op, Symbol};

#[derive(Clone, PartialEq, Eq)]
enum Home {
    Anywhere,
    Space(Vec<Symbol>),
    Class(usize, usize),
    Span(usize, usize),
}

pub(super) struct Homes {
    narrow: HashMap<Symbol, Vec<Home>>,
    opened: HashMap<Symbol, Vec<(usize, usize)>>,
    opens_an_alias: bool,
}

impl Homes {
    pub fn of(tokens: &TokenIndex) -> Homes {
        let mut all: HashMap<Symbol, Vec<Home>> = HashMap::default();
        let mut opened: HashMap<Symbol, Vec<(usize, usize)>> = HashMap::default();
        let mut space_aliases = HashSet::<Symbol>::default();
        let mut add = |name: Option<Symbol>, home: Home| {
            if let Some(name) = name {
                let homes = all.entry(name).or_default();
                if !homes.contains(&home) {
                    homes.push(home);
                }
            }
        };
        let (mut aliases_end, mut unfinished_end) = (0, 0);
        for i in 0..tokens.len() {
            if i < aliases_end {
                add(tokens.name(i), Home::Anywhere);
            }
            match tokens.word(i) {
                Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::ENUM | Symbol::INTERFACE) => {
                    let mut k = i + 1;
                    while tokens.is_word(k, Symbol::CLASS) || tokens.is_word(k, Symbol::STRUCT) {
                        k += 1;
                    }
                    let last = tokens.path_end(k);
                    if last > k {
                        add(tokens.name(last), Home::Anywhere);
                        continue;
                    }
                    let plain = tokens.is(k + 1, Op::OpenBrace)
                        || tokens.is(k + 1, Op::Semicolon)
                        || tokens.is(k + 1, Op::Colon);
                    let in_parameters =
                        tokens.is(i.wrapping_sub(1), Op::Less) || tokens.is(i.wrapping_sub(1), Op::Comma);
                    if !in_parameters || !in_template_list(tokens, i) {
                        let is_friend = tokens.is_word(i.wrapping_sub(1), Symbol::FRIEND);
                        let plain = plain && !in_parameters && !is_friend;
                        add(tokens.name(k), if plain { home(tokens, i) } else { Home::Anywhere });
                    }
                }
                Some(Symbol::USING) if tokens.is_word(i + 1, Symbol::NAMESPACE) => {
                    let mut k = i + 2;
                    while tokens.is(k + 1, Op::Scope) {
                        k += 2;
                    }
                    let brace = outer_brace(tokens, i).filter(|&brace| {
                        !matches!(tokens.block(brace), None | Some(Block::Namespace | Block::Type | Block::Enum))
                    });
                    let end = brace.and_then(|brace| tokens.partner(brace)).unwrap_or(tokens.len());
                    if let Some(name) = tokens.name(k) {
                        opened.entry(name).or_default().push((brace.unwrap_or(0), end));
                    }
                }
                Some(Symbol::USING) if tokens.is(i + 2, Op::Assign) => add(tokens.name(i + 1), home(tokens, i)),
                Some(Symbol::USING)
                    if tokens.context(i) == Block::Function
                        && tokens.is(i + 2, Op::Scope)
                        && tokens.is(i + 4, Op::Semicolon) =>
                {
                    add(tokens.name(i + 3), home(tokens, i));
                }
                Some(Symbol::USING | Symbol::TYPEDEF | Symbol::DELEGATE) => {
                    aliases_end = (i..tokens.len()).find(|&k| tokens.is(k, Op::Semicolon)).unwrap_or(i);
                }
                Some(Symbol::NAMESPACE) if tokens.is(i + 2, Op::Assign) => space_aliases.extend(tokens.name(i + 1)),
                Some(Symbol::CONCEPT) => add(tokens.name(i + 1), Home::Anywhere),
                Some(Symbol::TEMPLATE) if tokens.is(i + 1, Op::Less) && i >= unfinished_end => {
                    let close = parameters_end(tokens, i + 1);
                    let home = if tokens.is(close, Op::Greater) {
                        Home::Span(i, declaration_end(tokens, close))
                    } else {
                        unfinished_end = close;
                        Home::Anywhere
                    };
                    for k in i + 2..close {
                        let ends = [Op::Comma, Op::Greater, Op::Assign].iter().any(|&op| tokens.is(k + 1, op));
                        if ends && !tokens.is(k - 1, Op::Assign) {
                            add(tokens.name(k), home.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        for i in (0..tokens.len()).filter(|&i| tokens.is_word(i, Symbol::TYPENAME)) {
            if !in_template_list(tokens, i) {
                add(tokens.name(i + 1), Home::Anywhere);
            }
        }
        all.retain(|_, homes| !homes.contains(&Home::Anywhere));
        let opens_an_alias = opened.keys().any(|name| space_aliases.contains(name));
        Homes { narrow: all, opened, opens_an_alias }
    }

    fn is_opened(&self, space: Symbol, i: usize) -> bool {
        self.opened.get(&space).is_some_and(|spans| spans.iter().any(|&(start, end)| start <= i && i <= end))
    }

    pub fn hides(&self, tokens: &TokenIndex, i: usize, name: Symbol) -> Option<String> {
        let homes = self.narrow.get(&name)?;
        let space = space_of(tokens, i);
        let mut in_heir = None;
        let mut is_open = |home: &Home| match home {
            Home::Anywhere => true,
            Home::Space(path) => {
                self.opens_an_alias
                    || space.starts_with(path)
                    || path.last().is_some_and(|&name| self.is_opened(name, i))
                    || is_out_of_line(tokens, i)
            }
            Home::Class(open, close) => {
                *open < i && i < *close
                    || is_out_of_line(tokens, i)
                    || *in_heir.get_or_insert_with(|| is_in_heir(tokens, i))
            }
            Home::Span(start, end) => *start < i && i < *end,
        };
        if homes.iter().any(&mut is_open) {
            return None;
        }
        Some(match &homes[..] {
            [Home::Space(path)] => path.iter().map(|&part| format!("{}::", tokens.names.text(part))).collect(),
            _ => String::new(),
        })
    }
}

fn parameters_end(tokens: &TokenIndex, open: usize) -> usize {
    let (mut depth, mut k) = (0, open);
    while k < tokens.len() && !tokens.is(k, Op::Semicolon) && !tokens.is(k, Op::OpenBrace) {
        depth += i32::from(tokens.is(k, Op::Less)) - i32::from(tokens.is(k, Op::Greater));
        if depth == 0 {
            return k;
        }
        k = tokens.partner(k).filter(|&end| end > k).unwrap_or(k) + 1;
    }
    k
}

fn declaration_end(tokens: &TokenIndex, from: usize) -> usize {
    let mut k = from;
    while k < tokens.len() && !tokens.is(k, Op::Semicolon) {
        let end = tokens.partner(k).filter(|&end| end > k);
        if let (true, Some(end)) = (tokens.is(k, Op::OpenBrace) && tokens.block(k) != Some(Block::Init), end) {
            return end;
        }
        k = end.unwrap_or(k) + 1;
    }
    k
}

fn in_template_list(tokens: &TokenIndex, i: usize) -> bool {
    tokens.is_word(tokens.head(i), Symbol::TEMPLATE)
}

fn outer_brace(tokens: &TokenIndex, i: usize) -> Option<usize> {
    let mut up = tokens.parent(i);
    while let Some(open) = up.filter(|&open| !tokens.is(open, Op::OpenBrace)) {
        up = tokens.parent(open);
    }
    up
}

/// The names of a namespace block; none for an anonymous or `inline` one, which is open everywhere.
fn space_names(tokens: &TokenIndex, brace: usize) -> Vec<Symbol> {
    let first = tokens.head(brace);
    let at = (first..brace).find(|&k| tokens.is_word(k, Symbol::NAMESPACE)).unwrap_or(brace);
    if (first..at).any(|k| tokens.is_word(k, Symbol::INLINE)) {
        return Vec::new();
    }
    (at + 1..brace).filter_map(|k| tokens.name(k)).collect()
}

fn space_of(tokens: &TokenIndex, i: usize) -> Vec<Symbol> {
    let (mut parts, mut up) = (Vec::new(), outer_brace(tokens, i));
    while let Some(brace) = up {
        if tokens.block(brace) == Some(Block::Namespace) {
            parts.push(space_names(tokens, brace));
        }
        up = outer_brace(tokens, brace);
    }
    parts.into_iter().rev().flatten().collect()
}

fn home(tokens: &TokenIndex, i: usize) -> Home {
    let Some(brace) = outer_brace(tokens, i) else { return Home::Anywhere };
    let end = tokens.partner(brace).unwrap_or(tokens.len());
    match tokens.block(brace) {
        Some(Block::Namespace) => {
            let space = space_of(tokens, i);
            if space.is_empty() {
                Home::Anywhere
            } else {
                Home::Space(space)
            }
        }
        Some(Block::Type | Block::Enum) => Home::Class(brace, end),
        _ => Home::Span(brace, end),
    }
}

fn is_out_of_line(tokens: &TokenIndex, i: usize) -> bool {
    let mut place = i;
    while let Some(up) = tokens.parent(place) {
        place = up;
    }
    let first = tokens.head(place);
    let end = if place == i { declaration_end(tokens, i) } else { place };
    (first..end).any(|k| tokens.is(k + 1, Op::OpenParen) && tokens.is(k.wrapping_sub(1), Op::Scope))
        || tokens.is(place, Op::OpenParen) && tokens.is(place.wrapping_sub(2), Op::Scope)
}

fn is_in_heir(tokens: &TokenIndex, i: usize) -> bool {
    let mut up = outer_brace(tokens, i);
    while let Some(brace) = up {
        if tokens.block(brace) == Some(Block::Type)
            && (tokens.head(brace)..brace).any(|k| tokens.is(k, Op::Colon) && tokens.is_name(k.wrapping_sub(1)))
        {
            return true;
        }
        up = outer_brace(tokens, brace);
    }
    false
}

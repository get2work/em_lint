use crate::base::{Finding, State, Unit};

static IS_BRACKET: [bool; 256] = {
    let mut table = [false; 256];
    let mut k = 0;
    while k < 6 {
        table[b"()[]{}"[k] as usize] = true;
        k += 1;
    }
    table
};

fn closer(open: u8) -> char {
    match open {
        b'(' => ')',
        b'[' => ']',
        _ => '}',
    }
}

fn first_fault(unit: &Unit, lines: impl Iterator<Item = usize>) -> Option<(usize, String)> {
    let mut stack: Vec<(u8, usize)> = Vec::new();
    for i in lines {
        let line = unit.line(i);
        if line.starts_with('#') {
            continue;
        }
        for b in line.bytes().filter(|&b| IS_BRACKET[b as usize]) {
            match b {
                b'(' | b'[' | b'{' => stack.push((b, i)),
                b')' | b']' | b'}' => match stack.pop() {
                    None => return Some((i, format!("expected nothing, got `{}`", b as char))),
                    Some((open, _)) if closer(open) != b as char => {
                        return Some((i, format!("expected `{}` got `{}`", closer(open), b as char)));
                    }
                    Some(_) => {}
                },
                _ => {}
            }
        }
    }
    let &(open, i) = stack.first()?;
    let (want, open) = (closer(open), open as char);
    Some((i, format!("expected `{want}` got eof - `{open}` opened here is never closed")))
}

pub fn rule_balance(unit: &Unit, _state: &State) -> Vec<Finding> {
    let mut out = Vec::new();
    for (file, lines) in unit.file_lines.iter() {
        if let Some((i, message)) = first_fault(unit, lines.iter().copied()) {
            out.push(Finding::new("balance", file, unit.at(i).1, message));
        }
    }
    // An included file may open what another one closes.
    if unit.file_lines.len() > 1 && !out.is_empty() && first_fault(unit, 0..unit.line_count()).is_none() {
        out.clear();
    }
    out
}

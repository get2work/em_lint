use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::time::Instant;
use std::{env, fs, io};

use em_lint::base::*;

fn spans(m: &Match, groups: usize) -> String {
    let all: Vec<String> =
        (0..=groups).map(|k| m.span(k).map_or("-".to_string(), |(a, b)| format!("{a}:{b}"))).collect();
    all.join(",")
}

fn patterns(list: &str, text: &str, out: &mut String) {
    for row in list.split('\u{1}').filter(|row| !row.is_empty()) {
        let mut fields = row.splitn(4, '\0');
        let (Some(name), Some(flags), Some(groups), Some(source)) =
            (fields.next(), fields.next(), fields.next(), fields.next())
        else {
            continue;
        };
        let known = [('M', Flags::M), ('S', Flags::S), ('A', Flags::A)];
        let flags = known.iter().filter(|(c, _)| flags.contains(*c)).fold(Flags::NONE, |all, (_, flag)| all | *flag);
        let groups = groups.parse().unwrap_or(0);
        let pattern = Pattern::dynamic(source.to_string(), flags);
        let start = Instant::now();
        let found: Vec<String> = pattern.find_iter(text).map(|m| spans(&m, groups)).collect();
        eprintln!("{:.3} {name}", start.elapsed().as_secs_f64() * 1000.0);
        let _ = writeln!(out, "all {name} {}", found.join(" "));
        let (mut heads, mut wholes, mut at) = (Vec::new(), Vec::new(), 0);
        for (i, line) in text.split('\n').enumerate() {
            if i % 7 == 0 {
                let middle = at + line.char_indices().nth(line.chars().count() / 2).map_or(0, |(k, _)| k);
                heads.extend(pattern.match_at(text, middle).map(|m| spans(&m, groups)));
                heads.extend(pattern.match_in(text, at, middle).map(|m| spans(&m, groups)));
                wholes.extend(pattern.fullmatch(line).map(|m| format!("{i}={}", spans(&m, groups))));
                wholes.extend(pattern.search(line).map(|m| format!("{i}?{}", spans(&m, groups))));
            }
            at += line.len() + 1;
        }
        let _ = writeln!(out, "match {name} {}", heads.join(" "));
        let _ = writeln!(out, "line {name} {}", wholes.join(" "));
    }
}

fn unit(raw: &str, out: &mut String) -> Option<Unit> {
    let unit = match Unit::new(raw, "entry.em") {
        Ok(unit) => unit,
        Err(error) => {
            let _ = writeln!(out, "error {error:?}");
            return None;
        }
    };
    let _ = writeln!(out, "source {}\ntext {}", unit.source_text, unit.text.as_str());
    let _ = writeln!(out, "starts {:?}", unit.starts);
    let _ = writeln!(out, "literals {:?} {:?}", unit.literal_starts, unit.literal_ends);
    let _ = writeln!(out, "depth {:?}", unit.depth);
    for (file, lines) in unit.file_lines.iter() {
        let _ = writeln!(out, "file {file} {lines:?}");
    }
    for i in 0..unit.line_count() {
        let (file, line) = unit.at(i);
        let _ = write!(out, "at {file}:{line}");
        for (name, at, call) in unit.line_uses(i) {
            let _ = write!(out, " {name}:{at}:{}", u8::from(call));
        }
        out.push('\n');
    }
    for (at, text) in unit.statements() {
        let _ = writeln!(out, "statement {at} {}", at + text.len());
    }
    for word in identifiers(&unit.text, 0, unit.text.len()) {
        let _ = write!(out, "{}:{} ", word.start, word.end());
    }
    let _ = write!(out, "\npairs");
    for (open, close) in unit.text.index::<BracketPairs>().iter() {
        let _ = write!(out, " {open}:{close}");
    }
    let _ = write!(out, "\ndeclarations");
    for m in statement_declarations(&unit.text) {
        let _ = write!(out, " {}:{}", m.start(), m.end());
    }
    out.push('\n');
    Some(unit)
}

#[cfg(all(feature = "flow", feature = "names"))]
fn facts(unit: &Unit, out: &mut String) {
    let text = &unit.text;
    let mut known: Vec<String> = declared_names(unit).into_iter().collect();
    known.sort();
    let _ = writeln!(out, "known {}", known.join(" "));
    for (name, sites) in file_scope(unit).iter() {
        let _ = write!(out, "scope {name}");
        for site in sites {
            let _ = write!(out, " {}:{}:{}", site.file, site.line, site.offset);
        }
        out.push('\n');
    }
    let scopes = brace_scopes(text);
    for scope in &scopes {
        let kind = format!("{:?}", scope.kind).to_lowercase();
        let name = scope.name.as_deref().unwrap_or("-");
        let parent = scope.parent.map_or(-1, |k| k as i64);
        let _ = writeln!(out, "brace {} {} {kind} {name} {parent}", scope.open, scope.close);
    }
    for body in generic_bodies(unit) {
        let (name, head) = (body.name.as_deref().unwrap_or("-"), body.head.map_or(-1, |k| k as i64));
        let _ = writeln!(out, "generic {} {} {name} {head}", body.open, body.close);
    }
    let calls = called_bodies(unit);
    let mut called: Vec<usize> = calls.called.iter().copied().collect();
    called.sort_unstable();
    let mut ambiguous: Vec<&str> = calls.ambiguous.iter().map(String::as_str).collect();
    ambiguous.sort_unstable();
    let _ = writeln!(out, "called {called:?} {}", ambiguous.join(" "));
    for arm in constexpr_arms(text) {
        let _ = writeln!(out, "arm {} {} {:?}", arm.start, arm.end, arm.live);
    }
    let _ = writeln!(out, "discardable {:?}", discardable_spans(text));
    let state = State::default();
    for index in [unchecked_spans(unit, &state), uninstantiated_spans(unit, &state)] {
        let _ = writeln!(out, "spans {:?} {:?}", index.starts, index.ends);
    }
    let lines = unchecked_lines(unit);
    for i in 0..unit.line_count() {
        let (file, line) = unit.at(i);
        if lines.contains(file, line) {
            let _ = writeln!(out, "unchecked {i}");
        }
    }
    let types = |name: &str| name.len().is_multiple_of(5);
    let mut calls = String::new();
    for head in prototype_heads(unit) {
        let dll = dll_attribute(&head.attributes).map_or("error".to_string(), |yes| yes.to_string());
        let _ = writeln!(out, "prototype {} {} {dll} {}", head.name_at, head_is_extern(&head.m), head.attributes);
    }
    for (k, word) in identifiers(text, 0, text.len()).enumerate() {
        if k % 5 == 0 {
            let back = back_token(unit, word.start).map_or(-1, |k| k as i64);
            let scope = innermost(&scopes, word.start).map_or(-1, |k| k as i64);
            let (begin, openers) = statement_openers(text, word.start);
            let plain = plain_call(unit, word.start, word.end(), &scopes, &types);
            let _ = write!(calls, " {}/{back}/{scope}/{begin}/{}/{}", word.start, openers.len(), u8::from(plain));
        }
    }
    let _ = writeln!(out, "words{calls}");
}

#[cfg(not(all(feature = "flow", feature = "names")))]
fn facts(_: &Unit, _: &mut String) {}

fn timed(name: &str, rows: &mut Vec<(String, f64)>, run: impl FnOnce() -> usize) {
    let start = Instant::now();
    std::hint::black_box(run());
    rows.push((name.to_string(), start.elapsed().as_secs_f64() * 1000.0));
}

#[cfg(all(feature = "flow", feature = "names"))]
fn time_facts(unit: &Unit, rows: &mut Vec<(String, f64)>) {
    let state = State::default();
    timed("line_uses", rows, || unit.line_uses(0).count());
    timed("statements", rows, || unit.statements().count());
    timed("statement_declarations", rows, || statement_declarations(&unit.text).count());
    timed("lambdas", rows, || em_lint::flow::lambda_definitions(&unit.text, 0, unit.text.len()).len());
    timed("declared_names", rows, || declared_names(unit).len());
    timed("file_scope", rows, || file_scope(unit).len());
    timed("brace_scopes", rows, || brace_scopes(&unit.text).len());
    timed("generic_bodies", rows, || generic_bodies(unit).len());
    timed("called_bodies", rows, || called_bodies(unit).called.len());
    timed("constexpr_arms", rows, || constexpr_arms(&unit.text).len());
    timed("unchecked_spans", rows, || unchecked_spans(unit, &state).starts.len());
    timed("uninstantiated_spans", rows, || uninstantiated_spans(unit, &state).starts.len());
    timed("unchecked_lines", rows, || usize::from(unchecked_lines(unit).is_empty()));
}

#[cfg(not(all(feature = "flow", feature = "names")))]
fn time_facts(_: &Unit, _: &mut Vec<(String, f64)>) {}

fn time(raw: &str) {
    let mut best: Vec<(String, f64)> = Vec::new();
    for _ in 0..5 {
        let mut rows = Vec::new();
        let start = Instant::now();
        let Ok(unit) = Unit::new(raw, "entry.em") else { return };
        rows.push(("Unit::new".to_string(), start.elapsed().as_secs_f64() * 1000.0));
        time_facts(&unit, &mut rows);
        if best.is_empty() {
            best = rows;
        } else {
            best.iter_mut().zip(rows).for_each(|(old, new)| old.1 = old.1.min(new.1));
        }
    }
    let all: f64 = best.iter().map(|row| row.1).sum();
    let rows: Vec<String> = best.iter().map(|(name, ms)| format!("{name} {ms:.1}")).collect();
    println!("{:.2} MB {all:.1} ms: {}", raw.len() as f64 / 1e6, rows.join(", "));
}

fn steps(raw: &str) -> Vec<(String, f64)> {
    let mut rows = Vec::new();
    let mut unit = None;
    timed("strip_comments", &mut rows, || strip_comments(raw).map_or(0, |text| text.len()));
    timed("Unit::new", &mut rows, || {
        unit = Unit::new(raw, "entry.em").ok();
        0
    });
    if let Some(unit) = &unit {
        time_facts(unit, &mut rows);
        #[cfg(all(feature = "flow", feature = "names"))]
        {
            timed("prototype_heads", &mut rows, || {
                prototype_heads(unit).iter().filter(|head| dll_attribute(&head.attributes) == Ok(true)).count()
            });
            let scopes = brace_scopes(&unit.text);
            timed("innermost", &mut rows, || {
                identifiers(&unit.text, 0, unit.text.len()).filter_map(|w| innermost(&scopes, w.start)).count()
            });
            timed("back_token", &mut rows, || {
                identifiers(&unit.text, 0, unit.text.len()).filter_map(|w| back_token(unit, w.start)).count()
            });
        }
    }
    rows
}

fn growth(list: &str) {
    for unit in list.split('\u{1}').filter(|unit| !unit.is_empty()) {
        eprintln!("{unit:?}");
        for (head, tail) in [("", ""), ("", ";\n"), ("void f() {", "}\n"), ("f(", ")"), ("", "{}"), ("", "[[")] {
            let text = |size: usize| format!("{head}{}{tail}", unit.repeat(size / unit.len()));
            let mut small = steps(&text(60));
            for size in [250, 1_000, 4_000, 16_000, 64_000] {
                let large = steps(&text(size));
                let mut slow = false;
                for ((name, a), (_, b)) in small.iter().zip(&large) {
                    let ratio = b / a.max(0.01);
                    if *b > 10.0 && ratio > 8.0 {
                        slow |= *b > 100.0;
                        println!("{b:8.0} ms x{ratio:4.1} {size} {name} {unit:?} {head:?} {tail:?}");
                    }
                }
                if slow {
                    break;
                }
                small = large;
            }
        }
    }
}

fn main() -> io::Result<()> {
    let args: Vec<String> = env::args().skip(1).collect();
    let [mode, folder] = &args[..] else {
        return Err(io::Error::other("usage: base_probe patterns|unit|time FOLDER"));
    };
    if mode == "growth" {
        growth(&fs::read_to_string(folder)?);
        return Ok(());
    }
    let mut files: Vec<_> = fs::read_dir(folder)?.flatten().map(|item| item.path()).collect();
    files.sort();
    files.retain(|path| path.extension().is_some_and(|kind| kind == "raw"));
    let list = fs::read_to_string(Path::new(folder).join("patterns.txt")).unwrap_or_default();
    for path in files {
        let raw = fs::read_to_string(&path)?;
        let mut out = String::new();
        match mode.as_str() {
            "patterns" => {
                let end = raw.char_indices().nth(300_000).map_or(raw.len(), |(at, _)| at);
                patterns(&list, &raw[..end], &mut out);
            }
            "unit" => {
                if let Some(unit) = unit(&raw, &mut out) {
                    facts(&unit, &mut out);
                }
            }
            _ => {
                time(&raw);
                continue;
            }
        }
        fs::File::create(path.with_extension(format!("{mode}.rust")))?.write_all(out.as_bytes())?;
    }
    Ok(())
}

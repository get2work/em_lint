use super::kinds;
use crate::base::{HashMap, HashSet};
use crate::model::program::{DeclId, DeclKind, Flags, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprKind, List, Literal, StmtId, StmtKind};
use crate::model::tokens::TokenKind;
use crate::model::typer::Typer;
use crate::model::types::{Owner, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    TRY_ALONE "stmt", "`try` needs a `catch` after its block";
    CATCH_ALONE "stmt", "`catch` has no `try` block before it";
    CATCH_ALL_FIRST "stmt", "`catch (...)` must be the last handler";
    RETURN_IN_DEFER "stmt", "`return` cannot leave a `defer` block";
    GOTO_OUT_OF_DEFER "stmt", "`goto` cannot leave a `defer` block";
    DEFER_BREAK "stmt", "`{name}` cannot leave a `defer` block";
    LABEL_TWICE "stmt", "the label `{name}` is used twice in this function";
    GOTO_SKIPS "stmt", "`goto` skips the initialization of `{name}`";
    GOTO_INTO "stmt", "`goto` cannot jump into a `try`, `catch` or `defer` block";
    CASE_SKIPS "switch", "this label skips the initialization of `{name}`; put the case before it in braces";
}

pub(super) fn check(typer: &mut Typer) {
    let misplaced = handlers(typer);
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if let Some(body) = decl.body.filter(|_| decl.live == Live::Always && decl.kind != DeclKind::Concept) {
            if !misplaced.is_empty()
                && decl.kind == DeclKind::Lambda
                && typer.program.scope_of(decl.scope).kind == ScopeKind::Class
            {
                field_handlers(typer, id, body, &misplaced);
            }
            let mut labels = Vec::new();
            statement(typer, body, &mut labels);
            labels.sort_unstable();
            if decl.kind == DeclKind::Lambda
                && !typer.crosses(decl.scope, Program::FILE, |kind| kind == ScopeKind::Block)
            {
                labels.clear();
            }
            for pair in labels.windows(2) {
                if pair[0].0 == pair[1].0 {
                    let at = pair[1].1;
                    let before = typer.reports.len();
                    typer.refuse_name(at, &LABEL_TWICE, pair[1].0);
                    if decl.kind == DeclKind::Constructor && direct_labels(typer, body, pair) {
                        typer.mark_body(before, Some(id), at);
                    }
                }
            }
        }
    }
}

fn field_handlers(typer: &mut Typer, id: DeclId, body: StmtId, misplaced: &HashMap<u32, usize>) {
    let p = &typer.program;
    let StmtKind::Block(list) = p.stmt_kind(body) else { return };
    for stmt in p.list::<StmtId>(list) {
        let kind = p.stmt_kind(stmt);
        if matches!(kind, StmtKind::Return(_) | StmtKind::Throw(_) | StmtKind::Opaque | StmtKind::Quiet) {
            break;
        }
        let StmtKind::Try { handlers, .. } = kind else { continue };
        for handler in p.list::<StmtId>(handlers).take(handlers.len().saturating_sub(1)) {
            let Some(catch) = first_token(typer, handler).checked_sub(1) else { continue };
            let at = p.tokens.get(catch).at;
            if let Some(&index) = misplaced.get(&at) {
                typer.reports[index].local = typer.visited_body(id, at).map(crate::base::LocalCheck::Body);
            }
        }
    }
}

fn direct_labels(typer: &Typer, body: StmtId, pair: &[(Symbol, u32)]) -> bool {
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return false };
    let statements = &typer.program.lists[list.start as usize..list.end as usize];
    pair.iter().all(|&(_, at)| {
        statements.binary_search_by_key(&at, |&stmt| typer.program.stmts[stmt as usize].1.start).is_ok()
    })
}

fn handlers(typer: &mut Typer) -> HashMap<u32, usize> {
    let mut misplaced = HashMap::default();
    let templates = typer.template_spans();
    for k in 0..typer.program.tokens.len() {
        let tokens = &typer.program.tokens;
        let at = tokens.get(k).at;
        if !matches!(tokens.name(k), Some(Symbol::TRY | Symbol::CATCH)) {
            continue;
        }
        let in_template = templates.iter().any(|&(start, end)| (start..end).contains(&at));
        match tokens.name(k) {
            Some(Symbol::TRY) if tokens.is(k + 1, Op::OpenBrace) => {
                let Some(close) = tokens.partner(k + 1) else { continue };
                if tokens.name(close + 1) != Some(Symbol::CATCH) {
                    typer.refuse_name(at, &TRY_ALONE, Symbol::NONE);
                }
            }
            Some(Symbol::CATCH) if tokens.is(k + 1, Op::OpenParen) => {
                if k > 0 && !tokens.is(k - 1, Op::CloseBrace) {
                    typer.refuse_name(at, &CATCH_ALONE, Symbol::NONE);
                    continue;
                }
                let Some(body) = tokens.partner(k + 1).map(|close| close + 1) else { continue };
                let Some(end) = tokens.partner(body).filter(|_| tokens.is(body, Op::OpenBrace)) else { continue };
                let is_all = tokens.is(k + 2, Op::Ellipsis) && !in_template;
                if is_all && tokens.name(end + 1) == Some(Symbol::CATCH) {
                    let before = typer.reports.len();
                    typer.refuse_name(at, &CATCH_ALL_FIRST, Symbol::NONE);
                    if typer.reports.len() > before {
                        misplaced.insert(at, before);
                    }
                }
            }
            _ => {}
        }
    }
    misplaced
}

fn first_token(typer: &Typer, stmt: StmtId) -> u32 {
    typer.program.tokens.at_offset(typer.program.stmts[stmt.0 as usize].1.start)
}

fn label(typer: &Typer, stmt: StmtId) -> Option<Symbol> {
    let k = first_token(typer, stmt);
    let tokens = &typer.program.tokens;
    let quiet = matches!(typer.program.stmt_kind(stmt), StmtKind::Quiet) && tokens.is(k + 1, Op::Colon);
    tokens.name(k).filter(|name| quiet && !name.is_reserved())
}

fn statement(typer: &mut Typer, stmt: StmtId, labels: &mut Vec<(Symbol, u32)>) {
    if let Some(name) = label(typer, stmt) {
        labels.push((name, typer.program.stmts[stmt.0 as usize].1.start));
        return;
    }
    match typer.program.stmt_kind(stmt) {
        StmtKind::Block(list) => {
            for k in list.start..list.end {
                statement(typer, StmtId(typer.program.lists[k as usize]), labels);
            }
            jumps(typer, list);
        }
        StmtKind::If { yes, no, constant, .. } => {
            if !constant {
                statement(typer, yes, labels);
                if let Some(no) = no {
                    statement(typer, no, labels);
                }
            }
        }
        StmtKind::While { body, .. }
        | StmtKind::Do { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Each { body, .. } => {
            statement(typer, body, labels);
        }
        StmtKind::Switch { body, .. } => {
            statement(typer, body, labels);
            cases(typer, body);
        }
        StmtKind::Try { body, handlers } => {
            statement(typer, body, labels);
            for k in handlers.start..handlers.end {
                statement(typer, StmtId(typer.program.lists[k as usize]), labels);
            }
        }
        StmtKind::Defer(inner) => {
            leaves_defer(typer, inner);
            let (mut found, mut own) = (Vec::new(), Vec::new());
            gotos(typer, inner, &mut found);
            statement(typer, inner, &mut own);
            let names: HashSet<Symbol> = own.iter().map(|&(name, _)| name).collect();
            for (target, at) in found {
                if !names.contains(&target) {
                    typer.refuse_name(at, &GOTO_OUT_OF_DEFER, target);
                }
            }
            labels.append(&mut own);
        }
        _ => {}
    }
}

fn initialized(typer: &mut Typer, stmt: StmtId) -> Option<Symbol> {
    let StmtKind::Local(locals) = typer.program.stmt_kind(stmt) else { return None };
    typer.program.list::<DeclId>(locals).collect::<Vec<_>>().into_iter().find_map(|id| {
        let decl = *typer.program.decl(id);
        let ty = typer.declared(id);
        let constructs = match typer.types.kind(ty.id) {
            TyKind::Class(Owner::Library(k), _) => {
                matches!(typer.library.type_name(k), "std::string" | "std::vector" | "std::map")
            }
            _ => typer.plain_class(ty).is_some_and(|class| {
                let initializes = |id: DeclId| {
                    let member = typer.program.decl(id);
                    let with_value = member.kind == DeclKind::Field && !member.flags.has(Flags::STATIC);
                    member.kind == DeclKind::Constructor || with_value && matches!(member.init, Init::Value(_))
                };
                typer.is_plain_class(class) && typer.members_of(class).into_iter().any(initializes)
            }),
        };
        let skipped = (decl.init != Init::None || constructs)
            && !decl.flags.has(Flags::STATIC)
            && !decl.flags.has(Flags::CONSTEXPR)
            && !typer.is_thread_local(&decl);
        skipped.then_some(decl.name)
    })
}

fn cases(typer: &mut Typer, body: StmtId) {
    let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return };
    let mut skipped = None;
    for k in list.start..list.end {
        let stmt = StmtId(typer.program.lists[k as usize]);
        if let StmtKind::Case(label) = typer.program.stmt_kind(stmt) {
            if let Some((name, checked)) = skipped {
                let before = typer.reports.len();
                typer.refuse_name(typer.program.stmts[stmt.0 as usize].1.start, &CASE_SKIPS, name);
                if checked && typer.reports.len() > before {
                    let body = label.and_then(|expr| typer.case_bodies.get(&expr));
                    typer.reports[before].local = body.copied().map(crate::base::LocalCheck::Body);
                }
                return;
            }
        }
        skipped = skipped.or_else(|| {
            let name = initialized(typer, stmt)?;
            let StmtKind::Local(locals) = typer.program.stmt_kind(stmt) else { return None };
            let checked = locals.len() == 1 && typer.program.list::<DeclId>(locals).any(|id| {
                let decl = typer.program.decl(id);
                matches!(decl.init, Init::Value(expr) if matches!(typer.program.expr_kind(expr), ExprKind::Literal(Literal::Number(..))))
            });
            Some((name, checked))
        });
    }
}

fn goto_of(typer: &Typer, stmt: StmtId) -> Option<Symbol> {
    let k = first_token(typer, stmt);
    let tokens = &typer.program.tokens;
    let quiet = matches!(typer.program.stmt_kind(stmt), StmtKind::Quiet) && tokens.name(k) == Some(Symbol::GOTO);
    tokens.name(k + 1).filter(|_| quiet)
}

fn gotos(typer: &Typer, stmt: StmtId, out: &mut Vec<(Symbol, u32)>) {
    if let Some(target) = goto_of(typer, stmt) {
        out.push((target, typer.program.stmts[stmt.0 as usize].1.start));
        return;
    }
    match typer.program.stmt_kind(stmt) {
        StmtKind::Block(list) => {
            for k in list.start..list.end {
                gotos(typer, StmtId(typer.program.lists[k as usize]), out);
            }
        }
        StmtKind::If { yes, no, constant: false, .. } => {
            gotos(typer, yes, out);
            if let Some(no) = no {
                gotos(typer, no, out);
            }
        }
        StmtKind::While { body, .. }
        | StmtKind::Do { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Each { body, .. }
        | StmtKind::Switch { body, .. } => gotos(typer, body, out),
        _ => {}
    }
}

/// What the statements of one block hold, by the number of the statement.
#[derive(Default)]
struct Targets {
    labels: HashMap<Symbol, Vec<usize>>,
    /// Labels in the blocks among them, with what is initialized in front of the label.
    inner: HashMap<Symbol, Vec<(usize, Option<Symbol>)>>,
    guarded: HashSet<Symbol>,
    /// The next statement that initializes something, from each of them on.
    next: Vec<Option<(usize, Symbol)>>,
}

impl Targets {
    fn of(typer: &mut Typer, stmts: &[StmtId]) -> Targets {
        let mut out = Targets { next: vec![None; stmts.len() + 1], ..Targets::default() };
        for (k, &stmt) in stmts.iter().enumerate() {
            if let Some(name) = label(typer, stmt) {
                out.labels.entry(name).or_default().push(k);
            }
            guarded(typer, stmt, &mut out.guarded);
            let block = match typer.program.stmt_kind(stmt) {
                StmtKind::While { body, .. } | StmtKind::For { body, .. } => body,
                _ => stmt,
            };
            let StmtKind::Block(inner) = typer.program.stmt_kind(block) else { continue };
            let (mut first, mut met) = (None, HashSet::default());
            for one in typer.program.list::<StmtId>(inner).collect::<Vec<_>>() {
                if let Some(name) = label(typer, one).filter(|&name| met.insert(name)) {
                    out.inner.entry(name).or_default().push((k, first));
                }
                first = first.or_else(|| initialized(typer, one));
            }
        }
        for k in (0..stmts.len()).rev() {
            out.next[k] = initialized(typer, stmts[k]).map(|name| (k, name)).or(out.next[k + 1]);
        }
        out
    }

    fn initialized_between(&self, start: usize, end: usize) -> Option<Symbol> {
        self.next[start].filter(|&(k, _)| k < end).map(|(_, name)| name)
    }
}

fn jumps(typer: &mut Typer, list: List) {
    let stmts: Vec<StmtId> = typer.program.list(list).collect();
    let mut found = Vec::new();
    for (k, &stmt) in stmts.iter().enumerate() {
        let mut own = Vec::new();
        gotos(typer, stmt, &mut own);
        found.extend(own.into_iter().map(|(target, at)| (k, target, at)));
    }
    if found.is_empty() {
        return;
    }
    let targets = Targets::of(typer, &stmts);
    for (k, target, at) in found {
        let ahead = targets.labels.get(&target).and_then(|all| all.get(all.partition_point(|&other| other <= k)));
        if let Some(name) = ahead.and_then(|&end| targets.initialized_between(k + 1, end)) {
            typer.refuse_name(at, &GOTO_SKIPS, name);
        }
        for &(other, inside) in targets.inner.get(&target).into_iter().flatten().filter(|&&(other, _)| other != k) {
            let passed = if other > k { targets.initialized_between(k + 1, other) } else { None };
            if let Some(name) = passed.or(inside) {
                typer.refuse_name(at, &GOTO_SKIPS, name);
            }
        }
        if goto_of(typer, stmts[k]) == Some(target) && targets.guarded.contains(&target) {
            typer.refuse_name(at, &GOTO_INTO, target);
        }
    }
}

fn guarded(typer: &Typer, stmt: StmtId, out: &mut HashSet<Symbol>) {
    let mut left: Vec<StmtId> = match typer.program.stmt_kind(stmt) {
        StmtKind::Try { body, handlers } => {
            std::iter::once(body).chain(typer.program.list::<StmtId>(handlers)).collect()
        }
        StmtKind::Defer(inner) => vec![inner],
        _ => return,
    };
    while let Some(one) = left.pop() {
        match typer.program.stmt_kind(one) {
            StmtKind::Block(list) => left.extend(typer.program.list::<StmtId>(list)),
            _ => out.extend(label(typer, one)),
        }
    }
}

fn leaves_defer(typer: &mut Typer, inner: StmtId) {
    if let StmtKind::While { body, .. } = typer.program.stmt_kind(inner) {
        let StmtKind::Block(list) = typer.program.stmt_kind(body) else { return };
        for stmt in typer.program.list::<StmtId>(list).collect::<Vec<_>>() {
            if let StmtKind::Return(_) = typer.program.stmt_kind(stmt) {
                typer.refuse_name(typer.program.stmts[stmt.0 as usize].1.start, &RETURN_IN_DEFER, Symbol::NONE);
            }
        }
        return;
    }
    let stmts: Vec<StmtId> = match typer.program.stmt_kind(inner) {
        StmtKind::Block(list) => typer.program.list(list).collect(),
        StmtKind::If { yes, no, constant: false, .. } => [Some(yes), no].into_iter().flatten().collect(),
        _ => vec![inner],
    };
    if !matches!(stmts[..], [only] if only == inner) {
        return stmts.into_iter().for_each(|stmt| leaves_defer(typer, stmt));
    }
    for stmt in stmts {
        let k = first_token(typer, stmt);
        let at = typer.program.tokens.get(k).at;
        match typer.program.tokens.get(k).kind {
            TokenKind::Name(word @ (Symbol::BREAK | Symbol::CONTINUE)) => typer.refuse_name(at, &DEFER_BREAK, word),
            TokenKind::Name(Symbol::RETURN) => typer.refuse_name(at, &RETURN_IN_DEFER, Symbol::NONE),
            _ => {}
        }
    }
}

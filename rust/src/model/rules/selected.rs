use std::collections::BTreeMap;

use super::{declarations, templates, LocalCheck, Problem, Typer};
use crate::model::library::LibraryName;
use crate::model::program::{DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, StmtId, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Number, TyKind};
use crate::model::words::{Op, Symbol};

impl Typer {
    pub(in crate::model) fn selected_size(&mut self, test: ExprId) -> Option<bool> {
        let ExprKind::Binary { op, left, right } = self.program.expr_kind(test) else { return None };
        let p = &self.program;
        let tokens = &p.tokens;
        let first = tokens.at_offset(self.start(test));
        if p.expr_kind(left) != ExprKind::SizeOf
            || tokens.name(first) != Some(Symbol::SIZEOF)
            || !tokens.is(first + 1, Op::OpenParen)
            || tokens.partner(first + 1) != Some(first + 3)
            || !tokens.is(first + 4, op)
            || self.start(right) != tokens.get(first + 5).at
            || p.expr_span(test).end != tokens.get(first + 5).end
        {
            return None;
        }
        let bound = self.number_at(first + 5)?;
        let name = tokens.name(first + 2)?;
        let at = tokens.get(first + 2).at;
        let scope = *p.homes.get(&left)?;
        let number = match p.find(&[name], false, scope, at, &self.library) {
            Found::Nothing => Number::named(tokens.names.text(name))?,
            Found::Decl(id) => {
                let alias = p.decl(id);
                if alias.kind != DeclKind::Alias
                    || alias.scope != Program::FILE
                    || alias.at >= at
                    || !alias.templates.is_empty()
                    || !p.scope_of(Program::FILE).named(name).eq([id])
                {
                    return None;
                }
                let TypeNode::Named { path, .. } = p.node(alias.ty?) else { return None };
                let [part] = p.path(path) else { return None };
                let number = Number::named(tokens.names.text(part.name))?;
                let ty = self.resolve(alias.ty?);
                (self.types.kind(ty.id) == TyKind::Number(number)).then_some(number)?
            }
            _ => return None,
        };
        let size = i64::from(number.bits().max(8) / 8);
        let selected = match op {
            Op::Greater => size > bound,
            Op::Equal => size == bound,
            _ => return None,
        };
        (self.constant(test)? == Constant::Int(selected.into())).then_some(selected)
    }
}

fn operation(typer: &Typer, id: DeclId, index: usize) -> bool {
    let report = typer.reports[index];
    let Problem::Other { kind, parts } = report.problem else { return false };
    let p = &typer.program;
    let decl = p.decl(id);
    let Some(TypeNode::Named { path, scope }) = decl.ty.map(|node| p.node(node)) else { return false };
    let head = typer.head_of(decl);
    let name = typer.token_of(decl);
    let tokens = &p.tokens;
    if kind == &declarations::ALIGNED_LESS || kind == &declarations::ALIGNED_MORE {
        return report.at == decl.at
            && name == head + 5
            && Number::named(typer.text_of(head + 4)).is_some()
            && typer.number_at(head + 2).is_some_and(|n| n > 0 && n & (n - 1) == 0);
    }
    if decl.init != Init::None || report.at < tokens.get(head).at || report.at >= decl.at {
        return false;
    }
    if kind == &templates::ELEMENT {
        let Found::Library(LibraryName::Type(k)) = p.find_path(path, scope, &typer.library) else { return false };
        return report.at == tokens.get(head).at
            && p.path(path).len() == 2
            && typer.library.type_name(k) == "std::vector"
            && (name == head + 6 && tokens.name(head + 4) == Some(Symbol::VOID)
                || name == head + 7
                    && Number::named(typer.text_of(head + 4)).is_some()
                    && tokens.is(head + 5, Op::Amp));
    }
    let [part] = p.path(path) else { return false };
    let Some(args) = part.args else { return false };
    let Found::Decl(class) = p.find_path(path, scope, &typer.library) else { return false };
    let owner = p.decl(class);
    if owner.kind != DeclKind::Class
        || owner.scope != Program::FILE
        || owner.at >= decl.at
        || !p.scope_of(Program::FILE).named(owner.name).eq([class])
        || owner.templates.len() != args.len()
        || owner.constraint.is_some()
        || owner.arguments.is_some()
        || owner.flags.has(Flags::SPECIALIZED.with(Flags::INCOMPLETE))
    {
        return false;
    }
    if !matches!(args.len(), 1 | 2) {
        return false;
    }
    let given = p.list::<TypeNodeId>(args);
    let params = p.list::<DeclId>(owner.templates);
    let Some(TypeNode::Value(value)) = given.last().map(|node| p.node(node)) else { return false };
    let Some(param) = params.last().map(|id| p.decl(id)) else { return false };
    let first = tokens.at_offset(report.at);
    let negative = tokens.is(first, Op::Minus);
    let number = first + u32::from(negative);
    let Some(magnitude) = typer.number_at(number) else { return false };
    kind == &templates::VALUE_RANGE
        && typer.start(value) == report.at
        && param.kind == DeclKind::ValueParameter
        && param.name == parts.names[0]
        && !param.flags.has(Flags::PACK)
        && (first == head + 2 && args.len() == 1
            || first == head + 4 && args.len() == 2 && Number::named(typer.text_of(head + 2)).is_some())
        && parts.numbers[0] == if negative { -magnitude } else { magnitude }
        && p.expr_span(value).end == tokens.get(number).end
        && number + 2 == name
}

pub(super) fn check(typer: &mut Typer) {
    let p = &typer.program;
    if p.extent != Extent::Whole || !p.stuck.is_empty() || !p.unread.is_empty() {
        return;
    }
    let kinds =
        [&templates::VALUE_RANGE, &templates::ELEMENT, &declarations::ALIGNED_LESS, &declarations::ALIGNED_MORE];
    let candidate = |(index, report): (_, &crate::model::problem::Report)| {
        let Problem::Other { kind, .. } = report.problem else { return None };
        (!report.in_instance && report.live == Live::Always && kinds.contains(&kind)).then_some((report.at, index))
    };
    let candidates: BTreeMap<_, _> = typer.reports.iter().enumerate().filter_map(candidate).collect();
    if candidates.is_empty() || !typer.is_whole() {
        return;
    }
    for id in typer.all_decls() {
        let Some(body) = typer.selection_body(id) else { continue };
        for k in body.start..body.end {
            let stmt = typer.program.lists[k as usize];
            let (kind, span) = typer.program.stmts[stmt as usize];
            let StmtKind::If { first: None, test: Some(test), yes, no, constant: true } = kind else { continue };
            if candidates.range(span.start..span.end).next().is_none() {
                continue;
            }
            let Some(selected) = typer.selected_size(test) else { continue };
            let Some(arm) = (if selected { Some(yes) } else { no }) else { continue };
            let StmtKind::Block(items) = typer.program.stmt_kind(arm) else { continue };
            for inner in typer.program.list::<StmtId>(items) {
                let (kind, span) = typer.program.stmts[inner.0 as usize];
                let StmtKind::Local(list) = kind else { continue };
                let Some(local) = typer.program.list(list).next().filter(|_| list.len() == 1) else { continue };
                let decl = typer.program.decl(local);
                let scope = typer.program.scope_of(decl.scope);
                if decl.kind != DeclKind::Variable
                    || decl.live != Live::Always
                    || scope.kind != ScopeKind::Block
                    || scope.unsure
                    || !scope.opened.is_empty()
                    || typer.inactive_locals.contains(&local)
                {
                    continue;
                }
                for (&at, &index) in candidates.range(span.start..span.end) {
                    if operation(typer, local, index) {
                        let check = LocalCheck::SelectedDeclaration {
                            test: typer.start(test),
                            selected,
                            start: span.start,
                            end: span.end,
                            at,
                        };
                        typer.reports[index].local = Some(check);
                    }
                }
            }
        }
    }
}

impl Typer {
    fn selection_body(&self, id: DeclId) -> Option<List> {
        let function = self.program.decl(id);
        let StmtKind::Block(body) = self.program.stmt_kind(function.body?) else { return None };
        (function.kind == DeclKind::Function
            && function.scope == Program::FILE
            && function.live == Live::Always
            && function.arguments.is_none()
            && function.templates.is_empty()
            && function.constraint.is_none()
            && !function.flags.has(Flags::SPECIALIZED)
            && self.bodies.contains_key(&id))
        .then_some(body)
    }

    #[cfg(feature = "cli")]
    pub(crate) fn size_branches(&mut self) -> crate::base::HashMap<usize, bool> {
        let mut branches = crate::base::HashMap::default();
        let p = &self.program;
        if p.extent != Extent::Whole || !p.stuck.is_empty() || !p.unread.is_empty() || !self.is_whole() {
            return branches;
        }
        for id in self.all_decls() {
            let Some(body) = self.selection_body(id) else { continue };
            for k in body.start..body.end {
                let stmt = self.program.lists[k as usize];
                let (kind, span) = self.program.stmts[stmt as usize];
                let StmtKind::If { first: None, test: Some(test), yes, no, constant: true } = kind else { continue };
                if crate::base::in_span(self.after_exits(), span.start as usize) {
                    continue;
                }
                let Some(selected) = self.selected_size(test) else { continue };
                for arm in [Some(yes), no].into_iter().flatten() {
                    let (StmtKind::Block(_), span) = self.program.stmts[arm.0 as usize] else { continue };
                    branches.insert(span.start as usize, selected == (arm == yes));
                }
            }
        }
        branches
    }
}

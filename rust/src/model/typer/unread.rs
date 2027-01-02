use super::body::NO_INITIALIZER;
use super::init::MIXED;
use super::Typer;
use crate::model::problem::{Kind, Problem};
use crate::model::program::{Decl, DeclKind, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::tokens::TokenKind;
use crate::model::words::{Op, Symbol};

/// Checked together with the grammar, also where nothing else is.
static FORMS: &[&Kind] = &[&NO_INITIALIZER, &MIXED];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Usage {
    None,
    Named,
    Aliased,
    Made,
}

impl Typer {
    /// Only the grammar is checked in `template<> struct S<int32> { ... }` if nothing uses `S<int32>`, and in a class inside a `get` or `set`.
    pub(super) fn drop_unread(&mut self) {
        self.record_demand();
        if self.reports.is_empty() {
            return;
        }
        let mut unread = Vec::new();
        for decl in self.program.decls.iter() {
            self.unread_bodies(decl, &mut unread);
        }
        #[cfg(feature = "cli")]
        if !unread.is_empty() {
            super::demand::nested_defaults(self);
        }
        self.reports.retain(|report| {
            matches!(report.local, Some(crate::base::LocalCheck::NestedDefault { .. }))
                || matches!(report.problem, Problem::Other { kind, .. } if FORMS.contains(&kind))
                || !unread.iter().any(|&(start, end)| start <= report.at && report.at < end)
        });
    }

    fn unread_bodies(&self, class: &Decl, unread: &mut Vec<(u32, u32)>) {
        let Some(inner) = class.inner.filter(|_| class.kind == DeclKind::Class) else { return };
        let full = class.flags.has(Flags::SPECIALIZED) && class.templates.is_empty();
        let local = matches!(self.program.scope_of(class.scope).kind, ScopeKind::Block | ScopeKind::Function);
        if !(full || local) {
            return;
        }
        let Some((open, close)) = self.braces(class) else { return };
        let usage = if full && !self.instances.demanded.contains(&class.at) {
            self.usage_of_specialization(class, (open, close))
        } else {
            Usage::Made
        };
        if usage == Usage::None || local && self.is_in_accessor(class) {
            let tokens = &self.program.tokens;
            unread.push((tokens.get(open).at, tokens.get(close).at));
        } else if usage != Usage::Made {
            let scope = self.program.scope_of(inner);
            let alias = usage == Usage::Aliased
                && !scope.unsure
                && !scope.decls().any(|id| self.program.decl(id).kind == DeclKind::Constructor);
            for field in scope.decls().map(|id| self.program.decl(id)) {
                if let (DeclKind::Field, Init::Value(value) | Init::Braces(value)) = (field.kind, field.init) {
                    if alias && !field.flags.has(Flags::STATIC) && self.direct_field_call(value) {
                        continue;
                    }
                    let span = self.program.expr_span(value);
                    unread.push((span.start, span.end));
                }
            }
        }
    }

    fn direct_field_call(&self, value: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(value) else { return false };
        let Found::Functions(ids) = self.program.found(callee, &self.library) else { return false };
        let [id] = ids[..] else { return false };
        let function = self.program.decl(id);
        function.scope == Program::FILE
            && function.body.is_some()
            && function.templates.is_empty()
            && function.constraint.is_none()
            && !function.flags.has(Flags::VARIADIC)
            && args.len() > function.params.len()
            && self.program.list(args).all(|arg| matches!(self.program.expr_kind(arg), ExprKind::Literal(_)))
    }

    fn is_in_accessor(&self, class: &Decl) -> bool {
        let mut next = Some(class.scope);
        while let Some(scope) = next.map(|scope| self.program.scope_of(scope)) {
            if let Some(owner) = scope.owner.filter(|_| scope.kind == ScopeKind::Function) {
                let owner = self.program.decl(owner);
                let word = self.program.tokens.at_offset(owner.at);
                if owner.kind == DeclKind::Function && self.program.tokens.is(word + 1, Op::OpenBrace) {
                    return true;
                }
            }
            next = scope.parent;
        }
        false
    }

    fn braces(&self, decl: &Decl) -> Option<(u32, u32)> {
        let tokens = &self.program.tokens;
        let head = tokens.at_offset(decl.at);
        let open = (head..tokens.len())
            .take_while(|&k| !tokens.is(k, Op::Semicolon))
            .find(|&k| tokens.is(k, Op::OpenBrace))?;
        Some((open, tokens.partner(open)?))
    }

    fn usage_of_specialization(&self, class: &Decl, (open, close): (u32, u32)) -> Usage {
        let tokens = &self.program.tokens;
        let head = tokens.at_offset(class.at);
        let Some((written, _)) = self.written_arguments(head) else { return Usage::Made };
        let is_definition = |behind: u32| {
            tokens.is(behind, Op::Scope)
                && self.program.decls.iter().any(|decl| decl.at == tokens.get(behind + 1).at && decl.body.is_some())
        };
        (0..tokens.len())
            .filter(|&k| k != head && !(open < k && k < close) && tokens.name(k) == Some(class.name))
            .filter_map(|k| self.written_arguments(k).map(|(found, behind)| (k, found, behind)))
            .filter(|(k, found, behind)| {
                *found == written && !is_definition(*behind) && !self.is_unread_use(*k, *behind)
            })
            .map(|(k, _, behind)| {
                if self.makes_object(k, behind) {
                    Usage::Made
                } else if class.scope == Program::FILE
                    && tokens.is(behind, Op::Semicolon)
                    && k >= 3
                    && tokens.name(k - 3) == Some(Symbol::USING)
                    && tokens.is(k - 1, Op::Assign)
                    && tokens.name(k - 2).is_some_and(|name| {
                        self.program.scope_of(Program::FILE).named(name).any(|id| {
                            let alias = self.program.decl(id);
                            alias.kind == DeclKind::Alias
                                && alias.at == tokens.get(k - 2).at
                                && alias.templates.is_empty()
                        })
                    })
                {
                    Usage::Aliased
                } else {
                    Usage::Named
                }
            })
            .max()
            .unwrap_or(Usage::None)
    }

    /// A field `S<int32>* p;`, a declaration `template<> struct S<int32>;`, a template, a branch of `if constexpr`
    fn is_unread_use(&self, at: u32, behind: u32) -> bool {
        let tokens = &self.program.tokens;
        let is_class_word = |k: u32| matches!(tokens.name(k), Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION));
        if tokens.is(behind, Op::Semicolon) && at > 1 && is_class_word(at - 1) && tokens.is(at - 2, Op::Greater) {
            return true;
        }
        let place = tokens.get(at).at;
        let name = (behind..tokens.len()).find(|&k| !tokens.is(k, Op::Star)).unwrap_or(behind);
        let is_field = |decl: &Decl| decl.kind == DeclKind::Field && decl.at == tokens.get(name).at;
        if name > behind && self.program.decls.iter().any(is_field) {
            return true;
        }
        let in_template = |decl: &Decl| {
            let open = !decl.templates.is_empty() || decl.live == Live::WhenInstantiated;
            let body = decl.body.map(|body| self.program.stmts[body.0 as usize].1);
            let class = || self.braces(decl).map(|(open, close)| (tokens.get(open).at, tokens.get(close).at));
            let span = body.map(|span| (span.start, span.end));
            open && decl.at < place
                && span
                    .or_else(|| class().filter(|_| decl.kind == DeclKind::Class && decl.inner.is_some()))
                    .is_some_and(|(_, end)| place < end)
        };
        self.program.decls.iter().any(in_template) || self.is_in_constexpr_branch(at)
    }

    fn is_in_constexpr_branch(&self, at: u32) -> bool {
        let tokens = &self.program.tokens;
        (1..at).filter(|&k| tokens.name(k) == Some(Symbol::CONSTEXPR) && tokens.name(k - 1) == Some(Symbol::IF)).any(
            |k| {
                let mut next = tokens.partner(k + 1).map(|close| close + 1);
                while let Some(open) = next {
                    let end = tokens.partner(open).unwrap_or_else(|| self.end_of_statement(open));
                    if open <= at && at <= end {
                        return true;
                    }
                    next = (tokens.name(end + 1) == Some(Symbol::ELSE)).then_some(end + 2);
                }
                false
            },
        )
    }

    fn end_of_statement(&self, from: u32) -> u32 {
        let tokens = &self.program.tokens;
        (from..tokens.len()).find(|&k| tokens.is(k, Op::Semicolon)).unwrap_or(tokens.len())
    }

    /// Only then the values of the fields are read: `S<int32> a;`, `S<int32>()`, `new S<int32>`, a base, a result.
    fn makes_object(&self, at: u32, behind: u32) -> bool {
        let tokens = &self.program.tokens;
        let opens = |k: u32| tokens.is(k, Op::OpenParen) || tokens.is(k, Op::OpenBrace);
        let ends = |k: u32| tokens.is(k, Op::Semicolon) || tokens.is(k, Op::Assign) || tokens.is(k, Op::Comma);
        let named = tokens.name(behind).is_some() && (opens(behind + 1) || ends(behind + 1));
        let is_parameter = named && tokens.is(behind + 1, Op::Comma);
        at > 0 && tokens.name(at - 1) == Some(Symbol::NEW) || opens(behind) || named && !is_parameter
    }

    fn written_arguments(&self, at: u32) -> Option<(Vec<TokenKind>, u32)> {
        let tokens = &self.program.tokens;
        let (mut depth, mut found) = (0, Vec::new());
        for k in at + 1..tokens.len() {
            let kind = tokens.get(k).kind;
            match kind {
                TokenKind::Op(Op::Less) => depth += 1,
                TokenKind::Op(Op::Greater) => depth -= 1,
                TokenKind::Op(Op::Semicolon | Op::OpenBrace) => return None,
                _ => {}
            }
            found.push(kind);
            if depth == 0 {
                return (found.len() > 1).then_some((found, k + 1));
            }
        }
        None
    }
}

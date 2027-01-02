mod accessors;
mod ambiguous;
#[cfg(test)]
mod answers;
mod attributes;
mod bodiless;
mod classes;
mod code;
mod constants;
mod copies;
mod declarations;
mod duplicated;
mod early;
mod field_defaults;
mod format;
mod formation;
mod forwarded;
mod handed;
mod hidden_types;
mod imports;
mod jumps;
mod lambdas;
mod lifetime;
mod method;
mod obligations;
mod operators;
mod places;
mod property_ops;
mod qualified;
mod selected;
mod storage;
mod sums;
mod templates;
#[cfg(test)]
mod tests;
mod too_early;
mod undecided;

pub(super) use formation::parameter as template_parameter;
pub(super) use templates::MISSING_ENUMERATOR;
pub(super) use too_early::MISSING_PARAMETER_TYPE;

use super::problem::{Kind, Parts, Problem};
use super::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use super::syntax::{ExprId, ExprKind, Span, TypeNode, TypeNodeId};
use super::typer::{Answer, Context, Typer, Use, Value};
use super::types::{Owner, QTy, TyKind};
use super::words::{Op, Symbol};
use crate::base::{in_span, HashMap, LocalCheck, LocalPart};

const CLASS: &str = "class";
const CONSTANT: &str = "constant";
const DECLARATION: &str = "declaration";

macro_rules! kinds {
    ($($name:ident $rule:expr, $text:literal;)*) => {
        $(pub(super) static $name: crate::model::problem::Kind = crate::model::problem::Kind {
            rule: $rule,
            text: $text,
            live: &[crate::model::program::Live::Always],
            silent: None,
        };)*
    };
}
use kinds;

pub(super) fn advisory(kind: &Kind) -> bool {
    kind == &format::WIDE_FORMAT || kind == &super::typer::DELETE_NOTHING
}

pub(super) fn allows_redeclaration(kind: &Kind) -> bool {
    use declarations::{HOST_ALIAS, HOST_ENUMERATOR, HOST_NAME, HOST_NAMESPACE};
    [&HOST_NAMESPACE, &HOST_NAME, &HOST_ALIAS, &HOST_ENUMERATOR].contains(&kind)
}

pub fn check(typer: &mut Typer) {
    typer.read_late_specifiers();
    let known = typer.reports.len();
    let mut classes = classes::Classes::default();
    classes::check(typer, &mut classes);
    declarations::check(typer);
    operators::check(typer);
    sums::check(typer);
    templates::check(typer);
    hidden_types::check(typer);
    too_early::check(typer);
    attributes::check(typer);
    formation::check(typer);
    imports::check(typer);
    jumps::check(typer);
    lambdas::check(typer);
    constants::check(typer);
    handed::check(typer);
    code::check(typer, &mut classes);
    bodiless::check(typer);
    early::check(typer);
    drop_unread(typer, known);
    method::check(typer, known);
    field_defaults::operations(typer);
    property_ops::check(typer);
}

pub fn check_instances(typer: &mut Typer) {
    let known = typer.reports.len();
    lambdas::transfers(typer);
    code::check_instances(typer, &mut classes::Classes::default());
    drop_unread(typer, known);
    field_defaults::drop_unused(typer);
    accessors::check(typer);
    selected::check(typer);
    obligations::check(typer);
}

fn drop_unread(typer: &mut Typer, known: usize) {
    let unread = typer.default_arguments();
    let mut own = typer.reports.split_off(known);
    if own.is_empty() {
        return;
    }
    let replaced = typer.replaced_defaults();
    own.retain(|report| {
        let before = unread.partition_point(|&(start, _)| start <= report.at);
        let is_unread = unread[..before].iter().rev().take(8).any(|&(_, end)| report.at < end);
        !is_unread && !in_span(&replaced, report.at as usize)
    });
    typer.reports.append(&mut own);
}

impl Typer {
    fn refuse(&mut self, at: u32, kind: &'static Kind, parts: Parts) {
        self.within(Context::default(), |typer| typer.report(at, Problem::Other { kind, parts }, &[]));
    }

    fn mark_body(&mut self, before: usize, function: Option<DeclId>, at: u32) {
        let Some(function) = function else { return };
        let Some([report]) = self.reports.get(before..) else { return };
        if report.at == at && !report.in_instance && report.local.is_none() {
            self.reports[before].local = self.visited_body(function, at).map(LocalCheck::Body);
        }
    }

    fn field_closure(&self, scope: ScopeId) -> Option<DeclId> {
        let block = self.program.scope_of(scope);
        if block.kind != ScopeKind::Block || block.unsure {
            return None;
        }
        let function = self.program.scope_of(block.parent?);
        let id = function.owner?;
        let lambda = self.program.decl(id);
        (function.kind == ScopeKind::Function
            && !function.unsure
            && lambda.kind == DeclKind::Lambda
            && self.program.scope_of(lambda.scope).kind == ScopeKind::Class)
            .then_some(id)
    }

    fn refuse_local(&mut self, decl: &Decl, at: u32, kind: &'static Kind, parts: Parts) {
        let before = self.reports.len();
        self.refuse(at, kind, parts);
        let scope = self.program.scope_of(decl.scope);
        if decl.kind != DeclKind::Variable
            || decl.live != Live::Always
            || scope.kind != ScopeKind::Block
            || scope.unsure
            || parts.types.iter().flatten().any(|&ty| self.is_open(ty))
        {
            return;
        }
        let Some(parent) = scope.parent.map(|id| self.program.scope_of(id)) else { return };
        if parent.kind == ScopeKind::Function && !parent.unsure {
            self.mark_body(before, parent.owner, at);
        }
    }

    fn local_check(&self, member: &Decl, part: LocalPart) -> Option<LocalCheck> {
        let program = &self.program;
        if program.extent != Extent::Whole || !program.stuck.is_empty() {
            return None;
        }
        let mut scope = program.scope_of(member.scope);
        if scope.kind == ScopeKind::Enum {
            scope = program.scope_of(scope.parent?);
        }
        let class = scope.owner.filter(|&id| scope.kind == ScopeKind::Class && self.is_plain_class(id))?;
        let enclosing = |class| {
            let mut home = program.scope_of(program.decl(class).scope);
            while home.kind == ScopeKind::Block {
                if home.unsure || !home.opened.is_empty() {
                    return None;
                }
                home = program.scope_of(home.parent?);
            }
            let function = program.decl(home.owner?);
            if home.kind != ScopeKind::Function
                || home.unsure
                || !matches!(function.kind, DeclKind::Function | DeclKind::Lambda)
            {
                return None;
            }
            Some(program.scope_of(home.parent?))
        };
        let outer = enclosing(class)?;
        let mut made = None;
        if outer.kind == ScopeKind::Class {
            let owner = outer.owner?;
            let decl = program.decl(owner);
            let parent = program.scope_of(decl.scope).kind;
            if decl.flags.has(Flags::SPECIALIZED) {
                if !matches!(parent, ScopeKind::File | ScopeKind::Namespace)
                    || !decl.templates.is_empty()
                    || outer.unsure
                    || decl.flags.has(Flags::INCOMPLETE)
                {
                    return None;
                }
                made = Some(outer.local_object?);
            } else {
                let root = if parent == ScopeKind::Block { enclosing(owner)?.kind } else { parent };
                if !self.is_plain_class(owner) || !matches!(root, ScopeKind::File | ScopeKind::Namespace) {
                    return None;
                }
            }
        }
        Some(LocalCheck::Declaration { part, made })
    }

    fn refuse_member(&mut self, member: &Decl, at: u32, kind: &'static Kind, parts: Parts) {
        let part = match member.kind {
            DeclKind::Class => LocalPart::ClassHead,
            DeclKind::Field if at < member.at => LocalPart::FieldAttribute,
            _ => LocalPart::Member,
        };
        self.refuse_part(member, part, at, kind, parts);
    }

    fn refuse_part(&mut self, member: &Decl, part: LocalPart, at: u32, kind: &'static Kind, parts: Parts) {
        let before = self.reports.len();
        self.refuse(at, kind, parts);
        if self.reports.len() > before {
            self.reports[before].local = self.local_check(member, part);
        }
    }

    fn refuse_member_name(&mut self, member: &Decl, kind: &'static Kind) {
        self.refuse_member(member, member.at, kind, named(member.name));
    }

    fn refuse_name(&mut self, at: u32, kind: &'static Kind, name: Symbol) {
        self.refuse(at, kind, named(name));
    }

    /// The values are remembered, but an expression no other part looked at must not report from here.
    fn quiet(&mut self, expr: ExprId) -> Value {
        let count = self.reports.len();
        let value = self.value(expr, Use::default());
        self.reports.truncate(count);
        value
    }

    fn reported_in(&self, start: u32, end: u32) -> bool {
        self.reports.iter().any(|report| (start..=end).contains(&report.at))
    }

    fn all_decls(&self) -> impl Iterator<Item = DeclId> {
        (0..self.program.decls.len() as u32).map(DeclId)
    }

    /// `int32 static n;` declares the same as `static int32 n;`.
    fn read_late_specifiers(&mut self) {
        let Program { decls, tokens, .. } = &mut self.program;
        for decl in decls.iter_mut().filter(|decl| matches!(decl.kind, DeclKind::Field | DeclKind::Function)) {
            let is_field = decl.kind == DeclKind::Field;
            let mut k = tokens.at_offset(decl.at);
            while let Some(before) = k.checked_sub(1).filter(|&k| {
                tokens.name(k).is_some()
                    || [Op::Star, Op::Amp, Op::Scope, Op::Less, Op::Greater, Op::Comma]
                        .iter()
                        .any(|&op| tokens.is(k, op))
            }) {
                k = before;
                let late = match tokens.name(k) {
                    Some(Symbol::STATIC) if is_field => Flags::STATIC,
                    Some(Symbol::CONSTEXPR) if is_field => Flags::CONSTEXPR,
                    Some(Symbol::VIRTUAL) if !is_field => Flags::VIRTUAL,
                    Some(Symbol::CONSTEVAL) if !is_field => Flags::CONSTEVAL.with(Flags::CONSTEXPR),
                    _ => continue,
                };
                decl.flags = decl.flags.with(late);
            }
        }
    }

    /// The compiler reads a default argument only for a call that uses it.
    fn default_arguments(&self) -> Vec<(u32, u32)> {
        let params = self.program.decls.iter().filter(|decl| decl.kind == DeclKind::Parameter);
        let mut spans: Vec<(u32, u32)> = params
            .filter_map(|decl| match decl.init {
                Init::Value(value) | Init::Braces(value) => {
                    let span = self.program.expr_span(value);
                    Some((span.start, span.end))
                }
                _ => None,
            })
            .collect();
        spans.sort_unstable();
        spans
    }

    /// Code that is only sure to be compiled when a template is used.
    fn template_spans(&self) -> Vec<(u32, u32)> {
        let tokens = &self.program.tokens;
        let templates = self.program.decls.iter().filter(|decl| !decl.templates.is_empty());
        let span = |decl: &Decl| {
            if let Some(body) = decl.body {
                let span = self.program.stmts[body.0 as usize].1;
                return Some((span.start, span.end));
            }
            let mut k = tokens.at_offset(decl.at);
            while !tokens.is(k, Op::OpenBrace) {
                if k >= tokens.len() || tokens.is(k, Op::Semicolon) {
                    return None;
                }
                k += 1;
            }
            Some((decl.at, tokens.get(tokens.partner(k)?).end))
        };
        templates.filter_map(span).collect()
    }

    fn is_whole(&self) -> bool {
        !self.program.scope_of(Program::FILE).unsure
            && !self.program.decls.iter().any(|decl| decl.kind == DeclKind::Import)
    }

    fn plain_class(&self, ty: QTy) -> Option<DeclId> {
        match self.types.kind(ty.id) {
            TyKind::Class(Owner::Script(class), args) if self.types.args(args).is_empty() => {
                let decl = self.program.decl(class);
                (decl.templates.is_empty() && decl.arguments.is_none()).then_some(class)
            }
            _ => None,
        }
    }

    fn type_of_class(&mut self, class: DeclId) -> QTy {
        self.types.class(Owner::Script(class), &[]).plain()
    }

    fn is_plain_class(&self, class: DeclId) -> bool {
        let decl = self.program.decl(class);
        decl.kind == DeclKind::Class
            && decl.live == Live::Always
            && decl.templates.is_empty()
            && decl.arguments.is_none()
            && decl.name != Symbol::NONE
            && !decl.flags.has(Flags::INCOMPLETE)
            && !decl.flags.has(Flags::FRIEND)
            && decl.inner.is_some_and(|inner| !self.program.scope_of(inner).unsure)
    }

    fn members_of(&self, class: DeclId) -> Vec<DeclId> {
        self.program.decl(class).inner.map_or(Vec::new(), |inner| self.program.scope_of(inner).decls().collect())
    }

    fn members_named(&self, class: DeclId, name: Symbol) -> Vec<DeclId> {
        self.program.decl(class).inner.map_or(Vec::new(), |inner| self.program.scope_of(inner).named(name).collect())
    }

    fn local_template_method(&mut self, callee: ExprId) -> Option<DeclId> {
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(callee) else { return None };
        let &[part] = self.program.path(path) else { return None };
        let ExprKind::Name { .. } = self.program.expr_kind(base) else { return None };
        let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
        let decl = self.program.decl(id);
        if part.args.is_some()
            || decl.kind != DeclKind::Variable
            || self.program.scope_of(decl.scope).kind != ScopeKind::Block
        {
            return None;
        }
        let ty = self.declared(id);
        let class = self.plain_class(ty)?;
        if ty.constant || !self.is_plain_class(class) || !self.program.bases_of(class).is_empty() {
            return None;
        }
        let [method] = self.members_named(class, part.name)[..] else { return None };
        let function = self.program.decl(method);
        (function.kind == DeclKind::Function
            && function.body.is_some()
            && function.constraint.is_none()
            && function.templates.len() == 1
            && function.params.len() == 1)
            .then_some(method)
    }

    fn class_body(&self, class: DeclId) -> Option<(u32, u32)> {
        let tokens = &self.program.tokens;
        let mut open = self.token_of(self.program.decl(class));
        while !tokens.is(open, Op::OpenBrace) {
            if open >= tokens.len() || tokens.is(open, Op::Semicolon) {
                return None;
            }
            open += 1;
        }
        Some((open, tokens.partner(open)?))
    }

    /// `int32 (g)(int32 a) { } int32 f();`: the parser may lose what stands behind a form it does not know.
    fn is_written_in(&self, body: (u32, u32), name: Symbol) -> bool {
        let tokens = &self.program.tokens;
        let mut k = body.0 + 1;
        while k < body.1 {
            let behind_type =
                tokens.name(k - 1).is_some() || [Op::Star, Op::Amp, Op::Greater].iter().any(|&op| tokens.is(k - 1, op));
            if behind_type && tokens.name(k) == Some(name) && tokens.is(k + 1, Op::OpenParen) {
                return true;
            }
            k = tokens.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
        }
        false
    }

    /// The members of `union { ... };` stand in the scope of the class around it.
    fn unnamed_unions(&self, class: DeclId) -> Vec<(u32, u32)> {
        let tokens = &self.program.tokens;
        let Some((open, end)) = self.class_body(class) else { return Vec::new() };
        let spans = (open..end).filter(|&k| tokens.name(k) == Some(Symbol::UNION) && tokens.is(k + 1, Op::OpenBrace));
        let whole = spans.filter_map(|k| {
            let close = tokens.partner(k + 1).filter(|&close| tokens.is(close + 1, Op::Semicolon))?;
            Some((tokens.get(k).at, tokens.get(close).end))
        });
        whole.collect()
    }

    /// One member with a value is enough for the whole union.
    fn given_unions(&self, class: DeclId, named: &[Symbol]) -> Vec<(u32, u32)> {
        let mut unions = self.unions.borrow_mut().entry(class).or_insert_with(|| self.unnamed_unions(class)).clone();
        if unions.is_empty() {
            return unions;
        }
        let members = self.members_of(class);
        unions.retain(|&(start, end)| {
            members.iter().map(|&id| self.program.decl(id)).any(|member| {
                let inside = (start..end).contains(&member.at);
                inside && (member.init != Init::None || member.tokens.is_some() || named.contains(&member.name))
            })
        });
        unions
    }

    fn same_parameters(&mut self, left: DeclId, right: DeclId) -> Option<bool> {
        if self.program.decl(left).params.len() != self.program.decl(right).params.len() {
            return Some(false);
        }
        let (Answer::Yes(left), Answer::Yes(right)) = (self.signature(left), self.signature(right)) else {
            return None;
        };
        let (left, right) = (self.types.signature(left).clone(), self.types.signature(right).clone());
        let mut same = left.variadic == right.variadic;
        for (&a, &b) in left.params.iter().zip(right.params.iter()) {
            if self.is_open(a) || self.is_open(b) {
                return None;
            }
            same &= a.without_const() == b.without_const();
        }
        Some(same)
    }

    fn same_object(&self, left: DeclId, right: DeclId) -> bool {
        let of = |decl: DeclId| {
            let flags = self.program.decl(decl).flags;
            [Flags::CONST, Flags::LVALUE_ONLY, Flags::RVALUE_ONLY].map(|flag| flags.has(flag))
        };
        of(left) == of(right)
    }

    fn token_of(&self, decl: &Decl) -> u32 {
        self.program.tokens.at_offset(decl.at)
    }

    fn is_qualified(&self, decl: &Decl) -> bool {
        let k = self.token_of(decl);
        k > 0 && self.program.tokens.is(k - 1, Op::Scope)
    }

    fn head_of(&self, decl: &Decl) -> u32 {
        let tokens = &self.program.tokens;
        let starts = |k: u32| {
            let Some(before) = k.checked_sub(1) else { return true };
            let label = tokens.is(before, Op::Colon)
                && before > 0
                && matches!(tokens.name(before - 1), Some(Symbol::PUBLIC | Symbol::PRIVATE | Symbol::PROTECTED));
            label || [Op::Semicolon, Op::OpenBrace, Op::CloseBrace].iter().any(|&op| tokens.is(before, op))
        };
        let heads = self.heads.get_or_init(|| {
            let mut head = 0;
            let next = |k: u32| {
                if starts(k) {
                    head = k;
                }
                head
            };
            (0..=tokens.len()).map(next).collect()
        });
        heads[self.token_of(decl) as usize]
    }

    fn is_thread_local(&self, decl: &Decl) -> bool {
        let mut words = self.head_of(decl)..self.token_of(decl);
        words.any(|k| self.program.tokens.name(k) == Some(Symbol::THREAD_LOCAL))
    }

    fn tail_of(&self, decl: &Decl) -> Option<(u32, u32)> {
        let tokens = &self.program.tokens;
        let mut k = self.token_of(decl) + 1;
        if matches!(decl.kind, DeclKind::Operator(Op::Call)) {
            k += 2;
        }
        while !tokens.is(k, Op::OpenParen) {
            if k >= tokens.len() || tokens.is(k, Op::Semicolon) || tokens.is(k, Op::OpenBrace) {
                return None;
            }
            k += 1;
        }
        let start = tokens.partner(k)? + 1;
        let mut end = start;
        while end < tokens.len() && ![Op::Semicolon, Op::OpenBrace, Op::Colon].iter().any(|&op| tokens.is(end, op)) {
            end = tokens.partner(end).filter(|&close| close > end).unwrap_or(end) + 1;
        }
        Some((start, end))
    }

    /// `T() = default static int64 f();` compiles, and the `static` belongs to `f`.
    fn lacks_semicolon(&self, decl: &Decl) -> bool {
        let tokens = &self.program.tokens;
        self.tail_of(decl).is_some_and(|(start, end)| {
            (start..end).any(|k| {
                let special = matches!(tokens.name(k + 1), Some(Symbol::DEFAULT | Symbol::DELETE));
                tokens.is(k, Op::Assign) && (special || self.text_of(k + 1) == "0") && !tokens.is(k + 2, Op::Semicolon)
            })
        })
    }

    /// None for `noexcept(...)`, whose value is not known here.
    fn noexcept(&self, decl: &Decl) -> Option<bool> {
        let (start, end) = self.tail_of(decl)?;
        let tokens = &self.program.tokens;
        match (start..end).find(|&k| tokens.name(k) == Some(Symbol::NOEXCEPT)) {
            Some(k) if tokens.is(k + 1, Op::OpenParen) => None,
            found => Some(found.is_some()),
        }
    }

    fn text_of(&self, k: u32) -> &str {
        let token = self.program.tokens.get(k);
        self.program.tokens.source.get(token.at as usize..token.end as usize).unwrap_or("")
    }

    fn number_at(&self, k: u32) -> Option<i64> {
        decimal(self.text_of(k))
    }

    fn crosses(&self, from: ScopeId, to: ScopeId, stop: impl Fn(ScopeKind) -> bool) -> bool {
        let mut next = Some(from);
        while let Some(scope) = next.filter(|&scope| scope != to) {
            let here = self.program.scope_of(scope);
            if stop(here.kind) {
                return true;
            }
            next = here.parent;
        }
        false
    }

    fn first_part(&self, node: TypeNodeId) -> Option<u32> {
        match self.program.node(node) {
            TypeNode::Named { path, .. } => self.program.path(path).first().map(|part| part.at),
            TypeNode::Const(inner)
            | TypeNode::Pointer(inner)
            | TypeNode::Reference(inner, _)
            | TypeNode::Array(inner, _) => self.first_part(inner),
            _ => None,
        }
    }

    pub(in crate::model) fn is_named_outside(&self, name: Symbol) -> bool {
        let names = || {
            let is_outside = |decl: &&Decl| {
                decl.kind == DeclKind::Enumerator
                    || matches!(self.program.scope_of(decl.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            };
            self.program.decls.iter().filter(is_outside).map(|decl| decl.name).collect()
        };
        self.program.extent == Extent::Part || self.named_outside.get_or_init(names).contains(&name)
    }

    /// Beside `vk::x` or an own `enum class E { x };` a `T&&` parameter takes every field `x`.
    fn is_enumerator_or_outside(&self, name: Symbol) -> bool {
        self.is_named_outside(name) || self.library.has_enumerator(self.program.tokens.names.text(name))
    }

    fn exprs_within(&self, span: Span) -> impl Iterator<Item = (ExprKind, Span)> + '_ {
        self.expr_ids_within(span).map(|id| self.program.exprs[id.0 as usize])
    }

    fn expr_ids_within(&self, span: Span) -> impl Iterator<Item = ExprId> + '_ {
        let start = |id: &ExprId| self.program.expr_span(*id).start;
        let all = self.sorted_exprs.get_or_init(|| {
            let mut all: Vec<ExprId> = (0..self.program.exprs.len() as u32).map(ExprId).collect();
            all.sort_by_key(start);
            all
        });
        let from = all.partition_point(|id| start(id) < span.start);
        let own = |id: &ExprId| self.program.expr_span(*id);
        let inside = all[from..].iter().copied().take_while(move |id| own(id).start < span.end);
        inside.filter(move |id| own(id).end <= span.end)
    }

    pub(super) fn decls_named(&self, name: Symbol) -> impl Iterator<Item = &Decl> {
        let all = self.decls_by_name.get_or_init(|| {
            let mut all: HashMap<Symbol, Vec<DeclId>> = HashMap::default();
            for (k, decl) in self.program.decls.iter().enumerate() {
                all.entry(decl.name).or_default().push(DeclId(k as u32));
            }
            all
        });
        all.get(&name).into_iter().flatten().map(|&id| self.program.decl(id))
    }

    fn is_inside_function(&self, scope: ScopeId) -> bool {
        let mut next = Some(scope);
        while let Some(scope) = next {
            let here = self.program.scope_of(scope);
            if here.kind == ScopeKind::Block {
                return true;
            }
            next = here.parent;
        }
        false
    }
}

/// `010` is octal.
fn decimal(text: &str) -> Option<i64> {
    text.parse().ok().filter(|_| text == "0" || !text.starts_with('0'))
}

fn named(name: Symbol) -> Parts {
    Parts { names: [name, Symbol::NONE], ..Parts::default() }
}

fn typed(ty: QTy, name: Symbol) -> Parts {
    Parts { names: [name, Symbol::NONE], types: [Some(ty), None], ..Parts::default() }
}

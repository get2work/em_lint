use std::ops::Range;
use std::rc::Rc;

use super::bases::Lookup;
use super::{Answer, Context, Typer};
use crate::base::HashSet;
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Live, ScopeKind};
use crate::model::types::{Binding, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

#[derive(Default)]
pub(super) struct ClassText {
    friends: Vec<Symbol>,
    pub borrows_operators: bool,
    pub may_convert: bool,
    pub has_attribute: bool,
}

fn is_named(friend: Symbol, names: &[Symbol]) -> bool {
    names.contains(&friend) || friend == Symbol::OPERATOR && names.iter().any(|name| name.as_operator().is_some())
}

fn friend_name(decl: &Decl) -> Symbol {
    match decl.kind {
        DeclKind::Operator(op) => Symbol::operator(op),
        DeclKind::Conversion => Symbol::OPERATOR,
        _ => decl.name,
    }
}

impl Typer {
    pub(super) fn class_type(&mut self, class: DeclId) -> QTy {
        let count = self.program.decl(class).templates.len() as u16;
        let args: Vec<QTy> = (0..count).map(|k| self.types.id(TyKind::Parameter(k)).plain()).collect();
        self.types.class(Owner::Script(class), &args).plain()
    }

    pub fn accessible(&mut self, member: DeclId, through: QTy) -> Answer<()> {
        let decl = *self.program.decl(member);
        let scope = self.program.scope_of(decl.scope);
        let Some(owner) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return Answer::Yes(()) };
        let narrowed = match self.lookup(through, decl.name) {
            Lookup::Found(found) => found.narrowed.clone(),
            _ if decl.kind == DeclKind::Constructor => Vec::new(),
            _ => return Answer::Unknown,
        };
        if decl.access == Access::Public && narrowed.is_empty() {
            return Answer::Yes(());
        }
        if self.is_unchecked(member) {
            return Answer::Unknown;
        }
        let context = self.context;
        if context.function.is_none() && context.class.is_none() {
            return Answer::Unknown;
        }
        let (classes, names) = self.surroundings(context);
        let guards = (decl.access != Access::Public).then_some((owner, decl.access));
        let guards = guards.into_iter().chain(narrowed.into_iter().map(|class| (class, Access::Protected)));
        let mut unsure = false;
        for (guard, access) in guards.collect::<Vec<_>>() {
            if classes.contains(&guard) {
                continue;
            }
            let text = self.class_text(guard);
            let other = context.function.filter(|&function| self.is_unlike_friends(guard, function));
            let other = other.map(|function| self.program.decl(function).name);
            if text.friends.iter().any(|&friend| Some(friend) != other && self.is_friend(guard, friend, &names))
                || access == Access::Protected
                    && (self.is_friend_below(context, &names, through, guard)
                        || classes.iter().any(|&class| self.may_derive(class, guard)))
            {
                unsure = true;
            } else {
                return Answer::No;
            }
        }
        if unsure {
            Answer::Unknown
        } else {
            Answer::Yes(())
        }
    }

    pub(super) fn protected_friend(&mut self, member: DeclId, through: QTy) -> bool {
        let Some(current) = self.context.class.filter(|_| self.context.this.is_some()) else { return false };
        let Some((guard, _)) = self.class_of(through) else { return false };
        let decl = *self.program.decl(member);
        let Some(owner) = self.program.scope_of(decl.scope).owner else { return false };
        if decl.access != Access::Public
            || decl.flags.has(Flags::STATIC)
            || !matches!(decl.kind, DeclKind::Field | DeclKind::Function)
            || self.program.extent != Extent::Whole
            || self.context.live != Live::Always
            || self.context.lambda.is_some()
            || self.context.arguments.is_some()
            || [current, guard, owner].iter().any(|&id| {
                let class = self.program.decl(id);
                !class.templates.is_empty()
                    || class.arguments.is_some()
                    || !matches!(self.program.scope_of(class.scope).kind, ScopeKind::File | ScopeKind::Namespace)
            })
            || !self.class_text(guard).friends.contains(&self.program.decl(current).name)
            || self.has_friends(owner)
            || self.may_derive(current, owner)
        {
            return false;
        }
        let base = self.class_type(owner);
        let Answer::Yes(bases) = self.bases(through) else { return false };
        bases.contains(&(base, Access::Protected, false))
    }

    /// A friend function of a derived class reaches what its bases protect, a friend class only behind a private base.
    fn is_friend_below(&mut self, context: Context, names: &[Symbol], through: QTy, guard: DeclId) -> bool {
        let function = context.function.map(|id| *self.program.decl(id));
        let function = function.map(|function| friend_name(&function));
        let (mut open, mut met) = (vec![(through, false, false)], HashSet::default());
        while let Some((class, is_friend, is_private)) = open.pop() {
            if !met.insert((class.id, is_friend, is_private)) {
                continue;
            }
            let Some((decl, _)) = self.class_of(class) else { continue };
            if decl == guard && is_private {
                return true;
            }
            let text = self.class_text(decl);
            if function.is_some_and(|name| text.friends.iter().any(|&friend| is_named(friend, &[name]))) {
                return true;
            }
            let is_friend = is_friend || text.friends.iter().any(|&friend| self.is_friend(decl, friend, names));
            if let Answer::Yes(bases) = self.bases(class) {
                let next = |(base, access, _)| (base, is_friend, is_private || is_friend && access == Access::Private);
                open.extend(bases.into_iter().map(next));
            }
        }
        false
    }

    /// `friend int64 f(const A& a);` is another function than `int64 f(const A& a, int64 n) { ... }`.
    fn is_unlike_friends(&mut self, class: DeclId, function: DeclId) -> bool {
        let own = *self.program.decl(function);
        let free = matches!(self.program.scope_of(own.scope).kind, ScopeKind::File | ScopeKind::Namespace);
        let operator = own.kind == DeclKind::Operator(Op::Plus)
            && self.program.extent == Extent::Whole
            && self.context.lambda.is_none()
            && self.context.arguments.is_none()
            && self.context.class.is_none()
            && self.program.decl(class).templates.is_empty()
            && self.program.decl(class).arguments.is_none()
            && self.class_text(class).friends.contains(&own.name);
        if !(own.kind == DeclKind::Function || operator)
            || !free
            || !own.templates.is_empty()
            || own.flags.has(Flags::FRIEND)
        {
            return false;
        }
        let start = self.head_with_body(class);
        let Some(body) = self.body_behind(start) else { return false };
        let (from, to) = (self.program.tokens.get(body.start).at, self.program.tokens.get(body.end).at);
        let is_mark = |decl: &Decl| self.program.scope_of(decl.scope).kind == ScopeKind::Class;
        let friends: Vec<Decl> = (self.program.decls.iter())
            .filter(|decl| decl.flags.has(Flags::FRIEND) && decl.name == own.name && (from..to).contains(&decl.at))
            .filter(|decl| !is_mark(decl))
            .copied()
            .collect();
        let named = self.class_text(class).friends.iter().filter(|&&name| name == own.name).count();
        if operator {
            let [friend] = friends.as_slice() else { return false };
            if named != 1 || friend.kind != own.kind || friend.body.is_none() || !friend.templates.is_empty() {
                return false;
            }
            let Some([left, right]) = self.operator_classes(&own) else { return false };
            return left == class && right != class && self.operator_classes(friend) == Some([class, class]);
        }
        named == friends.len()
            && friends.iter().all(|one| {
                one.kind == DeclKind::Function && one.templates.is_empty() && self.takes_other_values(one, &own)
            })
    }

    fn operator_classes(&mut self, decl: &Decl) -> Option<[DeclId; 2]> {
        if decl.params.len() != 2 || decl.constraint.is_some() || decl.flags.has(Flags::VARIADIC) {
            return None;
        }
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let mut class = |id| {
            let ty = self.declared(id);
            let (of, Some(Binding::Lvalue)) = self.types.referred(ty) else { return None };
            let (owner, args) = self.class_of(of)?;
            let class = self.program.decl(owner);
            (of.constant
                && args.is_empty()
                && class.inner.is_some()
                && class.templates.is_empty()
                && class.arguments.is_none()
                && self.program.bases_of(owner).is_empty())
            .then_some(owner)
        };
        Some([class(params[0])?, class(params[1])?])
    }

    fn takes_other_values(&mut self, one: &Decl, other: &Decl) -> bool {
        let types = |typer: &mut Typer, decl: &Decl| -> Vec<QTy> {
            let params: Vec<DeclId> = typer.program.list(decl.params).collect();
            params.into_iter().map(|param| typer.declared(param)).collect()
        };
        let (one, other) = (types(self, one), types(self, other));
        if one.iter().chain(&other).any(|&ty| self.is_open(ty)) {
            return false;
        }
        one.len() != other.len() || one.iter().zip(&other).any(|(a, b)| a.id != b.id)
    }

    fn is_friend(&self, class: DeclId, friend: Symbol, names: &[Symbol]) -> bool {
        let scope = Some(self.program.decl(class).scope);
        let around = std::iter::successors(scope, |&scope| self.program.scope_of(scope).parent);
        let owners = around.filter_map(|scope| self.program.scope_of(scope).owner);
        let mut classes = std::iter::once(class).chain(owners);
        is_named(friend, names)
            || classes.any(|class| {
                let templates = self.program.decl(class).templates;
                self.program.list::<DeclId>(templates).any(|id| self.program.decl(id).name == friend)
            })
    }

    fn surroundings(&self, context: Context) -> (Vec<DeclId>, Vec<Symbol>) {
        let (mut classes, mut names) = (Vec::from_iter(context.class), Vec::new());
        for start in [context.class, context.function, context.lambda].into_iter().flatten() {
            names.push(self.program.decl(start).name);
            names.push(friend_name(self.program.decl(start)));
            let mut next = Some(self.program.decl(start).scope);
            while let Some(at) = next {
                let scope = self.program.scope_of(at);
                next = scope.parent;
                if let Some(owner) = scope.owner {
                    names.push(self.program.decl(owner).name);
                    if scope.kind == ScopeKind::Class {
                        classes.push(owner);
                    }
                }
            }
        }
        (classes, names)
    }

    fn may_derive(&mut self, class: DeclId, from: DeclId) -> bool {
        let (mut open, mut met) = (vec![self.class_type(class)], HashSet::default());
        while let Some(class) = open.pop() {
            if !met.insert(class.id) {
                continue;
            }
            match self.class_of(class) {
                Some((decl, _)) if decl == from => return true,
                Some(_) => {}
                None if self.is_open(class) => return true,
                None => continue,
            }
            match self.bases(class) {
                Answer::Yes(bases) => open.extend(bases.into_iter().map(|(base, ..)| base)),
                _ => return true,
            }
        }
        false
    }

    pub fn has_friends(&mut self, class: DeclId) -> bool {
        !self.class_text(class).friends.is_empty()
    }

    fn body_behind(&self, start: u32) -> Option<Range<u32>> {
        let tokens = &self.program.tokens;
        let open = (start..tokens.len()).find(|&k| tokens.is(k, Op::OpenBrace) || tokens.is(k, Op::Semicolon))?;
        Some(open..tokens.partner(open)?)
    }

    pub(super) fn head_with_body(&self, class: DeclId) -> u32 {
        let tokens = &self.program.tokens;
        let first = tokens.at_offset(self.program.decl(class).at);
        if self.body_behind(first).is_some() {
            return first;
        }
        let is_head = |&k: &u32| {
            let word = tokens.name(k - 1);
            let class = matches!(word, Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::INTERFACE));
            tokens.name(k) == tokens.name(first) && (class || tokens.is(k - 1, Op::CloseBracket))
        };
        let mut heads = (first + 1..tokens.len()).filter(is_head);
        heads.find(|&k| self.body_behind(k).is_some()).unwrap_or(first)
    }

    /// Read from the text: a friend can also be a class or function that is declared nowhere else.
    pub(super) fn class_text(&mut self, class: DeclId) -> Rc<ClassText> {
        if let Some(known) = self.members.texts.get(&class) {
            return Rc::clone(known);
        }
        let tokens = &self.program.tokens;
        let start = self.head_with_body(class);
        let (mut text, mut inside) = (ClassText::default(), None);
        let body = self.body_behind(start);
        text.may_convert = body.is_none();
        let own = self.program.decl(class).name;
        for k in body.unwrap_or(0..0) {
            let name = tokens.name(k);
            text.may_convert |= name == Some(Symbol::OPERATOR) || name == Some(own);
            match name {
                Some(word @ (Symbol::FRIEND | Symbol::USING)) => inside = Some(word),
                Some(Symbol::OPERATOR) if inside == Some(Symbol::FRIEND) => {
                    let op = tokens.operator(k + 1).map(|(op, _)| match op {
                        Op::OpenParen => Op::Call,
                        Op::OpenBracket => Op::Index,
                        op => op,
                    });
                    text.friends.push(op.map_or(Symbol::OPERATOR, Symbol::operator));
                }
                Some(name) if inside == Some(Symbol::FRIEND) => text.friends.push(name),
                Some(Symbol::OPERATOR) if inside == Some(Symbol::USING) => text.borrows_operators = true,
                _ if tokens.is(k, Op::Semicolon) || tokens.is(k, Op::OpenBrace) => inside = None,
                _ => {}
            }
        }
        let ends = |k: u32| tokens.is(k, Op::Semicolon) || tokens.is(k, Op::CloseBrace) || tokens.is(k, Op::OpenBrace);
        let before = (0..start).rev().find(|&k| ends(k)).map_or(0, |k| tokens.get(k).end);
        let header = tokens.source.get(before as usize..tokens.get(start).at as usize);
        text.has_attribute = header.is_some_and(|header| header.contains("[["));
        let text = Rc::new(text);
        self.members.texts.insert(class, Rc::clone(&text));
        text
    }
}

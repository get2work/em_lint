use std::rc::Rc;

use super::bases::Lookup;
use super::{Answer, Context, Typer};
use crate::base::HashSet;
use crate::model::program::{Access, DeclId, DeclKind, ScopeKind};
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

#[derive(Default)]
pub(super) struct ClassText {
    friends: Vec<Symbol>,
    pub borrows_operators: bool,
    pub has_attribute: bool,
}

impl Typer {
    fn class_type(&mut self, class: DeclId) -> QTy {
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
        let context = self.context;
        if context.function.is_none() && context.class.is_none() {
            return Answer::Unknown;
        }
        let (classes, names) = self.surroundings(context);
        let by_friend = self.is_friend_below(context, through);
        let guards = (decl.access != Access::Public).then_some((owner, decl.access));
        let guards = guards.into_iter().chain(narrowed.into_iter().map(|class| (class, Access::Protected)));
        let mut unsure = false;
        for (guard, access) in guards.collect::<Vec<_>>() {
            if classes.contains(&guard) {
                continue;
            }
            if self.class_text(guard).friends.iter().any(|friend| names.contains(friend))
                || access == Access::Protected
                    && (by_friend || classes.iter().any(|&class| self.may_derive(class, guard)))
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

    /// A friend function of a derived class reaches what its bases protect. A friend class does not.
    fn is_friend_below(&mut self, context: Context, through: QTy) -> bool {
        let Some(function) = context.function.map(|id| *self.program.decl(id)) else { return false };
        let is_operator = matches!(function.kind, DeclKind::Operator(_) | DeclKind::Conversion);
        let name = if is_operator { Symbol::OPERATOR } else { function.name };
        let (mut open, mut met) = (vec![through], HashSet::default());
        while let Some(class) = open.pop() {
            if !met.insert(class.id) {
                continue;
            }
            let Some((decl, _)) = self.class_of(class) else { continue };
            if self.class_text(decl).friends.contains(&name) {
                return true;
            }
            if let Answer::Yes(bases) = self.bases(class) {
                open.extend(bases.into_iter().map(|(base, ..)| base));
            }
        }
        false
    }

    fn surroundings(&self, context: Context) -> (Vec<DeclId>, Vec<Symbol>) {
        let (mut classes, mut names) = (Vec::from_iter(context.class), Vec::new());
        for start in [context.class, context.function, context.lambda].into_iter().flatten() {
            names.push(self.program.decl(start).name);
            if matches!(self.program.decl(start).kind, DeclKind::Operator(_) | DeclKind::Conversion) {
                names.push(Symbol::OPERATOR);
            }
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

    /// Read from the text: a friend can also be a class or function that is declared nowhere else.
    pub(super) fn class_text(&mut self, class: DeclId) -> Rc<ClassText> {
        if let Some(known) = self.members.texts.get(&class) {
            return Rc::clone(known);
        }
        let tokens = &self.program.tokens;
        let first = tokens.at_offset(self.program.decl(class).at);
        let body_behind = |start: u32| {
            let open = (start..tokens.len()).find(|&k| tokens.is(k, Op::OpenBrace) || tokens.is(k, Op::Semicolon))?;
            Some(open..tokens.partner(open)?)
        };
        // With `class A;` before it, the declaration stands at a place without a body.
        let start = if body_behind(first).is_some() {
            first
        } else {
            let is_head = |&k: &u32| {
                let word = tokens.name(k - 1);
                let class = matches!(word, Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION));
                tokens.name(k) == tokens.name(first) && (class || tokens.is(k - 1, Op::CloseBracket))
            };
            let mut heads = (first + 1..tokens.len()).filter(is_head);
            heads.find(|&k| body_behind(k).is_some()).unwrap_or(first)
        };
        let (mut text, mut inside) = (ClassText::default(), None);
        for k in body_behind(start).unwrap_or(0..0) {
            match tokens.name(k) {
                Some(word @ (Symbol::FRIEND | Symbol::USING)) => inside = Some(word),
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

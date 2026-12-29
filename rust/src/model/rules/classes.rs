use std::rc::Rc;

use super::{declarations, kinds, named, typed, CLASS};
use crate::base::{HashMap, HashSet, LocalCheck, LocalPart};
use crate::model::problem::{Kind, Parts};
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeId, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, TypeNode};
use crate::model::typer::{Answer, Typer};
use crate::model::types::{Binding, Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    ABSTRACT CLASS, "{type} is abstract, because `{name}` is never implemented; use a pointer or a reference";
    BASE_TWICE CLASS, "`{name}` names {type} twice as its direct base";
    BASE_NO_CLASS CLASS, "`{name}` cannot derive from {type}, which is no class";
    BASE_LATER CLASS, "`{name}` cannot derive from {type}, which is not defined above; move its definition up";
    BASE_FINAL CLASS, "`{name}` cannot derive from {type}, which is `final`";
    OVERRIDES_NOTHING CLASS, "`{name}` is marked `override`, but no base of {type} has a virtual function like it";
    OVERRIDES_FINAL CLASS, "`{name}` cannot be overridden in {type}: it is `final` in a base class";
    OVERRIDES_RESULT CLASS, "`{name}` returns {type}, but the virtual function it overrides returns {type2}";
    PURE_PLAIN CLASS, "`{name}` is `= 0` but not `virtual`";
    FINAL_PLAIN CLASS, "`{name}` is `final` but not `virtual`";
    STATIC_CONST CLASS, "`{name}` is `static` and cannot be `const`";
    STATIC_VIRTUAL CLASS, "`{name}` cannot be both `static` and `virtual`";
    CONSTRUCTOR_WORD CLASS, "a constructor cannot be `const`, `static` or `virtual`";
    DESTRUCTOR_PARAMETERS CLASS, "a destructor takes no parameters";
    STATIC_AND_PLAIN CLASS, "`{name}` is declared static and not static with the same parameters";
    VIRTUAL_FIELD CLASS, "`{name}` is a field and cannot be `virtual`";
    MUTABLE_FIELD CLASS, "`{name}` cannot be `mutable`: it is static, const or a reference";
    CONSTINIT_FIELD CLASS, "`{name}` is a field; `constinit` needs `static` here";
    CONSTEXPR_FIELD CLASS, "`{name}` is a field; `constexpr` needs `static` here";
    INTERFACE_FIELD CLASS, "`{name}` is data, but an interface has only functions";
    NESTED_LATER CLASS, "`{name}` uses the nested type `{name2}` before its declaration; move its definition above this field";
    HELD_LATER CLASS, "`{name}` needs the size of {type}, which is not defined above; move its definition up or use a pointer";
    UNION_REFERENCE CLASS, "`{name}` is a reference and cannot be in a union";
    AUTO_FIELD CLASS, "`{name}` is a field and cannot be `auto`";
    BIT_FIELD_LIST CLASS, "declare the bit-field `{name}` on its own; the next declaration needs its own type";
    BIT_FIELD_WIDE CLASS, "`{name}` has {number} bits, but its type has only {number2}";
    BIT_FIELD_TYPE CLASS, "`{name}` is a bit-field and needs an integer type, not {type}";
    LOCAL_STATIC CLASS, "`{name}` cannot be static: its class is inside a function";
    INIT_UNKNOWN CLASS, "`{name}` is no field and no base of {type}";
    DESTRUCTOR_TWICE CLASS, "`{name}` has two destructors; a class can declare only one";
    ANONYMOUS_STRUCT CLASS, "an unnamed `struct` needs a member name; only a union can be anonymous here";
    CONSTRUCTOR_TWICE CLASS, "`{name}` has two constructors without parameters; a class can declare only one";
    EXCEPTION_TEXT CLASS, "`std::exception` takes no text; derive `{name}` from `std::runtime_error`";
    COPY_DELEGATES CLASS, "the compiler takes this for a cycle of constructors of `{name}`; set the fields in the copy constructor itself";
    INIT_TWICE CLASS, "`{name}` is initialized twice";
    INIT_DELEGATES CLASS, "a constructor that calls another one can initialize nothing else";
    UNBOUND CLASS, "the constructor leaves the reference `{name}` without a target";
    UNSET CLASS, "the constructor leaves the constant `{name}` without a value";
    CONSTRUCTOR_RESULT CLASS, "`{name}` is the name of a constructor, which has no return type";
    PLAIN_INITS CLASS, "`{name}` is no constructor and cannot initialize members before its body";
    PLAIN_DEFAULT CLASS, "`{name}` cannot be `= default`; only special members and comparisons can";
    THROWS CLASS, "`{name}` must be `noexcept`, like the function it overrides";
    PAREN_VALUE CLASS, "the field `{name}` cannot get its value in `(...)`; write `= value` or `{{value}}`";
    STATIC_PAREN CLASS, "the field `{name}` cannot get its value in `(...)`; define it outside the class";
    METHOD_TWICE CLASS, "the class has two methods `{name}` with the same parameters";
    STATIC_VALUE CLASS, "the static field `{name}` cannot get its value in the class; write `inline static`, or define it outside";
    NO_DEFAULT CLASS, "`{name}` needs values in braces: its type {type} has a constant or a reference without one";
    NO_DEFAULT_NEW CLASS, "{type} needs values: it has a constant or a reference without one";
    OVERRIDES_DELETED CLASS, "`{name}` overrides a virtual function, so it cannot be deleted";
    OUTSIDE_WORD CLASS, "`{name2}` belongs to the declaration of `{name}` in the class, not here";
    OUTSIDE_THROWS CLASS, "`{name}` is declared `noexcept` in its class and must repeat it here";
    BIT_FIELD_EMPTY CLASS, "`{name}` needs at least 1 bit";
    BIT_FIELD_RUNTIME CLASS, "the number of bits of `{name}` is not known at compile time";
    OUTSIDE_RESULT CLASS, "`{name}` returns {type} here, but {type2} in its class";
    OUTSIDE_THROWS_ADDED CLASS, "`{name}` is declared without `noexcept` in its class";
    OUTSIDE_DELETED CLASS, "`{name}` is declared in its class, so it can no longer be deleted";
    CONST_EMPTY CLASS, "the constant `{name}` needs an initializer: {type} leaves members without a value";
    EMPTY_BASE CLASS, "the first value for {type} goes to its empty base; write empty braces for it first";
    NOT_DECLARED CLASS, "`{name}` is not declared in {type}";
    NO_CONSTRUCTOR CLASS, "{type} declares no constructor, so none can be defined here";
    DIFFERS CLASS, "`{name}` is declared in {type}, but with other parameters or another `const`";
}

const DEPTH: u32 = 64;

type Pending = Option<Rc<[DeclId]>>;

#[derive(Default)]
pub(super) struct Classes {
    pending: HashMap<DeclId, Pending>,
}

impl Classes {
    fn pending(&mut self, typer: &mut Typer, class: DeclId, depth: u32) -> Pending {
        if let Some(known) = self.pending.get(&class) {
            return known.clone();
        }
        self.pending.insert(class, None);
        let result = self.unimplemented(typer, class, depth);
        self.pending.insert(class, result.clone());
        result
    }

    fn unimplemented(&mut self, typer: &mut Typer, class: DeclId, depth: u32) -> Pending {
        if depth > DEPTH || !typer.is_plain_class(class) {
            return None;
        }
        let bases = typer.plain_bases(class)?;
        let mut left: Vec<(DeclId, usize)> = Vec::new();
        for (k, &base) in bases.iter().enumerate() {
            for &one in self.pending(typer, base, depth + 1)?.iter() {
                if !left.iter().any(|&(other, _)| other == one) {
                    left.push((one, k));
                }
            }
        }
        let mut result = Vec::new();
        for (one, from) in left {
            let decl = *typer.program.decl(one);
            if matches!(decl.kind, DeclKind::Destructor | DeclKind::Operator(_)) {
                return None;
            }
            let mut implemented = false;
            for own in typer.members_named(class, decl.name) {
                if typer.program.decl(own).kind != decl.kind {
                    return None;
                }
                implemented |= typer.same_parameters(own, one)? && typer.same_object(own, one);
            }
            let mut may_implement = false;
            for &base in bases[..from].iter().filter(|_| !implemented) {
                let own = typer.members_named(base, decl.name);
                let is_plain = typer.program.bases_of(base).is_empty()
                    && own.iter().all(|&id| !typer.program.decl(id).flags.has(Flags::VIRTUAL));
                may_implement |= !is_plain && typer.declares(base, decl.name);
            }
            let shares = has_virtual_base(typer, bases[from], 0, &mut HashSet::default())
                && !is_plain_heir(typer, bases[from], one);
            for (k, &base) in bases.iter().enumerate().filter(|_| shares && !implemented) {
                may_implement |= k != from && typer.declares(base, decl.name);
            }
            if may_implement {
                return None;
            }
            if !implemented {
                result.push(one);
            }
        }
        let is_interface = typer.program.decl(class).flags.has(Flags::INTERFACE);
        for own in typer.members_of(class) {
            let decl = typer.program.decl(own);
            let open = decl.flags.has(Flags::PURE)
                || is_interface && decl.flags.has(Flags::FORWARD) && !decl.flags.has(Flags::STATIC);
            match decl.kind {
                DeclKind::Function if open => result.push(own),
                DeclKind::Operator(_) if open && !is_interface => result.push(own),
                DeclKind::Operator(_) if open => return None,
                DeclKind::Destructor if decl.flags.has(Flags::PURE) => result.push(own),
                DeclKind::Conversion if decl.flags.has(Flags::PURE) => return None,
                _ => {}
            }
        }
        Some(result.into())
    }

    pub(super) fn created(&mut self, typer: &mut Typer, ty: QTy, at: u32) {
        let is_interface =
            typer.plain_class(ty).is_some_and(|class| typer.program.decl(class).flags.has(Flags::INTERFACE));
        if !is_interface {
            self.object(typer, ty, at);
        }
    }

    fn object(&mut self, typer: &mut Typer, ty: QTy, at: u32) {
        let Some(class) = typer.plain_class(ty) else { return };
        let Some(name) = self.pending(typer, class, 0).and_then(|left| left.first().copied()) else { return };
        let name = typer.program.decl(name).name;
        typer.refuse(at, &ABSTRACT, typed(ty.without_const(), name));
    }

    pub(super) fn variable(&mut self, typer: &mut Typer, id: DeclId) {
        let decl = *typer.program.decl(id);
        let local = typer.program.scope_of(decl.scope).kind == ScopeKind::Block;
        let field = decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC);
        if (local || field) && !decl.flags.has(Flags::BIT_FIELD) {
            let ty = typer.declared(id);
            let object = match typer.types.kind(ty.id) {
                TyKind::Array(element, _) if local && !decl.flags.has(Flags::STATIC) => element,
                _ => ty,
            };
            let copies = decl.ty.is_some_and(|ty| matches!(typer.program.node(ty), TypeNode::Auto));
            if local && copies {
            } else if local {
                if let Some(ty) = typer.held_later(id, None).filter(|_| decl.live == Live::Always) {
                    typer.refuse(decl.at, &HELD_LATER, typed(ty, decl.name));
                }
                self.object(typer, object, decl.at);
            } else {
                self.created(typer, object, decl.at);
            }
        }
        if local {
            aggregate(typer, id, &decl);
        }
    }
}

impl Typer {
    pub(super) fn plain_bases(&mut self, class: DeclId) -> Option<Vec<DeclId>> {
        let ty = self.type_of_class(class);
        let bases = self.bases(ty).yes()?;
        bases.into_iter().map(|(base, ..)| self.plain_class(base)).collect()
    }

    fn declares(&mut self, class: DeclId, name: Symbol) -> bool {
        self.declares_below(class, name, &mut HashSet::default())
    }

    fn declares_below(&mut self, class: DeclId, name: Symbol, met: &mut HashSet<DeclId>) -> bool {
        met.insert(class)
            && (!self.members_named(class, name).is_empty()
                || match self.plain_bases(class) {
                    Some(bases) => bases.into_iter().any(|base| self.declares_below(base, name, met)),
                    None => true,
                })
    }

    fn overridden(&mut self, class: DeclId, method: DeclId, seen: &mut Vec<DeclId>) -> Answer<DeclId> {
        let Some(bases) = self.plain_bases(class) else { return Answer::Unknown };
        let decl = *self.program.decl(method);
        let mut unsure = false;
        for base in bases {
            if seen.contains(&base) {
                continue;
            }
            seen.push(base);
            if !self.is_plain_class(base) {
                return Answer::Unknown;
            }
            for other in self.members_named(base, decl.name) {
                let kind = self.program.decl(other).kind;
                unsure |= matches!(kind, DeclKind::Unsure | DeclKind::Using);
                if kind != decl.kind {
                    continue;
                }
                match self.same_parameters(method, other) {
                    Some(true) if self.same_object(method, other) => return Answer::Yes(other),
                    Some(_) => {}
                    None => unsure = true,
                }
            }
            match self.overridden(base, method, seen) {
                Answer::No => {}
                found => return found,
            }
        }
        if unsure {
            Answer::Unknown
        } else {
            Answer::No
        }
    }

    fn is_virtual_method(&mut self, method: DeclId, depth: u32) -> Option<bool> {
        let decl = *self.program.decl(method);
        let class = self.program.scope_of(decl.scope).owner?;
        let marked = [Flags::VIRTUAL, Flags::PURE, Flags::OVERRIDE].iter().any(|&flag| decl.flags.has(flag));
        if marked || self.program.decl(class).flags.has(Flags::INTERFACE) {
            return Some(true);
        }
        if depth > DEPTH {
            return None;
        }
        match self.overridden(class, method, &mut Vec::new()) {
            Answer::Yes(other) => self.is_virtual_method(other, depth + 1),
            Answer::No => Some(false),
            Answer::Unknown => None,
        }
    }
}

fn anonymous_struct(typer: &mut Typer, class: DeclId) {
    let Some((open, end)) = typer.class_body(class) else { return };
    let tokens = &typer.program.tokens;
    let mut k = open + 1;
    while k < end {
        if tokens.name(k) == Some(Symbol::STRUCT)
            && tokens.is(k + 1, Op::OpenBrace)
            && tokens.partner(k + 1).is_some_and(|close| tokens.is(close + 1, Op::Semicolon))
        {
            typer.refuse(tokens.get(k).at, &ANONYMOUS_STRUCT, Parts::default());
            return;
        }
        k = tokens.partner(k).filter(|&close| close > k).unwrap_or(k) + 1;
    }
}

/// `~A();` and `A();` can each stand only once in a class, whatever stands behind them.
fn special_twice(typer: &mut Typer, class: DeclId) {
    let (mut first, mut second) = (Vec::new(), None);
    for member in typer.members_of(class) {
        let decl = *typer.program.decl(member);
        let special = matches!(decl.kind, DeclKind::Destructor | DeclKind::Constructor)
            && decl.params.is_empty()
            && decl.templates.is_empty()
            && decl.constraint.is_none()
            && !decl.flags.has(Flags::VARIADIC)
            && !typer.is_qualified(&decl);
        if special && first.contains(&decl.kind) {
            second = second.or(Some(decl));
        } else if special {
            first.push(decl.kind);
        }
    }
    if let Some(decl) = second {
        let kind = if decl.kind == DeclKind::Destructor { &DESTRUCTOR_TWICE } else { &CONSTRUCTOR_TWICE };
        typer.refuse_name(decl.at, kind, typer.program.decl(class).name);
    }
}

fn method_twice(typer: &mut Typer, class: DeclId) {
    let is_plain = |id: &DeclId| {
        let decl = typer.program.decl(*id);
        decl.kind == DeclKind::Function
            && decl.templates.is_empty()
            && decl.constraint.is_none()
            && !decl.flags.has(Flags::FRIEND)
            && !typer.is_qualified(decl)
            && decl.name != Symbol::OPERATOR
    };
    let methods: Vec<DeclId> = typer.members_of(class).into_iter().filter(is_plain).collect();
    for (k, &id) in methods.iter().enumerate() {
        let decl = *typer.program.decl(id);
        for &before in &methods[..k] {
            let other = *typer.program.decl(before);
            if other.name != decl.name
                || other.flags.has(Flags::STATIC) != decl.flags.has(Flags::STATIC)
                || !typer.same_object(id, before)
            {
                continue;
            }
            let both = decl.body.is_some()
                && other.body.is_some()
                && !is_volatile(typer, &decl)
                && !is_volatile(typer, &other);
            let prototype = other.body.is_none()
                && other.params.is_empty()
                && decl.params.is_empty()
                && typer.program.decl(class).scope == Program::FILE
                && typer.program.tokens.is(typer.token_of(&other) + 3, Op::Semicolon)
                && {
                    let after = typer.token_of(&decl) + 3;
                    typer.program.tokens.is(after, Op::Semicolon) || typer.program.tokens.is(after, Op::OpenBrace)
                };
            if !(both || prototype) || typer.same_parameters(id, before) != Some(true) {
                continue;
            }
            typer.refuse_name(decl.at, &METHOD_TWICE, decl.name);
            break;
        }
    }
}

fn paren_value(typer: &mut Typer, decl: &Decl) {
    let name = typer.program.tokens.at_offset(decl.at);
    let is_field = decl.tokens.is_some() && typer.program.tokens.name(name) == Some(decl.name);
    if decl.flags.has(Flags::STATIC) || decl.live == Live::WhenInstantiated {
        let Init::Paren(args) = decl.init else { return };
        let Some(first) = typer.program.list::<ExprId>(args).next() else { return };
        let tokens = &typer.program.tokens;
        if tokens.name(name - 1).is_none() && !tokens.is(name - 1, Op::Greater)
            || !matches!(typer.program.expr_kind(first), ExprKind::Literal(_))
        {
            return;
        }
    }
    // `int64 e, f(5);` compiles: only the first name of a declaration is refused.
    let is_first = !typer.program.tokens.is(name - 1, Op::Comma);
    if is_field && is_first && typer.program.tokens.is(name + 1, Op::OpenParen) {
        let outside = decl.flags.has(Flags::STATIC) && !decl.flags.has(Flags::INLINE);
        typer.refuse_name(decl.at, if outside { &STATIC_PAREN } else { &PAREN_VALUE }, decl.name);
    }
}

/// `int64 get() volatile { ... }` stands beside `int64 get() { ... }`.
fn is_volatile(typer: &Typer, method: &Decl) -> bool {
    let tokens = &typer.program.tokens;
    let head = (typer.token_of(method)..tokens.len()).take_while(|&k| !tokens.is(k, Op::OpenBrace));
    head.into_iter().any(|k| tokens.name(k) == Some(Symbol::VOLATILE))
}

fn static_value(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let words = [Flags::INLINE, Flags::CONST, Flags::CONSTEXPR];
    let is_set = decl.flags.has(Flags::STATIC) && !words.iter().any(|&word| decl.flags.has(word));
    let tokens = &typer.program.tokens;
    let name = tokens.at_offset(decl.at);
    let braces = is_set
        && matches!(decl.init, Init::Braces(_))
        && tokens.is(name + 1, Op::OpenBrace)
        && tokens.is(name + 3, Op::CloseBrace)
        && tokens.is(name + 4, Op::Semicolon)
        && typer.number_at(name + 2).is_some()
        && tokens.name(typer.head_of(decl)) == Some(Symbol::STATIC)
        && typer.head_of(decl) + 2 == name
        && Number::named(typer.text_of(name - 1)).is_some();
    if !is_set || !(tokens.is(name + 1, Op::Assign) || braces) || typer.declared(id).constant {
        return;
    }
    let tokens = &typer.program.tokens;
    let ends = |k: u32| [Op::Semicolon, Op::OpenBrace, Op::CloseBrace, Op::Colon].iter().any(|&op| tokens.is(k, op));
    let first = (0..name).rev().find(|&k| ends(k)).map_or(0, |k| k + 1);
    let is_plain = |k: u32| !matches!(tokens.name(k), Some(Symbol::CONST | Symbol::CONSTINIT | Symbol::THREAD_LOCAL));
    if (first..name).all(is_plain) {
        typer.refuse_name(decl.at, &STATIC_VALUE, decl.name);
    }
}

pub(super) fn check(typer: &mut Typer, classes: &mut Classes) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        if decl.live != Live::Always {
            if decl.kind == DeclKind::Field && matches!(decl.init, Init::Paren(_)) {
                let scope = typer.program.scope_of(decl.scope);
                let Some(class) = scope.owner.map(|owner| typer.program.decl(owner)) else { continue };
                if !scope.unsure
                    && class.kind == DeclKind::Class
                    && !class.templates.is_empty()
                    && class.arguments.is_none()
                    && typer.program.scope_of(class.scope).kind == ScopeKind::File
                {
                    paren_value(typer, &decl);
                }
            }
            continue;
        }
        match decl.kind {
            DeclKind::Class
                if decl.flags.has(Flags::SPECIALIZED)
                    && decl.templates.is_empty()
                    && decl.arguments.is_some()
                    && decl.scope == Program::FILE
                    && decl.inner.is_some_and(|scope| !typer.program.scope_of(scope).unsure) =>
            {
                for member in typer.members_of(id) {
                    let field = typer.program.decl(member);
                    if field.kind == DeclKind::Field
                        && field.flags.has(Flags::CONSTEXPR)
                        && !field.flags.has(Flags::STATIC.with(Flags::BIT_FIELD))
                    {
                        typer.refuse_name(field.at, &CONSTEXPR_FIELD, field.name);
                    }
                }
            }
            DeclKind::Class if typer.is_plain_class(id) => {
                bases(typer, id, &decl);
                if decl.flags.has(Flags::ANONYMOUS) && decl.scope == Program::FILE {
                    anonymous_struct(typer, id);
                }
                special_twice(typer, id);
                method_twice(typer, id);
                for member in typer.members_of(id) {
                    let member_decl = *typer.program.decl(member);
                    match member_decl.kind {
                        DeclKind::Function => method(typer, id, member, &member_decl),
                        DeclKind::Operator(_) => operator_words(typer, id, member, &member_decl),
                        DeclKind::Constructor => constructor_words(typer, &member_decl),
                        DeclKind::Destructor if !member_decl.params.is_empty() => {
                            typer.refuse_name(member_decl.at, &DESTRUCTOR_PARAMETERS, member_decl.name);
                        }
                        DeclKind::Field => {
                            field(typer, &decl, member, &member_decl);
                            static_value(typer, member, &member_decl);
                            paren_value(typer, &member_decl);
                        }
                        _ => {}
                    }
                }
            }
            DeclKind::Constructor if decl.body.is_some() => {
                constructor(typer, &decl);
                outside_unknown(typer, &decl);
            }
            DeclKind::Operator(_) if decl.body.is_some() => outside_unknown(typer, &decl),
            DeclKind::Variable => {
                let kind = typer.program.scope_of(decl.scope).kind;
                if matches!(kind, ScopeKind::File | ScopeKind::Namespace) && !typer.is_qualified(&decl) {
                    aggregate(typer, id, &decl);
                }
            }
            _ => {}
        }
        if decl.kind == DeclKind::Function {
            outside(typer, id, &decl);
            let result = typer.declared(id);
            classes.created(typer, result, decl.at);
            for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
                let (ty, at) = (typer.declared(param), typer.program.decl(param).at);
                classes.created(typer, ty, at);
            }
        }
    }
}

fn has_virtual_base(typer: &mut Typer, class: DeclId, depth: u32, met: &mut HashSet<DeclId>) -> bool {
    met.insert(class)
        && (depth > DEPTH
            || typer.program.bases_of(class).iter().any(|base| base.is_virtual)
            || typer
                .plain_bases(class)
                .is_none_or(|bases| bases.iter().any(|&one| has_virtual_base(typer, one, depth + 1, met))))
}

/// `struct A : virtual I { };`: only such an heir without a virtual function hides the one another base has for `I`.
fn is_plain_heir(typer: &mut Typer, class: DeclId, pure: DeclId) -> bool {
    let is_interface = |class: DeclId| typer.program.decl(class).flags.has(Flags::INTERFACE);
    let owner = typer.program.scope_of(typer.program.decl(pure).scope).owner;
    let direct = typer.program.bases_of(class).iter().any(|base| base.is_virtual);
    if !direct || is_interface(class) || owner.is_none_or(is_interface) {
        return false;
    }
    typer.members_of(class).into_iter().all(|id| {
        let decl = typer.program.decl(id);
        !decl.flags.has(Flags::VIRTUAL)
            && (decl.kind != DeclKind::Function || typer.is_virtual_method(id, 0) == Some(false))
    })
}

fn is_simple(typer: &Typer, class: DeclId) -> bool {
    typer.is_plain_class(class)
        && !typer.program.decl(class).flags.has(Flags::UNION)
        && typer.members_of(class).iter().all(|&id| {
            let decl = typer.program.decl(id);
            !matches!(decl.kind, DeclKind::Constructor | DeclKind::Unsure | DeclKind::Using)
                && !decl.flags.has(Flags::VIRTUAL)
                && decl.name != Symbol::NONE
        })
}

fn aggregate(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let ty = typer.declared(id);
    let Some(class) = typer.plain_class(ty).filter(|&class| is_simple(typer, class)) else { return };
    match decl.init {
        Init::None if decl.kind == DeclKind::Variable && !decl.flags.has(Flags::EXTERN) => {
            if typer.reported_in(decl.at, decl.at) {
                return;
            }
            let kind = match unset(typer, class, ty.constant) {
                Some(true) => &NO_DEFAULT,
                Some(false) => &CONST_EMPTY,
                None => return,
            };
            let scope = typer.program.scope_of(decl.scope);
            let parts = typed(ty.without_const(), decl.name);
            if typer.program.decl(class).scope == decl.scope
                && scope.kind == ScopeKind::Block
                && scope
                    .parent
                    .and_then(|id| typer.program.scope_of(id).owner)
                    .is_some_and(|id| typer.program.decl(id).kind == DeclKind::Lambda)
            {
                typer.refuse(decl.at, kind, parts);
            } else {
                typer.refuse_local(decl, decl.at, kind, parts);
            }
        }
        Init::Braces(value) => {
            let ExprKind::Braces { items, designated: false } = typer.program.expr_kind(value) else { return };
            let Some(first) = typer.program.list::<ExprId>(items).next() else { return };
            let Some(base) = typer.plain_bases(class).and_then(|bases| bases.first().copied()) else { return };
            let empty = is_simple(typer, base)
                && typer.program.bases_of(base).is_empty()
                && typer.members_of(base).iter().all(|&id| typer.program.decl(id).kind != DeclKind::Field);
            let number = typer.quiet(first).ty;
            let at = typer.start(first);
            if empty && matches!(typer.types.kind(number.id), TyKind::Number(_)) && !typer.reported_in(decl.at, at) {
                typer.refuse_local(decl, at, &EMPTY_BASE, typed(ty.without_const(), decl.name));
            }
        }
        _ => {}
    }
}

/// `Some(true)`: a field needs a value in any object. `Some(false)`: only in a constant one.
fn unset(typer: &mut Typer, class: DeclId, constant: bool) -> Option<bool> {
    unset_below(typer, class, constant, &mut HashSet::default())
}

fn unset_below(typer: &mut Typer, class: DeclId, constant: bool, met: &mut HashSet<DeclId>) -> Option<bool> {
    if !met.insert(class) || !is_simple(typer, class) {
        return None;
    }
    let given = typer.given_unions(class, &[]);
    for member in typer.members_of(class) {
        let field = *typer.program.decl(member);
        if given.iter().any(|&(start, end)| (start..end).contains(&field.at)) {
            continue;
        }
        let empty = field.kind == DeclKind::Field
            && field.init == Init::None
            && field.tokens.is_none()
            && !field.flags.has(Flags::STATIC);
        if !empty {
            continue;
        }
        let of = typer.declared(member);
        let found = match typer.types.kind(of.id) {
            TyKind::Number(_) | TyKind::Enum(_) if of.constant => Some(true),
            TyKind::Reference(_, Binding::Lvalue) => Some(true),
            TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_) if constant => Some(false),
            TyKind::Class(..) if !of.constant => {
                typer.plain_class(of).and_then(|inner| unset_below(typer, inner, constant, met))
            }
            _ => None,
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

pub(super) fn lacks_value(typer: &mut Typer, ty: QTy, at: u32) {
    let Some(class) = typer.plain_class(ty) else { return };
    if unset(typer, class, false) == Some(true) {
        typer.refuse(at, &NO_DEFAULT_NEW, typed(ty.without_const(), Symbol::NONE));
    }
}

fn bases(typer: &mut Typer, class: DeclId, decl: &Decl) {
    let mut seen: Vec<QTy> = Vec::new();
    for base in typer.program.bases_of(class).to_vec() {
        let at = typer.first_part(base.ty).unwrap_or(decl.at);
        let ty = typer.resolve(base.ty).without_const();
        if typer.is_open(ty) {
            continue;
        }
        let parts = typed(ty, decl.name);
        match typer.types.kind(ty.id) {
            TyKind::Class(Owner::Script(other), _) => {
                let name = typer.program.decl(other).name;
                let specialized = |one: &Decl| one.name == name && one.flags.has(Flags::SPECIALIZED);
                if typer.program.decl(other).flags.has(Flags::FINAL) && !typer.program.decls.iter().any(specialized) {
                    typer.refuse(at, &BASE_FINAL, parts);
                } else if typer.is_defined_behind(ty, at) || typer.is_only_declared(other) {
                    typer.refuse(at, &BASE_LATER, parts);
                }
            }
            TyKind::Class(..) => {}
            TyKind::Number(_) | TyKind::Enum(Owner::Script(_)) => typer.refuse(at, &BASE_NO_CLASS, parts),
            _ => continue,
        }
        if seen.contains(&ty) {
            typer.refuse(at, &BASE_TWICE, parts);
        }
        seen.push(ty);
    }
}

fn method(typer: &mut Typer, class: DeclId, id: DeclId, decl: &Decl) {
    let has = |flag| decl.flags.has(flag);
    if has(Flags::FRIEND) || decl.live != Live::Always {
        return;
    }
    if decl.kind == DeclKind::Function && decl.name == typer.program.decl(class).name {
        typer.refuse_name(decl.at, &CONSTRUCTOR_RESULT, decl.name);
        return;
    }
    if decl.kind == DeclKind::Function && has(Flags::DEFAULTED) {
        typer.refuse_member_name(decl, &PLAIN_DEFAULT);
        return;
    }
    let ends = typer.tail_of(decl).filter(|_| decl.templates.is_empty()).map(|(_, end)| end);
    if ends
        .is_some_and(|end| typer.program.tokens.is(end, Op::Colon) && typer.program.tokens.is(end + 2, Op::OpenParen))
    {
        typer.refuse_name(decl.at, &PLAIN_INITS, decl.name);
        return;
    }
    let of_class = typer.type_of_class(class);
    if has(Flags::STATIC) && typer.lacks_semicolon(decl) {
        return;
    }
    if has(Flags::STATIC) {
        if has(Flags::VIRTUAL) {
            typer.refuse_name(decl.at, &STATIC_VIRTUAL, decl.name);
        } else if has(Flags::CONST) {
            typer.refuse_name(decl.at, &STATIC_CONST, decl.name);
        }
        for other in typer.members_named(class, decl.name) {
            let plain = *typer.program.decl(other);
            let conflicts = plain.kind == decl.kind
                && !plain.flags.has(Flags::STATIC)
                && !plain.flags.has(Flags::CONST)
                && !plain.flags.has(Flags::FRIEND);
            if conflicts && typer.same_parameters(id, other) == Some(true) {
                typer.refuse_member(decl, decl.at.max(plain.at), &STATIC_AND_PLAIN, named(decl.name));
            }
        }
        return;
    }
    let needs = has(Flags::OVERRIDE) || has(Flags::PURE) || has(Flags::FINAL);
    if !needs && typer.program.bases_of(class).is_empty() {
        return;
    }
    let is_interface = typer.program.decl(class).flags.has(Flags::INTERFACE);
    if has(Flags::RVALUE_ONLY) || has(Flags::LVALUE_ONLY) && !has(Flags::OVERRIDE) {
        return;
    }
    let found = typer.overridden(class, id, &mut Vec::new());
    if has(Flags::LVALUE_ONLY) && !matches!(found, Answer::No) {
        return;
    }
    let other = match found {
        Answer::Unknown => return,
        Answer::Yes(other) => match typer.is_virtual_method(other, 0) {
            Some(true) => Some(other),
            Some(false) => None,
            None => return,
        },
        Answer::No => None,
    };
    let Some(other) = other else {
        if has(Flags::OVERRIDE) {
            typer.refuse_member(decl, decl.at, &OVERRIDES_NOTHING, typed(of_class, decl.name));
        } else if !has(Flags::VIRTUAL) && !is_interface {
            if has(Flags::PURE) {
                typer.refuse_part(decl, LocalPart::PureMethod, decl.at, &PURE_PLAIN, named(decl.name));
            } else if has(Flags::FINAL) {
                typer.refuse_member_name(decl, &FINAL_PLAIN);
            }
        }
        return;
    };
    if typer.program.decl(other).flags.has(Flags::FINAL) {
        typer.refuse_member(decl, decl.at, &OVERRIDES_FINAL, typed(of_class, decl.name));
        return;
    }
    let before = *typer.program.decl(other);
    if has(Flags::DELETED) && !before.flags.has(Flags::DELETED) {
        typer.refuse_member_name(decl, &OVERRIDES_DELETED);
        return;
    }
    if typer.noexcept(&before) == Some(true) && typer.noexcept(decl) == Some(false) && !has(Flags::DELETED) {
        typer.refuse_member_name(decl, &THROWS);
        return;
    }
    let (own, wanted) = (typer.declared(id), typer.declared(other));
    let simple = |typer: &Typer, ty: QTy| {
        !typer.is_open(ty) && matches!(typer.types.kind(ty.id), TyKind::Number(_) | TyKind::Void | TyKind::Enum(_))
    };
    let pointee = |typer: &Typer, ty: QTy| match typer.types.kind(ty.id) {
        TyKind::Pointer(target) if !typer.is_open(target) => Some(target.id),
        _ => None,
    };
    let is_number = |typer: &Typer, id| matches!(typer.types.kind(id), TyKind::Number(_));
    let other_target = match (pointee(typer, own), pointee(typer, wanted)) {
        (Some(a), Some(b)) => a != b && (is_number(typer, a) || is_number(typer, b)),
        _ => false,
    };
    if other_target || own.id != wanted.id && simple(typer, own) && simple(typer, wanted) {
        let parts = Parts { types: [Some(own), Some(wanted)], ..named(decl.name) };
        typer.refuse_member(decl, decl.at, &OVERRIDES_RESULT, parts);
    }
}

fn operator_words(typer: &mut Typer, class: DeclId, id: DeclId, decl: &Decl) {
    let has = |flag| decl.flags.has(flag);
    if has(Flags::FRIEND) || has(Flags::STATIC) || typer.program.decl(class).flags.has(Flags::INTERFACE) {
        return;
    }
    if has(Flags::OVERRIDE) {
        if matches!(typer.overridden(class, id, &mut Vec::new()), Answer::No) {
            let of_class = typer.type_of_class(class);
            typer.refuse_member(decl, decl.at, &OVERRIDES_NOTHING, typed(of_class, decl.name));
        }
    } else if has(Flags::PURE) && !has(Flags::VIRTUAL) && typer.program.bases_of(class).is_empty() {
        typer.refuse_part(decl, LocalPart::PureMethod, decl.at, &PURE_PLAIN, named(decl.name));
    }
}

fn constructor_words(typer: &mut Typer, decl: &Decl) {
    if !typer.lacks_semicolon(decl)
        && [Flags::CONST, Flags::STATIC, Flags::VIRTUAL].iter().any(|&flag| decl.flags.has(flag))
    {
        typer.refuse_name(decl.at, &CONSTRUCTOR_WORD, decl.name);
    }
}

fn field(typer: &mut Typer, class: &Decl, id: DeclId, decl: &Decl) {
    let has = |flag| decl.flags.has(flag);
    let Some(node) = decl.ty.map(|ty| typer.program.node(ty)) else { return };
    if has(Flags::BIT_FIELD) {
        return bit_field(typer, decl);
    }
    if has(Flags::VIRTUAL) {
        typer.refuse_name(decl.at, &VIRTUAL_FIELD, decl.name);
    }
    let is_reference = matches!(node, TypeNode::Reference(..));
    if has(Flags::MUTABLE) && (has(Flags::STATIC) || is_reference || matches!(node, TypeNode::Const(_))) {
        typer.refuse_name(decl.at, &MUTABLE_FIELD, decl.name);
    }
    if has(Flags::STATIC) {
        if typer.is_inside_function(class.scope) {
            typer.refuse_name(decl.at, &LOCAL_STATIC, decl.name);
        }
        return;
    }
    if has(Flags::CONSTEXPR) {
        typer.refuse_name(decl.at, &CONSTEXPR_FIELD, decl.name);
    } else if typer.program.tokens.name(typer.head_of(decl)) == Some(Symbol::CONSTINIT)
        && typer.head_of(decl) + 2 == typer.token_of(decl)
        && matches!(decl.init, Init::Value(_))
        && Number::named(typer.text_of(typer.token_of(decl) - 1)).is_some()
    {
        typer.refuse_member_name(decl, &CONSTINIT_FIELD);
    } else if matches!(node, TypeNode::Auto) && matches!(decl.init, Init::Value(_) | Init::None) {
        let before = typer.reports.len();
        typer.refuse_name(decl.at, &AUTO_FIELD, decl.name);
        let head = typer.head_of(decl);
        if decl.init == Init::None
            && typer.program.scope_of(class.scope).kind == ScopeKind::Block
            && !class.flags.has(Flags::UNION.with(Flags::INTERFACE).with(Flags::ANONYMOUS))
            && typer.program.tokens.name(head) == Some(Symbol::AUTO)
            && typer.token_of(decl) == head + 1
            && typer.program.tokens.is(head + 2, Op::Semicolon)
            && typer.reports.len() > before
        {
            typer.reports[before].local = Some(crate::base::LocalCheck::AccessorMember);
        }
    }
    if class.flags.has(Flags::INTERFACE) {
        typer.refuse_name(decl.at, &INTERFACE_FIELD, decl.name);
    }
    if let Some(name) = later_nested_type(typer, class, decl, node) {
        typer.refuse(decl.at, &NESTED_LATER, Parts { names: [decl.name, name], ..Parts::default() });
    }
    if let Some(ty) = typer.held_later(id, class.inner) {
        typer.refuse(decl.at, &HELD_LATER, typed(ty, decl.name));
    }
    if class.flags.has(Flags::UNION) && is_reference {
        let ty = typer.declared(id);
        typer.refuse_member(decl, decl.at, &UNION_REFERENCE, typed(ty, decl.name));
    }
}

fn later_nested_type(typer: &Typer, class: &Decl, field: &Decl, node: TypeNode) -> Option<Symbol> {
    let program = &typer.program;
    let node = if let TypeNode::Pointer(to) = node { program.node(to) } else { node };
    let TypeNode::Named { path, scope } = node else { return None };
    let [part] = program.path(path) else { return None };
    if program.extent != Extent::Whole
        || class.scope != Program::FILE
        || class.bases.0 != class.bases.1
        || Some(scope) != class.inner
        || path.global
        || part.args.is_some()
    {
        return None;
    }
    let inner = program.scope_of(scope);
    let id = inner.named(part.name).next()?;
    let text = program.tokens.names.text(part.name);
    let k = program.tokens.at_offset(part.at);
    let tag = matches!(
        program.tokens.name(k.saturating_sub(1)),
        Some(Symbol::STRUCT | Symbol::CLASS | Symbol::UNION | Symbol::INTERFACE)
    );
    (program.decl(id).at > field.at
        && !tag
        && typer.is_plain_class(id)
        && inner.opened.is_empty()
        && text != "nullptr_t"
        && Number::named(text).is_none()
        && program.find_path(path, class.scope, &typer.library) == Found::Nothing)
        .then_some(part.name)
}

fn bit_field(typer: &mut Typer, decl: &Decl) {
    let k = typer.token_of(decl);
    let tokens = &typer.program.tokens;
    let colon = if tokens.is(k, Op::Colon) { k } else { k + 1 };
    let comma = tokens.is(colon + 2, Op::Comma);
    let ends = tokens.is(colon + 2, Op::Semicolon) || comma;
    if comma
        && colon != k
        && tokens.is(colon, Op::Colon)
        && tokens.name(colon + 3).is_some()
        && (tokens.is(colon + 4, Op::Colon) || tokens.is(colon + 4, Op::Semicolon))
        && (tokens.name(colon + 1).is_some() || typer.number_at(colon + 1).is_some())
    {
        typer.refuse_name(decl.at, &BIT_FIELD_LIST, decl.name);
    }
    let Some(ty) = decl.ty.map(|ty| typer.resolve(ty)) else { return };
    let TyKind::Number(number) = typer.types.kind(ty.id) else { return };
    if number.is_float() {
        typer.refuse(decl.at, &BIT_FIELD_TYPE, typed(ty, decl.name));
        return;
    }
    let width = typer.number_at(colon + 1).filter(|_| ends);
    let is_negative = typer.program.tokens.is(colon + 1, Op::Minus)
        && typer.number_at(colon + 2).is_some_and(|number| number > 0)
        && typer.program.tokens.is(colon + 3, Op::Semicolon);
    let single = colon != k && !comma && decl.name != Symbol::NONE && typer.program.tokens.is(colon, Op::Colon);
    if let Some(name) = typer.program.tokens.name(colon + 1).filter(|_| ends) {
        if let Some((scope, number)) = typer.mutable_number(name, decl.scope, decl.at) {
            if single && scope == Program::FILE && !number.is_float() {
                typer.refuse_member_name(decl, &BIT_FIELD_RUNTIME);
            } else {
                typer.refuse_name(decl.at, &BIT_FIELD_RUNTIME, decl.name);
            }
        }
    }
    if (width == Some(0) || is_negative) && colon != k {
        if width == Some(0) && single && in_free_function(typer, decl.scope) {
            typer.refuse_member_name(decl, &BIT_FIELD_EMPTY);
        } else {
            let before = typer.reports.len();
            typer.refuse_name(decl.at, &BIT_FIELD_EMPTY, decl.name);
            if width == Some(0) && single && typer.reports.len() > before {
                typer.reports[before].local = Some(crate::base::LocalCheck::AccessorMember);
            }
        }
    }
    if let Some(width) = width.filter(|&width| number != Number::Bool && width > i64::from(number.bits())) {
        let parts = Parts { numbers: [width, i64::from(number.bits())], ..named(decl.name) };
        typer.refuse(decl.at, &BIT_FIELD_WIDE, parts);
    }
}

fn explicit_throwing(typer: &Typer, decl: &Decl) -> bool {
    let tokens = &typer.program.tokens;
    let Some((start, end)) = typer.tail_of(decl) else { return false };
    end == start + 4
        && tokens.name(start) == Some(Symbol::NOEXCEPT)
        && tokens.is(start + 1, Op::OpenParen)
        && tokens.name(start + 2) == Some(Symbol::FALSE)
        && tokens.is(start + 3, Op::CloseParen)
        && tokens.is(end, Op::OpenBrace)
}

fn refuse_definition(typer: &mut Typer, decl: &Decl, class: DeclId, kind: &'static Kind, parts: Parts) {
    let before = typer.reports.len();
    typer.refuse(decl.at, kind, parts);
    let program = &typer.program;
    let owner = program.decl(class);
    let tokens = &program.tokens;
    let name = typer.token_of(decl);
    let head = typer.head_of(decl);
    if typer.reports.len() == before
        || program.extent != Extent::Whole
        || !program.stuck.is_empty()
        || owner.scope != Program::FILE
        || owner.at >= decl.at
        || owner.flags.has(Flags::UNION)
        || !program.bases_of(class).is_empty()
        || decl.body.is_none()
        || !decl.templates.is_empty()
        || decl.arguments.is_some()
        || decl.constraint.is_some()
        || decl.flags.has(Flags::FRIEND)
        || !decl.params.is_empty()
        || head < 3
        || name != head + if decl.kind == DeclKind::Constructor { 2 } else { 3 }
        || tokens.name(name - 2) != Some(owner.name)
        || !tokens.is(name + 1, Op::OpenParen)
        || !tokens.is(name + 2, Op::CloseParen)
        || !tokens.is(head - 1, Op::OpenBrace)
        || !matches!(tokens.name(head - 3), Some(Symbol::CLASS | Symbol::STRUCT))
    {
        return;
    }
    let Some(wrapper) = tokens.name(head - 2).filter(|&name| name != owner.name) else { return };
    let plain = typer.decls_named(wrapper).any(|other| {
        other.at == tokens.get(head - 2).at
            && other.kind == DeclKind::Class
            && other.live == Live::Always
            && other.templates.is_empty()
            && other.arguments.is_none()
            && other.inner.is_some_and(|inner| !program.scope_of(inner).unsure)
            && matches!(program.scope_of(other.scope).kind, ScopeKind::File | ScopeKind::Block)
    });
    if plain && typer.members_named(class, decl.name).len() <= 1 {
        typer.reports[before].local = Some(LocalCheck::Declaration { part: LocalPart::Member, made: None });
    }
}

fn outside(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let scope = typer.program.scope_of(decl.scope);
    let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return };
    if !typer.is_qualified(decl) || !typer.is_plain_class(class) {
        return;
    }
    let of_class = typer.type_of_class(class);
    let same: Vec<DeclId> = typer.members_named(class, decl.name);
    if same.is_empty() {
        if !typer.class_body(class).is_none_or(|body| typer.is_written_in(body, decl.name)) {
            refuse_definition(typer, decl, class, &NOT_DECLARED, typed(of_class, decl.name));
        }
        return;
    }
    let mut k = typer.head_of(decl);
    while let Some(word) = typer.program.tokens.name(k).filter(|word| word.is_reserved()) {
        if matches!(word, Symbol::STATIC | Symbol::VIRTUAL | Symbol::EXPLICIT) {
            let parts = Parts { names: [decl.name, word], ..Parts::default() };
            typer.refuse(typer.program.tokens.get(k).at, &OUTSIDE_WORD, parts);
            return;
        }
        k += 1;
    }
    for other in same {
        let other_decl = *typer.program.decl(other);
        if other_decl.kind != decl.kind || !other_decl.templates.is_empty() || other_decl.flags.has(Flags::FRIEND) {
            return;
        }
        if typer.same_parameters(id, other) != Some(false) && typer.same_object(id, other) {
            if typer.same_parameters(id, other) == Some(true) {
                declarations::default_again(typer, &other_decl, decl);
                let (own, wanted) = (typer.declared(id), typer.declared(other));
                let is_number = |ty: QTy| match typer.types.kind(ty.id) {
                    TyKind::Pointer(to) => matches!(typer.types.kind(to.id), TyKind::Number(_)),
                    kind => matches!(kind, TyKind::Number(_)),
                };
                if decl.flags.has(Flags::DELETED) {
                    typer.refuse_name(decl.at, &OUTSIDE_DELETED, decl.name);
                } else if own.id != wanted.id && is_number(own) && is_number(wanted) {
                    let parts = Parts { types: [Some(own), Some(wanted)], ..named(decl.name) };
                    refuse_definition(typer, decl, class, &OUTSIDE_RESULT, parts);
                } else if typer.noexcept(&other_decl) == Some(true) && typer.noexcept(decl) == Some(false) {
                    refuse_definition(typer, decl, class, &OUTSIDE_THROWS, named(decl.name));
                } else if typer.noexcept(&other_decl) == Some(false)
                    && (typer.noexcept(decl) == Some(true) || explicit_throwing(typer, decl))
                {
                    refuse_definition(typer, decl, class, &OUTSIDE_THROWS_ADDED, named(decl.name));
                }
            }
            return;
        }
        if typer.same_parameters(id, other).is_none() {
            return;
        }
    }
    refuse_definition(typer, decl, class, &DIFFERS, typed(of_class, decl.name));
}

/// A constructor or an operator defined outside of a class that declares none.
fn outside_unknown(typer: &mut Typer, decl: &Decl) {
    let scope = typer.program.scope_of(decl.scope);
    let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return };
    if !typer.is_qualified(decl) || !typer.is_plain_class(class) || !decl.templates.is_empty() {
        return;
    }
    let is_constructor = decl.kind == DeclKind::Constructor;
    if is_constructor && typer.program.tokens.name(typer.head_of(decl)) == Some(Symbol::EXPLICIT) {
        let parts = Parts { names: [decl.name, Symbol::EXPLICIT], ..Parts::default() };
        typer.refuse(decl.at, &OUTSIDE_WORD, parts);
        return;
    }
    let declared = typer.members_of(class).iter().any(|&id| {
        let own = typer.program.decl(id);
        own.kind == decl.kind || is_constructor && own.kind == DeclKind::Unsure
    });
    let mut params = typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>().into_iter();
    let takes_number = params.next().is_some_and(|id| {
        let ty = typer.declared(id);
        matches!(typer.types.kind(ty.id), TyKind::Number(_))
    });
    if !declared && (takes_number || decl.params.is_empty() || !is_constructor) {
        let of_class = typer.type_of_class(class);
        let kind = if is_constructor { &NO_CONSTRUCTOR } else { &NOT_DECLARED };
        refuse_definition(typer, decl, class, kind, typed(of_class, decl.name));
    }
}

fn constructor(typer: &mut Typer, decl: &Decl) {
    let scope = typer.program.scope_of(decl.scope);
    let Some(class) = scope.owner.filter(|_| scope.kind == ScopeKind::Class) else { return };
    let class_decl = *typer.program.decl(class);
    if !typer.is_plain_class(class) || class_decl.flags.has(Flags::ANONYMOUS) || class_decl.flags.has(Flags::UNION) {
        return;
    }
    let inits: Vec<ExprId> = typer.program.list(decl.inits).collect();
    if let Some(&last) = inits.last() {
        let end = typer.program.tokens.at_offset(typer.program.expr_span(last).end);
        if !typer.program.tokens.is(end, Op::OpenBrace) {
            return;
        }
    } else if typer.tail_of(decl).is_none_or(|(_, end)| typer.program.tokens.is(end, Op::Colon)) {
        return;
    }
    let of_class = typer.type_of_class(class);
    let mut seen: Vec<Symbol> = Vec::new();
    let mut delegates = false;
    for init in &inits {
        let ExprKind::MemberInit { path, args, .. } = typer.program.expr_kind(*init) else { return };
        let at = typer.start(*init);
        let &[part] = typer.program.path(path) else {
            let of_std = matches!(typer.program.path(path), [space, base] if space.name == Symbol::STD
                && base.args.is_none() && typer.program.tokens.names.text(base.name) == "exception");
            if of_std && gives_text(typer, args) {
                typer.refuse_name(at, &EXCEPTION_TEXT, class_decl.name);
            }
            seen.push(Symbol::NONE);
            continue;
        };
        if part.args.is_some() {
            seen.push(Symbol::NONE);
            continue;
        }
        if part.name == class_decl.name {
            delegates = true;
            if args.len() == 1 && copies_through_number(typer, class, decl, args) {
                typer.refuse_name(at, &COPY_DELEGATES, class_decl.name);
            }
            continue;
        }
        let is_field = typer
            .members_named(class, part.name)
            .iter()
            .map(|&one| typer.program.decl(one))
            .any(|one| one.kind == DeclKind::Field && !one.flags.has(Flags::STATIC));
        if seen.contains(&part.name) {
            if is_field || is_named_base(typer, class, part.name) {
                typer.refuse_part(decl, LocalPart::Initializer, at, &INIT_TWICE, typed(of_class, part.name));
            }
        } else if !is_field && !is_base(typer, class, part.name, decl) {
            typer.refuse_part(decl, LocalPart::Initializer, at, &INIT_UNKNOWN, typed(of_class, part.name));
        }
        seen.push(part.name);
    }
    if delegates {
        if inits.len() > 1 {
            let at = typer.start(inits[1]);
            typer.refuse_part(decl, LocalPart::Initializer, at, &INIT_DELEGATES, named(class_decl.name));
        }
        return;
    }
    let end = decl.body.map_or(decl.at, |body| typer.program.stmts[body.0 as usize].1.end);
    if typer.reported_in(decl.at, end) {
        return;
    }
    let unions = typer.given_unions(class, &seen);
    for field in typer.members_of(class) {
        let member = *typer.program.decl(field);
        let given = member.init != Init::None
            || seen.contains(&member.name)
            || unions.iter().any(|&(start, end)| (start..end).contains(&member.at));
        if member.kind != DeclKind::Field || member.flags.has(Flags::STATIC) || given {
            continue;
        }
        let ty = typer.declared(field);
        if typer.is_open(ty) {
            continue;
        }
        match typer.types.kind(ty.id) {
            TyKind::Reference(_, Binding::Lvalue) => typer.refuse_member(decl, decl.at, &UNBOUND, named(member.name)),
            TyKind::Number(_) | TyKind::Enum(_) if ty.constant => {
                typer.refuse_member(decl, decl.at, &UNSET, named(member.name));
            }
            _ => {}
        }
    }
}

/// `std::exception(other)` compiles.
fn gives_text(typer: &mut Typer, args: List) -> bool {
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let is_text = |typer: &mut Typer, arg: ExprId| {
        let ty = match typer.program.found(arg, &typer.library) {
            Found::Decl(id) => typer.declared(id),
            _ => typer.quiet(arg).ty,
        };
        let ty = typer.types.referred(ty).0;
        let is_string = ["std::string", "std::string_view"].iter().any(|name| typer.is_of(ty, name));
        is_string || matches!(typer.types.kind(ty.id), TyKind::Number(_) | TyKind::Array(..) | TyKind::Pointer(_))
    };
    args.len() > 1 || args.first().is_some_and(|&arg| is_text(typer, arg))
}

fn copies_through_number(typer: &mut Typer, class: DeclId, decl: &Decl, args: List) -> bool {
    let of_class = typer.type_of_class(class);
    let taken = |typer: &mut Typer, decl: &Decl| {
        let param = typer.program.list::<DeclId>(decl.params).next().filter(|_| decl.params.len() == 1)?;
        let ty = typer.declared(param);
        Some(typer.types.referred(ty))
    };
    let is_own = |found: Option<(QTy, Option<Binding>)>| {
        found.is_some_and(|(ty, binding)| ty.id == of_class.id && binding.is_some())
    };
    let own = taken(typer, decl);
    let Some(value) = typer.program.list::<ExprId>(args).next() else { return false };
    let value = typer.quiet(value).ty;
    if !is_own(own) || !matches!(typer.types.kind(typer.types.referred(value).0.id), TyKind::Number(_)) {
        return false;
    }
    let mut above = 0;
    for member in typer.members_of(class) {
        let other = *typer.program.decl(member);
        if other.kind != DeclKind::Constructor || other.at == decl.at || typer.is_qualified(&other) {
            continue;
        }
        if !other.templates.is_empty() || other.flags.has(Flags::VARIADIC) {
            return false;
        }
        let Some((ty, binding)) = taken(typer, &other) else { continue };
        let is_number = binding.is_none() && matches!(typer.types.kind(ty.id), TyKind::Number(_));
        if is_number && other.at < decl.at {
            above += 1;
        } else if !is_own(Some((ty, binding))) || other.at < decl.at {
            return false;
        }
    }
    above == 1
}

fn is_named_base(typer: &mut Typer, class: DeclId, name: Symbol) -> bool {
    let bases = typer.plain_bases(class).unwrap_or_default();
    bases.into_iter().any(|base| typer.program.decl(base).name == name)
}

fn in_free_function(typer: &Typer, scope: ScopeId) -> bool {
    let program = &typer.program;
    let mut outer = program.scope_of(scope).parent;
    while let Some(scope) = outer.map(|id| program.scope_of(id)) {
        if scope.kind != ScopeKind::Block {
            return scope.kind == ScopeKind::Function
                && scope.owner.is_some_and(|id| {
                    let function = program.decl(id);
                    function.kind == DeclKind::Function && function.scope == Program::FILE
                });
        }
        outer = scope.parent;
    }
    false
}

impl Typer {
    fn mutable_number(&mut self, name: Symbol, scope: ScopeId, at: u32) -> Option<(ScopeId, Number)> {
        let Found::Decl(id) = self.program.find(&[name], false, scope, at, &self.library) else { return None };
        let decl = *self.program.decl(id);
        let ty = self.declared(id);
        let TyKind::Number(number) = self.types.kind(ty.id) else { return None };
        (decl.kind == DeclKind::Variable && !ty.constant && !decl.flags.has(Flags::CONSTEXPR))
            .then_some((decl.scope, number))
    }
}

fn is_base(typer: &mut Typer, class: DeclId, name: Symbol, decl: &Decl) -> bool {
    for base in typer.program.bases_of(class).to_vec() {
        let named = match typer.program.node(base.ty) {
            TypeNode::Named { path, .. } => typer.program.path(path).last().is_none_or(|part| part.name == name),
            _ => true,
        };
        let ty = typer.resolve(base.ty);
        let same = typer.plain_class(ty).is_none_or(|base| typer.program.decl(base).name == name);
        if named || same {
            return true;
        }
    }
    let Decl { scope, inner, .. } = *typer.program.decl(class);
    let own = inner.map(|inner| typer.program.find(&[name], false, inner, decl.at, &typer.library));
    if matches!(own, Some(Found::Decl(id)) if typer.program.decl(id).is_type()) {
        return true;
    }
    match typer.program.find(&[name], false, scope, decl.at, &typer.library) {
        Found::Decl(id) => typer.program.decl(id).is_type(),
        Found::Nothing | Found::Functions(_) => false,
        Found::Library(_) | Found::Unknown => true,
    }
}

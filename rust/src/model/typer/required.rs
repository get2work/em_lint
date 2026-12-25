use super::bases::{Lookup, Origin};
use super::{Typer, Use};
use crate::model::library::LibraryName;
use crate::model::program::{Access, Decl, DeclId, DeclKind, Flags, Found, Init, ScopeKind};
use crate::model::syntax::{Constant, ExprId, ExprKind, List, Literal, Path};
use crate::model::types::{Number, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

/// In `requires` the compiler has rules of its own: `a + b` holds for two `std::unique_ptr`, `a == b` for no `std::vector`.
const CALCULATED: &[&str] = &[
    "std::array",
    "std::optional",
    "std::shared_ptr",
    "std::string",
    "std::unique_ptr",
    "std::wstring",
    "vec2",
    "vec3",
    "vec4",
];
const NOT_CALCULATED: &[&str] = &[
    "color",
    "std::deque",
    "std::list",
    "std::map",
    "std::pair",
    "std::queue",
    "std::set",
    "std::stack",
    "std::string_view",
    "std::tuple",
    "std::unordered_map",
    "std::unordered_set",
    "std::vector",
    "std::weak_ptr",
];
const TEXTS: &[&str] = &["std::string", "std::string_view", "std::wstring"];
const NOT_COMPARED: &[&str] = &[
    "std::deque",
    "std::list",
    "std::map",
    "std::queue",
    "std::set",
    "std::stack",
    "std::tuple",
    "std::unordered_map",
    "std::unordered_set",
    "std::vector",
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Given {
    Whole,
    Text,
    Same,
}

const WITH_ARGUMENT: &[(&str, &[Given])] = &[
    ("append", &[Given::Text]),
    ("at", &[Given::Whole, Given::Text]),
    ("contains", &[Given::Whole, Given::Text]),
    ("count", &[Given::Whole]),
    ("dot", &[Given::Same]),
    ("fill", &[Given::Whole]),
    ("find", &[Given::Whole, Given::Text]),
    ("push", &[Given::Whole]),
    ("push_back", &[Given::Whole, Given::Text]),
    ("push_front", &[Given::Whole]),
    ("reserve", &[Given::Whole]),
    ("resize", &[Given::Whole]),
    ("size", &[Given::Whole]),
    ("starts_with", &[Given::Text]),
    ("substr", &[Given::Whole]),
    ("swap", &[Given::Same]),
    ("value_or", &[Given::Whole]),
];

fn is_calculation(op: Op) -> bool {
    matches!(op, Op::Plus | Op::Minus | Op::Star | Op::Slash | Op::Percent | Op::Amp | Op::Pipe | Op::Caret)
        || matches!(op, Op::ShiftLeft | Op::ShiftRight)
}

fn is_equality(op: Op) -> bool {
    matches!(op, Op::Equal | Op::NotEqual)
}

fn is_comparison(op: Op) -> bool {
    is_equality(op) || matches!(op, Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual)
}

impl Typer {
    pub(super) fn is_valid(&mut self, expr: ExprId) -> Option<bool> {
        let count = self.reports.len();
        let value = self.without_instances(|typer| typer.value(expr, Use::default()));
        let is_refused = self.reports.len() > count;
        self.reports.truncate(count);
        let is_asked = matches!(
            self.program.expr_kind(expr),
            ExprKind::Call { .. } | ExprKind::Member { .. } | ExprKind::Binary { .. } | ExprKind::Index { .. }
        );
        let seen = if is_refused { Some(false) } else { (is_asked && !self.is_open(value.ty)).then_some(true) };
        match self.program.expr_kind(expr) {
            ExprKind::Binary { op, left, right } => self.is_calculated(op, left, right, seen),
            ExprKind::Index { base, args } => self.is_indexed(base, args, seen?),
            ExprKind::Member { base, path, arrow } => self.has_member(base, path, arrow, &[], seen?),
            ExprKind::Call { callee, args } => {
                let args: Vec<ExprId> = self.program.list(args).collect();
                match self.program.expr_kind(callee) {
                    ExprKind::Member { base, path, arrow } => self.has_member(base, path, arrow, &args, seen?),
                    ExprKind::Name { path, .. } => self.is_called(callee, path, &args, seen?),
                    _ => None,
                }
            }
            ExprKind::Unary { op, value, .. } => {
                let ty = self.operand(value)?;
                let is_known = op != Op::Decrement && !(op == Op::Increment && ty.constant);
                seen.filter(|_| is_known && self.is_plain_value(ty))
            }
            ExprKind::Cast { value, .. } => {
                let ty = self.operand(value)?;
                seen.filter(|_| self.is_plain_value(ty))
            }
            ExprKind::Construct { args, .. } if args.is_empty() => {
                seen.filter(|_| self.is_plain_value(value.ty) || self.is_script_class(value.ty))
            }
            _ => None,
        }
    }

    /// What `->` compares: the types of these results are proven.
    pub(super) fn has_proven_type(&mut self, expr: ExprId) -> bool {
        let ty = |typer: &mut Typer, one| typer.operand(one);
        match self.program.expr_kind(expr) {
            ExprKind::Binary { left, right, .. } => [left, right]
                .into_iter()
                .all(|one| ty(self, one).is_some_and(|ty| self.is_plain_value(ty) || self.is_script_class(ty))),
            ExprKind::Index { base, .. } => {
                ty(self, base).is_some_and(|ty| self.is_plain_value(ty) || self.is_script_class(ty))
            }
            ExprKind::Call { callee, .. } => match self.program.expr_kind(callee) {
                ExprKind::Member { base, path, .. } => {
                    let name = self.program.path(path).last().map(|part| self.program.tokens.names.text(part.name));
                    let is_proven = matches!(name, Some("empty" | "size"));
                    is_proven || !ty(self, base).is_some_and(|ty| self.library_name(ty).is_some())
                }
                _ => true,
            },
            _ => true,
        }
    }

    fn operand(&mut self, expr: ExprId) -> Option<QTy> {
        if !matches!(self.program.expr_kind(expr), ExprKind::Name { .. } | ExprKind::Literal(_)) {
            return None;
        }
        let ty = self.silent_value(expr).ty;
        (!self.is_open(ty)).then_some(ty)
    }

    fn is_plain_value(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Number(_) | TyKind::Enum(_) | TyKind::Pointer(_))
    }

    fn library_name(&self, ty: QTy) -> Option<&str> {
        match self.types.kind(ty.id) {
            TyKind::Class(Owner::Library(k), _) => Some(self.library.type_name(k)),
            _ => None,
        }
    }

    fn is_calculated(&mut self, op: Op, left: ExprId, right: ExprId, seen: Option<bool>) -> Option<bool> {
        let (a, b) = (self.operand(left)?, self.operand(right)?);
        if self.is_plain_value(a) && self.is_plain_value(b) {
            let is_same = a.id == b.id;
            let are_fit = match (self.types.kind(a.id), self.types.kind(b.id)) {
                (TyKind::Number(_), TyKind::Number(_)) => true,
                (TyKind::Pointer(_), TyKind::Number(_)) | (TyKind::Number(_), TyKind::Pointer(_)) => !is_comparison(op),
                (TyKind::Number(_), _) | (_, TyKind::Number(_)) => true,
                _ => is_same,
            };
            return seen.filter(|_| are_fit);
        }
        let script = if self.is_script_class(a) { a } else { b };
        if self.is_script_class(script) {
            let is_same = a.id == b.id;
            if !is_same && !(is_calculation(op) && [a, b].iter().any(|&ty| self.number_of(ty).is_some())) {
                return None;
            }
            let twin = if op == Op::NotEqual { Op::Equal } else { op };
            let has_one = self.declares_operator(script, op)? | self.declares_operator(script, twin)?;
            return if is_calculation(op) {
                Some(has_one)
            } else {
                seen.filter(|&seen| is_comparison(op) && seen == has_one)
            };
        }
        let of = self.library_name(a).or(self.library_name(b))?;
        let is_same = a.id == b.id;
        if is_calculation(op) {
            let is_text = of == "std::string" && op == Op::Plus && self.number_of(a).or(self.number_of(b)).is_none();
            return if is_same || self.number_of(a).or(self.number_of(b)).is_some() {
                CALCULATED.contains(&of).then_some(true).or(NOT_CALCULATED.contains(&of).then_some(false))
            } else {
                seen.filter(|&seen| seen && is_text)
            };
        }
        if !is_same || !is_comparison(op) {
            return None;
        }
        if TEXTS.contains(&of) || is_equality(op) && matches!(of, "vec2" | "vec3" | "vec4" | "color") {
            return Some(true);
        }
        (NOT_COMPARED.contains(&of) || !is_equality(op) && of == "std::pair").then_some(false)
    }

    /// Whether the class itself declares this operator; None if anything else could decide.
    fn declares_operator(&mut self, class: QTy, op: Op) -> Option<bool> {
        let TyKind::Class(Owner::Script(id), _) = self.types.kind(class.id) else { return None };
        let decl = self.program.decl(self.definition(id)?);
        let inner = self.program.scope_of(decl.inner?);
        let is_odd = |id: DeclId| {
            let kind = self.program.decl(id).kind;
            matches!(kind, DeclKind::Conversion | DeclKind::Unsure | DeclKind::Operator(Op::Spaceship))
        };
        let is_free = |decl: &Decl| {
            decl.kind == DeclKind::Operator(op) && self.program.scope_of(decl.scope).kind != ScopeKind::Class
        };
        if inner.unsure
            || !self.program.bases_of(id).is_empty()
            || inner.decls().any(is_odd)
            || self.program.decls.iter().any(is_free)
        {
            return None;
        }
        let own: Vec<&Decl> =
            inner.decls().map(|id| self.program.decl(id)).filter(|decl| decl.kind == DeclKind::Operator(op)).collect();
        let is_usual = |decl: &&Decl| {
            decl.access == Access::Public
                && decl.flags.has(Flags::CONST)
                && !decl.flags.has(Flags::DELETED)
                && decl.templates.is_empty()
                && decl.constraint.is_none()
                && !decl.params.is_empty()
        };
        own.iter().all(is_usual).then_some(!own.is_empty())
    }

    fn is_indexed(&mut self, base: ExprId, args: List, seen: bool) -> Option<bool> {
        let arg = self.program.list(args).next().filter(|_| args.len() == 1)?;
        let (ty, at) = (self.operand(base)?, self.operand(arg)?);
        if self.is_plain_value(ty) {
            return self.number_of(at).map(|_| seen);
        }
        if self.is_script_class(ty) {
            return (self.declares_operator(ty, Op::Index)? == seen && self.number_of(at).is_some()).then_some(seen);
        }
        let is_known = self.is_known_library(ty);
        (is_known && self.takes_as_key(ty, arg, at)).then_some(seen)
    }

    fn is_known_library(&self, ty: QTy) -> bool {
        self.library_name(ty).is_some_and(|name| CALCULATED.contains(&name) || NOT_CALCULATED.contains(&name))
    }

    /// The compiler takes no `0` for the `std::string` of a map, although it is a null pointer elsewhere.
    fn takes_as_key(&mut self, ty: QTy, arg: ExprId, given: QTy) -> bool {
        let is_text = matches!(self.program.expr_kind(arg), ExprKind::Literal(Literal::Text { .. }));
        if is_text || self.number_of(given).is_none() {
            return is_text;
        }
        let TyKind::Class(_, args) = self.types.kind(ty.id) else { return false };
        !self.is_zero(arg)
            || self.types.args(args).iter().all(|&own| self.number_of(own).is_some() || self.is_count(own))
    }

    fn is_zero(&self, expr: ExprId) -> bool {
        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Number(_, Some(Constant::Int(0)))))
    }

    fn is_count(&self, ty: QTy) -> bool {
        matches!(self.types.kind(ty.id), TyKind::Constant(_))
    }

    fn has_member(&mut self, base: ExprId, path: Path, arrow: bool, args: &[ExprId], seen: bool) -> Option<bool> {
        let &[part] = self.program.path(path) else { return None };
        let mut ty = self.operand(base)?;
        if arrow {
            if let TyKind::Pointer(of) = self.types.kind(ty.id) {
                ty = of;
            } else if !self.is_plain_value(ty) {
                return None;
            }
        }
        if self.is_plain_value(ty) {
            return (!seen).then_some(false);
        }
        if self.is_script_class(ty) {
            args.iter().map(|&arg| self.operand(arg)).collect::<Option<Vec<_>>>()?;
            return self.is_open_to_all(ty, part.name, args, base, seen);
        }
        if arrow || !self.is_known_library(ty) || part.args.is_some() {
            return None;
        }
        match args {
            [] => {
                let is_missing = matches!(self.lookup(ty, part.name), Lookup::Nothing);
                (seen || is_missing || !ty.constant).then_some(seen)
            }
            &[arg] => self.has_answer(ty, part.name, arg).then_some(seen),
            _ => None,
        }
    }

    fn has_answer(&mut self, class: QTy, name: Symbol, arg: ExprId) -> bool {
        let Some(given) = self.operand(arg) else { return false };
        let kind = match self.program.expr_kind(arg) {
            ExprKind::Literal(Literal::Text { wide: false, .. }) => Given::Text,
            ExprKind::Literal(Literal::Number(Number::Int32, _)) => Given::Whole,
            ExprKind::Name { .. } if given.id == class.id => Given::Same,
            _ => return false,
        };
        if class.constant
            || !self.is_asked_class(class)
            || kind == Given::Whole && !self.takes_as_key(class, arg, given)
        {
            return false;
        }
        let name = self.program.tokens.names.text(name);
        WITH_ARGUMENT.iter().any(|&(own, kinds)| own == name && kinds.contains(&kind))
    }

    /// The answers to a call with an argument change with the elements: only these were asked for.
    fn is_asked_class(&self, class: QTy) -> bool {
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(class.id) else { return false };
        let is_whole = |ty: &QTy| self.number_of(*ty) == Some(Number::Int32);
        let is_text = |ty: &QTy| self.is_of(*ty, "std::string");
        match (self.library.type_name(k), &self.types.args(args)[..]) {
            ("std::string" | "std::string_view" | "std::wstring" | "vec2" | "vec3" | "vec4" | "color", []) => true,
            ("std::vector" | "std::set", [of]) => is_whole(of) || is_text(of),
            ("std::deque" | "std::list" | "std::unordered_set" | "std::stack" | "std::queue", [of]) => is_whole(of),
            ("std::optional" | "std::shared_ptr", [of]) => is_whole(of),
            ("std::array", [of, _]) => is_whole(of),
            ("std::map", [key, value]) => (is_whole(key) || is_text(key)) && is_whole(value),
            ("std::pair", [first, second]) => is_whole(first) && is_whole(second),
            _ => false,
        }
    }

    /// A concept is no friend of any class and stands in none; `requires` in a method reads what is private there.
    fn is_open_to_all(&mut self, class: QTy, name: Symbol, args: &[ExprId], base: ExprId, seen: bool) -> Option<bool> {
        let decls = match self.lookup(class, name) {
            Lookup::Found(found) => match &found.origin {
                Origin::Script(decls) => decls.clone(),
                _ => return None,
            },
            Lookup::Unknown => return None,
            Lookup::Nothing | Lookup::Ambiguous | Lookup::Mixed => return (!seen).then_some(false),
        };
        let is_open = |&id: &DeclId| {
            let decl = self.program.decl(id);
            decl.access == Access::Public && !decl.flags.has(Flags::DELETED)
        };
        if !decls.iter().any(is_open) {
            return (!seen || !self.is_in_class_or_function(base)).then_some(false);
        }
        if !decls.iter().all(is_open) || decls.iter().any(|&id| self.program.decl(id).constraint.is_some()) {
            return None;
        }
        if seen && args.iter().any(|&arg| self.is_zero(arg)) && !self.takes_only_numbers(&decls) {
            return None;
        }
        Some(seen)
    }

    fn is_in_class_or_function(&self, name: ExprId) -> bool {
        let ExprKind::Name { scope, .. } = self.program.expr_kind(name) else { return true };
        let around = std::iter::successors(Some(scope), |&scope| self.program.scope_of(scope).parent);
        around.map(|scope| self.program.scope_of(scope)).any(|scope| {
            let is_function = scope.owner.is_some_and(|owner| self.program.decl(owner).kind != DeclKind::Concept);
            scope.kind == ScopeKind::Class || scope.kind != ScopeKind::Namespace && is_function
        })
    }

    fn takes_only_numbers(&mut self, functions: &[DeclId]) -> bool {
        let params: Vec<DeclId> =
            functions.iter().flat_map(|&id| self.program.list::<DeclId>(self.program.decl(id).params)).collect();
        params.into_iter().all(|param| {
            let ty = self.declared(param);
            let ty = self.types.referred(ty).0;
            self.number_of(ty).is_some()
        })
    }

    fn is_called(&mut self, callee: ExprId, path: Path, args: &[ExprId], seen: bool) -> Option<bool> {
        let given: Vec<QTy> = args.iter().map(|&arg| self.operand(arg)).collect::<Option<_>>()?;
        match self.program.found(callee, &self.library) {
            Found::Functions(list) => {
                let name = self.program.decl(list[0]).name;
                let count = self.program.decls.iter().filter(|decl| decl.name == name).count();
                let is_usual = |&id: &DeclId| {
                    let decl = self.program.decl(id);
                    let has_default = |param| self.program.decl(param).init != Init::None;
                    self.program.scope_of(decl.scope).kind != ScopeKind::Class
                        && !decl.flags.has(Flags::DELETED)
                        && !self.program.list(decl.params).any(has_default)
                };
                let is_plain = count == list.len() && list.iter().all(is_usual);
                let has_zero = args.iter().any(|&arg| self.is_zero(arg));
                (is_plain && (!has_zero || self.takes_only_numbers(&list))).then_some(seen)
            }
            Found::Library(LibraryName::Function(k)) => {
                let is_never_text = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Class(Owner::Script(class), _) if self.gives_nothing(class));
                let has_answer = match (self.library.function_name(k), &given[..]) {
                    ("std::to_string", &[ty]) => self.is_plain_value(ty) || !seen && is_never_text(ty),
                    ("std::max", [a, b]) => a.id == b.id && self.is_plain_value(*a),
                    _ => false,
                };
                has_answer.then_some(seen)
            }
            Found::Decl(id) if self.program.path(path).len() == 1 => {
                let ty = self.declared(id);
                let ty = self.for_instance(ty);
                let ty = self.types.referred(ty).0;
                if self.is_script_class(ty) {
                    return (self.declares_operator(ty, Op::Call)? == seen).then_some(seen);
                }
                (!seen && !self.is_open(ty) && self.number_of(ty).is_some()).then_some(false)
            }
            Found::Nothing => (!seen && !self.is_declared_somewhere(path)).then_some(false),
            _ => None,
        }
    }

    fn is_declared_somewhere(&self, path: Path) -> bool {
        self.program.path(path).last().is_none_or(|part| self.program.decls.iter().any(|decl| decl.name == part.name))
    }
}

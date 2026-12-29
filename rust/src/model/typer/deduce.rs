mod refusal;

use std::cmp::Ordering;
use std::rc::Rc;

use super::{Answer, Call, Place, Shape, Typer, Value};
use crate::model::program::{DeclId, DeclKind, Flags, Init};
use crate::model::syntax::{ExprId, ExprKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Candidate, Number, QTy, SignatureId, TyKind};

/// Own functions of these names count as `int64` while a template parameter is deduced.
const COUNTED: [&str; 3] = ["hour", "second", "sum"];
/// Own functions of these names count with their own result.
const OWN_RESULT: [&str; 32] = [
    "abs",
    "accumulate",
    "advance",
    "any_of",
    "bit_cast",
    "clamp",
    "distance",
    "draw_line",
    "exchange",
    "find",
    "floor",
    "get",
    "hash",
    "key_down",
    "lerp",
    "malloc",
    "max",
    "min",
    "move",
    "pow",
    "print",
    "reverse",
    "sin",
    "size",
    "sleep",
    "sqrt",
    "stoi",
    "strlen",
    "swap",
    "to_lower",
    "today",
    "length",
];

struct Bound {
    first: u16,
    types: Vec<Option<QTy>>,
}

impl Bound {
    fn new(candidate: &Candidate) -> Bound {
        Bound { first: candidate.first, types: vec![None; candidate.templates.into()] }
    }
}

impl Typer {
    pub fn deduce(&mut self, candidate: &Candidate, explicit: &[QTy], args: &[Value]) -> Answer<SignatureId> {
        if candidate.templates == 0 {
            return if explicit.is_empty() { Answer::Yes(candidate.signature) } else { Answer::Unknown };
        }
        match self.deduced_arguments(candidate, explicit, args) {
            Answer::Yes(args) => Answer::Yes(self.types.substitute_signature(candidate.signature, &args)),
            Answer::No => Answer::No,
            Answer::Unknown => Answer::Unknown,
        }
    }

    pub(super) fn deduced_arguments(
        &mut self,
        candidate: &Candidate,
        explicit: &[QTy],
        args: &[Value],
    ) -> Answer<Vec<QTy>> {
        self.bind_arguments(candidate, explicit, args, false)
    }

    pub(super) fn with_type_defaults(&mut self, candidate: &Candidate, args: &[Value]) -> Option<SignatureId> {
        let bound = self.bind_arguments(candidate, &[], args, true).yes()?;
        Some(self.types.substitute_signature(candidate.signature, &bound))
    }

    fn bind_arguments(
        &mut self,
        candidate: &Candidate,
        explicit: &[QTy],
        args: &[Value],
        defaults: bool,
    ) -> Answer<Vec<QTy>> {
        let parameters: Option<Vec<DeclId>> =
            candidate.decl.map(|decl| self.program.list(self.program.decl(decl).templates).collect());
        let is_pack = |typer: &Typer, decl: &DeclId| typer.program.decl(*decl).flags.has(Flags::PACK);
        if parameters.as_ref().is_some_and(|all| all.iter().any(|decl| is_pack(self, decl))) {
            return Answer::Unknown;
        }
        let mut bound = Bound::new(candidate);
        if explicit.len() > bound.types.len() {
            return if parameters.is_some() { Answer::No } else { Answer::Unknown };
        }
        for (place, &written) in bound.types.iter_mut().zip(explicit) {
            *place = Some(written);
        }
        let stated = self.arguments_of(&bound);
        let signature = Rc::clone(self.types.signature(candidate.signature));
        let (mut unknown, mut followers) = (false, Vec::new());
        for (k, (&param, arg)) in signature.params.iter().zip(args).enumerate() {
            let param = self.types.substitute(param, &stated);
            if !self.types.is_generic(param) {
                unknown |= self.types.is_open(param);
                continue;
            }
            if self.follows_another(candidate, k) {
                followers.extend(self.has_own_parameter(candidate, k).then_some((param, arg)));
                continue;
            }
            match self.deduce_from(param, arg, &mut bound) {
                Answer::Yes(()) => {}
                Answer::No if args.iter().any(|arg| arg.expr.is_some_and(|expr| self.calls_a_namesake(expr))) => {
                    let open = |arg: &Value| arg.expr.is_some_and(|expr| self.calls_a_namesake(expr));
                    if args.iter().any(|arg| open(arg) && !self.is_counted(arg)) {
                        return Answer::Unknown;
                    }
                    let counted: Vec<Value> = args.iter().map(|arg| self.counted(arg)).collect();
                    return match self.deduced_arguments(candidate, explicit, &counted) {
                        Answer::No => Answer::No,
                        _ => Answer::Unknown,
                    };
                }
                Answer::No => return Answer::No,
                Answer::Unknown if candidate.decl.is_none() && self.is_free_of(signature.result, param, &bound) => {}
                Answer::Unknown => unknown = true,
            }
        }
        for (param, arg) in followers {
            unknown |= !matches!(self.deduce_from(param, arg, &mut bound), Answer::Yes(()));
        }
        if unknown {
            return Answer::Unknown;
        }
        if defaults {
            let Some(parameters) = parameters else { return Answer::Unknown };
            if parameters.len() != bound.types.len() || bound.types.iter().all(Option::is_some) {
                return Answer::Unknown;
            }
            let mut given = Vec::with_capacity(parameters.len());
            for (&param, inferred) in parameters.iter().zip(bound.types) {
                let ty = if let Some(ty) = inferred {
                    ty
                } else {
                    let decl = self.program.decl(param);
                    if decl.kind != DeclKind::TypeParameter {
                        return Answer::Unknown;
                    }
                    let Some(default) = decl.ty else { return Answer::Unknown };
                    let ty = self.resolve(default);
                    self.types.substitute(ty, &given)
                };
                if self.is_open(ty) {
                    return Answer::Unknown;
                }
                given.push(ty);
            }
            return Answer::Yes(given);
        }
        if let Some(k) = bound.types.iter().position(Option::is_none) {
            let Some(&parameter) = parameters.as_ref().and_then(|all| all.get(k)) else { return Answer::Unknown };
            let decl = self.program.decl(parameter);
            let has_default = decl.ty.is_some() || decl.init != Init::None;
            return if has_default { Answer::Unknown } else { Answer::No };
        }
        Answer::Yes(self.arguments_of(&bound))
    }

    pub(super) fn bind_pack(&mut self, id: DeclId, call: Call) -> Option<Vec<QTy>> {
        let decl = *self.program.decl(id);
        let templates: Vec<DeclId> = self.program.list(decl.templates).collect();
        let params: Vec<DeclId> = self.program.list(decl.params).collect();
        let (&pack, head) = templates.split_last()?;
        let (&param, fixed) = params.split_last()?;
        let is_pack = |id: &DeclId| self.program.decl(*id).flags.has(Flags::PACK);
        if !is_pack(&pack)
            || !is_pack(&param)
            || head.iter().chain(fixed).any(is_pack)
            || templates.iter().any(|&id| self.program.decl(id).kind != DeclKind::TypeParameter)
            || fixed.len() > call.args.len()
            || call.explicit.len() > head.len() + call.args.len() - fixed.len()
            || call.explicit.iter().any(|&ty| self.is_open(ty))
            || call.args.iter().any(|arg| self.is_open(arg.ty))
        {
            return None;
        }
        let mut bound = Bound { first: 0, types: vec![None; head.len()] };
        for (slot, &ty) in bound.types.iter_mut().zip(call.explicit) {
            *slot = Some(ty);
        }
        let stated = self.arguments_of(&bound);
        let mut patterns = Vec::new();
        for (&id, arg) in fixed.iter().zip(call.args) {
            let ty = self.declared(id);
            let ty = self.types.substitute(ty, &stated);
            if self.types.is_generic(ty) {
                self.deduce_from(ty, arg, &mut bound).yes()?;
            }
            patterns.push(ty);
        }
        let mut types: Vec<QTy> = bound.types.into_iter().collect::<Option<_>>()?;
        for (pattern, arg) in patterns.into_iter().zip(call.args) {
            let target = self.types.substitute(pattern, &types);
            self.convert(arg, target, call.how).yes()?;
        }
        let node = *self.program.expanded.get(&self.program.decl(param).ty?)?;
        let index = u16::try_from(head.len()).ok()?;
        let placeholder = self.types.id(TyKind::Parameter(index)).plain();
        let old = self.instances.element.replace((pack, placeholder));
        let pattern = self.resolve(node);
        self.instances.element = old;
        let pattern = self.types.substitute(pattern, &types);
        let mut element = Bound { first: index, types: vec![None] };
        let mut substitutions = types.clone();
        substitutions.push(placeholder);
        for (k, arg) in call.args[fixed.len()..].iter().enumerate() {
            element.types[0] = call.explicit.get(head.len() + k).copied();
            if element.types[0].is_none() {
                self.deduce_from(pattern, arg, &mut element).yes()?;
            }
            let ty = element.types[0]?;
            substitutions[head.len()] = ty;
            let target = self.types.substitute(pattern, &substitutions);
            self.convert(arg, target, call.how).yes()?;
            types.push(ty);
        }
        Some(types)
    }

    fn called_name(&self, expr: ExprId) -> Option<&str> {
        let ExprKind::Call { callee, .. } = self.program.expr_kind(expr) else { return None };
        let ExprKind::Name { path, .. } = self.program.expr_kind(callee) else { return None };
        match self.program.path(path) {
            [name] => Some(self.program.tokens.names.text(name.name)),
            _ => None,
        }
    }

    fn is_counted(&self, arg: &Value) -> bool {
        arg.expr.and_then(|expr| self.called_name(expr)).is_some_and(|name| COUNTED.contains(&name))
    }

    fn counted(&self, arg: &Value) -> Value {
        if self.is_counted(arg) {
            Value { expr: None, ..Value::temporary(QTy::number(Number::Int64), Shape::Call) }
        } else {
            *arg
        }
    }

    /// The compiler takes an own `sum(v)` for `int64` here, because `std::sum` returns that.
    fn calls_a_namesake(&self, expr: ExprId) -> bool {
        match self.program.expr_kind(expr) {
            ExprKind::Call { .. } => self
                .called_name(expr)
                .is_some_and(|name| !OWN_RESULT.contains(&name) && self.library.has_function_somewhere(name)),
            ExprKind::Unary { value, .. } => self.calls_a_namesake(value),
            ExprKind::Binary { left, right, .. } => self.calls_a_namesake(left) || self.calls_a_namesake(right),
            ExprKind::Conditional { yes, no, .. } => self.calls_a_namesake(yes) || self.calls_a_namesake(no),
            _ => false,
        }
    }

    /// `b` in `T f(T a, decltype(a) b)`: the compiler takes `T` from `a` alone and converts `b`.
    fn follows_another(&self, candidate: &Candidate, k: usize) -> bool {
        self.written_type(candidate, k)
            .is_some_and(|ty| self.has_node(ty, &|node| matches!(node, TypeNode::Decltype(_))))
    }

    fn has_own_parameter(&self, candidate: &Candidate, k: usize) -> bool {
        let Some(templates) = candidate.decl.map(|decl| self.program.decl(decl).templates) else { return false };
        let is_own = |node: TypeNode| match node {
            TypeNode::Auto | TypeNode::Value(_) => true,
            TypeNode::Named { path, .. } => {
                let first = self.program.path(path)[0].name;
                self.program.list::<DeclId>(templates).any(|id| self.program.decl(id).name == first)
            }
            _ => false,
        };
        self.written_type(candidate, k).is_some_and(|ty| self.has_node(ty, &is_own))
    }

    fn written_type(&self, candidate: &Candidate, k: usize) -> Option<TypeNodeId> {
        let params = self.program.decl(candidate.decl?).params;
        let param = (k < params.len()).then(|| DeclId(self.program.lists[params.start as usize + k]))?;
        self.program.decl(param).ty
    }

    pub(super) fn has_follower(&self, candidate: &Candidate) -> bool {
        let count = self.types.signature(candidate.signature).params.len();
        candidate.templates > 0 && (0..count).any(|k| self.follows_another(candidate, k))
    }

    fn has_node(&self, ty: TypeNodeId, wanted: &dyn Fn(TypeNode) -> bool) -> bool {
        let node = self.program.node(ty);
        wanted(node)
            || match node {
                TypeNode::Const(inner)
                | TypeNode::Pointer(inner)
                | TypeNode::Reference(inner, _)
                | TypeNode::Array(inner, _) => self.has_node(inner, wanted),
                TypeNode::Named { path, .. } => {
                    let lists = self.program.path(path).iter().filter_map(|part| part.args);
                    lists.flat_map(|args| self.program.list(args)).any(|arg| self.has_node(arg, wanted))
                }
                TypeNode::Function { result, params, .. } => {
                    self.has_node(result, wanted) || self.program.list(params).any(|param| self.has_node(param, wanted))
                }
                _ => false,
            }
    }

    fn is_free_of(&mut self, result: QTy, param: QTy, bound: &Bound) -> bool {
        let TyKind::Parameter(k) = self.types.kind(self.types.referred(param).0.id) else { return false };
        let place = k.checked_sub(bound.first).and_then(|k| bound.types.get(usize::from(k)).copied().flatten());
        let is_array = place.is_some_and(|ty| matches!(self.types.kind(ty.id), TyKind::Array(..)));
        let without = (0..=k).map(|at| if at == k { QTy::VOID } else { self.types.id(TyKind::Parameter(at)).plain() });
        let without: Vec<QTy> = without.collect();
        is_array && !self.types.is_open(result) && self.types.substitute(result, &without) == result
    }

    fn arguments_of(&mut self, bound: &Bound) -> Vec<QTy> {
        let class = (0..bound.first).map(|_| None);
        class
            .chain(bound.types.iter().copied())
            .enumerate()
            .map(|(k, ty)| ty.unwrap_or_else(|| self.types.id(TyKind::Parameter(k as u16)).plain()))
            .collect()
    }

    fn deduce_from(&mut self, param: QTy, arg: &Value, bound: &mut Bound) -> Answer<()> {
        if self.types.is_open(arg.ty)
            || matches!(self.types.kind(arg.ty.id), TyKind::Braces(_) | TyKind::Functions(_) | TyKind::Function(_))
        {
            return Answer::Unknown;
        }
        let (pattern, binding) = self.types.referred(param);
        let own = |k: u16| k >= bound.first;
        let forwards = binding == Some(Binding::Rvalue)
            && !pattern.constant
            && matches!(self.types.kind(pattern.id), TyKind::Parameter(k) if own(k));
        let actual = match binding {
            None => self.decayed_type(arg.ty).without_const(),
            Some(_) if forwards && arg.place == Place::Object => self.types.reference(arg.ty, Binding::Lvalue),
            Some(_) if pattern.constant => arg.ty.without_const(),
            Some(_) => arg.ty,
        };
        let answer = self.unify(pattern.without_const(), actual, bound);
        let keeps_array = matches!(self.types.kind(self.types.referred(actual).0.id), TyKind::Array(..));
        match answer {
            Answer::Yes(()) if keeps_array => Answer::Unknown,
            other => other,
        }
    }

    fn unify(&mut self, pattern: QTy, actual: QTy, bound: &mut Bound) -> Answer<()> {
        if !self.types.is_generic(pattern) {
            return if self.types.is_open(pattern) || self.types.is_open(actual) {
                Answer::Unknown
            } else if pattern == actual {
                Answer::Yes(())
            } else {
                Answer::No
            };
        }
        match (self.types.kind(pattern.id), self.types.kind(actual.id)) {
            (_, TyKind::Unknown) => Answer::Unknown,
            (TyKind::Parameter(k), _) => {
                let Some(place) = k.checked_sub(bound.first).map(usize::from) else { return Answer::Unknown };
                if pattern.constant && !actual.constant {
                    return Answer::No;
                }
                let value = if pattern.constant { actual.without_const() } else { actual };
                match bound.types.get(place).copied() {
                    None => Answer::Unknown,
                    Some(None) => {
                        bound.types[place] = Some(value);
                        Answer::Yes(())
                    }
                    Some(Some(old)) if old == value => Answer::Yes(()),
                    Some(Some(old)) => {
                        let is_array = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Array(..));
                        let doubt = self.types.is_open(old) || self.types.is_open(value);
                        if doubt || (is_array(old) && is_array(value)) {
                            Answer::Unknown
                        } else {
                            Answer::No
                        }
                    }
                }
            }
            (TyKind::Pointer(inner), TyKind::Pointer(own)) => self.unify(inner, own.with_const(inner.constant), bound),
            (TyKind::Reference(inner, a), TyKind::Reference(own, b)) if a == b => self.unify(inner, own, bound),
            (TyKind::Class(a, wanted), TyKind::Class(b, own)) if a == b => {
                let (wanted, own) = (Rc::clone(self.types.args(wanted)), Rc::clone(self.types.args(own)));
                if wanted.len() != own.len() {
                    return Answer::Unknown;
                }
                self.unify_all(&wanted, &own, bound)
            }
            (TyKind::Class(..), TyKind::Class(..)) => match self.bases(actual) {
                Answer::Yes(bases) if bases.is_empty() => Answer::No,
                _ => Answer::Unknown,
            },
            (TyKind::Function(wanted), TyKind::Function(own)) => {
                let (wanted, own) = (Rc::clone(self.types.signature(wanted)), Rc::clone(self.types.signature(own)));
                if wanted.params.len() != own.params.len() || wanted.variadic != own.variadic {
                    return Answer::No;
                }
                match self.unify_all(&wanted.params, &own.params, bound) {
                    Answer::Yes(()) => self.unify(wanted.result, own.result, bound),
                    other => other,
                }
            }
            (TyKind::Class(..), TyKind::Array(..)) => Answer::No,
            (TyKind::Array(..), _) | (_, TyKind::Array(..) | TyKind::Closure(_) | TyKind::Delegate(_)) => {
                Answer::Unknown
            }
            _ => Answer::No,
        }
    }

    fn unify_all(&mut self, wanted: &[QTy], own: &[QTy], bound: &mut Bound) -> Answer<()> {
        let mut unknown = false;
        for (&wanted, &own) in wanted.iter().zip(own) {
            match self.unify(wanted, own, bound) {
                Answer::Yes(()) => {}
                Answer::No => return Answer::No,
                Answer::Unknown => unknown = true,
            }
        }
        if unknown {
            Answer::Unknown
        } else {
            Answer::Yes(())
        }
    }

    pub(super) fn more_specialized(&mut self, left: &Candidate, right: &Candidate, count: usize) -> Option<Ordering> {
        let fits_left = self.accepts(left, right, count)?;
        let fits_right = self.accepts(right, left, count)?;
        match (fits_left, fits_right) {
            (true, false) => Some(Ordering::Greater),
            (false, true) => Some(Ordering::Less),
            (true, true) => self.stricter_references(left, right, count),
            (false, false) => None,
        }
    }

    fn stricter_references(&self, left: &Candidate, right: &Candidate, count: usize) -> Option<Ordering> {
        let (left, right) = (self.types.signature(left.signature), self.types.signature(right.signature));
        let mut found = Ordering::Equal;
        for (&a, &b) in left.params.iter().zip(right.params.iter()).take(count) {
            let ((a, Some(own)), (b, Some(other))) = (self.types.referred(a), self.types.referred(b)) else { continue };
            let order = match (own, other) {
                (Binding::Lvalue, Binding::Rvalue) => Ordering::Less,
                (Binding::Rvalue, Binding::Lvalue) => Ordering::Greater,
                _ => b.constant.cmp(&a.constant),
            };
            if order != Ordering::Equal && found == order.reverse() {
                return None;
            }
            found = found.then(order);
        }
        (found != Ordering::Equal).then_some(found)
    }

    fn accepts(&mut self, general: &Candidate, special: &Candidate, count: usize) -> Option<bool> {
        let (wanted, own) =
            (Rc::clone(self.types.signature(general.signature)), Rc::clone(self.types.signature(special.signature)));
        let mut bound = Bound::new(general);
        for (&wanted, &own) in wanted.params.iter().zip(own.params.iter()).take(count) {
            let (wanted, own) = (self.types.referred(wanted).0, self.types.referred(own).0);
            match self.unify(wanted.without_const(), own.without_const(), &mut bound) {
                Answer::Yes(()) => {}
                Answer::No => return Some(false),
                Answer::Unknown => return None,
            }
        }
        Some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::program::{Decl, DeclKind, Program};
    use crate::model::testing::Bench;
    use crate::model::typer::call::tests::messages_of_instances;
    use crate::model::typer::Shape;
    use crate::model::types::{Named, Owner};
    use crate::model::words::Symbol;

    impl Bench {
        pub(in crate::model::typer) fn template_candidate(&mut self, name: &str, signature: &str) -> Candidate {
            self.class_if_missing("Box");
            self.class_if_missing("S");
            let decl = self.function(name, "void ()");
            let parameters = ["T", "U"].map(|name| {
                let name = self.symbol(name);
                self.typer.program.declare(Decl::new(DeclKind::TypeParameter, name, 0, Program::FILE))
            });
            let count = if signature.contains('U') { 2 } else { 1 };
            let list = self.typer.program.add_list(parameters.into_iter().take(count));
            self.typer.program.decls[decl.0 as usize].templates = list;
            self.typer.grow();
            let Typer { program, library, types, .. } = &mut self.typer;
            let class = |name: &str| {
                let symbol = program.tokens.names.find(name)?;
                let decl = program.scope_of(Program::FILE).named(symbol).next()?;
                Some(Named::Class(Owner::Script(decl)))
            };
            let ty = types.read(signature, &|name| match name {
                "T" => Some(Named::Type(TyKind::Parameter(0))),
                "U" => Some(Named::Type(TyKind::Parameter(1))),
                _ => class(name).or_else(|| library.type_named(name)),
            });
            let TyKind::Function(id) = types.kind(ty.id) else { panic!("no signature: {signature}") };
            Candidate { signature: id, templates: count as u16, ..self.typer.candidates(&[decl], &[]).list[0] }
        }

        fn class_if_missing(&mut self, name: &str) {
            let symbol: Symbol = self.symbol(name);
            if self.typer.program.scope_of(Program::FILE).named(symbol).next().is_none() {
                self.class(name);
            }
        }

        fn deduced_type(&mut self, signature: &str, args: &[Value]) -> String {
            let candidate = self.template_candidate("f", signature);
            match self.typer.deduce(&candidate, &[], args) {
                Answer::Yes(id) => {
                    let ty = self.typer.types.function_type(id);
                    self.typer.spell(ty)
                }
                Answer::No => "no".to_string(),
                Answer::Unknown => "?".to_string(),
            }
        }
    }

    #[test]
    fn deduces_from_the_arguments() {
        let mut bench = Bench::new();
        bench.template_candidate("first", "void (T)");
        let (int, real) = (bench.temporary("int32"), bench.temporary("float64"));
        let (object, fixed) = (bench.object("int32", Shape::Name), bench.object("const int32", Shape::Name));
        let (pointer, boxed) = (bench.temporary("const int32*"), bench.temporary("Box<S*>"));
        for (signature, args, wanted) in [
            ("T (const T&, const T&)", vec![int, real], "no"),
            ("T (const T&, const T&)", vec![int, fixed], "int32 (const int32&, const int32&)"),
            ("T (T&)", vec![fixed], "const int32 (const int32&)"),
            ("void (T&&)", vec![object], "void (int32&)"),
            ("void (T&&)", vec![int], "void (int32&&)"),
            ("void (T*)", vec![pointer], "void (const int32*)"),
            ("void (const T*)", vec![pointer], "void (const int32*)"),
            ("void (T*)", vec![int], "no"),
            ("T (Box<T>)", vec![boxed], "S* (Box<S*>)"),
            ("T (Box<T>)", vec![int], "no"),
            ("void (Box<T*>)", vec![boxed], "void (Box<S*>)"),
            ("U (T)", vec![int], "no"),
        ] {
            assert_eq!(bench.deduced_type(signature, &args), wanted, "{signature}");
        }
        let text = bench.literal(crate::model::syntax::Literal::Text { wide: false, length: 1 });
        assert_eq!(bench.deduced_type("void (T)", &[text]), "void (const char*)");
        let string = bench.object("std::string", Shape::Name);
        assert_eq!(bench.deduced_type("T (const T&, const T&)", &[string, text]), "no");
        let open = bench.temporary("what");
        assert_eq!(bench.deduced_type("T (const T&, const T&)", &[int, open]), "?");
        assert_eq!(bench.deduced_type("T (what*)", &[int]), "?");
    }

    #[test]
    fn functions_named_like_one_of_the_host() {
        let head = "template<typename T> T larger(T a, T b) { return a > b ? a : b; }
            template<typename T> T sum(const std::vector<T>& all) { return all[0]; }
            template<typename T, typename U> U second(T a, U b) { return b; }
            template<typename T> T total_of(const std::vector<T>& all) { return all[0]; }
            namespace tools { template<typename T, typename U> U second(T a, U b) { return b; } }";
        let locals =
            "int64 n = 4; float64 f = 0.5; std::vector<int64> whole = {4}; std::vector<float64> parts = {0.5};";
        let found = |body: &str| messages_of_instances(&format!("{head} void q() {{ {locals} {body} }}"));
        for body in [
            "larger(sum(whole), sum(parts));",
            "larger(n, sum(parts)); larger(sum(parts), n);",
            "larger(n, ::second(n, f)); larger(n, -second(n, f)); larger(n, second(n, f) * n);",
            "larger(n, n > 1 ? second(n, f) : f);",
            "std::max(n, second(n, f)); std::clamp(second(n, f), n, n);",
        ] {
            assert_eq!(found(body), [""; 0], "{body}");
        }
        for body in ["larger(n, f);", "larger(n, total_of(parts));", "larger(n, tools::second(n, f));"] {
            assert_eq!(found(body), ["no overload of `larger` takes arguments of these types"], "{body}");
        }
    }

    #[test]
    fn parameters_that_follow_another() {
        let head = "struct Pt { int64 x = 0; };
            template<typename T> T nudge(T a, decltype(a) b) { return a; } void soft(auto a, decltype(a) b) { }
            template<typename T> void held(const T& a, decltype(a) b, const decltype(a) c) { }
            template<typename T> void at(T a, decltype(a)* b) { }
            template<typename T> void both(T a, T b) { } template<typename T> void both(T a, decltype(a) b) { }
            void near(int64 a, int64 b) { } template<typename T> void near(T a, decltype(a) b) { }
            struct Box { template<typename T> Box(T a, decltype(a) b) { } };
            template<typename T, typename U> U second_of(T key, std::pair<decltype(key), U> entry) { return entry.second; }
            template<typename T, typename U> U found(T key, const std::map<decltype(key), U>& all, U other) { return other; }
            template<typename T, typename U> int64 rows(T key, const std::vector<std::pair<decltype(key), U>>& all) { return 0; }";
        for body in [
            "int64 two = 2; float64 r = nudge(0.5, two); nudge(1, 2.5);",
            "int64 two = 2; soft(0.5, two); held(0.5, two, two);",
            "int64 n = 1; at(n, &n);",
            "int64 two = 2; both(0.5, two); near(0.5, two); Box b(0.5, two);",
            "int64 two = 2; float64 r = nudge<float64>(1, two);",
            "std::pair<int32, std::string> e(1, \"a\"); std::string s = second_of(1, e); s = second_of<int32, std::string>(1, e);",
            "std::map<std::string, int64> m; int64 none = 0; int64 k = found(std::string(\"a\"), m, none); found(std::string(\"a\"), m, 1);",
            "std::vector<std::pair<int64, std::string>> all; int64 k = 1; k = rows(k, all); rows(1, all);",
        ] {
            assert_eq!(messages_of_instances(&format!("{head} void q() {{ {body} }}")), [""; 0], "{body}");
        }
        for (body, message) in [
            ("Pt p; nudge(1, p);", "argument 2 (`b`) of `nudge` is `Pt`, but `int32` is wanted"),
            (
                "std::pair<int32, std::string> e(1, \"a\"); int32 k = second_of(1, e);",
                "cannot convert `std::string` to `int32`",
            ),
            ("int64 n = 1; int32 k = 2; at(n, &k);", "argument 2 (`b`) of `at` is `int32*`, but `int64*` is wanted"),
        ] {
            assert_eq!(messages_of_instances(&format!("{head} void q() {{ {body} }}")), [message], "{body}");
        }
    }

    #[test]
    fn written_arguments_come_first() {
        let mut bench = Bench::new();
        let candidate = bench.template_candidate("f", "U (T, U)");
        let args = [bench.temporary("int32"), bench.temporary("int8")];
        let explicit = [bench.ty("float64")];
        let Answer::Yes(id) = bench.typer.deduce(&candidate, &explicit, &args) else { panic!() };
        let ty = bench.typer.types.function_type(id);
        assert_eq!(bench.typer.spell(ty), "int8 (float64, int8)");
        assert!(bench.typer.deduce(&candidate, &[explicit[0]; 3], &args).is_no());
    }
}

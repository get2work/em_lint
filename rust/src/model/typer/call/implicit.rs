use super::{Call, Init, Member, Several, Shape, Start, Typer, Value};
use crate::model::index::ARGUMENT_DEPENDENT;
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Kind, Parts, Problem};
use crate::model::program::{Access, Decl, DeclId, DeclKind, Extent, Flags, Found, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Literal, TypeNode};
use crate::model::types::{Binding, Number, Overloads, Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

static UNDEDUCED: Kind = Kind {
    rule: "call-type",
    text: "`{name}` cannot deduce the type of argument {number} here; copy it to a variable with a written type first",
    live: &[Live::Always],
    silent: None,
};

impl Typer {
    pub(super) fn implicit_argument(&mut self, callee: ExprId, set: &Overloads, call: Call) -> Option<(u32, Problem)> {
        let first = set.list.first()?;
        let function = match first.library {
            Some(LibraryName::Function(k)) => Some(self.library.function_name(k)),
            None => None,
            _ => return None,
        };
        let skip = match function {
            Some("std::format")
                if call.args.len() > 1 && call.args[0].shape == Shape::Literal && !self.is_open(call.args[0].ty) =>
            {
                1
            }
            Some("std::make_pair") if call.args.len() == 2 => 0,
            Some("std::make_tuple") => 0,
            None if set.complete && set.list.len() == 1 && first.templates == 1 && call.args.len() == 1 => 0,
            _ => return None,
        };
        if call.object.is_some()
            || call.args.is_empty()
            || self.context.live != Live::Always
            || self.context.arguments.is_some()
            || self.context.lambda.is_some()
            || self.context.class.is_some()
            || self.program.extent != Extent::Whole
        {
            return None;
        }
        let caller = self.program.decl(self.context.function?);
        if caller.kind != DeclKind::Function
            || caller.scope != Program::FILE
            || caller.live != Live::Always
            || caller.body.is_none()
            || !caller.templates.is_empty()
            || caller.flags.has(Flags::SPECIALIZED)
            || self.is_unused_default(self.start(callee))
        {
            return None;
        }
        let ExprKind::Name { path, scope } = self.program.expr_kind(callee) else { return None };
        let part = *self.program.path(path).last()?;
        if part.args.is_some() || path.global {
            return None;
        }
        let file = self.program.scope_of(Program::FILE);
        let main = self.program.tokens.names.find("main")?;
        let entry = self.program.decl(file.named(main).next()?);
        if entry.kind != DeclKind::Function
            || entry.body.is_none()
            || !entry.templates.is_empty()
            || self.program.reaches(scope, |id| {
                let here = self.program.scope_of(id);
                here.unsure
                    || here.kind == ScopeKind::Class
                    || first.library.is_some() && here.named(Symbol::STD).next().is_some()
                    || here.opened.iter().any(|&(space, at)| {
                        if at == ARGUMENT_DEPENDENT {
                            return false;
                        }
                        let opened = self.program.scope_of(space);
                        let Some(owner) = opened.owner else { return true };
                        let name = self.program.decl(owner).name;
                        function != Some("std::format")
                            || opened.unsure
                            || opened.decls().next().is_some()
                            || file.named(name).next().is_some()
                            || !matches!(
                                self.library.find(self.program.tokens.names.text(name)),
                                Some(LibraryName::Namespace(_))
                            )
                    })
            })
        {
            return None;
        }
        if let Some(target) = first.library {
            if !matches!(self.program.path(path), [space, _] if space.name == Symbol::STD)
                || self.program.found(callee, &self.library) != Found::Library(target)
                || !set.list.iter().all(|one| one.library == first.library)
            {
                return None;
            }
        } else {
            let [arg] = call.args else { return None };
            let [pattern] = self.types.signature(first.signature).params[..] else { return None };
            let id = first.decl?;
            if self.program.path(path).len() != 1
                || !matches!(self.program.found(callee, &self.library), Found::Functions(ids) if ids == [id])
            {
                return None;
            }
            let param = self.plain_type_parameter(id, part.name)?;
            if let Some(default) = param.ty {
                if self.is_open(arg.ty) {
                    return None;
                }
                let TypeNode::Named { path, .. } = self.program.node(default) else { return None };
                let [part] = self.program.path(path) else { return None };
                if part.args.is_some() || Number::named(self.program.tokens.names.text(part.name)).is_none() {
                    return None;
                }
                return self.fixed_argument(id, pattern, arg);
            }
            let (ty, binding) = self.types.referred(pattern);
            let by_ref = binding == Some(Binding::Lvalue) && ty.constant && arg.shape == Shape::Index;
            if !matches!(self.types.kind(ty.id), TyKind::Parameter(0)) || binding.is_some() && !by_ref {
                return None;
            }
        }
        let mut lost = None;
        for (index, arg) in call.args.iter().enumerate().skip(skip) {
            if lost.is_some() && !self.is_open(arg.ty) {
                continue;
            }
            let expr = arg.expr?;
            let at = if function != Some("std::make_tuple") && self.lost_member(expr).is_some() {
                part.at
            } else if self.is_open(arg.ty) {
                return None;
            } else if self.loses_type(arg) {
                self.start(expr)
            } else if matches!(function, Some("std::make_pair" | "std::make_tuple")) && self.untyped_list(expr)
                || function == Some("std::format") && self.operator_argument(expr, arg.ty)
            {
                part.at
            } else {
                continue;
            };
            lost.get_or_insert((index, at));
        }
        let (index, at) = lost?;
        let parts = Parts { names: [part.name; 2], numbers: [index as i64 + 1, 0], ..Parts::default() };
        Some((at, Problem::Other { kind: &UNDEDUCED, parts }))
    }

    fn plain_type_parameter(&mut self, id: DeclId, name: Symbol) -> Option<&Decl> {
        let function = self.program.decl(id);
        let parameter = self.program.list(function.templates).next()?;
        let param = self.program.decl(parameter);
        if function.templates.len() != 1
            || function.params.len() != 1
            || function.scope != Program::FILE
            || function.name != name
            || function.kind != DeclKind::Function
            || function.body.is_none()
            || function.constraint.is_some()
            || function.flags.has(Flags::VARIADIC)
            || function.flags.has(Flags::SPECIALIZED)
            || self.returns_several(id)
            || self.program.scope_of(Program::FILE).named(name).nth(1).is_some()
            || self.program.may_find_by_argument(name, None)
            || param.kind != DeclKind::TypeParameter
            || param.flags.has(Flags::PACK)
            || param.constraint.is_some()
            || !param.templates.is_empty()
            || param.init != Start::None
            || self.has_library_function(name)
        {
            return None;
        }
        Some(self.program.decl(parameter))
    }

    fn fixed_argument(&mut self, id: DeclId, to: QTy, arg: &Value) -> Option<(u32, Problem)> {
        if to.id != QTy::number(Number::Int32).id || self.is_loosely_typed(arg, true) {
            return None;
        }
        match self.types.kind(arg.ty.id) {
            TyKind::Pointer(inner) if matches!(self.types.kind(inner.id), TyKind::Number(_)) => {}
            TyKind::Null | TyKind::Array(..) if arg.shape == Shape::Literal => {}
            TyKind::Class(Owner::Library(k), _)
                if matches!(self.library.type_name(k), "std::vector" | "std::string" | "std::string_view") => {}
            _ => return None,
        }
        let callee = Callee::Script(id);
        let parameter = self.program.list(self.program.decl(id).params).next()?;
        let param = self.program.decl(parameter).name;
        let problem = Problem::Argument { callee, member: Symbol::NONE, index: 0, param, from: arg.ty, to };
        self.convert(arg, to, Init::Argument).is_no().then_some((self.start(arg.expr?), problem))
    }

    fn untyped_list(&self, expr: ExprId) -> bool {
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return false };
        items.is_empty()
            || items.len() == 1
                && self.program.list::<ExprId>(items).all(|id| {
                    matches!(self.program.expr_kind(id), ExprKind::Literal(Literal::Number(Number::Int32, _)))
                })
    }

    fn auto_source(&self, expr: ExprId) -> Option<ExprId> {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return None };
        let decl = self.program.decl(id);
        let Start::Value(init) = decl.init else { return None };
        let value = self.values[expr.0 as usize]?;
        (decl.kind == DeclKind::Variable
            && decl.live == Live::Always
            && !decl.flags.has(Flags::STATIC)
            && !decl.flags.has(Flags::CONSTEXPR)
            && self.program.scope_of(decl.scope).kind == ScopeKind::Block
            && self.program.node(decl.ty?) == TypeNode::Auto
            && self.values[init.0 as usize]?.ty.id == value.ty.id)
            .then_some(init)
    }

    fn operator_argument(&mut self, expr: ExprId, ty: QTy) -> bool {
        if self.number_of(ty).is_none() {
            return false;
        }
        let source = match self.program.expr_kind(expr) {
            ExprKind::Unary { op: Op::Minus, value, .. } => value,
            _ => match self.auto_source(expr) {
                Some(init) => init,
                None => return false,
            },
        };
        self.values[source.0 as usize].is_some_and(|v| self.number_of(v.ty).is_some()) && self.overloaded_result(source)
    }

    fn overloaded_result(&mut self, expr: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
        let Found::Decl(id) = self.program.found(callee, &self.library) else { return false };
        matches!(self.program.decl(id).kind, DeclKind::Variable | DeclKind::Parameter)
            && self
                .program
                .list::<ExprId>(args)
                .all(|id| self.values[id.0 as usize].is_some_and(|v| !self.is_open(v.ty)))
            && self.doubled_object(expr).is_some()
    }

    fn alias_element(&self, expr: ExprId) -> bool {
        let Found::Decl(id) = self.program.found(expr, &self.library) else { return false };
        if !self.alias_elements.contains(&id) {
            return false;
        }
        let Some(TypeNode::Reference(mut node, Binding::Lvalue)) =
            self.program.decl(id).ty.map(|ty| self.program.node(ty))
        else {
            return false;
        };
        if let TypeNode::Const(inner) = self.program.node(node) {
            node = inner;
        }
        self.program.node(node) == TypeNode::Auto
    }

    fn lost_member(&mut self, expr: ExprId) -> Option<()> {
        let (member, called) = match self.program.expr_kind(expr) {
            ExprKind::Call { callee, args } if args.is_empty() => (callee, true),
            ExprKind::Member { .. } => (expr, false),
            _ => return None,
        };
        let ExprKind::Member { base, path, arrow: false } = self.program.expr_kind(member) else { return None };
        let &[part] = self.program.path(path) else { return None };
        if part.args.is_some() {
            return None;
        }
        let object = self.values[base.0 as usize]?;
        let name = part.name;
        let source = self.auto_source(base).unwrap_or(base);
        if !called && self.is_of(object.ty, "vec2") && self.desktop_position(source) {
            return self.number_of(self.values[expr.0 as usize]?.ty).map(|_| ());
        }
        let result = self.typeless_name(&object, |kind| kind == Several::Other);
        let ty = result.map_or(object.ty, |(_, ty)| ty);
        if self.is_open(ty) || result.is_none() && self.is_open(self.values[expr.0 as usize]?.ty) {
            return None;
        }
        let object = Value::object(ty, Shape::Name);
        let field = self.program.tokens.names.text(name);
        if result.is_some() && !called && self.is_of(ty, "vec2") {
            return matches!(field, "x" | "y").then_some(());
        }
        if called && field == "size" && self.is_of(ty, "std::string") {
            if let ExprKind::Member { base: parent, path, arrow: false } = self.program.expr_kind(base) {
                let &[part] = self.program.path(path) else { return None };
                let owner = self.values[parent.0 as usize]?;
                if self.alias_element(parent)
                    && self.is_of(owner.ty, "std::pair")
                    && self.program.tokens.names.text(part.name) == "first"
                    || self.overloaded_result(parent) && self.public_field(&owner, part.name, false).is_some()
                {
                    return Some(());
                }
            }
            return (result.is_some() || self.property_type(source).is_some_and(|prop| prop.id == ty.id)).then_some(());
        }
        let alias = self.alias_element(base);
        if alias && !called && self.is_of(ty, "std::pair") {
            return (field == "second" && self.number_of(self.values[expr.0 as usize]?.ty).is_some()).then_some(());
        }
        let operator = self.overloaded_result(base);
        let property = !called && self.property_type(source).is_some_and(|prop| prop.id == ty.id);
        if result.is_none() && !operator && !property && !alias {
            return None;
        }
        let TyKind::Class(Owner::Script(class), _) = self.types.kind(ty.id) else { return None };
        if !self.program.bases_of(class).is_empty() || !self.program.decl(class).templates.is_empty() {
            return None;
        }
        let number = match self.member(&object, name, false).yes()? {
            Member::Field { ty, decl: Some(id) } if !called => {
                let field = self.program.decl(id);
                if field.kind != DeclKind::Field || field.access != Access::Public || field.flags.has(Flags::STATIC) {
                    return None;
                }
                if operator && self.is_of(ty, "std::string") {
                    return Some(());
                }
                ty
            }
            Member::Methods(set) if called && set.complete => {
                let [one] = set.list[..] else { return None };
                let method = self.program.decl(one.decl?);
                if method.access != Access::Public
                    || !method.params.is_empty()
                    || method.body.is_none()
                    || !method.templates.is_empty()
                    || !method.flags.has(Flags::CONST)
                    || method.constraint.is_some()
                {
                    return None;
                }
                self.types.signature(one.signature).result
            }
            _ => return None,
        };
        self.number_of(number).map(|_| ())
    }

    fn desktop_position(&self, expr: ExprId) -> bool {
        let ExprKind::Call { callee, args } = self.program.expr_kind(expr) else { return false };
        let Found::Library(LibraryName::Function(k)) = self.program.found(callee, &self.library) else { return false };
        args.is_empty() && self.is_open_name(callee) && self.library.function_name(k) == "get_mouse_pos_desktop"
    }

    fn loses_type(&mut self, arg: &Value) -> bool {
        let Some(mut expr) = arg.expr else { return false };
        if let Some(init) = self.auto_source(expr) {
            if !matches!(self.program.expr_kind(init), ExprKind::Call { .. } | ExprKind::Index { .. }) {
                return false;
            }
            expr = init;
        }
        match self.program.expr_kind(expr) {
            ExprKind::Member { base, path, arrow: false } => {
                let [part] = self.program.path(path) else { return false };
                let Some(object) = self.tuple_object(base) else { return false };
                part.args.is_none()
                    && self.number_of(arg.ty).is_some()
                    && self.public_field(&object, part.name, false).is_some()
            }
            ExprKind::Call { callee, args } => {
                let ExprKind::Member { base, path, arrow } = self.program.expr_kind(callee) else { return false };
                let &[part] = self.program.path(path) else { return false };
                let Some(object) = self.values[base.0 as usize] else { return false };
                if part.args.is_some() || self.is_open(object.ty) {
                    return false;
                }
                if !arrow && args.is_empty() && object.shape == Shape::Name {
                    if self.is_of(object.ty, "std::error_code") {
                        return matches!(self.program.tokens.names.text(part.name), "value" | "message");
                    }
                    return Some(expr) == arg.expr
                        && self.tuple_object(base).is_some()
                        && self.is_of(object.ty, "std::string")
                        && self.program.tokens.names.text(part.name) == "size";
                }
                let Some(field) = self.values[callee.0 as usize] else { return false };
                let TyKind::Pointer(to) = self.types.kind(field.ty.id) else { return false };
                let TyKind::Function(sig) = self.types.kind(to.id) else { return false };
                if self.is_open(to)
                    || args.is_empty()
                    || self.number_of(arg.ty).is_none()
                    || self.types.signature(sig).result.id != arg.ty.id
                    || self.types.signature(sig).params.len() != args.len()
                    || self
                        .program
                        .list::<ExprId>(args)
                        .any(|arg| self.values[arg.0 as usize].is_none_or(|v| self.is_open(v.ty)))
                {
                    return false;
                }
                let Some(field) = self.public_field(&object, part.name, arrow) else { return false };
                let Some(TypeNode::Named { path, scope }) = field.ty.map(|ty| self.program.node(ty)) else {
                    return false;
                };
                matches!(self.program.find_path(path, scope, &self.library), Found::Decl(id)
                    if self.program.decl(id).kind == DeclKind::Alias && self.program.decl(id).templates.is_empty())
            }
            ExprKind::Index { base, args } if args.len() == 1 => {
                let ExprKind::Member { base: object, path, arrow: true } = self.program.expr_kind(base) else {
                    return false;
                };
                let Some(array) = self.values[base.0 as usize] else { return false };
                let Some(object) = self.values[object.0 as usize] else { return false };
                let TyKind::Class(Owner::Library(k), _) = self.types.kind(object.ty.id) else { return false };
                let index = self.program.list::<ExprId>(args).next().and_then(|id| self.values[id.0 as usize]);
                let &[part] = self.program.path(path) else { return false };
                part.args.is_none()
                    && index.and_then(|value| self.number_of(value.ty)).is_some_and(|number| !number.is_float())
                    && matches!(self.types.kind(array.ty.id), TyKind::Array(ty, Some(_)) if ty.id == arg.ty.id)
                    && self.number_of(arg.ty).is_some()
                    && !self.is_open(object.ty)
                    && matches!(
                        self.library.type_name(k),
                        "std::optional"
                            | "std::shared_ptr"
                            | "std::unique_ptr"
                            | "std::vector_iterator"
                            | "std::vector_const_iterator"
                    )
                    && self.public_field(&object, part.name, true).is_some()
            }
            ExprKind::Binary { op: Op::Plus, left, right } => {
                self.tuple_object(left).is_some_and(|v| self.number_of(v.ty) == Some(Number::Int64))
                    && self.number_of(arg.ty).is_some()
                    && matches!(self.program.expr_kind(right), ExprKind::Literal(Literal::Number(Number::Int32, _)))
            }
            _ => false,
        }
    }

    fn tuple_object(&self, base: ExprId) -> Option<Value> {
        let Found::Decl(id) = self.program.found(base, &self.library) else { return None };
        let object = self.values[base.0 as usize]?;
        (self.tuple_parts.contains(&id) && !self.is_open(object.ty)).then_some(object)
    }

    fn public_field(&mut self, object: &Value, name: Symbol, arrow: bool) -> Option<Decl> {
        let Member::Field { ty, decl: Some(id) } = self.member(object, name, arrow).yes()? else { return None };
        let field = self.program.decl(id);
        let class = self.program.decl(self.program.scope_of(field.scope).owner?);
        (field.kind == DeclKind::Field
            && field.access == Access::Public
            && !field.flags.has(Flags::STATIC)
            && class.templates.is_empty()
            && !self.is_open(ty))
        .then_some(*field)
    }
}

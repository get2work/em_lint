use super::{Init, Place, Typer, Value};
use crate::model::library::LibraryName;
use crate::model::problem::{Callee, Problem};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Init as Written, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, Literal, StmtKind, TypeNode, TypeNodeId};
use crate::model::types::{Binding, Number, QTy, TyKind};
use crate::model::words::Symbol;

impl Typer {
    pub(super) fn separate_emplacements(&self, alias: DeclId) -> bool {
        let p = &self.program;
        p.stmts.iter().any(|&(kind, _)| {
            let StmtKind::Local(locals) = kind else { return false };
            let Some(id) = p.list(locals).next() else { return false };
            let local = p.decl(id);
            let block = p.scope_of(local.scope);
            if locals.len() != 1
                || local.kind != DeclKind::Variable
                || local.init != Written::None
                || local.flags != Flags::default()
                || local.live != Live::Always
                || block.kind != ScopeKind::Block
                || block.unsure
                || !block.named(local.name).eq([id])
                || local.ty.and_then(|ty| self.written_record(ty)) != Some(alias)
            {
                return false;
            }
            let Some(owner) = block.parent.and_then(|parent| p.scope_of(parent).owner) else { return false };
            let f = p.decl(owner);
            let Some(StmtKind::Block(stmts)) = f.body.map(|body| p.stmt_kind(body)) else { return false };
            if f.scope != Program::FILE
                || f.kind != DeclKind::Function
                || !f.templates.is_empty()
                || f.live != Live::Always
                || f.flags != Flags::default()
                || f.constraint.is_some()
                || f.arguments.is_some()
            {
                return false;
            }
            let emplaces = |stmt| {
                let StmtKind::Expr(expr) = p.stmt_kind(stmt) else { return None };
                let ExprKind::Call { callee, args } = p.expr_kind(expr) else { return None };
                let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
                let [part] = p.path(path) else { return None };
                let types = part.args?;
                let one = self.written_record(p.list(types).next()?)?;
                let input = self.alternative_value(p.list(args).next()?)?;
                (p.tokens.names.text(part.name) == "emplace"
                    && types.len() == 1
                    && args.len() == 1
                    && input.0 == one
                    && matches!(p.expr_kind(base), ExprKind::Name { scope, .. } if scope == local.scope)
                    && p.found(base, &self.library) == Found::Decl(id))
                .then_some(())
            };
            let count = p.list(stmts).filter_map(emplaces).count();
            count != 0 && self.name_count(local.name) == count + 1
        })
    }

    fn spellings(&self, word: &str) -> usize {
        self.program.tokens.names.find(word).map_or(0, |name| self.name_count(name))
    }

    pub(super) fn written_library_type(&self, ty: TypeNodeId, name: &str) -> bool {
        let p = &self.program;
        let TypeNode::Named { path, scope } = p.node(ty) else { return false };
        !path.global
            && matches!(p.path(path), [std, item] if std.name == Symbol::STD && std.args.is_none() && item.args.is_none())
            && matches!(p.find_path(path, scope, &self.library), Found::Library(LibraryName::Type(k)) if self.library.type_name(k) == name)
    }

    fn narrow_text(&self, expr: ExprId) -> bool {
        matches!(self.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }))
    }

    pub(super) fn text_key(&mut self, value: &Value, key: QTy) -> Option<()> {
        (self.is_of(key, "std::string")
            && self.narrow_text(value.expr?)
            && self.argument_sequence(value, key, Init::Argument).yes()?.is_certain())
        .then_some(())
    }

    pub(super) fn literal_alternatives(&mut self, item: TypeNodeId, element: QTy, args: &[Value]) -> Option<()> {
        let (alias, _) = self.variant_arguments(item)?;
        let TyKind::Class(_, parts) = self.types.kind(element.id) else { return None };
        let [left, right] = self.types.args(parts)[..] else { return None };
        let string = self.is_of(right, "std::string");
        if left != QTy::INT32
            || right.constant
            || !(string || self.number_of(right) == Some(Number::Float64))
            || self.spellings("variant") != 1
            || alias.is_some_and(|id| self.name_count(self.program.decl(id).name) != 2)
            || args.len() != 2
            || args[0].ty != left
            || !self.needs_specialization(element, &args[0])
        {
            return None;
        }
        for arg in args {
            match self.program.expr_kind(arg.expr?) {
                ExprKind::Literal(Literal::Number(_, Some(_))) if arg.ty == left || arg.ty == right => {}
                ExprKind::Literal(Literal::Text { wide: false, .. }) if string => {}
                ExprKind::Construct { ty, args, braces: false }
                    if string
                        && arg.ty == right
                        && args.len() == 1
                        && self.written_library_type(ty, "std::string")
                        && self.narrow_text(self.program.list(args).next()?) => {}
                _ => return None,
            }
        }
        Some(())
    }

    fn other_text_box(&self, name: &str) -> bool {
        let p = &self.program;
        p.stmts.iter().any(|&(kind, _)| {
            let StmtKind::Local(locals) = kind else { return false };
            let Some(id) = p.list(locals).next() else { return false };
            let local = p.decl(id);
            let Written::Value(value) = local.init else { return false };
            locals.len() == 1
                && local.kind == DeclKind::Variable
                && local.flags == Flags::default()
                && p.scope_of(local.scope).kind == ScopeKind::Block
                && self.name_count(local.name) == 1
                && self.narrow_text(value)
                && local.ty.is_some_and(|ty| self.written_library_type(ty, name))
        })
    }

    pub(super) fn boxed_literals(&mut self, item: TypeNodeId, target: QTy, args: &[Value]) -> Option<()> {
        if self.is_of(target, "std::any") && self.written_library_type(item, "std::any") {
            if !(self.spellings("any") == 1 || self.spellings("any") == 2 && self.other_text_box("std::any"))
                || self.spellings("make_any") != 0
                || self.spellings("any_cast") != 0
                || args.first()?.ty != QTy::INT32
            {
                return None;
            }
            for value in args {
                if !self.needs_specialization(target, value)
                    || !matches!(
                        self.program.expr_kind(value.expr?),
                        ExprKind::Literal(Literal::Number(Number::Int32 | Number::Float64, Some(_)))
                    )
                {
                    return None;
                }
            }
            return Some(());
        }
        let written = self.written_container(item, "std::optional")?;
        let TyKind::Class(_, parts) = self.types.kind(target.id) else { return None };
        let [of] = self.types.args(parts)[..] else { return None };
        let uses = self.spellings("optional");
        if !self.is_of(target, "std::optional")
            || !self.is_of(of, "std::string")
            || of.constant
            || written.len() != 1
            || !self.written_library_type(self.program.list(written).next()?, "std::string")
            || self.spellings("make_optional") != 0
            || !self.constructors(target).complete
            || args.is_empty()
            || (uses != 1 || args.len() != 1) && !self.supply_visit()
        {
            return None;
        }
        if uses != 1 {
            let boxes = &self.shared_sources().text_boxes;
            if uses != boxes.len() + usize::from(!boxes.contains(&item)) {
                return None;
            }
        }
        for arg in args {
            self.text_input(arg, target)?;
            if !self.converts_by_template(arg, target) {
                return None;
            }
        }
        Some(())
    }

    fn converted_pairs(&mut self, element: QTy, map: bool, local: &Decl, args: &[Value]) -> Option<()> {
        let TyKind::Class(_, parts) = self.types.kind(element.id) else { return None };
        let [key, value] = self.types.args(parts)[..] else { return None };
        let text = self.is_of(key, "std::string");
        if key.constant
            || value.constant
            || !(text || key == QTy::INT32 || key == QTy::INT64)
            || !matches!(self.number_of(value), Some(Number::Int32 | Number::Int64 | Number::Float64))
            || self.spellings("map") != usize::from(map)
        {
            return None;
        }
        let mut calls = 0;
        let mut object = None;
        for arg in args {
            if arg.ty == element
                || arg.ty != args[0].ty
                || !self.needs_specialization(element, arg)
                || !self.converts_by_template(arg, element)
            {
                return None;
            }
            let TyKind::Class(_, parts) = self.types.kind(arg.ty.id) else { return None };
            let [first, second] = self.types.args(parts)[..] else { return None };
            if second != QTy::INT32
                || !(first == QTy::INT32 && !text
                    || text && self.types.kind(first.id) == TyKind::Pointer(QTy::number(Number::Char).with_const(true)))
            {
                return None;
            }
            let p = &self.program;
            let expr = arg.expr?;
            match p.expr_kind(expr) {
                ExprKind::Call { callee, args: given }
                    if given.len() == 2 && arg.place == Place::Temporary && object.is_none() =>
                {
                    let ExprKind::Name { path, .. } = p.expr_kind(callee) else { return None };
                    let Found::Library(LibraryName::Function(k)) = p.found(callee, &self.library) else { return None };
                    if self.library.function_name(k) != "std::make_pair"
                        || path.global
                        || !matches!(p.path(path), [std, part] if std.name == Symbol::STD && part.args.is_none() && std.args.is_none())
                    {
                        return None;
                    }
                    for (i, id) in p.list(given).enumerate() {
                        if !(i == 0 && text && self.narrow_text(id)
                            || matches!(p.expr_kind(id), ExprKind::Literal(Literal::Number(Number::Int32, Some(_)))))
                        {
                            return None;
                        }
                    }
                    calls += 1;
                }
                ExprKind::Name { .. } if calls == 0 && !text && arg.place == Place::Object => {
                    let Found::Decl(id) = p.found(expr, &self.library) else { return None };
                    let decl = p.decl(id);
                    if object.replace(id).is_some_and(|other| other != id)
                        || decl.kind != DeclKind::Variable
                        || decl.flags != Flags::default()
                        || decl.scope != local.scope
                        || decl.init != Written::None
                        || decl.at >= local.at
                        || decl.live != Live::Always
                        || self.name_count(decl.name) != args.len() + 1
                        || self.written_container(decl.ty?, "std::pair")?.len() != 2
                    {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        (self.spellings("pair") == usize::from(!map) + usize::from(object.is_some())
            && self.spellings("make_pair") == calls)
            .then_some(())
    }

    pub(in crate::model::typer) fn pair_argument(&mut self, callee: ExprId, arg: ExprId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
        let ExprKind::Braces { items, designated: false } = p.expr_kind(arg) else { return None };
        let [part] = p.path(path) else { return None };
        let receiver = self.values[base.0 as usize]?;
        let to = receiver.ty;
        let map = self.is_of(to, "std::map");
        if items.len() != 2
            || part.args.is_some()
            || to.constant
            || self.is_open(to)
            || !(map || self.is_of(to, "std::vector"))
            || p.tokens.names.text(part.name) != if map { "insert" } else { "push_back" }
        {
            return None;
        }
        let ExprKind::Name { scope, .. } = p.expr_kind(base) else { return None };
        let Found::Decl(id) = p.found(base, &self.library) else { return None };
        let local = *p.decl(id);
        let body = p.decl(self.context.function?).body?;
        let StmtKind::Local(locals) = self.direct_statement(body, local.at)? else { return None };
        if local.scope != scope
            || local.kind != DeclKind::Variable
            || local.init != Written::None
            || local.live != Live::Always
            || local.flags != Flags::default()
            || local.at >= part.at
            || self.inactive_locals.contains(&id)
            || locals.len() != 1
            || p.list::<DeclId>(locals).next()? != id
            || !self.checked_caller(scope, part.at)
        {
            return None;
        }
        let written = if map {
            self.written_container(local.ty?, "std::map")?
        } else {
            let params = self.written_container(local.ty?, "std::vector")?;
            self.written_container(p.list(params).next()?, "std::pair")?
        };
        let TyKind::Functions(index) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let methods = self.types.set(index);
        if !methods.complete {
            return None;
        }
        let mut pair: Option<QTy> = None;
        let mut listed = None;
        for one in methods.list.iter() {
            let sig = self.types.signature(one.signature);
            if sig.required > 1 {
                continue;
            }
            let [param] = sig.params[..] else { return None };
            let (ty, binding) = self.types.referred(param);
            if map && one.templates == 2 && self.is_of(ty, "std::pair") && self.is_open(ty) {
                continue;
            }
            if map && self.is_of(ty, "std::initializer_list") {
                let TyKind::Class(_, params) = self.types.kind(ty.id) else { return None };
                let [entry] = self.types.args(params)[..] else { return None };
                if one.templates != 0 || sig.variadic || listed.replace(entry).is_some() {
                    return None;
                }
                continue;
            }
            if one.templates != 0
                || sig.variadic
                || !self.is_of(ty, "std::pair")
                || !matches!((binding, ty.constant), (Some(Binding::Lvalue), true) | (Some(Binding::Rvalue), false))
                || pair.replace(ty.without_const()).is_some_and(|old| old.id != ty.id)
            {
                return None;
            }
        }
        let pair = pair?;
        let TyKind::Class(_, parts) = self.types.kind(pair.id) else { return None };
        let [key, value] = self.types.args(parts)[..] else { return None };
        let TyKind::Class(_, params) = self.types.kind(to.id) else { return None };
        let target = self.types.args(params);
        if map {
            if listed != Some(pair) || !key.constant || target[..] != [key.without_const(), value] {
                return None;
            }
        } else if target[..] != [pair] {
            return None;
        }
        self.pair_rows(pair, written, &local, Init::Braces, &[(self.start(arg), items)])
    }

    pub(in crate::model::typer) fn converted_list(&mut self, to: QTy, local: &Decl) -> Option<(u32, Problem)> {
        let Written::Value(expr) = local.init else { return None };
        let ExprKind::Braces { items, designated: false } = self.program.expr_kind(expr) else { return None };
        let map = self.is_of(to, "std::map");
        if !(map || self.is_of(to, "std::vector")) || to.constant || self.is_open(to) || !(1..=2).contains(&items.len())
        {
            return None;
        }
        let (element, false) = self.list_element(to)? else { return None };
        let pair = self.is_of(element, "std::pair");
        if element.constant
            || !(pair || self.is_of(element, "std::optional") || self.is_of(element, "std::any"))
            || self.name_count(local.name) != 1
            || !self.program.stuck.is_empty()
            || !self.checked_caller(local.scope, local.at)
            || !self.constructors(to).complete
        {
            return None;
        }
        let written = self.written_container(local.ty?, if map { "std::map" } else { "std::vector" })?;
        let item = self.program.list(written).next()?;
        let args: Vec<Value> =
            self.program.list::<ExprId>(items).map(|id| self.values[id.0 as usize]).collect::<Option<_>>()?;
        if pair {
            if !map {
                self.written_container(item, "std::pair")?;
            }
            self.converted_pairs(element, map, local, &args)?;
        } else {
            if self.is_of(element, "std::any") && args.len() != 2 {
                return None;
            }
            self.boxed_literals(item, element, &args)?;
        }
        Some((
            self.start(expr),
            Problem::NoOverload { callee: Callee::Type(to), member: Symbol::NONE, given: items.len() as u16 },
        ))
    }
}

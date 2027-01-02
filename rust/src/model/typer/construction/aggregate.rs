use super::{
    Binding, Callee, Decl, DeclKind, ExprId, ExprKind, Flags, Init, LibraryName, List, Literal, Live, Op, Place,
    Problem, QTy, Symbol, TyKind, TypeNode, TypeNodeId, Typer, Written,
};
use crate::model::types::Owner;

impl Typer {
    pub(in crate::model::typer) fn aggregate_initializer(
        &mut self,
        local: &Decl,
        to: QTy,
        expr: ExprId,
    ) -> Option<(u32, Problem)> {
        let p = &self.program;
        let mut written = local.ty?;
        let (row, items) = match p.expr_kind(expr) {
            ExprKind::Construct { ty, args, braces: true } if p.node(written) == TypeNode::Auto => {
                written = ty;
                (to, args)
            }
            ExprKind::Braces { items, designated: false } if self.is_of(to, "std::vector") => {
                let args = self.written_container(written, "std::vector")?;
                let TyKind::Class(_, types) = self.types.kind(to.id) else { return None };
                if args.len() != 1
                    || items.is_empty()
                    || to.constant
                    || !matches!(self.types.args(types)[..], [item] if self.is_script_class(item))
                    || !self.constructors(to).complete
                {
                    return None;
                }
                let (row, false) = self.list_element(to)? else { return None };
                let written = self.program.list(args).next()?;
                let mut rows = Vec::new();
                for id in self.program.list(items) {
                    let ExprKind::Braces { items, designated: false } = self.program.expr_kind(id) else { return None };
                    rows.push(items);
                }
                return self.aggregate_rows(local, row, written, &rows, false);
            }
            ExprKind::Braces { items, designated } => {
                if local.kind == DeclKind::Variable
                    && !designated
                    && !matches!(p.expr_kind(p.list(items).nth(1)?), ExprKind::Braces { .. })
                {
                    return None;
                }
                (to, items)
            }
            _ => return None,
        };
        self.aggregate_rows(local, row, written, &[items], false)
    }

    pub(in crate::model::typer) fn aggregate_push(&mut self, callee: ExprId, arg: ExprId) -> Option<(u32, Problem)> {
        let p = &self.program;
        let ExprKind::Member { base, path, arrow: false } = p.expr_kind(callee) else { return None };
        let [part] = p.path(path) else { return None };
        let vector = self.values[base.0 as usize]?.ty;
        let TyKind::Class(Owner::Library(k), args) = self.types.kind(vector.id) else { return None };
        let [row] = self.types.args(args)[..] else { return None };
        if vector.constant
            || part.args.is_some()
            || !self.is_of(vector, "std::vector")
            || p.tokens.names.text(part.name) != "push_back"
            || !(self.is_script_class(row) || self.is_of(row, "std::variant") || self.is_of(row, "std::optional"))
        {
            return None;
        }
        let local = *self.direct_owner_local(base)?;
        if local.init != Written::None {
            return None;
        }
        let types = self.written_container(local.ty?, "std::vector")?;
        let written = p.list(types).next()?;
        let TyKind::Functions(index) = self.types.kind(self.values[callee.0 as usize]?.ty.id) else { return None };
        let methods = self.types.set(index);
        if types.len() != 1
            || !methods.complete
            || methods.list.is_empty()
            || !methods.list.iter().all(|one| {
                let sig = self.types.signature(one.signature);
                let [param] = sig.params[..] else { return false };
                let (ty, binding) = self.types.referred(param);
                one.library == Some(LibraryName::Type(k))
                    && one.templates == 0
                    && !sig.variadic
                    && sig.required == 1
                    && ty.without_const() == row
                    && matches!((binding, ty.constant), (Some(Binding::Lvalue), true) | (Some(Binding::Rvalue), false))
            })
        {
            return None;
        }
        let name = part.name;
        if !self.is_script_class(row) {
            if !self.supply_visit() || self.is_open(vector) || row.constant {
                return None;
            }
            let value = self.values[arg.0 as usize]?;
            self.conversion_input(&value, row)?;
            if self.is_of(row, "std::optional") {
                self.boxed_literals(written, row, &[value])?;
            } else if !matches!(
                p.expr_kind(arg),
                ExprKind::Construct { braces: true, .. } | ExprKind::Literal(Literal::Number(..))
            ) || !self.refuses_value(row, &value, Init::Copy)
            {
                return None;
            }
            let issue = Problem::NoOverload { callee: Callee::Library(LibraryName::Type(k)), member: name, given: 1 };
            return Some(self.conversion_issue((self.start(arg), issue), self.start(callee)));
        }
        match p.expr_kind(arg) {
            ExprKind::Construct { ty, args, braces: true }
                if self.values[arg.0 as usize]?.ty == row
                    && self.written_record(ty)? == self.written_record(written)? =>
            {
                self.aggregate_rows(&local, row, written, &[args], true)
            }
            ExprKind::Braces { items, designated: false } => {
                self.aggregate_rows(&local, row, written, &[items], false)?;
                Some((
                    self.start(arg),
                    Problem::NoOverload { callee: Callee::Library(LibraryName::Type(k)), member: name, given: 1 },
                ))
            }
            _ => None,
        }
    }

    fn aggregate_rows(
        &mut self,
        local: &Decl,
        row: QTy,
        written: TypeNodeId,
        rows: &[List],
        explicit: bool,
    ) -> Option<(u32, Problem)> {
        let class = self.concrete_record(row)?;
        let p = &self.program;
        let record = p.decl(class);
        let open = p.tokens.at_offset(record.at) + 1;
        let caller = p.decl(self.context.function?);
        let pushed = local.kind == DeclKind::Variable && local.init == Written::None;
        if local.flags != Flags::default()
            || local.live != Live::Always
            || caller.flags != Flags::default()
            || caller.constraint.is_some()
            || caller.arguments.is_some()
            || self.instances.element.is_some()
            || self.written_record(written)? != class
            || !p.tokens.is(open, Op::OpenBrace)
            || !p.tokens.is(p.tokens.partner(open)? + 1, Op::Semicolon)
            || self.name_count(record.name) != 2 + usize::from(explicit)
            || self.name_count(local.name) != 1 + usize::from(pushed)
            || !self.checked_caller(local.scope, self.start(p.list(*rows.first()?).next()?))
        {
            return None;
        }
        if local.kind == DeclKind::Function
            && (!local.params.is_empty()
                || local.name.is_reserved()
                || matches!(local.name, Symbol::MAIN | Symbol::BEGIN | Symbol::END)
                || p.tokens.name(p.tokens.at_offset(local.at)) != Some(local.name))
        {
            return None;
        }
        let (key, field) = {
            let mut members = p.scope_of(record.inner?).decls();
            let fields = (*p.decl(members.next()?), *p.decl(members.next()?));
            if members.next().is_some() {
                return None;
            }
            fields
        };
        if ![key, field].iter().all(|d| {
            d.kind == DeclKind::Field
                && d.flags == Flags::default()
                && d.init == Written::None
                && d.live == Live::Always
        }) {
            return None;
        }
        let [number, target] = self.aggregate(row).yes()?[..] else { return None };
        let variant = self.is_of(target, "std::variant");
        if self.number_of(number).is_none()
            || number.constant
            || target.constant
            || self.is_open(target)
            || !self.has_no_bases_or_conversions(row)
        {
            return None;
        }
        let mut values = Vec::new();
        let mut nested = None;
        for &items in rows {
            let p = &self.program;
            if items.len() != 2 {
                return None;
            }
            let mut first = p.list(items).next()?;
            let mut second = p.list(items).nth(1)?;
            if let ExprKind::Designated { name, value } = p.expr_kind(first) {
                if key.name != name {
                    return None;
                }
                first = value;
                let ExprKind::Designated { name, value } = p.expr_kind(second) else { return None };
                if field.name != name {
                    return None;
                }
                second = value;
            }
            if let ExprKind::Braces { items, designated: false } = p.expr_kind(second) {
                if !variant || rows.len() != 1 || items.len() != 1 {
                    return None;
                }
                nested = Some(self.start(second));
                second = p.list(items).next()?;
            }
            let value = self.values[second.0 as usize]?;
            if self.values[first.0 as usize]?.ty != number
                || !matches!(p.expr_kind(first), ExprKind::Literal(Literal::Number(_, Some(_))))
                || value.place != Place::Temporary
                || value.ty == target
                || value.expr != Some(second)
                || !self.needs_specialization(target, &value)
            {
                return None;
            }
            values.push(value);
        }
        if variant {
            let alias = self.written_record(field.ty?)?;
            if self.name_count(self.program.decl(alias).name) != 2 {
                return None;
            }
            self.missing_alternative(target, field.ty?, local, &values)?;
        } else {
            if !self.written_owner(field.ty?, target) || !self.constructors(target).complete {
                return None;
            }
            self.missing_owner_instance(&values, std::iter::repeat(target), true)?;
        }
        if let Some(at) = nested {
            return Some((at, Problem::NoOverload { callee: Callee::Type(target), member: Symbol::NONE, given: 1 }));
        }
        let first = values.first()?;
        Some((self.start(first.expr?), Problem::Convert { how: Init::Element, from: first.ty, to: target }))
    }
}

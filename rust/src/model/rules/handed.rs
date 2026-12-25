use super::copies::How;
use super::{kinds, typed, CLASS};
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Init, Live};
use crate::model::syntax::{ExprId, ExprKind};
use crate::model::typer::{Answer, Place, Typer, MAP_OF_POINTERS};
use crate::model::types::{Owner, QTy, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    TAKEN CLASS, "a parameter of type {type} is always copied, even from `std::move`, and its elements cannot be copied; take it by `&&`";
    KEPT CLASS, "`{name}` cannot be captured by value: a lambda copies {type}, which cannot be copied";
}

const OWNERS: &[&str] = &["std::thread", "std::unique_ptr"];
const LISTS: &[&str] = &[
    "std::deque",
    "std::list",
    "std::map",
    "std::optional",
    "std::queue",
    "std::set",
    "std::stack",
    "std::unordered_map",
    "std::vector",
];
const GROUPS: &[&str] = &["std::array", "std::pair", "std::tuple", "std::variant"];
const DEPTH: u32 = 6;

impl Typer {
    fn is_fixed_element(&mut self, ty: QTy, depth: u32) -> bool {
        let TyKind::Class(owner, args) = self.types.kind(ty.id) else { return false };
        match owner {
            Owner::Library(k) => {
                let name = self.library.type_name(k);
                let holds = LISTS.contains(&name) || GROUPS.contains(&name);
                OWNERS.contains(&name)
                    || holds
                        && depth < DEPTH
                        && self.types.args(args).to_vec().into_iter().any(|arg| self.is_fixed_element(arg, depth + 1))
            }
            Owner::Script(_) => matches!(self.no_copy(ty, How::Copy), Answer::Yes(_)),
        }
    }

    /// The compiler writes the copy constructor of such a type even where the object is only moved.
    fn holds_list_of_fixed(&mut self, ty: QTy, depth: u32) -> bool {
        let (owner, args) = match self.types.kind(ty.id) {
            _ if depth > DEPTH => return false,
            TyKind::Class(owner, args) => (owner, args),
            TyKind::Array(element, _) => return self.holds_list_of_fixed(element, depth + 1),
            _ => return false,
        };
        let Owner::Library(k) = owner else { return self.has_list_of_fixed(ty, depth) };
        let (name, args) = (self.library.type_name(k), self.types.args(args).to_vec());
        if LISTS.contains(&name) {
            return args.into_iter().any(|arg| self.is_fixed_element(arg, 0));
        }
        GROUPS.contains(&name) && args.into_iter().any(|arg| self.holds_list_of_fixed(arg, depth + 1))
    }

    fn has_list_of_fixed(&mut self, ty: QTy, depth: u32) -> bool {
        let Some(class) = self.plain_class(ty).filter(|&class| self.is_plain_class(class)) else { return false };
        let Some(bases) = self.plain_bases(class) else { return false };
        let members = self.members_of(class);
        for &member in &members {
            let decl = *self.program.decl(member);
            match decl.kind {
                DeclKind::Unsure | DeclKind::Using => return false,
                DeclKind::Constructor if !decl.templates.is_empty() => return false,
                DeclKind::Constructor | DeclKind::Operator(Op::Assign) => {
                    let first = self.program.list::<DeclId>(decl.params).next();
                    let first = first.map_or(QTy::VOID, |param| self.declared(param));
                    let of = self.types.referred(first).0;
                    if self.is_open(of) || of.id == ty.id {
                        return false;
                    }
                }
                _ => {}
            }
        }
        for base in bases {
            let base = self.type_of_class(base);
            if self.holds_list_of_fixed(base, depth + 1) {
                return true;
            }
        }
        members.into_iter().any(|member| {
            let decl = *self.program.decl(member);
            let is_field = decl.kind == DeclKind::Field && !decl.flags.has(Flags::STATIC);
            let ty = if is_field { self.declared(member) } else { QTy::UNKNOWN };
            is_field && self.holds_list_of_fixed(ty, depth + 1)
        })
    }
}

pub(super) fn check(typer: &mut Typer) {
    for id in typer.all_decls() {
        let decl = *typer.program.decl(id);
        listed(typer, id, &decl);
        let is_function =
            matches!(decl.kind, DeclKind::Function | DeclKind::Constructor | DeclKind::Operator(_) | DeclKind::Lambda);
        let is_built = decl.body.is_some() || decl.flags.has(Flags::PURE);
        if !is_function || !is_built || decl.live != Live::Always || !decl.templates.is_empty() {
            continue;
        }
        for param in typer.program.list::<DeclId>(decl.params).collect::<Vec<_>>() {
            let ty = typer.declared(param);
            if !typer.is_open(ty) && typer.holds_list_of_fixed(ty, 0) {
                let at = typer.program.decl(param).at;
                typer.refuse(at, &TAKEN, typed(ty.without_const(), Symbol::NONE));
            }
        }
    }
}

fn listed(typer: &mut Typer, id: DeclId, decl: &Decl) {
    let is_kept = decl.kind == DeclKind::Field && decl.flags.has(Flags::STATIC) && decl.live == Live::Always;
    let Init::Value(value) = decl.init else { return };
    let ty = if is_kept { typer.declared(id) } else { QTy::UNKNOWN };
    if is_kept && !typer.is_open(ty) && typer.listed_map_of_pointers(ty.without_const(), value) {
        typer.refuse(typer.start(value), &MAP_OF_POINTERS, typed(ty.without_const(), Symbol::NONE));
    }
}

pub(super) fn kept(typer: &mut Typer, capture: ExprId) {
    let ExprKind::Capture { name: Some(name), by_reference: false, value: Some(value) } =
        typer.program.expr_kind(capture)
    else {
        return;
    };
    let source = typer.moved(value);
    let value = typer.quiet(source.unwrap_or(value));
    let ty = typer.types.referred(value.ty).0.without_const();
    // `[p = Pinned()]` makes the object in the lambda.
    let is_copied = (source.is_some() || value.place != Place::Temporary) && typer.is_immovable(ty);
    if !typer.is_open(ty) && (is_copied || typer.holds_list_of_fixed(ty, 0)) {
        typer.refuse(typer.start(capture), &KEPT, typed(ty, name));
    }
}

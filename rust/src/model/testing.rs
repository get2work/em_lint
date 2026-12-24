use super::library::{Library, LibraryName};
use super::program::{Decl, DeclId, DeclKind, Flags, Program, ScopeId, ScopeKind};
use super::syntax::{ExprId, ExprKind, Literal, Span};
use super::tokens::Tokens;
use super::typer::{Shape, Typer, Value};
use super::types::{Named, Owner, QTy, TyKind};
use super::words::Symbol;

pub struct Bench {
    pub typer: Typer,
}

impl Default for Bench {
    fn default() -> Bench {
        Bench::new()
    }
}

impl Bench {
    pub fn new() -> Bench {
        Bench { typer: Typer::new(Program::new(Tokens::read("", "", &[])), Library::load()) }
    }

    pub fn symbol(&mut self, name: &str) -> Symbol {
        self.typer.program.tokens.names.add(name)
    }

    pub fn ty(&mut self, text: &str) -> QTy {
        let Typer { program, library, types, .. } = &mut self.typer;
        types.read(text, &|name| {
            if let Some(LibraryName::Type(_)) = library.find(name) {
                let ty = library.type_named(name)?;
                return Some(ty);
            }
            let symbol = program.tokens.names.find(name)?;
            let decl = program.scope_of(Program::FILE).named(symbol).next()?;
            Some(match program.decl(decl).kind {
                DeclKind::Class => Named::Class(Owner::Script(decl)),
                DeclKind::Enum => Named::Type(TyKind::Enum(Owner::Script(decl))),
                DeclKind::Delegate => Named::Type(TyKind::Delegate(decl)),
                _ => return None,
            })
        })
    }

    pub fn object(&mut self, ty: &str, shape: Shape) -> Value {
        Value::object(self.ty(ty), shape)
    }

    pub fn temporary(&mut self, ty: &str) -> Value {
        Value::temporary(self.ty(ty), Shape::Computed)
    }

    pub fn literal(&mut self, literal: Literal) -> Value {
        let expr = self.expr(ExprKind::Literal(literal));
        self.typer.value(expr, super::typer::Use::default())
    }

    pub fn expr(&mut self, kind: ExprKind) -> ExprId {
        let expr = self.typer.program.expr(kind, Span::default());
        self.typer.grow();
        expr
    }

    pub fn declare(&mut self, kind: DeclKind, name: &str, scope: ScopeId) -> DeclId {
        let name = self.symbol(name);
        let decl = self.typer.program.declare(Decl::new(kind, name, 0, scope));
        self.typer.grow();
        decl
    }

    pub fn class(&mut self, name: &str) -> DeclId {
        let class = self.declare(DeclKind::Class, name, Program::FILE);
        let scope = self.typer.program.scope(ScopeKind::Class, Some(Program::FILE), Some(class));
        self.typer.program.decls[class.0 as usize].inner = Some(scope);
        class
    }

    pub fn field(&mut self, class: DeclId, name: &str, ty: &str) -> DeclId {
        let scope = self.typer.program.decl(class).inner.expect("a class");
        let ty = self.ty(ty);
        let field = self.declare(DeclKind::Field, name, scope);
        self.typer.set_declared(field, ty);
        field
    }

    pub fn method(&mut self, class: DeclId, name: &str, signature: &str, flags: Flags) -> DeclId {
        let scope = self.typer.program.decl(class).inner.expect("a class");
        self.callable(DeclKind::Function, name, scope, signature, flags)
    }

    pub fn function(&mut self, name: &str, signature: &str) -> DeclId {
        self.callable(DeclKind::Function, name, Program::FILE, signature, Flags::default())
    }

    pub fn callable(&mut self, kind: DeclKind, name: &str, scope: ScopeId, signature: &str, flags: Flags) -> DeclId {
        let ty = self.ty(signature);
        let TyKind::Function(id) = self.typer.types.kind(ty.id) else { panic!("no signature: {signature}") };
        let mut new = super::types::Signature::clone(self.typer.types.signature(id));
        new.constant = flags.has(Flags::CONST);
        let id = self.typer.types.signature_id(new);
        let decl = self.declare(kind, name, scope);
        self.typer.program.decls[decl.0 as usize].flags = flags;
        self.typer.set_signature(decl, id);
        decl
    }

    pub fn messages(&self) -> Vec<String> {
        self.typer.reports.iter().map(|report| super::render::message(&self.typer, &report.problem)).collect()
    }
}

#[test]
fn builds_classes_without_a_parser() {
    let mut bench = Bench::new();
    let class = bench.class("S");
    let field = bench.field(class, "items", "std::vector<S*>");
    let get = bench.method(class, "get", "const S& (int64)", Flags::CONST);
    let free = bench.function("free", "void (S&)");
    let ty = bench.typer.declared(field);
    assert_eq!(bench.typer.spell(ty), "std::vector<S*>");
    let set = bench.typer.candidates(&[get], &[]);
    assert!(set.complete && set.list[0].on_object);
    assert!(bench.typer.types.signature(set.list[0].signature).constant);
    assert!(!bench.typer.candidates(&[free], &[]).list[0].on_object);
    let int = bench.literal(Literal::Number(super::types::Number::Int32, None));
    assert_eq!((int.ty, int.shape), (QTy::INT32, Shape::Literal));
}

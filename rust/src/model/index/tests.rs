use crate::base::{literal_ranges, mask_literals};
use crate::model::library::Library;
use crate::model::program::{Decl, DeclId, DeclKind, Flags, Found, Live, Program, ScopeId};
use crate::model::syntax::ExprKind;
use crate::model::tokens::Tokens;
use crate::model::typer::{Answer, Typer, Use, Value};

struct Case {
    text: String,
    typer: Typer,
}

impl Case {
    fn new(text: &str) -> Case {
        let ranges = literal_ranges(text).unwrap();
        let literals: Vec<_> = ranges.iter().map(|&(a, b)| (a as u32, b as u32)).collect();
        let library = Library::load();
        let mut program = Program::new(Tokens::read(&mask_literals(text, &ranges), text, &literals));
        super::declare_file(&mut program, &library);
        crate::model::parse::bodies(&mut program, &library);
        Case { text: text.to_string(), typer: Typer::new(program, library) }
    }

    fn decls(&self, name: &str) -> Vec<DeclId> {
        let program = &self.typer.program;
        let Some(name) = program.tokens.names.find(name) else { return Vec::new() };
        let all = (0..program.decls.len() as u32).map(DeclId);
        all.filter(|&id| program.decl(id).name == name && program.decl(id).kind != DeclKind::Unsure).collect()
    }

    fn decl(&self, name: &str) -> DeclId {
        *self.decls(name).first().unwrap_or_else(|| panic!("no {name}"))
    }

    fn get(&self, name: &str) -> &Decl {
        self.typer.program.decl(self.decl(name))
    }

    fn ty(&mut self, name: &str) -> String {
        let decl = self.decl(name);
        let ty = self.typer.declared(decl);
        self.typer.spell(ty)
    }

    fn body(&self, name: &str) -> (ScopeId, u32) {
        let id = self.decls(name).into_iter().find(|&id| self.typer.program.decl(id).tokens.is_some()).unwrap();
        let decl = self.typer.program.decl(id);
        let start = self.typer.program.tokens.get(decl.tokens.unwrap().0).at;
        (decl.inner.unwrap(), start)
    }

    fn find(&self, path: &str, function: &str) -> String {
        let program = &self.typer.program;
        let (global, plain) = path.strip_prefix("::").map_or((false, path), |rest| (true, rest));
        let names: Vec<_> = plain.split("::").map(|name| program.tokens.names.find(name).expect(name)).collect();
        let (from, at) = self.body(function);
        let line = |id: DeclId| self.text[..program.decl(id).at as usize].matches('\n').count();
        match program.find(&names, global, from, at, &self.typer.library) {
            Found::Decl(id) => format!("{}", line(id)),
            Found::Functions(list) => {
                format!("f{}", list.into_iter().map(|id| line(id).to_string()).collect::<Vec<_>>().join(","))
            }
            Found::Library(_) => "library".to_string(),
            Found::Nothing => "nothing".to_string(),
            Found::Unknown => "unknown".to_string(),
        }
    }

    fn last_value(&mut self, name: &str) -> Value {
        let program = &self.typer.program;
        let wanted = program.tokens.names.find(name);
        let expr = (0..program.exprs.len() as u32).rev().map(crate::model::syntax::ExprId).find(|&id| {
            matches!(program.expr_kind(id), ExprKind::Name { path, .. }
                if program.path(path).last().map(|part| part.name) == wanted)
        });
        self.typer.value(expr.expect(name), Use::default())
    }
}

#[test]
fn a_name_is_looked_up_from_its_place() {
    let case = Case::new(
        "int64 g(int64) { return 1; }\n\
         namespace N {\nint64 f() { return g(5); }\nint64 g(int64) { return 2; }\nint64 h() { return 3; }\n}\n\
         int64 late();\nint64 main() { return 4; }",
    );
    assert_eq!(case.find("g", "f"), "f0");
    assert_eq!(case.find("g", "h"), "f3");
    assert_eq!(case.find("late", "f"), "f6");
    assert_eq!((&*case.find("N::g", "main"), &*case.find("N::late", "main")), ("f3", "nothing"));
    assert_eq!((&*case.find("::g", "h"), &*case.find("N::N", "main")), ("f0", "nothing"));
}

#[test]
fn a_local_below_does_not_hide_the_global() {
    let mut case = Case::new("int64 v = 1;\nvoid f() { v; }\nvoid g() { int64 a = v + 1; bool v = true; }");
    let value = case.last_value("v");
    assert_eq!(case.typer.spell(value.ty), "int64");
}

#[test]
fn opened_namespaces_count_where_they_meet_the_directive() {
    let case = Case::new(
        "namespace b {\nint64 f(int64) { return 1; }\nnamespace a { int64 f(float64) { return 2; } }\n\
         using namespace a;\nint64 g() { return 0; }\n}\n\
         namespace lib { int64 base = 40; }\nint64 base;\nint64 before() { return 1; }\nusing namespace lib;\n\
         int64 after() { return 1; }\nusing namespace std;\nvoid end() { vector<int32> v; }\n\
         inline namespace v1 { int64 one; }\nnamespace { int64 two; }\nvoid all() { one; two; }",
    );
    assert_eq!(case.find("f", "g"), "f1,2");
    assert_eq!((&*case.find("base", "before"), &*case.find("base", "after")), ("7", "unknown"));
    assert_eq!((&*case.find("vector", "after"), &*case.find("vector", "end")), ("nothing", "library"));
    assert_eq!((&*case.find("one", "all"), &*case.find("two", "all")), ("13", "14"));
}

#[test]
fn using_brings_one_name() {
    let case = Case::new(
        "namespace n { int64 pick(int64) { return 1; } enum E { e1, e2 }; enum class M { m1 }; }\n\
         using n::pick;\nusing n::e2;\nusing enum n::M;\nint64 main() { return e2; }\n\
         namespace s = n;\nvoid last() { s::e1; }",
    );
    assert_eq!((&*case.find("pick", "main"), &*case.find("e2", "main"), &*case.find("m1", "main")), ("f0", "0", "0"));
    assert_eq!((&*case.find("e1", "main"), &*case.find("n::e1", "main")), ("nothing", "0"));
    assert_eq!((&*case.find("n::M::m1", "main"), &*case.find("s::e1", "last")), ("0", "0"));
}

#[test]
fn members_come_from_the_class_and_its_bases() {
    let case = Case::new(
        "int64 far;\nstruct A { int64 a; void m(); };\nstruct B : A {\nint64 b;\nvoid f() { a; }\n};\n\
         void A::m() { a; }\nstruct C : what { void c() { far; } };\n\
         struct D : std::exception { void d() { far; } };\nstruct E;\nint64 main() { return 0; }",
    );
    assert_eq!((&*case.find("a", "f"), &*case.find("a", "m"), &*case.find("b", "f")), ("1", "1", "3"));
    assert_eq!(
        (&*case.find("far", "c"), &*case.find("far", "d"), &*case.find("far", "f")),
        ("unknown", "unknown", "0")
    );
    assert_eq!((&*case.find("B::a", "main"), &*case.find("B::far", "main")), ("1", "nothing"));
    assert_eq!(case.find("E::far", "main"), "unknown");
    let case = Case::new("int64 far;\nstruct C { using enum what; void c() { far; } };");
    assert_eq!(case.find("far", "c"), "unknown");
}

#[test]
fn doubt_is_not_nothing() {
    let nowhere = |text: &str| Case::new(text).find("gone", "main");
    assert_eq!(nowhere("int64 main() { return gone; }"), "nothing");
    assert_eq!(nowhere("import tools;\nint64 main() { return gone; }"), "unknown");
    assert_eq!(nowhere("%% gone ?;\nint64 main() { return gone; }"), "unknown");
    assert_eq!(nowhere("using namespace far;\nint64 main() { return gone; }"), "unknown");
}

#[test]
fn classes_keep_their_members() {
    let mut case = Case::new(
        "class S final : public B, private virtual C {\n  int64 hidden = 1, *next;\npublic:\n  explicit S(int64 a) : hidden(a) { }\n\
         ~S();\n  operator bool() const { return true; }\n  bool operator==(const S& o) const;\n  static int32 count;\n\
         virtual void run() = 0;\n  int32 flag : 3;\n  union { int32 u; float32 f; };\n  int32 (*call)(int64);\n};\n\
         int32 S::count = 0;\nbool S::operator==(const S& o) const { return true; }",
    );
    let class = *case.get("S");
    assert_eq!((class.kind, case.typer.program.bases_of(case.decl("S")).len()), (DeclKind::Class, 2));
    assert!(class.flags.has(Flags::FINAL) && class.flags.has(Flags::ANONYMOUS) && !class.flags.has(Flags::INCOMPLETE));
    let kinds: Vec<_> = {
        let program = &case.typer.program;
        program
            .scope_of(class.inner.unwrap())
            .decls()
            .map(|id| (program.decl(id).kind, program.decl(id).access))
            .collect()
    };
    use crate::model::program::Access::{Private, Public};
    assert_eq!(kinds[..3], [(DeclKind::Field, Private), (DeclKind::Field, Private), (DeclKind::Constructor, Public),]);
    assert_eq!(kinds.len(), 12);
    assert!(case.get("run").flags.has(Flags::PURE) && case.get("run").flags.has(Flags::VIRTUAL));
    assert_eq!((case.ty("next"), case.ty("flag"), case.ty("u")), ("int64*".into(), "?".into(), "int32".into()));
    assert_eq!(case.ty("call"), "int32 (*)(int64)");
    let counts = case.decls("count");
    assert_eq!((counts.len(), case.typer.program.decl(counts[1]).scope), (2, class.inner.unwrap()));
}

#[test]
fn a_forward_declaration_is_the_same_class() {
    let mut case = Case::new(
        "struct S;\nS* first;\nstruct S { S* next; };\nenum class K : uint8;\nK k;\nenum class K : uint8 { a };",
    );
    assert_eq!((case.decls("S").len(), case.decls("K").len()), (1, 1));
    let (first, next) = (case.decl("first"), case.decl("next"));
    assert_eq!(case.typer.declared(first), case.typer.declared(next));
    assert!(case.get("K").flags.has(Flags::SCOPED));
}

#[test]
fn written_types() {
    let mut case = Case::new(
        "struct S { };\nenum E { e };\nusing I = int;\ntypedef const S* P;\ntemplate<typename T> using V = std::vector<T>;\n\
         const S a[3];\nI b;\nP c;\nV<S*> d;\nstd::map<std::string, E>& e2 = x;\nstd::unique_ptr<S> f;\n\
         int32 (*g)(S, const I&);\nsize_t h;\nstd::uint8_t i;\nstd::array<int32, 2 + 1> j;\nmissing k;\n\
         auto l = 1.5;\nconst auto& m = b;\nauto* n = &b;\nint64 o[] = {1, 2};\nchar p[] = \"ab\";\nconstexpr int32 q = 1;",
    );
    for (name, wanted) in [
        ("a", "const S[3]"),
        ("b", "int32"),
        ("c", "const S*"),
        ("d", "std::vector<S*>"),
        ("e2", "std::map<std::string, E>&"),
        ("f", "std::unique_ptr<S>"),
        ("g", "int32 (*)(S, const int32&)"),
        ("h", "uint64"),
        ("i", "uint8"),
        ("k", "?"),
        ("l", "float64"),
        ("m", "const int32&"),
        ("o", "int64[2]"),
        ("p", "char[3]"),
        ("q", "const int32"),
    ] {
        assert_eq!(case.ty(name), wanted, "{name}");
    }
}

#[test]
fn class_templates() {
    let mut case = Case::new(
        "template<typename T, typename U = int64> struct S { T a; U b; S* self; void f(T x); };\n\
         template<> struct S<bool> { int32 own; };\nS<int32> x;\nS<int32, int64> y;\nS<int32, bool> z;\nS w;\n\
         template<typename T> struct Q { T q; };\ntemplate<> struct Q<int8> { };\nQ<int8> r;\nQ<int16> s;\n\
         template<typename T> struct R { T v; };\ntemplate<typename T> struct R<T*> { };\nR<int32*> t;\n\
         template<typename T> struct O { struct In { T deep; }; template<typename V> V m(T a, V b); };",
    );
    let [x, y, z] = ["x", "y", "z"].map(|name| case.decl(name)).map(|id| case.typer.declared(id));
    assert!(x == y && x != z || case.typer.is_open(x));
    assert_eq!((case.ty("a"), case.ty("b")), ("T0".into(), "T1".into()));
    assert_eq!((case.ty("self"), case.ty("w")), ("S<T0, T1>*".into(), "?".into()));
    assert_eq!((case.ty("s"), case.ty("t"), case.ty("deep")), ("Q<int16>".into(), "?".into(), "?".into()));
    let special = case.decl("r");
    let ty = case.typer.declared(special);
    assert!(!case.typer.is_open(ty) && case.typer.spell(ty) == "Q");
    let method = case.decl("m");
    let Answer::Yes(id) = case.typer.signature(method) else { panic!() };
    let params = case.typer.types.signature(id).params.clone();
    assert_eq!(params.iter().map(|&ty| case.typer.spell(ty)).collect::<Vec<_>>(), ["T0", "T1"]);
    assert_eq!(case.get("f").live, Live::WhenInstantiated);
}

#[test]
fn signatures() {
    let mut case = Case::new(
        "int32 f(const int32 a, int32 b[3], out int32 c, int32 d = 1, ...);\nint32 g(auto x, const auto& y) { return 1; }\n\
         int64 two(int64 a, int64 b = 2);\nint64 two(int64 a, int64 b) { return a; }\nint64 two(int32 a) { return a; }\n\
         delegate bool D(int64 v);",
    );
    let f = case.decl("f");
    let Answer::Yes(id) = case.typer.signature(f) else { panic!() };
    let signature = case.typer.types.signature(id).clone();
    assert_eq!(
        signature.params.iter().map(|&ty| case.typer.spell(ty)).collect::<Vec<_>>(),
        ["int32", "int32*", "int32&", "int32"]
    );
    assert!(signature.required == 3 && signature.variadic);
    assert_eq!((case.get("g").templates.len(), case.get("g").live), (2, Live::WhenInstantiated));
    let all = case.decls("two");
    assert_eq!(all.len(), 3);
    let set = case.typer.functions(&all);
    let least: Vec<u16> = set.list.iter().map(|one| case.typer.types.signature(one.signature).required).collect();
    assert_eq!((least, set.complete), (vec![1, 1], true));
    assert_eq!(case.get("D").kind, DeclKind::Delegate);
}

#[test]
fn defaults_of_a_definition_outside_of_the_class() {
    let mut case = Case::new(
        "struct S { void m(int32 a, int32 b); void k(int32 a); void k(std::string a); };\n\
         void S::m(int32 a, int32 b = 2) { }\nvoid S::k(std::string a = \"x\") { }",
    );
    let mut required = Vec::new();
    for id in ["m", "k"].iter().flat_map(|name| case.decls(name)).collect::<Vec<_>>() {
        let Answer::Yes(id) = case.typer.signature(id) else { panic!() };
        required.push(case.typer.types.signature(id).required);
    }
    assert_eq!(required, [1, 1, 1, 0, 0]);
}

#[test]
fn decltype_of_a_name_keeps_the_reference() {
    let mut case = Case::new(
        "int64 a = 5;\nint64& r = a;\ndecltype(a) const c = 7;\ndecltype(r) const r2 = a;\ndecltype((a)) d = a;\n\
         const decltype(a + 1) e = 1;",
    );
    assert_eq!((case.ty("c"), case.ty("r2")), ("const int64".into(), "int64&".into()));
    assert_eq!((case.ty("d"), case.ty("e")), ("?".into(), "?".into()));
}

#[test]
fn enumerators_are_numbers_inside_of_their_enum() {
    let mut case = Case::new("enum class E : uint8 { A = 1, B = A };\nenum class F { C, D = C };\nE e = E::A;");
    let (inside, plain) = (case.last_value("A"), case.last_value("C"));
    assert_eq!((case.typer.spell(inside.ty), case.typer.spell(plain.ty)), ("E".into(), "int32".into()));
    let mut case = Case::new("enum class E : uint8 { A = 1, B = A };");
    let inside = case.last_value("A");
    assert_eq!(case.typer.spell(inside.ty), "uint8");
}

#[test]
fn a_function_below_leaves_the_address_open() {
    let mut case = Case::new("void h(std::string s) { }\nvoid f() { &h; }\nvoid h(int32 a) { }");
    let value = case.last_value("h");
    let crate::model::types::TyKind::Functions(set) = case.typer.types.kind(value.ty.id) else { panic!() };
    let set = case.typer.types.set(set);
    assert_eq!((set.list.len(), set.complete), (2, false));
}

#[test]
fn copies_in_lambdas_are_const() {
    let ty = |capture: &str, after: &str| {
        let mut case = Case::new(&format!("void f() {{ int32 v = 1; auto l = [{capture}]() {after} {{ v; }}; }}"));
        let value = case.last_value("v");
        case.typer.spell(value.ty)
    };
    assert_eq!((ty("v", ""), ty("=", "")), ("const int32".into(), "const int32".into()));
    assert_eq!((ty("&v", ""), ty("&", "")), ("int32".into(), "int32".into()));
    assert_eq!((ty("v", "mutable"), ty("v = 2", "")), ("int32".into(), "const int32".into()));
}

#[test]
fn functions_of_the_script_and_the_library_are_one_set() {
    let mut case = Case::new("struct T { };\nvoid println(T a) { }\nvoid f() { println(1); }");
    let value = case.last_value("println");
    let crate::model::types::TyKind::Functions(set) = case.typer.types.kind(value.ty.id) else { panic!() };
    let set = case.typer.types.set(set);
    assert!(set.list.iter().any(|one| one.decl.is_some()) && set.list.iter().any(|one| one.library.is_some()));
}

#[test]
fn enumerators_of_the_library_without_their_enum() {
    let case = Case::new("int64 main() { highest; left; numpad0; w16; return 0; }");
    assert_eq!((&*case.find("highest", "main"), &*case.find("left", "main")), ("library", "unknown"));
    assert_eq!((&*case.find("numpad0", "main"), &*case.find("w16", "main")), ("nothing", "unknown"));
}

#[test]
fn unknown_values_are_reported_once() {
    let messages = |text: &str| {
        let mut case = Case::new(text);
        case.typer.walk();
        case.typer.walk_templates();
        case.typer.reports.iter().map(|one| case.text[one.at as usize..][..4].to_string()).collect::<Vec<_>>()
    };
    assert_eq!(messages("int64 main() { int64 a = gone; a = gone + 1; return a + late; }"), ["gone", "late"]);
    assert_eq!(messages("int64 f() { return down; }\nint64 down = 1;\nimport x;\nint64 g() { return gone; }").len(), 0);
    assert_eq!(messages("template<typename T> T f(T a) { return a + gone + z; }"), ["gone"]);
    assert_eq!(messages("struct S { static int64 own; friend int64 f() { return own; } };").len(), 0);
}

#[test]
fn missing_members_of_enums_and_namespaces() {
    let mut case = Case::new(
        "enum class K { a };\nnamespace n { }\nvoid f() { K::b; n::x; vk::zz; K::a; K::__count; T<int8>::tag; }\n\
         template<class A> struct T { };\ntemplate<> struct T<int8> { static int32 tag; };",
    );
    case.typer.walk();
    let messages: Vec<String> =
        case.typer.reports.iter().map(|one| crate::model::render::message(&case.typer, &one.problem)).collect();
    assert_eq!(messages, ["`K` declares no member `b`", "`n` declares no member `x`", "`vk` declares no member `zz`"]);
}

#[test]
fn a_variable_that_hides_a_parameter_has_no_type() {
    let mut case =
        Case::new("void f(float64 value) { int32 value = 0; value; }\nvoid g(float64 value) { { int32 inner = 1; } }");
    let all = case.decls("value");
    let types: Vec<String> = all
        .iter()
        .map(|&id| {
            let ty = case.typer.declared(id);
            case.typer.spell(ty)
        })
        .collect();
    assert_eq!(types, ["float64", "float64", "?"]);
    assert_eq!(case.ty("inner"), "int32");
}

use super::*;

const BASE: &str = "struct Node { int32 key = 0; virtual ~Node() {} }; struct Leaf : Node {};";
const HOLDER: &str = "struct Holder { std::shared_ptr<Node> item; Holder(std::shared_ptr<Node> p) : item(p) {} };";

#[test]
fn forwarded_owner_constructor() {
    let cli = Cli::new();
    for make in ["make_unique", "make_shared"] {
        let source =
            format!("{BASE}\n{HOLDER}\nvoid build() {{ auto h = std::{make}<Holder>(std::make_shared<Leaf>()); }}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
    }
}

#[test]
fn allocated_owner_constructor() {
    let cli = Cli::new();
    let holder =
        "struct Cell { std::unique_ptr<Node> item; Cell(int32 n, std::unique_ptr<Node> p) : item(std::move(p)) {} };";
    let source =
        format!("{BASE}\n{holder}\nvoid build() {{ Cell* h = new Cell(3, std::make_unique<Leaf>()); delete h; }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
}

#[test]
fn listed_owner_constructor() {
    let cli = Cli::new();
    let list = "std::vector<std::shared_ptr<Node>> items = {std::make_shared<Leaf>(), std::make_shared<Leaf>()};";
    let source = format!("{BASE}\nvoid build() {{ {list} }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 2);
    for mode in MODES {
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
        cli.lint(&[mode, &["--allow", "unrelated"]].concat(), &source, error("call-type"));
    }
}

#[test]
fn owner_constructor_alternatives() {
    let cli = Cli::new();
    let call = "void build() { auto h = std::make_unique<Holder>(std::make_shared<Leaf>()); }";
    let list = "void collect() { std::vector<std::shared_ptr<Node>> items = {std::make_shared<Leaf>()}; }";
    let ordinary = "void other() { std::shared_ptr<Node> x = std::make_shared<Leaf>(); }";
    for use_site in [call, list] {
        let part = format!("{BASE}\n{HOLDER}\n{use_site}");
        for mode in MODES {
            assert!(cli.diagnostics(mode, &part, 0).is_empty());
        }
        cli.accepted(&[
            &format!("{part}\n{ordinary}"),
            &format!("{BASE}\n{HOLDER}\n{ordinary}\n{use_site}"),
            &format!("{BASE}\n{HOLDER}\ntemplate<class U> {use_site}"),
        ]);
    }
    cli.accepted(&[
        &format!("{BASE}\n{HOLDER}\nvoid build() {{ Holder h(std::make_shared<Leaf>()); Holder copy(h); }}"),
        &format!("{BASE}\nstruct Holder {{ Holder(std::shared_ptr<Node> p) {{}} Holder(std::shared_ptr<Leaf> p, int32 n = 0) {{}} }};\n{call}"),
        &format!("{BASE}\nstruct Holder {{ template<class T> Holder(T p) {{}} Holder(std::shared_ptr<Node> p) {{}} }};\n{call}"),
        &format!("{BASE}\n{HOLDER}\nusing Other = Leaf; void other() {{ std::shared_ptr<Node> x = std::make_shared<Other>(); }}\n{call}"),
    ]);
}

#[test]
fn pair_owner_constructor() {
    let cli = Cli::new();
    for init in [" = {4, std::make_shared<Leaf>()}", "(4, std::make_shared<Leaf>())"] {
        let source = format!("{BASE}\nvoid build() {{ std::pair<int32, std::shared_ptr<Node>> item{init}; }}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 2);
        cli.accepted(&[&format!("{source}\nvoid supply() {{ std::shared_ptr<Node> x = std::make_shared<Leaf>(); }}")]);
    }
}

#[test]
fn null_beside_converted_owner() {
    let cli = Cli::new();
    let holder = "struct Row { Row(std::shared_ptr<Node> l, std::shared_ptr<Node> r) {} };";
    let source = format!(
        "{BASE}\n{holder}\nvoid build() {{ auto v = std::make_unique<Row>(std::make_shared<Leaf>(), nullptr); }}"
    );
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
}

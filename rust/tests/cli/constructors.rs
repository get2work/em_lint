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
fn forwarded_owner_after_straight_line_statements() {
    let cli = Cli::new();
    let make = "auto h = std::make_unique<Holder>(std::make_shared<Leaf>());";
    let program = |prefix: &str| format!("{BASE}\n{HOLDER}\nvoid build() {{ {prefix} {make} }}");
    for prefix in [
        ";",
        "static_assert(true);",
        "using Val = int32;",
        "typedef int32 Val; struct S {}; enum E { first };",
        "void marker();",
        "auto [a,b] = std::pair<int32,int32>{1,2};",
        "{ int32 n = 1; { n++; } }",
        "defer { int32 i = 1; }",
    ] {
        let source = program(prefix);
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
    }
    for mode in MODES {
        let only = [mode, &["--rules", "call-type"]].concat();
        for prefix in
            ["{ { return; } } ;", "if (true) return; static_assert(true);", "throw 1; using Val = int32;", "done:"]
        {
            cli.lint(&only, &program(prefix), Expect::default());
        }
        let jump = format!("{BASE}\n{HOLDER}\nvoid build() {{ goto done; {make} done: ; }}");
        cli.lint(&only, &jump, Expect::default());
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

const LABEL: &str = "struct Label { std::string text; Label(const std::string& s) : text(s) {} };";
const SHARE_LABEL: &str = "void build() { auto p = std::make_shared<Label>(\"title\"); }";

#[test]
fn shared_text_literal() {
    let cli = Cli::new();
    for record in [LABEL, "struct Label { Label(const char* s) {} };"] {
        let source = format!("{record}\n{SHARE_LABEL}");
        cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
    }
    for mode in MODES {
        let source = format!("{LABEL}\n{SHARE_LABEL}");
        assert!(cli.diagnostics(mode, &source, 0).is_empty());
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
    }
}

#[test]
fn shared_text_with_sibling() {
    let cli = Cli::new();
    let head = "struct Label : std::enable_shared_from_this<Label> { explicit Label(int32 id, std::string s) {} };";
    let source = format!("{head}\nvoid build() {{ auto p = std::make_shared<Label>(7, \"title\"); }}");
    cli.check_pair(&source, &source.replace("\"title\"", "std::string(\"title\")"), "call-type", 2);
}

#[test]
fn shared_text_beside_direct_construction() {
    let cli = Cli::new();
    let direct = "void direct() { Label item(\"title\"); }";
    let also = "void other(const std::string& s) { auto p = std::make_shared<Label>(s); }";
    let source = format!("{LABEL}\n{direct}\n{SHARE_LABEL}");
    cli.check_pair(&source, &source.replace(direct, also), "call-type", 3);
}

#[test]
fn shared_text_alternatives() {
    let cli = Cli::new();
    let source = format!("{LABEL}\n{SHARE_LABEL}");
    cli.accepted(&[
        &format!("{source}\nvoid other(const std::string& s) {{ auto p = std::make_shared<Label>(s); }}"),
        &format!("{source}\ntemplate<class T> auto other(const std::string& s) {{ return std::make_shared<T>(s); }}"),
        &format!("{LABEL}\ntemplate<class T> {SHARE_LABEL}"),
        &format!("{LABEL}\nvoid build() {{ Label item(\"title\"); auto p = std::make_shared<Label>(item); }}"),
        &format!("{LABEL}\nvoid build(const char* t) {{ auto p = std::make_shared<Label>(t); }}"),
        &format!("struct Label {{ template<class T> Label(T&& t) {{}} }};\n{SHARE_LABEL}"),
        &format!("struct Text {{ Text(const char* t) {{}} }}; struct Label {{ Label(Text t) {{}} }};\n{SHARE_LABEL}"),
    ]);
}

#[test]
fn shared_text_beside_sizeof_deduction() {
    let cli = Cli::new();
    let source = format!(
        "{LABEL}\nvoid main() {{\nint64 n = sizeof(std::max(1.25f, 4.5));\n\
         auto p = std::make_shared<Label>(\"title\");\nmissing();\n}}"
    );
    let supplier = "void other(const std::string& s) { auto p = std::make_shared<Label>(s); }";
    for mode in MODES {
        let only = [mode, &["--rules", "call-type"]].concat();
        let both = cli.diagnostics(&only, &source, 1);
        assert_eq!(both.len(), 2, "{both:?}");
        assert_eq!(both[0]["line"], 3);
        assert_eq!(both[1]["line"], 4);
        let query = cli.lint(&only, &format!("{source}\n{supplier}"), error("call-type"));
        assert_eq!(query["findings"][0]["line"], 3);
        let factory = cli.lint(&only, &source.replace("max(", "max<float64>("), error("call-type"));
        assert_eq!(factory["findings"][0]["line"], 4);
        let other = cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("undeclared"));
        assert_eq!(other["findings"][0]["line"], 5);
    }
}

#[test]
fn isolated_owner_producers() {
    let cli = Cli::new();
    let call = "void build() { auto h = std::make_unique<Holder>(std::make_shared<Leaf>()); }";
    let list = "void collect() { std::vector<std::shared_ptr<Node>> items = {std::make_shared<Leaf>()}; }";
    let unused = "void other() { auto spare = std::make_shared<Leaf>(); }";
    let used = "void other() { auto spare = std::make_shared<Leaf>(); std::shared_ptr<Node> p = spare; }";
    for site in [call, list] {
        let source = format!("{BASE}\n{HOLDER}\n{unused}\n{site}");
        cli.check_pair(&source, &source.replace(unused, used), "call-type", 4);
        let source = format!("{BASE}\n{HOLDER}\n{site}\n{unused}");
        cli.check_pair(&source, &source.replace(unused, used), "call-type", 3);
    }
}

#[test]
fn isolated_owner_template() {
    let cli = Cli::new();
    let other = "template<class T> void other(T n) { std::shared_ptr<Node> p = std::make_shared<Leaf>(); }";
    let call = "void build() { auto h = std::make_unique<Holder>(std::make_shared<Leaf>()); }";
    let source = format!("{BASE}\n{HOLDER}\n{call}\n{other}\nvoid main() {{}}");
    cli.check_pair(&source, &source.replace("main() {}", "main() { other(1); }"), "call-type", 3);
}

#[test]
fn isolated_owner_local() {
    let cli = Cli::new();
    for arg in ["child", "std::move(child)"] {
        let source = format!("{BASE}\n{HOLDER}\nvoid build() {{ auto child = std::make_shared<Leaf>();\nauto h = std::make_unique<Holder>({arg}); }}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 4);
        cli.accepted(&[&source.replace("auto h", "std::shared_ptr<Node> p = child; auto h")]);
    }
}

#[test]
fn competing_text_calls() {
    let cli = Cli::new();
    let warm = "void other(const std::string& s) { auto q = std::make_shared<Label>(s); }";
    for arg in ["s", "std::move(s)", "std::string(\"x\")"] {
        let other = format!("void other(std::string s) {{ auto q = std::make_shared<Label>({arg}); }}");
        let source = format!("{LABEL}\n{SHARE_LABEL}\n{other}");
        cli.check_pair(&source, &source.replace(&other, warm), "call-type", 2);
        let source = format!("{LABEL}\n{other}\n{SHARE_LABEL}");
        cli.check_pair(&source, &source.replace(&other, warm), "call-type", 3);
    }
}

#[test]
fn competing_text_literals() {
    let cli = Cli::new();
    let source = format!("{LABEL}\n{SHARE_LABEL}\nvoid other() {{ auto q = std::make_shared<Label>(\"another\"); }}");
    cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
}

#[test]
fn shared_text_on_derived_class() {
    let cli = Cli::new();
    let base = "struct Entry : std::enable_shared_from_this<Entry> { virtual ~Entry() {} };";
    let source = format!("{base}\n{}\n{SHARE_LABEL}", LABEL.replace("Label {", "Label : Entry {"));
    cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 3);
}

#[test]
fn shared_text_parameter_conversions() {
    let cli = Cli::new();
    for record in ["struct Label { Label(bool flag) {} };", "struct Label { Label(std::string&& s) {} };"] {
        let source = format!("{record}\n{SHARE_LABEL}");
        cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
    }
    let source = "struct Count { Count(std::string s, int64 n) {} };\nvoid build() { auto p = std::make_shared<Count>(\"x\", 1); }";
    cli.check_pair(source, &source.replace("make_shared", "make_unique"), "call-type", 2);
}

#[test]
fn two_owner_sources() {
    let cli = Cli::new();
    let row = "struct Row { Row(std::shared_ptr<Node> a, std::shared_ptr<Node> b) {} };";
    let source = format!("{BASE}\n{row}\nvoid build() {{ auto a = std::make_shared<Leaf>(); auto b = std::make_shared<Leaf>();\nauto p = std::make_unique<Row>(std::move(a), std::move(b)); }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 4);
    cli.accepted(&[&source.replace("auto p", "std::shared_ptr<Node> copy = b; auto p")]);
}

#[test]
fn returned_owner_factory() {
    let cli = Cli::new();
    let row = "struct Row : Node { Row(std::shared_ptr<Node> a, std::shared_ptr<Node> b) {} };";
    let source = format!("{BASE}\n{row}\nstd::shared_ptr<Node> build() {{ return std::make_shared<Row>(std::make_shared<Leaf>(), std::make_shared<Leaf>()); }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
}

#[test]
fn wrapped_owner_allocation() {
    let cli = Cli::new();
    let source = format!(
        "{BASE}\n{HOLDER}\nvoid build() {{ std::unique_ptr<Holder> h(new Holder(std::make_shared<Leaf>())); }}"
    );
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
}

#[test]
fn other_owner_sequences() {
    let cli = Cli::new();
    for container in ["list", "deque"] {
        let source = format!("{BASE}\nvoid build() {{ std::{container}<std::shared_ptr<Node>> items = {{std::make_shared<Leaf>(), std::make_shared<Leaf>()}}; }}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 2);
    }
}

const EVENTS: &str =
    "struct Start { int32 tick; }; struct Stop { int32 tick; }; using Event = std::variant<Start, Stop>;";

#[test]
fn listed_variant_alternatives() {
    let cli = Cli::new();
    for list in [
        "std::vector<Event> events = {Start{3}};",
        "std::vector<Event> events{Start{3}, Stop{4}};",
        "const std::vector<Event> events = {Start{3}, Stop{4}};",
        "std::vector<Event> events = {Start{3}, Event(Stop{4})};",
        "Start a; Stop b; std::vector<Event> events = {a, b};",
        "auto events = std::vector<Event>{Start{3}, Stop{4}};",
    ] {
        let source = format!("{EVENTS}\nvoid build() {{ {list} }}");
        cli.check_pair(&source, &format!("{EVENTS}\nvoid build() {{ std::vector<Event> events; }}"), "call-type", 2);
    }
    let types = "struct Start { int32 tick; }; struct Stop { int32 tick; };";
    let source = format!(
        "{types}\nvoid build() {{ std::vector<std::variant<Start, Stop>> events = {{Start{{3}}, Stop{{4}}}}; }}"
    );
    cli.check_pair(&source, &source.replace(" = {Start{3}, Stop{4}}", ""), "call-type", 2);
    cli.write("main.em", &entry(&source.replace(types, EVENTS)));
    for mode in MODES {
        let report = cli.main_file(&[mode, &["--bundle"]].concat(), error("call-type"));
        assert_eq!(report["findings"][0]["line"], 2);
        assert!(report["findings"][0]["message"].as_str().unwrap().contains("std::vector<std::variant<"));
    }
}

#[test]
fn listed_variant_other_conversion() {
    let cli = Cli::new();
    let list = "void build() { std::vector<Event> events = {Start{3}}; }";
    let other = "void other() { Event item = Stop{4}; }";
    for (source, line) in [(format!("{EVENTS}\n{other}\n{list}"), 3), (format!("{EVENTS}\n{list}\n{other}"), 2)] {
        cli.check_pair(&source, &source.replace("Stop{4}", "Start{4}"), "call-type", line);
    }
}

#[test]
fn listed_variant_controls() {
    let cli = Cli::new();
    let list = "std::vector<Event> events = {Start{3}};";
    let part = format!("{EVENTS}\nvoid build() {{ {list} }}");
    for mode in MODES {
        assert!(cli.diagnostics(mode, &part, 0).is_empty());
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &part, Expect::default());
    }
    cli.accepted(&[
        &format!("{part}\nvoid other() {{ std::vector<Event> v; v.push_back(Start{{3}}); }}"),
        &format!("{part}\nvoid other() {{ std::vector<Event> v; v.emplace_back(Start{{3}}); }}"),
        &format!("{part}\nusing First = Start; void other() {{ Event item = First{{3}}; }}"),
        &format!("{part}\nusing Also = Event; void other() {{ Also item = Start{{3}}; }}"),
        &format!("{part}\nvoid other() {{ std::variant<Start, Stop> item = Start{{3}}; }}"),
        &format!("{EVENTS}\nvoid build() {{ {list} events.push_back(Start{{4}}); }}"),
        &format!("{EVENTS}\nvoid build() {{ auto events = std::vector<Event>{{Start{{3}}}}; events.push_back(Start{{4}}); }}"),
        &format!("{EVENTS}\nusing First = Start; void build() {{ std::vector<Event> events = {{Start{{3}}, Event(First{{4}})}}; }}"),
        &format!("{part}\ntemplate<class T> void other(T t) {{ Event item = t; }} void use() {{ other(Start{{3}}); }}"),
        &format!("{EVENTS}\nvoid build() {{ Event item = Start{{3}}; std::vector<Event> events = {{item, item}}; }}"),
        &format!("{EVENTS}\nvoid build() {{ std::vector<Event> events = {{Event(Start{{3}}), Event(Stop{{4}})}}; }}"),
        &format!("{EVENTS}\nvoid build() {{ std::vector<Event> events = {{Start{{3}}, Event(Start{{4}})}}; }}"),
        &format!("{EVENTS}\ntemplate<class T> void build() {{ {list} }}"),
        &format!("{EVENTS}\nvoid build() {{ if constexpr (false) {{ {list} }} }}"),
        &format!("{EVENTS}\nvoid build() {{ return; {list} }}"),
    ]);
}

#[test]
fn owner_and_variant_beside_function_receiver() {
    let cli = Cli::new();
    let source = format!(
        "{BASE}\n{HOLDER}\n{EVENTS}\nstruct Panel {{ void paint() {{}} }}; Panel panel() {{ return Panel(); }}\n\
         void main() {{\nauto child = std::make_shared<Leaf>();\nauto h = std::make_unique<Holder>(child);\n\
         std::vector<Event> events = {{Start{{3}}}};\npanel.paint();\n}}"
    );
    let supplied = format!("{source}\nvoid other() {{ Event item = Start{{4}}; }}");
    let repaired = supplied.replace("<Leaf>", "<Node>").replace("panel.paint", "panel().paint");
    cli.accepted(&[&repaired]);
    for mode in MODES {
        let only = [mode, &["--rules", "call-type"]].concat();
        for (flags, count) in [(mode, 3), (only.as_slice(), 2)] {
            let found = cli.diagnostics(flags, &source, 1);
            assert_eq!(found.len(), count, "{found:?}");
            for (d, (line, rule)) in found.iter().zip([(7, "call-type"), (8, "call-type"), (9, "member")]) {
                assert_eq!(d["severity"], "error");
                assert_eq!(d["line"], line);
                assert_eq!(d["rule"], rule);
            }
        }
        let owner = cli.lint(&[mode, &["--skip", "member"]].concat(), &supplied, error("call-type"));
        assert_eq!(owner["findings"][0]["line"], 7);
        let receiver = cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("member"));
        assert_eq!(receiver["findings"][0]["line"], 9);
    }
}

#[test]
fn listed_variant_shared_declarator_type() {
    let cli = Cli::new();
    let list = "void build() { std::vector<Event> events = {Start{3}}; }";
    for pair in ["Event a = Start{1}, b = Stop{2};", "Event b = Stop{2}, a = Start{1};"] {
        let supply = format!("void other() {{ {pair} }}");
        cli.accepted(&[
            &format!("{EVENTS}\n{supply}\n{list}"),
            &format!("{EVENTS}\n{list}\n{supply}"),
            &format!("#define PAIR {pair}\n{EVENTS}\nvoid other() {{ PAIR }}\n{list}"),
        ]);
    }
}

#[test]
fn owner_conversion_in_literal_operator() {
    let cli = Cli::new();
    let supplier =
        "template<char... Cs> void operator\"\" _prime() { std::shared_ptr<Node> p = std::make_shared<Leaf>(); }";
    let call = "void build() { auto h = std::make_unique<Holder>(std::make_shared<Leaf>()); }";
    let entry = "void main() { 123_prime; }";
    cli.accepted(&[
        &format!("{BASE}\n{HOLDER}\n{supplier}\n{call}\n{entry}"),
        &format!("{BASE}\n{HOLDER}\n{supplier}\n{entry}\n{call}"),
    ]);
}

#[test]
fn late_construction_after_exit() {
    let cli = Cli::new();
    let owner = format!("{BASE} {HOLDER}");
    for (head, site) in [
        (owner.as_str(), "auto child = std::make_shared<Leaf>(); auto h = std::make_unique<Holder>(child);"),
        (BASE, "std::list<std::shared_ptr<Node>> items = {std::make_shared<Leaf>()};"),
        (EVENTS, "std::vector<Event> events = {Start{1}};"),
        (LABEL, "auto a = std::make_shared<Label>(\"one\"); auto b = std::make_shared<Label>(\"two\");"),
    ] {
        let source = |prefix: &str| format!("{head}\nint64 main() {{ {prefix}\n{site} return 0; }}");
        cli.check_pair(&source("int64 n = 1;"), &source("{ return 1; }"), "call-type", 3);
        cli.accepted(&[
            &source("if constexpr (true) { return 1; }"),
            &source("if (true) return 1; else return 2;"),
            &source("throw 1;"),
            &source("return 1;"),
        ]);
    }
}

#[test]
fn paired_variant_alternatives() {
    let cli = Cli::new();
    let supply = "void other() { Event warm = Start{4}; }";
    for init in [" = {3, Start{4}}", "(3, Start{4})"] {
        let site = format!("void build() {{ std::pair<int32, Event> item{init}; }}");
        let source = format!("{EVENTS}\n{site}");
        cli.check_pair(&source, &format!("{source}\n{supply}"), "call-type", 2);
        let source = format!("{EVENTS}\n{}\n{site}", supply.replace("Start", "Stop"));
        cli.check_pair(&source, &format!("{EVENTS}\n{supply}\n{site}"), "call-type", 3);
        cli.accepted(&[
            &format!("{EVENTS}\nvoid other() {{ Event a = Start{{1}}, b = Stop{{2}}; }}\n{site}"),
            &format!("{EVENTS}\n{}", site.replace("Start{4}", "Event(Start{4})")),
            &format!("{EVENTS}\ntemplate<class U> {site}"),
        ]);
    }
}

#[test]
fn pairs_inside_sequences() {
    let cli = Cli::new();
    for target in ["std::map<int32, Event>", "std::vector<std::pair<int32, Event>>"] {
        let site = format!("void build() {{ {target} items = {{\n{{1, Start{{3}}}}, {{2, Stop{{4}}}}}}; }}");
        let source = format!("{EVENTS}\n{site}");
        cli.check_pair(
            &source,
            &source.replace("Start{3}", "Event(Start{3})").replace("Stop{4}", "Event(Stop{4})"),
            "call-type",
            3,
        );
        for mode in MODES {
            let report = cli.lint(mode, &source, error("call-type"));
            assert!(report["findings"][0]["message"].as_str().unwrap().contains("std::pair<int32, std::variant<"));
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
            cli.lint(&[mode, &["--allow", "unrelated"]].concat(), &source, error("call-type"));
        }
        cli.accepted(&[&source.replace("build() {", "build() { return;")]);
    }
    let site = "void build() { std::map<int32, Event> items = {{1, Start{3}}}; }";
    let source = format!("{EVENTS}\n{site}\nvoid other() {{ Event warm = Stop{{4}}; }}");
    cli.check_pair(&source, &source.replace("Stop{4}", "Start{4}"), "call-type", 2);
}

#[test]
fn paired_owner_in_map() {
    let cli = Cli::new();
    let source = format!("{BASE}\nvoid build() {{ std::map<int32, std::shared_ptr<Node>> items = {{\n{{1, std::make_shared<Leaf>()}}, {{2, std::make_shared<Leaf>()}}}}; }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 3);
    cli.accepted(&[&format!("{source}\nvoid other() {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); }}")]);
}

#[test]
fn variant_sequence_kinds() {
    let cli = Cli::new();
    for kind in ["list", "deque"] {
        let source = format!("{EVENTS}\nvoid build() {{ std::{kind}<Event> events = {{Start{{3}}, Stop{{4}}}}; }}");
        cli.check_pair(&source, &source.replace(" = {Start{3}, Stop{4}}", ""), "call-type", 2);
    }
}

#[test]
fn constructed_owner_sequence() {
    let cli = Cli::new();
    let source = format!(
        "{BASE}\nvoid build() {{ auto items = std::vector<std::shared_ptr<Node>>{{std::make_shared<Leaf>()}}; }}"
    );
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 2);
    cli.accepted(&[
        &source.replace("auto items", "const auto items"),
        &source.replace("auto items", "static auto items"),
        &format!("{source}\nvoid other() {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); }}"),
    ]);
}

#[test]
fn shared_text_library_targets() {
    let cli = Cli::new();
    for make in ["std::string>(\"title\")", "std::pair<int32, std::string>>(2, \"title\")"] {
        let source = format!("void build() {{\nauto item = std::make_shared<{make}; }}");
        cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
    }
    let supply = "void other(const std::string& s) { auto q = std::make_shared<std::string>(s); }";
    let site = "void build() { auto p = std::make_shared<std::string>(\"a\"); }";
    cli.accepted(&[&format!("{site}\n{supply}"), &format!("{supply}\n{site}"), &format!("template<class U> {site}")]);
}

#[test]
fn shared_text_named_arrays() {
    let cli = Cli::new();
    let site = SHARE_LABEL.replace("\"title\"", "title");
    let array = "const char title[] = \"title\";";
    for source in [
        format!("{LABEL}\n{array}\n{site}"),
        format!("{LABEL}\n{}", site.replace("auto p", &format!("static {array}\nauto p"))),
        format!("{LABEL}\n{}", site.replace("auto p", &format!("{array}\nauto p"))),
    ] {
        cli.check_pair(&source, &source.replace("title[]", "*title"), "call-type", 3);
        cli.accepted(&[
            &source.replace("const char title[]", "char title[6]"),
            &format!("{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<Label>(s); }}"),
        ]);
    }
}

#[test]
fn shared_text_ranked_constructor() {
    let cli = Cli::new();
    for record in [
        "struct Label { Label(std::string s, int32 n = 0) {} };",
        "struct Label { Label(const std::string& s) {} Label(const char* s) {} };",
    ] {
        let source = format!("{record}\n{SHARE_LABEL}");
        cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
        cli.accepted(&[&format!(
            "{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<Label>(s); }}"
        )]);
    }
}

#[test]
fn shared_text_eager_arguments() {
    let cli = Cli::new();
    let call = "std::make_shared<Label>(\"x\")";
    for statement in [
        "std::shared_ptr<Label> item; item = make;",
        "take(make);",
        "std::vector<std::shared_ptr<Label>> v; v.push_back(make);",
        "std::vector<std::shared_ptr<Label>> v; v.emplace_back(make);",
        "std::map<std::string, std::shared_ptr<Label>> m; m[\"a\"] = make;",
        "int64 n = make->text.size();",
    ] {
        let source = format!(
            "{LABEL}\nvoid take(std::shared_ptr<Label> p) {{}}\nvoid build() {{ {} }}",
            statement.replace("make", call)
        );
        cli.check_pair(&source, &source.replace("\"x\"", "std::string(\"x\")"), "call-type", 3);
        cli.accepted(&[
            &source.replace("build() {", "build() { return;"),
            &format!("{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<Label>(s); }}"),
        ]);
    }
    for expr in ["false ? make : nullptr", "sizeof(make)", "true || make", "false && make"] {
        let source = format!("{LABEL}\nvoid build() {{ auto v = {}; }}", expr.replace("make", call));
        for mode in MODES {
            cli.lint(&[mode, &["--rules", "call-type"]].concat(), &source, Expect::default());
        }
    }
}

#[test]
fn filled_variant_sequence() {
    let cli = Cli::new();
    let site = "void build() { std::vector<Event> events(4, Start{3}); }";
    let source = format!("{EVENTS}\n{site}");
    cli.check_pair(&source, &source.replace("Start{3}", "Event(Start{3})"), "call-type", 2);
    cli.accepted(&[
        &format!("{source}\nvoid other() {{ Event supplied = Start{{1}}; }}"),
        &format!("{EVENTS}\ntemplate<class T> {site}"),
    ]);
}

#[test]
fn shared_text_const_target() {
    let cli = Cli::new();
    let source = format!("{LABEL}\n{}", SHARE_LABEL.replace("<Label>", "<const Label>"));
    cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
    cli.accepted(&[&format!(
        "{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<const Label>(s); }}"
    )]);
}

#[test]
fn shared_text_base_destination() {
    let cli = Cli::new();
    let derived = "struct Heading : Label { Heading(const std::string& s) : Label(s) {} };";
    let site = "void build() { std::shared_ptr<Label> item = std::make_shared<Heading>(\"a\"); }";
    let source = format!("{LABEL}\n{derived}\n{site}");
    cli.check_pair(&source, &source.replace("\"a\"", "std::string(\"a\")"), "call-type", 3);
    cli.accepted(&[&format!(
        "{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<Heading>(s); }}"
    )]);
}

const LEAVES: &str = "std::vector<std::shared_ptr<Node>> items = {std::make_shared<Leaf>(), std::make_shared<Leaf>()};";

#[test]
fn shared_list_beside_raw_pointer() {
    let cli = Cli::new();
    for other in [
        "void other() { std::shared_ptr<Node> p(new Leaf()); }",
        "void other() { std::shared_ptr<Node> p; p.reset(new Leaf()); }",
        "void other(Leaf* child) { std::shared_ptr<Node> p(child); p.reset(new Leaf()); }",
    ] {
        let source = format!("{BASE}\n{other}\nvoid build() {{ {LEAVES} }}");
        cli.check_pair(&source, &source.replace("make_shared<Leaf>", "make_shared<Node>"), "call-type", 3);
    }
}

#[test]
fn shared_list_beside_weak_owner() {
    let cli = Cli::new();
    let list = format!("void build() {{ {LEAVES} }}");
    let weak = "void other() { auto child = std::make_shared<Leaf>(); std::weak_ptr<Node> watch = child; }";
    for (source, line) in [(format!("{BASE}\n{weak}\n{list}"), 3), (format!("{BASE}\n{list}\n{weak}"), 2)] {
        cli.check_pair(&source, &source.replace("weak_ptr", "shared_ptr"), "call-type", line);
        cli.accepted(&[
            &source.replace("= child;", "= child; std::shared_ptr<Node> copy = std::move(child);"),
            &source.replace("= child;", "= child; std::vector<std::shared_ptr<Node>> v; v.emplace_back(child);"),
            &format!("{source}\nvoid direct() {{ std::shared_ptr<Node> item = std::make_shared<Leaf>(); }}"),
            &format!("#define SUPPLY std::shared_ptr<Node> item = std::make_shared<Leaf>();\n{source}\nvoid direct() {{ SUPPLY }}"),
            &format!("{source}\nusing Child = Leaf; void direct() {{ std::shared_ptr<Node> item = std::make_shared<Child>(); }}"),
            &format!("{source}\ntemplate<class T> void direct(T a) {{ std::shared_ptr<Node> item = std::make_shared<Leaf>(); }} void use() {{ direct(1); }}"),
            &format!("{source}\ntemplate<char... Cs> void operator\"\" _prime() {{ std::shared_ptr<Node> item = std::make_shared<Leaf>(); }} void main() {{ 1_prime; }}"),
        ]);
    }
}

#[test]
fn shared_list_beside_explicit_owner_cast() {
    let cli = Cli::new();
    let cast = "std::static_pointer_cast<Node>(std::make_shared<Leaf>())";
    let source = format!("{BASE}\nvoid build() {{ {LEAVES} }}\nvoid other() {{ std::shared_ptr<Node> p = {cast}; }}");
    cli.check_pair(&source, &source.replace(cast, "std::make_shared<Leaf>()"), "call-type", 2);
}

#[test]
fn shared_list_beside_another_direct_constructor() {
    let cli = Cli::new();
    for other in [
        "std::pair<int32, std::shared_ptr<Node>> p(1, std::make_shared<Leaf>());",
        "std::vector<std::shared_ptr<Node>> v(2, std::make_shared<Leaf>());",
    ] {
        let source = format!("{BASE}\nvoid build() {{ {LEAVES} }}\nvoid other() {{ {other} }}");
        let supply = "std::pair<int32, std::shared_ptr<Node>> p = std::make_pair(1, std::make_shared<Leaf>());";
        cli.check_pair(&source, &source.replace(other, supply), "call-type", 2);
    }
}

#[test]
fn shared_list_in_vector_expressions() {
    let cli = Cli::new();
    let vector = "std::vector<std::shared_ptr<Node>>";
    let args = "{std::make_shared<Leaf>(), std::make_shared<Bud>()}";
    let head = format!("{BASE} struct Bud : Node {{}}; void take(const {vector}& v) {{}}");
    for site in [
        format!("void build() {{ auto items = {vector}{args}; }}"),
        format!("{vector} build() {{ return {args}; }}"),
        format!("void build() {{ take({args}); }}"),
        format!("void build() {{ {vector} items; items = {args}; }}"),
        format!("void build() {{ for (const auto& item : {vector}{args}) {{ int32 k = item->key; }} }}"),
    ] {
        let source = format!("{head}\n{site}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>").replace("<Bud>", "<Node>"), "call-type", 2);
        cli.accepted(&[&format!("{source}\nvoid prime() {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); std::shared_ptr<Node> q = std::make_shared<Bud>(); }}")]);
        for mode in MODES {
            assert!(cli.diagnostics(mode, &source, 0).is_empty());
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
        }
    }
}

#[test]
fn shared_list_in_ordinary_members() {
    let cli = Cli::new();
    let head = format!("{BASE} struct Bud : Node {{}};");
    let calls = "{std::make_shared<Leaf>(), std::make_shared<Bud>()}";
    let vector = "std::vector<std::shared_ptr<Node>>";
    for member in
        [format!("void build() {{ {vector} items = {calls}; }}"), format!("{vector} items; Tree() : items{calls} {{}}")]
    {
        let source = format!("{head}\nstruct Tree {{ {member} }};");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>").replace("<Bud>", "<Node>"), "call-type", 2);
        cli.accepted(&[
            &format!("{source}\nvoid prime() {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); std::shared_ptr<Node> q = std::make_shared<Bud>(); }}"),
            &format!("{head}\ntemplate<class T> struct Tree {{ {member} }};"),
        ]);
        for mode in MODES {
            assert!(cli.diagnostics(mode, &source, 0).is_empty());
        }
    }
}

#[test]
fn late_construction_beside_library_deduction() {
    let cli = Cli::new();
    let owner = "auto items = std::vector<std::shared_ptr<Node>>{std::make_shared<Leaf>()};";
    let weak = "void watch() { auto child = std::make_shared<Leaf>(); std::weak_ptr<Node> seen = child; }";
    let text = "const char title[] = \"title\"; auto item = std::make_shared<Label>(title);";
    for (extra, site, target) in [(weak, owner, "std::vector"), ("", text, "std::make_shared")] {
        let source = format!(
            "{BASE}\n{EVENTS}\n{LABEL}\n{extra}\ndelegate std::string Describe(int64 id);\n\
             void run(text_editor_t field, Describe describe, std::vector<std::string>& words) {{\n\
             {site}\nstd::map<int32, Event> events = {{{{1, Start{{2}}}}}};\nget(&field);\ncopy(words);\n\
             auto pos = std::find(words.begin(), words.end(), describe(7));\n}}\nvoid main() {{}}"
        );
        let repaired = source
            .replace(weak, "")
            .replace("<Leaf>", "<Node>")
            .replace("<Label>(title)", "<Label>(std::string(title))")
            .replace("Start{2}", "Event(Start{2})")
            .replace("get(&field)", "get(field)")
            .replace("copy(words)", "copy(words.begin(), words.end(), words.begin())")
            .replace("auto pos", "std::string key = describe(7); auto pos")
            .replace("words.end(), describe(7)", "words.end(), key");
        cli.accepted(&[&repaired]);
        for mode in MODES {
            for flags in [mode, &[mode, &["--allow", "get"]].concat(), &[mode, &["--rules", "call-type"]].concat()] {
                let found = cli.diagnostics(flags, &source, 1);
                let expected = [(7, target), (8, "std::pair"), (9, "`get`"), (10, "std::copy"), (11, "`find`")];
                let mut errors = found.iter();
                for (line, message) in expected {
                    if line == 10 && flags.contains(&"--rules") {
                        continue;
                    }
                    let d = errors.next().unwrap();
                    assert_eq!(d["severity"], "error");
                    assert_eq!(d["line"], line, "{found:?}");
                    assert_eq!(d["rule"], if line == 10 { "api-arity" } else { "call-type" });
                    assert!(d["message"].as_str().unwrap().contains(message), "{d}");
                }
                assert!(errors.next().is_none());
            }
            let report = cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("api-arity"));
            assert_eq!(report["findings"][0]["line"], 10);
        }
    }
}

#[test]
fn variant_supplied_through_another_alias() {
    let cli = Cli::new();
    let types = "struct Start { int32 tick; }; struct Stop { int32 tick; };";
    let supply = "void other() { Other prime = Start{1}; }";
    for init in [
        "std::pair<int32, Event> item(1, Start{2});",
        "std::map<int32, Event> items = {{1, Start{2}}};",
        "std::deque<Event> items = {Start{2}};",
        "std::vector<Event> items(4, Start{2});",
        "std::vector<Event> items = {Start{2}};",
        "std::vector<std::variant<Start, Stop>> items = {Start{2}};",
    ] {
        let site = format!("void build() {{ {init} }}");
        let single = format!("{types} typedef std::variant<Start, Stop> Event;\n{site}");
        cli.check_pair(&single, &format!("{single}\nvoid other() {{ Event prime = Start{{1}}; }}"), "call-type", 2);
        for aliases in [
            "typedef std::variant<Start, Stop> Event, Other;",
            "typedef std::variant<Start, Stop> Other, Event;",
            "using Event = std::variant<Start, Stop>; using Other = Event;",
        ] {
            cli.accepted(&[
                &format!("{types} {aliases}\n{supply}\n{site}"),
                &format!("{types} {aliases}\n{site}\n{supply}"),
            ]);
        }
    }
}

#[test]
fn owner_supplied_through_another_alias() {
    let cli = Cli::new();
    let supply = "void other() { std::shared_ptr<Node> q = std::make_shared<Alias>(); }";
    for site in [
        "void build() { auto items = std::vector<std::shared_ptr<Node>>{std::make_shared<Leaf>()}; }",
        "struct Box { std::vector<std::shared_ptr<Node>> items; Box() : items{std::make_shared<Leaf>()} {} };",
        "void build() { std::map<int32, std::shared_ptr<Node>> items = {{1, std::make_shared<Leaf>()}}; }",
        "void build() { std::vector<std::shared_ptr<Node>> items = {std::make_shared<Leaf>()}; }",
        "void build() { auto h = std::make_unique<Holder>(std::make_shared<Leaf>()); }",
    ] {
        let single = format!("{BASE}\n{HOLDER}\n{site}");
        cli.check_pair(&single, &format!("{single}\n{}", supply.replace("Alias", "Leaf")), "call-type", 3);
        for leaf in [
            "typedef struct Leaf : Node {} Alias;",
            "typedef struct Leaf : Node {} Spare, Alias;",
            "struct Leaf : Node {}; using Alias = Leaf;",
            "struct Leaf : Node {} seed; using Alias = decltype(seed);",
        ] {
            let head = BASE.replace("struct Leaf : Node {};", leaf);
            cli.accepted(&[
                &format!("{head}\n{HOLDER}\n{supply}\n{site}"),
                &format!("{head}\n{HOLDER}\n{site}\n{supply}"),
            ]);
        }
    }
}

#[test]
fn repeated_and_wrapped_alternatives() {
    let cli = Cli::new();
    for args in ["Start{2}, Start{3}", "Stop{2}, Stop{3}"] {
        let site = format!("void collect() {{ std::vector<Event> entries = {{{args}}}; }}");
        let source = format!("{EVENTS}\n{site}");
        let (first, second) = args.split_once(", ").unwrap();
        cli.check_pair(&source, &format!("{source}\nvoid other() {{ Event e = {first}; }}"), "call-type", 2);
        cli.accepted(&[
            &format!("{EVENTS}\ntemplate<class T> {site}"),
            &source.replace(first, &format!("Event({first})")),
            &source.replace(second, &format!("Event({second})")),
        ]);
    }
}

#[test]
fn listed_alternatives_in_statements() {
    let cli = Cli::new();
    for site in [
        "std::vector<Event> build() { return {Start{2}, Stop{3}}; }",
        "void take(const std::vector<Event>& events) {} void build() { take({Start{2}, Stop{3}}); }",
        "void build() { std::vector<Event> events; events = {Start{2}, Stop{3}}; }",
        "void build() { Start a; std::vector<Event> events; events = {a, a}; }",
    ] {
        let source = format!("{EVENTS}\n{site}");
        let warm = "void other() { Event a1 = Start{2}, a2 = Stop{3}; }";
        cli.check_pair(&source, &format!("{source}\n{warm}"), "call-type", 2);
        cli.accepted(&[&format!("{EVENTS}\n{warm}\n{site}"), &source.replace("build() {", "build() { throw 1;")]);
        for mode in MODES {
            assert!(cli.diagnostics(mode, &source, 0).is_empty());
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, Expect::default());
        }
    }
    cli.accepted(&[
        &format!("{EVENTS}\nvoid build() {{ std::vector<Event> events; events = {{Start{{2}}}}; events.push_back(Start{{1}}); }}"),
        &format!("{EVENTS}\nstd::vector<Event> build() {{ return {{Start{{2}}}}; }} void use() {{ auto v = build(); v.push_back(Start{{2}}); }}"),
        &format!("{EVENTS}\nvoid take(const std::vector<Event>& e) {{ auto v = e; v.push_back(Start{{2}}); }} void build() {{ take({{Start{{2}}}}); }}"),
    ]);
}

#[test]
fn listed_alternatives_beside_emplace() {
    let cli = Cli::new();
    let list = "void build() { std::vector<Event> entries = {Start{2}, Stop{3}}; }";
    let other = "void other() { Event e; e.emplace<Start>(Start{4}); e.emplace<Stop>(Stop{5}); }";
    for (source, line) in [(format!("{EVENTS}\n{other}\n{list}"), 3), (format!("{EVENTS}\n{list}\n{other}"), 2)] {
        cli.check_pair(&source, &source.replace("Event e;", "Event e = Start{2};"), "call-type", line);
        cli.accepted(&[
            &source.replace("Event e;", "Event e, warm = Start{2};"),
            &source.replace("e.emplace<Stop>(Stop{5});", "e = Stop{5};"),
        ]);
    }
}

#[test]
fn listed_alternatives_in_members() {
    let cli = Cli::new();
    for member in [
        "void build() { std::vector<Event> entries = {Start{2}, Stop{3}}; }",
        "std::vector<Event> entries; Store() : entries{Start{2}, Stop{3}} {}",
    ] {
        let source = format!("{EVENTS}\nstruct Store {{ {member} }};");
        cli.check_pair(
            &source,
            &format!("{source}\nvoid other() {{ Event a = Start{{2}}, b = Stop{{3}}; }}"),
            "call-type",
            2,
        );
        cli.accepted(&[&source.replace("struct Store", "template<class T> struct Store")]);
    }
}

#[test]
fn isolated_variant_field() {
    let cli = Cli::new();
    let store = "struct Store { std::vector<Event> entries; Store() : entries{Start{2}} {} };";
    let source = format!("{EVENTS}\n{store}");
    cli.check_pair(
        &format!("{source}\nvoid main() {{ Store s; }}"),
        &format!("{source}\nvoid main() {{ Store s; auto [q] = s; q.push_back(Start{{3}}); }}"),
        "call-type",
        2,
    );
    for fields in ["entries, spare", "spare, entries", "entries; std::vector<Event> spare"] {
        let member = store.replace("entries;", &format!("{fields};"));
        let body = member.replace("{}", "{ spare.push_back(Start{4}); }");
        cli.accepted(&[&format!("{EVENTS}\n{body}")]);
    }
    cli.accepted(&[
        &source.replace("{}", "{ auto [q] = *this; q.push_back(Start{3}); }"),
        &format!("{source}\nvoid warm(Store& s) {{ auto [q] = s; q.push_back(Start{{3}}); }}"),
        &format!("{source}\nvoid warm() {{ Store s; auto& [q] = s; q.push_back(Start{{3}}); }}"),
        &source.replace("{} };", "{} } s; void warm() { auto [q] = s; q.push_back(Start{3}); }"),
        &format!("{source}\nstruct Box {{ Store s; }}; void warm(Box b) {{ auto [t] = b; auto [q] = t; q.push_back(Start{{3}}); }}"),
    ]);
}

#[test]
fn numeric_alternatives_in_lists() {
    let cli = Cli::new();
    for (kind, values) in [
        ("float64", "2, 3.5"),
        ("std::string", "2, 3"),
        ("std::string", "2, \"end\""),
        ("std::string", "2, std::string(\"end\")"),
    ] {
        let item = format!("std::variant<int32, {kind}>");
        let site = format!("void build() {{ std::vector<{item}> entries = {{{values}}}; }}");
        cli.check_pair(&site, &format!("{site}\nvoid other() {{ {item} a = 2; }}"), "call-type", 1);
        cli.accepted(&[&format!("template<class T> {site}"), &site.replace("entries =", "entries; return; entries =")]);
    }
}

#[test]
fn erased_and_optional_list_elements() {
    let cli = Cli::new();
    for (item, value, warm) in
        [("std::any", "2", "2"), ("std::optional<std::string>", "\"item\"", "std::string(\"item\")")]
    {
        for init in [
            format!("std::pair<int32, {item}> entry = {{7, {value}}};"),
            format!("std::map<int32, {item}> entries = {{{{7, {value}}}}};"),
            if item == "std::any" {
                "std::vector<std::any> entries = {2, 3.5};".into()
            } else {
                format!("std::vector<{item}> entries = {{{value}}};")
            },
        ] {
            let site = format!("void build() {{ {init} }}");
            cli.check_pair(&site, &format!("{site}\nvoid other() {{ {item} a = {warm}; }}"), "call-type", 1);
            cli.accepted(&[&format!("template<class T> {site}"), &site.replace("build() {", "build() { return;")]);
        }
    }
}

#[test]
fn converted_pairs_in_lists() {
    let cli = Cli::new();
    for init in [
        "std::map<int32, int64> pairs = {std::make_pair(3, 5)};",
        "std::vector<std::pair<int32, float64>> pairs = {std::make_pair(3, 5)};",
        "std::vector<std::pair<int64, int64>> pairs = {std::make_pair(3, 5), std::make_pair(4, 6)};",
        "std::pair<int32, int32> p; std::vector<std::pair<int64, int64>> pairs = {p, p};",
        "std::vector<std::pair<std::string, int32>> pairs = {std::make_pair(\"key\", 3)};",
    ] {
        let site = format!("void build() {{ {init} }}");
        cli.check_pair(
            &site,
            &format!("{site}\nvoid other() {{ std::pair<int64, int64> p = std::make_pair(1, 2); }}"),
            "call-type",
            1,
        );
    }
    cli.accepted(&[
        "void build() { std::vector<std::pair<int32, int32>> pairs = {std::make_pair(3, 5)}; }",
        "void build() { std::map<int32, int32> pairs = {std::make_pair(3, 5)}; }",
    ]);
}

#[test]
fn shared_text_in_member() {
    let cli = Cli::new();
    let source = format!("{LABEL}\nstruct Store {{ {SHARE_LABEL} }};");
    cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
    cli.accepted(&[
        &source.replace("struct Store", "template<class T> struct Store"),
        &source.replace("auto p", "return; auto p"),
        &format!("{source}\nvoid other(const std::string& s) {{ auto q = std::make_shared<Label>(s); }}"),
    ]);
}

#[test]
fn shared_text_concrete_destinations() {
    let cli = Cli::new();
    for (head, item) in [
        ("struct Label { std::string text; };", "Label"),
        ("struct Name { Name(const char* text) {} }; struct Label { Label(const Name& name) {} };", "Label"),
        (
            "template<class T> struct Label { std::string text; Label(const std::string& s) : text(s) {} };",
            "Label<int32>",
        ),
    ] {
        let source = format!("{head}\n{}", SHARE_LABEL.replace("<Label>", &format!("<{item}>")));
        cli.check_pair(&source, &source.replace("make_shared", "make_unique"), "call-type", 2);
        cli.accepted(&[
            &source.replace("void build", "template<class U> void build"),
            &format!("{source}\nvoid other(const std::string& s) {{ auto p = std::make_shared<{item}>(s); }}"),
        ]);
    }
}

#[test]
fn pair_rows_in_calls() {
    let cli = Cli::new();
    for (container, method) in
        [("std::vector<std::pair<int32, Event>>", "push_back"), ("std::map<int32, Event>", "insert")]
    {
        let site = format!("void build() {{ {container} entries; entries.{method}(\n{{3, Start{{2}}}}); }}");
        let source = format!("{EVENTS}\n{site}");
        cli.check_pair(&source, &source.replace("Start{2}", "Event(Start{2})"), "call-type", 3);
        cli.accepted(&[
            &format!("{source}\nvoid other() {{ Event warm = Start{{3}}; }}"),
            &format!("{EVENTS}\ntemplate<class T> {site}"),
            &source.replace(" entries;", " entries; return;"),
        ]);
    }
    let source = format!("{BASE}\nvoid build() {{ std::map<int32, std::shared_ptr<Node>> items; items.insert({{1, std::make_shared<Leaf>()}}); }}");
    cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "call-type", 2);
    let source = "void build() { std::map<std::string, std::any> items; items.insert({\"key\", 3}); }";
    cli.check_pair(source, &source.replace(", 3}", ", std::any(3)}"), "call-type", 1);
}

#[test]
fn stored_variant_list() {
    let cli = Cli::new();
    let source = format!("{EVENTS}\nvoid build() {{ static std::vector<Event> entries = {{Start{{3}}, Stop{{4}}}}; }}");
    cli.check_pair(
        &source,
        &format!("{source}\nvoid other() {{ Event a = Start{{2}}, b = Stop{{3}}; }}"),
        "call-type",
        2,
    );
    cli.accepted(&[
        &source.replace("void build", "template<class T> void build"),
        &source.replace("static", "return; static"),
    ]);
}

#[test]
fn shared_text_member_initializer() {
    let cli = Cli::new();
    let source = format!("{LABEL}\nstruct Store {{ std::shared_ptr<Label> item; Store() : item(std::make_shared<Label>(\"one\")) {{}} }};");
    cli.check_pair(&source, &source.replace("\"one\"", "std::string(\"one\")"), "call-type", 2);
    cli.accepted(&[
        &source.replace("struct Store", "template<class T> struct Store"),
        &source.replace("item(std::", "item(false ? std::").replace(")) {}", ") : nullptr) {}"),
    ]);
}

#[test]
fn variant_list_beside_sorted_comparison() {
    let cli = Cli::new();
    let source = format!(
        "{EVENTS}\nvoid collect(std::vector<int32>& ticks) {{\n\
         std::vector<int32> counts = {{1, 2}};\n\
         std::vector<Event> entries = {{Start{{2}}, Start{{3}}}};\n\
         auto compare = [](auto a, auto b) {{ return std::max(a, b) == a; }};\n\
         std::sort(ticks.begin(), ticks.end(), compare);\n\
         next(ticks.begin(), \"one\");\nmissing();\n}}\nvoid main() {{}}"
    );
    let supplied = format!("{source}\nvoid other() {{ Event item = Start{{1}}; }}");
    let typed = supplied.replace("auto a, auto b", "int32 a, int32 b");
    let repaired = typed.replace("\"one\"", "1").replace("missing();", "");
    cli.accepted(&[&repaired]);
    for mode in MODES {
        let only = [mode, &["--rules", "call-type"]].concat();
        for (input, first) in [(&source, 0), (&supplied, 1), (&typed, 2)] {
            let expected = [(4, "std::vector"), (6, "std::sort"), (7, "std::next")];
            let calls = cli.diagnostics(&only, input, 1);
            assert_eq!(calls.len(), expected.len() - first, "{calls:?}");
            for (d, &(line, name)) in calls.iter().zip(&expected[first..]) {
                assert_eq!(d["severity"], "error");
                assert_eq!(d["rule"], "call-type");
                assert_eq!(d["line"], line);
                assert!(d["message"].as_str().unwrap().contains(name), "{d}");
            }
            let names = cli.diagnostics(&[mode, &["--skip", "call-type"]].concat(), input, 1);
            assert_eq!(names.len(), 1, "{names:?}");
            assert_eq!(names[0]["rule"], "undeclared");
            assert_eq!(names[0]["line"], 8);
            assert_eq!(names[0]["severity"], "error");
            assert_eq!(cli.diagnostics(mode, input, 1), [calls, names].concat());
        }
    }
}

#[test]
fn indirect_owner_arguments() {
    let cli = Cli::new();
    let callback = "delegate void Callback(std::unique_ptr<Node> item); void take(std::unique_ptr<Node> item) {}";
    let visitor = "struct Visit { void operator()(std::unique_ptr<Node> item) {} };";
    let ordinary = "void keep(std::unique_ptr<Node> item) {}";
    for (head, call) in [
        ("", "auto send = [](std::unique_ptr<Node> item) {}; send"),
        ("", "[](std::unique_ptr<Node> item) {}"),
        (callback, "Callback send = take; send"),
        (visitor, "Visit send; send"),
        (visitor, "Visit()"),
        (callback, "void (*send)(std::unique_ptr<Node>) = take; send"),
        (callback, "auto send = take; send"),
    ] {
        let site = format!("{BASE}\n{head}\nvoid build() {{ {call}(\nstd::make_unique<Leaf>()); }}");
        for other in [
            "std::unique_ptr<Node> tree(new Leaf());",
            "std::unique_ptr<Node> tree; tree.reset(new Leaf());",
            "std::shared_ptr<Node> tree = std::make_unique<Leaf>();",
        ] {
            let source = format!("{site}\nvoid other() {{ {other} }}");
            cli.check_pair(&source, &source.replacen("<Leaf>", "<Node>", 1), "call-type", 4);
        }
        for other in [
            "auto child = std::make_unique<Leaf>(); keep(std::move(child));",
            "std::map<int32, std::unique_ptr<Node>> entries; entries[1] = std::make_unique<Leaf>();",
            "std::vector<std::unique_ptr<Node>> entries; entries.emplace_back(std::make_unique<Leaf>());",
        ] {
            let supplier = format!("{ordinary}\nvoid other() {{ {other} }}");
            cli.accepted(&[&format!("{site}\n{supplier}"), &site.replace(BASE, &format!("{BASE}\n{supplier}"))]);
        }
    }
}

#[test]
fn indirect_owner_demand() {
    let cli = Cli::new();
    let visitor = "struct Visit { void operator()(std::shared_ptr<Node> item) {} };";
    let call = "Visit send; send(std::make_shared<Leaf>());";
    let head = format!("{BASE}\n{visitor}");
    let site = format!("{head}\nvoid build() {{ {call} }}");
    cli.check_pair(&site, &site.replace("<Leaf>", "<Node>"), "call-type", 3);
    let row = "auto entry = Entry{1, Start{2}};";
    let record = format!("{EVENTS}\nstruct Entry {{ int32 id; Event data; }};");
    for order in [format!("{row} {call}"), format!("{call} {row}")] {
        let together = format!("{head}\n{record}\nvoid main() {{ {order} }}");
        for mode in MODES {
            let both = cli.diagnostics(mode, &together, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            for rule in ["call-type", "convert"] {
                assert!(both.iter().any(|d| d["line"] == 5 && d["rule"] == rule && d["severity"] == "error"));
                cli.lint(&[mode, &["--rules", rule]].concat(), &together, error(rule));
            }
        }
    }
    for mode in MODES {
        assert!(cli.diagnostics(mode, &site, 0).is_empty());
        let only = [mode, &["--rules", "call-type"]].concat();
        for prefix in ["{ return; }", "throw 1;", "if (true) return;"] {
            cli.lint(&only, &site.replace(call, &format!("{prefix} {call}")), Expect::default());
        }
        let template = "template<class T> int32 pick(T x) { return sizeof(1 + missing(3)); }";
        let source = format!("{head}\n{template}\nvoid main() {{ pick(1); {call} }}");
        cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("undeclared"));
        cli.lint(&[mode, &["--allow", "missing"]].concat(), &source, error("call-type"));
        let diagnostics = cli.diagnostics(mode, &source, 1);
        assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
        assert_eq!(diagnostics[0]["rule"], "undeclared");
        assert_eq!(diagnostics[1]["rule"], "call-type");
    }
    cli.accepted(&[
        &site.replace("void build", "template<class T> void build"),
        &site.replace("Visit send;", "static Visit send;"),
        &format!("{site}\ntemplate<char... Cs> void operator\"\" _prime() {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); }} void main() {{ 3_prime; }}"),
        &format!("{record}\nvoid main() {{ {row} auto [k, v] = entry; v = Start{{3}}; }}"),
        &format!("{record}\nvoid main() {{ {{return;}} {row} }}"),
        &format!("{record}\nusing Alias = Event; void build() {{ {row} Alias other = Start{{3}}; }}"),
        &format!("{site}\nusing Child = Leaf; void other() {{ std::shared_ptr<Node> x = std::make_shared<Child>(); }}"),
        &format!("{site}\ntemplate<class T> void other() {{ std::shared_ptr<Node> x = std::make_shared<Leaf>(); }} void main() {{ other<int32>(); }}"),
    ]);
}

#[test]
fn positional_aggregate_locals() {
    let cli = Cli::new();
    for (head, field, value) in [
        (BASE, "std::shared_ptr<Node>", "std::make_shared<Leaf>()"),
        (BASE, "std::unique_ptr<Node>", "std::make_unique<Leaf>()"),
        (EVENTS, "Event", "Start{2}"),
    ] {
        let record = format!("{head}\nstruct Entry {{ int32 id; {field} data; }};");
        let local = format!("Entry entry = {{1, {value}}};");
        let source = format!("{record}\nvoid build() {{ {local} }}");
        cli.check_pair(&source.replace("Entry entry = ", "auto entry = Entry"), &source, "convert", 3);
        for mode in MODES {
            let only = [mode, &["--rules", "convert"]].concat();
            cli.lint(&only, &source, Expect::default());
            for order in [format!("{local} mark.wrong();"), format!("mark.wrong(); {local}")] {
                let mixed = format!("{record}\nvoid mark() {{}} void main() {{ {order} }}");
                cli.lint(mode, &mixed, error("member"));
                cli.lint(&[mode, &["--skip", "convert"]].concat(), &mixed, error("member"));
                cli.lint(&only, &mixed, Expect::default());
            }
        }
    }
}

#[test]
fn converted_aggregate_owners() {
    let cli = Cli::new();
    let field = "struct Entry { int32 id; std::shared_ptr<Node> data; };";
    for (owner, init) in [
        ("shared", "auto entry = Entry{1,\nstd::make_shared<Leaf>()};"),
        ("shared", "Entry entry = {.id = 1, .data =\nstd::make_shared<Leaf>()};"),
        ("unique", "auto entry = Entry{1,\nstd::make_unique<Leaf>()};"),
    ] {
        let field = field.replace("shared", owner);
        let source = format!("{BASE}\n{field}\nvoid build() {{ {init} }}");
        cli.check_pair(&source, &source.replace("<Leaf>", "<Node>"), "convert", 4);
        let supplier = format!("void other() {{ std::{owner}_ptr<Node> item = std::make_{owner}<Leaf>(); }}");
        cli.accepted(&[
            &format!("{source}\n{supplier}"),
            &source.replace("void build", "template<class T> void build"),
        ]);
    }
}

#[test]
fn converted_aggregate_alternatives() {
    let cli = Cli::new();
    let head = format!("{EVENTS}\nstruct Entry {{ int32 id; Event data; }};");
    for (body, rule) in [
        ("void build() { auto entry = Entry{1,\nStart{2}}; }", "convert"),
        ("void build() { Entry entry = {.id = 1, .data =\nStart{2}}; }", "convert"),
        ("void build() { std::vector<Entry> log = {{1,\nStart{2}}, {2, Start{3}}}; }", "convert"),
        ("void build() { std::vector<Entry> log; log.push_back(Entry{1,\nStart{2}}); }", "convert"),
        ("void build() { std::vector<Entry> log; log.push_back(\n{1, Start{2}}); }", "call-type"),
        ("void build() { Entry entry = {1,\n{Start{2}}}; }", "call-type"),
        ("Entry build() { return {1,\nStart{2}}; }", "convert"),
    ] {
        let source = format!("{head}\n{body}");
        let supplied = format!("{source}\nvoid other() {{ Event item = Start{{4}}; }}");
        cli.check_pair(&source, &supplied, rule, 4);
        for mode in MODES {
            cli.lint(&[mode, &["--skip", rule]].concat(), &source, Expect::default());
            cli.lint(&[mode, &["--allow", "unrelated"]].concat(), &source, error(rule));
        }
    }
}

#[test]
fn owner_supplier_in_suffix_call() {
    let cli = Cli::new();
    for kind in ["unique", "shared"] {
        let owner = format!("std::{kind}_ptr<Node>");
        let make = format!("std::make_{kind}<Leaf>()");
        let supplier = format!("template<class T> void _units(T x) {{ {owner} q = {make}; }}");
        for (site, rule) in [
            (format!("void f() {{ auto sink = []({owner} p) {{}}; sink({make}); }}"), "call-type"),
            (
                format!("struct Entry {{ int32 id; {owner} data; }}; void f() {{ auto e = Entry{{2, {make}}}; }}"),
                "convert",
            ),
        ] {
            let program = |call: &str| format!("{BASE}\n{site}\n{supplier}\nvoid main() {{ {call} }}");
            for mode in MODES {
                let only = [mode, &["--rules", rule]].concat();
                for call in ["_units(12);", "12_units;"] {
                    cli.diagnostics(mode, &program(call), 0);
                    cli.diagnostics(&only, &program(call), 0);
                }
                for call in ["", "int32 n = 12;"] {
                    cli.lint(mode, &program(call), error(rule));
                    cli.lint(&only, &program(call), error(rule));
                    cli.diagnostics(&[mode, &["--skip", rule]].concat(), &program(call), 0);
                }
            }
        }
    }
}

const COLLECT: &str = "std::vector<std::shared_ptr<Node>> roots = {std::make_shared<Leaf>()};";
const LIST_EVENTS: &str = "std::vector<Event> events = {Start{1}, Stop{2}};";
const SEND: &str = "auto send = [](std::unique_ptr<Node> child) {}; send(std::make_unique<Leaf>());";

#[test]
fn demanded_owner_lambda() {
    let cli = Cli::new();
    for (head, site) in [(LABEL, "auto v = std::make_shared<Label>(\"x\");"), (BASE, COLLECT), (EVENTS, LIST_EVENTS)] {
        let source = format!("{head}\nvoid build() {{ auto fill = []() {{\n{site}\n}}; fill(); }}");
        cli.check_pair(&source, &source.replace("fill();", ""), "call-type", 3);
        let later = source.replace(site, &format!("int32 seed = 1; {site}"));
        cli.check_pair(&later, &later.replace("fill();", ""), "call-type", 3);
        for mode in MODES {
            let only = [mode, &["--rules", "call-type"]].concat();
            for control in [
                source.replace("fill();", "if constexpr (false) { fill(); }"),
                source.replace("fill();", "{ return; } fill();"),
                source.replace("fill();", "bool ok = noexcept(fill());"),
                source.replace(site, &format!("return; {site}")),
                source.replace(site, &format!("{{ return; }} {site}")),
                source.replace(site, &format!("if constexpr (false) {{ {site} }}")),
            ] {
                cli.lint(&only, &control, Expect::default());
            }
        }
    }
}

#[test]
fn demanded_owner_instance() {
    let cli = Cli::new();
    for (head, site) in
        [(LABEL, "auto v = std::make_shared<Label>(\"x\");"), (BASE, COLLECT), (EVENTS, LIST_EVENTS), (BASE, SEND)]
    {
        let source = format!("{head}\ntemplate<class T> void build(T n) {{\n{site}\n}}\nvoid main() {{ build(1); }}");
        cli.check_pair(&source, &source.replace("build(1);", ""), "call-type", 3);
        for mode in MODES {
            let only = [mode, &["--rules", "call-type"]].concat();
            for call in [
                "{ return; } build(1);",
                "if constexpr (false) { build(1); }",
                "bool b = noexcept(build(1));",
                "auto ptr = build<int32>;",
            ] {
                cli.lint(&only, &source.replace("build(1);", call), Expect::default());
            }
            cli.lint(&only, &source.replace(site, &format!("{{ return; }} {site}")), Expect::default());
            cli.lint(&only, &source.replace("void main", "void build(int32 n) {} void main"), Expect::default());
        }
    }
}

#[test]
fn demanded_owner_after_selected_exit() {
    let cli = Cli::new();
    let stop = "[[noreturn]] void halt() { throw 1; }";
    let site = "auto v = std::make_shared<Label>(\"x\");";
    for (head, tail) in [
        ("template<class T> void build(T n) {", "} void main() { build(1); }"),
        ("template<class T> struct Job { T n; void build() {", "} }; void main() { Job<int32> j; j.build(); }"),
        ("struct Task { void build() {", "} }; void main() { Task j; j.build(); }"),
        ("void main() {", "}"),
    ] {
        let program = |body: &str| format!("{stop} {LABEL} {head}\n{body} {tail}");
        cli.check_pair(&program(&format!("{site} halt();")), &program(&format!("halt(); {site}")), "call-type", 2);
        cli.check_pair(
            &program(&format!("noexcept(halt()); {site}")),
            &program(&format!("{{ halt(); }} {site}")),
            "call-type",
            2,
        );
    }
    let head = format!("{stop} {LABEL}\ntemplate<class T> void build(T n) {{ {site} }}");
    let dead = "void skip() { halt(); build(1); }";
    let live = "void main() { build(1); }";
    for body in [format!("{dead} {live}"), format!("{live} {dead}")] {
        cli.check_pair(&format!("{head}\n{body}"), &format!("{head}\n{dead}"), "call-type", 2);
    }
}

#[test]
fn demanded_owner_exit_per_instance() {
    let cli = Cli::new();
    let program = |calls: &str| {
        format!("{LABEL} [[noreturn]] void halt(int32 n) {{ throw n; }} void halt(float64 n) {{}}\ntemplate<class T> void build(T n) {{ halt(n);\nauto v = std::make_shared<Label>(\"x\"); }}\nvoid main() {{ {calls} }}")
    };
    for calls in ["build(1.0);", "build(1); build(1.0);", "build(1.0); build(1);"] {
        cli.check_pair(&program(calls), &program("build(1);"), "call-type", 3);
    }
}

#[test]
fn demanded_owner_method() {
    let cli = Cli::new();
    for (head, site) in
        [(LABEL, "auto v = std::make_shared<Label>(\"x\");"), (BASE, COLLECT), (EVENTS, LIST_EVENTS), (BASE, SEND)]
    {
        let source = format!("{head}\ntemplate<class T> struct Job {{ T n; void build() {{\n{site}\n}} }};\nvoid main() {{ Job<int32> j; j.build(); }}");
        cli.check_pair(&source, &source.replace("j.build();", ""), "call-type", 3);
        for mode in MODES {
            let only = [mode, &["--rules", "call-type"]].concat();
            for call in
                ["{ return; } j.build();", "if constexpr (false) { j.build(); }", "bool b = noexcept(j.build());"]
            {
                cli.lint(&only, &source.replace("j.build();", call), Expect::default());
            }
            cli.lint(&only, &source.replace(site, &format!("return; {site}")), Expect::default());
        }
    }
}

#[test]
fn demanded_owner_callback() {
    let cli = Cli::new();
    let sink = "void store(std::unique_ptr<Node> p) {}";
    let relay = "template<class F> void deliver_one(F sink) { sink(std::make_unique<Leaf>()); }";
    let program = |call: &str| format!("{BASE}\n{sink}\n{relay}\nvoid main() {{ {call} }}");
    let lambda = "deliver_one([](std::unique_ptr<Node> p) {});";
    cli.check_pair(&program("deliver_one(store);"), &program(lambda), "call-type", 3);
    let via_delegate = program("Send cb = store; deliver_one(cb);")
        .replace(sink, &format!("delegate void Send(std::unique_ptr<Node> p); {sink}"));
    cli.check_pair(&via_delegate, &via_delegate.replace("<Leaf>", "<Node>"), "call-type", 3);
    cli.accepted(&[
        &program(""),
        &program("store(std::make_unique<Leaf>()); deliver_one(store);"),
        &program("deliver_one(store); store(std::make_unique<Leaf>());"),
        &program(&format!("deliver_one(store); {lambda}")),
        &program(&format!("{lambda} deliver_one(store);")),
        &program("deliver_one(store);").replace(sink, &format!("{sink} void store(int32 n) {{}}")),
        &program("deliver_one(store);").replace("deliver_one", "apply"),
        &program("if constexpr (false) { deliver_one(store); }"),
        &program("bool check = noexcept(deliver_one(store));"),
    ]);
}

#[test]
fn demanded_owner_suppliers() {
    let cli = Cli::new();
    let site = format!("{BASE}\ntemplate<class T> void build(T n) {{ {COLLECT} }}\nvoid main() {{ build(1); }}");
    let supplier = "using Branch = Leaf; void other() { std::shared_ptr<Node> p = std::make_shared<Branch>(); }";
    cli.check_pair(&site, &format!("{site}\n{supplier}"), "call-type", 2);
    cli.accepted(&[
        &site.replace(BASE, &format!("{BASE}\n{supplier}")),
        &format!("{site}\nvoid warm() {{ auto child = std::make_shared<Leaf>(); std::shared_ptr<Node> p = child; }}"),
        &format!("{site}\nvoid warm() {{ std::vector<std::shared_ptr<Node>> v; v.push_back(std::make_shared<Leaf>()); }}"),
        &format!("{site}\ntemplate<class T> void _tag(T x) {{ std::shared_ptr<Node> p = std::make_shared<Leaf>(); }} void activate() {{ 3_tag; }}"),
        &site.replace("build(1);", "build(1); warm(2);").replace(
            "void main",
            "template<class U> void warm(U n) { std::shared_ptr<Node> q = std::make_shared<Leaf>(); } void main",
        ),
        &site.replace(
            COLLECT,
            "struct Entry { int32 id; std::shared_ptr<Node> item; }; Entry e = {2, std::make_shared<Leaf>()};",
        ),
    ]);
    for call in ["build(1); missing();", "missing(); build(1);"] {
        let source = site.replace("build(1);", call);
        for mode in MODES {
            let both = cli.diagnostics(mode, &source, 1);
            assert_eq!(both.len(), 2, "{both:?}");
            for (d, (line, rule)) in both.iter().zip([(2, "call-type"), (3, "undeclared")]) {
                assert_eq!(d["line"], line);
                assert_eq!(d["rule"], rule);
                assert_eq!(d["severity"], "error");
            }
            cli.lint(&[mode, &["--allow", "missing"]].concat(), &source, error("call-type"));
            cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("undeclared"));
            cli.lint(&[mode, &["--rules", "call-type"]].concat(), &source, error("call-type"));
        }
    }
}

#[test]
fn demanded_owner_initializers() {
    let cli = Cli::new();
    for site in [
        LIST_EVENTS.to_owned(),
        format!("struct Batch {{ {LIST_EVENTS} }};"),
        format!("struct Batch {{ {LIST_EVENTS} }}; void main() {{ Batch b; }}"),
    ] {
        let source = format!("{EVENTS}\n{site}");
        cli.check_pair(
            &source,
            &format!("{source}\nvoid other() {{ Event a = Start{{1}}, b = Stop{{2}}; }}"),
            "call-type",
            2,
        );
    }
    let batch = format!("{EVENTS}\nstruct Batch {{ {LIST_EVENTS} }};");
    cli.accepted(&[
        &format!("{batch}\nvoid main() {{ Batch b; auto [v] = b; v.push_back(Start{{1}}); }}"),
        &batch.replace("struct Batch", "template<class T> struct Batch"),
        &batch.replace("events =", "events, more ="),
        &batch.replace("events =", "more, events ="),
        &format!("{EVENTS}\nstd::vector<Event> other, events = {{Start{{2}}}}; void main() {{ other.push_back(Start{{1}}); }}"),
        &format!("{batch}\nusing Copy = Event; void other() {{ Copy a = Start{{1}}; }}"),
    ]);
    for (head, field) in [(LABEL, "std::shared_ptr<Label> label = std::make_shared<Label>(\"tag\");"), (BASE, COLLECT)]
    {
        let source = format!("{head}\nstruct Batch {{ {field} }};\nvoid main() {{ Batch b; }}");
        cli.check_pair(&source, &source.replace("Batch b;", ""), "call-type", 2);
        cli.accepted(&[
            &source.replace("Batch b;", "{ return; } Batch b;"),
            &source.replace("Batch b;", "Batch b = {{}};"),
        ]);
    }
}

#[test]
fn demanded_owner_wrapped_alternatives() {
    let cli = Cli::new();
    for items in ["{Start{1}}, {Stop{2}}", "{Stop{2}}, {Start{1}}"] {
        let site = format!("void build() {{ std::vector<Event> events = {{\n{items}}}; }}");
        let source = format!("{EVENTS}\n{site}");
        cli.check_pair(
            &source,
            &format!("{source}\nvoid warm() {{ Event a = Start{{1}}, b = Stop{{2}}; }}"),
            "call-type",
            3,
        );
        cli.accepted(&[
            &source.replace("void build", "template<class T> void build"),
            &source.replace("build() {", "build() { return;"),
        ]);
    }
}

#[test]
fn same_line_owner_template_peers() {
    let cli = Cli::new();
    let template = "template<class T> int32 number(T item) { return item; }";
    let peer = "auto n = number(\"text\");";
    let make = "auto v = std::make_shared<Label>(\"tag\");";
    let closure = format!("auto fill = []() {{ {make} }}; fill();");
    let wrapped = "std::vector<Event> events = {{Start{1}}, {Stop{2}}};";
    let field = "struct Job { std::shared_ptr<Label> label = std::make_shared<Label>(\"tag\"); };";
    let main = format!("void main() {{ {peer} }}");
    for mode in MODES {
        let selected = [mode, &["--rules", "call-type,template"]].concat();
        let check = |source: &str, file: &str, line: usize| {
            let both = cli.diagnostics(&selected, source, 1);
            assert_eq!(both.len(), 2, "{mode:?} {source} {both:?}");
            for rule in ["call-type", "template"] {
                let only = cli.lint(&[mode, &["--rules", rule]].concat(), source, error(rule));
                assert!(both.contains(&only["diagnostics"][0]));
            }
            assert!(both.iter().all(|d| d["file"] == file && d["line"] == line && d["severity"] == "error"));
        };
        for (a, b) in [(peer, closure.as_str()), (closure.as_str(), peer)] {
            check(&format!("{template} {LABEL}\nvoid main() {{ {a} {b} }}"), "<stdin>", 2);
        }
        for item in [
            LIST_EVENTS.to_string(),
            format!("struct Batch {{ {LIST_EVENTS} }};"),
            format!("void build() {{ {wrapped} }}"),
        ] {
            for (a, b) in [(&item, &main), (&main, &item)] {
                check(&format!("{template} {EVENTS}\n{a} {b}"), "<stdin>", 2);
            }
        }
        check(&format!("{template} {LABEL}\n{field} void main() {{ Job j; {peer} }}"), "<stdin>", 2);
        for (start, end, call) in [
            ("template<class T> void build(T t) {", "}", "build(1);"),
            ("template<class T> struct Job { T data; void build() {", "} };", "Job<int32> j; j.build();"),
            ("void run() { auto fill = []() {", "}; fill(); }", ""),
        ] {
            let source = format!("{template} {LABEL}\n{start}\n#line 19 \"both.em\"\n{make}\n#line 5 \"other.em\"\n{end}\n#line 19 \"both.em\"\nvoid main() {{ {call} {peer} }}");
            check(&source, "both.em", 19);
        }
        let old = format!("{template} {LABEL}\nvoid run() {{ {make} }} {main}");
        cli.lint(&selected, &old, error("call-type"));
    }
}

#[test]
fn supply_shared_slots() {
    let cli = Cli::new();
    let record = "struct Label { Label(const std::string& name, int32 rank) {} };";
    let extra = "struct Index { Index(int32 n) {} };";
    let item = "auto item = std::make_shared<Label>(\"blue\", 1);";
    let peer = "void init(const std::string& name, int32 n) { auto other = std::make_shared<Label>(name, n); }";
    let build = format!("void build() {{ auto i = std::make_shared<Index>(1); {item} }}");
    for (first, last, line) in [(peer, build.as_str(), 3), (build.as_str(), peer, 2)] {
        let source = format!("{record} {extra}\n{first}\n{last}");
        cli.check_pair(&source, &source.replace("name, n)", "name, 3)"), "call-type", line);
        cli.accepted(&[
            &source.replace("\"blue\"", "std::string(\"blue\")"),
            &source.replace(item, &format!("return; {item}")),
            &source.replace("<Label>(name", "<T>(name").replace("void init", "template<class T> void init"),
            &source.replace(
                record,
                "struct Label { Label(const std::string& s, int32 n) {} Label(const char* s, int32 n) {} };",
            ),
        ]);
    }
    let source = format!("{extra} {LABEL}\nvoid init() {{ auto i = std::make_shared<Index>(3); }}\n{SHARE_LABEL}");
    cli.check_pair(&source, &source.replace("\"title\"", "std::string(\"title\")"), "call-type", 3);
    cli.accepted(&[&format!("{source}\nvoid again(const std::string& t) {{ auto y = std::make_shared<Label>(t); }}")]);
}

#[test]
fn supply_beside_fold() {
    let cli = Cli::new();
    let fold =
        "template<class... Ts> void append(std::vector<int32>& values, Ts... data) { (values.push_back(data), ...); }";
    let source = format!("{LABEL}\n{fold}\n{SHARE_LABEL}");
    cli.check_pair(&source, &source.replace("\"title\"", "std::string(\"title\")"), "call-type", 3);
    cli.accepted(&[
        &source.replace("auto p", "return; auto p"),
        &format!("{source}\nvoid init(const std::string& s) {{ auto p = std::make_shared<Label>(s); }}"),
    ]);
}

#[test]
fn supply_text_constructor_heads() {
    let cli = Cli::new();
    let parent = "struct Parent { Parent(const std::string& s) {} };";
    for head in [
        "struct Label { int32 size; template<class V> Label(const V& x) : size(0) {} };",
        "struct Label { int32 size; template<class V> Label(V&& x) : size(0) {} };",
        "struct Label : Parent { using Parent::Parent; };",
    ] {
        let source = format!("{parent} {head}\n{SHARE_LABEL}");
        cli.check_pair(&source, &source.replace("\"title\"", "std::string(\"title\")"), "call-type", 2);
        cli.accepted(&[
            &source.replace("void build", "template<class U> void build"),
            &source.replace("auto p", "return; auto p"),
            &format!("{source}\nvoid other(const std::string& s) {{ auto p = std::make_shared<Label>(s); }}"),
            &source
                .replace("{} };\n", "{} Label(const char* x) {} };\n")
                .replace("Parent::Parent;", "Parent::Parent; Label(const char* x) : Parent(std::string(x)) {}"),
        ]);
        for mode in MODES {
            assert!(cli.diagnostics(mode, &source, 0).is_empty());
        }
    }
}

#[test]
fn supply_optional_conversions() {
    let cli = Cli::new();
    let item = "std::optional<std::string>";
    let other = format!("void init() {{ {item} spare = \"one\"; }}");
    for init in [
        format!("std::pair<int32, {item}> entry = {{1, \"two\"}};"),
        format!("std::vector<{item}> list = {{\"two\"}};"),
        format!("std::vector<{item}> list = {{\"two\", \"six\"}};"),
    ] {
        let build = format!("void build() {{ {init} }}");
        for (a, b, line) in [(&other, &build, 2), (&build, &other, 1)] {
            let source = format!("{a}\n{b}");
            cli.check_pair(&source, &source.replace("\"one\"", "std::string(\"one\")"), "call-type", line);
            cli.accepted(&[
                &source.replace("void build", "template<class U> void build"),
                &source.replace("build() {", "build() { return;"),
                &source.replace("spare =", "spare, another ="),
                &source.replace("spare = \"one\";", "spare = \"one\"; auto copy = spare;"),
            ]);
        }
    }
    let source = format!("void build() {{ std::vector<{item}> list = {{\"a\", \"b\"}}; }}");
    cli.check_pair(&source, &source.replace(" = {\"a\", \"b\"}", ""), "call-type", 1);
}

#[test]
fn supply_variant_alternatives() {
    let cli = Cli::new();
    let record =
        "struct Open { float32 at; }; struct Span { float32 from, to; }; using Item = std::variant<Open, Span>;";
    let reader = "float32 start(const Item& item) { if (const Open* o = std::get_if<Open>(&item)) return o->at; return std::get<Span>(item).from; }";
    let build = "void build() { std::vector<Item> work = {Open{1}, Span{2, 3}}; work.push_back(Open{4}); for (const auto& x : work) start(x); }";
    let source = format!("{record}\n{reader}\n{build}");
    cli.check_pair(&source, &source.replace("for (", "work.push_back(Span{5, 6}); for ("), "call-type", 3);
    cli.accepted(&[
        &source.replace("start(x)", "start(Span{5, 6})"),
        &source.replace("work.push_back", "auto copy = work; copy.push_back(Span{5, 6}); work.push_back"),
        &format!("{source}\nvoid other() {{ std::vector<Item> v; v.push_back(Span{{1, 2}}); }}"),
        &source.replace("void build", "template<class U> void build"),
    ]);
    cli.accepted(&[&format!(
        "{EVENTS}\nvoid build() {{ std::vector<Event> items = {{Event(Start{{1}}), Start{{2}}}}; }}"
    )]);
}

#[test]
fn supply_variant_readers() {
    let cli = Cli::new();
    let read = "int32 time_of(const std::vector<Event>& seq, int32 i) { return std::get<0>(seq[i]).tick; }";
    let source = format!("{EVENTS}\n{read}\nvoid build() {{ std::vector<Event> seq = {{Start{{1}}, Start{{2}}, Stop{{3}}}}; time_of(seq, 0); }}");
    cli.check_pair(&source, &source.replace(" = {Start{1}, Start{2}, Stop{3}}", ""), "call-type", 3);
    cli.accepted(&[
        &source.replace("return std::get", "auto copy = seq; copy.push_back(Start{1}); return std::get"),
        &source.replace("void build() {", "void build() { return;"),
    ]);
    let numbers = "using Data = std::variant<int32, float64, std::string>;";
    let read = "int32 index_of(const Data& d) { return std::holds_alternative<int32>(d) ? 1 : 0; }";
    let list = "std::vector<Data> items = {2, 3.5, std::string(\"a\")};";
    let source = format!("{numbers}\n{read}\nvoid build() {{ {list} for (const auto& x : items) index_of(x); items[0] = std::string(\"b\"); index_of(items[0]); }}");
    cli.check_pair(&source, &source.replace(list, "std::vector<Data> items;"), "call-type", 3);
}

#[test]
fn supply_indirect_slots() {
    let cli = Cli::new();
    let item = "std::variant<int32, std::string>";
    let take = format!("void take({item} x) {{}}");
    let functor = format!("struct Store {{ void operator()({item} x) {{}} }};");
    let ctor = format!("struct Store {{ Store({item} x) {{}} }};");
    for (head, body) in [
        (&take, "auto send = take; send(1);"),
        (&functor, "Store send; send(1);"),
        (&ctor, "auto send = std::make_unique<Store>(1);"),
    ] {
        let source = format!("{head}\nvoid build() {{ {body} }}");
        let other = format!("void init() {{ {item} input = 1; }}");
        cli.check_pair(&source, &format!("{source}\n{other}"), "call-type", 2);
        cli.accepted(&[
            &format!("{other}\n{source}"),
            &source.replace("void build", "template<class T> void build"),
            &source.replace("build() {", "build() { return;"),
        ]);
    }
    let source = "void build() { auto send = [](std::optional<std::string> value) {}; send(\"input\"); }";
    cli.check_pair(source, &source.replace("\"input\"", "std::string(\"input\")"), "call-type", 1);
    cli.accepted(&[
        &format!("{take} void build() {{ auto send = take; send(1); take(2); }}"),
        &format!("{functor} void build() {{ Store send; Store extra; send(1); extra(2); }}"),
        &format!("{ctor} void build() {{ Store extra(2); auto send = std::make_unique<Store>(1); }}"),
        &source.replace("send(\"input\")", "bool ok = noexcept(send(\"input\"))"),
    ]);
}

#[test]
fn supply_variant_receiver() {
    let cli = Cli::new();
    let record = "struct Pause { int32 tick; };";
    for arg in ["Pause{3}", "2.5"] {
        let source = format!("{record} {EVENTS}\nvoid build() {{ Event x = Start{{1}}; std::vector<Event> entries; entries.push_back({arg}); }}");
        cli.check_pair(&source, &source.replace(arg, "Stop{3}"), "call-type", 2);
        cli.accepted(&[
            &source.replace("void build", "template<class T> void build"),
            &source.replace("entries.push", "return; entries.push"),
        ]);
    }
}

#[test]
fn supply_optional_receiver() {
    let cli = Cli::new();
    let item = "std::optional<std::string>";
    let use_site = format!("void build() {{ std::vector<{item}> names; names.push_back(\"new\"); }}");
    for init in [
        format!("std::vector<{item}> entries = {{\"old\"}};"),
        format!("std::pair<int32, {item}> entry = {{1, \"old\"}};"),
    ] {
        let other = format!("void init() {{ {init} }}");
        for (first, last, line) in [(&other, &use_site, 2), (&use_site, &other, 1)] {
            let source = format!("{first}\n{last}");
            cli.check_pair(&source, &source.replace("\"new\"", "std::string(\"new\")"), "call-type", line);
            cli.accepted(&[
                &source.replace("names.push", "return; names.push"),
                &source.replace("\"old\"", "std::string(\"old\")"),
                &format!("{source}\nvoid supply() {{ {item} warm = std::string(\"other\"); }}"),
            ]);
        }
    }
}

#[test]
fn supply_same_line_query_and_lookup() {
    let cli = Cli::new();
    let head = "enum class Shade { pale }; struct Label { int32 n; template<class V> Label(V&& x) : n(0) {} };";
    let factory = "void draw() { auto label = std::make_shared<Label>(\"red\"); }";
    let query = "void measure() { int64 n = sizeof Shade::unknown; }";
    let lookup = "void inspect() { std::is_const(1); }";
    let map = "\n#line 32 \"pair.em\"\n";
    for (a, b) in [(factory, lookup), (lookup, factory)] {
        let source = entry(&format!("{head}{map}{a}{map}{query}{map}{b}"));
        for mode in MODES {
            let all = cli.diagnostics(mode, &source, 1);
            assert_eq!(all.len(), 3, "{all:?}");
            assert!(all.iter().all(|d| d["file"] == "pair.em" && d["line"] == 32 && d["severity"] == "error"));
            for (rule, flag, value) in [
                ("call-type", "--skip", "call-type"),
                ("constant", "--allow", "unknown"),
                ("undeclared", "--allow", "is_const"),
            ] {
                let only = cli.lint(&[mode, &["--rules", rule]].concat(), &source, error(rule));
                assert!(all.contains(&only["diagnostics"][0]));
                let rest = cli.diagnostics(&[mode, &[flag, value]].concat(), &source, 1);
                assert_eq!(rest, all.iter().filter(|d| d["rule"] != rule).cloned().collect::<Vec<_>>());
            }
        }
    }
}

#[test]
fn supply_same_line_peers() {
    let cli = Cli::new();
    let ctor = "struct Label { int32 n; template<class V> Label(V&& x) : n(0) {} };";
    for (head, init) in [
        ("", "std::vector<std::optional<std::string>> items = {\"one\", \"two\"};"),
        (ctor, "auto label = std::make_shared<Label>(\"red\");"),
    ] {
        for mode in MODES {
            for (a, b) in [(init, "missing();"), ("missing();", init)] {
                for source in [
                    format!("{head} void main() {{ {a} {b} }}"),
                    format!("{head} void run() {{ {a} }} void main() {{ {b} }}"),
                ] {
                    let found = cli.diagnostics(mode, &source, 1);
                    assert_eq!(found.len(), 2, "{source} {found:?}");
                    for rule in ["call-type", "undeclared"] {
                        let only = cli.lint(&[mode, &["--rules", rule]].concat(), &source, error(rule));
                        assert!(found.contains(&only["diagnostics"][0]));
                    }
                    cli.lint(&[mode, &["--skip", "call-type"]].concat(), &source, error("undeclared"));
                    cli.lint(&[mode, &["--allow", "missing"]].concat(), &source, error("call-type"));
                }
            }
        }
    }
}

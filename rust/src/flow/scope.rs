use memchr::memmem;

use super::dead::{dead_code, names_a_type};
use super::decls::{
    control_heads, further_declarations, loop_scope_declarations, parameter_declarations, semantic_types,
};
use super::lambda::{lambda_definitions, lambda_scope_declarations, lambda_shadows};
use super::offsets::{bisect_right, call_at, own_name, paren_end, skip_space, skip_space_back};
use super::statement::Flow;
use super::tables::{tables, Body};
use super::words::word_index;
use crate::api::{is_host_enumerator, is_key_name};
use crate::base::opinion::{are_in_one_block, is_undeclared};
use crate::base::{
    brace_scopes, byte_at, char_at, char_before, declaration_type, has_entry_point, identifiers, is_word_char,
    whole_declarations, word_start, Finding, HashMap, HashSet, ScopeKind, Shared, State, Unit, FLOW_DEPTH_MAX,
    KEYWORDS, NOT_A_TYPE, PARAM_DECL,
};
use crate::names::{any_enum_names, in_open_arm, name_role, name_sites, Role};

// The derived order decides which of several events at one offset comes first.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Close,
    Declare,
    Open,
}

type Event<'t> = (usize, u8, Kind, &'t str, usize);

const BEFORE_USES: u8 = 0;
const DECLARATIONS: u8 = 1;
const USES: u8 = 2;
const AFTER_USES: u8 = 3;

struct StatementHead<'t> {
    name: &'t str,
    start: usize,
    end: usize,
}

struct Rebound<'u> {
    unit: &'u Unit,
    head: usize,
    end: usize,
    modelled: HashSet<usize>,
    sites: Option<HashMap<&'u str, Vec<usize>>>,
    first: HashMap<&'u str, usize>,
}

impl<'u> Rebound<'u> {
    fn is_possible(&mut self, name: &'u str, at: usize) -> bool {
        if let Some(&first) = self.first.get(name) {
            return first <= at;
        }
        let sites = self.sites.get_or_insert_with(|| name_sites(&self.unit.text, self.head, self.end));
        let first = sites
            .get(name)
            .into_iter()
            .flatten()
            .copied()
            .find(|site| !self.modelled.contains(site) && name_role(self.unit, *site, name.len()) == Role::Binding)
            .unwrap_or(self.end);
        self.first.insert(name, first);
        first <= at
    }
}

fn reads_enumerator(rule: &Scope, name: &str, at: usize) -> bool {
    let text = rule.unit.text.as_str();
    if !dead_code(rule.unit, rule.state).checks_types(at) {
        return is_host_enumerator(name) || is_key_name(name);
    }
    if !is_host_enumerator(name) || is_key_name(name) {
        return false;
    }
    let after = &text[skip_space(text, at + name.len(), text.len())..];
    let before = &text[..skip_space_back(text, at)];
    let compares = ["==", "<=", ">=", "!="].iter().any(|op| after.starts_with(op));
    let operator = after.trim_start_matches(['+', '-', '*', '/', '%', '&', '|', '^', '<', '>']);
    let assigns = !compares && operator.starts_with('=') && after.len() - operator.len() < 3;
    let used_as_object =
        after.starts_with(['.', '[', '(']) || ["->", "++", "--"].iter().any(|op| after.starts_with(op));
    !assigns && !used_as_object && !before.ends_with("++") && !before.ends_with("--")
}

fn imports_names(text: &str) -> bool {
    let using = memmem::find_iter(text.as_bytes(), "namespace").any(|at| {
        let before = skip_space_back(text, at);
        before < at
            && !char_at(text, at + "namespace".len()).is_some_and(is_word_char)
            && text[..before].ends_with("using")
            && !char_before(text, before - "using".len()).is_some_and(is_word_char)
    });
    using
        || memmem::find_iter(text.as_bytes(), "import").any(|at| {
            let line = text[..at].trim_end_matches([' ', '\t']);
            (line.is_empty() || line.ends_with('\n')) && !char_at(text, at + "import".len()).is_some_and(is_word_char)
        })
}

struct Scope<'u> {
    unit: &'u Unit,
    state: &'u State,
    locals: Vec<(usize, &'u str)>,
    members: HashSet<&'u str>,
    outer: HashSet<&'u str>,
    judge_order: bool,
    lambda_params: HashMap<(usize, &'u str), (usize, usize)>,
    out: Vec<Finding>,
}

pub fn rule_scope(unit: &Unit, state: &State) -> Vec<Finding> {
    let tables = tables(unit, state);
    let types = semantic_types(&unit.text);
    let mut locals = Vec::new();
    for decl in whole_declarations(&unit.text) {
        if !declaration_type(&decl, |kind| types.contains(kind)) || KEYWORDS.contains(&decl["name"]) {
            continue;
        }
        if let Some((a, b)) = decl.name_span("name") {
            locals.push((a, &unit.text[a..b]));
        }
        locals.extend(further_declarations(&unit.text, decl.end()).into_iter().map(|(name, at)| (at, name)));
    }
    locals.sort_unstable();
    let in_body = |at| {
        let k = bisect_right(&tables.bodies, at, |body| body.start);
        k > 0 && at < tables.bodies[k - 1].end
    };
    let mut outer: HashSet<&str> = locals.iter().filter(|&&(at, _)| !in_body(at)).map(|&(_, name)| name).collect();
    outer.extend(any_enum_names(&unit.text));
    let mut members: HashSet<&str> = tables.members.values().flatten().map(String::as_str).collect();
    let local_types =
        brace_scopes(&unit.text).into_iter().filter(|scope| scope.kind == ScopeKind::Type && in_body(scope.open));
    members
        .extend(local_types.flat_map(|scope| identifiers(&unit.text, scope.open, scope.close)).map(|word| word.text));
    let mut rule = Scope {
        unit,
        state,
        locals,
        members,
        outer,
        judge_order: !imports_names(&unit.text),
        lambda_params: lambda_parameters(unit),
        out: Vec::new(),
    };
    let mut around: Vec<usize> = Vec::new();
    for body in &tables.bodies {
        while around.pop_if(|end| *end < body.head).is_some() {}
        // Every body is walked with all bodies in it.
        if around.len() < FLOW_DEPTH_MAX {
            rule.check(body);
        }
        around.push(body.end);
    }
    rule.out
}

fn lambda_parameters(unit: &Unit) -> HashMap<(usize, &str), (usize, usize)> {
    let mut out = HashMap::default();
    for lambda in lambda_definitions(&unit.text, 0, unit.text.len()) {
        let place = if lambda.generic { lambda.start.saturating_sub(1) } else { lambda.body + 1 };
        for (start, end) in lambda.params.iter().map(|param| param.name) {
            out.insert((lambda.body, &unit.text[start..end]), (start, place));
        }
    }
    out
}

impl<'u> Scope<'u> {
    fn is_global(&self, name: &str) -> bool {
        self.members.contains(name)
            || self.state.file_scope.contains_key(name)
            || semantic_types(&self.unit.text).contains(name)
            || self.state.api.contains(name)
            || self.heads_a_type(name)
    }

    fn heads_a_type(&self, name: &str) -> bool {
        let text = self.unit.text.as_str();
        word_index(&self.unit.text).sites(name).any(|at| {
            let before = text[..at].trim_end();
            matches!(&before[word_start(before, before.len())..], "struct" | "class" | "enum" | "union" | "using")
        })
    }

    fn place(&self, at: usize) -> (&'u Shared<str>, usize) {
        self.unit.at(self.unit.line_of(at))
    }

    fn report(&mut self, at: usize, message: String) {
        let (file, line) = self.place(at);
        self.out.push(Finding::new("scope", file, line, message));
    }

    /// The file that includes this one can declare the name in front of it.
    fn report_unknown(&mut self, at: usize, message: String) {
        self.report(at, message);
        if let Some(last) = self.out.last_mut() {
            last.advisory = !has_entry_point(self.unit);
        }
    }

    fn check(&mut self, body: &Body) {
        let (unit, text) = (self.unit, self.unit.text.as_str());
        let (start, end) = (body.start, body.end);
        let types = semantic_types(&unit.text);
        let params = parameter_declarations(text, body.head, &body.name);
        let mut scoped = loop_scope_declarations(&unit.text, start + 1, end, Some(types));
        scoped.extend(lambda_scope_declarations(&unit.text, start + 1, end));
        let locals = &self.locals;
        let locals =
            &locals[locals.partition_point(|&(at, _)| at <= start)..locals.partition_point(|&(at, _)| at < end)];

        let flow = Flow::new(&unit.text);
        let mut modelled: HashSet<usize> = HashSet::default();
        let mut heads: Vec<StatementHead> = Vec::new();
        for head in control_heads(&unit.text, start + 1, end, false) {
            let Some(decl) = PARAM_DECL.match_at(text, head.end).filter(|decl| !NOT_A_TYPE.contains(&decl["type"]))
            else {
                continue;
            };
            if let Some((a, b)) = decl.name_span("name") {
                let stop = flow.statement(head.start, end, 0, false).next;
                heads.push(StatementHead { name: &text[a..b], start: head.start, end: stop });
                modelled.insert(a);
            }
        }

        let mut decl_at: HashMap<usize, &str> = HashMap::default();
        let declared = params.iter().map(|&(name, at)| (at, name)).chain(locals.iter().copied());
        for (at, name) in declared.chain(scoped.iter().map(|decl| (decl.name.0, &text[decl.name.0..decl.name.1]))) {
            modelled.insert(at);
            if start < at && at < end {
                decl_at.insert(at, name);
            }
        }

        let mut events: Vec<Event> = Vec::new();
        // Init-captures bind at the body brace, not while their right-hand sides are evaluated.
        let mut delayed: HashMap<usize, usize> = HashMap::default();
        for decl in &scoped {
            if decl.opened > decl.name.0 {
                delayed.insert(decl.name.0, decl.opened);
                continue;
            }
            events.push((decl.opened, BEFORE_USES, Kind::Open, "", 0));
            events.push((decl.closed - 1, AFTER_USES, Kind::Close, "", 0));
        }
        for (&at, &name) in &decl_at {
            events.push((delayed.get(&at).copied().unwrap_or(at), DECLARATIONS, Kind::Declare, name, at));
        }
        for brace in memchr::memchr2_iter(b'{', b'}', &text.as_bytes()[start + 1..end]).map(|i| start + 1 + i) {
            let kind = if byte_at(text, brace) == b'{' { Kind::Open } else { Kind::Close };
            events.push((brace, BEFORE_USES, kind, "", 0));
        }
        events.sort_unstable();

        let mut later: HashMap<&str, Vec<(usize, usize)>> = HashMap::default();
        let mut openers = vec![start];
        for &(at, _, kind, name, declared) in &events {
            match kind {
                Kind::Open => openers.push(at),
                Kind::Close if openers.len() > 1 => drop(openers.pop()),
                Kind::Close => {}
                Kind::Declare => later.entry(name).or_default().push((declared, *openers.last().unwrap_or(&start))),
            }
        }

        let rebound = Rebound { unit, head: body.head, end, modelled, sites: None, first: HashMap::default() };
        let mut walk = Walk {
            text,
            start,
            root: params,
            heads,
            decl_at,
            init_captures: delayed.into_keys().collect(),
            later,
            rebound,
            visible: HashMap::default(),
            scopes: vec![Vec::new()],
            openers: vec![start],
            expired: HashMap::default(),
            reported: HashSet::default(),
        };
        walk.enter_parameters();
        let mut events = events.into_iter().peekable();
        for ident in identifiers(text, start + 1, end) {
            let at = ident.start;
            while let Some(event) = events.next_if(|event| (event.0, event.1) < (at, USES)) {
                walk.step(self, event);
            }
            walk.use_name(self, ident.text, at);
        }
        for event in events {
            walk.step(self, event);
        }
    }
}

struct Walk<'u> {
    text: &'u str,
    start: usize,
    root: Vec<(&'u str, usize)>,
    heads: Vec<StatementHead<'u>>,
    decl_at: HashMap<usize, &'u str>,
    init_captures: HashSet<usize>,
    later: HashMap<&'u str, Vec<(usize, usize)>>,
    rebound: Rebound<'u>,
    visible: HashMap<&'u str, usize>,
    scopes: Vec<Vec<(&'u str, usize)>>,
    openers: Vec<usize>,
    expired: HashMap<&'u str, (usize, usize)>,
    reported: HashSet<(Shared<str>, usize, &'u str)>,
}

impl<'u> Walk<'u> {
    fn enter_parameters(&mut self) {
        let mut places: HashMap<&str, usize> = HashMap::default();
        for (name, at) in std::mem::take(&mut self.root) {
            // The last parameter of a name is the one a redeclaration refers to.
            if let Some(&known) = places.get(name) {
                self.scopes[0][known].1 = at;
            } else {
                places.insert(name, self.scopes[0].len());
                self.bind(name, at);
            }
        }
    }

    fn bind(&mut self, name: &'u str, at: usize) {
        *self.visible.entry(name).or_default() += 1;
        if let Some(scope) = self.scopes.last_mut() {
            scope.push((name, at));
        }
    }

    fn is_visible(&self, name: &str) -> bool {
        self.visible.get(name).is_some_and(|&count| count > 0)
    }

    fn step(&mut self, rule: &mut Scope<'u>, (at, _, kind, name, declared): Event<'u>) {
        match kind {
            Kind::Open => {
                self.scopes.push(Vec::new());
                self.openers.push(at);
            }
            Kind::Close => {
                if self.openers.len() > 1 {
                    self.openers.pop();
                }
                if self.scopes.len() > 1 {
                    for (name, declared) in self.scopes.pop().unwrap_or_default() {
                        if let Some(count) = self.visible.get_mut(name) {
                            *count -= 1;
                        }
                        self.expired.insert(name, (declared, at));
                    }
                }
            }
            Kind::Declare => {
                let known = match self.scopes.last() {
                    Some(scope) if self.is_visible(name) => {
                        scope.iter().rfind(|(known, _)| *known == name).map(|k| k.1)
                    }
                    _ => None,
                };
                let repeated = |at: usize| {
                    call_at(self.text, at + name.len()).is_some_and(|open| {
                        paren_end(self.text, open) == skip_space(self.text, open, self.text.len())
                            || names_a_type(self.text, open - 1)
                    })
                };
                if known.is_some_and(|first| repeated(first) && repeated(declared)) {
                    return;
                }
                let is_init = |at: &usize| self.init_captures.contains(at);
                let parameter = || {
                    let &(first, place) = rule.lambda_params.get(&(*self.openers.last()?, name))?;
                    dead_code(rule.unit, rule.state).checks_types(place).then_some(first)
                };
                let first = parameter().or(known.filter(|first| !is_init(first))).filter(|_| !is_init(&declared));
                let first = first.filter(|&first| are_in_one_block(rule.unit, first, declared));
                if let Some(first) = first {
                    let (file, line) = rule.place(first);
                    rule.report(declared, format!("`{name}` is already declared in this block at {file}:{line}"));
                } else {
                    self.bind(name, declared);
                }
            }
        }
    }

    fn use_name(&mut self, rule: &mut Scope<'u>, name: &'u str, at: usize) {
        if self.is_visible(name)
            || KEYWORDS.contains(name)
            || self.decl_at.contains_key(&at)
            || !own_name(self.text, at, at + name.len())
        {
            return;
        }
        match self.expired.get(name).copied() {
            None => self.used_before(rule, name, at),
            Some((declared, closed)) => {
                let in_head = |head: &StatementHead| head.name == name && head.start <= at && at < head.end;
                if rule.is_global(name)
                    || reads_enumerator(rule, name, at)
                    || rule.outer.contains(name)
                    || self.heads.iter().any(in_head)
                    || !dead_code(rule.unit, rule.state).looks_up_names(at)
                {
                    return;
                }
                let (file, line) = rule.place(at);
                let key = (Shared::clone(file), line, name);
                if self.reported.contains(&key)
                    || name_role(rule.unit, at, name.len()) == Role::Label
                    || self.rebound.is_possible(name, at)
                    || !is_undeclared(rule.unit, at)
                {
                    return;
                }
                self.reported.insert(key);
                let ((first_file, first_line), (close_file, close_line)) = (rule.place(declared), rule.place(closed));
                let message = format!(
                    "`{name}` is out of scope here; it was declared at {first_file}:{first_line} and its block ended at \
                     {close_file}:{close_line}"
                );
                rule.report_unknown(at, message);
            }
        }
    }

    fn used_before(&mut self, rule: &mut Scope<'u>, name: &'u str, at: usize) {
        if !rule.judge_order {
            return;
        }
        let block = *self.openers.last().unwrap_or(&self.start);
        let found = self.later.get(name).and_then(|all| all.iter().find(|&&(d, opened)| d > at && opened == block));
        let Some(&(declared, _)) = found else {
            return;
        };
        if self.heads.iter().any(|head| head.name == name && head.start <= at && at < head.end)
            || rule.outer.contains(name)
            || rule.state.macros.contains(name)
            || rule.is_global(name)
            || reads_enumerator(rule, name, at)
            || !dead_code(rule.unit, rule.state).looks_up_names(at)
            || in_open_arm(rule.unit, at)
        {
            return;
        }
        let (file, line) = rule.place(at);
        let key = (Shared::clone(file), line, name);
        if self.reported.contains(&key)
            || lambda_shadows(&rule.unit.text, name, at, false)
            || name_role(rule.unit, at, name.len()) == Role::Label
            || self.rebound.is_possible(name, at)
            || !is_undeclared(rule.unit, at)
        {
            return;
        }
        self.reported.insert(key);
        let (file, line) = rule.place(declared);
        rule.report_unknown(
            at,
            format!("undefined symbol '{name}' - it is declared later in this block, at {file}:{line}"),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_names_in_a_lambda() {
        let found = |text: &str| {
            let unit = Unit::new(text, "x.em").unwrap();
            rule_scope(&unit, &State::default()).len()
        };
        for (head, body, count) in [
            ("[x = 1]()", "int32 x = 2;", 0),
            ("[x = 1]()", "int32 x = 2; int32 x = 3;", 1),
            ("[x = 1](int32 x)", "", 0),
            ("[x = 1](int32 x)", "int32 x = 2;", 1),
            ("[x = 1](int32 y)", "int32 y = 2;", 1),
            ("[x = 1](int32 y)", "{ int32 y = 2; }", 0),
            ("[x = 1](auto y)", "int32 y = 2;", 1),
            ("[](int32 y)", "int32 y = 2;", 1),
            ("[](auto x) { auto k = [](auto y)", "int32 y = 2; };", 0),
        ] {
            assert_eq!(found(&format!("void g() {{ auto h = {head} {{ {body} }}; }}")), count, "{head} {body}");
        }
    }

    #[test]
    fn scopes_that_touch() {
        for text in [
            "void g() { for (int32 i = 0; i < 3; ++i) { }for (int32 i = 0; i < 3; ++i) { } }",
            "void g(int32 k) { for (int32 i = 0; i < 3; ++i) k += i;for (int32 i = 0; i < 3; ++i) k += i; }",
            "void g() { try { }catch (int32 e) { }catch (bool e) { } }",
            "struct S { int32 n = 1; }; void g(S* p) { int32 n = 2; std::optional<int32> k = p->\n n; }",
        ] {
            let unit = Unit::new(text, "x.em").unwrap();
            assert_eq!(rule_scope(&unit, &State::default()).len(), 0, "{text}");
        }
    }

    #[test]
    fn imports() {
        assert!(imports_names("using  namespace std;"));
        assert!(imports_names("int32 a;\n\t import x;"));
        assert!(!imports_names("namespace a { }\nusing std::namespaces;\nint32 import;"));
        assert!(!imports_names("xusing namespace a;\nimported b;"));
    }
}

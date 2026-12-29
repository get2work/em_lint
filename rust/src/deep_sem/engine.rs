use std::borrow::Cow;
use std::collections::BTreeSet;
use std::rc::Rc;

use crate::api::{angle_end, found_as_method, is_host_enumerator, range_intersects};
use crate::base::opinion::is_received_by;
use crate::base::{
    byte_at, char_before, char_count, identifiers, is_word_char, slice, trim_space, trim_space_end, trim_space_start,
    HashMap, HashSet, KEYWORDS, NOT_A_STATEMENT_HEAD, UNEVALUATED,
};
use crate::deep_expr::{
    deep_infer, deep_instantiate, deep_rank, deep_split, deep_static_assert, deep_validate_instance, dexpr_member,
    dexpr_tokens, Deduced, Ranked,
};
use crate::flow::{first_word, matching_bracket, own_name, skip_space, statement_tail, word_here};
use crate::names::in_assigned_index;

use super::decl::{
    ds_alias, ds_bad_return, ds_decl, ds_opaque_name, ds_signature, ds_type, ds_value, is_lower_name, is_number,
    is_numeric, longer, word_among,
};
use super::index::Model;
use super::log::Log;
use super::scan::{
    before_assignment, before_equals, before_initializer, before_opener, binary, call_of_name, const_integer, control,
    count_word, find_name, has_binding, has_using_namespace, has_word, if_constexpr, integer_initializer,
    is_member_chain, label, lambda, last_name, member, pointer_declarator, ref_lambda, replace_words, single_colon,
    vector_of_name,
};
use super::scope::{ExprEnv, Layer, Scope, Types, Unshadowed};
use super::types::{Aliases, DFunction, DMatch, DValue, Env, Ty};

const EXPRESSION_LIMIT: usize = 8192;

#[derive(PartialEq, Eq, Hash)]
struct Call {
    group: Vec<Rc<DFunction>>,
    args: Vec<DValue>,
    explicit: Vec<Ty>,
}

type BodyKey = (usize, Rc<[(Ty, Ty)]>);
type Returned = Option<(DValue, (usize, usize))>;

pub(super) struct Semantics<'m, 'u> {
    model: &'m Model<'u>,
    pub log: Log<'u>,
    hidden_types: Vec<Ty>,
    lambda_starts: HashMap<usize, usize>,
    constants: std::collections::HashMap<Ty, i128>,
    no_constants: std::collections::HashMap<Ty, i128>,
    bare: HashMap<&'m str, usize>,
    calls: HashMap<Call, Option<DMatch>>,
    results: HashMap<BodyKey, DValue>,
    active: HashSet<BodyKey>,
    pub work: i64,
    pub body_budget: i64,
    pub instantiations: usize,
}

impl<'m, 'u> Semantics<'m, 'u> {
    pub fn new(model: &'m Model<'u>, log: Log<'u>) -> Self {
        let aliases = model.aliases.borrow();
        Semantics {
            model,
            log,
            hidden_types: aliases.keys().filter(|name| model.canonical.contains(*name)).cloned().collect(),
            lambda_starts: HashMap::default(),
            constants: Default::default(),
            no_constants: Default::default(),
            bare: HashMap::default(),
            calls: HashMap::default(),
            results: HashMap::default(),
            active: HashSet::default(),
            work: 200_000,
            body_budget: 4_000_000,
            instantiations: 1024,
        }
    }

    pub fn run(&mut self) {
        let model = self.model;
        for &(start, end) in &model.initializers {
            let (mut env, mut aliases) = (Layer::root(&model.globals), Layer::root(&model.aliases));
            self.statement(start, end, &mut env, &mut aliases, &mut Vec::new(), "");
        }
        for func in model.functions.values().flat_map(|groups| groups.values()).flatten() {
            if func.templates.is_empty() && model.starts.contains_key(&func.offset) {
                self.body(&DMatch::plain(func), func.offset, None);
            }
        }
        if self.bare.is_empty() {
            return;
        }
        for found in identifiers(model.text, 0, model.text.len()) {
            if self.bare.get(found.text).is_some_and(|&at| at != found.start) {
                self.bare.remove(found.text);
            }
        }
        for (name, at) in std::mem::take(&mut self.bare) {
            self.log.emit(at, "inference", format!("undeclared identifier `{name}` in return expression"));
        }
    }

    fn is_out_of_steps(&mut self) -> bool {
        let is_out = self.work <= 0;
        if is_out {
            self.log.limit("step limit");
        }
        is_out
    }

    fn is_out_of_bodies(&mut self, is_template: bool) -> bool {
        let reached = if self.body_budget < 0 {
            "body limit"
        } else if is_template && self.log.report.instantiated >= self.instantiations {
            "instantiation limit"
        } else {
            return false;
        };
        self.log.limit(reached);
        true
    }

    fn candidates(&self, name: &str, pos: usize) -> Vec<Rc<DFunction>> {
        let Some(groups) = self.model.functions.get(name) else {
            return Vec::new();
        };
        let earlier = groups.values().any(|group| group[0].offset <= pos);
        let mut out = Vec::with_capacity(groups.len());
        for group in groups.values() {
            let mut visible = group.iter().filter(|func| !earlier || func.offset <= pos);
            let Some(first) = visible.next() else {
                continue;
            };
            let minimum = visible.map(|func| func.minimum).fold(first.minimum, usize::min);
            let func = group.iter().find(|func| self.model.starts.contains_key(&func.offset)).unwrap_or(first);
            if func.minimum == minimum && func.defaults == first.defaults {
                out.push(Rc::clone(func));
                continue;
            }
            out.push(Rc::new(DFunction {
                name: func.name.clone(),
                params: Rc::clone(&func.params),
                names: Rc::clone(&func.names),
                result: func.result.clone(),
                minimum,
                variadic: func.variadic,
                templates: Rc::clone(&func.templates),
                defaults: Rc::clone(&first.defaults),
                body: func.body,
                offset: func.offset,
            }));
        }
        out
    }

    fn is_impossible(&self, matched: &DMatch, args: &[DValue]) -> bool {
        let structs = &self.model.structs;
        args.iter().zip(matched.params.iter()).any(|(arg, param)| {
            let (lhs, rhs) = (ds_value(param, false).kind, &arg.kind);
            if lhs == *rhs {
                return false;
            }
            if (structs.contains_key(&lhs) || structs.contains_key(rhs)) && !lhs.contains('<') && !rhs.contains('<') {
                return true;
            }
            is_string(&lhs)
                && is_numeric(rhs)
                && (arg.lvalue || !matches!(rhs.as_str(), "int32" | "uint32" | "int64" | "uint64"))
        })
    }

    fn resolve(&mut self, pos: usize, name: &str, args: &[DValue], explicit: &[Ty], only_templates: bool) -> DValue {
        let model = self.model;
        if model.invalid.contains(name) {
            return DValue::rejected();
        }
        let count = args.len();
        let taken = |ranges: &[_]| ranges.iter().any(|&range| range_intersects((count, Some(count)), range));
        let groups = match model.functions.get(name) {
            Some(groups)
                if !model.blocked.contains(name) && !model.api_ranges.get(name).is_some_and(|ranges| taken(ranges)) =>
            {
                groups
            }
            _ => return self.log.skip(pos, "external or incomplete overload set"),
        };
        if count > 128 || explicit.len() > 32 || groups.len() > 64 || self.is_out_of_steps() {
            return self.log.skip(pos, "call budget");
        }
        if explicit.iter().any(|kind| kind.is_empty()) || args.iter().any(is_unusable) {
            return self.log.skip(pos, "unknown argument");
        }
        let templates_only = !explicit.is_empty() || only_templates;
        let mut group = self.candidates(name, pos);
        group.retain(|func| !templates_only || !func.templates.is_empty());
        if group.is_empty() {
            return self.log.skip(pos, "no visible template");
        }
        if !templates_only && !group.iter().any(|func| func.takes(count)) {
            group.retain(|func| !func.templates.is_empty());
            let later = self.candidates(name, model.text.len());
            group.extend(later.into_iter().filter(|func| func.templates.is_empty()));
        }
        self.select(pos, name, args.to_vec(), explicit.to_vec(), group, false)
    }

    fn select(
        &mut self,
        pos: usize,
        name: &str,
        args: Vec<DValue>,
        explicit: Vec<Ty>,
        group: Vec<Rc<DFunction>>,
        local: bool,
    ) -> DValue {
        let model = self.model;
        let call = Call { group, args, explicit };
        let matched = match self.calls.get(&call) {
            Some(matched) => matched.clone(),
            None => {
                self.work -= 1 + (call.group.len() * call.args.len().max(1)) as i64;
                let matched = self.rank(&call);
                self.log.report.resolved += usize::from(matched.is_some());
                self.calls.insert(call, matched.clone());
                matched
            }
        };
        let Some(matched) = matched else {
            return self.log.skip(pos, "uncertain conversions or ranking");
        };
        if self.log.discarded > 0 || !matched.func.templates.is_empty() && in_assigned_index(model.unit, pos) {
            return declared_result(&matched);
        }
        if !local && !model.specializations.is_empty() {
            let types = matched.bindings.iter().map(|(_, kind)| kind.clone()).collect();
            if let Some(special) = model.specializations.get(&(Ty::from(name), types)) {
                if special.params != matched.params || special.result != matched.result {
                    return self.log.skip(pos, "specialization mismatch");
                }
                return self.body(&DMatch::plain(special), pos, None);
            }
        }
        if matched.func.templates.is_empty() && !matched.result.contains("auto") {
            return ds_value(&matched.result, false);
        }
        self.body(&matched, pos, None)
    }

    fn rank(&self, call: &Call) -> Option<DMatch> {
        let mut matches = Vec::new();
        for func in call.group.iter().filter(|func| func.takes(call.args.len())) {
            if func.templates.is_empty() {
                matches.push(DMatch::plain(func));
                continue;
            }
            match deep_instantiate(func, &call.args, &call.explicit) {
                Deduced::Unknown(_) => return None,
                Deduced::Ok(matched) => matches.push(matched),
                Deduced::NoMatch(_) => {}
            }
        }
        matches.retain(|matched| !self.is_impossible(matched, &call.args));
        match deep_rank(&matches, &call.args) {
            Ranked::Ok(best) if !matches.is_empty() => Some(matches.swap_remove(best)),
            _ => None,
        }
    }

    fn member(&mut self, pos: usize, value: DValue, op: &str, field: &str) -> DValue {
        if value.kind.is_empty() {
            return value;
        }
        let structs = &self.model.structs;
        let mut value = value;
        if let Some(object) = value.kind.strip_suffix('*').filter(|_| op == "->") {
            value = ds_value(&Ty::from(object), true);
        } else if value.kind.ends_with('*') || op == "->" {
            return self.log.skip(pos, "unsupported member operator");
        }
        let kind = &value.kind;
        let fields = structs.get(kind);
        if let Some(declared) = fields.and_then(|fields| fields.get(field)) {
            let result = ds_value(declared, value.lvalue);
            if value.konst && !declared.ends_with('&') {
                return DValue::new(result.kind, result.lvalue, true);
            }
            return result;
        }
        if found_as_method(field) {
            return self.log.skip(pos, "possible free function");
        }
        if fields.is_some() || is_numeric(kind) || *kind == "std::nullptr_t" {
            if !self.log.in_template && !is_received_by(self.log.unit, pos, kind, true) {
                return self.log.skip(pos, "unconfirmed member");
            }
            self.log.emit(pos, "inference", format!("no member `{field}` on type `{kind}`"));
            return DValue::unknown();
        }
        self.log.skip(pos, "unmodelled member")
    }

    fn expr_scope<'a>(&self, source: &str, env: &dyn Env, aliases: &'a Types<'a>) -> Option<(String, Unshadowed<'a>)> {
        let canonical = &self.model.canonical;
        let mut hidden = self.hidden_types.clone();
        hidden.extend(aliases.local_names().filter(|name| canonical.contains(*name)).cloned());
        if hidden.is_empty() {
            return None;
        }
        let mut scope = Unshadowed { outer: aliases, hidden, renamed: Vec::new() };
        let Some(found) = dexpr_tokens(source) else {
            return Some((String::new(), scope));
        };
        let (mut out, mut last) = (String::with_capacity(source.len() + 16), 0);
        let mut keys: Vec<(&str, String)> = Vec::new();
        for (i, &at) in found.starts.iter().enumerate() {
            let name = found.tokens[i];
            if !scope.hidden.iter().any(|hidden| hidden.as_str() == name)
                || env.has(name)
                || i > 0 && matches!(found.tokens[i - 1], "." | "->" | "::")
            {
                continue;
            }
            let place = keys.iter().position(|(own, _)| *own == name).unwrap_or_else(|| {
                let mut key = format!("__deep_type_{i}");
                while env.has(&key)
                    || scope.alias(&key).is_some()
                    || self.model.known.contains(key.as_str())
                    || source.contains(&key)
                {
                    key.push('_');
                }
                scope.renamed.push((key.clone(), aliases.alias(name).unwrap_or_default()));
                keys.push((name, key));
                keys.len() - 1
            });
            out.push_str(&source[last..at]);
            out.push_str(&keys[place].1);
            last = at + name.len();
        }
        out.push_str(&source[last..]);
        Some((out, scope))
    }

    fn expr(&mut self, start: usize, end: usize, env: &Scope, aliases: &Types, depth: usize) -> DValue {
        let model = self.model;
        let (text, raw) = (model.text, model.raw);
        let start = skip_space(text, start, end);
        if depth > 16 || longer(slice(raw, start, end), EXPRESSION_LIMIT) || self.is_out_of_steps() {
            return self.log.skip(start, "expression budget");
        }
        self.work -= 1;
        if start >= end {
            return DValue::unknown();
        }
        if model.marks.blocks_expression(start, end) {
            return self.log.skip(start, "unsupported expression");
        }
        let mut scope = ExprEnv { outer: env, reduced: Vec::new() };
        let (mut rendered, mut last, mut at) = (String::new(), start, start);
        while let Some((name_at, name_end)) = find_name(text, at, end) {
            at = name_end;
            if name_at > start && char_before(text, name_at).is_some_and(is_word_char)
                || !own_name(text, name_at, name_end)
            {
                continue;
            }
            let name = &text[name_at..name_end];
            let mut pos = skip_space(text, at, end);
            if UNEVALUATED.contains(name) && pos < end && byte_at(text, pos) == b'(' {
                if text[pos + 1..matching_bracket(text, pos, b'(', b')', end)].contains('(') {
                    return self.log.skip(name_at, "call in an unevaluated operand");
                }
                continue;
            }
            let is_function = model.functions.contains_key(name);
            let accessed = pos < end && matches!(byte_at(text, pos), b'.' | b'-' | b'[');
            if !is_function && !accessed && self.lambda_starts.is_empty() {
                continue;
            }
            let bound = env.value(name);
            let local = bound.as_ref().and_then(|value| value.lambda.clone());
            let mut value = if local.is_some() || bound.is_none() && is_function {
                if local.is_some() && (pos >= end || byte_at(text, pos) != b'(') {
                    return self.log.skip(name_at, "indirect lambda use");
                }
                let mut explicit = Vec::new();
                let template_id = pos < end && byte_at(text, pos) == b'<';
                if template_id {
                    let Some(stop) = angle_end(&text[start..end], pos - start) else {
                        return self.log.skip(name_at, "unsupported template-id");
                    };
                    let stop = start + stop;
                    let Some(items) = split_list(&text[pos + 1..stop]) else {
                        return self.log.skip(name_at, "unsupported template arguments");
                    };
                    explicit = items.into_iter().map(|item| self.type_of(item, aliases)).collect();
                    pos = skip_space(text, stop + 1, end);
                }
                if pos >= end || byte_at(text, pos) != b'(' {
                    return self.log.skip(name_at, "function as value");
                }
                let stop = matching_bracket(text, pos, b'(', b')', end);
                if stop == end {
                    return self.log.skip(name_at, "incomplete call");
                }
                let Some(items) = split_list(&raw[pos + 1..stop]).filter(|items| items.len() <= 128) else {
                    return self.log.skip(name_at, "unsupported argument list");
                };
                let (mut args, mut cursor) = (Vec::with_capacity(items.len()), pos + 1);
                for item in items {
                    let Some(place) = raw[cursor..stop].find(item) else {
                        return self.log.skip(name_at, "unmapped argument");
                    };
                    let place = cursor + place;
                    cursor = place + item.len();
                    args.push(self.expr(place, cursor, env, aliases, depth + 1));
                }
                at = stop + 1;
                if let Some(func) = local {
                    if self.is_out_of_steps() || args.iter().any(is_unusable) {
                        return self.log.skip(name_at, "unknown lambda argument");
                    }
                    self.select(name_at, name, args, Vec::new(), vec![func], true)
                } else {
                    self.resolve(name_at, name, &args, &explicit, template_id)
                }
            } else if let Some(value) = bound {
                value
            } else {
                continue;
            };
            loop {
                let mut access = member(text, at, end);
                if access.is_none() {
                    let opening = skip_space(text, at, end);
                    let known_vector = opening < end
                        && byte_at(text, opening) == b'['
                        && vector_of_name(&value.kind).is_some_and(|item| model.structs.contains_key(item));
                    if !known_vector {
                        break;
                    }
                    let stop = matching_bracket(text, opening, b'[', b']', end);
                    self.work -= 1 + (char_count(&raw[opening..stop]) / 128) as i64;
                    if self.is_out_of_steps() {
                        return self.log.skip(opening, "expression budget");
                    }
                    if stop == end {
                        break;
                    }
                    access = member(text, stop + 1, end);
                    if access.is_none() {
                        break;
                    }
                    let index = self.expr(opening + 1, stop, env, aliases, depth + 1);
                    value = dexpr_member(&value, "[]", &[index]);
                    if value.kind.is_empty() {
                        value = self.log.skip(opening, "unknown vector index");
                    }
                }
                let Some(access) = access else {
                    break;
                };
                if value.kind.starts_with("std::") && value.kind != "std::nullptr_t" {
                    break;
                }
                if matches!(access.name, "operator" | "template" | "to_bytes" | "from_bytes")
                    || access.name.starts_with("__")
                    || slice(text, skip_space(text, access.end, end), end).starts_with("::")
                {
                    return self.log.skip(name_at, "special member");
                }
                let before = trim_space_end(&text[..access.at]).bytes().next_back();
                if access.op == "." && before == Some(b'.') {
                    break;
                }
                value = self.member(access.name_at, value, access.op, access.name);
                at = access.end;
            }
            if at == name_end {
                continue;
            }
            let mut key = format!("__deep_{name_at}");
            while model.may_hold_keys && (scope.has(&key) || text[start..end].contains(&key)) {
                key.push('_');
            }
            rendered.push_str(&raw[last..name_at]);
            rendered.push_str(&key);
            scope.reduced.push((key, value));
            last = at;
        }
        let rendered = if scope.reduced.is_empty() {
            Cow::Borrowed(&raw[start..end])
        } else {
            rendered.push_str(slice(raw, last, end));
            Cow::Owned(rendered)
        };
        let rendered = trim_space(&rendered);
        if let Some(value) = scope.value(rendered) {
            return match value.decl_ref {
                Some("") | None => value,
                Some(_) => DValue::new(value.kind, value.lvalue, value.konst),
            };
        }
        let known = |name: &str| model.known.contains(name);
        match self.expr_scope(rendered, &scope, aliases) {
            Some((rendered, types)) => {
                let extended = |name: &str| known(name) || types.alias(name).is_some();
                self.infer(start, &rendered, &scope, &types, &extended)
            }
            None if aliases.is_root() => self.infer(start, rendered, &scope, aliases, &known),
            None => {
                let extended = |name: &str| known(name) || aliases.alias(name).is_some();
                self.infer(start, rendered, &scope, aliases, &extended)
            }
        }
    }

    fn infer(
        &mut self,
        start: usize,
        rendered: &str,
        scope: &ExprEnv,
        aliases: &dyn Aliases,
        extended: &dyn Fn(&str) -> bool,
    ) -> DValue {
        let model = self.model;
        let known = |name: &str| model.known.contains(name);
        let mut external = false;
        let mut resolve = |name: &str, args: &[DValue], explicit: &[Ty]| {
            if scope.outer.has(name) || !model.functions.contains_key(name) {
                external = true;
                return DValue::unknown();
            }
            let kinds: Vec<Ty> = explicit.iter().map(|kind| ds_type(kind, aliases, &known)).collect();
            self.resolve(start, name, args, &kinds, false)
        };
        if !model.binary.is_empty() {
            if let Some((left, op, right)) =
                binary(rendered).filter(|(_, op, _)| model.binary.contains(&op.as_bytes()[0]))
            {
                let args = [left, right].map(|operand| deep_infer(operand, scope, &mut resolve, extended));
                if args.iter().any(|arg| model.structs.contains_key(&arg.kind)) {
                    let modelled = |arg: &DValue| model.structs.contains_key(&arg.kind) || is_numeric(&arg.kind);
                    if model.open_operators || !args.iter().all(modelled) {
                        return self.log.skip(start, "incomplete binary operator set");
                    }
                    return self.resolve(start, &format!("operator{op}"), &args, &[], false);
                }
            }
        }
        let inferred = deep_infer(rendered, scope, &mut resolve, extended);
        let kind = ds_type(&inferred.kind, aliases, &known);
        if kind.is_empty() {
            return if external { self.log.skip(start, "unmodelled call") } else { DValue::unknown() };
        }
        let value = ds_value(&kind, inferred.lvalue);
        DValue::new(value.kind, value.lvalue, inferred.konst || value.konst)
    }

    fn type_of(&self, raw: &str, aliases: &dyn Aliases) -> Ty {
        ds_type(raw, aliases, &|name| self.model.known.contains(name))
    }

    fn assign(&mut self, pos: usize, name: &str, dest: &DValue) {
        if dest.konst && is_a_caught_number(&self.log.unit.text, pos, name) {
            self.log.emit(pos, "inference", format!("cannot assign to const `{name}`"));
        }
    }

    fn local_lambda(
        &mut self,
        start: usize,
        end: usize,
        name: &Ty,
        env: &Scope,
        aliases: &Types,
        returns: &mut Vec<Returned>,
    ) -> DValue {
        let model = self.model;
        let text = model.text;
        if self.log.in_template {
            return self.log.skip(start, "unsupported local lambda");
        }
        if let Some(body) = ref_lambda(text, start, end) {
            if matching_bracket(text, body - 1, b'{', b'}', end) + 1 != end {
                return self.log.skip(start, "unsupported lambda initializer");
            }
            let none: Rc<[Ty]> = Rc::from([]);
            let func = Rc::new(DFunction {
                name: name.clone(),
                params: Rc::clone(&none),
                names: Rc::clone(&none),
                result: Ty::of("auto"),
                minimum: 0,
                variadic: false,
                templates: Rc::clone(&none),
                defaults: none,
                body: (body, end - 1),
                offset: start,
            });
            self.lambda_starts.insert(start, body);
            let matched = DMatch::plain(&func);
            self.body(&matched, start, Some((env, aliases)));
            if !self.results.contains_key(&(start, matched.bindings)) {
                return DValue::unknown();
            }
            let nested = count_word(&text[body..end - 1], "return");
            returns.extend(std::iter::repeat_with(|| None).take(nested));
            return DValue::from_lambda(func);
        }
        let Some(found) = lambda(slice(text, start, end)) else {
            return self.log.skip(start, "unsupported local lambda");
        };
        let template = found.types.map_or(String::new(), |types| format!("template{types} "));
        let head = format!("{template}{} {name}", found.result.unwrap_or("auto"));
        let body = (start + found.body.0, start + found.body.1);
        let func = ds_signature(&head, found.args, aliases, &|name| model.known.contains(name), body, start);
        let root = found.root;
        let supported = |func: &DFunction| {
            !func.templates.is_empty()
                && !func.variadic
                && func.names.iter().enumerate().all(|(i, name)| !name.is_empty() && !func.names[..i].contains(name))
                && (func.names.iter().any(|name| *name == root) || is_number(root) || matches!(root, "true" | "false"))
        };
        let Some(func) = func.filter(supported) else {
            return self.log.skip(start, "unsupported local lambda signature or return");
        };
        self.lambda_starts.insert(start, body.0);
        returns.push(None);
        DValue::from_lambda(Rc::new(func))
    }

    fn statement(
        &mut self,
        start: usize,
        end: usize,
        env: &mut Scope,
        aliases: &mut Types,
        returns: &mut Vec<Returned>,
        prefix: &str,
    ) {
        let model = self.model;
        let (text, raw) = (model.text, model.raw);
        let known = |name: &str| model.known.contains(name);
        if longer(slice(raw, start, end), EXPRESSION_LIMIT) {
            let value = self.log.skip(start, "statement budget");
            returns.push(Some((value, (0, 0))));
            return;
        }
        let source = trim_space_end(slice(text, start, end));
        if word_here(text, start, "static_assert") {
            let whole = slice(raw, start, end);
            let constants = if env.is_root() { &self.constants } else { &self.no_constants };
            let holds = match self.expr_scope(whole, env, aliases) {
                Some((whole, types)) => deep_static_assert(&whole, env, &types, &known, constants),
                None => deep_static_assert(whole, env, aliases, &known, constants),
            };
            match holds {
                Some(true) => {}
                Some(false) => self.log.emit(start, "inference", "static assertion failed".to_string()),
                None => {
                    self.log.skip(start, "unsupported static assertion");
                }
            }
            return;
        }
        if source.is_empty() {
            return;
        }
        if let Some(alias) = ds_alias(source, aliases, &known) {
            if let Some((name, kind)) = alias {
                if aliases.is_root() && model.canonical.contains(&name) {
                    self.hidden_types.push(name.clone());
                }
                aliases.set(name, kind);
            }
            let left = before_equals(source);
            if let Some((a, b)) = last_name(left).filter(|&(a, b)| env.is_lambda(&left[a..b])) {
                env.set(Ty::from(&left[a..b]), self.log.skip(start, "lambda hidden by local type"));
            }
            return;
        }
        if word_here(text, start, "using") {
            let name = trim_space(source.rsplit_once("::").map_or(source, |(_, name)| name));
            env.set(Ty::from(name), self.log.skip(start, "local using declaration"));
            return;
        }
        if word_here(text, start, "return") {
            let at = skip_space(text, start + 6, end);
            let value = if at < end { self.expr(at, end, env, aliases, 0) } else { DValue::of(Ty::of("void")) };
            if value.kind.is_empty() && model.closed && !self.log.in_template {
                let name = trim_space(slice(text, at, end));
                if is_lower_name(name)
                    && !env.has(name)
                    && aliases.alias(name).is_none()
                    && !model.is_api(name)
                    && !is_host_enumerator(name)
                    && !(model.input.known)(name)
                    && !known(name)
                    && !KEYWORDS.contains(name)
                    && !model.functions.contains_key(name)
                    && !model.blocked.contains(name)
                {
                    self.bare.insert(name, at);
                }
            }
            returns.push(Some((value, (at, end))));
            return;
        }
        let pieces = if prefix.is_empty() && source.contains(',') {
            split_masked(source, slice(raw, start, start + source.len())).unwrap_or_default()
        } else {
            Vec::new()
        };
        if pieces.len() > 1 {
            let first = trim_space(before_initializer(pieces[0]));
            let (base, first_name) = ds_decl(first, aliases, &known, false);
            if !first_name.is_empty() && !base.is_empty() {
                let shared = first[..first.len() - first_name.len()].trim_end_matches([' ', '*', '&', '\t', '\n']);
                let shared = format!("{shared} ");
                let mut cursor = start;
                for (index, piece) in pieces.iter().enumerate() {
                    let Some(place) = slice(text, cursor, end).find(piece) else {
                        self.log.skip(start, "unmapped declaration");
                        return;
                    };
                    let place = cursor + place;
                    cursor = place + piece.len();
                    self.statement(place, cursor, env, aliases, returns, if index > 0 { &shared } else { " " });
                }
                return;
            }
        }
        let lhs = before_assignment(source);
        let declaration = trim_space_end(before_opener(lhs));
        let declared =
            if prefix.is_empty() { Cow::Borrowed(declaration) } else { Cow::Owned(format!("{prefix}{declaration}")) };
        let (kind, name) = ds_decl(&replace_words(&declared, &["constexpr"], "const"), aliases, &known, false);
        if !name.is_empty() && !kind.is_empty() {
            let rest = trim_space_start(&source[declaration.len()..]);
            let value_at = start + source.len() - rest.len();
            self.declaration(start, end, value_at, (kind, name), rest, env, aliases, returns);
            return;
        }
        let word = first_word(source);
        let is_variable = env.has(word);
        let may_be_type = !is_variable || !env.is_lambda(word) && env.value(word).is_some_and(|it| it.kind.is_empty());
        if may_be_type && !NOT_A_STATEMENT_HEAD.contains(word) {
            let names_code = |name: &&str| env.is_lambda(name) || model.functions.contains_key(*name);
            if let Some(pointer) = pointer_declarator(lhs).filter(names_code).filter(|_| !is_variable) {
                env.set(Ty::from(pointer), self.log.skip(start, "unsupported local declarator"));
                return;
            }
            let hidden = ds_opaque_name(pieces.first().copied().unwrap_or(lhs));
            let hidden = hidden.or_else(|| (!name.is_empty() && env.is_lambda(&name)).then_some(name));
            if let Some(hidden) = hidden {
                env.set(hidden, self.log.skip(start, "unsupported local type"));
                for piece in pieces.iter().skip(1) {
                    let head = before_initializer(piece);
                    if let Some((a, b)) = last_name(head) {
                        env.set(Ty::from(&head[a..b]), DValue::unknown());
                    }
                }
                return;
            }
            let callable = model.functions.contains_key(declaration)
                || model.is_api(declaration)
                || matches!(declaration, "sizeof" | "alignof" | "noexcept" | "decltype");
            if let Some(inner) = call_of_name(lhs).filter(|name| !is_variable && !callable && env.has(name)) {
                env.set(Ty::from(inner), self.log.skip(start, "possible parenthesized declaration"));
                return;
            }
        }
        if lhs.len() < source.len() && is_member_chain(lhs) {
            let equals = start + lhs.len();
            let dest = self.expr(start, equals, env, aliases, 0);
            self.expr(equals + 1, end, env, aliases, 0);
            self.assign(start, trim_space(lhs), &dest);
        } else {
            self.expr(start, end, env, aliases, 0);
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn declaration(
        &mut self,
        start: usize,
        end: usize,
        value_at: usize,
        (kind, name): (Ty, Ty),
        rest: &str,
        env: &mut Scope,
        aliases: &Types,
        returns: &mut Vec<Returned>,
    ) {
        let model = self.model;
        let (text, raw) = (model.text, model.raw);
        if env.is_root() {
            self.constants.remove(&name);
            let number = const_integer(&kind).zip(integer_initializer(trim_space(slice(raw, value_at, end))));
            if let Some(((unsigned, bits), number)) = number {
                let limit = 1i128 << (bits - u32::from(!unsigned));
                let lowest = if unsigned { 0 } else { -limit };
                if lowest <= number && number < limit.min(1 << 63) {
                    self.constants.insert(name.clone(), number);
                }
            }
        }
        if rest.starts_with('[') {
            env.set(name, self.log.skip(start, "array declarator"));
            return;
        }
        if rest.starts_with('(') && (model.functions.contains_key(&name) || env.is_lambda(&name)) {
            env.set(name, self.log.skip(start, "block function declaration"));
            return;
        }
        env.set(name.clone(), DValue::unknown());
        let assigned = rest.starts_with('=');
        let (mut value, mut at) = (DValue::unknown(), value_at);
        if assigned {
            at = skip_space(text, value_at + 1, end);
            if kind == "auto" && !env.is_root() && byte_at(text, at) == b'[' {
                let value = self.local_lambda(at, value_at + rest.len(), &name, env, aliases, returns);
                env.set(name, value);
                return;
            }
        }
        if assigned || rest.starts_with(['(', '{']) {
            value = self.expr(at, end, env, aliases, 0);
        }
        if !has_word(&kind, "auto") {
            env.set(name, ds_value(&kind, true));
            return;
        }
        if value.kind.is_empty() {
            if !value.rejected {
                self.log.skip(start, "undeduced initializer");
            }
            return;
        }
        if value.kind == "void" {
            self.log.emit(start, "inference", format!("cannot initialize `{name}` from void"));
            return;
        }
        let pointer = kind.contains('*');
        if pointer && !value.kind.ends_with('*') {
            self.log.skip(start, "auto pointer deduction");
            return;
        }
        let konst = kind.starts_with("const ") && !pointer || kind.ends_with('&') && value.konst;
        let reference = match kind.len() - kind.trim_end_matches('&').len() {
            0 => "",
            1 => "&",
            _ if kind == "auto&&" && value.lvalue => "&",
            _ => "&&",
        };
        let decayed =
            !reference.is_empty() && !value.lvalue && value.kind.ends_with('*') && slice(raw, at, end).contains('"');
        let bound = if kind.starts_with("const auto*") && !value.kind.starts_with("const ") {
            Ty::from(format!("const {}", value.kind))
        } else {
            value.kind
        };
        env.set(name, DValue::bound(bound, konst, (!decayed).then_some(reference)));
        self.log.report.inferred += 1;
    }

    #[allow(clippy::too_many_arguments)]
    fn walk(
        &mut self,
        start: usize,
        end: usize,
        env: &mut Scope,
        aliases: &mut Types,
        returns: &mut Vec<Returned>,
        depth: usize,
        single: bool,
    ) -> usize {
        let text = self.model.text;
        let unit_text = &self.model.unit.text;
        let mut at = skip_space(text, start, end);
        while at < end {
            self.work -= 1;
            if depth > 32 || self.is_out_of_steps() {
                let value = self.log.skip(at, "statement nesting or work budget");
                returns.push(Some((value, (0, 0))));
                return end;
            }
            if let Some(stop) = label(text, at, end) {
                at = skip_space(text, stop, end);
                continue;
            }
            if word_here(text, at, "case") {
                let value = self.log.skip(at, "complex case label");
                returns.push(Some((value, (0, 0))));
                return end;
            }
            if byte_at(text, at) == b'{' {
                let close = matching_bracket(text, at, b'{', b'}', end);
                self.walk(at + 1, close, &mut env.child(), &mut aliases.child(), returns, depth + 1, false);
                at = close + 1;
            } else if let Some((stop, live)) = if_constexpr(text, at, end) {
                at = self.branch(stop, end, env, aliases, returns, depth, live);
                at = skip_space(text, at, end);
                if word_here(text, at, "else") {
                    at = self.branch(at + 4, end, env, aliases, returns, depth, !live);
                }
            } else if let Some((word, open)) = control(text, at, end) {
                let close = matching_bracket(text, open, b'(', b')', end);
                let (mut scope, mut types) = (env.child(), aliases.child());
                let mut part = skip_space(text, open + 1, close);
                while part < close {
                    let tail = statement_tail(unit_text, part, close);
                    let stop = if byte_at(text, tail - 1) == b';' { tail - 1 } else { tail };
                    let range = if word == "for" { single_colon(slice(text, part, stop)) } else { None };
                    if let Some(colon) = range {
                        for found in identifiers(text, part, part + colon) {
                            scope.set(Ty::from(found.text), DValue::unknown());
                        }
                        self.log.skip(part, "range loop");
                    } else {
                        let caught = last_name(slice(text, part, stop)).filter(|_| word == "catch");
                        if let Some((a, b)) = caught {
                            scope.set(Ty::from(&text[part + a..part + b]), DValue::unknown());
                        }
                        self.statement(part, stop, &mut scope, &mut types, returns, "");
                    }
                    part = skip_space(text, tail, close);
                }
                at = self.walk(close + 1, end, &mut scope.child(), &mut types.child(), returns, depth + 1, true);
                at = skip_space(text, at, end);
                if word == "if" && word_here(text, at, "else") {
                    at = self.walk(at + 4, end, &mut scope, &mut types, returns, depth + 1, true);
                }
            } else if let Some(stop) = word_among(text, at, end, &["defer", "try", "do"]) {
                at = self.walk(stop, end, &mut env.child(), &mut aliases.child(), returns, depth + 1, true);
            } else {
                let tail = statement_tail(unit_text, at, end);
                let stop = if byte_at(text, tail - 1) == b';' { tail - 1 } else { tail };
                self.statement(at, stop, env, aliases, returns, "");
                at = tail;
            }
            if single {
                return at;
            }
            at = skip_space(text, at, end);
        }
        at
    }

    #[allow(clippy::too_many_arguments)]
    fn branch(
        &mut self,
        start: usize,
        end: usize,
        env: &Scope,
        aliases: &Types,
        returns: &mut Vec<Returned>,
        depth: usize,
        live: bool,
    ) -> usize {
        let (mut scope, mut types) = (env.child(), aliases.child());
        if live {
            return self.walk(start, end, &mut scope, &mut types, returns, depth + 1, true);
        }
        self.log.discarded += 1;
        let at = self.walk(start, end, &mut scope, &mut types, &mut Vec::new(), depth + 1, true);
        self.log.discarded -= 1;
        at
    }

    fn start_of(&self, func: &DFunction) -> Option<usize> {
        let starts = [&self.model.starts, &self.lambda_starts];
        starts.iter().find_map(|starts| starts.get(&func.offset)).copied()
    }

    fn body(&mut self, matched: &DMatch, pos: usize, scope: Option<(&Scope, &Types)>) -> DValue {
        let func = &matched.func;
        let key = (func.offset, Rc::clone(&matched.bindings));
        if let Some(result) = self.results.get(&key) {
            return result.clone();
        }
        if self.active.contains(&key) || self.active.len() >= 16 {
            return self.log.skip(pos, "recursive or deep instantiation");
        }
        let Some(start) = self.start_of(func) else {
            return self.log.skip(pos, "body unavailable");
        };
        let is_template = !func.templates.is_empty();
        self.body_budget -= char_count(slice(self.model.raw, func.body.0, func.body.1)) as i64;
        if self.is_out_of_bodies(is_template) || self.is_out_of_steps() {
            return self.log.skip(pos, "body or instantiation budget");
        }
        self.active.insert(key.clone());
        let outer = std::mem::replace(&mut self.log.in_template, is_template);
        let result = self.check_body(matched, pos, start, scope);
        self.log.in_template = outer;
        self.active.remove(&key);
        self.results.insert(key, result.clone());
        result
    }

    fn check_body(&mut self, matched: &DMatch, pos: usize, start: usize, scope: Option<(&Scope, &Types)>) -> DValue {
        let model = self.model;
        let (text, func) = (model.text, &matched.func);
        let end = start + (func.body.1 - func.body.0);
        let is_template = !func.templates.is_empty();
        let result = declared_result(matched);
        if is_template {
            self.log.report.instantiated += 1;
        }
        let code = slice(text, start, end);
        let mut unsafe_places = model.marks.unsafe_places(start, end);
        if unsafe_places.any(|at| is_template || if_constexpr(text, at, end).is_none())
            || model.marks.has_hash(start, end)
            || has_using_namespace(code)
            || has_binding(code)
        {
            self.log.skip(start, "unsupported body or discarded branch");
            return result;
        }
        let (mut env, mut aliases) = match scope {
            Some((env, aliases)) => (env.child(), aliases.child()),
            None => (Layer::body(&model.globals), Layer::body(&model.aliases)),
        };
        for (name, kind) in matched.bindings.iter() {
            aliases.set(name.clone(), kind.clone());
        }
        for (name, kind) in func.names.iter().zip(matched.params.iter()) {
            if !name.is_empty() {
                env.set(name.clone(), ds_value(kind, true));
            }
        }
        let bound = || matched.bindings.iter().map(|(_, kind)| kind.as_str()).collect::<Vec<_>>().join(", ");
        if is_template {
            let errors =
                deep_validate_instance(matched, slice(model.raw, func.body.0, func.body.1), &model.validation_types);
            if !errors.is_empty() {
                for reason in errors {
                    self.log.emit(pos, "template", format!("in `{}<{}>`: {reason}", func.name, bound()));
                }
                return DValue::rejected();
            }
        }
        let mut returns = Vec::new();
        self.walk(start, end, &mut env, &mut aliases, &mut returns, 0, false);
        if !result.kind.is_empty() {
            if is_template && !matched.result.ends_with('&') {
                let is_function = |name: &str| model.functions.contains_key(name);
                for (value, (from, to)) in returns.iter().flatten() {
                    if ds_bad_return(&result.kind, &value.kind, slice(model.raw, *from, *to), &is_function) {
                        let message = format!(
                            "in `{}<{}>`: cannot return `{}` as `{}`",
                            func.name,
                            bound(),
                            value.kind,
                            result.kind
                        );
                        self.log.emit(pos, "template", message);
                        return DValue::rejected();
                    }
                }
            }
            return result;
        }
        if returns.len() != count_word(code, "return") {
            return self.log.skip(start, "unparsed return");
        }
        if matched.result != "auto" || returns.iter().flatten().any(|(value, _)| value.kind.is_empty()) {
            return self.log.skip(start, "undeduced return");
        }
        let mut kinds: BTreeSet<&str> = returns.iter().flatten().map(|(value, _)| value.kind.as_str()).collect();
        if kinds.iter().any(|kind| kind.ends_with('*')) {
            kinds.remove("std::nullptr_t");
            if kinds.len() > 1 && kinds.iter().all(|kind| kind.ends_with('*')) {
                return self.log.skip(start, "several pointer types");
            }
        }
        if kinds.len() > 1 {
            let listed = kinds.into_iter().collect::<Vec<_>>().join(", ");
            let rule = if is_template { "template" } else { "inference" };
            let message = format!("inconsistent auto return types for `{}`: {listed}", func.name);
            self.log.emit(func.offset, rule, message);
            return DValue::rejected();
        }
        self.log.report.inferred += 1;
        DValue::of(kinds.first().copied().unwrap_or("void"))
    }
}

fn declared_result(matched: &DMatch) -> DValue {
    if matched.result.contains("auto") {
        DValue::unknown()
    } else {
        ds_value(&matched.result, false)
    }
}

fn is_string(kind: &str) -> bool {
    matches!(kind, "std::string" | "std::wstring" | "std::string_view")
}

fn is_unusable(arg: &DValue) -> bool {
    arg.kind.is_empty() || arg.kind == "void"
}

fn split_list(text: &str) -> Option<Vec<&str>> {
    if trim_space(text).is_empty() {
        Some(Vec::new())
    } else {
        deep_split(text)
    }
}

// deep_split limits characters, but a masked literal has one digit for every byte.
fn split_masked<'t>(masked: &'t str, raw: &str) -> Option<Vec<&'t str>> {
    if masked.len() <= EXPRESSION_LIMIT {
        return deep_split(masked);
    }
    let (mut narrow, mut places) = (String::with_capacity(masked.len()), Vec::with_capacity(masked.len() + 1));
    for (at, char) in raw.char_indices() {
        let width = if masked.as_bytes()[at].is_ascii() { 1 } else { char.len_utf8() };
        narrow.push_str(&masked[at..at + width]);
        places.extend(at..at + width);
    }
    places.push(masked.len());
    let from = narrow.as_ptr() as usize;
    let pieces = deep_split(&narrow)?.into_iter().map(|piece| {
        let start = piece.as_ptr() as usize - from;
        &masked[places[start]..places[start + piece.len()]]
    });
    Some(pieces.collect())
}

/// The compiler lets `catch (const std::string& e) { e = e; }` pass.
fn is_a_caught_number(text: &str, pos: usize, name: &str) -> bool {
    text[..pos].match_indices("catch").any(|(at, _)| {
        let Some(open) = text[at..pos].find('(').map(|k| at + k) else { return false };
        let close = matching_bracket(text, open, b'(', b')', pos);
        let body = skip_space(text, (close + 1).min(pos), pos);
        let kind = slice(text, open + 1, close).trim_end().strip_suffix(name).unwrap_or("").trim_end();
        let is_inside = byte_at(text, body) == b'{' && matching_bracket(text, body, b'{', b'}', text.len()) > pos;
        is_inside && kind.strip_suffix('&').is_some_and(|kind| is_numeric(kind.replace("const", "").trim()))
    })
}

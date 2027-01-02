use super::{
    Answers, Block, Finding, HashMap, Op, Places, Range, Symbol, BEHIND_RETURN, CLASS_BODY, CONSTRUCTOR, DEAD_ARM,
    DEPTH, FIELD_LAMBDA, FREE, FULL_FUNCTION, GENERIC_LAMBDA_UNUSED, LAMBDA, LOCAL_MEMBER, LOCAL_METHOD, MATCH_ARM,
    METHOD, METHOD_UNUSED, OPEN_ARM, SETTER, UNEVALUATED,
};
use crate::base::{has_entry_point, LocalCheck, Obligation};
use crate::model::Analysis;

struct Selections(HashMap<usize, bool>);

impl Places<'_> {
    fn branch_block(&self, token: usize, arms: &Range<usize>) -> Option<usize> {
        let tokens = self.tokens;
        let open = tokens.count_before(arms.start);
        let close = tokens.partner(open)?;
        (open > 0
            && open < token
            && token < close
            && self.block(open) == Some(Block::Control)
            && tokens.end(open - 1) == arms.start
            && tokens.end(close) == arms.end
            && self.block(tokens.parent(open)?) == Some(Block::Function)
            && self.of(open - 1, DEPTH) == FREE)
            .then_some(open)
    }

    fn selected(&self, branch: usize) -> Option<bool> {
        let known = self.unit.cached(|| {
            let model = Analysis::wait(self.unit).ok().flatten();
            Selections(model.and_then(|m| m.ask(|typer| typer.size_branches())).unwrap_or_default())
        });
        known.0.get(&self.tokens.at(branch)).copied()
    }

    fn discarded_name(&self, branch: usize, token: usize, key: &str) -> bool {
        let t = self.tokens;
        let Some(body) = t.parent(token) else { return false };
        if self.block(body) != Some(Block::Lambda)
            || t.parent(body) != Some(branch)
            || token != body + 1
            || !t.is_name(token)
            || self.sites(t.word(token)).take(2).count() != 1
            || body < 6
            || !t.is(body - 6, Op::OpenBracket)
            || !t.is(body - 5, Op::CloseBracket)
            || !t.is(body - 4, Op::OpenParen)
            || !t.is_word(body - 3, Symbol::AUTO)
            || !t.is_name(body - 2)
            || !t.is(body - 1, Op::CloseParen)
        {
            return false;
        }
        let args = match key {
            "unknown type _" => return t.is_name(token + 1) && t.is(token + 2, Op::Semicolon),
            "unknown namespace or type _" if t.is(token + 1, Op::Scope) && t.is_name(token + 2) => token + 3,
            "undefined function _" => token + 1,
            _ => return false,
        };
        t.is(args, Op::OpenParen)
            && t.is_number(args + 1)
            && t.partner(args) == Some(args + 2)
            && t.is(args + 3, Op::Semicolon)
    }

    fn local_operator(&self, token: usize, mask: u64, arms: &Range<usize>) -> bool {
        let t = self.tokens;
        let Some(class) = t.parent(token) else { return false };
        let Some(arm) = t.parent(class) else { return false };
        if self.block(class) != Some(Block::Type)
            || !t.is_word(token, Symbol::OPERATOR)
            || class < 2
            || !t.is_name(class - 1)
            || !t.is_any_word(class - 2, &[Symbol::CLASS, Symbol::STRUCT])
        {
            return false;
        }
        if mask == FREE | LOCAL_MEMBER | MATCH_ARM {
            return self.block(arm) == Some(Block::Control)
                && t.is(arm.wrapping_sub(1), Op::FatArrow)
                && t.parent(arm).and_then(|up| t.parent(up)).and_then(|up| self.block(up)) == Some(Block::Function);
        }
        mask == FREE | LOCAL_MEMBER | OPEN_ARM
            && self.branch_block(token, arms) == Some(arm)
            && self.selected(arm).is_some()
    }
}

impl Answers {
    pub(super) fn proves_branch(
        &self,
        scopes: &Places,
        finding: &Finding,
        mask: u64,
        arms: &Range<usize>,
        key: &str,
    ) -> bool {
        let &[at] = finding.offsets.as_slice() else { return false };
        if finding.in_instance
            || mask & self.accepted != 0
            || !self.prove(FREE)
            || mask & (OPEN_ARM | DEAD_ARM | MATCH_ARM) == 0
                && !matches!(finding.local, Some(LocalCheck::CommonResult { .. }))
            || !has_entry_point(scopes.unit)
        {
            return false;
        }
        let t = scopes.tokens;
        let token = scopes.token(at);
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at));
        if **file != finding.file || line != finding.line || t.at(token) != at {
            return false;
        }
        let Some(parent) = t.parent(token) else { return false };
        if let Some(LocalCheck::CommonResult { body, at: site }) = finding.local {
            if site as usize != at || finding.rule != "operand" {
                return false;
            }
            let open = if t.is(parent, Op::OpenParen) { t.parent(parent) } else { Some(parent) };
            let Some(open) = open.filter(|&k| t.at(k) == body as usize) else { return false };
            if mask != FREE | BEHIND_RETURN && !scopes.reached_operand(at) {
                return false;
            }
            if scopes.block(open) == Some(Block::Lambda) {
                let Some(class) = t.parent(open) else { return false };
                return scopes.block(class) == Some(Block::Type)
                    && (mask == CLASS_BODY | FIELD_LAMBDA | LAMBDA && t.parent(class).is_none()
                        || mask == FREE | LOCAL_MEMBER | FIELD_LAMBDA | LAMBDA
                            && scopes.field_object(class, open).is_some_and(|at| scopes.reached_operand(at)));
            }
            if scopes.block(open) != Some(Block::Function) {
                return false;
            }
            if mask & (OPEN_ARM | DEAD_ARM) == 0 {
                return mask == FREE | BEHIND_RETURN
                    || mask == FREE | FULL_FUNCTION
                    || mask == FREE | LOCAL_METHOD | METHOD_UNUSED
                    || mask == FREE | LOCAL_METHOD | METHOD;
            }
        }
        if !scopes.reached_operand(at) {
            return false;
        }
        if let Some(LocalCheck::Syntax { part: Obligation::Member, owner, target, at: site }) = finding.local {
            return finding.rule == "declaration"
                && self.parsed != 0
                && self.prove(LOCAL_MEMBER)
                && t.at(parent) == owner as usize
                && target == site
                && site as usize == at
                && scopes.local_operator(token, mask, arms);
        }
        if finding.rule == "switch" && finding.message == "a switch cannot jump into a branch of `if constexpr`" {
            return mask == FREE | OPEN_ARM
                && t.is_any_word(token, &[Symbol::CASE, Symbol::DEFAULT])
                && scopes.block(parent) == Some(Block::Control)
                && parent > 0
                && *arms == (t.end(parent - 1)..t.partner(parent).map_or(0, |k| t.end(k)));
        }
        let Some(arm) = scopes.branch_block(token, arms) else { return false };
        if mask == FREE | DEAD_ARM | GENERIC_LAMBDA_UNUSED && finding.rule == "undeclared" {
            return scopes.discarded_name(arm, token, key);
        }
        if mask == FREE | DEAD_ARM && finding.rule == "literal" && parent == arm && t.is_number(token) {
            return t.text(scopes.unit, token).split_once('_').is_some_and(|(n, extra)| {
                !n.is_empty() && !extra.is_empty() && n.bytes().chain(extra.bytes()).all(|c| c.is_ascii_digit())
            });
        }
        if mask & (OPEN_ARM | DEAD_ARM) == 0 {
            return false;
        }
        let branch = if mask & OPEN_ARM != 0 { OPEN_ARM } else { DEAD_ARM };
        let outer = mask & !branch;
        if outer == FREE | LOCAL_MEMBER | SETTER
            && finding.rule == "convert"
            && key == "the constructor of _ for this value is _; write it as a call"
            && self.prove(SETTER)
            && scopes.is_accessor(parent)
            && finding.local == Some(LocalCheck::AccessorBody { body: t.at(parent) as u32, nested: false })
        {
            return t.parent(parent).and_then(|p| t.parent(p)).and_then(|p| t.parent(p)) == Some(arm)
                && (branch == DEAD_ARM || scopes.selected(arm).is_some());
        }
        if outer == FREE | LOCAL_METHOD | CONSTRUCTOR
            && scopes.block(parent) == Some(Block::Function)
            && t.parent(parent).and_then(|p| t.parent(p)) == Some(arm)
            && (branch == DEAD_ARM || scopes.selected(arm).is_some())
        {
            return matches!(finding.local, Some(LocalCheck::CommonResult { .. }))
                || finding.rule == "access"
                    && key == "_ of _ is protected"
                    && self.prove(LOCAL_METHOD)
                    && t.is(token.wrapping_sub(1), Op::Dot)
                    && t.is_name(token.wrapping_sub(2))
                    && t.is(token + 1, Op::Assign)
                    && t.is_number(token + 2)
                    && t.is(token + 3, Op::Semicolon);
        }
        if branch != OPEN_ARM || !self.prove(outer) {
            return false;
        }
        let checked = match (finding.rule, key) {
            ("scope", "_ is static and needs no capture; the compiler refuses it here") => {
                let name = token + usize::from(t.is(token, Op::Amp));
                outer == FREE
                    && t.is(parent, Op::OpenBracket)
                    && t.parent(parent) == Some(arm)
                    && (token == parent + 1 || t.is(token - 1, Op::Comma))
                    && t.is_name(name)
                    && finding.message.split('`').nth(1) == Some(t.text(scopes.unit, name))
                    && t.is(parent.wrapping_sub(1), Op::Assign)
            }
            ("return", "returns a string literal, but the result is _")
            | ("convert", "cannot cast a string literal to _")
            | ("stmt", "a name of _ needs _, not _") => outer == FREE && parent == arm,
            ("stmt", "_ needs a type, not _") => {
                outer == FREE | UNEVALUATED
                    && t.is_word(parent.wrapping_sub(1), Symbol::ALIGNOF)
                    && t.parent(parent) == Some(arm)
            }
            ("switch", "this label skips the initialization of _; put the case before it in braces") => {
                let Some(lambda) = t.parent(parent) else { return false };
                outer == FREE | LAMBDA
                    && scopes.block(lambda) == Some(Block::Lambda)
                    && t.parent(lambda) == Some(arm)
                    && t.is_any_word(token, &[Symbol::CASE, Symbol::DEFAULT])
            }
            _ => false,
        };
        checked && scopes.selected(arm) == Some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{State, Unit};
    use crate::cli::places::is_proven;
    use crate::model::TypeCheck;

    #[test]
    fn size_proof_tracks_the_actual_capture() {
        let source = "int64 a = 1; int64 b = 2; void main() { if constexpr (sizeof(int64) > 4) { auto first = [&a]() { return a; }; auto other = [&b]() { return b; }; } else { auto last = [&a]() { return a; }; } }";
        let unit = Unit::new(source, "x.em").unwrap();
        let found = TypeCheck::start(&unit).finish(&unit, &State::default()).unwrap();
        let f = found.iter().find(|f| f.rule == "scope" && f.message.starts_with("`a`")).unwrap();
        let mut moved = f.clone();
        for at in [source.find("&b").unwrap(), source.rfind("&a").unwrap(), source.find("&a").unwrap() + 1] {
            moved.offsets = vec![at];
            assert!(!is_proven(&unit, &moved));
        }
        moved = f.clone();
        moved.line += 1;
        assert!(!is_proven(&unit, &moved));
        moved = f.clone();
        moved.file = "y.em".to_string();
        assert!(!is_proven(&unit, &moved));
        assert!(is_proven(&unit, f));
    }

    #[test]
    fn operator_needs_its_declaration() {
        for (prefix, suffix) in [("match (1) { 1 => {", "}, _ => {} };"), ("if constexpr (sizeof(int32) > 4) {", "}")] {
            let source = format!("void main() {{ {prefix} struct Flag {{ int32 operator!(int32 n); }}; {suffix} }}");
            let unit = Unit::new(&source, "x.em").unwrap();
            let found = TypeCheck::start(&unit).finish(&unit, &State::default()).unwrap();
            let f = found.iter().find(|f| f.rule == "declaration").unwrap();
            let Some(LocalCheck::Syntax { part, owner, target, at }) = f.local else { panic!("{f:?}") };
            assert!(is_proven(&unit, f));
            for local in [None, Some(LocalCheck::Syntax { part, owner: owner + 1, target, at })] {
                assert!(!is_proven(&unit, &Finding { local, ..f.clone() }));
            }
        }
    }

    #[test]
    fn common_result_needs_its_body() {
        let source = "bool flag = true; int32 short_call(int32 n) { return n; } int64 long_call(int64 n) { return n; } void main() { return; auto selected = flag ? short_call : long_call; }";
        let unit = Unit::new(source, "x.em").unwrap();
        let found = TypeCheck::start(&unit).finish(&unit, &State::default()).unwrap();
        let f = found.iter().find(|f| f.rule == "operand").unwrap();
        let Some(LocalCheck::CommonResult { body, at }) = f.local else { panic!("{f:?}") };
        for local in [
            None,
            Some(LocalCheck::CommonResult { body: body + 1, at }),
            Some(LocalCheck::CommonResult { body, at: at + 1 }),
        ] {
            let moved = Finding { local, ..f.clone() };
            assert!(!is_proven(&unit, &moved));
        }
        assert!(is_proven(&unit, f));
    }
}

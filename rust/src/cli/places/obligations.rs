use super::{
    Answers, Block, Finding, Op, Places, Symbol, ACCESSOR_LAMBDA, BEHIND_RETURN, CLASS_BODY, CLASS_METHOD_UNUSED,
    CLASS_UNUSED, DEAD_ARM, DEFAULT_UNUSED, DEFER_BEHIND_RETURN, FIELD_LAMBDA, FIELD_LAMBDA_UNUSED, FREE,
    FULL_FUNCTION, FULL_METHOD_UNUSED, FULL_UNUSED, FULL_USED, FUNCTION_HEAD, GENERIC_LAMBDA_UNUSED, IN_DEFER, LAMBDA,
    LOCAL_MEMBER, MATCH_ARM, METHOD, METHOD_UNUSED, NAMESPACE_NAME_IN_CODE, NAMESPACE_NAME_IN_TEMPLATE,
    PARTIAL_METHOD_UNUSED, PARTIAL_METHOD_USED, PARTIAL_UNUSED, PARTIAL_USED, SETTER, TEMPLATE_UNUSED, WRITTEN_INSIDE,
};
use crate::base::{has_entry_point, LocalCheck, Obligation};

impl Answers {
    pub(super) fn proves_syntax(&self, scopes: &Places, finding: &Finding, mask: u64) -> bool {
        let Some(LocalCheck::Syntax { part, owner, target, at }) = finding.local else { return false };
        if finding.in_instance
            || finding.offsets.as_slice() != [at as usize]
            || mask & self.accepted != 0
            || !has_entry_point(scopes.unit)
            || !self.prove(FREE)
        {
            return false;
        }
        let tokens = scopes.tokens;
        let (file, line) = scopes.unit.at(scopes.unit.line_of(at as usize));
        let body = scopes.token(owner as usize);
        let name = scopes.token(target as usize);
        let site = scopes.token(at as usize);
        if **file != finding.file
            || line != finding.line
            || tokens.at(body) != owner as usize
            || tokens.at(name) != target as usize
        {
            return false;
        }
        let attribute = matches!(
            part,
            Obligation::MethodAttribute
                | Obligation::StatementAttribute
                | Obligation::LayoutAttribute
                | Obligation::UnionAttribute
        );
        if attribute {
            if finding.rule != "declaration"
                || site + 1 != name
                || tokens.at(site) <= at as usize
                || at < 2
                || scopes.unit.source_text.get(at as usize - 2..at as usize) != Some("[[")
            {
                return false;
            }
        } else if tokens.at(site) != at as usize {
            return false;
        }
        if part == Obligation::TemplateHead {
            if tokens.parent(body).is_some()
                || tokens.parent(name).is_some()
                || !tokens.is_name(site)
                || tokens.name(body) != tokens.name(site)
            {
                return false;
            }
            return match finding.rule {
                "declaration" => {
                    mask == FUNCTION_HEAD
                        && body < name
                        && name < site
                        && tokens.is(body.wrapping_sub(1), Op::Ellipsis)
                        && tokens.is(name + 1, Op::OpenParen)
                        && tokens.parent(site) == Some(name + 1)
                        && !tokens.is(site + 1, Op::Ellipsis)
                }
                "order" => {
                    site < body
                        && tokens.is(site + 1, Op::Less)
                        && (mask == super::PARTIAL_HEAD
                            && name < site
                            && tokens.is(name + 1, Op::Less)
                            && tokens.is_any_word(body.wrapping_sub(1), &[Symbol::STRUCT, Symbol::CLASS])
                            || tokens.is_word(body.wrapping_sub(1), Symbol::CONCEPT)
                                && (mask == FUNCTION_HEAD
                                    && site < name
                                    && tokens.is_word(site.wrapping_sub(1), Symbol::REQUIRES)
                                    || mask == TEMPLATE_UNUSED
                                        && name + 2 == site
                                        && tokens.is_word(name.wrapping_sub(1), Symbol::CONCEPT)))
                }
                _ => false,
            };
        }
        if part == Obligation::Guide {
            return finding.rule == "declaration"
                && site == name
                && mask == FUNCTION_HEAD
                && tokens.parent(body).is_none()
                && tokens.parent(name).is_none()
                && tokens.is(name + 4, Op::Arrow)
                && tokens.name(body) == tokens.name(name + 5);
        }
        if part == Obligation::DefaultUse {
            return mask == super::DEFAULT_USED
                && matches!(finding.rule, "member" | "call-type" | "operand" | "undeclared")
                && self.parsed == 0
                && tokens.parent(body).is_none()
                && tokens.is_name(body)
                && tokens.name(body) == tokens.name(name)
                && tokens.is(body + 1, Op::OpenParen)
                && tokens.partner(body + 1).is_some_and(|close| body < site && site < close && close < name)
                && tokens.is(name + 1, Op::OpenParen)
                && tokens.partner(name + 1).is_some_and(|end| tokens.is(end + 1, Op::Semicolon))
                && scopes.of(name, super::DEPTH) == FREE;
        }
        if !tokens.is(body, Op::OpenBrace) {
            return false;
        }
        let Some(parent) = tokens.parent(name) else { return false };
        let direct = parent == body;
        let deferred = tokens.is_word(parent.wrapping_sub(1), Symbol::DEFER)
            && scopes.block(parent) == Some(Block::Control)
            && tokens.parent(parent) == Some(body);
        let arm = tokens.is(parent.wrapping_sub(1), Op::FatArrow)
            && mask & MATCH_ARM != 0
            && tokens.parent(parent).and_then(|outer| tokens.parent(outer)) == Some(body);
        let plain = scopes.block(body) == Some(Block::Function) && tokens.parent(body).is_none();
        let local = scopes.block(body) == Some(Block::Type) && mask & LOCAL_MEMBER != 0;
        let method = scopes.block(body) == Some(Block::Function)
            && tokens
                .parent(body)
                .is_some_and(|class| scopes.block(class) == Some(Block::Type) && tokens.parent(class).is_none());
        let lambda = scopes.block(body) == Some(Block::Lambda);
        match part {
            Obligation::Member => {
                let extra = mask & !(FREE | LOCAL_MEMBER);
                local
                    && direct
                    && mask & FREE != 0
                    && self.parsed != 0
                    && (matches!(extra, BEHIND_RETURN | DEFER_BEHIND_RETURN)
                        || extra == 0 && tokens.is_any_word(site, &[Symbol::CONSTEXPR, Symbol::CONSTEVAL]))
                    && tokens.parent(site) == Some(body)
                    && matches!(finding.rule, "declaration" | "class")
            }
            Obligation::QualifiedConstructor => {
                let outer = mask & !WRITTEN_INSIDE;
                finding.rule == "class"
                    && mask & WRITTEN_INSIDE != 0
                    && (outer == CLASS_BODY
                        || outer == CLASS_BODY | FULL_UNUSED
                        || outer == CLASS_BODY | FULL_USED
                        || outer == LOCAL_MEMBER | FREE)
                    && scopes.block(body) == Some(Block::Type)
                    && scopes.block(parent) == Some(Block::Type)
                    && body != parent
                    && tokens.parent(site) == Some(parent)
                    && tokens.is_word(name.wrapping_sub(3), Symbol::EXPLICIT)
                    && tokens.name(name.wrapping_sub(2)) == tokens.name(name)
                    && tokens.name(name) != tokens.name(parent.wrapping_sub(1))
            }
            Obligation::StatementAttribute => {
                let field = CLASS_BODY | LAMBDA | FIELD_LAMBDA;
                self.parsed != 0
                    && (deferred
                        && (lambda
                            && (mask == FREE | GENERIC_LAMBDA_UNUSED | IN_DEFER
                                || mask == field | FIELD_LAMBDA_UNUSED | PARTIAL_UNUSED | IN_DEFER)
                            || method && mask == CLASS_METHOD_UNUSED | METHOD_UNUSED | IN_DEFER)
                        || direct && lambda && mask == field | PARTIAL_USED)
            }
            Obligation::LayoutAttribute => {
                self.parsed != 0 && deferred && method && mask == PARTIAL_METHOD_USED | METHOD | IN_DEFER
            }
            Obligation::MethodAttribute => {
                direct
                    && scopes.block(body) == Some(Block::Type)
                    && tokens.parent(body).is_none()
                    && self.refused.contains(&PARTIAL_UNUSED)
                    && (mask == CLASS_BODY | CLASS_UNUSED || mask == CLASS_BODY | PARTIAL_USED)
            }
            Obligation::UnionAttribute => {
                deferred
                    && lambda
                    && mask == FREE | GENERIC_LAMBDA_UNUSED | IN_DEFER
                    && tokens.is_word(site, Symbol::UNION)
            }
            Obligation::Specifiers => {
                finding.rule == "declaration"
                    && self.parsed != 0
                    && tokens.parent(site) == Some(parent)
                    && (plain
                        && (deferred && (mask == FREE | DEFER_BEHIND_RETURN || mask == TEMPLATE_UNUSED | IN_DEFER)
                            || arm && mask == TEMPLATE_UNUSED | MATCH_ARM)
                        || method && direct && mask == TEMPLATE_UNUSED | FULL_METHOD_UNUSED)
            }
            Obligation::ParameterName => {
                finding.rule == "declaration"
                    && name == site
                    && self.refused.contains(&TEMPLATE_UNUSED)
                    && (plain && deferred && mask == FREE | TEMPLATE_UNUSED | IN_DEFER
                        || method
                            && direct
                            && (mask == TEMPLATE_UNUSED | METHOD_UNUSED | FULL_METHOD_UNUSED
                                || mask == TEMPLATE_UNUSED | METHOD_UNUSED | PARTIAL_METHOD_UNUSED))
            }
            Obligation::Namespace => {
                self.parsed != 0
                    && name == site
                    && plain
                    && direct
                    && tokens.is(name + 1, Op::OpenBrace)
                    && (finding.rule == "declaration"
                        && mask == FREE | TEMPLATE_UNUSED | NAMESPACE_NAME_IN_CODE | NAMESPACE_NAME_IN_TEMPLATE
                        || finding.rule == "stmt"
                            && mask == FREE | TEMPLATE_UNUSED
                            && tokens.is_word(name, Symbol::NAMESPACE))
            }
            Obligation::DefaultLambda => {
                let outer = mask & !(FREE | DEFAULT_UNUSED | LOCAL_MEMBER);
                finding.rule == "stmt"
                    && self.refused.contains(&DEFAULT_UNUSED)
                    && mask & FREE != 0
                    && mask & DEFAULT_UNUSED != 0
                    && matches!(outer, 0 | DEAD_ARM | FULL_FUNCTION | GENERIC_LAMBDA_UNUSED)
                    && local
                    && direct
                    && tokens.parent(site) == Some(name + 1)
                    && tokens.is(name + 1, Op::OpenParen)
                    && tokens.is(site, Op::OpenParen)
                    && tokens.is(site.wrapping_sub(1), Op::Assign)
                    && tokens.partner(site).is_some_and(|close| tokens.is(close + 1, Op::FatArrow))
            }
            Obligation::DefaultReference => {
                let default = mask & !(LOCAL_MEMBER | FREE);
                finding.rule == "const"
                    && matches!(default, DEFAULT_UNUSED | super::DEFAULT_USED)
                    && self.prove(default)
                    && local
                    && direct
                    && mask & FREE != 0
                    && tokens.is(name + 1, Op::OpenParen)
                    && tokens.parent(site) == Some(name + 1)
                    && tokens.is(site.wrapping_sub(1), Op::Assign)
                    && tokens.is_number(site)
                    && scopes.reached_operand(owner as usize)
            }
            Obligation::LocalCapture => {
                let Some(open) = tokens.parent(site) else { return false };
                finding.rule == "scope"
                    && plain
                    && direct
                    && body < site
                    && site < name
                    && tokens.is_name(site)
                    && tokens.is_name(name)
                    && tokens.is(name + 1, Op::OpenParen)
                    && tokens.is(name + 2, Op::CloseParen)
                    && scopes.of(name, super::DEPTH) == FREE
                    && (mask == FREE | LAMBDA && scopes.block(open) == Some(Block::Lambda)
                        || mask == FREE | super::DEFAULT_USED
                            && tokens.is(open, Op::OpenParen)
                            && tokens.is(open.wrapping_sub(1), Op::CloseBracket))
            }
            Obligation::SetterCapture => {
                finding.rule == "scope"
                    && direct
                    && scopes.is_accessor(body)
                    && !self.refused.is_empty()
                    && self.prove(FREE | LAMBDA)
                    && mask == CLASS_BODY | SETTER | ACCESSOR_LAMBDA | LAMBDA
                    && tokens.is(name, Op::OpenBracket)
                    && tokens.is(name + 1, Op::CloseBracket)
                    && tokens.parent(site) == Some(name + 4)
                    && scopes.block(name + 4) == Some(Block::Lambda)
            }
            Obligation::Guide | Obligation::DefaultUse | Obligation::TemplateHead => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{State, Unit};
    use crate::cli::places::{is_proven, DEPTH};
    use crate::model::{analyze, render};

    #[test]
    fn exact_syntax_origin() {
        for text in [
            "struct Meter { int32 n; property int32 count { set { auto read = []() { return value; }; n = read(); } } }; void main() {}",
            "void main() { return; defer { struct Gauge { int64 x; int64 read() : x(3) { return x; } }; } }",
            "void main() { return; defer { struct Gauge { static Gauge& operator=(const Gauge& n); }; } }",
        ] {
            let unit = Unit::new(text, "x.em").unwrap();
            let typer = analyze(&unit, &State::default());
            let report = typer.reports.iter().find(|r| matches!(r.local, Some(LocalCheck::Syntax { .. }))).unwrap();
            let mut f = render::finding(&typer, &unit, report);
            f.local = report.local;
            let scopes = Places::new(&unit);
            let mask = scopes.of(scopes.token(report.at as usize), DEPTH);
            assert!(is_proven(&unit, &f), "{text} {f:?} {mask:x}");
            let mut answer = Answers { parsed: mask, refused: vec![LOCAL_MEMBER], ..Answers::default() };
            assert!(answer.proves_syntax(&scopes, &f, mask));
            answer.accepted = mask;
            assert!(!answer.proves_syntax(&scopes, &f, mask));
            f.local = None;
            assert!(!is_proven(&unit, &f));
            f.local = report.local;
            f.offsets.push(0);
            assert!(!is_proven(&unit, &f));
        }
    }
}

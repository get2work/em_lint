use super::library::LibraryName;
use super::problem::{Callee, Problem, Report};
use super::program::{Access, DeclKind};
use super::typer::{Init, Typer};
use super::types::{QTy, TyKind};
use super::words::{Op, Symbol};
use crate::base::{Finding, Unit};

pub fn rule_of(problem: &Problem) -> &'static str {
    match problem {
        Problem::Other { kind, .. } => kind.rule,
        Problem::Arrow { .. }
        | Problem::NoMember { .. }
        | Problem::NotAClass { .. }
        | Problem::FieldCalled { .. }
        | Problem::MethodRead { .. }
        | Problem::AmbiguousMember { .. } => "member",
        Problem::Private { .. } => "access",
        Problem::Count { callee: Callee::Library(_), .. } => "api-arity",
        Problem::Count { .. } => "arity",
        Problem::Argument { .. } | Problem::NoOverload { .. } | Problem::Ambiguous { .. } => "call-type",
        Problem::Convert { how: Init::Return, .. } => "return",
        Problem::Convert { .. }
        | Problem::Signature { .. }
        | Problem::Narrowing { .. }
        | Problem::TooMany { .. }
        | Problem::NoField { .. }
        | Problem::FieldOrder { .. }
        | Problem::NoDefault { .. }
        | Problem::Cast { .. }
        | Problem::VoidValue => "convert",
        Problem::NotCallable { .. }
        | Problem::Operand { .. }
        | Problem::Comparison { .. }
        | Problem::Condition { .. }
        | Problem::NoSubscript { .. }
        | Problem::Subscript { .. }
        | Problem::Dereference { .. }
        | Problem::Arms { .. }
        | Problem::Iterate { .. } => "operand",
        Problem::ConstWrite { .. }
        | Problem::ConstCall { .. }
        | Problem::ConstLost { .. }
        | Problem::BindTemporary { .. } => "const",
    }
}

pub fn finding(typer: &Typer, unit: &Unit, report: &Report) -> Finding {
    let (file, line) = unit.at(unit.line_of(report.at as usize));
    Finding::new(rule_of(&report.problem), &**file, line, message(typer, &report.problem))
        .with_offsets(vec![report.at as usize])
}

pub fn message(typer: &Typer, problem: &Problem) -> String {
    let name = |symbol: Symbol| typer.program.tokens.names.text(symbol);
    let ty = |ty: QTy| match typer.types.kind(ty.id) {
        TyKind::Array(..) if text_length(typer, ty).is_some() => "a string literal".to_string(),
        TyKind::Null => "`nullptr`".to_string(),
        TyKind::Closure(_) => "a lambda".to_string(),
        TyKind::Functions(_) => "a function".to_string(),
        TyKind::Braces(_) => "a list in braces".to_string(),
        _ => format!("`{}`", typer.spell(ty)),
    };
    let callee = |callee: Callee, member: Symbol| match callee {
        Callee::Value(symbol) => name(symbol).to_string(),
        Callee::Type(class) => typer.spell(class),
        Callee::Script(decl) if typer.program.decl(decl).kind == DeclKind::Lambda => "lambda".to_string(),
        Callee::Script(decl) => typer.program.full_name(decl),
        Callee::Library(LibraryName::Function(k)) => typer.library.function_name(k).to_string(),
        Callee::Library(LibraryName::Type(k)) => format!("{}.{}", typer.library.type_name(k), name(member)),
        Callee::Library(_) => name(member).to_string(),
    };
    match *problem {
        Problem::Arrow { base, arrow: true, .. } => format!("{} is not a pointer; use `.`", ty(base)),
        Problem::Arrow { base, .. } => format!("{} is a pointer; use `->`", ty(base)),
        Problem::NoMember { base, name: member, call: true } => {
            format!("no method `{}` on type {}", name(member), ty(base))
        }
        Problem::NoMember { base, name: member, .. } => format!("no field `{}` on type {}", name(member), ty(base)),
        Problem::NotAClass { base, name: member } => {
            format!("{} has no members, so there is no `{}`", ty(base), name(member))
        }
        Problem::FieldCalled { base, name: member } => {
            format!("`{}` of {} is a field and cannot be called", name(member), ty(base))
        }
        Problem::MethodRead { base, name: member } => {
            format!("`{}` of {} is a method; call it with `()`", name(member), ty(base))
        }
        Problem::AmbiguousMember { base, name: member } => {
            format!("`{}` comes from more than one base of {}", name(member), ty(base))
        }
        Problem::Private { class, name: member, .. } => {
            let access = typer
                .program
                .decl(class)
                .inner
                .and_then(|scope| typer.program.scope_of(scope).named(member).next())
                .map_or(Access::Private, |decl| typer.program.decl(decl).access);
            let word = if access == Access::Protected { "protected" } else { "private" };
            format!("`{}` of `{}` is {word}", name(member), typer.program.full_name(class))
        }
        Problem::NotCallable { ty: of, name: Symbol::NONE } => format!("{} cannot be called", ty(of)),
        Problem::NotCallable { ty: of, name: symbol } => {
            format!("`{}` is {} and cannot be called", name(symbol), ty(of))
        }
        Problem::Count { callee: called, member, given, least, most } => {
            let wanted = match most {
                Some(most) if most == least => least.to_string(),
                Some(most) => format!("{least} to {most}"),
                None => format!("at least {least}"),
            };
            format!("call to `{}` passes {given} argument(s), but it takes {wanted}", callee(called, member))
        }
        Problem::Argument { callee: called, member, index, param, from, to } => {
            let param = if param == Symbol::NONE { String::new() } else { format!(" (`{}`)", name(param)) };
            format!(
                "argument {}{param} of `{}` is {}, but {} is wanted",
                index + 1,
                callee(called, member),
                ty(from),
                ty(to)
            )
        }
        Problem::NoOverload { callee: called, member, .. } => {
            format!("no overload of `{}` takes arguments of these types", callee(called, member))
        }
        Problem::Ambiguous { callee: called, member } => {
            format!("call to `{}` is ambiguous: more than one overload fits equally well", callee(called, member))
        }
        Problem::Convert { how: Init::Return, from, to } => {
            format!("returns {}, but the result is {}", ty(from), ty(to))
        }
        Problem::Convert { from, to, .. } => format!("cannot convert {} to {}", ty(from), ty(to)),
        Problem::Signature { from, to } => {
            let spell = |id| {
                let signature = typer.types.signature(id);
                let params: Vec<String> = signature.params.iter().map(|&param| typer.spell(param)).collect();
                format!("`{} ({})`", typer.spell(signature.result), params.join(", "))
            };
            format!("a function {} does not fit {}: parameters and result must be the same", spell(from), spell(to))
        }
        Problem::Narrowing { from, to } => {
            format!("{} does not fit {} in braces without loss; cast it", ty(from), ty(to))
        }
        Problem::TooMany { ty: of, given, most } => format!("{given} values for {}, which takes {most}", ty(of)),
        Problem::NoField { class, name: field } => {
            format!("`{}` has no field `{}`", typer.program.full_name(class), name(field))
        }
        Problem::FieldOrder { name: field } => format!("`.{}` must stand in the order of the fields", name(field)),
        Problem::NoDefault { ty: of } => format!("{} needs constructor arguments", ty(of)),
        Problem::Operand { op, left, right: Some(right) } => {
            format!("no `{}` for {} and {}", op.text(), ty(left), ty(right))
        }
        Problem::Operand { op, left, right: None } => format!("no `{}` for {}", op.text(), ty(left)),
        Problem::Comparison { pointer, number } => format!("cannot compare {} with {}", ty(pointer), ty(number)),
        Problem::Condition { ty: of } => format!("{} cannot be a condition", ty(of)),
        Problem::NoSubscript { base } => format!("{} has no `{}`", ty(base), Op::Index.text()),
        Problem::Subscript { base, index, .. } => format!("{} cannot be an index into {}", ty(index), ty(base)),
        Problem::Dereference { ty: of } => format!("{} is not a pointer, so `*` cannot be used on it", ty(of)),
        Problem::Cast { from, to } => format!("cannot cast {} to {}", ty(from), ty(to)),
        Problem::Arms { yes, no } => format!("the results {} and {} of `?:` have no common type", ty(yes), ty(no)),
        Problem::Iterate { ty: of } => format!("cannot loop over {}", ty(of)),
        Problem::ConstWrite { name: Symbol::NONE } => "cannot change a const object".to_string(),
        Problem::ConstWrite { name: symbol } => format!("cannot change `{}`: it is const here", name(symbol)),
        Problem::ConstCall { base, name: member } => {
            format!("`{}` is not a const method, but the object is {}", name(member), ty(base))
        }
        Problem::ConstLost { from, to } => format!("{} would lose the const of {}", ty(to), ty(from)),
        Problem::BindTemporary { to } => format!("{} needs an object with a name, not a temporary value", ty(to)),
        Problem::VoidValue => "a call without a result is used as a value".to_string(),
        Problem::Other { kind, parts } => fill(kind.text, |mark| match mark {
            "name" => name(parts.names[0]).to_string(),
            "name2" => name(parts.names[1]).to_string(),
            "type" => parts.types[0].map_or(String::new(), ty),
            "type2" => parts.types[1].map_or(String::new(), ty),
            "number" => parts.numbers[0].to_string(),
            "number2" => parts.numbers[1].to_string(),
            other => format!("{{{other}}}"),
        }),
    }
}

fn fill(text: &str, part: impl Fn(&str) -> String) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, (mark, after))) =
        rest.split_once('{').and_then(|(before, tail)| Some((before, tail.split_once('}')?)))
    {
        out.push_str(before);
        out.push_str(&part(mark));
        rest = after;
    }
    out + rest
}

fn text_length(typer: &Typer, ty: QTy) -> Option<u64> {
    match typer.types.kind(ty.id) {
        TyKind::Array(letter, Some(length)) if letter.constant => {
            let letter = typer.types.kind(letter.id);
            use super::types::Number::{Char, Wchar};
            matches!(letter, TyKind::Number(Char | Wchar)).then_some(length)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::library::Library;
    use crate::model::program::Program;
    use crate::model::syntax::Literal;
    use crate::model::tokens::Tokens;

    #[test]
    fn writes_messages() {
        let mut typer = Typer::new(Program::new(Tokens::read("", "", &[])), Library::load());
        let push = typer.program.tokens.names.add("push_back");
        let vector = typer.library.read("std::vector<int32>", &mut typer.types);
        let text = typer.literal_value(Literal::Text { wide: false, length: 1 }).ty;
        let Some(name @ LibraryName::Type(_)) = typer.library.find("std::vector") else { panic!() };
        let argument = Problem::Argument {
            callee: Callee::Library(name),
            member: push,
            index: 0,
            param: Symbol::NONE,
            from: text,
            to: QTy::INT32,
        };
        assert_eq!(
            message(&typer, &argument),
            "argument 1 of `std::vector.push_back` is a string literal, but `int32` is wanted"
        );
        assert_eq!(rule_of(&argument), "call-type");
        let arrow = Problem::Arrow { base: vector, arrow: true, called: true, library_argument: false };
        assert_eq!(message(&typer, &arrow), "`std::vector<int32>` is not a pointer; use `.`");
        let count = Problem::Count { callee: Callee::Library(name), member: push, given: 0, least: 1, most: Some(1) };
        assert_eq!(rule_of(&count), "api-arity");
    }
}

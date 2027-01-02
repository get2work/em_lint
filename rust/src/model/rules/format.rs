use super::constants::run_time_name;
use super::{kinds, named, typed, CONSTANT};
use crate::model::library::LibraryName;
use crate::model::problem::Parts;
use crate::model::program::{Decl, DeclId, DeclKind, Extent, Flags, Found, Init, Live, Program, ScopeKind};
use crate::model::syntax::{ExprId, ExprKind, List, Literal, TypeNode};
use crate::model::tokens::TokenKind;
use crate::model::typer::{Answer, Init as Conversion, Typer, Value};
use crate::model::types::{Binding, Number, Owner, QTy, TyId, TyKind};
use crate::model::words::{Op, Symbol};

kinds! {
    NOT_LITERAL CONSTANT, "the format of `std::format` must be a string literal, not {type}";
    CHOICE CONSTANT, "the format of `std::format` must be one string literal, not a choice between two";
    LATE CONSTANT, "the format of `std::format` must be known at compile time, but `{name}` is known only at run time";
    NO_TEXT CONSTANT, "`std::format` cannot print {type}: there is no `to_string` for it";
    TOO_FEW CONSTANT, "this format needs {number} values, but only {number2} are given";
    MALFORMED CONSTANT, "this format has an open or wrong brace";
    BAD_SPEC CONSTANT, "this format has a specifier that does not fit {type}";
    WIDE_FORMAT CONSTANT, "`std::format` uses {number} values; library expansion may exceed {number2} levels of expression nesting; split the call into smaller named results";
}

const EXPRESSION_LIMIT: usize = 24;
const TYPES: &str = "aAbBcdeEfFgGopsxX?";
const WITHOUT_TEXT: [&str; 12] = [
    "std::array",
    "std::deque",
    "std::map",
    "std::optional",
    "std::pair",
    "std::set",
    "std::shared_ptr",
    "std::tuple",
    "std::unique_ptr",
    "std::unordered_map",
    "std::variant",
    "std::vector",
];

#[derive(Debug, Default, PartialEq)]
struct Field {
    index: usize,
    letter: Option<char>,
    plus: bool,
    zero: bool,
    precision: bool,
    mark: bool,
    inside: bool,
    size: bool,
    spec: bool,
}

#[derive(Debug, PartialEq)]
enum Read {
    Fields(Vec<Field>),
    Malformed,
}

pub(super) fn call(typer: &mut Typer, name: LibraryName, args: List) {
    let LibraryName::Function(k) = name else { return };
    if typer.library.function_name(k) != "std::format" {
        return;
    }
    let args: Vec<ExprId> = typer.program.list(args).collect();
    let Some((&first, values)) = args.split_first() else { return };
    let at = typer.start(first);
    if let ExprKind::Conditional { test, .. } = typer.program.expr_kind(first) {
        if let Some(name) = run_time_name(typer, test) {
            typer.refuse(at, &LATE, named(name));
        } else {
            typer.refuse(at, &CHOICE, Parts::default());
        }
        return;
    }
    let ExprKind::Literal(Literal::Text { wide: false, .. }) = typer.program.expr_kind(first) else {
        let ty = typer.quiet(first).ty;
        if (is_no_format(typer, ty) || is_text_variable(typer, first))
            && !typer.reported_in(at, typer.program.expr_span(first).end)
        {
            typer.refuse(at, &NOT_LITERAL, typed(ty.without_const(), Symbol::NONE));
        }
        return;
    };
    if values.iter().any(|&value| matches!(typer.program.expr_kind(value), ExprKind::Expand(_) | ExprKind::Opaque)) {
        return;
    }
    let Some(text) = literal(typer, first) else { return };
    let fields = match read(&text) {
        Read::Fields(fields) => fields,
        Read::Malformed => return typer.refuse(at, &MALFORMED, Parts::default()),
    };
    let needed = fields.iter().map(|field| field.index + 1).max().unwrap_or(0);
    if needed > values.len() {
        let parts = Parts { numbers: [needed as i64, values.len() as i64], ..Parts::default() };
        return typer.refuse(at, &TOO_FEW, parts);
    }
    for field in &fields {
        let ty = typer.quiet(values[field.index]).ty;
        if typer.is_open(ty) {
            continue;
        }
        if !field.size && !has_text(typer, ty) {
            return typer.refuse(at, &NO_TEXT, typed(ty.without_const(), Symbol::NONE));
        }
        if !fits(typer, ty, field) {
            return typer.refuse(at, &BAD_SPEC, typed(ty.without_const(), Symbol::NONE));
        }
    }
    let program = &typer.program;
    if values.len() > EXPRESSION_LIMIT
        && fields.len() == values.len()
        && fields.iter().enumerate().all(|(i, field)| !field.size && field.index == i)
        && program.extent == Extent::Whole
        && program.scope_of(Program::FILE).named(Symbol::MAIN).any(|id| {
            let decl = program.decl(id);
            decl.kind == DeclKind::Function && decl.body.is_some()
        })
    {
        let parts = Parts { numbers: [values.len() as i64, EXPRESSION_LIMIT as i64], ..Parts::default() };
        typer.refuse(at, &WIDE_FORMAT, parts);
    }
}

pub(super) fn checked_input(typer: &Typer, args: List) -> Option<u32> {
    let mut values = typer.program.list::<ExprId>(args);
    let first = values.next()?;
    let text = |expr| matches!(typer.program.expr_kind(expr), ExprKind::Literal(Literal::Text { wide: false, .. }));
    let known = match typer.program.expr_kind(first) {
        ExprKind::Conditional { yes, no, .. } => text(yes) && text(no),
        ExprKind::Name { .. } => matches!(typer.program.found(first, &typer.library), Found::Decl(id)
            if typer.program.decl(id).kind == DeclKind::Variable),
        ExprKind::Literal(_) => true,
        _ => false,
    };
    (known && values.all(|expr| matches!(typer.program.expr_kind(expr), ExprKind::Literal(_))))
        .then(|| typer.start(first))
}

fn is_text_variable(typer: &mut Typer, expr: ExprId) -> bool {
    let ExprKind::Name { .. } = typer.program.expr_kind(expr) else { return false };
    let Found::Decl(id) = typer.program.found(expr, &typer.library) else { return false };
    let decl = *typer.program.decl(id);
    let ty = typer.declared(id);
    let TyKind::Pointer(to) = typer.types.kind(ty.id) else { return false };
    if decl.kind != DeclKind::Variable || to.id != QTy::number(Number::Char).id {
        return false;
    }
    if !decl.flags.has(Flags::CONSTEXPR) {
        return true;
    }
    let Init::Value(value) = decl.init else { return false };
    typer.program.extent == Extent::Whole
        && decl.live == Live::Always
        && !decl.flags.has(Flags::STATIC)
        && typer.program.scope_of(decl.scope).kind == ScopeKind::Block
        && decl.ty.is_some_and(|node| matches!(typer.program.node(node), TypeNode::Pointer(_)))
        && matches!(typer.program.expr_kind(value), ExprKind::Literal(Literal::Text { wide: false, .. }))
        && typer.is_whole()
}

fn is_no_format(typer: &Typer, ty: QTy) -> bool {
    match typer.types.kind(ty.id) {
        TyKind::Number(_) => true,
        TyKind::Class(Owner::Library(k), _) => {
            matches!(typer.library.type_name(k), "std::string" | "std::string_view")
        }
        _ => false,
    }
}

/// The library prints an object through any `to_string` that takes it.
fn has_text(typer: &Typer, ty: QTy) -> bool {
    let own = |decl: &Decl| {
        let is_method = typer.program.scope_of(decl.scope).kind == ScopeKind::Class && !decl.flags.has(Flags::FRIEND);
        let name = typer.program.tokens.names.text(decl.name);
        name == "to_string" && !is_method || name == "formatter"
    };
    let needs_own = match typer.types.kind(ty.id) {
        TyKind::Pointer(to) => match typer.types.kind(to.id) {
            TyKind::Number(number) => !matches!(number, Number::Char | Number::Wchar),
            TyKind::Class(..) | TyKind::Enum(_) | TyKind::Pointer(_) => true,
            _ => false,
        },
        TyKind::Enum(owner) => typer.is_scoped(owner) == Some(true),
        TyKind::Class(Owner::Library(k), _) => WITHOUT_TEXT.contains(&typer.library.type_name(k)),
        _ => false,
    };
    if needs_own {
        return !typer.is_whole() || typer.program.decls.iter().any(own);
    }
    let Some(class) = typer.plain_class(ty).filter(|&class| typer.is_plain_class(class)) else { return true };
    let names = &typer.program.tokens.names;
    typer.may_convert_to_text(class)
        || !typer.is_whole()
        || typer.program.decls.iter().any(|decl| {
            own(decl) || names.text(decl.name) == "format" || matches!(decl.kind, DeclKind::Operator(Op::ShiftLeft))
        })
}

impl Typer {
    pub(in crate::model) fn associated_format(&mut self, name: LibraryName, args: List, address: Option<QTy>) {
        if let Some(ty) = address {
            let Some(first) = self.program.list(args).next() else { return };
            self.refuse(self.start(first), &NOT_LITERAL, typed(ty, Symbol::NONE));
        } else {
            call(self, name, args);
        }
    }

    fn may_convert_to_text(&self, class: DeclId) -> bool {
        let converts = |kind| matches!(kind, DeclKind::Conversion | DeclKind::Unsure | DeclKind::Using);
        !self.program.bases_of(class).is_empty()
            || self.members_of(class).iter().any(|&id| converts(self.program.decl(id).kind))
    }

    pub(in crate::model) fn unprintable_local(
        &mut self,
        text: ExprId,
        value: &Value,
        expr: ExprId,
        by_argument: bool,
    ) -> bool {
        let ty = value.ty;
        let candidate = match self.types.kind(ty.id) {
            TyKind::Class(Owner::Library(k), args) => {
                by_argument
                    && matches!(self.library.type_name(k), "std::vector" | "std::optional")
                    && matches!(self.types.args(args)[..], [item] if matches!(self.types.kind(item.id), TyKind::Number(_)))
            }
            TyKind::Pointer(to) if by_argument => !to.constant && self.is_of(to, "std::string"),
            TyKind::Pointer(_) | TyKind::Class(Owner::Script(_), _) => !by_argument,
            _ => false,
        };
        if !candidate || ty.constant || self.is_open(ty) {
            return false;
        }
        let (local, expected) = match (self.program.expr_kind(expr), self.types.kind(ty.id)) {
            (ExprKind::Unary { op: Op::Amp, value, .. }, TyKind::Pointer(of)) if by_argument => (value, of),
            (_, TyKind::Pointer(_)) if by_argument => return false,
            (ExprKind::Name { .. }, _) => (expr, ty),
            _ => return false,
        };
        let Found::Decl(id) = self.program.found(local, &self.library) else { return false };
        let decl = self.program.decl(id);
        if decl.kind != DeclKind::Variable
            || decl.live != Live::Always
            || self.program.scope_of(decl.scope).kind != ScopeKind::Block
            || self.declared(id) != expected
            || !matches!(self.program.expr_kind(text), ExprKind::Literal(Literal::Text { wide: false, .. }))
            || !literal(self, text)
                .is_some_and(|s| matches!(read(&s), Read::Fields(fields) if fields == [Field::default()]))
            || !self.is_whole()
        {
            return false;
        }
        let names = &self.program.tokens.names;
        if self.program.decls.iter().any(|decl| matches!(names.text(decl.name), "format" | "formatter")) {
            return false;
        }
        if by_argument {
            return !has_text(self, ty);
        }
        let TyKind::Pointer(to) = self.types.kind(ty.id) else { return self.unrelated_text(value, ty) };
        if let TyKind::Function(sig) = self.types.kind(to.id) {
            let sig = self.types.signature(sig);
            let number = |ty: QTy| matches!(self.types.kind(ty.id), TyKind::Number(_));
            return names.find("to_string").is_none()
                && !sig.variadic
                && number(sig.result)
                && matches!(sig.params[..], [arg] if number(arg));
        }
        self.unrelated_text(value, to)
    }

    fn unrelated_text(&mut self, value: &Value, object: QTy) -> bool {
        let Some(class) = self.plain_class(object) else { return false };
        let Some(name) = self.program.tokens.names.find("to_string") else { return false };
        let id = {
            let mut visible = self.program.scope_of(Program::FILE).named(name);
            let (Some(id), None) = (visible.next(), visible.next()) else { return false };
            id
        };
        let function = self.program.decl(id);
        if !self.is_plain_class(class)
            || self.program.decl(class).scope != Program::FILE
            || self.may_convert_to_text(class)
            || function.kind != DeclKind::Function
            || function.scope != Program::FILE
            || !function.templates.is_empty()
            || function.constraint.is_some()
            || function.arguments.is_some()
            || function.body.is_none()
            || self.program.decls.iter().any(|decl| {
                let method =
                    self.program.scope_of(decl.scope).kind == ScopeKind::Class && !decl.flags.has(Flags::FRIEND);
                decl.kind == DeclKind::Operator(Op::ShiftLeft)
                    || decl.name == name && decl.scope != Program::FILE && !method
            })
        {
            return false;
        }
        let Answer::Yes(sig) = self.signature(id) else { return false };
        let sig = self.types.signature(sig);
        let [param] = sig.params[..] else { return false };
        let (target, binding) = self.types.referred(param);
        let Some(other) = self.plain_class(target) else { return false };
        if sig.variadic
            || !self.is_of(sig.result, "std::string")
            || !target.constant
            || binding != Some(Binding::Lvalue)
            || !self.is_plain_class(other)
            || self.program.decl(other).scope != Program::FILE
        {
            return false;
        }
        let set = self.constructors(target.without_const());
        set.complete && set.list.is_empty() && self.convert(value, param, Conversion::Argument).is_no()
    }
}

fn literal(typer: &Typer, expr: ExprId) -> Option<String> {
    let span = typer.program.expr_span(expr);
    let tokens = &typer.program.tokens;
    let mut k = tokens.at_offset(span.start);
    let mut text = String::new();
    while tokens.get(k).at < span.end {
        if tokens.get(k).kind != TokenKind::Text {
            return None;
        }
        let inner = typer.text_of(k).strip_prefix('"')?.strip_suffix('"')?;
        let mut chars = inner.chars();
        while let Some(c) = chars.next() {
            if c != '\\' {
                text.push(c);
            } else if matches!(chars.next()?, 'x' | '0'..='7') {
                return None;
            } else {
                text.push('.');
            }
        }
        k += 1;
    }
    Some(text)
}

fn read(text: &str) -> Read {
    let chars: Vec<char> = text.chars().collect();
    let (mut fields, mut k, mut next) = (Vec::new(), 0, 0);
    let mut numbered = false;
    while k < chars.len() {
        let c = chars[k];
        k += 1;
        if !matches!(c, '{' | '}') {
            continue;
        }
        if chars.get(k) == Some(&c) {
            k += 1;
            continue;
        }
        if c == '}' {
            return Read::Malformed;
        }
        let Some(index) = index(&chars, &mut k, &mut next, &mut numbered) else { return Read::Malformed };
        let mut field = Field { index, ..Field::default() };
        if chars.get(k) == Some(&':') {
            k += 1;
            field.spec = true;
            if matches!(chars.get(k + 1), Some('<' | '>' | '^')) && chars.get(k) != Some(&'{') {
                k += 2;
            } else if matches!(chars.get(k), Some('<' | '>' | '^')) {
                k += 1;
            } else {
                field.plus = chars.get(k) == Some(&'+');
                field.zero = chars.get(k + usize::from(field.plus)) == Some(&'0');
            }
            field.zero |= chars.get(k) == Some(&'0');
            field.mark = matches!(chars.get(k), Some('-' | '#'));
            while let Some(&c) = chars.get(k).filter(|&&c| c != '}') {
                k += 1;
                if c == '{' {
                    let Some(inner) = self::index(&chars, &mut k, &mut next, &mut numbered) else {
                        return Read::Malformed;
                    };
                    if chars.get(k) != Some(&'}') {
                        return Read::Malformed;
                    }
                    k += 1;
                    fields.push(Field { index: inner, size: true, spec: true, ..Field::default() });
                } else if c == '.' {
                    field.precision = true;
                } else if c == '%' && chars.get(k) == Some(&'}') {
                    field.letter = Some(c);
                } else if c.is_ascii_alphabetic() && c != 'L' || c == '?' {
                    let last = chars.get(k) == Some(&'}');
                    field.letter = last.then_some(if TYPES.contains(c) { c } else { '!' });
                    field.inside |= !last;
                }
            }
        }
        if chars.get(k) != Some(&'}') {
            return Read::Malformed;
        }
        k += 1;
        fields.push(field);
    }
    if numbered && next > 0 {
        return Read::Malformed;
    }
    Read::Fields(fields)
}

fn index(chars: &[char], k: &mut usize, next: &mut usize, numbered: &mut bool) -> Option<usize> {
    let start = *k;
    while chars.get(*k).is_some_and(char::is_ascii_digit) {
        *k += 1;
    }
    if start == *k {
        *next += 1;
        return matches!(chars.get(*k), Some(':' | '}')).then_some(*next - 1);
    }
    *numbered = true;
    chars[start..*k].iter().collect::<String>().parse().ok()
}

/// False only for pairs the compiler refuses.
fn fits(typer: &Typer, ty: QTy, field: &Field) -> bool {
    let is = |letters: &str| field.letter.is_some_and(|letter| letters.contains(letter));
    match typer.types.kind(ty.id) {
        TyKind::Number(Number::Float32 | Number::Float64) => !is("!dxcsbp%"),
        TyKind::Number(Number::Bool) => !is("!fc"),
        TyKind::Number(Number::Char) => !is("fs") && !field.precision,
        TyKind::Number(Number::Wchar) => true,
        TyKind::Number(_) => !is("!fspega?") && !field.precision && !field.inside,
        TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == "std::string" => {
            !is("dxfce?") && !field.plus && !field.zero && !field.mark && !field.size
        }
        TyKind::Class(Owner::Library(k), _) if typer.library.type_name(k) == "std::string_view" => !is("dxf"),
        TyKind::Pointer(to) if to.id == QTy::number(Number::Char).id => !is("xfp"),
        TyKind::Pointer(to) if to.id == TyId::VOID => !is("xf"),
        TyKind::Null => !is("xf"),
        TyKind::Array(element, _) if element.id == QTy::number(Number::Char).id => {
            !is("dfx") && !field.size && !field.zero
        }
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{State, Unit};
    use crate::model::analyze;

    #[test]
    fn a_formatter_may_write_any_type() {
        let text = |rest: &str| {
            let text = format!("enum class E {{ a }}; {rest} void f() {{ auto s = std::format(\"{{}}\", E::a); }}");
            let unit = Unit::new(&text, "f.em").expect("a readable unit");
            analyze(&unit, &State::default()).reports.len()
        };
        assert_eq!(text("struct G { };"), 1);
        assert_eq!(text("template<typename T> struct formatter { };"), 0);
        assert_eq!(text("std::string to_string(E e) { return \"\"; }"), 0);
    }

    #[test]
    fn formats_are_read_like_the_library_does() {
        let shown = |text: &str| match read(text) {
            Read::Malformed => "malformed".to_string(),
            Read::Fields(fields) => {
                let one = |field: Field| {
                    let marks = [(field.plus, '+'), (field.zero, '0'), (field.precision, '.'), (field.size, '#')];
                    let marks = marks.iter().filter(|(set, _)| *set).map(|(_, mark)| *mark);
                    format!("{}{}", field.index, marks.chain(field.letter).collect::<String>())
                };
                fields.into_iter().map(one).collect::<Vec<_>>().join(" ")
            }
        };
        assert_eq!(shown("a={} {{}} b={}"), "0 1");
        assert_eq!(shown("{:{}}"), "1# 0");
        assert_eq!(shown("{:.{}f} {:>8} {:02} {:X}"), "1# 0.f 2 30 4X");
        assert_eq!(shown("{1} {0:.2f}"), "1 0.f");
        assert_eq!(shown("{:x<8} {:<05} {:10} {:+05} {:+}"), "0 10 2 3+0 4+");
        assert_eq!(shown("{:q}"), "0!");
        for wrong in ["{0} {}", "{", "}", "{x}", "{:", "a } b", "{:{"] {
            assert_eq!(read(wrong), Read::Malformed, "{wrong}");
        }
    }
}

use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalPart {
    ClassHead,
    FieldAttribute,
    PureMethod,
    Initializer,
    Member,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Obligation {
    Member,
    QualifiedConstructor,
    Specifiers,
    StatementAttribute,
    LayoutAttribute,
    MethodAttribute,
    UnionAttribute,
    ParameterName,
    Namespace,
    DefaultLambda,
    DefaultReference,
    DefaultUse,
    LocalCapture,
    SetterCapture,
    Guide,
    TemplateHead,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalCheck {
    Syntax { part: Obligation, owner: u32, target: u32, at: u32 },
    Declaration { part: LocalPart, made: Option<u32> },
    DefaultArgument { call: u32, at: u32 },
    DefinitionLookup { body: u32, site: u32, at: u32 },
    ConstraintName { body: u32, at: u32 },
    Lookup,
    Formation { demand: u32, at: u32 },
    TemplateField { class: u32, at: u32 },
    NestedDefault { class: u32, object: u32, at: u32 },
    ClassUse,
    IndependentCall { class: u32, body: Option<u32> },
    ForwardMethod { body: u32, at: u32 },
    LinkDemand { body: u32, at: u32 },
    MethodField(u32),
    AccessorMember,
    AccessorCount,
    AccessorBody { body: u32, nested: bool },
    AccessorRead(u32),
    AccessorLiteral(u32),
    GetterReturn(usize),
    SelectedDeclaration { test: u32, selected: bool, start: u32, end: u32, at: u32 },
    SelectedOperation { body: u32, property: u32, setter: bool, at: u32 },
    BareReturn(usize),
    SpecializedReturn { head: usize, body: usize, bare: bool, call: Option<usize> },
    AccessorQuery(usize),
    SelectedQuery { body: u32, property: u32, setter: bool },
    LocalAccessor(u32),
    NestedAccessor(u32),
    StoredAccessor { body: u32, call: Option<u32> },
    RepeatedMember { first: usize, second: usize },
    ConversionHead,
    FieldLocal,
    FieldChoice { body: u32, at: u32 },
    CommonResult { body: u32, at: u32 },
    DeferredField { body: u32, block: u32 },
    NestedField { body: u32, block: u32 },
    LambdaResult,
    FieldQuery(usize),
    MissingType,
    Expression,
    Body(u32),
    Constant,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Finding {
    pub rule: &'static str,
    pub file: String,
    pub line: usize,
    pub message: String,
    pub offsets: Vec<usize>,
    pub advisory: bool,
    /// Found in the body of a template for known arguments, so in an arm of `if constexpr` that the compiler reads.
    pub in_instance: bool,
    pub local: Option<LocalCheck>,
    pub hint: Option<String>,
    pub unknown_value: Option<String>,
}

impl Finding {
    pub fn new(rule: &'static str, file: impl AsRef<str>, line: usize, message: impl Into<String>) -> Finding {
        Finding { rule, file: file.as_ref().to_string(), line, message: message.into(), ..Finding::default() }
    }

    pub fn with_offsets(mut self, offsets: Vec<usize>) -> Finding {
        self.offsets = offsets;
        self
    }

    #[cfg(feature = "flow")]
    pub(crate) fn add_checked_site(&mut self, unit: &super::Unit, at: usize) {
        if super::has_entry_point(unit) && super::opinion::Opinion::of(unit).is_some() {
            self.offsets.push(at);
        }
    }

    pub fn with_advisory(mut self, advisory: bool) -> Finding {
        self.advisory = advisory;
        self
    }

    pub fn with_hint(mut self, hint: Option<String>) -> Finding {
        self.hint = hint;
        self
    }
}

impl fmt::Display for Finding {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}: {}: {}", self.file, self.line, self.rule, self.message)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StripError(pub String);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LintInputError {
    pub path: String,
    pub reason: String,
}

impl LintInputError {
    pub fn new(path: impl Into<String>, reason: impl Into<String>) -> LintInputError {
        LintInputError { path: path.into(), reason: reason.into() }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LintError {
    Input(LintInputError),
    Strip(StripError),
    Recursion,
    Value(String),
    Runtime(String),
    Os(Option<String>, String),
}

impl fmt::Display for StripError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl fmt::Display for LintInputError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}: {}", self.path, self.reason)
    }
}

impl fmt::Display for LintError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            LintError::Input(error) => error.fmt(f),
            LintError::Strip(error) => error.fmt(f),
            LintError::Recursion => f.write_str("maximum recursion depth exceeded"),
            LintError::Value(text) | LintError::Runtime(text) | LintError::Os(_, text) => f.write_str(text),
        }
    }
}

impl std::error::Error for StripError {}
impl std::error::Error for LintInputError {}
impl std::error::Error for LintError {}

impl From<StripError> for LintError {
    fn from(error: StripError) -> LintError {
        LintError::Strip(error)
    }
}

impl From<LintInputError> for LintError {
    fn from(error: LintInputError) -> LintError {
        LintError::Input(error)
    }
}

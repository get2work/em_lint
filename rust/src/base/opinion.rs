#[cfg(feature = "model")]
mod reader;
#[cfg(all(test, feature = "model"))]
mod tests;

use super::{in_span, HashMap, HashSet, SpanIndex, Unit};

type Arity = (usize, Option<usize>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Meaning {
    Nothing,
    Library,
    Functions(Vec<Arity>),
    /// A local that a lambda needs a capture for, with the place of its declaration.
    Local(usize),
    Other,
}

#[derive(Default)]
pub struct Opinion {
    names: HashMap<usize, Meaning>,
    /// Names that nothing visible at their place can have.
    #[cfg(feature = "model")]
    missing: HashSet<usize>,
    declared: HashSet<usize>,
    types: HashSet<usize>,
    objects: HashSet<usize>,
    #[cfg(feature = "model")]
    entities: HashMap<usize, Entity>,
    /// A name the model has no answer for is left out.
    #[cfg(feature = "model")]
    targets: HashMap<usize, Target>,
    unsure: HashSet<usize>,
    later: HashSet<usize>,
    later_references: HashMap<usize, usize>,
    repeated: HashSet<usize>,
    refused_arguments: HashSet<usize>,
    open_calls: HashSet<usize>,
    unchecked_calls: HashSet<usize>,
    mixed_floats: HashSet<usize>,
    receivers: HashMap<usize, Receiver>,
    functions: HashMap<usize, Vec<usize>>,
    returns: HashMap<usize, usize>,
    needless: HashMap<usize, usize>,
    gives_a_value: HashMap<usize, bool>,
    /// The scope of every local; the outermost block of a function counts as the scope of its parameters.
    blocks: HashMap<usize, u32>,
    templates: SpanIndex,
    /// Templates nobody calls: the compiler looks up their names and nothing else.
    uncalled: SpanIndex,
    unread: SpanIndex,
}

struct Receiver {
    class: String,
    has_member: bool,
}

/// All declarations of one name in one scope. A class and a function there are two.
#[cfg(feature = "model")]
#[derive(Clone, Copy, PartialEq, Eq)]
struct Entity {
    scope: u32,
    name: crate::model::words::Symbol,
    is_type: bool,
    in_class: bool,
    is_virtual: bool,
}

#[cfg(feature = "model")]
enum Target {
    Entities(Vec<Entity>),
    /// Argument-dependent lookup can add functions of other namespaces.
    Call(Vec<Entity>),
    /// A member of an object whose class is not known.
    Member,
}

impl Opinion {
    /// Waits for the type check, so only a rule with something to report may ask.
    pub fn of(unit: &Unit) -> Option<&Opinion> {
        unit.cached(|| read(unit)).as_ref()
    }

    pub fn at(&self, at: usize) -> &Meaning {
        self.names.get(&at).filter(|_| self.is_compiled(at)).unwrap_or(&Meaning::Other)
    }

    #[cfg(feature = "model")]
    fn may_mean(&self, site: usize, declared: usize) -> bool {
        let Some(wanted) = self.entities.get(&declared) else { return true };
        if let Some(other) = self.entities.get(&site) {
            return wanted == other;
        }
        let is_wanted = |one: &Entity| {
            one == wanted || wanted.is_virtual && one.in_class && one.name == wanted.name && !one.is_type
        };
        match self.targets.get(&site) {
            None => true,
            Some(Target::Member) => wanted.in_class && !wanted.is_type,
            Some(Target::Call(all)) => !wanted.is_type && !wanted.in_class || all.iter().any(is_wanted),
            Some(Target::Entities(all)) => all.iter().any(is_wanted),
        }
    }

    fn is_undeclared(&self, at: usize) -> bool {
        self.names.get(&at) == Some(&Meaning::Nothing)
    }

    fn is_of_the_host(&self, at: usize) -> bool {
        matches!(self.at(at), Meaning::Library | Meaning::Nothing)
    }

    fn is_compiled(&self, at: usize) -> bool {
        !in_span(&self.uncalled, at)
    }

    fn names_a_declaration(&self, at: usize) -> bool {
        self.declared.contains(&at)
    }

    fn names_a_type(&self, at: usize) -> bool {
        self.types.contains(&at)
    }

    fn names_an_object(&self, at: usize) -> bool {
        self.objects.contains(&at)
    }

    fn is_unsure(&self, at: usize) -> bool {
        self.unsure.contains(&at)
    }

    fn is_declared_later(&self, at: usize) -> bool {
        self.later.contains(&at)
    }

    pub(crate) fn later_reference(&self, at: usize) -> Option<usize> {
        self.later_references.get(&at).copied()
    }

    fn is_repeated(&self, at: usize) -> bool {
        self.repeated.contains(&at)
    }

    fn refuses_arguments(&self, at: usize) -> bool {
        self.refused_arguments.contains(&at)
    }

    fn has_open_argument(&self, at: usize) -> bool {
        self.open_calls.contains(&at)
    }

    fn takes_anything(&self, at: usize) -> bool {
        self.unchecked_calls.contains(&at)
    }

    fn mixes_floats(&self, at: usize) -> bool {
        self.mixed_floats.contains(&at)
    }

    fn is_in_template(&self, at: usize) -> bool {
        in_span(&self.templates, at)
    }

    pub fn gives_a_value(&self, function: usize) -> bool {
        self.gives_a_value.get(&function) == Some(&true) && self.is_compiled(function)
    }

    pub fn returns_too_much(&self, at: usize, function: usize) -> bool {
        self.needless.get(&at) == Some(&function) && self.is_compiled(function)
    }

    pub fn returns_from(&self, at: usize, function: usize) -> bool {
        self.returns.get(&at) == Some(&function)
    }

    pub fn asks_for_a_value(&self, lambda: usize) -> bool {
        self.gives_a_value.get(&lambda) != Some(&false) && !in_span(&self.unread, lambda)
    }
}

macro_rules! asked {
    ($($name:ident $otherwise:literal)*) => { $(
        pub fn $name(unit: &Unit, at: usize) -> bool {
            Opinion::of(unit).map_or($otherwise, |opinion| opinion.$name(at))
        }
    )* };
}

asked! {
    has_open_argument false
    is_compiled true
    is_declared_later true
    is_in_template false
    is_of_the_host true
    is_repeated true
    is_undeclared true
    is_unsure false
    mixes_floats true
    names_a_declaration false
    names_a_type false
    names_an_object false
    refuses_arguments true
    takes_anything false
}

#[derive(Default)]
struct Demand {
    bodies: HashSet<u32>,
    required_calls: HashSet<u32>,
    defaults: HashMap<u32, Vec<u32>>,
    other_calls: HashMap<(u32, u32), std::sync::Arc<[u32]>>,
}

fn demand(unit: &Unit) -> &Demand {
    unit.cached(|| {
        #[cfg(feature = "model")]
        if let Ok(Some(analysis)) = crate::model::Analysis::wait(unit) {
            let read = |typer: &mut crate::model::typer::Typer| Demand {
                bodies: typer.demanded_bodies(),
                required_calls: typer.required_calls.clone(),
                defaults: typer.default_calls(),
                other_calls: typer.other_default_calls(),
            };
            return analysis.ask(read).unwrap_or_default();
        }
        Demand::default()
    })
}

pub(crate) fn is_demanded(unit: &Unit, at: usize) -> bool {
    demand(unit).bodies.contains(&(at as u32))
}

#[cfg(all(feature = "model", feature = "decl"))]
pub(crate) fn requires_body(unit: &Unit, at: usize) -> bool {
    demand(unit).required_calls.contains(&(at as u32))
}

pub(crate) fn calls_using_default(unit: &Unit, at: usize) -> &[u32] {
    demand(unit).defaults.get(&(at as u32)).map_or(&[], Vec::as_slice)
}

pub(crate) fn other_default_calls(unit: &Unit, call: u32, at: u32) -> &[u32] {
    demand(unit).other_calls.get(&(call, at)).map_or(&[], |calls| calls)
}

/// Whether the name at `site` can mean what the name at `declared` declares.
#[cfg(feature = "model")]
pub(crate) fn may_mean(unit: &Unit, site: usize, declared: usize) -> bool {
    Opinion::of(unit).is_none_or(|known| known.may_mean(site, declared))
}

#[cfg(not(feature = "model"))]
pub(crate) fn may_mean(_: &Unit, _: usize, _: usize) -> bool {
    true
}

pub fn are_in_one_block(unit: &Unit, first: usize, second: usize) -> bool {
    Opinion::of(unit).is_none_or(|known| {
        let (first, second) = (known.blocks.get(&first), known.blocks.get(&second));
        first.is_some() && first == second
    })
}

pub fn no_function_takes(unit: &Unit, at: usize, (fewest, most): Arity) -> bool {
    let takes = |&(low, high): &Arity| high.is_none_or(|high| fewest <= high) && most.is_none_or(|most| most >= low);
    Opinion::of(unit).is_none_or(|known| match known.at(at) {
        Meaning::Functions(all) => !all.iter().any(takes),
        _ => false,
    })
}

/// Whether `object` in `object.member` is of this class, and lacks the member if that is claimed.
pub fn is_received_by(unit: &Unit, member: usize, class: &str, is_missing: bool) -> bool {
    let short = |name: &str| {
        let name: String = name.split_whitespace().filter(|part| *part != "const").collect();
        let end = name.find('<').unwrap_or(name.len());
        name[name[..end].rfind(':').map_or(0, |k| k + 1)..].trim_end_matches(['*', '&']).to_string()
    };
    Opinion::of(unit).is_none_or(|known| {
        let found = known.receivers.get(&member);
        found.is_some_and(|one| short(&one.class) == short(class) && !(is_missing && one.has_member))
    })
}

pub fn means_function(unit: &Unit, at: usize, declared: impl Fn(usize) -> bool) -> bool {
    let functions = Opinion::of(unit).and_then(|known| known.functions.get(&at));
    functions.is_some_and(|all| all.iter().any(|&one| declared(one)))
}

/// Also where the file could not be read as a program.
#[cfg(feature = "model")]
pub fn lacks_a_name(unit: &Unit, at: usize) -> bool {
    !matches!(crate::model::Analysis::wait(unit), Ok(Some(_)))
        || Opinion::of(unit).is_none_or(|known| known.missing.contains(&at))
}

#[cfg(feature = "model")]
fn read(unit: &Unit) -> Option<Opinion> {
    crate::model::Analysis::wait(unit).is_ok().then(|| reader::read(unit).unwrap_or_default())
}

#[cfg(not(feature = "model"))]
fn read(_: &Unit) -> Option<Opinion> {
    None
}

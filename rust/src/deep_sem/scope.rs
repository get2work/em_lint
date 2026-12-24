use std::cell::RefCell;

use crate::base::HashMap;

use super::types::{Aliases, DValue, Env, Ty};

pub(super) type Root<V> = RefCell<HashMap<Ty, V>>;

pub(super) struct Layer<'p, V> {
    parent: Option<&'p Layer<'p, V>>,
    root: &'p Root<V>,
    at_root: bool,
    names: HashMap<Ty, V>,
}

pub(super) type Scope<'p> = Layer<'p, DValue>;
pub(super) type Types<'p> = Layer<'p, Ty>;

impl<'p, V: Clone> Layer<'p, V> {
    pub fn root(root: &'p Root<V>) -> Self {
        Layer { at_root: true, ..Layer::body(root) }
    }

    pub fn body(root: &'p Root<V>) -> Self {
        Layer { parent: None, root, at_root: false, names: HashMap::default() }
    }

    pub fn child(&'p self) -> Layer<'p, V> {
        Layer { parent: Some(self), root: self.root, at_root: false, names: HashMap::default() }
    }

    pub fn is_root(&self) -> bool {
        self.at_root
    }

    pub fn set(&mut self, name: Ty, value: V) {
        if self.at_root {
            self.root.borrow_mut().insert(name, value);
        } else {
            self.names.insert(name, value);
        }
    }

    fn find<T>(&self, name: &str, read: impl Fn(&V) -> T) -> Option<T> {
        let mut layer = Some(self);
        while let Some(at) = layer {
            if let Some(value) = at.names.get(name) {
                return Some(read(value));
            }
            layer = at.parent;
        }
        self.root.borrow().get(name).map(read)
    }

    pub fn local_names(&self) -> impl Iterator<Item = &Ty> {
        std::iter::successors(Some(self), |layer| layer.parent).flat_map(|layer| layer.names.keys())
    }
}

impl Scope<'_> {
    pub fn is_lambda(&self, name: &str) -> bool {
        self.find(name, |value| value.lambda.is_some()).unwrap_or(false)
    }
}

impl Env for Scope<'_> {
    fn value(&self, name: &str) -> Option<DValue> {
        self.find(name, DValue::clone)
    }

    fn has(&self, name: &str) -> bool {
        self.find(name, |_| ()).is_some()
    }
}

impl Aliases for Types<'_> {
    fn alias(&self, name: &str) -> Option<Ty> {
        self.find(name, Ty::clone)
    }
}

pub(super) struct ExprEnv<'a> {
    pub outer: &'a Scope<'a>,
    pub reduced: Vec<(String, DValue)>,
}

impl ExprEnv<'_> {
    fn reduced(&self, name: &str) -> Option<&DValue> {
        if self.reduced.is_empty() || !name.starts_with("__deep_") {
            return None;
        }
        self.reduced.iter().find(|(key, _)| key == name).map(|(_, value)| value)
    }
}

impl Env for ExprEnv<'_> {
    fn value(&self, name: &str) -> Option<DValue> {
        self.reduced(name).cloned().or_else(|| self.outer.value(name))
    }

    fn has(&self, name: &str) -> bool {
        self.reduced(name).is_some() || self.outer.has(name)
    }
}

pub(super) struct Unshadowed<'a> {
    pub outer: &'a Types<'a>,
    pub hidden: Vec<Ty>,
    pub renamed: Vec<(String, Ty)>,
}

impl Aliases for Unshadowed<'_> {
    fn alias(&self, name: &str) -> Option<Ty> {
        if let Some((_, kind)) = self.renamed.iter().find(|(key, _)| key == name) {
            return Some(kind.clone());
        }
        if self.hidden.iter().any(|hidden| hidden.as_str() == name) {
            return None;
        }
        self.outer.alias(name)
    }
}

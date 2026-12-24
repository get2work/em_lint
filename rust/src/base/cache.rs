use std::any::{Any, TypeId};
use std::sync::{Arc, OnceLock};

pub type Shared<T> = Arc<T>;

#[derive(Default)]
pub struct Cache {
    first: OnceLock<Box<Node>>,
}

struct Node {
    key: TypeId,
    value: OnceLock<Box<dyn Any + Send + Sync>>,
    next: OnceLock<Box<Node>>,
}

impl Cache {
    pub fn get_or_build<T: Send + Sync + 'static>(&self, build: impl FnOnce() -> T) -> &T {
        let key = TypeId::of::<T>();
        let mut slot = &self.first;
        let node = loop {
            let node = slot.get_or_init(|| Box::new(Node { key, value: OnceLock::new(), next: OnceLock::new() }));
            if node.key == key {
                break node;
            }
            slot = &node.next;
        };
        node.value.get_or_init(|| Box::new(build())).downcast_ref().expect("stored under its own type")
    }
}

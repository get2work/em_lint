use std::any::Any;
use std::num::NonZero;
use std::panic::{catch_unwind, resume_unwind, AssertUnwindSafe};
use std::sync::Mutex;
use std::thread::{available_parallelism, scope, Builder};

use super::panic_text;
use crate::base::LintError;

const STACK: usize = 512 << 20;
const THREADS: usize = 4;

type Made = Box<dyn Any + Send>;
type Job<'a> = Box<dyn FnOnce() -> Made + Send + 'a>;

#[derive(Default)]
pub struct Ahead {
    done: Vec<(&'static str, std::thread::Result<Made>)>,
    pub failures: Vec<String>,
}

#[derive(Default)]
pub struct Jobs<'a>(Vec<(&'static str, Job<'a>)>);

impl<'a> Jobs<'a> {
    pub fn add<T: Send + 'static>(&mut self, name: &'static str, work: impl FnOnce() -> T + Send + 'a) {
        self.0.push((name, Box::new(move || Box::new(work()))));
    }

    pub fn run(self) -> Vec<(&'static str, std::thread::Result<Made>)> {
        let (jobs, done) = (Mutex::new(self.0.into_iter()), Mutex::new(Vec::new()));
        let work = || loop {
            let next = jobs.lock().expect("no job runs under the lock").next();
            let Some((name, job)) = next else { break };
            let result = catch_unwind(AssertUnwindSafe(job));
            done.lock().expect("no job runs under the lock").push((name, result));
        };
        scope(|scope| {
            for _ in 1..available_parallelism().map_or(1, NonZero::get).min(THREADS) {
                if Builder::new().stack_size(STACK).spawn_scoped(scope, work).is_err() {
                    break;
                }
            }
            work();
        });
        done.into_inner().expect("no job runs under the lock")
    }
}

impl Ahead {
    pub fn run(&mut self, jobs: Jobs) {
        self.done = jobs.run();
    }

    pub fn take<T: 'static>(&mut self, name: &str, build: impl FnOnce() -> T) -> Option<T> {
        let result = match self.done.iter().position(|(own, _)| *own == name) {
            Some(k) => self.done.swap_remove(k).1.map(|made| *made.downcast().expect("one type per name")),
            None => catch_unwind(AssertUnwindSafe(build)),
        };
        match result {
            Ok(made) => Some(made),
            Err(payload) if payload.is::<LintError>() => resume_unwind(payload),
            Err(payload) => {
                self.stopped(name, &format!("internal error: {}", panic_text(&*payload)));
                None
            }
        }
    }

    pub fn stopped(&mut self, name: &str, reason: &str) {
        self.failures.push(format!("the check `{name}` stopped ({reason}); the other checks are complete"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn results_and_panics_wait_until_they_are_asked_for() {
        let mut jobs = Jobs::default();
        for (k, name) in ["a", "b", "c", "d", "e", "f"].into_iter().enumerate() {
            jobs.add(name, move || if k == 3 { panic!("index {k}") } else { k });
        }
        let mut ahead = Ahead::default();
        ahead.run(jobs);
        assert_eq!(["f", "a", "c"].map(|name| ahead.take(name, || 9usize)), [Some(5), Some(0), Some(2)]);
        assert_eq!(ahead.take("a", || 9usize), Some(9));
        assert!(ahead.failures.is_empty());
        assert_eq!(ahead.take::<usize>("d", || 9), None);
        assert_eq!(ahead.failures.len(), 1);
        assert_eq!(ahead.take("e", || 9usize), Some(4));
    }

    #[test]
    fn a_panic_ends_one_check_only() {
        let mut ahead = Ahead::default();
        assert_eq!(ahead.take("scope", || 1), Some(1));
        assert_eq!(ahead.take::<usize>("return", || panic!("index {}", 3)), None);
        assert_eq!(ahead.take("member", || 2), Some(2));
        assert_eq!(
            ahead.failures,
            ["the check `return` stopped (internal error: index 3); the other checks are complete"]
        );
        let deep =
            catch_unwind(AssertUnwindSafe(|| ahead.take("order", || resume_unwind(Box::new(LintError::Recursion)))));
        assert!(deep.is_err_and(|payload| payload.is::<LintError>()));
    }
}

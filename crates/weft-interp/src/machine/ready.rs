//! The ready tasks of the machine or of a simulation, and the seeded choice of
//! the next one (ADR 0010).
//!
//! The choice of the task and the choice of its worker use two generators. So
//! the order of the tasks depends only on the seed, not on the number of
//! workers.

use crate::rng::Rng;
use crate::value::TaskId;

/// The salt of the generator that picks workers.
const PLACE_SALT: u64 = 0x57EA_1000_3A17_0B5D;

/// A ready task and the worker that has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    task: TaskId,
    worker: usize,
    /// An idle worker may take the task.
    stealable: bool,
}

/// A task that the scheduler picked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pick {
    /// The task.
    pub task: TaskId,
    /// The worker that had the task.
    pub from: usize,
    /// The worker that runs it. It is not `from` if an idle worker took the task.
    pub to: usize,
}

/// The ready tasks of a set of virtual workers, and their scheduler.
#[derive(Clone, Debug)]
pub struct ReadyTasks {
    /// In the order in which the tasks became ready.
    entries: Vec<Entry>,
    /// The number of ready tasks of each worker. It has at least one worker.
    load: Vec<usize>,
    /// Picks the next task.
    order: Rng,
    /// Picks the worker of a stealable task.
    place: Rng,
}

impl ReadyTasks {
    /// No ready task, for `workers` workers (at least 1).
    pub fn new(seed: u64, workers: usize) -> Self {
        Self {
            entries: Vec::new(),
            load: vec![0; workers.max(1)],
            order: Rng::new(seed),
            place: Rng::new(seed ^ PLACE_SALT),
        }
    }

    /// Returns true if no task is ready.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the number of ready tasks.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns a value in `0..n` from the generator of the order.
    pub fn choose(&mut self, n: usize) -> usize {
        self.order.below(n)
    }

    /// Adds a ready task to `worker`, and returns the worker that has it.
    pub fn push(&mut self, task: TaskId, worker: usize, stealable: bool) -> usize {
        let worker = worker % self.load.len();
        self.load[worker] += 1;
        self.entries.push(Entry {
            task,
            worker,
            stealable,
        });
        worker
    }

    /// Takes the ready task number `i`. Its worker runs it, or an idle worker
    /// if the task is stealable.
    pub fn take(&mut self, i: usize) -> Option<Pick> {
        if i >= self.entries.len() {
            return None;
        }
        let Entry {
            task,
            worker: from,
            stealable,
        } = self.entries.remove(i);
        let mut to = from;
        if stealable {
            // The choices: the worker of the task, and each other idle worker.
            let idle = |&w: &usize| w != from && self.load[w] == 0;
            let n = (0..self.load.len()).filter(idle).count();
            let k = self.place.below(n + 1);
            if k > 0 {
                to = (0..self.load.len()).filter(idle).nth(k - 1).unwrap_or(from);
            }
        }
        self.load[from] -= 1;
        Some(Pick { task, from, to })
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn a_pinned_task_stays_on_its_worker() {
        for seed in 0..50 {
            let mut r = ReadyTasks::new(seed, 4);
            assert_eq!(r.push(7, 6, false), 2);
            let p = r.take(0).unwrap();
            assert_eq!((p.task, p.from, p.to), (7, 2, 2));
            assert!(r.is_empty());
        }
    }

    #[test]
    fn only_an_idle_worker_takes_a_stealable_task() {
        let mut to = std::collections::BTreeSet::new();
        for seed in 0..200 {
            let mut r = ReadyTasks::new(seed, 4);
            r.push(0, 0, true);
            r.push(1, 1, false);
            to.insert(r.take(0).unwrap().to);
        }
        assert_eq!(to.into_iter().collect::<Vec<_>>(), [0, 2, 3]);
    }

    #[test]
    fn take_out_of_range_changes_nothing() {
        let mut r = ReadyTasks::new(0, 1);
        r.push(3, 0, true);
        assert_eq!(r.take(1), None);
        assert_eq!(r.len(), 1);
    }

    proptest! {
        /// Each task that goes in comes out once, and the order of the tasks
        /// does not depend on the workers.
        #[test]
        fn the_order_is_a_permutation_for_each_number_of_workers(
            seed in any::<u64>(),
            tasks in proptest::collection::vec((0usize..9, any::<bool>()), 0..12),
            workers in 1usize..9,
        ) {
            let run = |workers: usize| {
                let mut r = ReadyTasks::new(seed, workers);
                for (t, (w, stealable)) in tasks.iter().enumerate() {
                    r.push(t, *w, *stealable);
                }
                let mut out = Vec::new();
                while !r.is_empty() {
                    let i = r.choose(r.len());
                    out.push(r.take(i).unwrap().task);
                }
                assert!(r.load.iter().all(|&n| n == 0));
                out
            };
            let out = run(workers);
            prop_assert_eq!(&out, &run(1));
            let mut sorted = out;
            sorted.sort_unstable();
            prop_assert_eq!(sorted, (0..tasks.len()).collect::<Vec<_>>());
        }
    }
}

//! The mode rules of the tasks, with exact postconditions (track P, "The
//! rules of signatures, calls and tasks as built" in `docs/plan/core-ir.md`
//! 6).
//!
//! - [`fork_captures`]: W0401 (`nonportable_capture(T, V)`) and W0403
//!   (`shared_mut_capture(T, V)`): a fork branch captures only portable
//!   values, and a write through a captured reference needs `uniq`.
//! - [`stealable`]: `stealable(T) :- task(T), !pinned(T).` The runtime can
//!   move a stealable task to another worker. `pinned` is the least
//!   relation of its four rules (`s_pinned`): the least set of tasks that
//!   holds each task of the first three rules (`s_pin_base`) and each task
//!   that starts a task of the set (`spawns_in`).
//!
//! A task that the checker calls stealable when the spec pins it could run
//! on another worker and share a nonportable value with the task that
//! starts it. So the postcondition of [`stealable`] is exact.
//!
//! The functions give `None` only when a task of the facts is out of range.
//!
//! `proofs/link` includes this file (`proofs/link/src/vrules_link.rs`).

// The Verus code compares lengths and returns early in the forms that
// Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::if_not_else,
    clippy::nonminimal_bool,
    clippy::wildcard_imports
)]

use crate::dataflow::*;
use crate::flows::*;
use crate::ids::*;
use crate::sig_rules::*;
use vstd::prelude::*;

verus! {

/// The facts of the task rules of one function.
pub struct TaskFacts<'a> {
    /// The count of tasks: `task(T)` for each task below it.
    pub tasks: usize,
    /// `fork_task(T)`, for each task.
    pub fork: &'a [bool],
    /// `nonportable(V)`, for each variable.
    pub nonportable: &'a [bool],
    /// `uniq(V)`, for each variable.
    pub uniq: &'a [bool],
    /// `captures(T, V)`.
    pub captures: &'a [(TaskId, VarId)],
    /// `mut_through(T, V)`.
    pub mut_through: &'a [(TaskId, VarId)],
    /// `opaque(T)`.
    pub opaque: &'a [TaskId],
    /// `spawns_in(T, U)`.
    pub spawns_in: &'a [(TaskId, TaskId)],
}

/// Each task of the facts is below the count of tasks.
pub open spec fn s_tasks_in(f: TaskFacts) -> bool {
    &&& forall|k: int| 0 <= k < f.captures@.len() ==> (#[trigger] f.captures@[k]).0.spec_ix() < f.tasks
    &&& forall|k: int| 0 <= k < f.mut_through@.len() ==> (#[trigger] f.mut_through@[k]).0.spec_ix() < f.tasks
    &&& forall|k: int| 0 <= k < f.opaque@.len() ==> (#[trigger] f.opaque@[k]).spec_ix() < f.tasks
    &&& forall|k: int| 0 <= k < f.spawns_in@.len() ==> (#[trigger] f.spawns_in@[k]).0.spec_ix() < f.tasks
        && f.spawns_in@[k].1.spec_ix() < f.tasks
}

/// `nonportable_capture(T, V) :- fork_task(T), captures(T, V), nonportable(V).`
pub open spec fn s_nonportable_capture(f: TaskFacts, x: (TaskId, VarId)) -> bool {
    &&& spec_flag(f.fork@, x.0.spec_ix() as int)
    &&& f.captures@.contains(x)
    &&& spec_flag(f.nonportable@, x.1.spec_ix() as int)
}

/// `shared_mut_capture(T, V) :- fork_task(T), captures(T, V), mut_through(T, V), !uniq(V).`
pub open spec fn s_shared_mut_capture(f: TaskFacts, x: (TaskId, VarId)) -> bool {
    &&& spec_flag(f.fork@, x.0.spec_ix() as int)
    &&& f.captures@.contains(x)
    &&& f.mut_through@.contains(x)
    &&& !spec_flag(f.uniq@, x.1.spec_ix() as int)
}

/// The capture `x` pins its task: `nonportable(V)`, or
/// `mut_through(T, V), !uniq(V)`.
pub open spec fn s_pins(f: TaskFacts, x: (TaskId, VarId)) -> bool {
    ||| spec_flag(f.nonportable@, x.1.spec_ix() as int)
    ||| f.mut_through@.contains(x) && !spec_flag(f.uniq@, x.1.spec_ix() as int)
}

/// The first three rules of `pinned`:
/// `pinned(T) :- captures(T, V), nonportable(V).`
/// `pinned(T) :- captures(T, V), mut_through(T, V), !uniq(V).`
/// `pinned(T) :- opaque(T).`
pub open spec fn s_pin_base(f: TaskFacts, t: int) -> bool {
    ||| exists|k: int| 0 <= k < f.captures@.len() && (#[trigger] f.captures@[k]).0.spec_ix() as int == t && s_pins(f, f.captures@[k])
    ||| exists|k: int| 0 <= k < f.opaque@.len() && (#[trigger] f.opaque@[k]).spec_ix() as int == t
}

/// The set `s` is closed under the four rules of `pinned`. The fourth rule
/// is `pinned(T) :- spawns_in(T, U), pinned(U).`
pub open spec fn s_pin_closed(f: TaskFacts, s: Set<int>) -> bool {
    &&& forall|t: int| #[trigger] s_pin_base(f, t) ==> s.contains(t)
    &&& forall|k: int|
        0 <= k < f.spawns_in@.len() && s.contains((#[trigger] f.spawns_in@[k]).1.spec_ix() as int) ==> s.contains(
            f.spawns_in@[k].0.spec_ix() as int,
        )
}

/// `pinned(T)`: the task `t` is in each set that is closed under the rules
/// of `pinned`, so it is in the least relation of the rules.
pub open spec fn s_pinned(f: TaskFacts, t: int) -> bool {
    forall|s: Set<int>| #[trigger] s_pin_closed(f, s) ==> s.contains(t)
}

/// `stealable(T) :- task(T), !pinned(T).`
pub open spec fn s_stealable(f: TaskFacts, t: int) -> bool {
    0 <= t < f.tasks && !s_pinned(f, t)
}

/// Returns true if each task of the facts is below the count of tasks.
fn tasks_in(f: &TaskFacts) -> (r: bool)
    ensures
        r == s_tasks_in(*f),
{
    let n = f.tasks;
    let mut k: usize = 0;
    while k < f.captures.len()
        invariant
            n == f.tasks,
            k <= f.captures@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] f.captures@[j]).0.spec_ix() < n,
        decreases f.captures@.len() - k,
    {
        if f.captures[k].0.ix() >= n {
            return false;
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < f.mut_through.len()
        invariant
            n == f.tasks,
            k <= f.mut_through@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] f.mut_through@[j]).0.spec_ix() < n,
        decreases f.mut_through@.len() - k,
    {
        if f.mut_through[k].0.ix() >= n {
            return false;
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < f.opaque.len()
        invariant
            n == f.tasks,
            k <= f.opaque@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] f.opaque@[j]).spec_ix() < n,
        decreases f.opaque@.len() - k,
    {
        if f.opaque[k].ix() >= n {
            return false;
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < f.spawns_in.len()
        invariant
            n == f.tasks,
            k <= f.spawns_in@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] f.spawns_in@[j]).0.spec_ix() < n && f.spawns_in@[j].1.spec_ix() < n,
        decreases f.spawns_in@.len() - k,
    {
        if f.spawns_in[k].0.ix() >= n || f.spawns_in[k].1.ix() >= n {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns the flag `i` of `s`, or false out of range (`spec_flag`).
fn flag(s: &[bool], i: usize) -> (r: bool)
    ensures
        r == spec_flag(s@, i as int),
{
    i < s.len() && s[i]
}

/// Returns true if `mut_through` has `x`. `by` is the index of
/// `mut_through` by task.
fn has_mut(f: &TaskFacts, by: &Vec<Vec<usize>>, x: (TaskId, VarId)) -> (r: bool)
    requires
        x.0.spec_ix() < f.tasks,
        by@.len() == f.tasks,
        forall|a: int, j: int| 0 <= a < f.tasks ==> (#[trigger] s_row_has(by@[a]@, j) <==> (0 <= j < f.mut_through@.len()
            && f.mut_through@[j].0.spec_ix() as int == a)),
        forall|a: int, j: int| 0 <= a < f.tasks && 0 <= j < by@[a]@.len() ==> #[trigger] by@[a]@[j] < f.mut_through@.len(),
    ensures
        r == f.mut_through@.contains(x),
{
    let row = &by[x.0.ix()];
    let mut t: usize = 0;
    while t < row.len()
        invariant
            x.0.spec_ix() < f.tasks,
            t <= row@.len(),
            row@ == by@[x.0.spec_ix() as int]@,
            forall|j: int| 0 <= j < row@.len() ==> #[trigger] row@[j] < f.mut_through@.len(),
            forall|j: int| 0 <= j < f.mut_through@.len() ==> (s_row_has(row@, j) <==> #[trigger] f.mut_through@[j].0.spec_ix()
                == x.0.spec_ix()),
            forall|t2: int| 0 <= t2 < t ==> #[trigger] f.mut_through@[row@[t2] as int] != x,
        decreases row@.len() - t,
    {
        let j = row[t];
        let y = f.mut_through[j];
        proof {
            assert(s_row_has(row@, j as int));
            TaskId::lemma_ix_inj(y.0, x.0);
            VarId::lemma_ix_inj(y.1, x.1);
        }
        if y.1.ix() == x.1.ix() {
            proof {
                assert(f.mut_through@[j as int] == x);
            }
            return true;
        }
        t += 1;
    }
    proof {
        if f.mut_through@.contains(x) {
            let j = choose|j: int| 0 <= j < f.mut_through@.len() && f.mut_through@[j] == x;
            assert(s_row_has(row@, j));
            let t2 = choose|t2: int| 0 <= t2 < row@.len() && row@[t2] as int == j;
            assert(f.mut_through@[row@[t2] as int] == f.mut_through@[j]);
        }
    }
    false
}

/// The two lists of [`fork_captures`]: W0401 and W0403.
pub struct ForkHits {
    /// `nonportable_capture(T, V)`.
    pub nonportable: Vec<(TaskId, VarId)>,
    /// `shared_mut_capture(T, V)`.
    pub shared_mut: Vec<(TaskId, VarId)>,
}

/// W0401 and W0403: `nonportable_capture(T, V)` and
/// `shared_mut_capture(T, V)`. It gives `None` only when a task of the
/// facts is out of range.
pub fn fork_captures(f: &TaskFacts) -> (r: Option<ForkHits>)
    ensures
        r is None <==> !s_tasks_in(*f),
        r matches Some(h) ==> forall|x: (TaskId, VarId)| #[trigger] h.nonportable@.contains(x) == s_nonportable_capture(*f, x),
        r matches Some(h) ==> forall|x: (TaskId, VarId)| #[trigger] h.shared_mut@.contains(x) == s_shared_mut_capture(*f, x),
{
    if !tasks_in(f) {
        return None;
    }
    let by = by_key2(f.tasks, f.mut_through);
    let mut np: Vec<(TaskId, VarId)> = Vec::new();
    let mut sm: Vec<(TaskId, VarId)> = Vec::new();
    let mut k: usize = 0;
    while k < f.captures.len()
        invariant
            s_tasks_in(*f),
            k <= f.captures@.len(),
            by@.len() == f.tasks,
            forall|a: int, j: int| 0 <= a < f.tasks ==> (#[trigger] s_row_has(by@[a]@, j) <==> (0 <= j < f.mut_through@.len()
                && f.mut_through@[j].0.spec_ix() as int == a)),
            forall|a: int, j: int| 0 <= a < f.tasks && 0 <= j < by@[a]@.len() ==> #[trigger] by@[a]@[j] < f.mut_through@.len(),
            forall|x: (TaskId, VarId)| #[trigger] np@.contains(x) == exists|k2: int|
                0 <= k2 < k && #[trigger] f.captures@[k2] == x && spec_flag(f.fork@, x.0.spec_ix() as int)
                    && spec_flag(f.nonportable@, x.1.spec_ix() as int),
            forall|x: (TaskId, VarId)| #[trigger] sm@.contains(x) == exists|k2: int|
                0 <= k2 < k && #[trigger] f.captures@[k2] == x && spec_flag(f.fork@, x.0.spec_ix() as int)
                    && f.mut_through@.contains(x) && !spec_flag(f.uniq@, x.1.spec_ix() as int),
        decreases f.captures@.len() - k,
    {
        let x = f.captures[k];
        let (t, v) = x;
        let fork = flag(f.fork, t.ix());
        let hit_np = fork && flag(f.nonportable, v.ix());
        let hit_sm = fork && has_mut(f, &by, x) && !flag(f.uniq, v.ix());
        let ghost old_np = np@;
        let ghost old_sm = sm@;
        if hit_np {
            np.push(x);
        }
        if hit_sm {
            sm.push(x);
        }
        proof {
            assert forall|y: (TaskId, VarId)| #[trigger] np@.contains(y) == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                    && spec_flag(f.nonportable@, y.1.spec_ix() as int) by {
                if hit_np {
                    lemma_push_value(old_np, x, y);
                }
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                    && spec_flag(f.nonportable@, y.1.spec_ix() as int) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                        && spec_flag(f.nonportable@, y.1.spec_ix() as int);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] f.captures@[k3] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                            && spec_flag(f.nonportable@, y.1.spec_ix() as int));
                    }
                }
            }
            assert forall|y: (TaskId, VarId)| #[trigger] sm@.contains(y) == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                    && f.mut_through@.contains(y) && !spec_flag(f.uniq@, y.1.spec_ix() as int) by {
                if hit_sm {
                    lemma_push_value(old_sm, x, y);
                }
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                    && f.mut_through@.contains(y) && !spec_flag(f.uniq@, y.1.spec_ix() as int) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] f.captures@[k2] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                        && f.mut_through@.contains(y) && !spec_flag(f.uniq@, y.1.spec_ix() as int);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] f.captures@[k3] == y && spec_flag(f.fork@, y.0.spec_ix() as int)
                            && f.mut_through@.contains(y) && !spec_flag(f.uniq@, y.1.spec_ix() as int));
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|y: (TaskId, VarId)| #[trigger] np@.contains(y) == s_nonportable_capture(*f, y) by {
            if s_nonportable_capture(*f, y) {
                let k2 = choose|k2: int| 0 <= k2 < f.captures@.len() && f.captures@[k2] == y;
                assert(f.captures@[k2] == y);
            }
        }
        assert forall|y: (TaskId, VarId)| #[trigger] sm@.contains(y) == s_shared_mut_capture(*f, y) by {
            if s_shared_mut_capture(*f, y) {
                let k2 = choose|k2: int| 0 <= k2 < f.captures@.len() && f.captures@[k2] == y;
                assert(f.captures@[k2] == y);
            }
        }
    }
    Some(ForkHits { nonportable: np, shared_mut: sm })
}

/// The flags of the first three rules of `pinned` for each task.
fn pin_base(f: &TaskFacts) -> (base: Vec<bool>)
    requires
        s_tasks_in(*f),
    ensures
        base@.len() == f.tasks,
        forall|t: int| 0 <= t < f.tasks ==> #[trigger] base@[t] == s_pin_base(*f, t),
        forall|t: int| #[trigger] s_pin_base(*f, t) ==> 0 <= t < f.tasks,
{
    let by = by_key2(f.tasks, f.mut_through);
    let mut base: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < f.tasks
        invariant
            i <= f.tasks,
            base@.len() == i,
            forall|t: int| 0 <= t < i ==> !(#[trigger] base@[t]),
        decreases f.tasks - i,
    {
        base.push(false);
        i += 1;
    }
    let mut k: usize = 0;
    while k < f.captures.len()
        invariant
            s_tasks_in(*f),
            k <= f.captures@.len(),
            base@.len() == f.tasks,
            by@.len() == f.tasks,
            forall|a: int, j: int| 0 <= a < f.tasks ==> (#[trigger] s_row_has(by@[a]@, j) <==> (0 <= j < f.mut_through@.len()
                && f.mut_through@[j].0.spec_ix() as int == a)),
            forall|a: int, j: int| 0 <= a < f.tasks && 0 <= j < by@[a]@.len() ==> #[trigger] by@[a]@[j] < f.mut_through@.len(),
            forall|t: int| 0 <= t < f.tasks ==> #[trigger] base@[t] == exists|k2: int|
                0 <= k2 < k && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t && s_pins(*f, f.captures@[k2]),
        decreases f.captures@.len() - k,
    {
        let x = f.captures[k];
        let (t, v) = x;
        let pins = flag(f.nonportable, v.ix()) || (has_mut(f, &by, x) && !flag(f.uniq, v.ix()));
        let ghost old = base@;
        if pins {
            base.set(t.ix(), true);
        }
        proof {
            assert forall|t2: int| 0 <= t2 < f.tasks implies #[trigger] base@[t2] == exists|k2: int|
                0 <= k2 < k + 1 && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t2 && s_pins(*f, f.captures@[k2]) by {
                if exists|k2: int| 0 <= k2 < k + 1 && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t2 && s_pins(*f, f.captures@[k2]) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t2
                        && s_pins(*f, f.captures@[k2]);
                    if k2 < k {
                        assert(old[t2]);
                    }
                }
                if t2 == t.spec_ix() as int && pins {
                    assert(f.captures@[k as int].0.spec_ix() as int == t2);
                }
            }
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < f.opaque.len()
        invariant
            s_tasks_in(*f),
            k <= f.opaque@.len(),
            base@.len() == f.tasks,
            forall|t: int| 0 <= t < f.tasks ==> #[trigger] base@[t] == ((exists|k2: int|
                0 <= k2 < f.captures@.len() && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t && s_pins(*f, f.captures@[k2]))
                || exists|k2: int| 0 <= k2 < k && (#[trigger] f.opaque@[k2]).spec_ix() as int == t),
        decreases f.opaque@.len() - k,
    {
        let t = f.opaque[k];
        let ghost old = base@;
        base.set(t.ix(), true);
        proof {
            assert forall|t2: int| 0 <= t2 < f.tasks implies #[trigger] base@[t2] == ((exists|k2: int|
                0 <= k2 < f.captures@.len() && (#[trigger] f.captures@[k2]).0.spec_ix() as int == t2 && s_pins(*f, f.captures@[k2]))
                || exists|k2: int| 0 <= k2 < k + 1 && (#[trigger] f.opaque@[k2]).spec_ix() as int == t2) by {
                if exists|k2: int| 0 <= k2 < k + 1 && (#[trigger] f.opaque@[k2]).spec_ix() as int == t2 {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && (#[trigger] f.opaque@[k2]).spec_ix() as int == t2;
                    if k2 < k {
                        assert(old[t2]);
                    }
                }
                if t2 == t.spec_ix() as int {
                    assert(f.opaque@[k as int].spec_ix() as int == t2);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|t: int| #[trigger] s_pin_base(*f, t) implies 0 <= t < f.tasks by {
            if exists|k: int| 0 <= k < f.captures@.len() && (#[trigger] f.captures@[k]).0.spec_ix() as int == t && s_pins(*f, f.captures@[k]) {
                let k = choose|k: int| 0 <= k < f.captures@.len() && (#[trigger] f.captures@[k]).0.spec_ix() as int == t
                    && s_pins(*f, f.captures@[k]);
                assert(f.captures@[k].0.spec_ix() < f.tasks);
            } else {
                let k = choose|k: int| 0 <= k < f.opaque@.len() && (#[trigger] f.opaque@[k]).spec_ix() as int == t;
                assert(f.opaque@[k].spec_ix() < f.tasks);
            }
        }
    }
    base
}

/// The graph of `spawns_in` (the row form `rows`) with the edges reversed
/// is `succ`: an edge from `U` to `T` for each `spawns_in(T, U)`.
pub open spec fn s_spawn_graph(f: TaskFacts, succ: Seq<Seq<usize>>) -> bool {
    &&& succ.len() == f.tasks
    &&& forall|u: int, t: int| #[trigger] spec_edge(succ, u, t) <==> exists|k: int|
        0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == u
            && f.spawns_in@[k].0.spec_ix() as int == t
}

/// The least relation of the rules of `pinned` is the first three rules
/// and the least fixpoint of `propagate` on the reversed graph of
/// `spawns_in`.
pub proof fn lemma_pinned(f: TaskFacts, succ: Seq<Seq<usize>>, base: Seq<bool>, kill: Seq<bool>, t: int)
    requires
        s_tasks_in(f),
        s_spawn_graph(f, succ),
        base.len() == f.tasks,
        kill.len() == f.tasks,
        forall|i: int| 0 <= i < f.tasks ==> !(#[trigger] kill[i]),
        forall|i: int| 0 <= i < f.tasks ==> #[trigger] base[i] == s_pin_base(f, i),
        forall|i: int| #[trigger] s_pin_base(f, i) ==> 0 <= i < f.tasks,
        0 <= t < f.tasks,
    ensures
        (base[t] || spec_in_lfp(succ, base, kill, t)) == s_pinned(f, t),
{
    if s_pinned(f, t) {
        let x = vstd::set_lib::set_int_range(0, f.tasks as int).filter(
            |i: int| base[i] || spec_in_lfp(succ, base, kill, i),
        );
        assert forall|i: int| #[trigger] s_pin_base(f, i) implies x.contains(i) by {}
        assert forall|k: int|
            0 <= k < f.spawns_in@.len() && x.contains((#[trigger] f.spawns_in@[k]).1.spec_ix() as int) implies x.contains(
            f.spawns_in@[k].0.spec_ix() as int,
        ) by {
            let u = f.spawns_in@[k].1.spec_ix() as int;
            let q = f.spawns_in@[k].0.spec_ix() as int;
            assert(spec_edge(succ, u, q));
            assert forall|s: Set<int>| #[trigger] spec_closed(succ, base, kill, s) implies s.contains(q) by {
                if !base[u] {
                    assert(spec_in_lfp(succ, base, kill, u));
                    assert(s.contains(u));
                }
            }
        }
        assert(s_pin_closed(f, x));
    }
    if base[t] {
        assert(s_pin_base(f, t));
    }
    if spec_in_lfp(succ, base, kill, t) {
        assert forall|s: Set<int>| #[trigger] s_pin_closed(f, s) implies s.contains(t) by {
            assert forall|p: int, q: int|
                0 <= p < base.len() && base[p] && #[trigger] spec_edge(succ, p, q) implies s.contains(q) by {
                let k = choose|k: int| 0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == p
                    && f.spawns_in@[k].0.spec_ix() as int == q;
                assert(s_pin_base(f, p));
                assert(s.contains(f.spawns_in@[k].1.spec_ix() as int));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] spec_edge(succ, p, q) implies s.contains(q) by {
                let k = choose|k: int| 0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == p
                    && f.spawns_in@[k].0.spec_ix() as int == q;
                assert(s.contains(f.spawns_in@[k].1.spec_ix() as int));
            }
            assert(spec_closed(succ, base, kill, s));
        }
    }
}

/// `stealable(T)`, as the indices of the stealable tasks. It gives `None`
/// only when a task of the facts is out of range.
pub fn stealable(f: &TaskFacts) -> (r: Option<Vec<usize>>)
    ensures
        r is None <==> !s_tasks_in(*f),
        r matches Some(out) ==> forall|t: int| #[trigger] crate::copies::spec_item(out@, t) == s_stealable(*f, t),
{
    if !tasks_in(f) {
        return None;
    }
    let n = f.tasks;
    let base = pin_base(f);
    let rows = rows2(f.spawns_in);
    proof {
        assert forall|i: int| 0 <= i < rows@.len() implies crate::flows::spec_key(#[trigger] rows@[i], true) < n
            && crate::flows::spec_val(rows@[i], true) < n by {
            assert(rows@[i] == (f.spawns_in@[i].0.spec_ix(), f.spawns_in@[i].1.spec_ix()));
        }
    }
    let succ = group(n, n, &rows, true);
    let mut kill: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            kill@.len() == i,
            forall|j: int| 0 <= j < i ==> !(#[trigger] kill@[j]),
        decreases n - i,
    {
        kill.push(false);
        i += 1;
    }
    let sl = succ.as_slice();
    let ghost sv = spec_view(sl);
    proof {
        assert(sv.len() == n);
        assert forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() implies (#[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == succ@[p]@);
        }
        assert(spec_well_formed(sv, base@, kill@));
        assert forall|u: int, t: int| #[trigger] spec_edge(sv, u, t) <==> exists|k: int|
            0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == u
                && f.spawns_in@[k].0.spec_ix() as int == t by {
            if spec_edge(sv, u, t) {
                assert(sv[u] == succ@[u]@);
                assert(spec_row_has(succ@[u]@, t));
                let k = choose|k: int| 0 <= k < rows@.len() && (#[trigger] rows@[k]).0 as int == t && rows@[k].1 as int == u;
                assert(rows@[k] == (f.spawns_in@[k].0.spec_ix(), f.spawns_in@[k].1.spec_ix()));
            }
            if exists|k: int| 0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == u
                && f.spawns_in@[k].0.spec_ix() as int == t {
                let k = choose|k: int| 0 <= k < f.spawns_in@.len() && (#[trigger] f.spawns_in@[k]).1.spec_ix() as int == u
                    && f.spawns_in@[k].0.spec_ix() as int == t;
                assert(rows@[k] == (f.spawns_in@[k].0.spec_ix(), f.spawns_in@[k].1.spec_ix()));
                assert(spec_has(rows@, t, u));
                assert(f.spawns_in@[k].1.spec_ix() < n);
                assert(spec_row_has(succ@[u]@, t));
                assert(sv[u] == succ@[u]@);
            }
        }
        assert(s_spawn_graph(*f, sv));
    }
    let lfp = propagate(sl, base.as_slice(), kill.as_slice());
    let mut out: Vec<usize> = Vec::new();
    let mut t: usize = 0;
    while t < n
        invariant
            t <= n,
            n == f.tasks,
            s_tasks_in(*f),
            s_spawn_graph(*f, sv),
            base@.len() == n,
            kill@.len() == n,
            lfp@.len() == n,
            forall|i: int| 0 <= i < n ==> !(#[trigger] kill@[i]),
            forall|i: int| 0 <= i < n ==> #[trigger] base@[i] == s_pin_base(*f, i),
            forall|i: int| #[trigger] s_pin_base(*f, i) ==> 0 <= i < n,
            forall|i: int| 0 <= i < n ==> #[trigger] lfp@[i] == spec_in_lfp(sv, base@, kill@, i),
            forall|i: int| #[trigger] crate::copies::spec_item(out@, i) == (0 <= i < t && !s_pinned(*f, i)),
        decreases n - t,
    {
        proof {
            lemma_pinned(*f, sv, base@, kill@, t as int);
        }
        let pinned = base[t] || lfp[t];
        let ghost old = out@;
        if !pinned {
            out.push(t);
        }
        proof {
            assert forall|i: int| #[trigger] crate::copies::spec_item(out@, i) == (0 <= i < t + 1 && !s_pinned(*f, i)) by {
                if !pinned {
                    assert(out@ == old.push(t));
                    if crate::copies::spec_item(out@, i) {
                        let k = choose|k: int| 0 <= k < out@.len() && out@[k] as int == i;
                        if k < old.len() {
                            assert(old[k] == out@[k]);
                        }
                    }
                    if crate::copies::spec_item(old, i) {
                        let k = choose|k: int| 0 <= k < old.len() && old[k] as int == i;
                        assert(out@[k] == old[k]);
                    }
                    if i == t as int {
                        assert(out@[old.len() as int] == t);
                    }
                }
            }
        }
        t += 1;
    }
    Some(out)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_task_that_starts_a_pinned_task_is_pinned() {
        // t1 captures the nonportable v0, t0 starts t1, t2 is free.
        let cap = [(TaskId(1), VarId(0))];
        let sp = [(TaskId(0), TaskId(1))];
        let f = TaskFacts {
            tasks: 3,
            fork: &[false, true, false],
            nonportable: &[true],
            uniq: &[false],
            captures: &cap,
            mut_through: &[],
            opaque: &[],
            spawns_in: &sp,
        };
        assert_eq!(stealable(&f), Some(vec![2]));
        let hits = fork_captures(&f).expect("the tasks are in range");
        assert_eq!(hits.nonportable, vec![(TaskId(1), VarId(0))]);
        assert!(hits.shared_mut.is_empty());
    }

    #[test]
    fn a_write_through_a_shared_capture_pins_the_task() {
        let cap = [(TaskId(0), VarId(0)), (TaskId(1), VarId(1))];
        let mt = [(TaskId(0), VarId(0)), (TaskId(1), VarId(1))];
        let f = TaskFacts {
            tasks: 2,
            fork: &[true, true],
            nonportable: &[false, false],
            uniq: &[false, true],
            captures: &cap,
            mut_through: &mt,
            opaque: &[],
            spawns_in: &[],
        };
        assert_eq!(stealable(&f), Some(vec![1]));
        let hits = fork_captures(&f).expect("the tasks are in range");
        assert_eq!(hits.shared_mut, vec![(TaskId(0), VarId(0))]);
    }

    #[test]
    fn a_task_out_of_range_is_not_well_formed() {
        let op = [TaskId(4)];
        let f = TaskFacts {
            tasks: 1,
            fork: &[false],
            nonportable: &[],
            uniq: &[],
            captures: &[],
            mut_through: &[],
            opaque: &op,
            spawns_in: &[],
        };
        assert_eq!(stealable(&f), None);
        assert!(fork_captures(&f).is_none());
    }
}

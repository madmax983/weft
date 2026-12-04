//! The facts mirror of the verified flow analyses, and their shared parts.
//!
//! Track P stage P7a (gap 7). The checker analyses for W0302, W0304, W0501,
//! W0502, W0503, W0601, W0602 and W0604 run as verified code in these
//! modules:
//!
//! - `flows_linear`: `live_linear`, `unconsumed`, `overwritten` and
//!   `abort_unhandled` (W0601, W0602).
//! - `flows_multi`: `multi_at`, `live_in`, `live_out` and
//!   `live_across_multi` (W0503).
//! - `flows_moves`: `moved`, `use_after_move`, `unset`, `use_before_set` and
//!   `moved_immovable` (W0302, W0501, W0502, W0304, W0604).
//!
//! Each module states the relations of `spec/weft.dl` as Verus specs over
//! the mirror [`FlowFacts`]. A recursive relation is the least set that is
//! closed under its rules, as in `dataflow.rs`. The postcondition of each
//! exec function is exact: a pair is in the result if and only if the spec
//! relation holds for it.
//!
//! # The mirror
//!
//! [`FlowFacts`] holds the input facts of one function, with numbers in place
//! of the ids of `weft-facts`. A node, a variable, a task, a capability and a
//! place is an index. The relations are of three forms:
//!
//! - A binary relation is a list of pairs, in the order of the spec
//!   arguments. `spec_has(r, a, b)` is true if the pair `(a, b)` is in the
//!   list.
//! - A unary relation of variables, nodes or capabilities is a list of
//!   flags, one for each index. `spec_flag(s, i)` is true if `i` is in range
//!   and its flag is set.
//! - A place is a root and a list of steps. `spec_prefix` reads the spec
//!   relation `prefix` as the verified place algebra (`crate::places::spec_may_prefix` of
//!   `places.rs`), with the same root, as the checker does.
//!
//! The spec relations of a variable `V` use only the facts of `V`, so each
//! module states a relation for one variable at a time. That is the
//! restriction of the least model of `spec/weft.dl` to `V`.
//!
//! `spec_flow_wf` is the precondition of the exec functions: each index is in
//! range. The checker (`crates/weft-check/src/flows.rs`) makes the mirror from
//! the facts of a function, so the precondition holds.
//!
//! `proofs/link` includes these files. `proofs/verify-all.sh` verifies them.

use crate::places::Step;
use vstd::prelude::*;

verus! {

/// A place of the mirror: a root and the steps from the root.
#[derive(Debug)]
pub struct FlowPlace {
    /// The root.
    pub root: usize,
    /// The steps.
    pub steps: Vec<Step>,
}

/// The input facts of the flow analyses of one function.
///
/// A pair list has the arguments in the order of the spec relation. A flag
/// list has one flag for each variable, node or capability.
#[derive(Debug)]
pub struct FlowFacts {
    /// The number of nodes.
    pub nodes: usize,
    /// The number of variables.
    pub vars: usize,
    /// The number of tasks.
    pub tasks: usize,
    /// `cfg_edge(P, Q)`.
    pub cfg_edge: Vec<(usize, usize)>,
    /// `uses(V, P)`.
    pub uses: Vec<(usize, usize)>,
    /// `rebound_at(V, P)`.
    pub rebound_at: Vec<(usize, usize)>,
    /// `moved_at(V, P)`.
    pub moved_at: Vec<(usize, usize)>,
    /// `unset_at(V, P)`.
    pub unset_at: Vec<(usize, usize)>,
    /// `scope_end(V, P)`.
    pub scope_end: Vec<(usize, usize)>,
    /// `overwrites(V, P)`.
    pub overwrites: Vec<(usize, usize)>,
    /// `empty_at(V, P)`.
    pub empty_at: Vec<(usize, usize)>,
    /// `unwound_at(V, P)`.
    pub unwound_at: Vec<(usize, usize)>,
    /// `rest_linear(V, P)`.
    pub rest_linear: Vec<(usize, usize)>,
    /// `spared_at(V, P)`.
    pub spared_at: Vec<(usize, usize)>,
    /// `linear(V)`, for each variable.
    pub linear: Vec<bool>,
    /// `has_on_abort(V)`, for each variable.
    pub has_on_abort: Vec<bool>,
    /// The input facts `once_var(V)`, for each variable. The spec adds
    /// `once_var(V) :- immovable(V)` (`spec_once_var`).
    pub once: Vec<bool>,
    /// `immovable(V)`, for each variable.
    pub immovable: Vec<bool>,
    /// `may_abort(P)`, for each node.
    pub may_abort: Vec<bool>,
    /// The input facts `multi_at(P)`, for each node. The spec adds the rules
    /// of `multi_at` (`spec_multi_at` of `flows_multi`).
    pub multi_at: Vec<bool>,
    /// `performs_at(P, Cap)`.
    pub performs_at: Vec<(usize, usize)>,
    /// `resumes_at(P, Cap)`.
    pub resumes_at: Vec<(usize, usize)>,
    /// `clause_multi(Cap)`, for each capability.
    pub clause_multi: Vec<bool>,
    /// `body_multi(Cap)`, for each capability.
    pub body_multi: Vec<bool>,
    /// `spawned_at(T, P)`.
    pub spawned_at: Vec<(usize, usize)>,
    /// `captures(T, V)`.
    pub captures: Vec<(usize, usize)>,
    /// The places.
    pub places: Vec<FlowPlace>,
    /// `owner(Rt, V)`.
    pub owner: Vec<(usize, usize)>,
    /// `points_into(R, Path)`.
    pub points_into: Vec<(usize, usize)>,
    /// `call_arg(P, A, I)` without `I`: no rule here reads `I`.
    pub call_arg: Vec<(usize, usize)>,
}

/// The pair `(a, b)` is in the list `r`.
pub open spec fn spec_has(r: Seq<(usize, usize)>, a: int, b: int) -> bool {
    exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 as int == a && r[i].1 as int == b
}

/// The index `i` is in range, and its flag is set.
pub open spec fn spec_flag(s: Seq<bool>, i: int) -> bool {
    0 <= i < s.len() && s[i]
}

/// The list `row` has the value `b`.
pub open spec fn spec_row_has(row: Seq<usize>, b: int) -> bool {
    exists|j: int| 0 <= j < row.len() && row[j] as int == b
}

/// Each pair of `r` has a first value below `a` and a second value below `b`.
pub open spec fn spec_pairs_in(r: Seq<(usize, usize)>, a: int, b: int) -> bool {
    forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 < a && r[i].1 < b
}

/// Each index of the mirror is in range.
pub open spec fn spec_flow_wf(f: &FlowFacts) -> bool {
    let n = f.nodes as int;
    let v = f.vars as int;
    &&& f.nodes < usize::MAX
    &&& spec_pairs_in(f.cfg_edge@, n, n)
    &&& spec_pairs_in(f.uses@, v, n)
    &&& spec_pairs_in(f.rebound_at@, v, n)
    &&& spec_pairs_in(f.moved_at@, v, n)
    &&& spec_pairs_in(f.unset_at@, v, n)
    &&& spec_pairs_in(f.scope_end@, v, n)
    &&& spec_pairs_in(f.overwrites@, v, n)
    &&& spec_pairs_in(f.empty_at@, v, n)
    &&& spec_pairs_in(f.unwound_at@, v, n)
    &&& spec_pairs_in(f.rest_linear@, v, n)
    &&& spec_pairs_in(f.spared_at@, v, n)
    &&& f.linear.len() == v
    &&& f.has_on_abort.len() == v
    &&& f.once.len() == v
    &&& f.immovable.len() == v
    &&& f.may_abort.len() == n
    &&& f.multi_at.len() == n
    &&& spec_pairs_in(f.performs_at@, n, f.clause_multi.len() as int)
    &&& spec_pairs_in(f.resumes_at@, n, f.clause_multi.len() as int)
    &&& f.body_multi.len() == f.clause_multi.len()
    &&& spec_pairs_in(f.spawned_at@, f.tasks as int, n)
    &&& spec_pairs_in(f.captures@, f.tasks as int, v)
    &&& spec_pairs_in(f.owner@, f.places.len() as int, v)
    &&& spec_pairs_in(f.points_into@, v, f.places.len() as int)
    &&& spec_pairs_in(f.call_arg@, n, f.places.len() as int)
}

/// `cfg_edge(P, Q)`.
pub open spec fn spec_cfg_edge(f: &FlowFacts, p: int, q: int) -> bool {
    spec_has(f.cfg_edge@, p, q)
}

/// `uses(V, P)`.
pub open spec fn spec_uses(f: &FlowFacts, v: int, p: int) -> bool {
    spec_has(f.uses@, v, p)
}

/// `rebound_at(V, P)`.
pub open spec fn spec_rebound_at(f: &FlowFacts, v: int, p: int) -> bool {
    spec_has(f.rebound_at@, v, p)
}

/// `moved_at(V, P)`.
pub open spec fn spec_moved_at(f: &FlowFacts, v: int, p: int) -> bool {
    spec_has(f.moved_at@, v, p)
}

/// `spared_at(V, P)`.
pub open spec fn spec_spared_at(f: &FlowFacts, v: int, p: int) -> bool {
    spec_has(f.spared_at@, v, p)
}

/// `immovable(V)`.
pub open spec fn spec_immovable(f: &FlowFacts, v: int) -> bool {
    spec_flag(f.immovable@, v)
}

/// `prefix(M, P)` of two places of the mirror: the same root, and the
/// verified place algebra says that `M` can be a prefix of `P`.
pub open spec fn spec_prefix(f: &FlowFacts, m: int, p: int) -> bool {
    &&& 0 <= m < f.places.len()
    &&& 0 <= p < f.places.len()
    &&& f.places@[m].root == f.places@[p].root
    &&& crate::places::spec_may_prefix(f.places@[m].steps@, f.places@[p].steps@)
}

/// The key of a pair: the first value, or the second value if `swap`.
pub open spec fn spec_key(e: (usize, usize), swap: bool) -> int {
    if swap {
        e.1 as int
    } else {
        e.0 as int
    }
}

/// The value of a pair: the other value.
pub open spec fn spec_val(e: (usize, usize), swap: bool) -> int {
    if swap {
        e.0 as int
    } else {
        e.1 as int
    }
}

/// The pair `(a, b)` is in `r`, as key and value.
pub open spec fn spec_has_kv(r: Seq<(usize, usize)>, swap: bool, a: int, b: int) -> bool {
    if swap {
        spec_has(r, b, a)
    } else {
        spec_has(r, a, b)
    }
}

/// The view of a list of lists.
pub open spec fn spec_rows(out: Seq<Vec<usize>>) -> Seq<Seq<usize>> {
    Seq::new(out.len(), |i: int| out[i]@)
}

/// Groups the pairs of `r` by key: row `a` of the result has each value with
/// the key `a`. With `swap` the key is the second value.
pub fn group(n: usize, _m: usize, r: &[(usize, usize)], swap: bool) -> (out: Vec<Vec<usize>>)
    requires
        forall|i: int| 0 <= i < r@.len() ==> spec_key(#[trigger] r@[i], swap) < n,
        forall|i: int| 0 <= i < r@.len() ==> spec_val(#[trigger] r@[i], swap) < _m,
    ensures
        out.len() == n,
        forall|a: int, b: int|
            0 <= a < n ==> (#[trigger] spec_row_has(out@[a]@, b) <==> spec_has_kv(r@, swap, a, b)),
        forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < _m,
{
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            out.len() == k,
            forall|a: int| 0 <= a < k ==> (#[trigger] out@[a]@).len() == 0,
        decreases n - k,
    {
        out.push(Vec::new());
        k += 1;
    }
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r.len(),
            out.len() == n,
            forall|i2: int| 0 <= i2 < r@.len() ==> spec_key(#[trigger] r@[i2], swap) < n,
            forall|i2: int| 0 <= i2 < r@.len() ==> spec_val(#[trigger] r@[i2], swap) < _m,
            forall|a: int, b: int|
                0 <= a < n ==> (#[trigger] spec_row_has(out@[a]@, b) <==> exists|i2: int|
                    0 <= i2 < i && spec_key(#[trigger] r@[i2], swap) == a && spec_val(r@[i2], swap)
                        == b),
            forall|a: int, j: int|
                0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < _m,
        decreases r.len() - i,
    {
        let e = r[i];
        let (key, val) = if swap {
            (e.1, e.0)
        } else {
            (e.0, e.1)
        };
        assert(spec_key(r@[i as int], swap) == key && spec_val(r@[i as int], swap) == val);
        let ghost old_out = out@;
        out[key].push(val);
        proof {
            assert forall|a: int, b: int| 0 <= a < n implies (#[trigger] spec_row_has(out@[a]@, b) <==> exists|i2: int|
                0 <= i2 < i + 1 && spec_key(#[trigger] r@[i2], swap) == a && spec_val(r@[i2], swap)
                    == b) by {
                let old_row = old_out[a]@;
                let new_row = out@[a]@;
                if a == key {
                    assert(new_row == old_row.push(val));
                    if spec_row_has(new_row, b) {
                        let j = choose|j: int| 0 <= j < new_row.len() && new_row[j] as int == b;
                        if j < old_row.len() {
                            assert(old_row[j] == new_row[j]);
                            assert(spec_row_has(old_row, b));
                        } else {
                            assert(spec_key(r@[i as int], swap) == a && spec_val(r@[i as int], swap)
                                == b);
                        }
                    }
                    if exists|i2: int|
                        0 <= i2 < i + 1 && spec_key(#[trigger] r@[i2], swap) == a && spec_val(
                            r@[i2],
                            swap,
                        ) == b {
                        let i2 = choose|i2: int|
                            0 <= i2 < i + 1 && spec_key(#[trigger] r@[i2], swap) == a && spec_val(
                                r@[i2],
                                swap,
                            ) == b;
                        if i2 < i {
                            assert(spec_row_has(old_row, b));
                            let j = choose|j: int| 0 <= j < old_row.len() && old_row[j] as int == b;
                            assert(new_row[j] == old_row[j]);
                        } else {
                            assert(new_row[old_row.len() as int] == val);
                        }
                    }
                } else {
                    assert(new_row == old_row);
                    if exists|i2: int|
                        0 <= i2 < i + 1 && spec_key(#[trigger] r@[i2], swap) == a && spec_val(
                            r@[i2],
                            swap,
                        ) == b {
                        let i2 = choose|i2: int|
                            0 <= i2 < i + 1 && spec_key(#[trigger] r@[i2], swap) == a && spec_val(
                                r@[i2],
                                swap,
                            ) == b;
                        assert(i2 < i);
                    }
                }
            }
            assert forall|a: int, j: int|
                0 <= a < n && 0 <= j < out@[a]@.len() implies #[trigger] out@[a]@[j] < _m by {
                if a == key {
                    assert(out@[a]@ == old_out[a]@.push(val));
                    if j < old_out[a]@.len() {
                        assert(out@[a]@[j] == old_out[a]@[j]);
                    }
                } else {
                    assert(out@[a] == old_out[a]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|a: int, b: int| 0 <= a < n implies (#[trigger] spec_row_has(out@[a]@, b)
            <==> spec_has_kv(r@, swap, a, b)) by {
            if spec_row_has(out@[a]@, b) {
                let i2 = choose|i2: int|
                    0 <= i2 < r@.len() && spec_key(#[trigger] r@[i2], swap) == a && spec_val(
                        r@[i2],
                        swap,
                    ) == b;
                assert(r@[i2].0 as int == spec_key(r@[i2], swap) || swap);
            }
            if spec_has_kv(r@, swap, a, b) {
                if swap {
                    let i2 = choose|i2: int|
                        0 <= i2 < r@.len() && (#[trigger] r@[i2]).0 as int == b && r@[i2].1 as int
                            == a;
                    assert(spec_key(r@[i2], swap) == a && spec_val(r@[i2], swap) == b);
                } else {
                    let i2 = choose|i2: int|
                        0 <= i2 < r@.len() && (#[trigger] r@[i2]).0 as int == a && r@[i2].1 as int
                            == b;
                    assert(spec_key(r@[i2], swap) == a && spec_val(r@[i2], swap) == b);
                }
            }
        }
    }
    out
}

/// Sets the flag of each index in `row` to `val`. The other flags stay.
pub fn mark(mask: &mut Vec<bool>, row: &[usize], val: bool)
    requires
        forall|j: int| 0 <= j < row@.len() ==> (#[trigger] row@[j]) < old(mask)@.len(),
    ensures
        final(mask)@.len() == old(mask)@.len(),
        forall|i: int|
            0 <= i < final(mask)@.len() ==> #[trigger] final(mask)@[i] == if spec_row_has(row@, i) {
                val
            } else {
                old(mask)@[i]
            },
{
    let ghost start = mask@;
    let mut j: usize = 0;
    while j < row.len()
        invariant
            j <= row.len(),
            mask@.len() == start.len(),
            forall|j2: int| 0 <= j2 < row@.len() ==> (#[trigger] row@[j2]) < start.len(),
            forall|i: int|
                0 <= i < mask@.len() ==> #[trigger] mask@[i] == if exists|j2: int|
                    0 <= j2 < j && row@[j2] as int == i {
                    val
                } else {
                    start[i]
                },
        decreases row.len() - j,
    {
        let q = row[j];
        mask.set(q, val);
        proof {
            assert forall|i: int| 0 <= i < mask@.len() implies #[trigger] mask@[i] == if exists|
                j2: int,
            |
                0 <= j2 < j + 1 && row@[j2] as int == i {
                val
            } else {
                start[i]
            } by {
                if i == q as int {
                    assert(row@[j as int] as int == i);
                } else {
                    if exists|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == i {
                        let j2 = choose|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == i;
                        assert(j2 < j);
                    }
                }
            }
        }
        j += 1;
    }
    assert forall|i: int| 0 <= i < mask@.len() implies #[trigger] mask@[i] == if spec_row_has(
        row@,
        i,
    ) {
        val
    } else {
        start[i]
    } by {
        if spec_row_has(row@, i) {
            let j2 = choose|j2: int| 0 <= j2 < row@.len() && row@[j2] as int == i;
            assert(0 <= j2 < j && row@[j2] as int == i);
        }
    };
}

/// A list of `n` false flags.
pub fn falses(n: usize) -> (out: Vec<bool>)
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> !(#[trigger] out@[i]),
{
    let mut out: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            out@.len() == k,
            forall|i: int| 0 <= i < k ==> !(#[trigger] out@[i]),
        decreases n - k,
    {
        out.push(false);
        k += 1;
    }
    out
}

/// A list of `n` zeros.
pub fn zeros(n: usize) -> (out: Vec<usize>)
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] out@[i] == 0,
{
    let mut out: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            out@.len() == k,
            forall|i: int| 0 <= i < k ==> #[trigger] out@[i] == 0,
        decreases n - k,
    {
        out.push(0);
        k += 1;
    }
    out
}

/// The flags of the values of `row`.
pub fn mask_of(n: usize, row: &[usize]) -> (out: Vec<bool>)
    requires
        forall|j: int| 0 <= j < row@.len() ==> (#[trigger] row@[j]) < n,
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] out@[i] == spec_row_has(row@, i),
{
    let mut out = falses(n);
    mark(&mut out, row, true);
    out
}

/// Adds the pair `(v, p)` for each `p` in `row` with a set flag in `hit`.
pub fn push_hits(out: &mut Vec<(usize, usize)>, v: usize, row: &[usize], hit: &[bool])
    requires
        forall|j: int| 0 <= j < row@.len() ==> (#[trigger] row@[j]) < hit@.len(),
    ensures
        forall|w: int, p: int|
            #[trigger] spec_has(final(out)@, w, p) <==> (spec_has(old(out)@, w, p) || (w == v
                && spec_row_has(row@, p) && 0 <= p < hit@.len() && hit@[p])),
{
    let ghost start = out@;
    let mut j: usize = 0;
    while j < row.len()
        invariant
            j <= row.len(),
            forall|j2: int| 0 <= j2 < row@.len() ==> (#[trigger] row@[j2]) < hit@.len(),
            forall|w: int, p: int|
                #[trigger] spec_has(out@, w, p) <==> (spec_has(start, w, p) || (w == v && exists|
                    j2: int,
                |
                    0 <= j2 < j && row@[j2] as int == p && hit@[p])),
        decreases row.len() - j,
    {
        let q = row[j];
        if hit[q] {
            let ghost before = out@;
            out.push((v, q));
            proof {
                lemma_has_push(before, v, q);
            };
        }
        proof {
            assert forall|w: int, p: int| #[trigger] spec_has(out@, w, p) <==> (spec_has(
                start,
                w,
                p,
            ) || (w == v && exists|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == p && hit@[p])) by {
                if exists|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == p && hit@[p] {
                    let j2 = choose|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == p && hit@[p];
                    if j2 == j {
                        assert(p == q as int);
                    }
                }
                if w == v && p == q as int && hit@[p] {
                    assert(row@[j as int] as int == p);
                }
            }
        }
        j += 1;
    }
    assert forall|w: int, p: int| #[trigger] spec_has(out@, w, p) <==> (spec_has(start, w, p) || (
    w == v && spec_row_has(row@, p) && 0 <= p < hit@.len() && hit@[p])) by {
        if spec_row_has(row@, p) {
            let j2 = choose|j2: int| 0 <= j2 < row@.len() && row@[j2] as int == p;
            assert(0 <= j2 < j);
        }
        if exists|j2: int| 0 <= j2 < j && row@[j2] as int == p && hit@[p] {
            let j2 = choose|j2: int| 0 <= j2 < j && row@[j2] as int == p && hit@[p];
            assert(row@[j2] < hit@.len());
        }
    };
}

/// A push adds exactly the pushed pair.
pub proof fn lemma_has_push(before: Seq<(usize, usize)>, a: usize, b: usize)
    ensures
        forall|w: int, p: int|
            #[trigger] spec_has(before.push((a, b)), w, p) <==> (spec_has(before, w, p) || (w
                == a && p == b)),
{
    let after = before.push((a, b));
    assert forall|w: int, p: int| #[trigger] spec_has(after, w, p) <==> (spec_has(before, w, p) || (
    w == a && p == b)) by {
        if spec_has(after, w, p) {
            let i = choose|i: int|
                0 <= i < after.len() && (#[trigger] after[i]).0 as int == w && after[i].1 as int
                    == p;
            if i < before.len() {
                assert(before[i] == after[i]);
            }
        }
        if spec_has(before, w, p) {
            let i = choose|i: int|
                0 <= i < before.len() && (#[trigger] before[i]).0 as int == w && before[i].1 as int
                    == p;
            assert(after[i] == before[i]);
        }
        if w == a && p == b {
            assert(after[before.len() as int] == (a, b));
        }
    }
}

/// Adds the pair `(v, p)` for each node `p` with a set flag in `hit`.
pub fn push_mask(out: &mut Vec<(usize, usize)>, v: usize, hit: &[bool])
    ensures
        forall|w: int, p: int|
            #[trigger] spec_has(final(out)@, w, p) <==> (spec_has(old(out)@, w, p) || (w == v && 0 <= p
                < hit@.len() && hit@[p])),
{
    let ghost start = out@;
    let mut i: usize = 0;
    while i < hit.len()
        invariant
            i <= hit.len(),
            forall|w: int, p: int|
                #[trigger] spec_has(out@, w, p) <==> (spec_has(start, w, p) || (w == v && 0 <= p < i
                    && hit@[p])),
        decreases hit.len() - i,
    {
        if hit[i] {
            let ghost before = out@;
            out.push((v, i));
            proof {
                lemma_has_push(before, v, i);
            };
        }
        i += 1;
    }
}

/// The adjacency lists of the mirror: `succ` from `cfg_edge` and `pred` from
/// its reverse.
pub fn adjacency(f: &FlowFacts) -> (r: (Vec<Vec<usize>>, Vec<Vec<usize>>))
    requires
        spec_flow_wf(f),
    ensures
        spec_graph(f, r.0@, r.1@),
{
    let succ = group(f.nodes, f.nodes, f.cfg_edge.as_slice(), false);
    let pred = group(f.nodes, f.nodes, f.cfg_edge.as_slice(), true);
    proof {
        let sv = Seq::new(succ@.len(), |i: int| succ@[i]@);
        let pv = Seq::new(pred@.len(), |i: int| pred@[i]@);
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes
            && spec_cfg_edge(f, p, q)) by {
            if 0 <= p < f.nodes {
                assert(sv[p] == succ@[p]@);
                assert(spec_row_has(succ@[p]@, q) == crate::dataflow::spec_edge(sv, p, q));
            }
        }
        assert forall|q: int, p: int| #[trigger] crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes
            && spec_cfg_edge(f, p, q)) by {
            if 0 <= q < f.nodes {
                assert(pv[q] == pred@[q]@);
                assert(spec_row_has(pred@[q]@, p) == crate::dataflow::spec_edge(pv, q, p));
            }
        }
        assert forall|p: int, j: int|
            0 <= p < sv.len() && 0 <= j < sv[p].len() implies (#[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == succ@[p]@);
        }
        assert forall|p: int, j: int|
            0 <= p < pv.len() && 0 <= j < pv[p].len() implies (#[trigger] pv[p][j]) < pv.len() by {
            assert(pv[p] == pred@[p]@);
        }
    }
    (succ, pred)
}

/// The adjacency lists `succ` and `pred` are the graph of `cfg_edge` and its
/// reverse, with each node in range.
pub open spec fn spec_graph(f: &FlowFacts, succ: Seq<Vec<usize>>, pred: Seq<Vec<usize>>) -> bool {
    let sv = Seq::new(succ.len(), |i: int| succ[i]@);
    let pv = Seq::new(pred.len(), |i: int| pred[i]@);
    &&& succ.len() == f.nodes
    &&& pred.len() == f.nodes
    &&& forall|p: int, q: int| #[trigger]
        crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && spec_cfg_edge(f, p, q))
    &&& forall|q: int, p: int| #[trigger]
        crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes && spec_cfg_edge(f, p, q))
    &&& forall|p: int, j: int|
        0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len()
    &&& forall|p: int, j: int|
        0 <= p < pv.len() && 0 <= j < pv[p].len() ==> (#[trigger] pv[p][j]) < pv.len()
}

/// Each edge goes to a node with the same rank or a higher rank.
pub open spec fn spec_monotone(succ: Seq<Seq<usize>>, rank: Seq<usize>) -> bool {
    forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(succ, p, q) ==> rank[p] <= rank[q]
}

/// The kill nodes of the backward search: a kill node that is not a target,
/// and a node with a rank below `low`.
pub open spec fn spec_back_kill(
    tgt: Seq<bool>,
    kill: Seq<bool>,
    rank: Seq<usize>,
    low: int,
) -> Seq<bool> {
    Seq::new(kill.len(), |k: int| (kill[k] && !tgt[k]) || rank[k] < low)
}

/// The search region of the targets `tgt`: the nodes with a rank of `low`
/// or more that are targets or that the backward search from the targets
/// reaches. Only a kill node that is not a target, and a node with a rank
/// below `low`, stop the backward search.
pub open spec fn spec_region(
    pred: Seq<Seq<usize>>,
    tgt: Seq<bool>,
    kill: Seq<bool>,
    rank: Seq<usize>,
    low: int,
    i: int,
) -> bool {
    (tgt[i] || crate::dataflow::spec_in_lfp(pred, tgt, spec_back_kill(tgt, kill, rank, low), i))
        && rank[i] >= low
}

/// A propagation in the search region of the targets gives the least
/// fixpoint at each target. Outside the region, each node is a kill node,
/// and only gen nodes in the region count.
///
/// The ranks do not go down along an edge, and each gen node has a rank of
/// `low` or more. So the fixpoint has only nodes with a rank of `low` or
/// more.
///
/// The proof has no paths. The fixpoint in the region is a subset of the
/// full fixpoint, because the full fixpoint is closed under the rules of the
/// region. For the other direction, the full fixpoint is a subset of a
/// closed set: of the nodes with a rank of `low` or more, the nodes outside
/// the region, the kill nodes in the region that are not targets, and the
/// fixpoint in the region.
pub proof fn lemma_region(
    succ: Seq<Seq<usize>>,
    pred: Seq<Seq<usize>>,
    gen: Seq<bool>,
    kill: Seq<bool>,
    tgt: Seq<bool>,
    rank: Seq<usize>,
    low: int,
    t: int,
)
    requires
        crate::dataflow::spec_well_formed(succ, gen, kill),
        crate::dataflow::spec_well_formed(pred, tgt, spec_back_kill(tgt, kill, rank, low)),
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(succ, p, q) == crate::dataflow::spec_edge(pred, q, p),
        rank.len() == succ.len(),
        spec_monotone(succ, rank),
        forall|p: int| 0 <= p < gen.len() && #[trigger] gen[p] ==> rank[p] >= low,
        0 <= t < succ.len(),
        tgt[t],
    ensures
        crate::dataflow::spec_in_lfp(succ, gen, kill, t) == crate::dataflow::spec_in_lfp(
            succ,
            Seq::new(gen.len(), |k: int| gen[k] && spec_region(pred, tgt, kill, rank, low, k)),
            Seq::new(kill.len(), |k: int| kill[k] || !spec_region(pred, tgt, kill, rank, low, k)),
            t,
        ),
{
    let n = succ.len() as int;
    let kn = Seq::new(kill.len(), |k: int| kill[k] && !tgt[k]);
    let kb = spec_back_kill(tgt, kill, rank, low);
    let g2 = Seq::new(gen.len(), |k: int| gen[k] && spec_region(pred, tgt, kill, rank, low, k));
    let k2 = Seq::new(kill.len(), |k: int| kill[k] || !spec_region(pred, tgt, kill, rank, low, k));
    // The region is closed backward over the edges into a node that is not a
    // kill node, or that is a target, from a node with a rank of `low` or
    // more.
    assert forall|p: int, q: int|
        #![trigger crate::dataflow::spec_edge(succ, p, q), spec_region(pred, tgt, kill, rank, low, q)]
        crate::dataflow::spec_edge(succ, p, q) && 0 <= q < n && spec_region(
            pred,
            tgt,
            kill,
            rank,
            low,
            q,
        ) && !kn[q] && rank[p] >= low implies spec_region(pred, tgt, kill, rank, low, p) by {
        assert(crate::dataflow::spec_edge(pred, q, p));
        let j = choose|j: int| 0 <= j < pred[q].len() && pred[q][j] as int == p;
        assert(!kb[q]);
        crate::dataflow::lemma_step_sound(pred, tgt, kb, q, j);
    };
    // The full fixpoint is closed under the rules of the region.
    assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gen, kill, s) implies crate::dataflow::spec_closed(
        succ,
        g2,
        k2,
        s,
    ) by {
        assert forall|p: int, q: int|
            0 <= p < g2.len() && g2[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
            assert(gen[p]);
        };
        assert forall|p: int, q: int|
            0 <= p < k2.len() && s.contains(p) && !k2[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
                implies s.contains(q) by {
            assert(!kill[p]);
        };
    };
    if crate::dataflow::spec_in_lfp(succ, g2, k2, t) {
        assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gen, kill, s) implies s.contains(
            t,
        ) by {
            assert(crate::dataflow::spec_closed(succ, g2, k2, s));
        };
    }
    if crate::dataflow::spec_in_lfp(succ, gen, kill, t) {
        let s = vstd::set_lib::set_int_range(0, n).filter(
            |q: int|
                rank[q] >= low && (!spec_region(pred, tgt, kill, rank, low, q) || kn[q]
                    || crate::dataflow::spec_in_lfp(succ, g2, k2, q)),
        );
        vstd::set_lib::lemma_int_range(0, n);
        assert forall|p: int, q: int|
            0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(
            q,
        ) by {
            let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
            assert(0 <= q < n);
            assert(rank[p] >= low);
            assert(rank[q] >= low);
            if spec_region(pred, tgt, kill, rank, low, q) && !kn[q] {
                assert(spec_region(pred, tgt, kill, rank, low, p));
                assert(g2[p]);
                crate::dataflow::lemma_step_sound(succ, g2, k2, p, j);
            }
        };
        assert forall|p: int, q: int|
            0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
                implies s.contains(q) by {
            let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
            assert(0 <= q < n);
            assert(rank[p] >= low);
            assert(rank[q] >= low);
            if spec_region(pred, tgt, kill, rank, low, q) && !kn[q] {
                assert(spec_region(pred, tgt, kill, rank, low, p));
                assert(!kn[p]);
                assert(crate::dataflow::spec_in_lfp(succ, g2, k2, p));
                assert(!k2[p]);
                crate::dataflow::lemma_step_sound(succ, g2, k2, p, j);
            }
        };
        assert(crate::dataflow::spec_closed(succ, gen, kill, s));
        assert(s.contains(t));
    }
}

/// Checks that each edge goes to a node with the same rank or a higher
/// rank. A result of `false` can also mean that `rank` has the wrong length.
pub fn check_monotone(succ: &[Vec<usize>], rank: &[usize]) -> (r: bool)
    requires
        forall|p: int, j: int|
            0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j])
                < succ@.len(),
    ensures
        r ==> rank@.len() == succ@.len() && spec_monotone(crate::dataflow::spec_view(succ), rank@),
{
    if rank.len() != succ.len() {
        return false;
    }
    let ghost sv = crate::dataflow::spec_view(succ);
    let mut p: usize = 0;
    while p < succ.len()
        invariant
            p <= succ.len(),
            rank@.len() == succ@.len(),
            sv == crate::dataflow::spec_view(succ),
            forall|p2: int, j: int|
                0 <= p2 < succ@.len() && 0 <= j < succ@[p2]@.len() ==> (#[trigger] succ@[p2]@[j])
                    < succ@.len(),
            forall|p2: int, j: int|
                0 <= p2 < p && 0 <= j < sv[p2].len() ==> rank@[p2] <= rank@[#[trigger] sv[p2][j] as int],
        decreases succ.len() - p,
    {
        let row = &succ[p];
        let mut j: usize = 0;
        while j < row.len()
            invariant
                j <= row.len(),
                p < succ.len(),
                row@ == succ@[p as int]@,
                rank@.len() == succ@.len(),
                sv == crate::dataflow::spec_view(succ),
                forall|p2: int, j2: int|
                    0 <= p2 < succ@.len() && 0 <= j2 < succ@[p2]@.len() ==> (#[trigger] succ@[p2]@[j2])
                        < succ@.len(),
                forall|p2: int, j2: int|
                    0 <= p2 < p && 0 <= j2 < sv[p2].len() ==> rank@[p2] <= rank@[#[trigger] sv[p2][j2] as int],
                forall|j2: int| 0 <= j2 < j ==> rank@[p as int] <= rank@[#[trigger] row@[j2] as int],
            decreases row.len() - j,
        {
            let q = row[j];
            if rank[p] > rank[q] {
                return false;
            }
            j += 1;
        }
        p += 1;
    }
    proof {
        assert forall|p2: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p2, q) implies rank@[p2] <= rank@[q] by {
            let j = choose|j: int| 0 <= j < sv[p2].len() && sv[p2][j] as int == q;
            assert(rank@[p2] <= rank@[sv[p2][j] as int]);
        };
    }
    true
}

/// Finds the targets that a gen node reaches, where `kill` has the kill
/// nodes: each target `t` with `spec_in_lfp(succ, gen, kill, t)`.
///
/// The search runs in the region of the targets: one backward search from
/// the targets, then one forward search where each node outside the region
/// is a kill node (`lemma_region`). The ranks do not go down along an edge,
/// and each gen node has a rank of `low` or more. So the region has only
/// nodes with a rank of `low` or more. The search sees only the region and
/// the nodes next to it. The second result is the size of the region, for
/// the work counters of the checker.
pub fn reach_targets(
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    gen: &[bool],
    kill: &[bool],
    targets: &[usize],
    rank: &[usize],
    low: usize,
) -> (r: (Vec<bool>, usize))
    requires
        crate::dataflow::spec_well_formed(crate::dataflow::spec_view(succ), gen@, kill@),
        crate::dataflow::spec_well_formed(crate::dataflow::spec_view(pred), gen@, kill@),
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(crate::dataflow::spec_view(succ), p, q) == crate::dataflow::spec_edge(crate::dataflow::spec_view(pred), q, p),
        forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < succ@.len(),
        rank@.len() == succ@.len(),
        spec_monotone(crate::dataflow::spec_view(succ), rank@),
        forall|p: int| 0 <= p < gen@.len() && #[trigger] gen@[p] ==> rank@[p] >= low,
    ensures
        r.0@.len() == targets@.len(),
        forall|j: int|
            0 <= j < targets@.len() ==> #[trigger] r.0@[j] == crate::dataflow::spec_in_lfp(
                crate::dataflow::spec_view(succ),
                gen@,
                kill@,
                targets@[j] as int,
            ),
{
    let ghost sv = crate::dataflow::spec_view(succ);
    let ghost pv = crate::dataflow::spec_view(pred);
    let ghost li = low as int;
    let n = succ.len();
    let tgt = mask_of(n, targets);
    // The kill nodes of the backward search: a target does not stop it, a
    // node with a rank below `low` does.
    let mut kb = falses(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == succ@.len(),
            tgt@.len() == n,
            kill@.len() == n,
            rank@.len() == n,
            kb@.len() == n,
            forall|k: int| 0 <= k < i ==> #[trigger] kb@[k] == ((kill@[k] && !tgt@[k]) || rank@[k] < low),
        decreases n - i,
    {
        kb.set(i, (kill[i] && !tgt[i]) || rank[i] < low);
        i += 1;
    }
    proof {
        assert(kb@ =~= spec_back_kill(tgt@, kill@, rank@, li));
    }
    let back = crate::dataflow::propagate(pred, &tgt, &kb);
    // The gen and kill nodes of the forward search in the region.
    let mut g2 = falses(n);
    let mut k2 = falses(n);
    let mut size: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == succ@.len(),
            tgt@.len() == n,
            gen@.len() == n,
            kill@.len() == n,
            rank@.len() == n,
            back@.len() == n,
            g2@.len() == n,
            k2@.len() == n,
            size <= i,
            forall|k: int|
                0 <= k < i ==> #[trigger] g2@[k] == (gen@[k] && ((tgt@[k] || back@[k]) && rank@[k] >= low)),
            forall|k: int|
                0 <= k < i ==> #[trigger] k2@[k] == (kill@[k] || !((tgt@[k] || back@[k]) && rank@[k] >= low)),
        decreases n - i,
    {
        let inside = (tgt[i] || back[i]) && rank[i] >= low;
        if inside {
            size += 1;
        }
        g2.set(i, gen[i] && inside);
        k2.set(i, kill[i] || !inside);
        i += 1;
    }
    proof {
        let kbs = spec_back_kill(tgt@, kill@, rank@, li);
        assert(kb@ == kbs);
        assert forall|k: int| 0 <= k < n implies ((tgt@[k] || back@[k]) && rank@[k] >= low) == #[trigger] spec_region(
            pv,
            tgt@,
            kill@,
            rank@,
            li,
            k,
        ) by {};
        assert(g2@ =~= Seq::new(
            gen@.len(),
            |k: int| gen@[k] && spec_region(pv, tgt@, kill@, rank@, li, k),
        ));
        assert(k2@ =~= Seq::new(
            kill@.len(),
            |k: int| kill@[k] || !spec_region(pv, tgt@, kill@, rank@, li, k),
        ));
        assert(crate::dataflow::spec_well_formed(pv, tgt@, kbs));
    }
    let fwd = crate::dataflow::propagate(succ, &g2, &k2);
    let mut out: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < targets.len()
        invariant
            j <= targets.len(),
            n == succ@.len(),
            fwd@.len() == n,
            tgt@.len() == n,
            rank@.len() == n,
            out@.len() == j,
            li == low as int,
            sv == crate::dataflow::spec_view(succ),
            pv == crate::dataflow::spec_view(pred),
            forall|k: int| 0 <= k < n ==> #[trigger] tgt@[k] == spec_row_has(targets@, k),
            forall|jj: int| 0 <= jj < targets@.len() ==> (#[trigger] targets@[jj]) < n,
            forall|k: int|
                0 <= k < n ==> #[trigger] fwd@[k] == crate::dataflow::spec_in_lfp(
                    sv,
                    Seq::new(gen@.len(), |k: int| gen@[k] && spec_region(pv, tgt@, kill@, rank@, li, k)),
                    Seq::new(kill@.len(), |k: int| kill@[k] || !spec_region(pv, tgt@, kill@, rank@, li, k)),
                    k,
                ),
            forall|jj: int|
                0 <= jj < j ==> #[trigger] out@[jj] == crate::dataflow::spec_in_lfp(
                    sv,
                    gen@,
                    kill@,
                    targets@[jj] as int,
                ),
            crate::dataflow::spec_well_formed(sv, gen@, kill@),
            crate::dataflow::spec_well_formed(pv, tgt@, spec_back_kill(tgt@, kill@, rank@, li)),
            forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == crate::dataflow::spec_edge(pv, q, p),
            spec_monotone(sv, rank@),
            forall|p: int| 0 <= p < gen@.len() && #[trigger] gen@[p] ==> rank@[p] >= low,
        decreases targets.len() - j,
    {
        let t = targets[j];
        proof {
            assert(spec_row_has(targets@, t as int));
            lemma_region(sv, pv, gen@, kill@, tgt@, rank@, li, t as int);
        }
        out.push(fwd[t]);
        j += 1;
    }
    (out, size)
}

} // verus!

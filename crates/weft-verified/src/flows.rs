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
//! `proofs/link` includes these files. `cargo xtask verify` verifies them.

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
    /// `renews_at(V, P)`.
    pub renews_at: Vec<(usize, usize)>,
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
    /// `performs_once_at(P, Cap)`. The rows need not be in range: the rule
    /// of `multi_at` only asks if a row of `performs_at` is there too.
    pub performs_once_at: Vec<(usize, usize)>,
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
    &&& spec_pairs_in(f.renews_at@, v, n)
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

/// The pair `(a, b)` is in `r`.
pub fn pair_in(r: &[(usize, usize)], a: usize, b: usize) -> (res: bool)
    ensures
        res == spec_has(r@, a as int, b as int),
{
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] r@[j]).0 == a && r@[j].1 == b),
        decreases r@.len() - i,
    {
        if r[i].0 == a && r[i].1 == b {
            return true;
        }
        i += 1;
    }
    false
}

/// The pairs of `a` that are not in `b`, in the order of `a`.
pub fn minus(a: &[(usize, usize)], b: &[(usize, usize)]) -> (r: Vec<(usize, usize)>)
    ensures
        forall|x: int, y: int| #[trigger] spec_has(r@, x, y) == (spec_has(a@, x, y) && !spec_has(b@, x, y)),
        forall|n: int, m: int| spec_pairs_in(a@, n, m) ==> #[trigger] spec_pairs_in(r@, n, m),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|x: int, y: int| #[trigger] spec_has(r@, x, y) == (spec_has(a@.subrange(0, i as int), x, y)
                && !spec_has(b@, x, y)),
            forall|k: int| 0 <= k < r@.len() ==> exists|j: int| 0 <= j < i && #[trigger] r@[k] == a@[j],
        decreases a@.len() - i,
    {
        let (x, y) = a[i];
        let ghost before = r@;
        let ghost pre = a@.subrange(0, i as int);
        let ghost post = a@.subrange(0, i as int + 1);
        proof {
            assert(post == pre.push((x, y)));
            lemma_has_push(pre, x, y);
        }
        if !pair_in(b, x, y) {
            r.push((x, y));
            proof {
                lemma_has_push(before, x, y);
                assert forall|k: int| 0 <= k < r@.len() implies exists|j: int| 0 <= j < i + 1 && #[trigger] r@[k] == a@[j] by {
                    if k < before.len() {
                        assert(r@[k] == before[k]);
                    } else {
                        assert(r@[k] == a@[i as int]);
                    }
                }
            };
        }
        i += 1;
    }
    proof {
        assert(a@.subrange(0, a@.len() as int) == a@);
        assert forall|n: int, m: int| spec_pairs_in(a@, n, m) implies #[trigger] spec_pairs_in(r@, n, m) by {
            assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).0 < n && r@[k].1 < m by {
                let j = choose|j: int| 0 <= j < a@.len() && r@[k] == a@[j];
            }
        }
    }
    r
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

/// The flags of the values of `row`, for `n` indices.
pub open spec fn spec_mask(n: int, row: Seq<usize>) -> Seq<bool> {
    Seq::new(n as nat, |k: int| spec_row_has(row, k))
}

/// The kill nodes of the two searches of [`reach_targets`], at node `k`.
/// `killm` has the kill nodes, `tgtm` the targets and `back` the result of
/// the backward search. The backward search (`fwd` false) stops at a kill
/// node that is not a target and at a node with a rank below `low`
/// ([`spec_back_kill`]). The forward search (`fwd` true) stops at a kill
/// node and at each node outside the search region ([`spec_region`]).
pub open spec fn spec_kill_at(
    killm: Seq<bool>,
    tgtm: Seq<bool>,
    back: Seq<bool>,
    rank: Seq<usize>,
    low: int,
    fwd: bool,
    k: int,
) -> bool {
    if fwd {
        killm[k] || !((tgtm[k] || back[k]) && rank[k] >= low)
    } else {
        (killm[k] && !tgtm[k]) || rank[k] < low
    }
}

/// The kill nodes of [`spec_kill_at`], as flags.
pub open spec fn spec_kills(
    killm: Seq<bool>,
    tgtm: Seq<bool>,
    back: Seq<bool>,
    rank: Seq<usize>,
    low: int,
    fwd: bool,
) -> Seq<bool> {
    Seq::new(killm.len(), |k: int| spec_kill_at(killm, tgtm, back, rank, low, fwd, k))
}

/// The work space of [`reach_targets`]: four lists of `n` flags, each flag
/// false.
pub open spec fn spec_clear(s: Seq<bool>, n: int) -> bool {
    &&& s.len() == n
    &&& forall|i: int| 0 <= i < n ==> !(#[trigger] s[i])
}

/// [`spec_kill_at`] at node `k`.
fn kill_at(
    killm: &[bool],
    tgtm: &[bool],
    back: &[bool],
    rank: &[usize],
    low: usize,
    fwd: bool,
    k: usize,
) -> (r: bool)
    requires
        k < killm@.len(),
        tgtm@.len() == killm@.len(),
        back@.len() == killm@.len(),
        rank@.len() == killm@.len(),
    ensures
        r == spec_kill_at(killm@, tgtm@, back@, rank@, low as int, fwd, k as int),
{
    if fwd {
        killm[k] || !((tgtm[k] || back[k]) && rank[k] >= low)
    } else {
        (killm[k] && !tgtm[k]) || rank[k] < low
    }
}

/// A mark of one more node keeps the marks of the successors of each node.
pub proof fn lemma_marks_grow(succ: Seq<Seq<usize>>, out: Seq<bool>, q: int)
    requires
        0 <= q < out.len(),
        forall|p: int, j: int|
            0 <= p < succ.len() && 0 <= j < succ[p].len() ==> (#[trigger] succ[p][j]) < out.len(),
    ensures
        forall|x: int|
            0 <= x < succ.len() && #[trigger] crate::dataflow::spec_succs_marked(succ, out, x)
                ==> crate::dataflow::spec_succs_marked(succ, out.update(q, true), x),
{
    assert forall|x: int|
        0 <= x < succ.len() && #[trigger] crate::dataflow::spec_succs_marked(
            succ,
            out,
            x,
        ) implies crate::dataflow::spec_succs_marked(succ, out.update(q, true), x) by {
        assert forall|j: int| 0 <= j < succ[x].len() implies out.update(
            q,
            true,
        )[#[trigger] succ[x][j] as int] by {
            assert(out[succ[x][j] as int]);
        }
    }
}

/// A mark of node `q` and a push of `q` onto `touched` keep the touched list
/// equal to the marked nodes.
pub proof fn lemma_touch(out: Seq<bool>, touched: Seq<usize>, q: usize)
    requires
        q < out.len(),
        forall|i: int| 0 <= i < out.len() ==> (out[i] <==> #[trigger] spec_row_has(touched, i)),
        forall|j: int| 0 <= j < touched.len() ==> (#[trigger] touched[j]) < out.len(),
    ensures
        forall|i: int|
            0 <= i < out.len() ==> (out.update(q as int, true)[i] <==> #[trigger] spec_row_has(
                touched.push(q),
                i,
            )),
        forall|j: int| 0 <= j < touched.push(q).len() ==> (#[trigger] touched.push(q)[j]) < out.len(),
{
    let t2 = touched.push(q);
    assert forall|i: int| 0 <= i < out.len() implies (out.update(q as int, true)[i]
        <==> #[trigger] spec_row_has(t2, i)) by {
        if spec_row_has(touched, i) {
            let j = choose|j: int| 0 <= j < touched.len() && touched[j] as int == i;
            assert(t2[j] == touched[j]);
        }
        if spec_row_has(t2, i) {
            let j = choose|j: int| 0 <= j < t2.len() && t2[j] as int == i;
            if j < touched.len() {
                assert(t2[j] == touched[j]);
            }
        }
        if i == q as int {
            assert(t2[touched.len() as int] == q);
        }
    }
    assert forall|j: int| 0 <= j < t2.len() implies (#[trigger] t2[j]) < out.len() by {
        if j < touched.len() {
            assert(t2[j] == touched[j]);
        }
    }
}

/// The least fixpoint of `dataflow::propagate` from the gen nodes `seeds`.
///
/// `spec_kill_at` gives the kill nodes. `out` has `n` flags, all false, at
/// the start. At the end, it has the flags of the fixpoint. The result lists
/// the nodes with a set flag, so a caller can clear them again.
///
/// The search looks only at the nodes that it marks and at their edges, not
/// at each node of the graph. It is the work list of `dataflow::propagate`
/// with a list of seeds in place of the flags of the gen nodes, and its proof
/// uses the lemmas of `dataflow.rs`.
// The arguments of `spec_kill_at` are arguments of their own: the proof
// reads each one.
#[allow(clippy::too_many_arguments)]
pub fn search(
    adj: &[Vec<usize>],
    seeds: &[usize],
    killm: &[bool],
    tgtm: &[bool],
    back: &[bool],
    rank: &[usize],
    low: usize,
    fwd: bool,
    out: &mut Vec<bool>,
) -> (touched: Vec<usize>)
    requires
        forall|p: int, j: int|
            0 <= p < adj@.len() && 0 <= j < adj@[p]@.len() ==> (#[trigger] adj@[p]@[j])
                < adj@.len(),
        forall|j: int| 0 <= j < seeds@.len() ==> (#[trigger] seeds@[j]) < adj@.len(),
        killm@.len() == adj@.len(),
        tgtm@.len() == adj@.len(),
        back@.len() == adj@.len(),
        rank@.len() == adj@.len(),
        spec_clear(old(out)@, adj@.len() as int),
    ensures
        final(out)@.len() == adj@.len(),
        forall|i: int|
            0 <= i < adj@.len() ==> #[trigger] final(out)@[i] == crate::dataflow::spec_in_lfp(
                crate::dataflow::spec_view(adj),
                spec_mask(adj@.len() as int, seeds@),
                spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd),
                i,
            ),
        forall|i: int|
            0 <= i < adj@.len() ==> (final(out)@[i] <==> #[trigger] spec_row_has(touched@, i)),
        forall|j: int| 0 <= j < touched@.len() ==> (#[trigger] touched@[j]) < adj@.len(),
{
    // `n` is used only in the specs.
    #[allow(unused_variables)]
    let n = adj.len();
    let ghost sv = crate::dataflow::spec_view(adj);
    let ghost gen = spec_mask(n as int, seeds@);
    let ghost kill = spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd);
    proof {
        assert(sv.len() == n);
        assert forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() implies (
        #[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == adj@[p]@);
        }
        assert(crate::dataflow::spec_well_formed(sv, gen, kill));
        assert forall|i: int| 0 <= i < out@.len() && #[trigger] out@[i] implies crate::dataflow::spec_in_lfp(
            sv,
            gen,
            kill,
            i,
        ) by {}
    }
    let mut work: Vec<usize> = Vec::new();
    let mut touched: Vec<usize> = Vec::new();
    let mut s: usize = 0;
    while s < seeds.len()
        invariant
            s <= seeds.len(),
            n == adj.len(),
            sv == crate::dataflow::spec_view(adj),
            gen == spec_mask(n as int, seeds@),
            kill == spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd),
            forall|j: int| 0 <= j < seeds@.len() ==> (#[trigger] seeds@[j]) < n,
            crate::dataflow::spec_work_inv(sv, gen, kill, out@, work@, 0, -1),
            forall|j: int| 0 <= j < s ==> #[trigger] crate::dataflow::spec_succs_marked(
                sv,
                out@,
                seeds@[j] as int,
            ),
            forall|i: int| 0 <= i < n ==> (out@[i] <==> #[trigger] spec_row_has(touched@, i)),
            forall|j: int| 0 <= j < touched@.len() ==> (#[trigger] touched@[j]) < n,
        decreases seeds.len() - s,
    {
        let p = seeds[s];
        proof {
            assert(seeds@[s as int] == p);
            assert(gen[p as int]);
        }
        let row = &adj[p];
        assert(row@ == sv[p as int]);
        let mut j: usize = 0;
        while j < row.len()
            invariant
                s < seeds.len(),
                p == seeds@[s as int],
                p < n,
                gen[p as int],
                j <= row.len(),
                row@ == sv[p as int],
                n == adj.len(),
                sv == crate::dataflow::spec_view(adj),
                gen == spec_mask(n as int, seeds@),
                kill == spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd),
                forall|j2: int| 0 <= j2 < seeds@.len() ==> (#[trigger] seeds@[j2]) < n,
                crate::dataflow::spec_work_inv(sv, gen, kill, out@, work@, 0, -1),
                forall|j2: int| 0 <= j2 < s ==> #[trigger] crate::dataflow::spec_succs_marked(
                    sv,
                    out@,
                    seeds@[j2] as int,
                ),
                forall|jj: int| 0 <= jj < j ==> out@[#[trigger] sv[p as int][jj] as int],
                forall|i: int| 0 <= i < n ==> (out@[i] <==> #[trigger] spec_row_has(touched@, i)),
                forall|j2: int| 0 <= j2 < touched@.len() ==> (#[trigger] touched@[j2]) < n,
            decreases row.len() - j,
        {
            let q = row[j];
            if !out[q] {
                proof {
                    crate::dataflow::lemma_step_sound(sv, gen, kill, p as int, j as int);
                    crate::dataflow::lemma_mark_and_push(sv, gen, kill, out@, work@, 0, -1, q);
                    lemma_marks_grow(sv, out@, q as int);
                    lemma_touch(out@, touched@, q);
                    assert forall|j2: int| 0 <= j2 < s implies #[trigger] crate::dataflow::spec_succs_marked(
                        sv,
                        out@.update(q as int, true),
                        seeds@[j2] as int,
                    ) by {
                        assert(crate::dataflow::spec_succs_marked(sv, out@, seeds@[j2] as int));
                    }
                }
                out.set(q, true);
                work.push(q);
                touched.push(q);
            }
            j += 1;
        }
        assert(crate::dataflow::spec_succs_marked(sv, out@, p as int));
        s += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < n && gen[p] implies #[trigger] crate::dataflow::spec_succs_marked(
            sv,
            out@,
            p,
        ) by {
            let j = choose|j: int| 0 <= j < seeds@.len() && seeds@[j] as int == p;
            assert(crate::dataflow::spec_succs_marked(sv, out@, seeds@[j] as int));
        }
        assert(crate::dataflow::spec_work_inv(sv, gen, kill, out@, work@, n as int, -1));
    }
    while !work.is_empty()
        invariant
            n == adj.len(),
            sv == crate::dataflow::spec_view(adj),
            gen == spec_mask(n as int, seeds@),
            kill == spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd),
            killm@.len() == n,
            tgtm@.len() == n,
            back@.len() == n,
            rank@.len() == n,
            crate::dataflow::spec_work_inv(sv, gen, kill, out@, work@, n as int, -1),
            forall|i: int| 0 <= i < n ==> (out@[i] <==> #[trigger] spec_row_has(touched@, i)),
            forall|j2: int| 0 <= j2 < touched@.len() ==> (#[trigger] touched@[j2]) < n,
        decreases 2 * crate::dataflow::spec_count_unmarked(out@) + work.len(),
    {
        let ghost before = work@;
        match work.pop() {
            None => {},
            Some(p) => {
                proof {
                    crate::dataflow::lemma_pop(sv, gen, kill, out@, before, work@, p);
                }
                if !kill_at(killm, tgtm, back, rank, low, fwd, p) {
                    let ghost bound = 2 * crate::dataflow::spec_count_unmarked(out@) + work.len();
                    let row = &adj[p];
                    assert(row@ == sv[p as int]);
                    let mut j: usize = 0;
                    while j < row.len()
                        invariant
                            p < n,
                            !kill[p as int],
                            out@[p as int],
                            j <= row.len(),
                            row@ == sv[p as int],
                            n == adj.len(),
                            sv == crate::dataflow::spec_view(adj),
                            gen == spec_mask(n as int, seeds@),
                            kill == spec_kills(killm@, tgtm@, back@, rank@, low as int, fwd),
                            crate::dataflow::spec_work_inv(sv, gen, kill, out@, work@, n as int, p as int),
                            forall|jj: int| 0 <= jj < j ==> out@[#[trigger] sv[p as int][jj] as int],
                            2 * crate::dataflow::spec_count_unmarked(out@) + work.len() <= bound,
                            forall|i: int| 0 <= i < n ==> (out@[i] <==> #[trigger] spec_row_has(touched@, i)),
                            forall|j2: int| 0 <= j2 < touched@.len() ==> (#[trigger] touched@[j2]) < n,
                        decreases row.len() - j,
                    {
                        let q = row[j];
                        if !out[q] {
                            proof {
                                crate::dataflow::lemma_step_sound(sv, gen, kill, p as int, j as int);
                                crate::dataflow::lemma_mark_and_push(
                                    sv,
                                    gen,
                                    kill,
                                    out@,
                                    work@,
                                    n as int,
                                    p as int,
                                    q,
                                );
                                lemma_touch(out@, touched@, q);
                            }
                            out.set(q, true);
                            work.push(q);
                            touched.push(q);
                        }
                        j += 1;
                    }
                    assert(crate::dataflow::spec_succs_marked(sv, out@, p as int));
                }
            },
        }
    }
    proof {
        assert(work@ =~= Seq::<usize>::empty());
        crate::dataflow::lemma_done(sv, gen, kill, out@);
    }
    touched
}

/// Finds the targets that a gen node reaches, where `kills` has the kill
/// nodes: each target `t` with `spec_in_lfp(succ, gen, kill, t)`, for the
/// flags `gen` of `gens` and `kill` of `kills`.
///
/// The search runs in the region of the targets: one backward search from
/// the targets, then one forward search where each node outside the region
/// is a kill node (`lemma_region`). The ranks do not go down along an edge,
/// and each gen node has a rank of `low` or more. So the region has only
/// nodes with a rank of `low` or more.
///
/// The two searches look only at the nodes that they mark ([`search`]), and
/// the flags of the kill nodes, the targets and the two searches are in the
/// work space `killm`, `tgtm`, `back` and `fwd`: each flag is false at the
/// start and at the end. So a call costs as much as the region and the
/// nodes next to it, not as much as the graph. A call that made a list of
/// flags for each node made the work of the checker grow with the product
/// of the variables and the nodes (the shape `handlers` of the scale test).
///
/// The second result is the size of the region, for the work counters of
/// the checker. With `evidence`, the third result has, for each target, the
/// index in `gens` of the first gen node that reaches the target alone, or
/// `usize::MAX` (`first_labels`; only its bounds are proved). `lab` is its
/// work space, with `usize::MAX` in each entry.
// The four lists of flags of the work space are arguments of their own: the
// proof reads each one.
#[allow(clippy::too_many_arguments)]
pub fn reach_targets(
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    gens: &[usize],
    kills: &[usize],
    targets: &[usize],
    rank: &[usize],
    low: usize,
    killm: &mut Vec<bool>,
    tgtm: &mut Vec<bool>,
    back: &mut Vec<bool>,
    fwd: &mut Vec<bool>,
    evidence: bool,
    lab: &mut Vec<usize>,
) -> (r: (Vec<bool>, usize, Vec<usize>))
    requires
        forall|p: int, j: int|
            0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j])
                < succ@.len(),
        forall|p: int, j: int|
            0 <= p < pred@.len() && 0 <= j < pred@[p]@.len() ==> (#[trigger] pred@[p]@[j])
                < pred@.len(),
        pred@.len() == succ@.len(),
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(crate::dataflow::spec_view(succ), p, q) == crate::dataflow::spec_edge(crate::dataflow::spec_view(pred), q, p),
        forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < succ@.len(),
        forall|j: int| 0 <= j < kills@.len() ==> (#[trigger] kills@[j]) < succ@.len(),
        forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < succ@.len(),
        rank@.len() == succ@.len(),
        spec_monotone(crate::dataflow::spec_view(succ), rank@),
        forall|j: int| 0 <= j < gens@.len() ==> rank@[#[trigger] gens@[j] as int] >= low,
        spec_clear(old(killm)@, succ@.len() as int),
        spec_clear(old(tgtm)@, succ@.len() as int),
        spec_clear(old(back)@, succ@.len() as int),
        spec_clear(old(fwd)@, succ@.len() as int),
        evidence ==> old(lab)@.len() == succ@.len(),
    ensures
        final(lab)@.len() == old(lab)@.len(),
        evidence ==> r.2@.len() == targets@.len(),
        spec_clear(final(killm)@, succ@.len() as int),
        spec_clear(final(tgtm)@, succ@.len() as int),
        spec_clear(final(back)@, succ@.len() as int),
        spec_clear(final(fwd)@, succ@.len() as int),
        r.0@.len() == targets@.len(),
        forall|j: int|
            0 <= j < targets@.len() ==> #[trigger] r.0@[j] == crate::dataflow::spec_in_lfp(
                crate::dataflow::spec_view(succ),
                spec_mask(succ@.len() as int, gens@),
                spec_mask(succ@.len() as int, kills@),
                targets@[j] as int,
            ),
{
    let ghost sv = crate::dataflow::spec_view(succ);
    let ghost pv = crate::dataflow::spec_view(pred);
    let ghost li = low as int;
    // `n` is used only in the specs.
    #[allow(unused_variables)]
    let n = succ.len();
    let ghost gen = spec_mask(n as int, gens@);
    let ghost kill = spec_mask(n as int, kills@);
    let ghost tgt = spec_mask(n as int, targets@);
    mark(killm, kills, true);
    mark(tgtm, targets, true);
    proof {
        assert(killm@ =~= kill);
        assert(tgtm@ =~= tgt);
    }
    // The backward search from the targets. The kill nodes of the forward
    // search are not set yet: `fwd` is all false.
    let touched_b = search(pred, targets, killm, tgtm, fwd, rank, low, false, back);
    proof {
        let kb = spec_back_kill(tgt, kill, rank@, li);
        assert(spec_kills(killm@, tgtm@, fwd@, rank@, li, false) =~= kb);
        assert(spec_mask(pred@.len() as int, targets@) =~= tgt);
        assert(pv.len() == n);
        assert forall|p: int, j: int| 0 <= p < pv.len() && 0 <= j < pv[p].len() implies (
        #[trigger] pv[p][j]) < pv.len() by {
            assert(pv[p] == pred@[p]@);
        }
        assert forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() implies (
        #[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == succ@[p]@);
        }
    }
    // The gen nodes in the region.
    let mut seeds: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < gens.len()
        invariant
            i <= gens.len(),
            n == succ@.len(),
            back@.len() == n,
            tgtm@.len() == n,
            rank@.len() == n,
            forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < n,
            forall|j: int| 0 <= j < seeds@.len() ==> (#[trigger] seeds@[j]) < n,
            forall|k: int|
                #[trigger] spec_row_has(seeds@, k) <==> exists|j: int|
                    0 <= j < i && gens@[j] as int == k && (tgtm@[k] || back@[k]) && rank@[k]
                        >= low,
        decreases gens.len() - i,
    {
        let g = gens[i];
        let ghost before = seeds@;
        if (tgtm[g] || back[g]) && rank[g] >= low {
            seeds.push(g);
        }
        proof {
            assert forall|k: int| #[trigger] spec_row_has(seeds@, k) <==> exists|j: int|
                0 <= j < i + 1 && gens@[j] as int == k && (tgtm@[k] || back@[k]) && rank@[k]
                    >= low by {
                if spec_row_has(seeds@, k) {
                    let j2 = choose|j2: int| 0 <= j2 < seeds@.len() && seeds@[j2] as int == k;
                    if j2 < before.len() {
                        assert(seeds@[j2] == before[j2]);
                        assert(spec_row_has(before, k));
                    } else {
                        assert(gens@[i as int] as int == k);
                    }
                }
                if exists|j: int|
                    0 <= j < i + 1 && gens@[j] as int == k && (tgtm@[k] || back@[k]) && rank@[k]
                        >= low {
                    let j = choose|j: int|
                        0 <= j < i + 1 && gens@[j] as int == k && (tgtm@[k] || back@[k])
                            && rank@[k] >= low;
                    if j < i {
                        assert(spec_row_has(before, k));
                        let j2 = choose|j2: int| 0 <= j2 < before.len() && before[j2] as int == k;
                        assert(seeds@[j2] == before[j2]);
                    } else {
                        assert(seeds@[before.len() as int] == g);
                    }
                }
            }
            assert forall|j: int| 0 <= j < seeds@.len() implies (#[trigger] seeds@[j]) < n by {
                if j < before.len() {
                    assert(seeds@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    // The forward search in the region.
    let touched_f = search(succ, seeds.as_slice(), killm, tgtm, back, rank, low, true, fwd);
    proof {
        let kb = spec_back_kill(tgt, kill, rank@, li);
        let g2 = Seq::new(gen.len(), |k: int| gen[k] && spec_region(pv, tgt, kill, rank@, li, k));
        let k2 = Seq::new(kill.len(), |k: int| kill[k] || !spec_region(pv, tgt, kill, rank@, li, k));
        assert forall|k: int| 0 <= k < n implies (#[trigger] spec_region(pv, tgt, kill, rank@, li, k))
            == ((tgtm@[k] || back@[k]) && rank@[k] >= low) by {
            assert(back@[k] == crate::dataflow::spec_in_lfp(pv, tgt, kb, k));
        }
        assert forall|k: int| 0 <= k < n implies #[trigger] spec_mask(n as int, seeds@)[k] == g2[k] by {
            if spec_row_has(seeds@, k) {
                let j = choose|j: int|
                    0 <= j < gens@.len() && gens@[j] as int == k && (tgtm@[k] || back@[k])
                        && rank@[k] >= low;
                assert(spec_row_has(gens@, k));
            }
            if g2[k] {
                let j = choose|j: int| 0 <= j < gens@.len() && gens@[j] as int == k;
                assert(exists|j: int|
                    0 <= j < gens@.len() && gens@[j] as int == k && (tgtm@[k] || back@[k])
                        && rank@[k] >= low);
            }
        }
        assert(spec_mask(n as int, seeds@) =~= g2);
        assert(spec_kills(killm@, tgtm@, back@, rank@, li, true) =~= k2);
        assert forall|p: int| 0 <= p < gen.len() && #[trigger] gen[p] implies rank@[p] >= low by {
            let j = choose|j: int| 0 <= j < gens@.len() && gens@[j] as int == p;
        }
    }
    proof {
        assert forall|i2: int| 0 <= i2 < n && !spec_row_has(kills@, i2) implies !(#[trigger] killm@[i2]) by {
            assert(killm@[i2] == kill[i2]);
        }
    }
    // The evidence: the first gen node that reaches each target alone. Only
    // the bounds of this part are proved.
    let labels = if evidence {
        first_labels(succ, gens, targets, killm, tgtm, back, rank, low, fwd, touched_f.as_slice(), lab)
    } else {
        Vec::new()
    };
    let mut out: Vec<bool> = Vec::new();
    let mut j: usize = 0;
    while j < targets.len()
        invariant
            j <= targets.len(),
            n == succ@.len(),
            fwd@.len() == n,
            out@.len() == j,
            forall|jj: int| 0 <= jj < targets@.len() ==> (#[trigger] targets@[jj]) < n,
            forall|k: int|
                0 <= k < n ==> #[trigger] fwd@[k] == crate::dataflow::spec_in_lfp(
                    sv,
                    Seq::new(gen.len(), |k: int| gen[k] && spec_region(pv, tgt, kill, rank@, li, k)),
                    Seq::new(kill.len(), |k: int| kill[k] || !spec_region(pv, tgt, kill, rank@, li, k)),
                    k,
                ),
            forall|jj: int|
                0 <= jj < j ==> #[trigger] out@[jj] == crate::dataflow::spec_in_lfp(
                    sv,
                    gen,
                    kill,
                    targets@[jj] as int,
                ),
            sv == crate::dataflow::spec_view(succ),
            pv == crate::dataflow::spec_view(pred),
            gen == spec_mask(n as int, gens@),
            kill == spec_mask(n as int, kills@),
            tgt == spec_mask(n as int, targets@),
            li == low as int,
            crate::dataflow::spec_well_formed(sv, gen, kill),
            crate::dataflow::spec_well_formed(pv, tgt, spec_back_kill(tgt, kill, rank@, li)),
            forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == crate::dataflow::spec_edge(pv, q, p),
            rank@.len() == n,
            spec_monotone(sv, rank@),
            forall|p: int| 0 <= p < gen.len() && #[trigger] gen[p] ==> rank@[p] >= low,
            forall|i2: int| 0 <= i2 < n ==> (fwd@[i2] <==> #[trigger] spec_row_has(touched_f@, i2)),
            forall|j2: int| 0 <= j2 < touched_f@.len() ==> (#[trigger] touched_f@[j2]) < n,
            forall|i2: int| 0 <= i2 < n ==> (back@[i2] <==> #[trigger] spec_row_has(touched_b@, i2)),
            forall|j2: int| 0 <= j2 < touched_b@.len() ==> (#[trigger] touched_b@[j2]) < n,
            killm@.len() == n,
            forall|i2: int| 0 <= i2 < n && !spec_row_has(kills@, i2) ==> !(#[trigger] killm@[i2]),
            forall|j2: int| 0 <= j2 < kills@.len() ==> (#[trigger] kills@[j2]) < n,
            fwd@.len() == n,
            back@.len() == n,
            tgtm@ == tgt,
            tgtm@.len() == n,
        decreases targets.len() - j,
    {
        let t = targets[j];
        proof {
            assert(targets@[j as int] == t);
            assert(tgt[t as int]);
            lemma_region(sv, pv, gen, kill, tgt, rank@, li, t as int);
        }
        out.push(fwd[t]);
        j += 1;
    }
    // The size of the region: the nodes of the backward search and the
    // targets, with a rank of `low` or more.
    let mut size: usize = 0;
    let mut k: usize = 0;
    while k < touched_b.len()
        invariant
            k <= touched_b.len(),
            rank@.len() == n,
            n == succ@.len(),
            forall|i2: int| 0 <= i2 < n ==> (fwd@[i2] <==> #[trigger] spec_row_has(touched_f@, i2)),
            forall|j2: int| 0 <= j2 < touched_f@.len() ==> (#[trigger] touched_f@[j2]) < n,
            forall|i2: int| 0 <= i2 < n ==> (back@[i2] <==> #[trigger] spec_row_has(touched_b@, i2)),
            forall|j2: int| 0 <= j2 < touched_b@.len() ==> (#[trigger] touched_b@[j2]) < n,
            killm@.len() == n,
            forall|i2: int| 0 <= i2 < n && !spec_row_has(kills@, i2) ==> !(#[trigger] killm@[i2]),
            forall|j2: int| 0 <= j2 < kills@.len() ==> (#[trigger] kills@[j2]) < n,
            fwd@.len() == n,
            back@.len() == n,
            tgtm@ == tgt,
            tgtm@.len() == n,
            forall|jj: int| 0 <= jj < targets@.len() ==> (#[trigger] targets@[jj]) < n,
        decreases touched_b.len() - k,
    {
        if rank[touched_b[k]] >= low && size < usize::MAX {
            size += 1;
        }
        k += 1;
    }
    // A target counts once: the loop clears its flag.
    proof {
        assert forall|i2: int| 0 <= i2 < n && !spec_row_has(targets@, i2) implies !(#[trigger] tgtm@[i2]) by {
            assert(tgtm@[i2] == tgt[i2]);
        }
    }
    let mut k: usize = 0;
    while k < targets.len()
        invariant
            k <= targets.len(),
            n == succ@.len(),
            rank@.len() == n,
            back@.len() == n,
            tgtm@.len() == n,
            forall|jj: int| 0 <= jj < targets@.len() ==> (#[trigger] targets@[jj]) < n,
            forall|i2: int| 0 <= i2 < n && !spec_row_has(targets@, i2) ==> !(#[trigger] tgtm@[i2]),
            forall|i2: int| 0 <= i2 < n ==> (fwd@[i2] <==> #[trigger] spec_row_has(touched_f@, i2)),
            forall|j2: int| 0 <= j2 < touched_f@.len() ==> (#[trigger] touched_f@[j2]) < n,
            forall|i2: int| 0 <= i2 < n ==> (back@[i2] <==> #[trigger] spec_row_has(touched_b@, i2)),
            forall|j2: int| 0 <= j2 < touched_b@.len() ==> (#[trigger] touched_b@[j2]) < n,
            killm@.len() == n,
            forall|i2: int| 0 <= i2 < n && !spec_row_has(kills@, i2) ==> !(#[trigger] killm@[i2]),
            forall|j2: int| 0 <= j2 < kills@.len() ==> (#[trigger] kills@[j2]) < n,
            fwd@.len() == n,
            back@.len() == n,
        decreases targets.len() - k,
    {
        let t = targets[k];
        if tgtm[t] {
            if !back[t] && rank[t] >= low && size < usize::MAX {
                size += 1;
            }
            tgtm.set(t, false);
        }
        k += 1;
    }
    // The flags go back to false.
    mark(fwd, touched_f.as_slice(), false);
    mark(back, touched_b.as_slice(), false);
    mark(tgtm, targets, false);
    mark(killm, kills, false);
    proof {
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] killm@[i2]) by {}
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] tgtm@[i2]) by {}
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] back@[i2]) by {}
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] fwd@[i2]) by {}
    }
    (out, size, labels)
}

/// The evidence of [`reach_targets`]: for each target, the index in `gens`
/// of the first gen node that reaches the target alone, or `usize::MAX`.
/// One search runs from each gen node of the region, in the order of
/// `gens`. It marks the nodes of the fixpoint `fwd` that no earlier search
/// marked, and it stops at marked nodes and at the kill nodes of the forward
/// search. An earlier search reached each node that a later search can reach
/// through a marked node. So the mark of a node is the first gen node that
/// reaches it alone. `lab` is the work space: each entry is `usize::MAX` at
/// the start and at the end. Only the bounds are proved.
// The arguments of `spec_kill_at` are arguments of their own.
#[allow(clippy::too_many_arguments)]
fn first_labels(
    succ: &[Vec<usize>],
    gens: &[usize],
    targets: &[usize],
    killm: &[bool],
    tgtm: &[bool],
    back: &[bool],
    rank: &[usize],
    low: usize,
    fwd: &[bool],
    touched: &[usize],
    lab: &mut Vec<usize>,
) -> (r: Vec<usize>)
    requires
        forall|p: int, j: int|
            0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j])
                < succ@.len(),
        forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < succ@.len(),
        forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < succ@.len(),
        forall|j: int| 0 <= j < touched@.len() ==> (#[trigger] touched@[j]) < succ@.len(),
        killm@.len() == succ@.len(),
        tgtm@.len() == succ@.len(),
        back@.len() == succ@.len(),
        rank@.len() == succ@.len(),
        fwd@.len() == succ@.len(),
        old(lab)@.len() == succ@.len(),
    ensures
        final(lab)@.len() == succ@.len(),
        r@.len() == targets@.len(),
{
    let n = succ.len();
    // Each pop takes a node that a search marked, and a search marks a node
    // only once. So `n` pops are sufficient.
    let mut fuel: usize = n;
    let mut k: usize = 0;
    while k < gens.len()
        invariant
            k <= gens@.len(),
            n == succ@.len(),
            lab@.len() == n,
            forall|p: int, j: int|
                0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j])
                    < succ@.len(),
            forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < n,
            killm@.len() == n,
            tgtm@.len() == n,
            back@.len() == n,
            rank@.len() == n,
            fwd@.len() == n,
        decreases gens@.len() - k,
    {
        let g = gens[k];
        if (tgtm[g] || back[g]) && rank[g] >= low {
            let mut work: Vec<usize> = Vec::new();
            let mut cur = g;
            loop
                invariant
                    cur < n,
                    k < gens@.len(),
                    n == succ@.len(),
                    lab@.len() == n,
                    forall|p: int, j: int|
                        0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j])
                            < succ@.len(),
                    forall|j: int| 0 <= j < work@.len() ==> (#[trigger] work@[j]) < n,
                    killm@.len() == n,
                    tgtm@.len() == n,
                    back@.len() == n,
                    rank@.len() == n,
                    fwd@.len() == n,
                decreases fuel,
            {
                let row = &succ[cur];
                let mut j: usize = 0;
                while j < row.len()
                    invariant
                        j <= row@.len(),
                        cur < n,
                        row@ == succ@[cur as int]@,
                        n == succ@.len(),
                        lab@.len() == n,
                        forall|p: int, j2: int|
                            0 <= p < succ@.len() && 0 <= j2 < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j2])
                                < succ@.len(),
                        forall|j2: int| 0 <= j2 < work@.len() ==> (#[trigger] work@[j2]) < n,
                        killm@.len() == n,
                        tgtm@.len() == n,
                        back@.len() == n,
                        rank@.len() == n,
                        fwd@.len() == n,
                    decreases row@.len() - j,
                {
                    let q = row[j];
                    if fwd[q] && lab[q] == usize::MAX {
                        lab.set(q, k);
                        if !killm[q] && (tgtm[q] || back[q]) && rank[q] >= low {
                            work.push(q);
                        }
                    }
                    j += 1;
                }
                if fuel == 0 {
                    break;
                }
                match work.pop() {
                    Some(p) => {
                        cur = p;
                        fuel -= 1;
                    },
                    None => {
                        break;
                    },
                }
            }
        }
        k += 1;
    }
    let mut r: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < targets.len()
        invariant
            j <= targets@.len(),
            r@.len() == j,
            n == succ@.len(),
            lab@.len() == n,
            forall|j2: int| 0 <= j2 < targets@.len() ==> (#[trigger] targets@[j2]) < n,
        decreases targets@.len() - j,
    {
        r.push(lab[targets[j]]);
        j += 1;
    }
    // Each marked node is in the fixpoint, so `touched` lists it.
    let mut j: usize = 0;
    while j < touched.len()
        invariant
            j <= touched@.len(),
            n == succ@.len(),
            lab@.len() == n,
            forall|j2: int| 0 <= j2 < touched@.len() ==> (#[trigger] touched@[j2]) < n,
        decreases touched@.len() - j,
    {
        lab.set(touched[j], usize::MAX);
        j += 1;
    }
    r
}

} // verus!

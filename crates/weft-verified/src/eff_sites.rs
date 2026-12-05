//! L5 part 2 (track P gap 8): the decision core of the facts that the row
//! checks use.
//!
//! The fact generator gives the destinations of an effect and the clauses
//! that a call runs. This file has the parts of that work that decide:
//!
//! * [`resolve_chain`]: the local handlers of an effect on a chain of
//!   capability environments (`frames::resolve_all`). The walk goes from the
//!   inner environment to the outer one. It takes the handler of each
//!   environment that adds the effect, and it stops at the first environment
//!   that adds the effect through a captured capability (no handler).
//! * [`made_site_core`]: the made-site rule of a run of a function value
//!   (`frames::made_site_dests`, issue #120). The run chain is the chain of
//!   the run node. Each value that the call can run was made in an
//!   environment of the run chain (an index into it). The destinations are
//!   the handlers of [`resolve_chain`] from each such index that the old
//!   destinations (`frames::run_dests`) also hold.
//! * [`pass_ops`]: one step of the walk of `frames::call_row_ops`. The
//!   operations of a callee go through the handler around the call: an
//!   operation that a local clause serves stops there, and the other
//!   operations go on to the caller.
//! * [`kept_clauses`]: the clauses that a call runs
//!   (`clause::call_op_clauses`): the clauses whose operation is in the
//!   walk set, or each clause with no walk set.
//!
//! The postconditions are exact. `proofs/link/src/sites_link.rs` links them
//! to the models `proofs/effects/src/made_site.rs` and `per_op.rs`.
//!
//! `crates/weft-sema/src/factgen/frames.rs` and
//! `crates/weft-sema/src/analysis/clause.rs` call these functions.
//! `proofs/link` includes this file.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The chain of capability environments
// ---------------------------------------------------------------------------

/// One capability environment of a chain, for one effect.
#[derive(Clone, Copy)]
pub struct EnvRow {
    /// True if the environment adds the capability of the effect.
    pub adds: bool,
    /// The handler of the handled body that opens the environment. `None`
    /// for an environment with no handled body (a closure environment: the
    /// capability is a capture, and the effect goes past the function).
    pub handler: Option<u64>,
}

/// The handlers of the effect on chain `c` from index `i`, in their order:
/// the handler of each environment that adds the effect, up to the first
/// environment that adds it with no handler.
pub open spec fn spec_resolve(c: Seq<EnvRow>, i: int) -> Seq<u64>
    decreases c.len() - i,
{
    if i < 0 || i >= c.len() {
        Seq::empty()
    } else if c[i].adds {
        match c[i].handler {
            None => Seq::empty(),
            Some(h) => seq![h] + spec_resolve(c, i + 1),
        }
    } else {
        spec_resolve(c, i + 1)
    }
}

/// True if environment `r` adds the effect with no handler: the walk stops.
pub open spec fn spec_stops(r: EnvRow) -> bool {
    r.adds && r.handler is None
}

/// True if `h` is the handler of an environment of `c` at index `k >= i`
/// that adds the effect, and no environment between `i` and `k` stops the walk.
pub open spec fn spec_in_resolve(c: Seq<EnvRow>, i: int, h: u64) -> bool {
    exists|k: int|
        i <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
            i <= j < k ==> !#[trigger] spec_stops(c[j])
}

/// The members of `spec_resolve(c, i)` are exactly the handlers of
/// `spec_in_resolve(c, i, _)`.
pub proof fn lemma_resolve_member(c: Seq<EnvRow>, i: int, h: u64)
    requires
        0 <= i,
    ensures
        spec_resolve(c, i).contains(h) <==> spec_in_resolve(c, i, h),
    decreases c.len() - i,
{
    if i >= c.len() {
        assert(spec_resolve(c, i) =~= Seq::<u64>::empty());
    } else {
        lemma_resolve_member(c, i + 1, h);
        let r = spec_resolve(c, i);
        let r1 = spec_resolve(c, i + 1);
        if c[i].adds && c[i].handler is None {
            assert(r =~= Seq::<u64>::empty());
            if spec_in_resolve(c, i, h) {
                let k = choose|k: int|
                    i <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                        i <= j < k ==> !#[trigger] spec_stops(c[j]);
                if k > i {
                    assert(spec_stops(c[i]));
                }
            }
        } else if c[i].adds {
            let x = c[i].handler->Some_0;
            assert(r == seq![x] + r1);
            if r.contains(h) {
                let m = choose|m: int| 0 <= m < r.len() && r[m] == h;
                if m == 0 {
                    assert(spec_in_resolve(c, i, h));
                } else {
                    assert(r1[m - 1] == h);
                    let k = choose|k: int|
                        i + 1 <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                            i + 1 <= j < k ==> !#[trigger] spec_stops(c[j]);
                    assert(forall|j: int| i <= j < k ==> !#[trigger] spec_stops(c[j]));
                }
            }
            if spec_in_resolve(c, i, h) {
                let k = choose|k: int|
                    i <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                        i <= j < k ==> !#[trigger] spec_stops(c[j]);
                if k == i {
                    assert(r[0] == h);
                } else {
                    assert(spec_in_resolve(c, i + 1, h));
                    let m = choose|m: int| 0 <= m < r1.len() && r1[m] == h;
                    assert(r[m + 1] == h);
                }
            }
        } else {
            assert(r == r1);
            assert(!spec_stops(c[i]));
            if spec_in_resolve(c, i + 1, h) {
                let k = choose|k: int|
                    i + 1 <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                        i + 1 <= j < k ==> !#[trigger] spec_stops(c[j]);
                assert(forall|j: int| i <= j < k ==> !#[trigger] spec_stops(c[j]));
            }
            if spec_in_resolve(c, i, h) {
                let k = choose|k: int|
                    i <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                        i <= j < k ==> !#[trigger] spec_stops(c[j]);
                assert(k != i);
                assert(spec_in_resolve(c, i + 1, h));
            }
        }
    }
}

/// The local handlers of the effect on chain `c` from index `from`
/// (`frames::resolve_all` without the destination past the function).
pub fn resolve_chain(c: &[EnvRow], from: usize) -> (out: Vec<u64>)
    ensures
        out@ == spec_resolve(c@, from as int),
{
    let mut out: Vec<u64> = Vec::new();
    let mut i = from;
    if i >= c.len() {
        assert(out@ =~= spec_resolve(c@, from as int));
        return out;
    }
    while i < c.len()
        invariant
            from <= i <= c.len(),
            out@ + spec_resolve(c@, i as int) == spec_resolve(c@, from as int),
        decreases c.len() - i,
    {
        let r = c[i];
        if r.adds {
            match r.handler {
                None => {
                    assert(spec_resolve(c@, i as int) =~= Seq::<u64>::empty());
                    assert(out@ + Seq::<u64>::empty() =~= out@);
                    return out;
                },
                Some(h) => {
                    let ghost before = out@;
                    out.push(h);
                    assert(spec_resolve(c@, i as int) == seq![h] + spec_resolve(c@, i + 1));
                    assert(before + (seq![h] + spec_resolve(c@, i + 1)) =~= out@ + spec_resolve(
                        c@,
                        i + 1,
                    ));
                },
            }
        }
        i += 1;
    }
    assert(spec_resolve(c@, i as int) =~= Seq::<u64>::empty());
    assert(out@ + Seq::<u64>::empty() =~= out@);
    out
}

// ---------------------------------------------------------------------------
// The made-site rule
// ---------------------------------------------------------------------------

/// True if each made index is an index of the run chain, and there is at
/// least one. Else the rule does not apply.
pub open spec fn spec_made_known(run: Seq<EnvRow>, made: Seq<usize>) -> bool {
    &&& made.len() > 0
    &&& forall|k: int| 0 <= k < made.len() ==> (#[trigger] made[k] as int) < run.len()
}

/// `h` is a destination of the made-site rule: a handler of the chain of a
/// made environment that the old destinations also hold.
pub open spec fn spec_made_dest(run: Seq<EnvRow>, made: Seq<usize>, old: Seq<u64>, h: u64) -> bool {
    &&& old.contains(h)
    &&& exists|k: int| 0 <= k < made.len() && #[trigger] spec_resolve(run, made[k] as int).contains(h)
}

/// True if `v` holds `x`.
pub fn contains_u64(v: &[u64], x: u64) -> (r: bool)
    ensures
        r == v@.contains(x),
{
    let mut i = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != x,
        decreases v.len() - i,
    {
        if v[i] == x {
            assert(v@[i as int] == x);
            return true;
        }
        i += 1;
    }
    false
}

/// The handlers of the made-site rule of a call (`frames::made_site_dests`).
///
/// `run` is the chain of the environment of the call, `made` the index on
/// `run` of the environment where each value that the call can run was
/// made, and `old` the handlers of the old destinations (`run_dests`).
/// `None` if `made` is empty or an index is not on the chain: then the
/// caller uses the old destinations.
pub fn made_site_core(run: &[EnvRow], made: &[usize], old: &[u64]) -> (r: Option<Vec<u64>>)
    ensures
        r is None <==> !spec_made_known(run@, made@),
        r matches Some(out) ==> forall|h: u64| #[trigger] out@.contains(h) <==> spec_made_dest(run@, made@, old@, h),
{
    if made.is_empty() {
        return None;
    }
    let mut k = 0;
    while k < made.len()
        invariant
            0 <= k <= made.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] made@[j] as int) < run@.len(),
        decreases made.len() - k,
    {
        if made[k] >= run.len() {
            assert(!spec_made_known(run@, made@));
            return None;
        }
        k += 1;
    }
    let mut out: Vec<u64> = Vec::new();
    let mut k = 0;
    while k < made.len()
        invariant
            0 <= k <= made.len(),
            forall|h: u64|
                #[trigger] out@.contains(h) <==> (old@.contains(h) && exists|j: int|
                    0 <= j < k && #[trigger] spec_resolve(run@, made@[j] as int).contains(h)),
        decreases made.len() - k,
    {
        let rs = resolve_chain(run, made[k]);
        let ghost before = out@;
        let mut i = 0;
        while i < rs.len()
            invariant
                0 <= i <= rs.len(),
                0 <= k < made.len(),
                rs@ == spec_resolve(run@, made@[k as int] as int),
                forall|h: u64|
                    #[trigger] out@.contains(h) <==> (before.contains(h) || (old@.contains(h) && exists|m: int|
                        0 <= m < i && rs@[m] == h)),
                forall|h: u64|
                    #[trigger] before.contains(h) <==> (old@.contains(h) && exists|j: int|
                        0 <= j < k && #[trigger] spec_resolve(run@, made@[j] as int).contains(h)),
            decreases rs.len() - i,
        {
            let h = rs[i];
            let keep = contains_u64(old, h);
            let ghost o1 = out@;
            if keep {
                out.push(h);
            }
            assert forall|x: u64| #[trigger] out@.contains(x) <==> (before.contains(x) || (old@.contains(x)
                && exists|m: int| 0 <= m < i + 1 && rs@[m] == x)) by {
                if keep {
                    if out@.contains(x) {
                        let q = choose|q: int| 0 <= q < out@.len() && out@[q] == x;
                        if q < o1.len() {
                            assert(o1[q] == x);
                            assert(o1.contains(x));
                        } else {
                            assert(rs@[i as int] == x);
                        }
                    }
                    if old@.contains(x) && exists|m: int| 0 <= m < i + 1 && rs@[m] == x {
                        let m = choose|m: int| 0 <= m < i + 1 && rs@[m] == x;
                        if m < i {
                            assert(o1.contains(x));
                            let q = choose|q: int| 0 <= q < o1.len() && o1[q] == x;
                            assert(out@[q] == x);
                        } else {
                            assert(out@[o1.len() as int] == x);
                        }
                    }
                    if before.contains(x) {
                        assert(o1.contains(x));
                        let q = choose|q: int| 0 <= q < o1.len() && o1[q] == x;
                        assert(out@[q] == x);
                    }
                } else {
                    assert(out@ == o1);
                    if old@.contains(x) && exists|m: int| 0 <= m < i + 1 && rs@[m] == x {
                        let m = choose|m: int| 0 <= m < i + 1 && rs@[m] == x;
                        if m == i {
                            assert(x == h);
                        }
                    }
                }
            }
            i += 1;
        }
        assert forall|h: u64| #[trigger] out@.contains(h) <==> (old@.contains(h) && exists|j: int|
            0 <= j < k + 1 && #[trigger] spec_resolve(run@, made@[j] as int).contains(h)) by {
            if old@.contains(h) && exists|j: int|
                0 <= j < k + 1 && #[trigger] spec_resolve(run@, made@[j] as int).contains(h) {
                let j = choose|j: int|
                    0 <= j < k + 1 && #[trigger] spec_resolve(run@, made@[j] as int).contains(h);
                if j == k {
                    let m = choose|m: int| 0 <= m < rs@.len() && rs@[m] == h;
                    assert(exists|m: int| 0 <= m < rs@.len() && rs@[m] == h);
                } else {
                    assert(before.contains(h));
                }
            }
            if out@.contains(h) && !before.contains(h) {
                let m = choose|m: int| 0 <= m < rs@.len() && rs@[m] == h;
                assert(rs@.contains(h));
                assert(spec_resolve(run@, made@[k as int] as int).contains(h));
            }
        }
        k += 1;
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// The clause runs of a call, per operation
// ---------------------------------------------------------------------------

/// The serving of an operation by the handler around a call: a local clause
/// serves it.
pub const SERVED_LOCAL: u8 = 0;
/// The serving of an operation: it goes on to a handler of the caller.
pub const SERVED_CALLER: u8 = 1;
/// The serving of an operation: it goes out of a closure through a capture.
/// The walk does not know the operations then.
pub const SERVED_CAPTURE: u8 = 2;

/// True if the walk does not know: an operation goes out through a capture.
pub open spec fn spec_pass_unknown(handled: bool, serve: Seq<u8>) -> bool {
    handled && exists|j: int| 0 <= j < serve.len() && #[trigger] serve[j] != SERVED_LOCAL && serve[j] != SERVED_CALLER
}

/// True if operation `j` of a callee goes on to the caller: no handler is
/// around the call, or the handler passes it on.
pub open spec fn spec_passes(handled: bool, serve: Seq<u8>, j: int) -> bool {
    !handled || serve[j] == SERVED_CALLER
}

/// The operations below `n` that go on to the caller, in their order.
pub open spec fn spec_pass_upto(sub: Seq<u32>, handled: bool, serve: Seq<u8>, n: int) -> Seq<u32>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if spec_passes(handled, serve, n - 1) {
        spec_pass_upto(sub, handled, serve, n - 1).push(sub[n - 1])
    } else {
        spec_pass_upto(sub, handled, serve, n - 1)
    }
}

/// The members of `spec_pass_upto`: the operations of an index below `n`
/// that go on to the caller.
pub proof fn lemma_pass_member(sub: Seq<u32>, handled: bool, serve: Seq<u8>, n: int, o: u32)
    requires
        0 <= n <= sub.len(),
    ensures
        spec_pass_upto(sub, handled, serve, n).contains(o) <==> exists|j: int|
            0 <= j < n && sub[j] == o && #[trigger] spec_passes(handled, serve, j),
    decreases n,
{
    if n > 0 {
        lemma_pass_member(sub, handled, serve, n - 1, o);
        let r = spec_pass_upto(sub, handled, serve, n);
        let r1 = spec_pass_upto(sub, handled, serve, n - 1);
        if spec_passes(handled, serve, n - 1) {
            assert(r == r1.push(sub[n - 1]));
            if r.contains(o) {
                let m = choose|m: int| 0 <= m < r.len() && r[m] == o;
                if m < r1.len() {
                    assert(r1[m] == o);
                    assert(r1.contains(o));
                } else {
                    assert(sub[n - 1] == o);
                }
            }
            if exists|j: int| 0 <= j < n && sub[j] == o && #[trigger] spec_passes(handled, serve, j) {
                let j = choose|j: int| 0 <= j < n && sub[j] == o && #[trigger] spec_passes(handled, serve, j);
                if j < n - 1 {
                    assert(r1.contains(o));
                    let m = choose|m: int| 0 <= m < r1.len() && r1[m] == o;
                    assert(r[m] == o);
                } else {
                    assert(r[r1.len() as int] == o);
                }
            }
        } else {
            assert(r == r1);
            if exists|j: int| 0 <= j < n && sub[j] == o && #[trigger] spec_passes(handled, serve, j) {
                let j = choose|j: int| 0 <= j < n && sub[j] == o && #[trigger] spec_passes(handled, serve, j);
                assert(j != n - 1);
            }
        }
    }
}

/// One step of the walk of `frames::call_row_ops` at a call: the operations
/// `sub` of the callee go through the handler around the call.
///
/// `handled` is false if no local handler of the effect is around the call
/// (each operation goes on to the caller). Else `serve[j]` says how the
/// handler serves operation `sub[j]`. `None` if an operation goes out
/// through a capture (the walk does not know).
pub fn pass_ops(sub: &[u32], handled: bool, serve: &[u8]) -> (r: Option<Vec<u32>>)
    requires
        !handled || serve.len() == sub.len(),
    ensures
        r is None <==> spec_pass_unknown(handled, serve@),
        r matches Some(v) ==> v@ == spec_pass_upto(sub@, handled, serve@, sub@.len() as int),
{
    if handled {
        let mut j = 0;
        while j < serve.len()
            invariant
                handled,
                0 <= j <= serve.len(),
                forall|m: int| 0 <= m < j ==> #[trigger] serve@[m] == SERVED_LOCAL || serve@[m] == SERVED_CALLER,
            decreases serve.len() - j,
        {
            if serve[j] != SERVED_LOCAL && serve[j] != SERVED_CALLER {
                assert(serve@[j as int] != SERVED_LOCAL && serve@[j as int] != SERVED_CALLER);
                assert(spec_pass_unknown(handled, serve@));
                return None;
            }
            j += 1;
        }
    }
    let mut out: Vec<u32> = Vec::new();
    let mut i = 0;
    while i < sub.len()
        invariant
            0 <= i <= sub.len(),
            !handled || serve.len() == sub.len(),
            out@ == spec_pass_upto(sub@, handled, serve@, i as int),
        decreases sub.len() - i,
    {
        if !handled || serve[i] == SERVED_CALLER {
            out.push(sub[i]);
        }
        i += 1;
    }
    Some(out)
}

/// True if a clause of operation `o` runs at a call: there is no walk set
/// (`known` false), or the walk set `w` holds `o`.
pub open spec fn spec_kept(known: bool, w: Seq<u32>, o: u32) -> bool {
    !known || w.contains(o)
}

/// True if `v` holds `x`.
pub fn contains_u32(v: &[u32], x: u32) -> (r: bool)
    ensures
        r == v@.contains(x),
{
    let mut i = 0;
    while i < v.len()
        invariant
            0 <= i <= v.len(),
            forall|j: int| 0 <= j < i ==> v@[j] != x,
        decreases v.len() - i,
    {
        if v[i] == x {
            assert(v@[i as int] == x);
            return true;
        }
        i += 1;
    }
    false
}

/// The clauses that a call runs (`clause::call_op_clauses`): entry `i` is
/// true if the clause of operation `ops[i]` runs.
pub fn kept_clauses(ops: &[u32], known: bool, w: &[u32]) -> (out: Vec<bool>)
    ensures
        out.len() == ops.len(),
        forall|i: int| 0 <= i < ops.len() ==> #[trigger] out@[i] == spec_kept(known, w@, ops@[i]),
{
    let mut out: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < ops.len()
        invariant
            0 <= i <= ops.len(),
            out.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == spec_kept(known, w@, ops@[j]),
        decreases ops.len() - i,
    {
        let k = !known || contains_u32(w, ops[i]);
        out.push(k);
        i += 1;
    }
    out
}

} // verus!

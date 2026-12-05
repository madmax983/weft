//! # L5 part 2: the decision core of the facts and the models `made_site`, `per_op`
//!
//! `crates/weft-verified/src/eff_sites.rs` has the parts of the fact
//! generator that decide the destinations of a run of a function value
//! (`frames::resolve_all`, `frames::made_site_dests`) and the clauses that a
//! call runs (`frames::call_row_ops`, `clause::call_op_clauses`). The fact
//! generator calls them. `proofs/effects/src/made_site.rs` and `per_op.rs`
//! model these rules. This file links the two.
//!
//! The embedding: a row `EnvRow { adds, handler }` of a chain for effect
//! `e` is the environment `EnvE` that adds `{e}` (or nothing) with the same
//! handler (`env_e`). The chain from index `from` is `chain_m`.
//!
//! * `lemma_resolve_model`: a handler is in `resolve_chain` from `from`
//!   exactly when it is in `in_resolve_all` of the model chain.
//! * `thm_made_site_sound`: the handler that a run of a value made at a
//!   made index reaches at run time (`reach_from`, any set of live handlers)
//!   is a destination of `made_site_core`, if the old destinations hold it.
//!   So the made-site rule does not remove a destination that the old rule
//!   gives and the run reaches.
//! * `thm_made_site_inner`: a handler of the run chain inside each made
//!   environment (a handled body that started after each value was made)
//!   is not a destination, and no run reaches it.
//! * `thm_pass_step`: `pass_ops` gives the operations of the callee that
//!   the handler passes on: the step `prev ∩ passes` of `ops_at`.
//! * `thm_kept_reached`: `kept_clauses` keeps the clause of each operation
//!   that the callee performs, if the walk set holds them
//!   (`lemma_filter_keeps_reached`).
//! * `thm_recursive_kept`: if the walk set holds the operations of the body
//!   with no recursive call (`base`), the filter keeps the clause of each
//!   operation that the callee performs at any depth of the recursion
//!   (`lemma_recursive_call_sound`). This is why the walk skips a recursive
//!   call.
//!
//! Limits: the inputs of these functions come from code that is not
//! verified: the made environments (`made_envs`, `arg_made`), the old
//! destinations (`run_dests`, `henv_unknown`), the serving of an operation
//! (`clause::serving_path`) and the rest of the walk of `call_row_ops`
//! (`fn_ops_walk`: which bodies, which calls, the skip of a recursive call).
//! The models assume that the chain of a made environment is a suffix of
//! the run chain; the glue gives the index of the made environment on the
//! run chain, and the chain of capability environments is a tree.

use vstd::prelude::*;
use crate::eff_sites::*;
use crate::effects::made_site::*;
use crate::effects::per_op::*;

verus! {

// ---------------------------------------------------------------------------
// The embedding of a chain
// ---------------------------------------------------------------------------

/// The model environment of row `r` for effect `e`.
pub open spec fn env_e(r: EnvRow, e: int) -> EnvE {
    EnvE {
        adds: if r.adds { set![e] } else { Set::empty() },
        handler: match r.handler {
            Some(h) => Some(h as int),
            None => None,
        },
    }
}

/// The model chain of `c` from index `from`.
pub open spec fn chain_m(c: Seq<EnvRow>, from: int, e: int) -> Seq<EnvE> {
    Seq::new((c.len() - from) as nat, |k: int| env_e(c[from + k], e))
}

/// A handler is in `spec_resolve(c, from)` exactly when it is in
/// `in_resolve_all` of the model chain from `from`.
pub proof fn lemma_resolve_model(c: Seq<EnvRow>, from: int, e: int, h: u64)
    requires
        0 <= from <= c.len(),
    ensures
        spec_resolve(c, from).contains(h) <==> in_resolve_all(chain_m(c, from, e), e, h as int),
{
    lemma_resolve_member(c, from, h);
    let m = chain_m(c, from, e);
    if spec_in_resolve(c, from, h) {
        let k = choose|k: int|
            from <= k < c.len() && #[trigger] c[k].adds && c[k].handler == Some(h) && forall|j: int|
                from <= j < k ==> !#[trigger] spec_stops(c[j]);
        let i = k - from;
        assert(m[i] == env_e(c[k], e));
        assert(m[i].adds.contains(e));
        assert forall|j: int| 0 <= j < i implies !#[trigger] stops(m[j], e) by {
            assert(m[j] == env_e(c[from + j], e));
            assert(!spec_stops(c[from + j]));
        }
        assert(open_to(m, e, i));
    }
    if in_resolve_all(m, e, h as int) {
        let i = choose|i: int|
            0 <= i < m.len() && #[trigger] m[i].adds.contains(e) && m[i].handler == Option::Some(h as int)
                && open_to(m, e, i);
        let k = from + i;
        assert(m[i] == env_e(c[k], e));
        assert(c[k].adds);
        assert(c[k].handler == Some(h));
        assert forall|j: int| from <= j < k implies !#[trigger] spec_stops(c[j]) by {
            assert(m[j - from] == env_e(c[j], e));
            assert(!stops(m[j - from], e));
        }
        assert(spec_in_resolve(c, from, h));
    }
}

// ---------------------------------------------------------------------------
// The made-site rule
// ---------------------------------------------------------------------------

/// **L5 part 2, the made-site rule is sound.** A value made at made index
/// `made[k]` runs with the chain of that environment. The handler that a
/// perform of the run reaches (for each set of live handlers) is a
/// destination of `made_site_core`, if the old destinations hold it.
pub proof fn thm_made_site_sound(
    run: Seq<EnvRow>,
    made: Seq<usize>,
    old: Seq<u64>,
    e: int,
    live: Set<int>,
    k: int,
    h: u64,
)
    requires
        spec_made_known(run, made),
        0 <= k < made.len(),
        reach_from(chain_m(run, made[k] as int, e), e, live, 0) == Some(h as int),
        old.contains(h),
    ensures
        spec_made_dest(run, made, old, h),
{
    let m = chain_m(run, made[k] as int, e);
    assert((made[k] as int) < run.len());
    lemma_made_site_sound(m, e, live);
    lemma_resolve_model(run, made[k] as int, e, h);
    assert(spec_resolve(run, made[k] as int).contains(h));
}

/// The model chain from `0` is the part before `i` and the chain from `i`.
proof fn lemma_chain_split(c: Seq<EnvRow>, i: int, e: int)
    requires
        0 <= i <= c.len(),
    ensures
        chain_m(c, 0, e).take(i) + chain_m(c, i, e) == chain_m(c, 0, e),
{
    assert(chain_m(c, 0, e).take(i) + chain_m(c, i, e) =~= chain_m(c, 0, e));
}

/// **L5 part 2, inner handlers.** If each handler id is on the run chain one
/// time, a handler at index `i` of the run chain inside each made
/// environment is not a destination of `made_site_core`, and no run of a
/// made value reaches it (`lemma_inner_not_dest`).
pub proof fn thm_made_site_inner(
    run: Seq<EnvRow>,
    made: Seq<usize>,
    old: Seq<u64>,
    e: int,
    live: Set<int>,
    i: int,
    h: u64,
)
    requires
        spec_made_known(run, made),
        unique_handlers(chain_m(run, 0, e)),
        0 <= i < run.len(),
        forall|k: int| 0 <= k < made.len() ==> i < #[trigger] made[k],
        run[i].handler == Some(h),
    ensures
        !spec_made_dest(run, made, old, h),
        forall|k: int|
            0 <= k < made.len() ==> reach_from(chain_m(run, #[trigger] made[k] as int, e), e, live, 0) != Some(
                h as int,
            ),
{
    assert forall|k: int| 0 <= k < made.len() implies !spec_resolve(run, #[trigger] made[k] as int).contains(h)
        && reach_from(chain_m(run, made[k] as int, e), e, live, 0) != Some(h as int) by {
        let n = made[k] as int;
        assert(n < run.len());
        let pre = chain_m(run, 0, e).take(n);
        let mm = chain_m(run, n, e);
        lemma_chain_split(run, n, e);
        assert(pre[i] == env_e(run[i], e));
        assert(pre[i].handler == Some(h as int));
        lemma_inner_not_dest(pre, mm, e, i, live);
        lemma_resolve_model(run, n, e, h);
    }
    if spec_made_dest(run, made, old, h) {
        let k = choose|k: int| 0 <= k < made.len() && #[trigger] spec_resolve(run, made[k] as int).contains(h);
        assert(!spec_resolve(run, made[k] as int).contains(h));
    }
}

// ---------------------------------------------------------------------------
// The clause runs of a call, per operation
// ---------------------------------------------------------------------------

/// The operations of `v` as a set of the model.
pub open spec fn ops_set(v: Seq<u32>) -> Set<int> {
    v.map(|_j: int, x: u32| x as int).to_set()
}

/// The members of `ops_set(v)`.
pub proof fn lemma_ops_set(v: Seq<u32>)
    ensures
        forall|o: int| #[trigger] ops_set(v).contains(o) <==> exists|j: int| 0 <= j < v.len() && v[j] as int == o,
{
    let m = v.map(|_j: int, x: u32| x as int);
    m.to_set_ensures();
    assert forall|o: int| #[trigger] ops_set(v).contains(o) <==> exists|j: int| 0 <= j < v.len() && v[j] as int == o by {
        if ops_set(v).contains(o) {
            assert(m.contains(o));
            let j = choose|j: int| 0 <= j < m.len() && m[j] == o;
            assert(v[j] as int == o);
        }
        if exists|j: int| 0 <= j < v.len() && v[j] as int == o {
            let j = choose|j: int| 0 <= j < v.len() && v[j] as int == o;
            assert(m[j] == o);
            assert(m.contains(o));
        }
    }
}

/// **L5 part 2, the step of the walk.** If `serve` is the serving of each
/// operation by the handler (`passes`: the operations that it passes on),
/// `pass_ops` gives the operations of the callee that the handler passes
/// on: `ops_set(sub) ∩ passes`, the step of `ops_at`.
pub proof fn thm_pass_step(sub: Seq<u32>, handled: bool, serve: Seq<u8>, passes: Set<int>)
    requires
        !handled || serve.len() == sub.len(),
        forall|j: int| 0 <= j < sub.len() ==> (#[trigger] spec_passes(handled, serve, j) <==> passes.contains(sub[j] as int)),
    ensures
        ops_set(spec_pass_upto(sub, handled, serve, sub.len() as int)) == ops_set(sub).intersect(passes),
{
    let r = spec_pass_upto(sub, handled, serve, sub.len() as int);
    lemma_ops_set(r);
    lemma_ops_set(sub);
    assert forall|o: int| #[trigger] ops_set(r).contains(o) <==> ops_set(sub).intersect(passes).contains(o) by {
        if ops_set(r).contains(o) {
            let m = choose|m: int| 0 <= m < r.len() && r[m] as int == o;
            lemma_pass_member(sub, handled, serve, sub.len() as int, r[m]);
            assert(r.contains(r[m]));
            let j = choose|j: int| 0 <= j < sub.len() && sub[j] == r[m] && #[trigger] spec_passes(handled, serve, j);
            assert(sub[j] as int == o);
            assert(ops_set(sub).contains(o));
        }
        if ops_set(sub).intersect(passes).contains(o) {
            let j = choose|j: int| 0 <= j < sub.len() && sub[j] as int == o;
            assert(spec_passes(handled, serve, j));
            lemma_pass_member(sub, handled, serve, sub.len() as int, sub[j]);
            assert(r.contains(sub[j]));
            let m = choose|m: int| 0 <= m < r.len() && r[m] == sub[j];
            assert(r[m] as int == o);
        }
    }
    assert(ops_set(r) =~= ops_set(sub).intersect(passes));
}

/// `spec_kept` with a walk set is `kept` of the model.
proof fn lemma_kept_model(known: bool, w: Seq<u32>, o: u32)
    ensures
        kept(if known { Some(ops_set(w)) } else { None }, o as int) ==> spec_kept(known, w, o),
{
    lemma_ops_set(w);
    if known && kept(Some(ops_set(w)), o as int) {
        assert(ops_set(w).contains(o as int));
        let j = choose|j: int| 0 <= j < w.len() && w[j] as int == o as int;
        assert(w[j] == o);
        assert(w.contains(o));
    }
}

/// **L5 part 2, the filter keeps the reached clauses.** If the walk set
/// holds each operation that the callee performs to the caller
/// (`performed`), `kept_clauses` keeps the clause of each such operation.
pub proof fn thm_kept_reached(known: bool, w: Seq<u32>, performed: Set<int>, o: u32)
    requires
        performed.contains(o as int),
        known ==> performed.subset_of(ops_set(w)),
    ensures
        spec_kept(known, w, o),
{
    let wo = if known { Some(ops_set(w)) } else { None };
    lemma_filter_keeps_reached(wo, performed, o as int);
    lemma_kept_model(known, w, o);
}

/// **L5 part 2, a recursive call adds nothing.** If the walk set holds the
/// operations of the body with no recursive call (`base`), the filter
/// keeps the clause of each operation that the callee performs at depth
/// `d` of the recursion.
pub proof fn thm_recursive_kept(w: Seq<u32>, base: Set<int>, passes: Set<int>, d: nat, o: u32)
    requires
        base.subset_of(ops_set(w)),
        ops_at(base, passes, d).contains(o as int),
    ensures
        spec_kept(true, w, o),
{
    lemma_recursive_call_sound(ops_set(w), base, passes, d, o as int);
    lemma_kept_model(true, w, o);
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// The run chain has handler 1 (inner) and handler 2 (outer), and the value
/// was made in the outer environment. Handler 2 is a destination, handler 1
/// is not (it started after the value was made). With old destinations
/// that do not hold handler 2, handler 2 is not a destination.
pub proof fn ex_made_site()
    ensures
        !spec_made_dest(
            seq![EnvRow { adds: true, handler: Some(1u64) }, EnvRow { adds: true, handler: Some(2u64) }],
            seq![1usize],
            seq![1u64],
            2u64,
        ),
        spec_made_dest(
            seq![EnvRow { adds: true, handler: Some(1u64) }, EnvRow { adds: true, handler: Some(2u64) }],
            seq![1usize],
            seq![1u64, 2u64],
            2u64,
        ),
        !spec_made_dest(
            seq![EnvRow { adds: true, handler: Some(1u64) }, EnvRow { adds: true, handler: Some(2u64) }],
            seq![1usize],
            seq![1u64, 2u64],
            1u64,
        ),
{
    let run = seq![EnvRow { adds: true, handler: Some(1u64) }, EnvRow { adds: true, handler: Some(2u64) }];
    let made = seq![1usize];
    let old = seq![1u64, 2u64];
    reveal_with_fuel(spec_resolve, 3);
    assert(spec_resolve(run, 2) =~= Seq::<u64>::empty());
    assert(spec_resolve(run, 1) =~= seq![2u64]);
    assert(made[0] == 1usize);
    assert(spec_resolve(run, 1)[0] == 2u64);
    assert(spec_resolve(run, made[0] as int).contains(2u64));
    assert(old[1] == 2u64);
    assert(spec_made_dest(run, made, old, 2u64));
    assert(!spec_resolve(run, 1).contains(1u64));
    assert(!seq![1u64].contains(2u64)) by {
        assert(seq![1u64][0] == 1u64);
    }
}

/// A callee performs operations 0 and 1; the handler around the call serves
/// 0 and passes 1 on. The step gives 1. With the walk set `[1]`, the clause
/// of 1 runs and the clause of 0 does not.
pub proof fn ex_pass_kept()
    ensures
        spec_pass_upto(seq![0u32, 1u32], true, seq![SERVED_LOCAL, SERVED_CALLER], 2) == seq![1u32],
        spec_kept(true, seq![1u32], 1u32),
        !spec_kept(true, seq![1u32], 0u32),
{
    reveal_with_fuel(spec_pass_upto, 3);
    assert(spec_pass_upto(seq![0u32, 1u32], true, seq![SERVED_LOCAL, SERVED_CALLER], 2) =~= seq![1u32]);
    assert(seq![1u32][0] == 1u32);
}

} // verus!

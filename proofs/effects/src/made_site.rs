//! # The made-site rule of a closure (issue #120)
//!
//! A closure performs through the capability environment where it was made
//! (`ClosureDecl::cap_env`), not through the environment of the node that
//! runs it. The fact generator (`frames::made_site_dests`) gives the
//! destinations of an effect of such a run as each handler of the effect on
//! the chain of the made environment (`resolve_all`), and past the function.
//! It uses this rule only if the made environment is on the chain of the run
//! environment.
//!
//! This file models a chain of capability environments, from the inner one
//! to the outer one, and proves two facts:
//!
//! * `lemma_made_site_sound`: the handler that the run reaches (the first
//!   live handler of the effect on the made chain) is in `resolve_all` of
//!   the made chain. A handler of an earlier run of a handled body can be
//!   dead: then the perform goes to a handler further out, which is in
//!   `resolve_all` too. So the facts do not miss a destination.
//! * `lemma_inner_not_dest`: if the made chain is a suffix of the run chain
//!   and each handler id is on the run chain one time, then a handler of the
//!   run chain that is not on the made chain (a handled body that started
//!   after the closure was made) is not in `resolve_all` of the made chain.
//!   So the rule can remove it.

use vstd::prelude::*;

verus! {

/// One capability environment.
pub struct EnvE {
    /// The effects that the environment adds.
    pub adds: Set<int>,
    /// The handler of the handled body that opens the environment. `None`
    /// for a closure environment (a captured capability: past the function).
    pub handler: Option<int>,
}

/// True if environment `x` adds effect `e` through a captured capability.
pub open spec fn stops(x: EnvE, e: int) -> bool {
    x.adds.contains(e) && x.handler is None
}

/// True if no environment of `c` before index `i` adds `e` through a
/// captured capability.
pub open spec fn open_to(c: Seq<EnvE>, e: int, i: int) -> bool {
    forall|j: int| 0 <= j < i ==> !#[trigger] stops(c[j], e)
}

/// True if `h` is a handler of `resolve_all`: each handler of a handled body of `c` that
/// adds `e`, up to the first environment that adds `e` through a captured
/// capability.
pub open spec fn in_resolve_all(c: Seq<EnvE>, e: int, h: int) -> bool {
    exists|i: int|
        0 <= i < c.len() && #[trigger] c[i].adds.contains(e) && c[i].handler == Option::Some(h)
            && open_to(c, e, i)
}

/// The handler that a perform of `e` through chain `c` reaches at run time,
/// from index `i`: the first environment that adds `e` with a live handler.
/// A dead handler (of a handled body that ended) passes the perform on. A
/// captured capability, or the end of the chain, gives `None` (past the
/// function).
pub open spec fn reach_from(c: Seq<EnvE>, e: int, live: Set<int>, i: int) -> Option<int>
    decreases c.len() - i,
{
    if i < 0 || i >= c.len() {
        None
    } else if c[i].adds.contains(e) {
        match c[i].handler {
            None => None,
            Some(h) => if live.contains(h) { Some(h) } else { reach_from(c, e, live, i + 1) },
        }
    } else {
        reach_from(c, e, live, i + 1)
    }
}

/// A result of `reach_from(c, e, live, i)` is the handler of an environment
/// at an index `k >= i` that adds `e`, with no captured capability of `e`
/// between `i` and `k`.
proof fn lemma_reach_from_index(c: Seq<EnvE>, e: int, live: Set<int>, i: int)
    requires
        0 <= i,
        reach_from(c, e, live, i) is Some,
    ensures
        exists|k: int|
            i <= k < c.len() && #[trigger] c[k].adds.contains(e)
                && c[k].handler == reach_from(c, e, live, i)
                && (forall|j: int| i <= j < k ==> !#[trigger] stops(c[j], e)),
    decreases c.len() - i,
{
    if c[i].adds.contains(e) && c[i].handler is Some && live.contains(c[i].handler->Some_0) {
        assert(c[i].handler == reach_from(c, e, live, i));
    } else {
        assert(!stops(c[i], e));
        lemma_reach_from_index(c, e, live, i + 1);
        let k = choose|k: int|
            i + 1 <= k < c.len() && #[trigger] c[k].adds.contains(e)
                && c[k].handler == reach_from(c, e, live, i + 1)
                && (forall|j: int| i + 1 <= j < k ==> !#[trigger] stops(c[j], e));
        assert(forall|j: int| i <= j < k ==> !#[trigger] stops(c[j], e));
    }
}

/// The handler that a run of a closure with made chain `m` reaches is in
/// `resolve_all(m, e)`, for each set of live handlers.
pub proof fn lemma_made_site_sound(m: Seq<EnvE>, e: int, live: Set<int>)
    requires
        reach_from(m, e, live, 0) is Some,
    ensures
        in_resolve_all(m, e, reach_from(m, e, live, 0)->Some_0),
{
    lemma_reach_from_index(m, e, live, 0);
    let h = reach_from(m, e, live, 0)->Some_0;
    let k = choose|k: int|
        0 <= k < m.len() && #[trigger] m[k].adds.contains(e)
            && m[k].handler == reach_from(m, e, live, 0)
            && (forall|j: int| 0 <= j < k ==> !#[trigger] stops(m[j], e));
    assert(open_to(m, e, k));
    assert(in_resolve_all(m, e, h));
}

/// Each handler id is on chain `c` at most one time.
pub open spec fn unique_handlers(c: Seq<EnvE>) -> bool {
    forall|i: int, j: int|
        0 <= i < c.len() && 0 <= j < c.len() && c[i].handler is Some
            && #[trigger] c[i].handler == #[trigger] c[j].handler ==> i == j
}

/// The run chain is `pre + m`: the made chain `m` is on the chain of the
/// run environment. A handler of `pre` (a handled body that started after
/// the closure was made) is not in `resolve_all(m, e)`, so the run of the
/// closure does not reach it.
pub proof fn lemma_inner_not_dest(pre: Seq<EnvE>, m: Seq<EnvE>, e: int, i: int, live: Set<int>)
    requires
        unique_handlers(pre + m),
        0 <= i < pre.len(),
        pre[i].handler is Some,
    ensures
        !in_resolve_all(m, e, pre[i].handler->Some_0),
        reach_from(m, e, live, 0) != pre[i].handler,
{
    let r = pre + m;
    let h = pre[i].handler->Some_0;
    if in_resolve_all(m, e, h) {
        let k = choose|k: int|
            0 <= k < m.len() && #[trigger] m[k].adds.contains(e) && m[k].handler == Some(h)
                && open_to(m, e, k);
        assert(r[i] == pre[i]);
        assert(r[pre.len() + k] == m[k]);
        assert(r[i].handler == r[pre.len() + k].handler);
        assert(false);
    }
    if reach_from(m, e, live, 0) == pre[i].handler {
        lemma_made_site_sound(m, e, live);
    }
}

} // verus!

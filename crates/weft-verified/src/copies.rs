//! The copies of the facts into the flat forms of the verified checks
//! (track P, "Fact copies as built" in `docs/plan/core-ir.md` 6).
//!
//! The verified checks read the facts of the checker in flat forms:
//! [`WFacts`] (the input relations of `invalidated_at`), [`FactGraph`] (the
//! W0301 facts of a component) and [`FlowFacts`] (the facts of the flow
//! analyses). The theorems of `proofs/link` are about these forms. So a copy
//! that drops a fact, adds a fact or changes a fact would make the theorems
//! talk about other facts than the facts of the checker.
//!
//! The facts come in one row form, [`FactRows`]: each relation of
//! `weft_facts::FnFacts` is a list of rows of indices, in the same order.
//! `FnFacts::rows` (in `weft-facts`) makes it with the verified
//! `tables::fact_rows` (`spec_rows_of`), and a test compares its rows with
//! the input facts of the Datalog spec (`bridge::each_fact`).
//!
//! The functions of this module make the flat forms from the rows, and
//! their postconditions say that each row is in the flat form and that the
//! flat form has nothing else:
//!
//! - [`w_facts`] gives `spec_w_of`: each relation of the [`WFacts`] is the
//!   list of rows of the relation, and each place is the place of the rows;
//! - [`flow_facts`] gives `spec_flow_of`: each relation of the
//!   [`FlowFacts`] is the list of rows, each flag list has a flag exactly at
//!   the indices of its rows, and `call_arg` is the rows without their third
//!   value. It gives `None` only when a node of `may_abort` or `multi_at` is
//!   out of range, or a capability is the largest index;
//! - [`fact_graph`] gives `spec_graph_of`: a node of the [`FactGraph`] has a
//!   successor, a rebound variable, a used variable or a gen variable exactly
//!   when the rows have it. It gives `None` only when a row has an index out
//!   of range (`spec_graph_in`).
//!
//! `lemma_rows_error` gives the W0301 error of the spec directly on the rows
//! (`spec_rows_error`): it is the error on the copy (`glue::spec_raw_error`).
//!
//! `proofs/link` includes this file (`proofs/link/src/copies_link.rs`).

// The Verus code compares lengths in the form that the specs use.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::single_match_else
)]

use crate::flows::{group, FlowFacts, FlowPlace};
use crate::ir_refine::{FactGraph, FactNode, Refinement};
use crate::places::Step;
use crate::w0301::{WFacts, WPlace};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The row form
// ---------------------------------------------------------------------------

/// One place of the facts, in the row form.
#[derive(Debug)]
pub struct RowPlace {
    /// The root.
    pub root: usize,
    /// The place without its last step. `None` for a root place.
    pub parent: Option<usize>,
    /// All steps from the root.
    pub steps: Vec<Step>,
    /// `wildcard(P)`.
    pub wildcard: bool,
    /// `one_place(P)`.
    pub one_place: bool,
}

/// The facts of one function in the row form: each relation is a list of
/// rows of indices.
#[derive(Debug)]
pub struct FactRows {
    /// The count of nodes.
    pub nodes: usize,
    /// The count of variables.
    pub vars: usize,
    /// The count of roots.
    pub roots: usize,
    /// The count of tasks.
    pub tasks: usize,
    /// The count of capabilities that local handlers create.
    pub caps: usize,
    /// The places.
    pub places: Vec<RowPlace>,
    /// `linear(V)`, for each variable.
    pub linear: Vec<bool>,
    /// `has_on_abort(V)`, for each variable.
    pub has_on_abort: Vec<bool>,
    /// `once_var(V)`, for each variable.
    pub once: Vec<bool>,
    /// `immovable(V)`, for each variable.
    pub immovable: Vec<bool>,
    /// `cfg_edge(P, Q)`.
    pub cfg_edge: Vec<(usize, usize)>,
    /// `points_into(R, Path)`.
    pub points_into: Vec<(usize, usize)>,
    /// `mutates_at(P, M)`.
    pub mutates_at: Vec<(usize, usize)>,
    /// `performs_at(P, Cap)`.
    pub performs_at: Vec<(usize, usize)>,
    /// `performs_once_at(P, Cap)`.
    pub performs_once_at: Vec<(usize, usize)>,
    /// `footprint(Cap, M)`.
    pub footprint: Vec<(usize, usize)>,
    /// `rebound_at(V, P)`.
    pub rebound_at: Vec<(usize, usize)>,
    /// `uses(V, P)`.
    pub uses: Vec<(usize, usize)>,
    /// `moved_at(V, P)`.
    pub moved_at: Vec<(usize, usize)>,
    /// `scope_end(V, P)`.
    pub scope_end: Vec<(usize, usize)>,
    /// `overwrites(V, P)`.
    pub overwrites: Vec<(usize, usize)>,
    /// `unset_at(V, P)`.
    pub unset_at: Vec<(usize, usize)>,
    /// `empty_at(V, P)`.
    pub empty_at: Vec<(usize, usize)>,
    /// `unwound_at(V, P)`.
    pub unwound_at: Vec<(usize, usize)>,
    /// `owner(Rt, V)`.
    pub owner: Vec<(usize, usize)>,
    /// `moved_part(M, P)`.
    pub moved_part: Vec<(usize, usize)>,
    /// `rest_linear(V, P)`.
    pub rest_linear: Vec<(usize, usize)>,
    /// `renews_at(V, P)`.
    pub renews_at: Vec<(usize, usize)>,
    /// `releases_at(P, M)`.
    pub releases_at: Vec<(usize, usize)>,
    /// `spared_at(V, P)`.
    pub spared_at: Vec<(usize, usize)>,
    /// `resumes_at(P, Cap)`.
    pub resumes_at: Vec<(usize, usize)>,
    /// `spawned_at(T, P)`.
    pub spawned_at: Vec<(usize, usize)>,
    /// `captures(T, V)`.
    pub captures: Vec<(usize, usize)>,
    /// `lends_mut(P, M)`.
    pub lends_mut: Vec<(usize, usize)>,
    /// `writes_via(P, R)`.
    pub writes_via: Vec<(usize, usize)>,
    /// `call_arg(P, A, I)`.
    pub call_arg: Vec<(usize, usize, usize)>,
    /// `may_abort(P)`.
    pub may_abort: Vec<usize>,
    /// `multi_at(P)`.
    pub multi_at: Vec<usize>,
    /// `clause_multi(Cap)`.
    pub clause_multi: Vec<usize>,
    /// `body_multi(Cap)`.
    pub body_multi: Vec<usize>,
}

/// The list `s` has the index `i`.
pub open spec fn spec_item(s: Seq<usize>, i: int) -> bool {
    exists|k: int| 0 <= k < s.len() && s[k] as int == i
}

/// The rows of `s` without their third value.
pub open spec fn spec_two(s: Seq<(usize, usize, usize)>) -> Seq<(usize, usize)> {
    Seq::new(s.len(), |k: int| (s[k].0, s[k].1))
}

/// Each index of the list `s` is below `n`.
pub open spec fn spec_items_in(s: Seq<usize>, n: int) -> bool {
    forall|k: int| 0 <= k < s.len() ==> (#[trigger] s[k]) < n
}

// ---------------------------------------------------------------------------
// The copies
// ---------------------------------------------------------------------------

/// A copy of the list `r`.
pub fn copy_of<T: Copy>(r: &Vec<T>) -> (o: Vec<T>)
    ensures
        o@ == r@,
{
    let mut o: Vec<T> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            o@ =~= r@.subrange(0, i as int),
        decreases r@.len() - i,
    {
        o.push(r[i]);
        proof {
            assert(r@.subrange(0, i as int + 1) =~= r@.subrange(0, i as int).push(r@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(r@.subrange(0, r@.len() as int) =~= r@);
    }
    o
}

/// The rows of `r` without their third value.
pub fn two_of(r: &Vec<(usize, usize, usize)>) -> (o: Vec<(usize, usize)>)
    ensures
        o@ == spec_two(r@),
{
    let mut o: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            o@ =~= spec_two(r@).subrange(0, i as int),
        decreases r@.len() - i,
    {
        let e = r[i];
        o.push((e.0, e.1));
        proof {
            assert(spec_two(r@).subrange(0, i as int + 1) =~= spec_two(r@).subrange(0, i as int).push(
                (r@[i as int].0, r@[i as int].1),
            ));
        }
        i += 1;
    }
    proof {
        assert(spec_two(r@).subrange(0, r@.len() as int) =~= spec_two(r@));
    }
    o
}

/// The flags of the indices of `items`, for the indices below `n`: index
/// `i` is set if and only if `items` has `i`. `None` if an index of `items`
/// is not below `n`.
pub fn flags_of(n: usize, items: &Vec<usize>) -> (res: Option<Vec<bool>>)
    ensures
        res matches Some(m) ==> m@.len() == n && forall|i: int| #[trigger] crate::flows::spec_flag(m@, i) == spec_item(items@, i),
        res is None ==> !spec_items_in(items@, n as int),
{
    let mut m = crate::flows::falses(n);
    let mut k: usize = 0;
    while k < items.len()
        invariant
            k <= items@.len(),
            m@.len() == n,
            forall|j: int| 0 <= j < k ==> (#[trigger] items@[j]) < n,
            forall|i: int| 0 <= i < n ==> (#[trigger] m@[i] <==> exists|j: int| 0 <= j < k && (#[trigger] items@[j]) as int == i),
        decreases items@.len() - k,
    {
        let x = items[k];
        if x >= n {
            return None;
        }
        let ghost old = m@;
        m.set(x, true);
        proof {
            assert forall|i: int| 0 <= i < n implies (#[trigger] m@[i] <==> exists|j: int| 0 <= j < k + 1 && (#[trigger] items@[j]) as int == i) by {
                if i == x as int {
                    assert(items@[k as int] as int == i);
                } else {
                    assert(m@[i] == old[i]);
                    if exists|j: int| 0 <= j < k + 1 && (#[trigger] items@[j]) as int == i {
                        let j = choose|j: int| 0 <= j < k + 1 && (#[trigger] items@[j]) as int == i;
                        assert(j < k);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|i: int| #[trigger] crate::flows::spec_flag(m@, i) == spec_item(items@, i) by {
            if spec_item(items@, i) {
                let j = choose|j: int| 0 <= j < items@.len() && items@[j] as int == i;
                assert(items@[j] < n);
            }
        }
    }
    Some(m)
}

/// The least bound above `start` and above each index of `items`. It is
/// `usize::MAX` if an index is `usize::MAX`.
fn bound_items(start: usize, items: &Vec<usize>) -> (b: usize)
    ensures
        b >= start,
        forall|k: int| 0 <= k < items@.len() ==> (#[trigger] items@[k]) < b || b == usize::MAX,
{
    let mut b = start;
    let mut k: usize = 0;
    while k < items.len()
        invariant
            k <= items@.len(),
            b >= start,
            forall|j: int| 0 <= j < k ==> (#[trigger] items@[j]) < b || b == usize::MAX,
        decreases items@.len() - k,
    {
        let x = items[k];
        if x >= b {
            b = if x == usize::MAX {
                usize::MAX
            } else {
                x + 1
            };
        }
        k += 1;
    }
    b
}

/// The least bound above `start` and above each first value (or second
/// value, with `second`) of the rows of `r`. It is `usize::MAX` if such a
/// value is `usize::MAX`.
fn bound_rows(start: usize, r: &Vec<(usize, usize)>, second: bool) -> (b: usize)
    ensures
        b >= start,
{
    let mut b = start;
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            b >= start,
        decreases r@.len() - k,
    {
        let x = if second {
            r[k].1
        } else {
            r[k].0
        };
        if x >= b {
            b = if x == usize::MAX {
                usize::MAX
            } else {
                x + 1
            };
        }
        k += 1;
    }
    b
}

/// Each row of `r` has a first value below `a` and a second value below
/// `b`.
pub fn rows_in(r: &Vec<(usize, usize)>, a: usize, b: usize) -> (ok: bool)
    ensures
        ok == crate::flows::spec_pairs_in(r@, a as int, b as int),
{
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] r@[j]).0 < a && r@[j].1 < b,
        decreases r@.len() - k,
    {
        if r[k].0 >= a || r[k].1 >= b {
            return false;
        }
        k += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// The input relations of `invalidated_at`
// ---------------------------------------------------------------------------

/// The place `q` of a [`WFacts`] is the place `p` of the rows.
pub open spec fn spec_wplace_of(p: RowPlace, q: WPlace) -> bool {
    &&& q.root == p.root
    &&& q.parent == p.parent
    &&& q.steps@ == p.steps@
    &&& q.wildcard == p.wildcard
    &&& q.one_place == p.one_place
}

/// The [`WFacts`] `w` are the copy of the rows `r`: the same counts, the
/// same places and, for each relation, the same list of rows. (The count of
/// capabilities only bounds the range check of `W0301::new`; no rule reads
/// it.)
pub open spec fn spec_w_of(r: FactRows, w: WFacts) -> bool {
    &&& w.nodes == r.nodes
    &&& w.vars == r.vars
    &&& w.roots == r.roots
    &&& w.places@.len() == r.places@.len()
    &&& forall|i: int| 0 <= i < r.places@.len() ==> spec_wplace_of(#[trigger] r.places@[i], w.places@[i])
    &&& w.points_into@ == r.points_into@
    &&& w.mutates_at@ == r.mutates_at@
    &&& w.performs_at@ == r.performs_at@
    &&& w.footprint@ == r.footprint@
    &&& w.lends_mut@ == r.lends_mut@
    &&& w.writes_via@ == r.writes_via@
    &&& w.owner@ == r.owner@
    &&& w.moved_at@ == r.moved_at@
    &&& w.scope_end@ == r.scope_end@
    &&& w.unwound_at@ == r.unwound_at@
    &&& w.releases_at@ == r.releases_at@
    &&& w.moved_part@ == r.moved_part@
}

/// The places of the rows as places of a [`WFacts`].
fn w_places(r: &Vec<RowPlace>) -> (o: Vec<WPlace>)
    ensures
        o@.len() == r@.len(),
        forall|i: int| 0 <= i < r@.len() ==> spec_wplace_of(#[trigger] r@[i], o@[i]),
{
    let mut o: Vec<WPlace> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            o@.len() == i,
            forall|j: int| 0 <= j < i ==> spec_wplace_of(#[trigger] r@[j], o@[j]),
        decreases r@.len() - i,
    {
        let p = &r[i];
        o.push(
            WPlace {
                root: p.root,
                parent: p.parent,
                steps: copy_of(&p.steps),
                wildcard: p.wildcard,
                one_place: p.one_place,
            },
        );
        i += 1;
    }
    o
}

/// The input relations of `invalidated_at` of the rows `r`.
pub fn w_facts(r: &FactRows) -> (w: WFacts)
    ensures
        spec_w_of(*r, w),
{
    let caps = bound_rows(bound_rows(0, &r.performs_at, true), &r.footprint, false);
    WFacts {
        places: w_places(&r.places),
        nodes: r.nodes,
        vars: r.vars,
        roots: r.roots,
        caps,
        points_into: copy_of(&r.points_into),
        mutates_at: copy_of(&r.mutates_at),
        performs_at: copy_of(&r.performs_at),
        footprint: copy_of(&r.footprint),
        lends_mut: copy_of(&r.lends_mut),
        writes_via: copy_of(&r.writes_via),
        owner: copy_of(&r.owner),
        moved_at: copy_of(&r.moved_at),
        scope_end: copy_of(&r.scope_end),
        unwound_at: copy_of(&r.unwound_at),
        releases_at: copy_of(&r.releases_at),
        moved_part: copy_of(&r.moved_part),
    }
}

// ---------------------------------------------------------------------------
// The facts of the flow analyses
// ---------------------------------------------------------------------------

/// The node lists of the rows `r` are in range, and no capability is the
/// largest index.
pub open spec fn spec_lists_in(r: FactRows) -> bool {
    &&& spec_items_in(r.may_abort@, r.nodes as int)
    &&& spec_items_in(r.multi_at@, r.nodes as int)
    &&& spec_items_in(r.clause_multi@, usize::MAX as int)
    &&& spec_items_in(r.body_multi@, usize::MAX as int)
}

/// The [`FlowFacts`] `f` are the copy of the rows `r`: the same counts, the
/// same places and, for each relation, the same list of rows (`call_arg`
/// without its third value, which no rule reads). A flag list has a flag
/// exactly at the indices of its rows.
pub open spec fn spec_flow_of(r: FactRows, f: FlowFacts) -> bool {
    &&& f.nodes == r.nodes
    &&& f.vars == r.vars
    &&& f.tasks == r.tasks
    &&& f.cfg_edge@ == r.cfg_edge@
    &&& f.uses@ == r.uses@
    &&& f.rebound_at@ == r.rebound_at@
    &&& f.moved_at@ == r.moved_at@
    &&& f.unset_at@ == r.unset_at@
    &&& f.scope_end@ == r.scope_end@
    &&& f.overwrites@ == r.overwrites@
    &&& f.empty_at@ == r.empty_at@
    &&& f.unwound_at@ == r.unwound_at@
    &&& f.rest_linear@ == r.rest_linear@
    &&& f.renews_at@ == r.renews_at@
    &&& f.spared_at@ == r.spared_at@
    &&& f.linear@ == r.linear@
    &&& f.has_on_abort@ == r.has_on_abort@
    &&& f.once@ == r.once@
    &&& f.immovable@ == r.immovable@
    &&& f.may_abort@.len() == r.nodes
    &&& forall|i: int| #[trigger] crate::flows::spec_flag(f.may_abort@, i) == spec_item(r.may_abort@, i)
    &&& f.multi_at@.len() == r.nodes
    &&& forall|i: int| #[trigger] crate::flows::spec_flag(f.multi_at@, i) == spec_item(r.multi_at@, i)
    &&& f.performs_at@ == r.performs_at@
    &&& f.performs_once_at@ == r.performs_once_at@
    &&& f.resumes_at@ == r.resumes_at@
    &&& forall|i: int| #[trigger] crate::flows::spec_flag(f.clause_multi@, i) == spec_item(r.clause_multi@, i)
    &&& forall|i: int| #[trigger] crate::flows::spec_flag(f.body_multi@, i) == spec_item(r.body_multi@, i)
    &&& f.spawned_at@ == r.spawned_at@
    &&& f.captures@ == r.captures@
    &&& f.places@.len() == r.places@.len()
    &&& forall|i: int|
        0 <= i < r.places@.len() ==> (#[trigger] f.places@[i]).root == r.places@[i].root && f.places@[i].steps@
            == r.places@[i].steps@
    &&& f.owner@ == r.owner@
    &&& f.points_into@ == r.points_into@
    &&& f.call_arg@ == spec_two(r.call_arg@)
}

/// The places of the rows as places of a [`FlowFacts`].
fn flow_places(r: &Vec<RowPlace>) -> (o: Vec<FlowPlace>)
    ensures
        o@.len() == r@.len(),
        forall|i: int|
            0 <= i < r@.len() ==> (#[trigger] o@[i]).root == r@[i].root && o@[i].steps@ == r@[i].steps@,
{
    let mut o: Vec<FlowPlace> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            o@.len() == i,
            forall|j: int| 0 <= j < i ==> (#[trigger] o@[j]).root == r@[j].root && o@[j].steps@ == r@[j].steps@,
        decreases r@.len() - i,
    {
        let p = &r[i];
        o.push(FlowPlace { root: p.root, steps: copy_of(&p.steps) });
        i += 1;
    }
    o
}

/// The facts of the flow analyses of the rows `r`. `None` only if a node
/// of `may_abort` or `multi_at` is out of range, or a capability of
/// `clause_multi` or `body_multi` is the largest index.
pub fn flow_facts(r: &FactRows) -> (res: Option<FlowFacts>)
    ensures
        res matches Some(f) ==> spec_flow_of(*r, f),
        res is None ==> !spec_lists_in(*r),
{
    let may_abort = flags_of(r.nodes, &r.may_abort);
    let multi_at = flags_of(r.nodes, &r.multi_at);
    // The count of capabilities: above each capability that a fact names.
    let caps = bound_items(
        bound_items(
            bound_rows(bound_rows(r.caps, &r.performs_at, true), &r.resumes_at, true),
            &r.clause_multi,
        ),
        &r.body_multi,
    );
    let clause_multi = flags_of(caps, &r.clause_multi);
    let body_multi = flags_of(caps, &r.body_multi);
    match (may_abort, multi_at, clause_multi, body_multi) {
        (Some(may_abort), Some(multi_at), Some(clause_multi), Some(body_multi)) => Some(
            FlowFacts {
                nodes: r.nodes,
                vars: r.vars,
                tasks: r.tasks,
                cfg_edge: copy_of(&r.cfg_edge),
                uses: copy_of(&r.uses),
                rebound_at: copy_of(&r.rebound_at),
                moved_at: copy_of(&r.moved_at),
                unset_at: copy_of(&r.unset_at),
                scope_end: copy_of(&r.scope_end),
                overwrites: copy_of(&r.overwrites),
                empty_at: copy_of(&r.empty_at),
                unwound_at: copy_of(&r.unwound_at),
                rest_linear: copy_of(&r.rest_linear),
                renews_at: copy_of(&r.renews_at),
                spared_at: copy_of(&r.spared_at),
                linear: copy_of(&r.linear),
                has_on_abort: copy_of(&r.has_on_abort),
                once: copy_of(&r.once),
                immovable: copy_of(&r.immovable),
                may_abort,
                multi_at,
                performs_at: copy_of(&r.performs_at),
                performs_once_at: copy_of(&r.performs_once_at),
                resumes_at: copy_of(&r.resumes_at),
                clause_multi,
                body_multi,
                spawned_at: copy_of(&r.spawned_at),
                captures: copy_of(&r.captures),
                places: flow_places(&r.places),
                owner: copy_of(&r.owner),
                points_into: copy_of(&r.points_into),
                call_arg: two_of(&r.call_arg),
            },
        ),
        _ => {
            proof {
                if spec_lists_in(*r) {
                    assert(spec_items_in(r.clause_multi@, caps as int)) by {
                        assert forall|k: int| 0 <= k < r.clause_multi@.len() implies (#[trigger] r.clause_multi@[k]) < caps by {
                            assert(r.clause_multi@[k] < usize::MAX);
                        }
                    }
                    assert(spec_items_in(r.body_multi@, caps as int)) by {
                        assert forall|k: int| 0 <= k < r.body_multi@.len() implies (#[trigger] r.body_multi@[k]) < caps by {
                            assert(r.body_multi@[k] < usize::MAX);
                        }
                    }
                }
            }
            None
        },
    }
}

// ---------------------------------------------------------------------------
// The W0301 facts of a component
// ---------------------------------------------------------------------------

/// Each row of `cfg_edge`, `rebound_at`, `uses` and of the gen rows `gen`
/// has its node below the count of nodes and its variable below the count
/// of variables.
pub open spec fn spec_graph_in(r: FactRows, gen: Seq<(usize, usize)>) -> bool {
    &&& crate::flows::spec_pairs_in(r.cfg_edge@, r.nodes as int, r.nodes as int)
    &&& crate::flows::spec_pairs_in(r.rebound_at@, r.vars as int, r.nodes as int)
    &&& crate::flows::spec_pairs_in(r.uses@, r.vars as int, r.nodes as int)
    &&& crate::flows::spec_pairs_in(gen, r.vars as int, r.nodes as int)
}

/// The [`FactGraph`] `g` is the copy of the rows `r` and of the gen rows
/// `gen` (`invalidated_at(V, P)` of the checker): each row is in range, and
/// a node has a successor, a rebound variable, a used variable or a gen
/// variable exactly when the rows have it.
pub open spec fn spec_graph_of(r: FactRows, gen: Seq<(usize, usize)>, g: FactGraph) -> bool {
    &&& spec_graph_in(r, gen)
    &&& g.nodes@.len() == r.nodes
    &&& forall|n: int, x: usize|
        0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].succs@.contains(x) <==> crate::flows::spec_has(r.cfg_edge@, n, x as int))
    &&& forall|n: int, x: usize|
        0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].kill@.contains(x) <==> crate::flows::spec_has(r.rebound_at@, x as int, n))
    &&& forall|n: int, x: usize|
        0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].uses@.contains(x) <==> crate::flows::spec_has(r.uses@, x as int, n))
    &&& forall|n: int, x: usize|
        0 <= n < r.nodes ==> (#[trigger] g.nodes@[n].gen@.contains(x) <==> crate::flows::spec_has(gen, x as int, n))
}

/// A list has an index if and only if it has it as a row value.
proof fn lemma_contains(row: Seq<usize>, x: usize)
    ensures
        row.contains(x) == crate::flows::spec_row_has(row, x as int),
{
    if crate::flows::spec_row_has(row, x as int) {
        let j = choose|j: int| 0 <= j < row.len() && row[j] as int == x as int;
        assert(row[j] == x);
    }
}

/// The W0301 facts of the component of the rows `r`, with the gen rows
/// `gen`. `None` only if a row has an index out of range.
pub fn fact_graph(r: &FactRows, gen: &Vec<(usize, usize)>) -> (res: Option<FactGraph>)
    ensures
        res matches Some(g) ==> spec_graph_of(*r, gen@, g),
        res is None ==> !spec_graph_in(*r, gen@),
{
    if !rows_in(&r.cfg_edge, r.nodes, r.nodes) || !rows_in(&r.rebound_at, r.vars, r.nodes) || !rows_in(
        &r.uses,
        r.vars,
        r.nodes,
    ) || !rows_in(gen, r.vars, r.nodes) {
        return None;
    }
    let succ = group(r.nodes, r.nodes, r.cfg_edge.as_slice(), false);
    let kill = group(r.nodes, r.vars, r.rebound_at.as_slice(), true);
    let uses = group(r.nodes, r.vars, r.uses.as_slice(), true);
    let gens = group(r.nodes, r.vars, gen.as_slice(), true);
    let mut nodes: Vec<FactNode> = Vec::new();
    let mut i: usize = 0;
    while i < r.nodes
        invariant
            i <= r.nodes,
            succ@.len() == r.nodes,
            kill@.len() == r.nodes,
            uses@.len() == r.nodes,
            gens@.len() == r.nodes,
            nodes@.len() == i,
            forall|k: int|
                0 <= k < i ==> (#[trigger] nodes@[k]).succs@ == succ@[k]@ && nodes@[k].kill@ == kill@[k]@
                    && nodes@[k].uses@ == uses@[k]@ && nodes@[k].gen@ == gens@[k]@,
        decreases r.nodes - i,
    {
        nodes.push(
            FactNode {
                succs: copy_of(&succ[i]),
                kill: copy_of(&kill[i]),
                uses: copy_of(&uses[i]),
                gen: copy_of(&gens[i]),
            },
        );
        i += 1;
    }
    let g = FactGraph { nodes };
    proof {
        assert forall|n: int, x: usize| 0 <= n < r.nodes implies (#[trigger] g.nodes@[n].succs@.contains(x)
            <==> crate::flows::spec_has(r.cfg_edge@, n, x as int)) by {
            lemma_contains(succ@[n]@, x);
            assert(crate::flows::spec_row_has(succ@[n]@, x as int) <==> crate::flows::spec_has_kv(r.cfg_edge@, false, n, x as int));
        }
        assert forall|n: int, x: usize| 0 <= n < r.nodes implies (#[trigger] g.nodes@[n].kill@.contains(x)
            <==> crate::flows::spec_has(r.rebound_at@, x as int, n)) by {
            lemma_contains(kill@[n]@, x);
            assert(crate::flows::spec_row_has(kill@[n]@, x as int) <==> crate::flows::spec_has_kv(r.rebound_at@, true, n, x as int));
        }
        assert forall|n: int, x: usize| 0 <= n < r.nodes implies (#[trigger] g.nodes@[n].uses@.contains(x)
            <==> crate::flows::spec_has(r.uses@, x as int, n)) by {
            lemma_contains(uses@[n]@, x);
            assert(crate::flows::spec_row_has(uses@[n]@, x as int) <==> crate::flows::spec_has_kv(r.uses@, true, n, x as int));
        }
        assert forall|n: int, x: usize| 0 <= n < r.nodes implies (#[trigger] g.nodes@[n].gen@.contains(x)
            <==> crate::flows::spec_has(gen@, x as int, n)) by {
            lemma_contains(gens@[n]@, x);
            assert(crate::flows::spec_row_has(gens@[n]@, x as int) <==> crate::flows::spec_has_kv(gen@, true, n, x as int));
        }
    }
    Some(g)
}

// ---------------------------------------------------------------------------
// The W0301 error of the spec on the rows
// ---------------------------------------------------------------------------

/// The set `s` is closed under the rules of `invalid(V, Q)` of
/// `spec/weft.dl` on the rows `r`, with the gen flags `gen` of `v`: after a
/// node that invalidates `v`, and after a node where `v` is in `s` and that
/// does not rebind `v` (`rebound_at`), along `cfg_edge`.
pub open spec fn spec_rows_closed(r: FactRows, gen: Seq<bool>, v: usize, s: Set<int>) -> bool {
    &&& forall|p: int, q: int|
        0 <= p < gen.len() && gen[p] && #[trigger] crate::flows::spec_has(r.cfg_edge@, p, q) ==> s.contains(q)
    &&& forall|p: int, q: int|
        0 <= p < r.nodes && s.contains(p) && !crate::flows::spec_has(r.rebound_at@, v as int, p) && #[trigger] crate::flows::spec_has(
            r.cfg_edge@,
            p,
            q,
        ) ==> s.contains(q)
}

/// The rule `error(R, P)` of `spec/weft.dl` (W0301) on the rows `r`:
/// `uses(v, n)` and `invalid(v, n)`, the least relation closed under the
/// rules, with `invalidated_at` of the spec on the input relations `w`.
pub open spec fn spec_rows_error(r: FactRows, w: WFacts, v: usize, n: int) -> bool {
    &&& 0 <= n < r.nodes
    &&& crate::flows::spec_has(r.uses@, v as int, n)
    &&& forall|s: Set<int>| #[trigger]
        spec_rows_closed(r, crate::glue::spec_wgen_of(w, r.nodes as nat, v), v, s) ==> s.contains(n)
}

/// An edge of the copy is a row of `cfg_edge`.
pub proof fn lemma_graph_edges(r: FactRows, gen: Seq<(usize, usize)>, g: FactGraph)
    requires
        spec_graph_of(r, gen, g),
    ensures
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(crate::ir_refine::spec_fsucc(g), p, q) == crate::flows::spec_has(r.cfg_edge@, p, q),
{
    let succ = crate::ir_refine::spec_fsucc(g);
    assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(succ, p, q) == crate::flows::spec_has(r.cfg_edge@, p, q) by {
        if crate::dataflow::spec_edge(succ, p, q) {
            let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
            assert(succ[p] == g.nodes@[p].succs@);
            let x = g.nodes@[p].succs@[j];
            assert(g.nodes@[p].succs@.contains(x));
            assert(crate::flows::spec_has(r.cfg_edge@, p, x as int));
        }
        if crate::flows::spec_has(r.cfg_edge@, p, q) {
            let i = choose|i: int|
                0 <= i < r.cfg_edge@.len() && (#[trigger] r.cfg_edge@[i]).0 as int == p && r.cfg_edge@[i].1 as int == q;
            assert(r.cfg_edge@[i].0 < r.nodes);
            let x = r.cfg_edge@[i].1;
            assert(crate::flows::spec_has(r.cfg_edge@, p, x as int));
            assert(g.nodes@[p].succs@.contains(x));
            let j = choose|j: int| 0 <= j < g.nodes@[p].succs@.len() && g.nodes@[p].succs@[j] == x;
            assert(succ[p] == g.nodes@[p].succs@);
            assert(succ[p][j] as int == q);
        }
    }
}

/// On a copy of the rows, the W0301 error of the spec on the copy
/// (`glue::spec_raw_error`) is the error on the rows.
pub proof fn lemma_rows_error(r: FactRows, gen: Seq<(usize, usize)>, g: FactGraph, w: WFacts, v: usize, n: int)
    requires
        spec_graph_of(r, gen, g),
    ensures
        crate::glue::spec_raw_error(w, g, v, n) == spec_rows_error(r, w, v, n),
{
    lemma_graph_edges(r, gen, g);
    let succ = crate::ir_refine::spec_fsucc(g);
    let gw = crate::glue::spec_wgen_of(w, g.nodes@.len(), v);
    let kill = crate::ir_refine::spec_fkill_of(g, v);
    assert forall|p: int| 0 <= p < r.nodes implies #[trigger] kill[p] == crate::flows::spec_has(r.rebound_at@, v as int, p) by {
        assert(kill[p] == g.nodes@[p].kill@.contains(v));
    }
    assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gw, kill, s) == spec_rows_closed(r, gw, v, s) by {
        if crate::dataflow::spec_closed(succ, gw, kill, s) {
            assert forall|p: int, q: int|
                0 <= p < gw.len() && gw[p] && #[trigger] crate::flows::spec_has(r.cfg_edge@, p, q) implies s.contains(q) by {
                assert(crate::dataflow::spec_edge(succ, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < r.nodes && s.contains(p) && !crate::flows::spec_has(r.rebound_at@, v as int, p) && #[trigger] crate::flows::spec_has(
                    r.cfg_edge@,
                    p,
                    q,
                ) implies s.contains(q) by {
                assert(crate::dataflow::spec_edge(succ, p, q));
                assert(!kill[p]);
            }
        }
        if spec_rows_closed(r, gw, v, s) {
            assert forall|p: int, q: int|
                0 <= p < gw.len() && gw[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
                assert(crate::flows::spec_has(r.cfg_edge@, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
                    implies s.contains(q) by {
                assert(crate::flows::spec_has(r.cfg_edge@, p, q));
            }
        }
    }
    if 0 <= n < r.nodes {
        assert(g.nodes@[n].uses@.contains(v) == crate::flows::spec_has(r.uses@, v as int, n));
    }
    assert(gw == crate::glue::spec_wgen_of(w, r.nodes as nat, v));
    if crate::dataflow::spec_in_lfp(succ, gw, kill, n) {
        assert forall|s: Set<int>| #[trigger] spec_rows_closed(r, gw, v, s) implies s.contains(n) by {
            assert(crate::dataflow::spec_closed(succ, gw, kill, s));
        }
    }
    if forall|s: Set<int>| #[trigger] spec_rows_closed(r, gw, v, s) ==> s.contains(n) {
        assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gw, kill, s) implies s.contains(n) by {
            assert(spec_rows_closed(r, gw, v, s));
        }
    }
}


// ---------------------------------------------------------------------------
// The map of a body
// ---------------------------------------------------------------------------

/// The rows `(nodes[i], i)`: node `nodes[i]` of the facts is node `i` of
/// the mirror.
pub open spec fn spec_pos(nodes: Seq<usize>) -> Seq<(usize, usize)> {
    Seq::new(nodes.len(), |i: int| (nodes[i], i as usize))
}

/// The map `m` gives a value to an index exactly when the rows `rows` have
/// a row of the index, and each value is the value of such a row.
pub open spec fn spec_index_of(rows: Seq<(usize, usize)>, m: Seq<Option<usize>>) -> bool {
    &&& forall|k: int| 0 <= k < rows.len() ==> (#[trigger] rows[k]).0 < m.len()
    &&& forall|n: int|
        0 <= n < m.len() ==> ((#[trigger] m[n]) is Some <==> exists|i: int| crate::flows::spec_has(rows, n, i))
    &&& forall|n: int|
        0 <= n < m.len() && (#[trigger] m[n]) is Some ==> crate::flows::spec_has(rows, n, m[n]->Some_0 as int)
}

/// The map of the rows `rows` for the indices below `len`: index `n` gets
/// the value `i` of a row `(n, i)`. `None` if a row has an index that is not
/// below `len`.
pub fn index_of(len: usize, rows: &Vec<(usize, usize)>) -> (res: Option<Vec<Option<usize>>>)
    ensures
        res matches Some(m) ==> m@.len() == len && spec_index_of(rows@, m@),
        res is None ==> exists|k: int| 0 <= k < rows@.len() && (#[trigger] rows@[k]).0 >= len,
{
    let mut m: Vec<Option<usize>> = Vec::new();
    let mut k: usize = 0;
    while k < len
        invariant
            k <= len,
            m@.len() == k,
            forall|n: int| 0 <= n < k ==> (#[trigger] m@[n]) is None,
        decreases len - k,
    {
        m.push(None);
        k += 1;
    }
    let mut k: usize = 0;
    while k < rows.len()
        invariant
            k <= rows@.len(),
            m@.len() == len,
            forall|j: int| 0 <= j < k ==> (#[trigger] rows@[j]).0 < len,
            forall|n: int|
                0 <= n < len ==> ((#[trigger] m@[n]) is Some <==> exists|j: int| 0 <= j < k && (#[trigger] rows@[j]).0 as int == n),
            forall|n: int|
                0 <= n < len && (#[trigger] m@[n]) is Some ==> exists|j: int|
                    0 <= j < k && (#[trigger] rows@[j]).0 as int == n && rows@[j].1 == m@[n]->Some_0,
        decreases rows@.len() - k,
    {
        let (n, i) = rows[k];
        if n >= len {
            return None;
        }
        let ghost old = m@;
        m.set(n, Some(i));
        proof {
            assert forall|x: int| 0 <= x < len implies ((#[trigger] m@[x]) is Some <==> exists|j: int| 0 <= j < k + 1 && (#[trigger] rows@[j]).0 as int == x) by {
                if x == n as int {
                    assert(rows@[k as int].0 as int == x);
                } else {
                    assert(m@[x] == old[x]);
                    if exists|j: int| 0 <= j < k + 1 && (#[trigger] rows@[j]).0 as int == x {
                        let j = choose|j: int| 0 <= j < k + 1 && (#[trigger] rows@[j]).0 as int == x;
                        assert(j < k);
                    }
                }
            }
            assert forall|x: int| 0 <= x < len && (#[trigger] m@[x]) is Some implies exists|j: int|
                0 <= j < k + 1 && (#[trigger] rows@[j]).0 as int == x && rows@[j].1 == m@[x]->Some_0 by {
                if x == n as int {
                    assert(rows@[k as int].0 as int == x && rows@[k as int].1 == m@[x]->Some_0);
                } else {
                    assert(m@[x] == old[x]);
                    let j = choose|j: int| 0 <= j < k && (#[trigger] rows@[j]).0 as int == x && rows@[j].1 == old[x]->Some_0;
                    assert(0 <= j < k + 1 && rows@[j].0 as int == x && rows@[j].1 == m@[x]->Some_0);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|x: int| 0 <= x < len implies ((#[trigger] m@[x]) is Some <==> exists|i: int| crate::flows::spec_has(rows@, x, i)) by {
            if m@[x] is Some {
                let j = choose|j: int| 0 <= j < rows@.len() && (#[trigger] rows@[j]).0 as int == x;
                assert(crate::flows::spec_has(rows@, x, rows@[j].1 as int));
            }
            if exists|i: int| crate::flows::spec_has(rows@, x, i) {
                let i = choose|i: int| crate::flows::spec_has(rows@, x, i);
                let j = choose|j: int| 0 <= j < rows@.len() && (#[trigger] rows@[j]).0 as int == x && rows@[j].1 as int == i;
                assert(0 <= j < rows@.len() && rows@[j].0 as int == x);
            }
        }
        assert forall|x: int| 0 <= x < len && (#[trigger] m@[x]) is Some implies crate::flows::spec_has(rows@, x, m@[x]->Some_0 as int) by {
            let j = choose|j: int| 0 <= j < rows@.len() && (#[trigger] rows@[j]).0 as int == x && rows@[j].1 == m@[x]->Some_0;
            assert(rows@[j].0 as int == x && rows@[j].1 as int == m@[x]->Some_0 as int);
        }
    }
    Some(m)
}

/// The map `r` of one body is the copy of the lists of the glue: a node of
/// the facts has a mirror node exactly when it is a node of the island
/// (`nodes`, node `nodes[i]` is mirror node `i`) or a landing row
/// (`landings`); a variable has a mirror variable exactly when the variable
/// map (`vars`) has a row of it; the inert flags are those of the glue
/// (the check `ir_refine::refines` decides them).
pub open spec fn spec_map_of(
    len: nat,
    nodes: Seq<usize>,
    landings: Seq<(usize, usize)>,
    vars: Seq<(usize, usize)>,
    inert: Seq<bool>,
    r: Refinement,
) -> bool {
    &&& r.node_of@.len() == len
    &&& spec_index_of(spec_pos(nodes) + landings, r.node_of@)
    &&& spec_index_of(vars, r.var_of@)
    &&& r.inert@ == inert
}

/// The map of one body from the lists of the glue.
///
/// The lists are: `len` nodes of the facts, the island `nodes`, the landing rows `landings`, the variable map
/// `vars` (each row is a variable of the facts and its mirror variable),
/// at least `nvars` variables, and the inert flags `inert`. `None` if a row
/// has a node that is not below `len`, or a variable is the largest index.
pub fn body_map(
    len: usize,
    nvars: usize,
    nodes: &Vec<usize>,
    landings: &Vec<(usize, usize)>,
    vars: &Vec<(usize, usize)>,
    inert: Vec<bool>,
) -> (res: Option<Refinement>)
    ensures
        res matches Some(r) ==> spec_map_of(len as nat, nodes@, landings@, vars@, inert@, r),
{
    let mut rows: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            i <= nodes@.len(),
            rows@ =~= spec_pos(nodes@).subrange(0, i as int),
        decreases nodes@.len() - i,
    {
        rows.push((nodes[i], i));
        proof {
            assert(spec_pos(nodes@).subrange(0, i as int + 1) =~= spec_pos(nodes@).subrange(0, i as int).push(
                (nodes@[i as int], i),
            ));
        }
        i += 1;
    }
    let mut k: usize = 0;
    while k < landings.len()
        invariant
            k <= landings@.len(),
            rows@ =~= spec_pos(nodes@) + landings@.subrange(0, k as int),
        decreases landings@.len() - k,
    {
        rows.push(landings[k]);
        proof {
            assert(landings@.subrange(0, k as int + 1) =~= landings@.subrange(0, k as int).push(landings@[k as int]));
        }
        k += 1;
    }
    proof {
        assert(landings@.subrange(0, landings@.len() as int) =~= landings@);
    }
    let nv = bound_rows(nvars, vars, false);
    let node_of = index_of(len, &rows)?;
    let var_of = index_of(nv, vars)?;
    Some(Refinement { node_of, var_of, inert })
}

} // verus!

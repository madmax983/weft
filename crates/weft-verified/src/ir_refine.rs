//! Translation validation of the borrowing mirror (track P, "Glue validation
//! as built" in `docs/plan/core-ir.md` 6).
//!
//! The glue `weft_sema::factgen::embed` builds a mirror ([`EmbedBody`]) of
//! each body from the IR and from the facts. [`crate::ir_embed`] checks that
//! the mirror is well formed and decides W0301 on the facts of the mirror.
//! This module checks that the mirror says at least what the facts of the
//! checker say.
//!
//! The input is the W0301 part of the facts of the component, in a flat
//! form ([`FactGraph`]): for each node of the facts, its successors
//! (`cfg_edge`), and the variables that it rebinds (`rebound_at`), uses
//! (`uses`) and invalidates (`invalidated_at`, the gen sets of the checker).
//! A [`Refinement`] maps each node of the body to its node in the mirror,
//! and each variable of the facts to its variable in the mirror.
//!
//! [`refines`] gives true only when `spec_refines` holds:
//!
//! - an edge of the facts into a node of the body comes from a node of the
//!   body or from an inert node: a node outside the body whose
//!   predecessors are inert too and that invalidates no variable with a
//!   use in the body (so no such variable is invalid at an inert node);
//! - each edge of the facts between two nodes of the body is a path of the
//!   mirror: an edge out of the mirror node, then nodes that kill no
//!   mapped variable;
//! - at each node of the body, the mirror node uses and invalidates each
//!   mapped variable that the facts use and invalidate there, and it kills
//!   a mapped variable only where the facts kill each variable that maps to
//!   it;
//! - a variable of the facts with no mirror variable has no `gen` fact in
//!   the body, or no use in the body;
//! - each mirror variable is below the count of the groups of the mirror.
//!
//! `proofs/link` (`refine_link.rs`, `thm_refines_sound`) proves: if
//! `spec_refines` holds and the mirror facts have no use of an invalid
//! reference (`ir_embed::spec_accepts`), then the facts of the checker have
//! no W0301 error (`spec_f_error`, the rule `error(R, P)` of `spec/weft.dl`)
//! at a node of the body.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::ir_embed::EmbedBody;
use vstd::prelude::*;

verus! {

/// One node of the facts of a component: the W0301 relations at the node.
#[derive(Debug)]
pub struct FactNode {
    /// The successors (`cfg_edge`).
    pub succs: Vec<usize>,
    /// The variables that the node rebinds (`rebound_at`).
    pub kill: Vec<usize>,
    /// The variables that the node uses (`uses`).
    pub uses: Vec<usize>,
    /// The variables that the node invalidates (`invalidated_at`).
    pub gen: Vec<usize>,
}

/// The W0301 facts of a component: one [`FactNode`] for each node.
#[derive(Debug)]
pub struct FactGraph {
    /// The nodes.
    pub nodes: Vec<FactNode>,
}

/// The map from the facts of a component to the mirror of one body.
#[derive(Debug)]
pub struct Refinement {
    /// For each node of the facts, its mirror node, or `None` if the node is
    /// not in the body.
    pub node_of: Vec<Option<usize>>,
    /// For each variable of the facts, its mirror variable, or `None` if the
    /// mirror has no variable for it.
    pub var_of: Vec<Option<usize>>,
    /// The inert nodes: nodes outside the body that no variable can be
    /// invalid at. Each node outside the body with an edge into the body is
    /// inert. Each predecessor of an inert node is inert. (For example, a `handle landing` with no
    /// predecessor goes into the body, but no entry reaches it.) An inert
    /// node can invalidate a variable that the body does not use.
    pub inert: Vec<bool>,
}

// ---------------------------------------------------------------------------
// W0301 of the facts
// ---------------------------------------------------------------------------

/// The successors of each node of the facts.
pub open spec fn spec_fsucc(f: FactGraph) -> Seq<Seq<usize>> {
    Seq::new(f.nodes@.len(), |n: int| f.nodes@[n].succs@)
}

/// The `gen` flags of variable `v` (`invalidated_at(v, n)`).
pub open spec fn spec_fgen_of(f: FactGraph, v: usize) -> Seq<bool> {
    Seq::new(f.nodes@.len(), |n: int| f.nodes@[n].gen@.contains(v))
}

/// The `kill` flags of variable `v` (`rebound_at(v, n)`).
pub open spec fn spec_fkill_of(f: FactGraph, v: usize) -> Seq<bool> {
    Seq::new(f.nodes@.len(), |n: int| f.nodes@[n].kill@.contains(v))
}

/// The W0301 error of `spec/weft.dl` at node `n`: `error(v, n)` holds when
/// `uses(v, n)` and `invalid(v, n)`, and `invalid` is the least relation
/// with `invalid(v, q)` after a node that invalidates `v`, and after a node
/// where `v` is invalid and that does not rebind it.
pub open spec fn spec_f_error(f: FactGraph, v: usize, n: int) -> bool {
    &&& 0 <= n < f.nodes@.len()
    &&& f.nodes@[n].uses@.contains(v)
    &&& crate::dataflow::spec_in_lfp(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), n)
}

// ---------------------------------------------------------------------------
// The refinement
// ---------------------------------------------------------------------------

/// Node `n` of the facts is in the body.
pub open spec fn spec_mapped(r: Refinement, n: int) -> bool {
    0 <= n < r.node_of@.len() && r.node_of@[n].is_some()
}

/// The mirror node of node `n` of the facts.
pub open spec fn spec_at(r: Refinement, n: int) -> int {
    r.node_of@[n].unwrap() as int
}

/// The mirror variable of variable `v` of the facts.
pub open spec fn spec_var(r: Refinement, v: usize) -> Option<usize> {
    if v < r.var_of@.len() {
        r.var_of@[v as int]
    } else {
        None
    }
}

/// Mirror node `x` on a walk to the mirror node of node `q` of the facts
/// kills a mirror variable of a variable `v` of the facts only if the facts
/// kill `v` at `q` and do not use it there, or if `v` is valid at `q` in
/// the facts (not in their least fixpoint, [`spec_f_valid`]). In the first
/// case the facts say nothing of `v` at `q`, and after `q` only a `gen`
/// fact of `q` makes `v` invalid. In the second case the facts and the new
/// binding of the mirror both have `v` valid at `q`. (The mirror can bind a
/// variable at a new node right before `q`.)
pub open spec fn spec_quiet(f: FactGraph, b: EmbedBody, r: Refinement, x: int, q: int) -> bool {
    forall|v: int|
        0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() && b.nodes@[x].kill@.contains(
            r.var_of@[v].unwrap(),
        ) ==> 0 <= q < f.nodes@.len() && ((f.nodes@[q].kill@.contains(v as usize)
            && !f.nodes@[q].uses@.contains(v as usize)) || spec_f_valid(f, v as usize, q))
}

/// Variable `v` is valid at node `q` of the facts: `q` is not in the least
/// fixpoint of the `invalid` rules of `v` ([`spec_f_error`]).
pub open spec fn spec_f_valid(f: FactGraph, v: usize, q: int) -> bool {
    !crate::dataflow::spec_in_lfp(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), q)
}

/// A walk in the mirror from node `x` to the mirror node of node `q` of the
/// facts along the first successor of each node, with at most `fuel`
/// steps, through nodes that are quiet for `q` ([`spec_quiet`]).
pub open spec fn spec_walk(f: FactGraph, b: EmbedBody, r: Refinement, x: int, q: int, fuel: nat) -> bool
    decreases fuel,
{
    x == spec_at(r, q) || (fuel > 0 && 0 <= x < b.nodes@.len() && b.nodes@[x].succs@.len() > 0
        && spec_quiet(f, b, r, x, q) && spec_walk(f, b, r, b.nodes@[x].succs@[0] as int, q, (fuel - 1) as nat))
}

/// The edge from node `p` to node `q` of the facts is a path of the mirror:
/// an edge out of the mirror node of `p`, then a walk to the mirror node of
/// `q`.
pub open spec fn spec_edge_ok(f: FactGraph, b: EmbedBody, r: Refinement, p: int, q: int) -> bool {
    exists|j: int|
        0 <= j < b.nodes@[spec_at(r, p)].succs@.len() && #[trigger] spec_walk(
            f,
            b,
            r,
            b.nodes@[spec_at(r, p)].succs@[j] as int,
            q,
            b.nodes@.len() as nat,
        )
}

/// Variable `v` of the facts has a use at a node of the body.
pub open spec fn spec_used_here(f: FactGraph, r: Refinement, v: usize) -> bool {
    exists|n: int| 0 <= n < f.nodes@.len() && spec_mapped(r, n) && #[trigger] f.nodes@[n].uses@.contains(v)
}

/// The rules at node `p` of the body.
pub open spec fn spec_node_ok(f: FactGraph, b: EmbedBody, r: Refinement, p: int) -> bool {
    let m = spec_at(r, p);
    let d = f.nodes@[p];
    &&& 0 <= m < b.nodes@.len()
    &&& forall|k: int|
        0 <= k < d.succs@.len() && spec_mapped(r, #[trigger] d.succs@[k] as int) ==> spec_edge_ok(
            f,
            b,
            r,
            p,
            d.succs@[k] as int,
        )
    &&& forall|k: int|
        0 <= k < d.gen@.len() ==> match spec_var(r, #[trigger] d.gen@[k]) {
            Some(i) => b.nodes@[m].gen@.contains(i),
            None => !spec_used_here(f, r, d.gen@[k]),
        }
    &&& forall|k: int|
        0 <= k < d.uses@.len() && #[trigger] spec_var(r, d.uses@[k]).is_some()
            ==> b.nodes@[m].uses@.contains(spec_var(r, d.uses@[k]).unwrap())
    &&& forall|v: int|
        0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() && b.nodes@[m].kill@.contains(
            r.var_of@[v].unwrap(),
        ) ==> d.kill@.contains(v as usize)
}

/// The mirror `b` says at least what the facts `f` say on the nodes of the
/// body, under the map `r`.
pub open spec fn spec_refines(f: FactGraph, b: EmbedBody, r: Refinement) -> bool {
    &&& r.node_of@.len() == f.nodes@.len()
    &&& forall|v: int|
        0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() ==> r.var_of@[v].unwrap()
            < b.groups@.len()
    &&& r.inert@.len() == f.nodes@.len()
    &&& forall|p: int| 0 <= p < f.nodes@.len() ==> #[trigger] spec_outside_ok(f, r, p)
    &&& forall|p: int| 0 <= p < f.nodes@.len() && #[trigger] spec_mapped(r, p) ==> spec_node_ok(f, b, r, p)
}

/// The rules of the inert nodes at node `p` of the facts: an edge from a
/// node outside the body into the body comes from an inert node, an edge
/// into an inert node comes from an inert node, and an inert node is
/// outside the body and invalidates no variable with a use in the body.
pub open spec fn spec_outside_ok(f: FactGraph, r: Refinement, p: int) -> bool {
    let d = f.nodes@[p];
    &&& forall|k: int|
        0 <= k < d.succs@.len() && !spec_mapped(r, p) && spec_mapped(r, #[trigger] d.succs@[k] as int)
            ==> r.inert@[p]
    &&& forall|k: int|
        0 <= k < d.succs@.len() && #[trigger] d.succs@[k] < r.inert@.len() && r.inert@[d.succs@[k] as int]
            ==> r.inert@[p]
    &&& r.inert@[p] ==> !spec_mapped(r, p)
    &&& forall|k: int|
        0 <= k < d.gen@.len() && r.inert@[p] ==> !spec_used_here(f, r, #[trigger] d.gen@[k])
}

// ---------------------------------------------------------------------------
// The exec check
// ---------------------------------------------------------------------------

/// `v` is an item of `s`.
pub fn holds_item(s: &[usize], v: usize) -> (r: bool)
    ensures
        r == s@.contains(v),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> s@[j] != v,
        decreases s.len() - i,
    {
        if s[i] == v {
            return true;
        }
        i += 1;
    }
    false
}

/// `img[i]` holds for each mirror variable `i` of a variable of the facts.
pub open spec fn spec_img_ok(r: Refinement, img: Seq<bool>) -> bool {
    forall|v: int|
        0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() ==> r.var_of@[v].unwrap()
            < img.len() && img[r.var_of@[v].unwrap() as int]
}

/// `pre[i]` has each variable of the facts whose mirror variable is `i`.
pub open spec fn spec_pre_ok(r: Refinement, pre: Seq<Vec<usize>>) -> bool {
    forall|v: int|
        0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() ==> r.var_of@[v].unwrap()
            < pre.len() && pre[r.var_of@[v].unwrap() as int]@.contains(v as usize)
}

/// The image and the inverse of the map of the variables. `None` when a
/// mirror variable is not below `nv`.
fn var_maps(r: &Refinement, nv: usize) -> (res: Option<(Vec<bool>, Vec<Vec<usize>>)>)
    ensures
        res matches Some((img, pre)) ==> spec_img_ok(*r, img@) && spec_pre_ok(*r, pre@) && img@.len()
            == nv && pre@.len() == nv,
{
    let mut img: Vec<bool> = Vec::new();
    let mut pre: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < nv
        invariant
            i <= nv,
            img@.len() == i,
            pre@.len() == i,
            forall|k: int| 0 <= k < i ==> !#[trigger] img@[k],
            forall|k: int| 0 <= k < i ==> #[trigger] pre@[k]@.len() == 0,
        decreases nv - i,
    {
        img.push(false);
        pre.push(Vec::new());
        i += 1;
    }
    let mut v: usize = 0;
    while v < r.var_of.len()
        invariant
            v <= r.var_of@.len(),
            img@.len() == nv,
            pre@.len() == nv,
            forall|w: int|
                0 <= w < v && #[trigger] r.var_of@[w].is_some() ==> r.var_of@[w].unwrap() < nv
                    && img@[r.var_of@[w].unwrap() as int] && pre@[r.var_of@[w].unwrap() as int]@.contains(
                    w as usize,
                ),
        decreases r.var_of@.len() - v,
    {
        if let Some(i) = r.var_of[v] {
            if i >= nv {
                return None;
            }
            let ghost old_pre = pre@;
            img.set(i, true);
            let mut row = pre[i].clone();
            row.push(v);
            pre.set(i, row);
            proof {
                assert forall|w: int|
                    0 <= w <= v && #[trigger] r.var_of@[w].is_some() implies r.var_of@[w].unwrap() < nv
                    && img@[r.var_of@[w].unwrap() as int] && pre@[r.var_of@[w].unwrap()
                    as int]@.contains(w as usize) by {
                    if w < v {
                        let j = r.var_of@[w].unwrap() as int;
                        if j == i as int {
                            let k = choose|k: int| 0 <= k < old_pre[j]@.len() && old_pre[j]@[k] == w as usize;
                            assert(pre@[j]@[k] == w as usize);
                        } else {
                            assert(pre@[j] == old_pre[j]);
                        }
                    } else {
                        assert(pre@[i as int]@[pre@[i as int]@.len() - 1] == v);
                    }
                }
            };
        }
        v += 1;
    }
    proof {
        assert(spec_img_ok(*r, img@));
        assert(spec_pre_ok(*r, pre@));
    }
    Some((img, pre))
}

/// Variable `v` is valid at node `q` of the facts ([`spec_f_valid`]): the
/// least fixpoint of its rules (`dataflow::propagate`) does not hold `q`.
fn fact_valid_at(f: &FactGraph, v: usize, q: usize) -> (res: bool)
    ensures
        res ==> spec_f_valid(*f, v, q as int),
{
    let Some(succ) = succ_rows(f) else {
        return false;
    };
    let gen = flags_of(f, v, false);
    let kill = flags_of(f, v, true);
    let out = crate::dataflow::propagate(succ.as_slice(), gen.as_slice(), kill.as_slice());
    q < out.len() && !out[q]
}

/// Mirror node `x` is quiet for node `q` of the facts ([`spec_quiet`]):
/// for each variable that it kills, the facts kill each variable of `pre`
/// that maps to it at `q` and do not use it there, or that variable is
/// valid at `q` ([`fact_valid_at`]).
fn quiet(f: &FactGraph, b: &EmbedBody, r: &Refinement, pre: &[Vec<usize>], x: usize, q: usize) -> (res: bool)
    requires
        x < b.nodes@.len(),
        q < f.nodes@.len(),
        spec_pre_ok(*r, pre@),
    ensures
        res ==> spec_quiet(*f, *b, *r, x as int, q as int),
{
    // `r` is a part of the postcondition only.
    let _ = r;
    let k = &b.nodes[x].kill;
    let d = &f.nodes[q];
    let mut j: usize = 0;
    while j < k.len()
        invariant
            j <= k@.len(),
            k@ == b.nodes@[x as int].kill@,
            d == f.nodes@[q as int],
            forall|a: int, c: int|
                0 <= a < j && k@[a] < pre@.len() && 0 <= c < pre@[k@[a] as int]@.len() ==> (d.kill@.contains(
                    #[trigger] pre@[k@[a] as int]@[c],
                ) && !d.uses@.contains(pre@[k@[a] as int]@[c])) || spec_f_valid(*f, pre@[k@[a] as int]@[c], q as int),
        decreases k@.len() - j,
    {
        let i = k[j];
        if i < pre.len() {
            let row = &pre[i];
            let mut c: usize = 0;
            while c < row.len()
                invariant
                    c <= row@.len(),
                    row@ == pre@[i as int]@,
                    d == f.nodes@[q as int],
                    forall|c2: int|
                        0 <= c2 < c ==> (d.kill@.contains(#[trigger] row@[c2]) && !d.uses@.contains(row@[c2]))
                            || spec_f_valid(*f, row@[c2], q as int),
                decreases row@.len() - c,
            {
                if (!holds_item(&d.kill, row[c]) || holds_item(&d.uses, row[c])) && !fact_valid_at(f, row[c], q) {
                    return false;
                }
                c += 1;
            }
        }
        j += 1;
    }
    proof {
        assert forall|v: int|
            0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() && b.nodes@[x as int].kill@.contains(
                r.var_of@[v].unwrap(),
            ) implies 0 <= q < f.nodes@.len() && ((f.nodes@[q as int].kill@.contains(v as usize)
            && !f.nodes@[q as int].uses@.contains(v as usize)) || spec_f_valid(*f, v as usize, q as int)) by {
            let i = r.var_of@[v].unwrap();
            let a = choose|a: int| 0 <= a < k@.len() && k@[a] == i;
            let c = choose|c: int| 0 <= c < pre@[i as int]@.len() && pre@[i as int]@[c] == v as usize;
            assert((d.kill@.contains(pre@[k@[a] as int]@[c]) && !d.uses@.contains(pre@[k@[a] as int]@[c]))
                || spec_f_valid(*f, pre@[k@[a] as int]@[c], q as int));
        }
    }
    true
}

/// A walk from mirror node `x0` to the mirror node `t` of node `q` of the
/// facts ([`spec_walk`]).
fn walk(f: &FactGraph, b: &EmbedBody, r: &Refinement, pre: &[Vec<usize>], x0: usize, q: usize, t: usize) -> (res: bool)
    requires
        spec_pre_ok(*r, pre@),
        q < f.nodes@.len(),
        t as int == spec_at(*r, q as int),
    ensures
        res ==> spec_walk(*f, *b, *r, x0 as int, q as int, b.nodes@.len() as nat),
{
    let nn = b.nodes.len();
    let mut x = x0;
    let mut fuel = nn;
    while fuel > 0 || x == t
        invariant
            fuel <= nn,
            nn == b.nodes@.len(),
            spec_pre_ok(*r, pre@),
            q < f.nodes@.len(),
            t as int == spec_at(*r, q as int),
            spec_walk(*f, *b, *r, x as int, q as int, fuel as nat) ==> spec_walk(
                *f,
                *b,
                *r,
                x0 as int,
                q as int,
                nn as nat,
            ),
        decreases fuel,
    {
        if x == t {
            return true;
        }
        if x >= nn || b.nodes[x].succs.is_empty() || !quiet(f, b, r, pre, x, q) {
            return false;
        }
        let next = b.nodes[x].succs[0];
        proof {
            if spec_walk(*f, *b, *r, next as int, q as int, (fuel - 1) as nat) {
                assert(spec_walk(*f, *b, *r, x as int, q as int, fuel as nat));
            }
        }
        x = next;
        fuel -= 1;
    }
    false
}

/// The edge from node `p` to node `q` of the facts is a path of the mirror
/// ([`spec_edge_ok`]).
fn edge_ok(f: &FactGraph, b: &EmbedBody, r: &Refinement, pre: &[Vec<usize>], p: usize, q: usize) -> (res: bool)
    requires
        spec_pre_ok(*r, pre@),
        q < f.nodes@.len(),
        p < r.node_of@.len(),
        q < r.node_of@.len(),
        r.node_of@[p as int].is_some(),
        r.node_of@[q as int].is_some(),
        r.node_of@[p as int].unwrap() < b.nodes@.len(),
    ensures
        res ==> spec_edge_ok(*f, *b, *r, p as int, q as int),
{
    let (Some(m), Some(t)) = (r.node_of[p], r.node_of[q]) else {
        return false;
    };
    let s = &b.nodes[m].succs;
    let mut j: usize = 0;
    while j < s.len()
        invariant
            j <= s@.len(),
            s@ == b.nodes@[m as int].succs@,
            m as int == spec_at(*r, p as int),
            t as int == spec_at(*r, q as int),
            spec_pre_ok(*r, pre@),
            q < f.nodes@.len(),
        decreases s@.len() - j,
    {
        if walk(f, b, r, pre, s[j], q, t) {
            assert(spec_walk(*f, *b, *r, b.nodes@[spec_at(*r, p as int)].succs@[j as int] as int, q as int, b.nodes@.len() as nat));
            return true;
        }
        j += 1;
    }
    false
}

/// `used[v]` holds for each variable `v` of the facts with a use at a node
/// of the body. `None` when a variable is not below `nv`.
fn used_vars(f: &FactGraph, r: &Refinement, nv: usize) -> (res: Option<Vec<bool>>)
    requires
        r.node_of@.len() == f.nodes@.len(),
    ensures
        res matches Some(used) ==> used@.len() == nv && forall|v: usize|
            #[trigger] spec_used_here(*f, *r, v) ==> v < nv && used@[v as int],
{
    let mut used: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < nv
        invariant
            i <= nv,
            used@.len() == i,
        decreases nv - i,
    {
        used.push(false);
        i += 1;
    }
    let mut n: usize = 0;
    while n < f.nodes.len()
        invariant
            n <= f.nodes@.len(),
            r.node_of@.len() == f.nodes@.len(),
            used@.len() == nv,
            forall|a: int, k: int|
                0 <= a < n && spec_mapped(*r, a) && 0 <= k < f.nodes@[a].uses@.len() ==> #[trigger] f.nodes@[a].uses@[k]
                    < nv && used@[f.nodes@[a].uses@[k] as int],
        decreases f.nodes@.len() - n,
    {
        if r.node_of[n].is_some() {
            let u = &f.nodes[n].uses;
            let mut k: usize = 0;
            while k < u.len()
                invariant
                    k <= u@.len(),
                    u@ == f.nodes@[n as int].uses@,
                    n < f.nodes@.len(),
                    r.node_of@.len() == f.nodes@.len(),
                    spec_mapped(*r, n as int),
                    used@.len() == nv,
                    forall|a: int, k2: int|
                        0 <= a < n && spec_mapped(*r, a) && 0 <= k2 < f.nodes@[a].uses@.len() ==> #[trigger] f.nodes@[a].uses@[k2]
                            < nv && used@[f.nodes@[a].uses@[k2] as int],
                    forall|k2: int| 0 <= k2 < k ==> #[trigger] u@[k2] < nv && used@[u@[k2] as int],
                decreases u@.len() - k,
            {
                let v = u[k];
                if v >= nv {
                    return None;
                }
                used.set(v, true);
                k += 1;
            }
        }
        n += 1;
    }
    proof {
        assert forall|v: usize| #[trigger] spec_used_here(*f, *r, v) implies v < nv && used@[v as int] by {
            let a = choose|a: int| 0 <= a < f.nodes@.len() && spec_mapped(*r, a) && #[trigger] f.nodes@[a].uses@.contains(v);
            let k = choose|k: int| 0 <= k < f.nodes@[a].uses@.len() && f.nodes@[a].uses@[k] == v;
            assert(f.nodes@[a].uses@[k] < nv);
        }
    }
    Some(used)
}

/// The rules at node `p` of the body ([`spec_node_ok`]).
fn node_ok(
    f: &FactGraph,
    b: &EmbedBody,
    r: &Refinement,
    img: &[bool],
    pre: &[Vec<usize>],
    used: &[bool],
    p: usize,
) -> (res: bool)
    requires
        p < f.nodes@.len(),
        r.node_of@.len() == f.nodes@.len(),
        r.node_of@[p as int].is_some(),
        spec_img_ok(*r, img@),
        spec_pre_ok(*r, pre@),
        forall|v: usize| #[trigger] spec_used_here(*f, *r, v) ==> v < used@.len() && used@[v as int],
    ensures
        res ==> spec_node_ok(*f, *b, *r, p as int),
{
    // `img` is a part of the invariants only.
    let _ = img;
    let Some(m) = r.node_of[p] else {
        return false;
    };
    if m >= b.nodes.len() {
        return false;
    }
    let d = &f.nodes[p];
    let e = &b.nodes[m];
    // The edges.
    let mut k: usize = 0;
    while k < d.succs.len()
        invariant
            k <= d.succs@.len(),
            d == f.nodes@[p as int],
            m as int == spec_at(*r, p as int),
            m < b.nodes@.len(),
            p < r.node_of@.len(),
            r.node_of@[p as int].is_some(),
            r.node_of@.len() == f.nodes@.len(),
            spec_img_ok(*r, img@),
            spec_pre_ok(*r, pre@),
            forall|k2: int|
                0 <= k2 < k && spec_mapped(*r, #[trigger] d.succs@[k2] as int) ==> spec_edge_ok(
                    *f,
                    *b,
                    *r,
                    p as int,
                    d.succs@[k2] as int,
                ),
        decreases d.succs@.len() - k,
    {
        let q = d.succs[k];
        if q < r.node_of.len() && q < f.nodes.len() && r.node_of[q].is_some() && !edge_ok(f, b, r, pre, p, q) {
            return false;
        }
        k += 1;
    }
    // The `gen` facts.
    let mut k: usize = 0;
    while k < d.gen.len()
        invariant
            k <= d.gen@.len(),
            d == f.nodes@[p as int],
            e == b.nodes@[m as int],
            forall|v: usize| #[trigger] spec_used_here(*f, *r, v) ==> v < used@.len() && used@[v as int],
            forall|k2: int|
                0 <= k2 < k ==> match spec_var(*r, #[trigger] d.gen@[k2]) {
                    Some(i) => e.gen@.contains(i),
                    None => !spec_used_here(*f, *r, d.gen@[k2]),
                },
        decreases d.gen@.len() - k,
    {
        let v = d.gen[k];
        let mv = if v < r.var_of.len() {
            r.var_of[v]
        } else {
            None
        };
        match mv {
            Some(i) => {
                if !holds_item(&e.gen, i) {
                    return false;
                }
            },
            None => {
                if v < used.len() && used[v] {
                    return false;
                }
            },
        }
        k += 1;
    }
    // The uses.
    let mut k: usize = 0;
    while k < d.uses.len()
        invariant
            k <= d.uses@.len(),
            d == f.nodes@[p as int],
            e == b.nodes@[m as int],
            forall|k2: int|
                0 <= k2 < k && #[trigger] spec_var(*r, d.uses@[k2]).is_some() ==> e.uses@.contains(
                    spec_var(*r, d.uses@[k2]).unwrap(),
                ),
        decreases d.uses@.len() - k,
    {
        let v = d.uses[k];
        if v < r.var_of.len() {
            if let Some(i) = r.var_of[v] {
                if !holds_item(&e.uses, i) {
                    return false;
                }
            }
        }
        k += 1;
    }
    // The kills.
    let mut k: usize = 0;
    while k < e.kill.len()
        invariant
            k <= e.kill@.len(),
            d == f.nodes@[p as int],
            e == b.nodes@[m as int],
            forall|k2: int, a: int|
                0 <= k2 < k && e.kill@[k2] < pre@.len() && 0 <= a < pre@[e.kill@[k2] as int]@.len()
                    ==> d.kill@.contains(#[trigger] pre@[e.kill@[k2] as int]@[a]),
        decreases e.kill@.len() - k,
    {
        let i = e.kill[k];
        if i < pre.len() {
            let row = &pre[i];
            let mut a: usize = 0;
            while a < row.len()
                invariant
                    a <= row@.len(),
                    row@ == pre@[i as int]@,
                    forall|a2: int| 0 <= a2 < a ==> d.kill@.contains(#[trigger] row@[a2]),
                decreases row@.len() - a,
            {
                if !holds_item(&d.kill, row[a]) {
                    return false;
                }
                a += 1;
            }
        }
        k += 1;
    }
    proof {
        assert forall|v: int|
            0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() && e.kill@.contains(
                r.var_of@[v].unwrap(),
            ) implies d.kill@.contains(v as usize) by {
            let i = r.var_of@[v].unwrap();
            let k2 = choose|k2: int| 0 <= k2 < e.kill@.len() && e.kill@[k2] == i;
            let a = choose|a: int| 0 <= a < pre@[i as int]@.len() && pre@[i as int]@[a] == v as usize;
            assert(d.kill@.contains(pre@[e.kill@[k2] as int]@[a]));
        }
    }
    true
}

/// Decides `spec_refines`.
///
/// The mirror `b` says at least what the facts `f` say on the nodes of the
/// body, under the map `r`. The glue calls it on each mirror; a mirror that
/// fails is not a proof of its body.
pub fn refines(f: &FactGraph, b: &EmbedBody, r: &Refinement) -> (res: bool)
    ensures
        res ==> spec_refines(*f, *b, *r),
{
    let nn = f.nodes.len();
    if r.node_of.len() != nn {
        return false;
    }
    let Some((img, pre)) = var_maps(r, b.groups.len()) else {
        return false;
    };
    let Some(used) = used_vars(f, r, r.var_of.len()) else {
        return false;
    };
    if r.inert.len() != nn {
        return false;
    }
    let mut p: usize = 0;
    while p < nn
        invariant
            p <= nn,
            nn == f.nodes@.len(),
            r.node_of@.len() == nn,
            r.inert@.len() == nn,
            spec_img_ok(*r, img@),
            spec_pre_ok(*r, pre@),
            forall|v: usize| #[trigger] spec_used_here(*f, *r, v) ==> v < used@.len() && used@[v as int],
            forall|a: int| 0 <= a < p ==> #[trigger] spec_outside_ok(*f, *r, a),
            forall|a: int| 0 <= a < p && #[trigger] spec_mapped(*r, a) ==> spec_node_ok(*f, *b, *r, a),
        decreases nn - p,
    {
        let inside = r.node_of[p].is_some();
        if inside && !node_ok(f, b, r, img.as_slice(), pre.as_slice(), used.as_slice(), p) {
            return false;
        }
        let inert = r.inert[p];
        if inert {
            if inside {
                return false;
            }
            let g = &f.nodes[p].gen;
            let mut k: usize = 0;
            while k < g.len()
                invariant
                    k <= g@.len(),
                    g@ == f.nodes@[p as int].gen@,
                    forall|v: usize| #[trigger] spec_used_here(*f, *r, v) ==> v < used@.len() && used@[v as int],
                    forall|k2: int| 0 <= k2 < k ==> !spec_used_here(*f, *r, #[trigger] g@[k2]),
                decreases g@.len() - k,
            {
                if g[k] < used.len() && used[g[k]] {
                    return false;
                }
                k += 1;
            }
        }
        let s = &f.nodes[p].succs;
        let mut k: usize = 0;
        while k < s.len()
            invariant
                k <= s@.len(),
                p < nn,
                s@ == f.nodes@[p as int].succs@,
                r.node_of@.len() == nn,
                r.inert@.len() == nn,
                inside == spec_mapped(*r, p as int),
                inert == r.inert@[p as int],
                forall|k2: int|
                    0 <= k2 < k && !inside && spec_mapped(*r, #[trigger] s@[k2] as int) ==> inert,
                forall|k2: int|
                    0 <= k2 < k && #[trigger] s@[k2] < r.inert@.len() && r.inert@[s@[k2] as int] ==> inert,
            decreases s@.len() - k,
        {
            let q = s[k];
            if !inside && q < nn && r.node_of[q].is_some() && !inert {
                return false;
            }
            if q < nn && r.inert[q] && !inert {
                return false;
            }
            k += 1;
        }
        assert(spec_outside_ok(*f, *r, p as int));
        p += 1;
    }
    proof {
        assert forall|v: int|
            0 <= v < r.var_of@.len() && #[trigger] r.var_of@[v].is_some() implies r.var_of@[v].unwrap()
            < b.groups@.len() by {
            assert(r.var_of@[v].unwrap() < img@.len());
        }
    }
    true
}

// ---------------------------------------------------------------------------
// The nodes in no body
// ---------------------------------------------------------------------------

/// Node `n` of the facts is in a body of the component: `cover` has a set
/// flag for it.
pub open spec fn spec_covered(cover: Seq<bool>, n: int) -> bool {
    0 <= n < cover.len() && cover[n]
}

/// At each node in no body (a node that the glue puts in no island), the
/// facts of the checker have no W0301 error.
pub open spec fn spec_ir_rest(f: FactGraph, cover: Seq<bool>) -> bool {
    forall|v: usize, n: int| !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n)
}

/// A copy of the successors of each node, when each successor is a node.
pub fn succ_rows(f: &FactGraph) -> (res: Option<Vec<Vec<usize>>>)
    ensures
        res matches Some(s) ==> s@.len() == f.nodes@.len() && Seq::new(s@.len() as nat, |i: int| s@[i]@) == spec_fsucc(*f) && forall|
            p: int,
            j: int,
        |
            0 <= p < s@.len() && 0 <= j < s@[p]@.len() ==> (#[trigger] s@[p]@[j]) < s@.len(),
{
    let n = f.nodes.len();
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut p: usize = 0;
    while p < n
        invariant
            n == f.nodes@.len(),
            p <= n,
            out@.len() == p,
            forall|q: int| 0 <= q < p ==> #[trigger] out@[q]@ == f.nodes@[q].succs@,
            forall|q: int, j: int| 0 <= q < p && 0 <= j < out@[q]@.len() ==> (#[trigger] out@[q]@[j]) < n,
        decreases n - p,
    {
        let src = &f.nodes[p].succs;
        let mut row: Vec<usize> = Vec::new();
        let mut j: usize = 0;
        while j < src.len()
            invariant
                j <= src@.len(),
                row@ == src@.subrange(0, j as int),
                forall|k: int| 0 <= k < j ==> (#[trigger] row@[k]) < n,
            decreases src@.len() - j,
        {
            if src[j] >= n {
                return None;
            }
            row.push(src[j]);
            j += 1;
        }
        proof {
            assert(row@ =~= src@);
        };
        out.push(row);
        p += 1;
    }
    proof {
        assert(Seq::new(out@.len() as nat, |i: int| out@[i]@) =~= spec_fsucc(*f));
    };
    Some(out)
}

/// The flags of the nodes whose list `gen` (or `kill`) has `v`.
pub fn flags_of(f: &FactGraph, v: usize, kill: bool) -> (res: Vec<bool>)
    ensures
        kill ==> res@ == spec_fkill_of(*f, v),
        !kill ==> res@ == spec_fgen_of(*f, v),
{
    let n = f.nodes.len();
    let mut out: Vec<bool> = Vec::new();
    let mut p: usize = 0;
    while p < n
        invariant
            n == f.nodes@.len(),
            p <= n,
            out@.len() == p,
            forall|q: int|
                0 <= q < p ==> #[trigger] out@[q] == if kill {
                    f.nodes@[q].kill@.contains(v)
                } else {
                    f.nodes@[q].gen@.contains(v)
                },
        decreases n - p,
    {
        let x = if kill {
            holds_item(f.nodes[p].kill.as_slice(), v)
        } else {
            holds_item(f.nodes[p].gen.as_slice(), v)
        };
        out.push(x);
        p += 1;
    }
    proof {
        if kill {
            assert(out@ =~= spec_fkill_of(*f, v));
        } else {
            assert(out@ =~= spec_fgen_of(*f, v));
        }
    };
    out
}

/// The check of the nodes in no body.
///
/// The mirrors have no node for a node in no island. Such a node can still
/// run. The check computes the W0301 errors at these nodes directly on the
/// facts: for each use at such a node, the least fixpoint of `invalid`
/// with the verified `propagate`. The result is true only when no error
/// is at such a node.
pub fn ir_rest(f: &FactGraph, cover: &[bool]) -> (res: bool)
    ensures
        res ==> spec_ir_rest(*f, cover@),
{
    let n = f.nodes.len();
    let Some(succ) = succ_rows(f) else {
        return false;
    };
    let mut x: usize = 0;
    while x < n
        invariant
            n == f.nodes@.len(),
            x <= n,
            succ@.len() == n,
            Seq::new(succ@.len() as nat, |i: int| succ@[i]@) == spec_fsucc(*f),
            forall|p: int, j: int| 0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
            forall|v: usize, y: int| 0 <= y < x && !spec_covered(cover@, y) ==> !#[trigger] spec_f_error(*f, v, y),
        decreases n - x,
    {
        if x < cover.len() && cover[x] {
            x += 1;
            continue;
        }
        let uses = &f.nodes[x].uses;
        let mut k: usize = 0;
        while k < uses.len()
            invariant
                n == f.nodes@.len(),
                x < n,
                succ@.len() == n,
                uses@ == f.nodes@[x as int].uses@,
                Seq::new(succ@.len() as nat, |i: int| succ@[i]@) == spec_fsucc(*f),
                forall|p: int, j: int| 0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
                forall|kk: int|
                    0 <= kk < k ==> !crate::dataflow::spec_in_lfp(
                        spec_fsucc(*f),
                        spec_fgen_of(*f, #[trigger] uses@[kk]),
                        spec_fkill_of(*f, uses@[kk]),
                        x as int,
                    ),
            decreases uses@.len() - k,
        {
            let v = uses[k];
            let gen = flags_of(f, v, false);
            let kill = flags_of(f, v, true);
            let out = crate::dataflow::propagate(succ.as_slice(), gen.as_slice(), kill.as_slice());
            if out[x] {
                return false;
            }
            k += 1;
        }
        proof {
            assert forall|v: usize, y: int| 0 <= y <= x && !spec_covered(cover@, y) implies !#[trigger] spec_f_error(*f, v, y) by {
                if y == x as int && spec_f_error(*f, v, y) {
                    let kk = choose|kk: int| 0 <= kk < uses@.len() && uses@[kk] == v;
                    assert(!crate::dataflow::spec_in_lfp(
                        spec_fsucc(*f),
                        spec_fgen_of(*f, uses@[kk]),
                        spec_fkill_of(*f, uses@[kk]),
                        x as int,
                    ));
                }
            };
        };
        x += 1;
    }
    true
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir_embed::{EmbedGroup, EmbedInstr, EmbedNode};

    fn fact(succs: &[usize], kill: &[usize], uses: &[usize], gen: &[usize]) -> FactNode {
        FactNode {
            succs: succs.to_vec(),
            kill: kill.to_vec(),
            uses: uses.to_vec(),
            gen: gen.to_vec(),
        }
    }

    fn node(succs: &[usize], kill: &[usize], uses: &[usize], gen: &[usize]) -> EmbedNode {
        EmbedNode {
            instr: EmbedInstr::Nop,
            succs: succs.to_vec(),
            kill: kill.to_vec(),
            uses: uses.to_vec(),
            gen: gen.to_vec(),
        }
    }

    fn body(nodes: Vec<EmbedNode>) -> EmbedBody {
        EmbedBody {
            nodes,
            groups: vec![vec![EmbedGroup {
                root: 0,
                path: Vec::new(),
                wild: false,
            }]],
            params: Vec::new(),
            nl: 0,
            live: Vec::new(),
            clos: Vec::new(),
            wide: Vec::new(),
        }
    }

    /// The facts of `r = ..; call(mut); read r`: node 0 binds `r`, node 1
    /// invalidates it, node 2 uses it. Node 3 is outside the body.
    fn facts() -> FactGraph {
        FactGraph {
            nodes: vec![
                fact(&[1], &[0], &[], &[]),
                fact(&[2], &[], &[], &[0]),
                fact(&[], &[], &[0], &[]),
                fact(&[], &[], &[], &[]),
            ],
        }
    }

    fn map() -> Refinement {
        Refinement {
            node_of: vec![Some(0), Some(1), Some(2), None],
            var_of: vec![Some(0)],
            inert: vec![false; 4],
        }
    }

    #[test]
    fn a_mirror_with_the_facts_refines_them() {
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[2], &[], &[], &[0]),
            node(&[], &[], &[0], &[]),
        ]);
        assert!(refines(&facts(), &b, &map()));
    }

    #[test]
    fn a_new_node_on_an_edge_that_kills_nothing_is_a_path() {
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[3], &[], &[], &[0]),
            node(&[], &[], &[0], &[]),
            node(&[2], &[], &[], &[]),
        ]);
        assert!(refines(&facts(), &b, &map()));
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[3], &[], &[], &[0]),
            node(&[], &[], &[0], &[]),
            node(&[2], &[0], &[], &[]),
        ]);
        assert!(!refines(&facts(), &b, &map()));
    }

    /// A new node before node 2 of the facts kills the variable: the facts
    /// kill it at node 2 and do not use it there, so the walk holds. With a
    /// use at node 2, it does not.
    #[test]
    fn a_new_node_before_a_kill_with_no_use_can_kill() {
        let facts = |use_at_2: bool| FactGraph {
            nodes: vec![
                fact(&[1], &[0], &[], &[]),
                fact(&[2], &[], &[], &[0]),
                fact(&[3], &[0], if use_at_2 { &[0] } else { &[] }, &[]),
                fact(&[], &[], &[0], &[]),
            ],
        };
        let map = Refinement {
            node_of: vec![Some(0), Some(1), Some(2), Some(3)],
            var_of: vec![Some(0)],
            inert: vec![false; 4],
        };
        let mirror = || {
            body(vec![
                node(&[1], &[0], &[], &[]),
                node(&[4], &[], &[], &[0]),
                node(&[3], &[], &[], &[]),
                node(&[], &[], &[0], &[]),
                node(&[2], &[0], &[], &[]),
            ])
        };
        assert!(refines(&facts(false), &mirror(), &map));
        let mut b = mirror();
        b.nodes[2].uses.push(0);
        assert!(!refines(&facts(true), &b, &map));
    }

    #[test]
    fn a_lost_fact_does_not_refine() {
        // No invalidation at node 1.
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[2], &[], &[], &[]),
            node(&[], &[], &[0], &[]),
        ]);
        assert!(!refines(&facts(), &b, &map()));
        // No use at node 2.
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[2], &[], &[], &[0]),
            node(&[], &[], &[], &[]),
        ]);
        assert!(!refines(&facts(), &b, &map()));
        // A kill at node 1 that the facts do not have.
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[2], &[0], &[], &[0]),
            node(&[], &[], &[0], &[]),
        ]);
        assert!(!refines(&facts(), &b, &map()));
    }

    #[test]
    fn an_edge_into_the_body_needs_an_inert_node() {
        let mut f = facts();
        f.nodes[3] = fact(&[2], &[], &[], &[0]);
        let b = body(vec![
            node(&[1], &[0], &[], &[]),
            node(&[2], &[], &[], &[0]),
            node(&[], &[], &[0], &[]),
        ]);
        // Node 3 invalidates `r`, which node 2 uses: not inert.
        let mut r = map();
        r.inert[3] = true;
        assert!(!refines(&f, &b, &r));
        assert!(!refines(&f, &b, &map()));
        // With no `gen` fact, node 3 is inert.
        f.nodes[3].gen.clear();
        assert!(refines(&f, &b, &r));
    }

    #[test]
    fn a_w0301_error_at_a_node_in_no_body_fails_the_rest_check() {
        // Node 0 (in the body) invalidates variable 0. Node 1 (in no body)
        // uses it, and node 2 (in no body) rebinds it first.
        let f = FactGraph {
            nodes: vec![
                fact(&[1, 2], &[], &[], &[0]),
                fact(&[], &[], &[0], &[]),
                fact(&[3], &[0], &[], &[]),
                fact(&[], &[], &[0], &[]),
            ],
        };
        // The error at node 1 is in no body.
        assert!(!ir_rest(&f, &[true, false, false, false]));
        // With node 1 in a body, the check leaves it to the mirror. Node 3
        // has no error: node 2 rebinds the variable.
        assert!(ir_rest(&f, &[true, true, false, false]));
        // A successor out of range fails.
        let bad = FactGraph {
            nodes: vec![fact(&[5], &[], &[], &[])],
        };
        assert!(!ir_rest(&bad, &[true]));
    }
}

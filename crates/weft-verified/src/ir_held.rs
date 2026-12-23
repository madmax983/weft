//! The check of the held reference of each load of the borrowing mirror
//! (track P, "Held references as built" in `docs/plan/core-ir.md` 6).
//!
//! A load `Load { dst, src, held }` of the mirror ([`EmbedInstr::Load`])
//! copies the reference `held` into `dst`. The heap of the borrowing model
//! holds no references, so the variable `held` stands for the reference in
//! the slot that `src` points to. The glue `weft_sema::factgen::embed`
//! selects `held`. This module checks that selection on the mirror.
//!
//! The input is the mirror and the home of each variable (`homes`): the
//! root local whose storage holds the value of the variable (a version of
//! a local, of a part of it or of a heap slot below a root), or `None`.
//! The storage of a root is one cell: the value of a variable with
//! references is one reference with a set of groups (B1m).
//!
//! The root of a load is the root of each group of `src` (all of them must
//! have one root). [`held_ok`] gives true only when `spec_held_ok` holds:
//! for each load, `held` has the home of the root of the load, and on each
//! path from the entry to the load the last store into the cell of that
//! root is a binding of `held` (a must analysis, done as the least
//! fixpoint of [`crate::dataflow::propagate`] for "a different value can be
//! in the cell"). A store of a different value is:
//!
//! - a binding, or a kill of the checker (the end of a version), of another
//!   variable with that home;
//! - a change of the storage of the root: a mutable argument of a call (an
//!   explicit argument or a captured reference) with a group of that root,
//!   a `Write` through a reference with a group of that root, an `Alloc` or
//!   a `Free` of the root;
//! - the start, if `held` is not a parameter with that home (a parameter
//!   with a home is the value of the cell at the start).
//!
//! `proofs/link` (`held_link.rs`) defines runs in which a load reads the
//! cell of its root, not `held`, and proves that each such run is a run of
//! the B1 CFG of the mirror (`thm_held_slot_trace`). So the theorems of the
//! mirror hold for the runs that read the cells.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::copies::FactRows;
use crate::dataflow::propagate;
use crate::ir_embed::{EmbedBody, EmbedInstr};
use vstd::prelude::*;

verus! {

/// The home of variable `v` is the root `x`.
pub open spec fn spec_home_is(homes: Seq<Option<usize>>, v: usize, x: usize) -> bool {
    v < homes.len() && homes[v as int] == Some(x)
}

/// A group of variable `v` has the root `x`.
pub open spec fn spec_root_at(b: EmbedBody, v: usize, x: usize) -> bool {
    v < b.groups@.len() && exists|j: int|
        0 <= j < b.groups@[v as int]@.len() && #[trigger] b.groups@[v as int]@[j].root == x
}

/// Variable `v` has a group, and each of its groups has the root `x`.
pub open spec fn spec_one_root(b: EmbedBody, v: usize, x: usize) -> bool {
    &&& v < b.groups@.len()
    &&& b.groups@[v as int]@.len() > 0
    &&& forall|j: int| 0 <= j < b.groups@[v as int]@.len() ==> #[trigger] b.groups@[v as int]@[j].root == x
}

/// A mutable argument of the list has a group with the root `x`.
pub open spec fn spec_mut_root(b: EmbedBody, a: Seq<(usize, bool)>, x: usize) -> bool {
    exists|k: int| 0 <= k < a.len() && a[k].1 && #[trigger] spec_root_at(b, a[k].0, x)
}

/// Node `n` can change the storage of the root `x`: a mutable argument (an
/// explicit argument or a captured reference) with a group of that root, a
/// `Write` through a reference with a group of that root, or an `Alloc` or
/// a `Free` of the root.
pub open spec fn spec_touches(b: EmbedBody, n: int, x: usize) -> bool {
    match b.nodes@[n].instr {
        EmbedInstr::Write { src } => spec_root_at(b, src, x),
        EmbedInstr::Alloc { x: y } => y == x,
        EmbedInstr::Free { x: y } => y == x,
        _ => spec_mut_root(b, crate::ir_embed::spec_eff_args(b.nodes@[n].instr, b.clos@), x),
    }
}

/// Variable `t` is a parameter with the home `x`: at the start, the cell
/// of `x` holds its value.
pub open spec fn spec_param_home(b: EmbedBody, homes: Seq<Option<usize>>, t: usize, x: usize) -> bool {
    b.params@.contains(t) && spec_home_is(homes, t, x)
}

/// Node `n` binds, or kills as the end of a version, a variable other
/// than `held` with the home `x`. The kills of the entry node are the
/// parameters, which the start binds.
pub open spec fn spec_stores_other(b: EmbedBody, homes: Seq<Option<usize>>, n: int, x: usize, held: usize) -> bool {
    exists|w: usize|
        w != held && #[trigger] spec_home_is(homes, w, x) && (crate::ir_embed::spec_binds(b.nodes@[n].instr, w) || (n
            != 0 && b.nodes@[n].kill@.contains(w)))
}

/// The `gen` flags of the load analysis of `held` in the cell of `x`: a
/// different value can be in the cell after the node.
pub open spec fn spec_held_gen(b: EmbedBody, homes: Seq<Option<usize>>, x: usize, held: usize) -> Seq<bool> {
    Seq::new(
        b.nodes@.len(),
        |n: int|
            !crate::ir_embed::spec_binds(b.nodes@[n].instr, held) && ((n == 0 && !spec_param_home(b, homes, held, x))
                || spec_stores_other(b, homes, n, x, held) || spec_touches(b, n, x)),
    )
}

/// The `kill` flags of the load analysis of `held`: the node binds `held`.
pub open spec fn spec_held_kill(b: EmbedBody, held: usize) -> Seq<bool> {
    Seq::new(b.nodes@.len(), |n: int| crate::ir_embed::spec_binds(b.nodes@[n].instr, held))
}

/// The load at node `n` reads `held`: `src` has one root `x`, `held` has
/// the home `x`, and no path from the entry to the node has a different
/// value in the cell of `x` at the node.
pub open spec fn spec_load_held(b: EmbedBody, homes: Seq<Option<usize>>, n: int, src: usize, held: usize) -> bool {
    let x = b.groups@[src as int]@[0].root;
    &&& spec_one_root(b, src, x)
    &&& spec_home_is(homes, held, x)
    &&& !crate::dataflow::spec_in_lfp(
        crate::ir_embed::spec_succ_view(b),
        spec_held_gen(b, homes, x, held),
        spec_held_kill(b, held),
        n,
    )
    &&& n == 0 ==> spec_param_home(b, homes, held, x)
}

/// Each load of the mirror reads its held reference (`spec_load_held`).
pub open spec fn spec_held_ok(b: EmbedBody, homes: Seq<Option<usize>>) -> bool {
    forall|n: int|
        0 <= n < b.nodes@.len() ==> match #[trigger] b.nodes@[n].instr {
            EmbedInstr::Load { src, held, .. } => spec_load_held(b, homes, n, src, held),
            _ => true,
        }
}

/// `spec_root_at`: a group of `v` has the root `x`.
pub(crate) fn root_at(b: &EmbedBody, v: usize, x: usize) -> (r: bool)
    ensures
        r == spec_root_at(*b, v, x),
{
    if v >= b.groups.len() {
        return false;
    }
    let gs = &b.groups[v];
    let mut j: usize = 0;
    while j < gs.len()
        invariant
            v < b.groups@.len(),
            gs@ == b.groups@[v as int]@,
            j <= gs@.len(),
            forall|i: int| 0 <= i < j ==> #[trigger] gs@[i].root != x,
        decreases gs.len() - j,
    {
        if gs[j].root == x {
            return true;
        }
        j += 1;
    }
    false
}

/// `spec_mut_root` of the list `a`.
fn mut_root(b: &EmbedBody, a: &[(usize, bool)], x: usize) -> (r: bool)
    ensures
        r == spec_mut_root(*b, a@, x),
{
    let mut k: usize = 0;
    while k < a.len()
        invariant
            k <= a@.len(),
            forall|i: int| 0 <= i < k ==> !(a@[i].1 && #[trigger] spec_root_at(*b, a@[i].0, x)),
        decreases a.len() - k,
    {
        if a[k].1 && root_at(b, a[k].0, x) {
            return true;
        }
        k += 1;
    }
    false
}

/// `spec_touches` of node `n`.
pub(crate) fn touches(b: &EmbedBody, n: usize, x: usize) -> (r: bool)
    requires
        n < b.nodes@.len(),
    ensures
        r == spec_touches(*b, n as int, x),
{
    match &b.nodes[n].instr {
        EmbedInstr::Write { src } => root_at(b, *src, x),
        EmbedInstr::Alloc { x: y } | EmbedInstr::Free { x: y } => *y == x,
        i => {
            let a = crate::ir_embed::eff_args(i, b.clos.as_slice());
            mut_root(b, a.as_slice(), x)
        },
    }
}

/// The variable that the instruction binds, if any.
pub(crate) const fn bound_var(i: &EmbedInstr) -> (r: Option<usize>)
    ensures
        forall|v: usize| #[trigger] crate::ir_embed::spec_binds(*i, v) <==> r == Some(v),
{
    match i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::CopyClo { dst, .. }
        | EmbedInstr::JoinClo { dst, .. }
        | EmbedInstr::Load { dst, .. } => Some(*dst),
        EmbedInstr::MkClosure { clo, .. } => Some(*clo),
        _ => None,
    }
}

/// `spec_home_is`.
pub(crate) fn home_is(homes: &[Option<usize>], v: usize, x: usize) -> (r: bool)
    ensures
        r == spec_home_is(homes@, v, x),
{
    v < homes.len() && homes[v] == Some(x)
}

/// `spec_stores_other` of node `n`.
fn stores_other(b: &EmbedBody, homes: &[Option<usize>], n: usize, x: usize, held: usize) -> (r: bool)
    requires
        n < b.nodes@.len(),
    ensures
        r == spec_stores_other(*b, homes@, n as int, x, held),
{
    let node = &b.nodes[n];
    if let Some(w) = bound_var(&node.instr) {
        if w != held && home_is(homes, w, x) {
            proof {
                assert(crate::ir_embed::spec_binds(b.nodes@[n as int].instr, w) && spec_home_is(homes@, w, x));
            }
            return true;
        }
    }
    if n != 0 {
        let kill = &node.kill;
        let mut k: usize = 0;
        while k < kill.len()
            invariant
                n < b.nodes@.len(),
                n != 0,
                kill@ == b.nodes@[n as int].kill@,
                k <= kill@.len(),
                forall|i: int| 0 <= i < k ==> !(#[trigger] kill@[i] != held && spec_home_is(homes@, kill@[i], x)),
            decreases kill.len() - k,
        {
            if kill[k] != held && home_is(homes, kill[k], x) {
                proof {
                    assert(b.nodes@[n as int].kill@.contains(kill@[k as int]));
                    assert(spec_home_is(homes@, kill@[k as int], x));
                }
                return true;
            }
            k += 1;
        }
    }
    proof {
        assert forall|w: usize|
            w != held && #[trigger] spec_home_is(homes@, w, x) implies !(crate::ir_embed::spec_binds(b.nodes@[n as int].instr, w) || (
            n != 0 && b.nodes@[n as int].kill@.contains(w))) by {
            if n != 0 && b.nodes@[n as int].kill@.contains(w) {
                let i = choose|i: int| 0 <= i < b.nodes@[n as int].kill@.len() && b.nodes@[n as int].kill@[i] == w;
                assert(!(b.nodes@[n as int].kill@[i] != held && spec_home_is(homes@, b.nodes@[n as int].kill@[i], x)));
            }
        }
    }
    false
}

/// `spec_param_home`.
fn param_home(b: &EmbedBody, homes: &[Option<usize>], t: usize, x: usize) -> (r: bool)
    ensures
        r == spec_param_home(*b, homes@, t, x),
{
    crate::ir_embed::holds(b.params.as_slice(), t) && home_is(homes, t, x)
}

/// Decides `spec_one_root(b, v, x)` with `x` the root of the first group.
fn one_root(b: &EmbedBody, v: usize) -> (r: Option<usize>)
    ensures
        r is Some ==> v < b.groups@.len() && b.groups@[v as int]@.len() > 0 && r == Some(
            b.groups@[v as int]@[0].root,
        ) && spec_one_root(*b, v, r->0),
        r is None ==> forall|x: usize| !#[trigger] spec_one_root(*b, v, x),
{
    if v >= b.groups.len() {
        return None;
    }
    let gs = &b.groups[v];
    if gs.is_empty() {
        return None;
    }
    let x = gs[0].root;
    let mut j: usize = 1;
    while j < gs.len()
        invariant
            v < b.groups@.len(),
            gs@ == b.groups@[v as int]@,
            gs@.len() > 0,
            x == gs@[0].root,
            1 <= j <= gs@.len(),
            forall|i: int| 0 <= i < j ==> #[trigger] gs@[i].root == x,
        decreases gs.len() - j,
    {
        if gs[j].root != x {
            proof {
                assert forall|y: usize| !#[trigger] spec_one_root(*b, v, y) by {
                    if spec_one_root(*b, v, y) {
                        assert(gs@[0].root == y);
                        assert(gs@[j as int].root == y);
                    }
                }
            }
            return None;
        }
        j += 1;
    }
    Some(x)
}

/// Decides `spec_load_held` for the load at node `n`. `succ` is the
/// successors of the nodes, each one in range.
fn load_held(b: &EmbedBody, homes: &[Option<usize>], succ: &[Vec<usize>], n: usize, src: usize, held: usize) -> (r: bool)
    requires
        n < b.nodes@.len(),
        crate::dataflow::spec_view(succ) == crate::ir_embed::spec_succ_view(*b),
        succ@.len() == b.nodes@.len(),
        forall|k: int, j: int|
            0 <= k < succ@.len() && 0 <= j < succ@[k]@.len() ==> #[trigger] succ@[k]@[j] < succ@.len(),
    ensures
        r ==> spec_load_held(*b, homes@, n as int, src, held),
{
    let Some(x) = one_root(b, src) else {
        return false;
    };
    if !home_is(homes, held, x) {
        return false;
    }
    let ph = param_home(b, homes, held, x);
    if n == 0 && !ph {
        return false;
    }
    let nn = b.nodes.len();
    let mut gen: Vec<bool> = Vec::new();
    let mut kill: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < nn
        invariant
            nn == b.nodes@.len(),
            k <= nn,
            gen@.len() == k,
            kill@.len() == k,
            ph == spec_param_home(*b, homes@, held, x),
            forall|m: int| 0 <= m < k ==> #[trigger] gen@[m] == spec_held_gen(*b, homes@, x, held)[m],
            forall|m: int| 0 <= m < k ==> #[trigger] kill@[m] == spec_held_kill(*b, held)[m],
        decreases nn - k,
    {
        let binds = crate::ir_embed::binds_var(&b.nodes[k].instr, held);
        let g = !binds && ((k == 0 && !ph) || stores_other(b, homes, k, x, held) || touches(b, k, x));
        gen.push(g);
        kill.push(binds);
        k += 1;
    }
    proof {
        assert(gen@ =~= spec_held_gen(*b, homes@, x, held));
        assert(kill@ =~= spec_held_kill(*b, held));
    }
    let out = propagate(succ, gen.as_slice(), kill.as_slice());
    !out[n]
}

/// Node `n` is a load with the held reference `v` and the source `src`.
pub open spec fn spec_load_of(b: EmbedBody, n: int, v: usize, src: usize) -> bool {
    0 <= n < b.nodes@.len() && match b.nodes@[n].instr {
        EmbedInstr::Load { src: s, held, .. } => held == v && s == src,
        _ => false,
    }
}

/// The home of a new parameter `v` of the glue (`More::Load`): `v` is a
/// parameter, a load has the held reference `v`, and each such load has a
/// source whose groups all have the root `x`. The parameter stands for the
/// value in the cell of `x` at the start.
pub open spec fn spec_fresh_root(b: EmbedBody, v: usize, x: usize) -> bool {
    &&& b.params@.contains(v)
    &&& exists|n: int, src: usize| #[trigger] spec_load_of(b, n, v, src)
    &&& forall|n: int, src: usize| #[trigger] spec_load_of(b, n, v, src) ==> spec_one_root(b, src, x)
}

/// A pair of the glue names mirror variable `v`.
pub open spec fn spec_named(pairs: Seq<(usize, Option<usize>)>, v: usize) -> bool {
    exists|i: int| 0 <= i < pairs.len() && #[trigger] pairs[i].0 == v
}

/// The pairs agree: each names a mirror variable of `b`, and two pairs of
/// one mirror variable have the same home.
pub open spec fn spec_pairs_agree(b: EmbedBody, pairs: Seq<(usize, Option<usize>)>) -> bool {
    &&& forall|i: int| 0 <= i < pairs.len() ==> #[trigger] pairs[i].0 < b.groups@.len()
    &&& forall|i: int, j: int|
        0 <= i < pairs.len() && 0 <= j < pairs.len() && #[trigger] pairs[i].0 == #[trigger] pairs[j].0
            ==> pairs[i].1 == pairs[j].1
}

/// **The homes of the mirror variables.** `pairs` has one pair for each
/// variable of the facts with a mirror variable: the mirror variable and
/// the home of the variable of the facts (the glue `homes_of`). `homes`
/// has one entry for each mirror variable. A mirror variable that a pair
/// names has the home of that pair (all its pairs agree). Each other
/// mirror variable has the root of [`spec_fresh_root`], or no home.
pub open spec fn spec_homes_of(b: EmbedBody, pairs: Seq<(usize, Option<usize>)>, homes: Seq<Option<usize>>) -> bool {
    &&& homes.len() == b.groups@.len()
    &&& forall|i: int| 0 <= i < pairs.len() ==> #[trigger] pairs[i].0 < homes.len() && homes[pairs[i].0 as int] == pairs[i].1
    &&& forall|v: usize|
        v < homes.len() && !#[trigger] spec_named(pairs, v) ==> (homes[v as int] is Some ==> spec_fresh_root(
            b,
            v,
            homes[v as int]->0,
        )) && (forall|x: usize| #[trigger] spec_fresh_root(b, v, x) ==> homes[v as int] == Some(x))
}

/// Each load before node `k` with the held reference `v` has a source
/// whose groups all have the root `x`.
pub open spec fn spec_all_one_root(b: EmbedBody, k: int, v: usize, x: usize) -> bool {
    forall|n: int, src: usize| n < k && #[trigger] spec_load_of(b, n, v, src) ==> spec_one_root(b, src, x)
}

/// A load before node `k` has the held reference `v`.
pub open spec fn spec_some_load(b: EmbedBody, k: int, v: usize) -> bool {
    exists|n: int, src: usize| n < k && #[trigger] spec_load_of(b, n, v, src)
}

/// The state of a mirror variable in the walk of the loads of
/// [`mirror_homes`]: `None` (no load of it yet), `Some(Some(x))` (each load
/// of it so far has a source with the one root `x`), `Some(None)` (no root
/// fits each load).
pub open spec fn spec_fresh_prefix(b: EmbedBody, k: int, v: usize, st: Option<Option<usize>>) -> bool {
    &&& st is None <==> !spec_some_load(b, k, v)
    &&& st matches Some(Some(x)) ==> spec_all_one_root(b, k, v, x)
    &&& st matches Some(None) ==> forall|x: usize| !#[trigger] spec_all_one_root(b, k, v, x)
}

/// The one root of `src` is unique.
proof fn lemma_one_root_unique(b: EmbedBody, src: usize, x: usize, y: usize)
    requires
        spec_one_root(b, src, x),
        spec_one_root(b, src, y),
    ensures
        x == y,
{
    assert(b.groups@[src as int]@[0].root == x);
}

/// The walk of the loads keeps [`spec_fresh_prefix`] over node `n`, a load
/// of `held` from `src` (`o` is the one root of `src`).
proof fn lemma_fresh_step(
    b: EmbedBody,
    n: int,
    held: usize,
    src: usize,
    o: Option<usize>,
    old: Option<Option<usize>>,
    next: Option<Option<usize>>,
)
    requires
        spec_load_of(b, n, held, src),
        o is Some ==> spec_one_root(b, src, o->0),
        o is None ==> forall|x: usize| !#[trigger] spec_one_root(b, src, x),
        spec_fresh_prefix(b, n, held, old),
        next == match old {
            None => Some(o),
            Some(None) => Some(None),
            Some(Some(x)) => match o {
                Some(y) => if y == x { Some(Some(x)) } else { Some(None) },
                None => Some(None),
            },
        },
    ensures
        spec_fresh_prefix(b, n + 1, held, next),
{
    assert(spec_some_load(b, n + 1, held));
    assert forall|x: usize| #[trigger] spec_all_one_root(b, n + 1, held, x) <==> spec_all_one_root(b, n, held, x) && spec_one_root(b, src, x) by {
        if spec_all_one_root(b, n, held, x) && spec_one_root(b, src, x) {
            assert forall|n2: int, s2: usize| n2 < n + 1 && #[trigger] spec_load_of(b, n2, held, s2) implies spec_one_root(b, s2, x) by {
                if n2 == n {
                    assert(s2 == src);
                }
            }
        }
        if spec_all_one_root(b, n + 1, held, x) {
            assert(spec_one_root(b, src, x));
            assert forall|n2: int, s2: usize| n2 < n && #[trigger] spec_load_of(b, n2, held, s2) implies spec_one_root(b, s2, x) by {}
        }
    }
    match old {
        None => {
            assert forall|x: usize| spec_all_one_root(b, n, held, x) by {
                assert forall|n2: int, s2: usize| n2 < n && #[trigger] spec_load_of(b, n2, held, s2) implies spec_one_root(b, s2, x) by {
                    assert(spec_some_load(b, n, held));
                }
            }
        },
        Some(Some(x)) => {
            if let Some(y) = o {
                if y != x {
                    assert forall|z: usize| !#[trigger] spec_all_one_root(b, n + 1, held, z) by {
                        if spec_all_one_root(b, n + 1, held, z) {
                            lemma_one_root_unique(b, src, y, z);
                            let (n0, s0) = choose|n0: int, s0: usize| n0 < n && #[trigger] spec_load_of(b, n0, held, s0);
                            assert(spec_one_root(b, s0, x));
                            assert(spec_one_root(b, s0, z));
                            lemma_one_root_unique(b, s0, x, z);
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

/// A node that is not a load of `v` keeps [`spec_fresh_prefix`] of `v`.
proof fn lemma_fresh_skip(b: EmbedBody, n: int, v: usize, st: Option<Option<usize>>)
    requires
        forall|src: usize| !#[trigger] spec_load_of(b, n, v, src),
        spec_fresh_prefix(b, n, v, st),
    ensures
        spec_fresh_prefix(b, n + 1, v, st),
{
    assert forall|n2: int, s2: usize| n2 < n + 1 && #[trigger] spec_load_of(b, n2, v, s2) implies n2 < n by {
        if n2 == n {
            assert(!spec_load_of(b, n, v, s2));
        }
    }
    assert(spec_some_load(b, n + 1, v) == spec_some_load(b, n, v));
    assert forall|x: usize| #[trigger] spec_all_one_root(b, n + 1, v, x) == spec_all_one_root(b, n, v, x) by {}
}

/// **Decides the homes of the mirror variables** (`spec_homes_of`), from
/// the pairs of the glue.
///
/// Gives `None` exactly when the pairs do not agree (`spec_pairs_agree`):
/// a mirror variable then stands for variables of the facts with other
/// homes, and no home of it is right for each binding.
pub fn mirror_homes(b: &EmbedBody, pairs: &[(usize, Option<usize>)]) -> (r: Option<Vec<Option<usize>>>)
    ensures
        r is Some ==> spec_homes_of(*b, pairs@, r->0@),
        r is None <==> !spec_pairs_agree(*b, pairs@),
{
    let g = b.groups.len();
    let mut seen: Vec<Option<Option<usize>>> = Vec::new();
    let mut k: usize = 0;
    while k < g
        invariant
            k <= g,
            seen@.len() == k,
            forall|v: int| 0 <= v < k ==> #[trigger] seen@[v] is None,
        decreases g - k,
    {
        seen.push(None);
        k += 1;
    }
    // The pairs.
    let mut i: usize = 0;
    while i < pairs.len()
        invariant
            g == b.groups@.len(),
            i <= pairs@.len(),
            seen@.len() == g,
            forall|j: int| 0 <= j < i ==> #[trigger] pairs@[j].0 < g && seen@[pairs@[j].0 as int] == Some(pairs@[j].1),
            forall|v: int| 0 <= v < g && #[trigger] seen@[v] is Some ==> exists|j: int| 0 <= j < i && #[trigger] pairs@[j].0 == v,
            forall|j: int, l: int|
                0 <= j < i && 0 <= l < i && #[trigger] pairs@[j].0 == #[trigger] pairs@[l].0 ==> pairs@[j].1 == pairs@[l].1,
        decreases pairs.len() - i,
    {
        let (v, h) = pairs[i];
        if v >= g {
            return None;
        }
        if let Some(old) = seen[v] {
            if old != h {
                proof {
                    let j = choose|j: int| 0 <= j < i && #[trigger] pairs@[j].0 == v;
                    assert(pairs@[j].0 == pairs@[i as int].0);
                }
                return None;
            }
        } else {
            proof {
                assert forall|j: int| 0 <= j < i implies #[trigger] pairs@[j].0 != v by {
                    if pairs@[j].0 == v {
                        assert(seen@[v as int] is Some);
                    }
                }
            }
            seen.set(v, Some(h));
        }
        proof {
            assert forall|v2: int| 0 <= v2 < g && #[trigger] seen@[v2] is Some implies exists|j: int|
                0 <= j < i + 1 && #[trigger] pairs@[j].0 == v2 by {
                if v2 == v {
                    assert(pairs@[i as int].0 == v2);
                } else {
                    let j = choose|j: int| 0 <= j < i && #[trigger] pairs@[j].0 == v2;
                    assert(pairs@[j].0 == v2);
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] pairs@[j].0 < g && seen@[pairs@[j].0 as int] == Some(pairs@[j].1) by {
                if j < i && pairs@[j].0 == v {
                    assert(pairs@[j].1 == h);
                }
            }
        }
        i += 1;
    }
    // The loads.
    let nn = b.nodes.len();
    let mut st: Vec<Option<Option<usize>>> = Vec::new();
    let mut k: usize = 0;
    while k < g
        invariant
            k <= g,
            st@.len() == k,
            forall|v: int| 0 <= v < k ==> #[trigger] st@[v] is None,
        decreases g - k,
    {
        st.push(None);
        k += 1;
    }
    let mut n: usize = 0;
    while n < nn
        invariant
            g == b.groups@.len(),
            nn == b.nodes@.len(),
            n <= nn,
            st@.len() == g,
            forall|v: usize| v < g ==> spec_fresh_prefix(*b, n as int, v, #[trigger] st@[v as int]),
        decreases nn - n,
    {
        let ghost before = st@;
        let ghost mut stepped: Option<usize> = None;
        if let EmbedInstr::Load { src, held, .. } = b.nodes[n].instr {
            if held < g {
                let o = one_root(b, src);
                let old = st[held];
                let next = match old {
                    None => Some(o),
                    Some(None) => Some(None),
                    Some(Some(x)) => match o {
                        Some(y) => if y == x { Some(Some(x)) } else { Some(None) },
                        None => Some(None),
                    },
                };
                proof {
                    lemma_fresh_step(*b, n as int, held, src, o, old, next);
                    stepped = Some(held);
                }
                st.set(held, next);
            }
        }
        proof {
            assert forall|v: usize| v < g implies spec_fresh_prefix(*b, n as int + 1, v, #[trigger] st@[v as int]) by {
                if stepped != Some(v) {
                    assert(st@[v as int] == before[v as int]);
                    assert forall|src: usize| !#[trigger] spec_load_of(*b, n as int, v, src) by {
                        if spec_load_of(*b, n as int, v, src) {
                            assert(v < g);
                        }
                    }
                    lemma_fresh_skip(*b, n as int, v, st@[v as int]);
                }
            }
        }
        n += 1;
    }
    // The result.
    let mut out: Vec<Option<usize>> = Vec::new();
    let mut v: usize = 0;
    while v < g
        invariant
            g == b.groups@.len(),
            nn == b.nodes@.len(),
            v <= g,
            out@.len() == v,
            seen@.len() == g,
            st@.len() == g,
            forall|j: int| 0 <= j < pairs@.len() ==> #[trigger] pairs@[j].0 < g && seen@[pairs@[j].0 as int] == Some(pairs@[j].1),
            forall|w: int| 0 <= w < g && #[trigger] seen@[w] is Some ==> exists|j: int| 0 <= j < pairs@.len() && #[trigger] pairs@[j].0 == w,
            forall|w: usize| w < g ==> spec_fresh_prefix(*b, nn as int, w, #[trigger] st@[w as int]),
            forall|w: int| 0 <= w < v && #[trigger] seen@[w] is Some ==> out@[w] == seen@[w]->0,
            forall|w: usize| w < v && !#[trigger] spec_named(pairs@, w) ==> (out@[w as int] is Some ==> spec_fresh_root(
                *b,
                w,
                out@[w as int]->0,
            )) && (forall|x: usize| #[trigger] spec_fresh_root(*b, w, x) ==> out@[w as int] == Some(x)),
        decreases g - v,
    {
        let h = if let Some(h) = seen[v] {
            h
        } else {
            let p = crate::ir_embed::holds(b.params.as_slice(), v);
            if let Some(Some(x)) = st[v] {
                if p { Some(x) } else { None }
            } else {
                None
            }
        };
        proof {
            if seen@[v as int] is None {
                assert(spec_fresh_prefix(*b, nn as int, v, st@[v as int]));
                assert forall|n2: int, s2: usize| #[trigger] spec_load_of(*b, n2, v, s2) implies n2 < nn by {}
                assert forall|x: usize| #[trigger] spec_fresh_root(*b, v, x) implies h == Some(x) by {
                    let (n0, s0) = choose|n0: int, s0: usize| #[trigger] spec_load_of(*b, n0, v, s0);
                    assert(spec_some_load(*b, nn as int, v));
                    assert(spec_all_one_root(*b, nn as int, v, x));
                    if let Some(Some(y)) = st@[v as int] {
                        assert(spec_all_one_root(*b, nn as int, v, y));
                        assert(spec_one_root(*b, s0, y));
                        assert(spec_one_root(*b, s0, x));
                        lemma_one_root_unique(*b, s0, x, y);
                    }
                }
                if h is Some {
                    let x = h->0;
                    assert(spec_all_one_root(*b, nn as int, v, x));
                    let (n0, s0) = choose|n0: int, s0: usize| n0 < nn && #[trigger] spec_load_of(*b, n0, v, s0);
                    assert(spec_load_of(*b, n0, v, s0));
                    assert(spec_fresh_root(*b, v, x));
                }
            }
        }
        out.push(h);
        proof {
            if seen@[v as int] is None {
                assert(!spec_named(pairs@, v)) by {
                    if spec_named(pairs@, v) {
                        let j = choose|j: int| 0 <= j < pairs@.len() && #[trigger] pairs@[j].0 == v;
                        assert(seen@[pairs@[j].0 as int] is Some);
                    }
                }
            }
            assert forall|w: usize| w < v + 1 && !#[trigger] spec_named(pairs@, w) implies (out@[w as int] is Some ==> spec_fresh_root(
                *b,
                w,
                out@[w as int]->0,
            )) && (forall|x: usize| #[trigger] spec_fresh_root(*b, w, x) ==> out@[w as int] == Some(x)) by {
                if w < v {
                } else if seen@[w as int] is Some {
                    let j = choose|j: int| 0 <= j < pairs@.len() && #[trigger] pairs@[j].0 == w as int;
                    assert(spec_named(pairs@, w));
                }
            }
        }
        v += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < pairs@.len() implies #[trigger] pairs@[i].0 < out@.len() && out@[pairs@[i].0 as int] == pairs@[i].1 by {
            assert(seen@[pairs@[i].0 as int] is Some);
        }
        assert(spec_pairs_agree(*b, pairs@));
    }
    Some(out)
}

/// Decides `spec_held_ok`: each load of the mirror reads its held
/// reference. Returns false also when a successor is out of range.
pub fn held_ok(b: &EmbedBody, homes: &[Option<usize>]) -> (r: bool)
    ensures
        r ==> spec_held_ok(*b, homes@),
{
    let nn = b.nodes.len();
    let mut succ: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < nn
        invariant
            nn == b.nodes@.len(),
            i <= nn,
            succ@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] succ@[k]@ == b.nodes@[k].succs@,
            forall|k: int, j: int|
                0 <= k < i && 0 <= j < succ@[k]@.len() ==> #[trigger] succ@[k]@[j] < nn,
        decreases nn - i,
    {
        if !crate::ir_embed::all_below(b.nodes[i].succs.as_slice(), nn) {
            return false;
        }
        let c = crate::ir_embed::copy_of(b.nodes[i].succs.as_slice());
        succ.push(c);
        assert(succ@[i as int]@ == b.nodes@[i as int].succs@);
        i += 1;
    }
    let ss = succ.as_slice();
    assert(crate::dataflow::spec_view(ss) =~= crate::ir_embed::spec_succ_view(*b));
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            n <= nn,
            ss@.len() == nn,
            crate::dataflow::spec_view(ss) == crate::ir_embed::spec_succ_view(*b),
            forall|k: int, j: int|
                0 <= k < ss@.len() && 0 <= j < ss@[k]@.len() ==> #[trigger] ss@[k]@[j] < ss@.len(),
            forall|m: int|
                0 <= m < n ==> match #[trigger] b.nodes@[m].instr {
                    EmbedInstr::Load { src, held, .. } => spec_load_held(*b, homes@, m, src, held),
                    _ => true,
                },
        decreases nn - n,
    {
        if let EmbedInstr::Load { src, held, .. } = &b.nodes[n].instr {
            if !load_held(b, homes, ss, n, *src, *held) {
                return false;
            }
        }
        n += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// The homes of the variables of the facts (trusted-base item T5)
// ---------------------------------------------------------------------------

/// Row `i` of `owner(Rt, V)` is a row of variable `v` of the facts, and its
/// place has the root `x`.
pub open spec fn spec_owner_row(rows: FactRows, i: int, v: usize, x: usize) -> bool {
    &&& rows.owner@[i].1 == v
    &&& rows.owner@[i].0 < rows.places@.len()
    &&& rows.places@[rows.owner@[i].0 as int].root == x
}

/// The facts own variable `v` of the facts at the root `x`: a row
/// `owner(q, v)` has a place `q` with the root `x`. The storage of that root
/// holds the value of `v` (`spec/weft.dl`, `owner`).
pub open spec fn spec_owned(rows: FactRows, v: usize, x: usize) -> bool {
    exists|i: int| 0 <= i < rows.owner@.len() && #[trigger] spec_owner_row(rows, i, v, x)
}

/// The home `h` of variable `v` of the facts is the root of its owner:
/// `h` is `Some(x)` exactly when the facts own `v` at the root `x`. So a
/// variable with a home has one owner root, and a variable with no home
/// has no owner row.
pub open spec fn spec_home_owned(rows: FactRows, v: usize, h: Option<usize>) -> bool {
    &&& h is Some ==> spec_owned(rows, v, h->0)
    &&& forall|x: usize| #[trigger] spec_owned(rows, v, x) ==> h == Some(x)
}

/// **The homes of the pairs are the owner roots of the facts.** `pairs`
/// are the pairs of `mirror_homes` (a mirror variable and a home), and
/// `vars[i]` is the variable of the facts of pair `i`. The home of each
/// pair is the root of the owner of its variable of the facts.
pub open spec fn spec_homes_owned(rows: FactRows, vars: Seq<usize>, pairs: Seq<(usize, Option<usize>)>) -> bool {
    &&& vars.len() == pairs.len()
    &&& forall|i: int| 0 <= i < pairs.len() ==> #[trigger] spec_home_owned(rows, vars[i], pairs[i].1)
}

/// True exactly when `spec_home_owned` holds.
pub fn home_owned(rows: &FactRows, v: usize, h: Option<usize>) -> (r: bool)
    ensures
        r == spec_home_owned(*rows, v, h),
{
    let n = rows.owner.len();
    let mut found = false;
    let mut i: usize = 0;
    while i < n
        invariant
            n == rows.owner@.len(),
            i <= n,
            forall|j: int, x: usize| 0 <= j < i && #[trigger] spec_owner_row(*rows, j, v, x) ==> h == Some(x),
            found == (h is Some && exists|j: int| 0 <= j < i && #[trigger] spec_owner_row(*rows, j, v, h->0)),
        decreases n - i,
    {
        let (q, w) = rows.owner[i];
        proof {
            if !(w == v && q < rows.places@.len()) {
                assert forall|x: usize| !spec_owner_row(*rows, i as int, v, x) by {}
            }
        }
        if w == v && q < rows.places.len() {
            let x = rows.places[q].root;
            let same = if let Some(y) = h {
                y == x
            } else {
                false
            };
            proof {
                assert(spec_owner_row(*rows, i as int, v, x));
                assert(spec_owned(*rows, v, x));
            }
            if !same {
                return false;
            }
            found = true;
        }
        i += 1;
    }
    proof {
        assert forall|x: usize| #[trigger] spec_owned(*rows, v, x) implies h == Some(x) by {
            let j = choose|j: int| 0 <= j < rows.owner@.len() && #[trigger] spec_owner_row(*rows, j, v, x);
        }
    }
    match h {
        Some(_) => found,
        None => true,
    }
}

/// True exactly when `spec_homes_owned` holds: the home of each pair is the
/// root of the owner of its variable of the facts.
pub fn homes_owned(rows: &FactRows, vars: &[usize], pairs: &[(usize, Option<usize>)]) -> (r: bool)
    ensures
        r == spec_homes_owned(*rows, vars@, pairs@),
{
    if vars.len() != pairs.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < pairs.len()
        invariant
            vars@.len() == pairs@.len(),
            i <= pairs@.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] spec_home_owned(*rows, vars@[j], pairs@[j].1),
        decreases pairs.len() - i,
    {
        if !home_owned(rows, vars[i], pairs[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

/// Pair `p` is in `s`.
pub open spec fn spec_has_pair(s: Seq<(usize, Option<usize>)>, p: (usize, Option<usize>)) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] s[k] == p
}

/// `named` has the pairs of `pairs` with a home, and only these. A pair
/// with no home makes no claim: the facts do not say where the value of
/// its variable is (`spec_home_owned`).
pub open spec fn spec_named_of(pairs: Seq<(usize, Option<usize>)>, named: Seq<(usize, Option<usize>)>) -> bool {
    &&& forall|k: int| 0 <= k < named.len() ==> (#[trigger] named[k]).1 is Some && spec_has_pair(pairs, named[k])
    &&& forall|i: int| 0 <= i < pairs.len() && (#[trigger] pairs[i]).1 is Some ==> spec_has_pair(named, pairs[i])
}

/// The pairs of `pairs` with a home (`spec_named_of`), in their order.
pub fn named_pairs(pairs: &[(usize, Option<usize>)]) -> (r: Vec<(usize, Option<usize>)>)
    ensures
        spec_named_of(pairs@, r@),
{
    let mut r: Vec<(usize, Option<usize>)> = Vec::new();
    let mut i: usize = 0;
    while i < pairs.len()
        invariant
            i <= pairs@.len(),
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]).1 is Some && spec_has_pair(pairs@, r@[k]),
            forall|j: int| 0 <= j < i && (#[trigger] pairs@[j]).1 is Some ==> spec_has_pair(r@, pairs@[j]),
        decreases pairs.len() - i,
    {
        let p = pairs[i];
        let ghost before = r@;
        if p.1.is_some() {
            r.push(p);
        }
        proof {
            if p.1.is_some() {
                assert(r@[before.len() as int] == pairs@[i as int]);
                assert forall|j: int| 0 <= j < i + 1 && (#[trigger] pairs@[j]).1 is Some implies spec_has_pair(r@, pairs@[j]) by {
                    if j < i {
                        let k = choose|k: int| 0 <= k < before.len() && #[trigger] before[k] == pairs@[j];
                        assert(r@[k] == pairs@[j]);
                    }
                }
                assert forall|k: int| 0 <= k < r@.len() implies (#[trigger] r@[k]).1 is Some && spec_has_pair(pairs@, r@[k]) by {
                    if k == before.len() {
                        assert(pairs@[i as int] == r@[k]);
                    } else {
                        assert(r@[k] == before[k]);
                    }
                }
            }
        }
        i += 1;
    }
    r
}

} // verus!

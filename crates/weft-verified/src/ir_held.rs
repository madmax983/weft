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
//! `proofs/link` includes this file. `proofs/verify-all.sh` verifies it.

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
fn root_at(b: &EmbedBody, v: usize, x: usize) -> (r: bool)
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
fn touches(b: &EmbedBody, n: usize, x: usize) -> (r: bool)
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
const fn bound_var(i: &EmbedInstr) -> (r: Option<usize>)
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
fn home_is(homes: &[Option<usize>], v: usize, x: usize) -> (r: bool)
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

} // verus!

//! The check of the IR stores of a borrowing mirror against the homes
//! (track P, "The IR stores of the homes as built" in
//! `docs/plan/core-ir.md` 6, parts 3 and 4 of the plan).
//!
//! The runs of `proofs/link` (`held_link.rs`) have a cell for each root: a
//! load reads the cell of the root of its source. In a slot trace the cell
//! of a root that a load reads changes only at a node that binds a variable
//! with that home, or at a node that can change the storage of the root
//! (`spec_touches`). This module checks that claim against the stores of
//! the IR: the glue (`weft_sema::factgen::stores::ir_stores`) gives each
//! store of the IR at a node of the mirror, with its root
//! ([`StoreRoot::Root`]), with the variable of the mirror that holds the
//! reference that it writes through ([`StoreRoot::Via`]), or with no root
//! when the place does not name one root ([`StoreRoot::Any`]: another
//! write through a value, a copy of frames).
//!
//! [`stores_ok`] gives true only when `spec_stores_ok` holds:
//!
//! - each store is at a node of the mirror, and at a store that can write
//!   the cell of a root that a load reads, the node binds a variable with
//!   the home of that root, or it can change the storage of that root;
//! - each node that binds a variable whose home is a root that a load reads
//!   has a store into that root, or comes right after calls that can change
//!   the storage of that root (`spec_after_call`). A call changes the
//!   storage behind a mutable argument (`v.push(x)`), but the IR has no
//!   store of the new value. The glue names the value that the call left
//!   in the cell with a binding at the next node.
//!
//! A root that no load reads is not checked: no load reads its cell, so no
//! run reads the value in it (`thm_ir_trace_slot_trace` of `proofs/link`).
//!
//! [`via_ok`] gives true only when `spec_via_ok` holds: each store through a
//! variable of the mirror ([`StoreRoot::Via`]) can write each root that the
//! facts change at its node (`mutates_at` at a node of the facts that the
//! map of the body gives that mirror node). The glue chooses the variable.
//! With this check, a wrong choice can not hide a change that the facts
//! state (`thm_fact_trace_ir_trace` of `proofs/link`).
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::copies::FactRows;
use crate::ir_embed::{EmbedBody, EmbedInstr};
use crate::ir_refine::Refinement;
use vstd::prelude::*;

verus! {

/// Where a store of the IR writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreRoot {
    /// The storage of this root.
    Root(usize),
    /// Through the reference in this variable of the mirror: the storage of
    /// a root of a group of the variable, as a `Write` of B1 through it.
    Via(usize),
    /// The place names no root: the store can write each root.
    Any,
}

/// A store of the IR at node `node` of the mirror.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrStore {
    /// The node of the mirror.
    pub node: usize,
    /// Where the store writes.
    pub to: StoreRoot,
}

/// A load of the mirror reads the cell of the root `x`: the first group
/// of its source has the root `x`.
pub open spec fn spec_load_root(b: EmbedBody, x: usize) -> bool {
    exists|n: int|
        0 <= n < b.nodes@.len() && #[trigger] spec_load_at(b, n, x)
}

/// Node `n` is a load whose source has the first group with the root `x`.
pub open spec fn spec_load_at(b: EmbedBody, n: int, x: usize) -> bool {
    match b.nodes@[n].instr {
        EmbedInstr::Load { src, .. } => src < b.groups@.len() && b.groups@[src as int]@.len() > 0
            && b.groups@[src as int]@[0].root == x,
        _ => false,
    }
}

/// Store `s` can write the storage of the root `x`.
pub open spec fn spec_hits(b: EmbedBody, s: IrStore, x: usize) -> bool {
    match s.to {
        StoreRoot::Root(y) => y == x,
        StoreRoot::Via(v) => crate::ir_held::spec_root_at(b, v, x),
        StoreRoot::Any => true,
    }
}

/// A store of the list is at node `n` and can write the storage of `x`.
pub open spec fn spec_store_at(b: EmbedBody, stores: Seq<IrStore>, n: int, x: usize) -> bool {
    exists|i: int| 0 <= i < stores.len() && stores[i].node == n && #[trigger] spec_hits(b, stores[i], x)
}

/// Node `n` binds a variable with the home `x`.
pub open spec fn spec_binds_home(b: EmbedBody, homes: Seq<Option<usize>>, n: int, x: usize) -> bool {
    exists|v: usize| #[trigger] crate::ir_embed::spec_binds(b.nodes@[n].instr, v) && crate::ir_held::spec_home_is(homes, v, x)
}

/// The mirror explains the store at node `n` into the storage of `x`: the
/// node binds a variable with the home `x`, or it can change the storage
/// of `x`.
pub open spec fn spec_explains(b: EmbedBody, homes: Seq<Option<usize>>, n: int, x: usize) -> bool {
    spec_binds_home(b, homes, n, x) || crate::ir_held::spec_touches(b, n, x)
}

/// Node `n` runs a call that can change the storage of the root `x`: a
/// mutable argument (an explicit argument or a captured reference) with a
/// group of that root. A `Write`, an `Alloc` and a `Free` are not calls.
pub open spec fn spec_call_touches(b: EmbedBody, n: int, x: usize) -> bool {
    match b.nodes@[n].instr {
        EmbedInstr::Write { .. } | EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,
        _ => crate::ir_held::spec_touches(b, n, x),
    }
}

/// Node `n` comes right after calls that can change the storage of the
/// root `x`: it is not the entry, and each edge into it comes from a node
/// that runs such a call ([`spec_call_touches`]).
pub open spec fn spec_after_call(b: EmbedBody, n: int, x: usize) -> bool {
    &&& n != 0
    &&& forall|p: int, j: int|
        0 <= p < b.nodes@.len() && 0 <= j < b.nodes@[p].succs@.len() && #[trigger] b.nodes@[p].succs@[j] == n
            ==> spec_call_touches(b, p, x)
}

/// The stores of the list fit the mirror and its homes (the module doc).
pub open spec fn spec_stores_ok(b: EmbedBody, homes: Seq<Option<usize>>, stores: Seq<IrStore>) -> bool {
    &&& forall|i: int| 0 <= i < stores.len() ==> #[trigger] stores[i].node < b.nodes@.len()
    &&& forall|i: int, x: usize|
        0 <= i < stores.len() && spec_load_root(b, x) && #[trigger] spec_hits(b, stores[i], x) ==> spec_explains(
            b,
            homes,
            stores[i].node as int,
            x,
        )
    &&& forall|n: int, x: usize|
        0 <= n < b.nodes@.len() && spec_load_root(b, x) && #[trigger] spec_binds_home(b, homes, n, x) ==> spec_store_at(
            b,
            stores,
            n,
            x,
        ) || spec_after_call(b, n, x)
}

/// The roots that the loads of the mirror read, as a list.
fn load_roots(b: &EmbedBody) -> (r: Vec<usize>)
    ensures
        forall|x: usize| #![trigger spec_load_root(*b, x)] #![trigger r@.contains(x)] spec_load_root(*b, x) <==> r@.contains(x),
{
    let mut r: Vec<usize> = Vec::new();
    let mut n: usize = 0;
    while n < b.nodes.len()
        invariant
            n <= b.nodes@.len(),
            forall|x: usize| (exists|m: int| 0 <= m < n && #[trigger] spec_load_at(*b, m, x)) <==> r@.contains(x),
        decreases b.nodes.len() - n,
    {
        let ghost before = r@;
        if let EmbedInstr::Load { src, .. } = &b.nodes[n].instr {
            if *src < b.groups.len() && !b.groups[*src].is_empty() {
                r.push(b.groups[*src][0].root);
            }
        }
        proof {
            assert forall|x: usize|
                (exists|m: int| 0 <= m < n + 1 && #[trigger] spec_load_at(*b, m, x)) <==> r@.contains(x) by {
                if r@.contains(x) && !before.contains(x) {
                    assert(spec_load_at(*b, n as int, x));
                }
                if before.contains(x) {
                    let m = choose|m: int| 0 <= m < n && #[trigger] spec_load_at(*b, m, x);
                    assert(0 <= m < n + 1 && spec_load_at(*b, m, x));
                    let i = choose|i: int| 0 <= i < before.len() && before[i] == x;
                    assert(r@[i] == x);
                }
                if exists|m: int| 0 <= m < n + 1 && #[trigger] spec_load_at(*b, m, x) {
                    let m = choose|m: int| 0 <= m < n + 1 && #[trigger] spec_load_at(*b, m, x);
                    if m == n {
                        assert(r@.last() == x);
                    }
                }
            }
        }
        n += 1;
    }
    r
}

/// `spec_binds_home` of node `n`.
fn binds_home(b: &EmbedBody, homes: &[Option<usize>], n: usize, x: usize) -> (r: bool)
    requires
        n < b.nodes@.len(),
    ensures
        r == spec_binds_home(*b, homes@, n as int, x),
{
    match crate::ir_held::bound_var(&b.nodes[n].instr) {
        Some(v) => {
            let r = crate::ir_held::home_is(homes, v, x);
            proof {
                if r {
                    assert(crate::ir_embed::spec_binds(b.nodes@[n as int].instr, v));
                }
            }
            r
        },
        None => false,
    }
}

/// `spec_hits`.
fn hits(b: &EmbedBody, s: &IrStore, x: usize) -> (r: bool)
    ensures
        r == spec_hits(*b, *s, x),
{
    match s.to {
        StoreRoot::Root(y) => y == x,
        StoreRoot::Via(v) => crate::ir_held::root_at(b, v, x),
        StoreRoot::Any => true,
    }
}

/// `spec_store_at`.
fn store_at(b: &EmbedBody, stores: &[IrStore], n: usize, x: usize) -> (r: bool)
    ensures
        r == spec_store_at(*b, stores@, n as int, x),
{
    let mut i: usize = 0;
    while i < stores.len()
        invariant
            i <= stores@.len(),
            forall|j: int| 0 <= j < i ==> !(stores@[j].node == n && #[trigger] spec_hits(*b, stores@[j], x)),
        decreases stores.len() - i,
    {
        if stores[i].node == n && hits(b, &stores[i], x) {
            return true;
        }
        i += 1;
    }
    false
}

/// `spec_call_touches`.
fn call_touches(b: &EmbedBody, n: usize, x: usize) -> (r: bool)
    requires
        n < b.nodes@.len(),
    ensures
        r == spec_call_touches(*b, n as int, x),
{
    match &b.nodes[n].instr {
        EmbedInstr::Write { .. } | EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } => false,
        _ => crate::ir_held::touches(b, n, x),
    }
}

/// `spec_after_call`.
fn after_call(b: &EmbedBody, n: usize, x: usize) -> (r: bool)
    ensures
        r == spec_after_call(*b, n as int, x),
{
    if n == 0 {
        return false;
    }
    let mut p: usize = 0;
    while p < b.nodes.len()
        invariant
            n != 0,
            p <= b.nodes@.len(),
            forall|q: int, j: int|
                0 <= q < p && 0 <= j < b.nodes@[q].succs@.len() && #[trigger] b.nodes@[q].succs@[j] == n
                    ==> spec_call_touches(*b, q, x),
        decreases b.nodes.len() - p,
    {
        let into = crate::ir_refine::holds_item(b.nodes[p].succs.as_slice(), n);
        if into && !call_touches(b, p, x) {
            proof {
                let j = choose|j: int| 0 <= j < b.nodes@[p as int].succs@.len() && b.nodes@[p as int].succs@[j] == n;
                assert(b.nodes@[p as int].succs@[j] == n);
            }
            return false;
        }
        proof {
            assert forall|q: int, j: int|
                0 <= q < p + 1 && 0 <= j < b.nodes@[q].succs@.len() && #[trigger] b.nodes@[q].succs@[j] == n
                    implies spec_call_touches(*b, q, x) by {
                if q == p {
                    assert(b.nodes@[p as int].succs@.contains(n));
                }
            }
        }
        p += 1;
    }
    true
}

/// The check of the stores of the IR against the mirror `b` and its homes:
/// true exactly when `spec_stores_ok` holds.
pub fn stores_ok(b: &EmbedBody, homes: &[Option<usize>], stores: &[IrStore]) -> (r: bool)
    ensures
        r == spec_stores_ok(*b, homes@, stores@),
{
    let lr = load_roots(b);
    // Each store: at a node, and explained at each root that a load reads.
    let mut i: usize = 0;
    while i < stores.len()
        invariant
            i <= stores@.len(),
            forall|x: usize| #![trigger spec_load_root(*b, x)] #![trigger lr@.contains(x)] spec_load_root(*b, x) <==> lr@.contains(x),
            forall|j: int| 0 <= j < i ==> #[trigger] stores@[j].node < b.nodes@.len(),
            forall|j: int, x: usize|
                0 <= j < i && spec_load_root(*b, x) && #[trigger] spec_hits(*b, stores@[j], x) ==> spec_explains(
                    *b,
                    homes@,
                    stores@[j].node as int,
                    x,
                ),
        decreases stores.len() - i,
    {
        let s = stores[i];
        if s.node >= b.nodes.len() {
            return false;
        }
        let mut j: usize = 0;
        while j < lr.len()
            invariant
                i < stores@.len(),
                s == stores@[i as int],
                s.node < b.nodes@.len(),
                j <= lr@.len(),
                forall|x: usize| #![trigger spec_load_root(*b, x)] #![trigger lr@.contains(x)] spec_load_root(*b, x) <==> lr@.contains(x),
                forall|k: int|
                    0 <= k < j && #[trigger] spec_hits(*b, s, lr@[k]) ==> spec_explains(*b, homes@, s.node as int, lr@[k]),
            decreases lr.len() - j,
        {
            let x = lr[j];
            if hits(b, &s, x) && !binds_home(b, homes, s.node, x) && !crate::ir_held::touches(b, s.node, x) {
                proof {
                    assert(lr@.contains(x));
                    assert(spec_load_root(*b, x));
                    assert(!spec_explains(*b, homes@, s.node as int, x));
                }
                return false;
            }
            j += 1;
        }
        proof {
            assert forall|x: usize|
                spec_load_root(*b, x) && #[trigger] spec_hits(*b, s, x) implies spec_explains(*b, homes@, s.node as int, x) by {
                assert(lr@.contains(x));
                let k = choose|k: int| 0 <= k < lr@.len() && lr@[k] == x;
                assert(spec_hits(*b, s, lr@[k]));
            }
        }
        i += 1;
    }
    // Each node that binds a variable whose home a load reads: a store into
    // that root.
    let mut n: usize = 0;
    while n < b.nodes.len()
        invariant
            n <= b.nodes@.len(),
            forall|x: usize| #![trigger spec_load_root(*b, x)] #![trigger lr@.contains(x)] spec_load_root(*b, x) <==> lr@.contains(x),
            forall|m: int, x: usize|
                0 <= m < n && spec_load_root(*b, x) && #[trigger] spec_binds_home(*b, homes@, m, x) ==> spec_store_at(
                    *b,
                    stores@,
                    m,
                    x,
                ) || spec_after_call(*b, m, x),
        decreases b.nodes.len() - n,
    {
        let bv = crate::ir_held::bound_var(&b.nodes[n].instr);
        let mut vx: Option<(usize, usize)> = None;
        let mut read = false;
        if let Some(v) = bv {
            if v < homes.len() {
                if let Some(x) = homes[v] {
                    vx = Some((v, x));
                }
            }
        }
        if let Some((_, x)) = vx {
            let mut j: usize = 0;
            while j < lr.len()
                invariant
                    j <= lr@.len(),
                    read == (exists|k: int| 0 <= k < j && lr@[k] == x),
                decreases lr.len() - j,
            {
                if lr[j] == x {
                    read = true;
                }
                j += 1;
            }
            if read && !store_at(b, stores, n, x) && !after_call(b, n, x) {
                proof {
                    assert(lr@.contains(x));
                    assert(crate::ir_embed::spec_binds(b.nodes@[n as int].instr, (vx->0).0));
                    assert(spec_binds_home(*b, homes@, n as int, x));
                }
                return false;
            }
        }
        proof {
            assert forall|y: usize|
                spec_load_root(*b, y) && #[trigger] spec_binds_home(*b, homes@, n as int, y) implies spec_store_at(
                    *b,
                    stores@,
                    n as int,
                    y,
                ) || spec_after_call(*b, n as int, y) by {
                let w = choose|w: usize| #[trigger] crate::ir_embed::spec_binds(b.nodes@[n as int].instr, w)
                    && crate::ir_held::spec_home_is(homes@, w, y);
                assert(bv == Some(w));
                assert(vx == Some((w, y)));
                assert(lr@.contains(y));
                let k = choose|k: int| 0 <= k < lr@.len() && lr@[k] == y;
                assert(read);
            }
        }
        n += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// The variable of a store through a reference against the facts
// ---------------------------------------------------------------------------

/// Row `k` of `mutates_at` changes a place of the root `x` at a node of the
/// facts that the map gives the mirror node `n`.
pub open spec fn spec_change_row(rows: FactRows, map: Refinement, k: int, n: int, x: usize) -> bool {
    let f = rows.mutates_at@[k].0;
    let m = rows.mutates_at@[k].1;
    &&& f < map.node_of@.len()
    &&& map.node_of@[f as int] == Some(n as usize)
    &&& m < rows.places@.len()
    &&& rows.places@[m as int].root == x
}

/// The facts change a place of the root `x` at a node of the facts that the
/// map gives the mirror node `n`.
pub open spec fn spec_facts_change(rows: FactRows, map: Refinement, n: int, x: usize) -> bool {
    exists|k: int| 0 <= k < rows.mutates_at@.len() && #[trigger] spec_change_row(rows, map, k, n, x)
}

/// Store `s` writes through a variable of the mirror.
pub open spec fn spec_is_via(s: IrStore) -> bool {
    s.to is Via
}

/// The variables of the stores through a reference fit the facts: each
/// place of `mutates_at` is a place of the facts, each such store is at a
/// node of the mirror, and it can write each root that the facts change at
/// its node.
pub open spec fn spec_via_ok(b: EmbedBody, rows: FactRows, map: Refinement, stores: Seq<IrStore>) -> bool {
    &&& forall|k: int| 0 <= k < rows.mutates_at@.len() ==> (#[trigger] rows.mutates_at@[k]).1 < rows.places@.len()
    &&& forall|i: int| 0 <= i < stores.len() && #[trigger] spec_is_via(stores[i]) ==> stores[i].node < b.nodes@.len()
    &&& forall|i: int, x: usize|
        0 <= i < stores.len() && spec_is_via(stores[i]) && #[trigger] spec_facts_change(rows, map, stores[i].node as int, x)
            ==> spec_hits(b, stores[i], x)
}

/// The roots that the facts change at each of the `nn` mirror nodes
/// (`spec_facts_change`). `None` exactly when a row of `mutates_at` names a
/// place that is not a place of the facts.
fn change_roots(nn: usize, rows: &FactRows, map: &Refinement) -> (r: Option<Vec<Vec<usize>>>)
    ensures
        r is Some <==> forall|k: int| 0 <= k < rows.mutates_at@.len() ==> (#[trigger] rows.mutates_at@[k]).1 < rows.places@.len(),
        r is Some ==> r->Some_0@.len() == nn,
        r is Some ==> forall|n: int, x: usize|
            0 <= n < nn ==> (#[trigger] r->Some_0@[n]@.contains(x) <==> spec_facts_change(*rows, *map, n, x)),
{
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut n: usize = 0;
    while n < nn
        invariant
            n <= nn,
            out@.len() == n,
            forall|a: int| 0 <= a < n ==> (#[trigger] out@[a]@).len() == 0,
        decreases nn - n,
    {
        out.push(Vec::new());
        n += 1;
    }
    let mut k: usize = 0;
    while k < rows.mutates_at.len()
        invariant
            k <= rows.mutates_at@.len(),
            out@.len() == nn,
            forall|j: int| 0 <= j < k ==> (#[trigger] rows.mutates_at@[j]).1 < rows.places@.len(),
            forall|a: int, x: usize|
                0 <= a < nn ==> (#[trigger] out@[a]@.contains(x) <==> exists|j: int|
                    0 <= j < k && #[trigger] spec_change_row(*rows, *map, j, a, x)),
        decreases rows.mutates_at.len() - k,
    {
        let (f, m) = rows.mutates_at[k];
        if m >= rows.places.len() {
            proof {
                assert(!(rows.mutates_at@[k as int].1 < rows.places@.len()));
            }
            return None;
        }
        let ghost old_out = out@;
        let mut at: Option<usize> = None;
        if f < map.node_of.len() {
            if let Some(q) = map.node_of[f] {
                if q < nn {
                    at = Some(q);
                }
            }
        }
        let x = rows.places[m].root;
        if let Some(q) = at {
            out[q].push(x);
        }
        proof {
            assert forall|a: int, y: usize| 0 <= a < nn implies (#[trigger] out@[a]@.contains(y) <==> exists|j: int|
                0 <= j < k + 1 && #[trigger] spec_change_row(*rows, *map, j, a, y)) by {
                let here = spec_change_row(*rows, *map, k as int, a, y);
                if here {
                    assert(at == Some(a as usize));
                }
                if at == Some(a as usize) {
                    assert(out@[a]@ == old_out[a]@.push(x));
                    if out@[a]@.contains(y) && !old_out[a]@.contains(y) {
                        let i = choose|i: int| 0 <= i < out@[a]@.len() && out@[a]@[i] == y;
                        assert(i == old_out[a]@.len());
                        assert(here);
                    }
                    if old_out[a]@.contains(y) {
                        let i = choose|i: int| 0 <= i < old_out[a]@.len() && old_out[a]@[i] == y;
                        assert(out@[a]@[i] == y);
                    }
                    if here {
                        assert(out@[a]@[old_out[a]@.len() as int] == y);
                    }
                } else {
                    assert(out@[a]@ == old_out[a]@);
                }
                if exists|j: int| 0 <= j < k + 1 && #[trigger] spec_change_row(*rows, *map, j, a, y) {
                    let j = choose|j: int| 0 <= j < k + 1 && #[trigger] spec_change_row(*rows, *map, j, a, y);
                    if j < k {
                        assert(exists|j2: int| 0 <= j2 < k && #[trigger] spec_change_row(*rows, *map, j2, a, y));
                    }
                }
                if exists|j: int| 0 <= j < k && #[trigger] spec_change_row(*rows, *map, j, a, y) {
                    let j = choose|j: int| 0 <= j < k && #[trigger] spec_change_row(*rows, *map, j, a, y);
                    assert(0 <= j < k + 1 && spec_change_row(*rows, *map, j, a, y));
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|a: int, x: usize| 0 <= a < nn implies (#[trigger] out@[a]@.contains(x) <==> spec_facts_change(*rows, *map, a, x)) by {
            if spec_facts_change(*rows, *map, a, x) {
                let j = choose|j: int| 0 <= j < rows.mutates_at@.len() && #[trigger] spec_change_row(*rows, *map, j, a, x);
                assert(0 <= j < k && spec_change_row(*rows, *map, j, a, x));
            }
        }
    }
    Some(out)
}

/// The check of the variables of the stores through a reference against
/// the facts.
///
/// True exactly when `spec_via_ok` holds. `map` is the map of the body
/// (`ir_refine::Refinement`) and `rows` the rows of the facts.
pub fn via_ok(b: &EmbedBody, rows: &FactRows, map: &Refinement, stores: &[IrStore]) -> (r: bool)
    ensures
        r == spec_via_ok(*b, *rows, *map, stores@),
{
    let Some(ch) = change_roots(b.nodes.len(), rows, map) else {
        return false;
    };
    let mut i: usize = 0;
    while i < stores.len()
        invariant
            i <= stores@.len(),
            ch@.len() == b.nodes@.len(),
            forall|n: int, x: usize|
                0 <= n < b.nodes@.len() ==> (#[trigger] ch@[n]@.contains(x) <==> spec_facts_change(*rows, *map, n, x)),
            forall|j: int| 0 <= j < i && #[trigger] spec_is_via(stores@[j]) ==> stores@[j].node < b.nodes@.len(),
            forall|j: int, x: usize|
                0 <= j < i && spec_is_via(stores@[j]) && #[trigger] spec_facts_change(*rows, *map, stores@[j].node as int, x)
                    ==> spec_hits(*b, stores@[j], x),
        decreases stores.len() - i,
    {
        let s = stores[i];
        if let StoreRoot::Via(_) = s.to {
            if s.node >= ch.len() {
                proof {
                    assert(spec_is_via(stores@[i as int]));
                }
                return false;
            }
            let xs = &ch[s.node];
            let mut j: usize = 0;
            while j < xs.len()
                invariant
                    i < stores@.len(),
                    s == stores@[i as int],
                    s.to is Via,
                    s.node < b.nodes@.len(),
                    ch@.len() == b.nodes@.len(),
                    forall|n: int, x: usize|
                        0 <= n < b.nodes@.len() ==> (#[trigger] ch@[n]@.contains(x) <==> spec_facts_change(*rows, *map, n, x)),
                    xs@ == ch@[s.node as int]@,
                    j <= xs@.len(),
                    forall|t: int| 0 <= t < j ==> #[trigger] spec_hits(*b, s, xs@[t]),
                decreases xs.len() - j,
            {
                if !hits(b, &s, xs[j]) {
                    proof {
                        let x = xs@[j as int];
                        assert(ch@[s.node as int]@.contains(x));
                        assert(spec_facts_change(*rows, *map, s.node as int, x));
                        assert(spec_is_via(stores@[i as int]));
                    }
                    return false;
                }
                j += 1;
            }
            proof {
                assert forall|x: usize| #[trigger] spec_facts_change(*rows, *map, s.node as int, x) implies spec_hits(*b, s, x) by {
                    assert(ch@[s.node as int]@.contains(x));
                    let t = choose|t: int| 0 <= t < xs@.len() && xs@[t] == x;
                    assert(spec_hits(*b, s, xs@[t]));
                }
            };
        }
        i += 1;
    }
    true
}

} // verus!

//! The check of the borrows through `Rc` handles of a borrowing mirror
//! (track P, B1rc: `proofs/borrowing/src/rc.rs`).
//!
//! A mirror ([`EmbedBody`]) can borrow through an `Rc` handle: the node is
//! a `BorrowPath` of the group root of the object type, and the reference
//! has a group of the handle below its root (the handle place `h.*`). The
//! side table [`EmbedRc`] tells which locals are group roots, which locals
//! are handles (with the group root of the object type), and which nodes
//! borrow through which handle. [`rc_ok`] checks the conditions of B1rc on
//! the mirror and the table (`spec_rc_ok`):
//!
//! - a handle is not a group root, and its group root is a group root;
//! - a borrow through handle `h` is a `BorrowPath` of the group root of
//!   `h`, and the reference has a group of `h` with a path that is not
//!   empty;
//! - each other node names no group root (`Borrow`, `BorrowPath`, `Alloc`,
//!   `Free`), and a call with a result has no mutable argument with the
//!   root group of a handle (the call cannot give a handle a new value).
//!
//! `proofs/link` includes this file (`proofs/link/src/rc_link.rs`). The
//! theorem there (`thm_ir_rc_no_ub`) gives: if `embed_errors`, `accepts`
//! and `rc_ok` pass, no run of the mirror with shared `rc` objects has UB.

// The Verus code compares lengths in the form that the specs use.
#![allow(clippy::len_zero, clippy::needless_range_loop)]

use crate::ir_embed::{EmbedBody, EmbedGroup, EmbedInstr};
use vstd::prelude::*;

verus! {

/// The `rc` side table of a mirror.
#[derive(Debug)]
pub struct EmbedRc {
    /// For each local below `nl`: true if it is the group root of an `rc` type.
    pub root: Vec<bool>,
    /// For each local below `nl`: the group root of the object type, if the
    /// local is an `Rc` handle.
    pub handle: Vec<Option<usize>>,
    /// For each node: the handle, if the node borrows through a handle.
    pub through: Vec<Option<usize>>,
}

/// Local `x` is a group root.
pub open spec fn spec_is_root(rc: EmbedRc, x: usize) -> bool {
    x < rc.root@.len() && rc.root@[x as int]
}

/// Local `h` is a handle.
pub open spec fn spec_is_handle(rc: EmbedRc, h: usize) -> bool {
    h < rc.handle@.len() && rc.handle@[h as int] is Some
}

/// The group root of handle `h`.
pub open spec fn spec_hroot(rc: EmbedRc, h: usize) -> usize {
    rc.handle@[h as int]->0
}

/// The group is the root group of a handle.
pub open spec fn spec_cell(rc: EmbedRc, g: EmbedGroup) -> bool {
    spec_is_handle(rc, g.root) && g.path@.len() == 0
}

/// The instruction names no group root, and each local that it names is
/// below `nl`.
pub open spec fn spec_plain(rc: EmbedRc, i: EmbedInstr, nl: usize) -> bool {
    match i {
        EmbedInstr::Borrow { x, .. } => x < nl && !spec_is_root(rc, x),
        EmbedInstr::BorrowPath { x, .. } => x < nl && !spec_is_root(rc, x),
        EmbedInstr::Alloc { x } => x < nl && !spec_is_root(rc, x),
        EmbedInstr::Free { x } => x < nl && !spec_is_root(rc, x),
        _ => true,
    }
}

/// A call with a result has no mutable argument with the root group of a
/// handle.
pub open spec fn spec_no_cell(b: EmbedBody, rc: EmbedRc, i: EmbedInstr) -> bool {
    match i {
        EmbedInstr::CallRet { args, .. } => spec_args_no_cell(b, rc, args@),
        _ => true,
    }
}

/// No mutable argument of `args` has the root group of a handle.
pub open spec fn spec_args_no_cell(b: EmbedBody, rc: EmbedRc, args: Seq<(usize, bool)>) -> bool {
    forall|j: int|
        0 <= j < args.len() && (#[trigger] args[j]).1 ==> args[j].0 < b.groups@.len() && forall|k: int|
            0 <= k < b.groups@[args[j].0 as int]@.len() ==> !spec_cell(rc, #[trigger] b.groups@[args[j].0 as int]@[k])
}

/// The reference `dst` has a group of handle `h` with a path that is not empty.
pub open spec fn spec_has_handle(b: EmbedBody, dst: usize, h: usize) -> bool {
    &&& dst < b.groups@.len()
    &&& exists|k: int|
        0 <= k < b.groups@[dst as int]@.len() && (#[trigger] b.groups@[dst as int]@[k]).root == h
            && b.groups@[dst as int]@[k].path@.len() > 0
}

/// Node `n` meets the conditions of B1rc.
pub open spec fn spec_rc_node(b: EmbedBody, rc: EmbedRc, n: int) -> bool {
    match rc.through@[n] {
        Some(h) => {
            &&& spec_is_handle(rc, h)
            &&& match b.nodes@[n].instr {
                EmbedInstr::BorrowPath { dst, x, .. } => x == spec_hroot(rc, h) && spec_has_handle(b, dst, h),
                _ => false,
            }
        },
        None => spec_plain(rc, b.nodes@[n].instr, b.nl) && spec_no_cell(b, rc, b.nodes@[n].instr),
    }
}

/// The table fits the mirror, the handles are well formed, and each node
/// meets the conditions of B1rc.
pub open spec fn spec_rc_ok(b: EmbedBody, rc: EmbedRc) -> bool {
    &&& rc.root@.len() == b.nl
    &&& rc.handle@.len() == b.nl
    &&& rc.through@.len() == b.nodes@.len()
    &&& forall|h: int|
        0 <= h < b.nl && #[trigger] rc.handle@[h] is Some ==> !rc.root@[h] && rc.handle@[h]->0 < b.nl
            && rc.root@[rc.handle@[h]->0 as int]
    &&& forall|n: int| 0 <= n < b.nodes@.len() ==> #[trigger] spec_rc_node(b, rc, n)
}

/// True if local `x` is a group root.
fn is_root(rc: &EmbedRc, x: usize) -> (r: bool)
    ensures
        r == spec_is_root(*rc, x),
{
    x < rc.root.len() && rc.root[x]
}

/// True if the group is the root group of a handle.
fn is_cell(rc: &EmbedRc, g: &EmbedGroup) -> (r: bool)
    ensures
        r == spec_cell(*rc, *g),
{
    g.root < rc.handle.len() && rc.handle[g.root].is_some() && g.path.len() == 0
}

/// True if the instruction names no group root.
#[allow(clippy::match_same_arms)]
fn plain(rc: &EmbedRc, i: &EmbedInstr, nl: usize) -> (r: bool)
    ensures
        r == spec_plain(*rc, *i, nl),
{
    match i {
        EmbedInstr::Borrow { x, .. } => *x < nl && !is_root(rc, *x),
        EmbedInstr::BorrowPath { x, .. } => *x < nl && !is_root(rc, *x),
        EmbedInstr::Alloc { x } => *x < nl && !is_root(rc, *x),
        EmbedInstr::Free { x } => *x < nl && !is_root(rc, *x),
        _ => true,
    }
}

/// True if no group of `gs` is the root group of a handle.
fn no_cell_in(rc: &EmbedRc, gs: &[EmbedGroup]) -> (r: bool)
    ensures
        r == forall|k: int| 0 <= k < gs@.len() ==> !spec_cell(*rc, #[trigger] gs@[k]),
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(),
            forall|k2: int| 0 <= k2 < k ==> !spec_cell(*rc, #[trigger] gs@[k2]),
        decreases gs@.len() - k,
    {
        if is_cell(rc, &gs[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// True if no mutable argument of `args` has the root group of a handle.
fn args_no_cell(b: &EmbedBody, rc: &EmbedRc, args: &[(usize, bool)]) -> (r: bool)
    ensures
        r == spec_args_no_cell(*b, *rc, args@),
{
    let mut j: usize = 0;
    while j < args.len()
        invariant
            j <= args@.len(),
            forall|j2: int|
                0 <= j2 < j && (#[trigger] args@[j2]).1 ==> args@[j2].0 < b.groups@.len() && forall|k: int|
                    0 <= k < b.groups@[args@[j2].0 as int]@.len() ==> !spec_cell(*rc, #[trigger] b.groups@[args@[j2].0 as int]@[k]),
        decreases args@.len() - j,
    {
        let (v, m) = args[j];
        if m {
            if v >= b.groups.len() {
                assert(args@[j as int].1);
                return false;
            }
            if !no_cell_in(rc, b.groups[v].as_slice()) {
                assert(args@[j as int].1);
                return false;
            }
        }
        j += 1;
    }
    true
}

/// True if a call with a result has no mutable argument with the root
/// group of a handle.
fn no_cell(b: &EmbedBody, rc: &EmbedRc, i: &EmbedInstr) -> (r: bool)
    ensures
        r == spec_no_cell(*b, *rc, *i),
{
    match i {
        EmbedInstr::CallRet { args, .. } => args_no_cell(b, rc, args.as_slice()),
        _ => true,
    }
}

/// True if reference `dst` has a group of handle `h` with a path that is
/// not empty.
fn has_handle(b: &EmbedBody, dst: usize, h: usize) -> (r: bool)
    ensures
        r == spec_has_handle(*b, dst, h),
{
    if dst >= b.groups.len() {
        return false;
    }
    let gs = &b.groups[dst];
    let mut k: usize = 0;
    while k < gs.len()
        invariant
            k <= gs@.len(),
            dst < b.groups@.len(),
            gs == &b.groups@[dst as int],
            forall|k2: int| 0 <= k2 < k ==> !((#[trigger] gs@[k2]).root == h && gs@[k2].path@.len() > 0),
        decreases gs@.len() - k,
    {
        if gs[k].root == h && gs[k].path.len() > 0 {
            return true;
        }
        k += 1;
    }
    false
}

/// Checks the conditions of B1rc on the mirror `b` with the table `rc`.
pub fn rc_ok(b: &EmbedBody, rc: &EmbedRc) -> (r: bool)
    ensures
        r ==> spec_rc_ok(*b, *rc),
{
    let nl = b.nl;
    if rc.root.len() != nl || rc.handle.len() != nl || rc.through.len() != b.nodes.len() {
        return false;
    }
    let mut h: usize = 0;
    while h < nl
        invariant
            h <= nl,
            nl == b.nl,
            rc.root@.len() == nl,
            rc.handle@.len() == nl,
            forall|h2: int|
                0 <= h2 < h && #[trigger] rc.handle@[h2] is Some ==> !rc.root@[h2] && rc.handle@[h2]->0 < nl
                    && rc.root@[rc.handle@[h2]->0 as int],
        decreases nl - h,
    {
        if let Some(r) = rc.handle[h] {
            if rc.root[h] || r >= nl || !rc.root[r] {
                return false;
            }
        }
        h += 1;
    }
    let mut n: usize = 0;
    while n < b.nodes.len()
        invariant
            n <= b.nodes@.len(),
            nl == b.nl,
            rc.through@.len() == b.nodes@.len(),
            forall|n2: int| 0 <= n2 < n ==> #[trigger] spec_rc_node(*b, *rc, n2),
        decreases b.nodes@.len() - n,
    {
        let i = &b.nodes[n].instr;
        let ok = match rc.through[n] {
            Some(h) => {
                if h < rc.handle.len() && rc.handle[h].is_some() {
                    match i {
                        EmbedInstr::BorrowPath { dst, x, .. } => match rc.handle[h] {
                            Some(r) => *x == r && has_handle(b, *dst, h),
                            None => false,
                        },
                        _ => false,
                    }
                } else {
                    false
                }
            },
            None => plain(rc, i, nl) && no_cell(b, rc, i),
        };
        if !ok {
            return false;
        }
        n += 1;
    }
    true
}

} // verus!

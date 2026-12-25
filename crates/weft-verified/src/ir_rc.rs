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
//! [`rc_moves_ok`] checks the moves of the handles on the rows of the facts
//! (`spec_rc_moves_ok`): a node that moves a handle that the body borrows
//! through must be a `Call` of the mirror with a mutable argument that is a
//! reference to the handle itself (`spec_cell_call`). B1rc can take the
//! object away from the handle at that call (`fp_handle`).
//!
//! `proofs/link` includes this file (`proofs/link/src/rc_link.rs`). The
//! theorem there (`thm_ir_rc_no_ub`) gives: if `embed_errors`, `accepts`
//! and `rc_ok` pass, no run of the mirror with shared `rc` objects has UB.

// The Verus code compares lengths in the form that the specs use.
#![allow(clippy::len_zero, clippy::needless_range_loop)]

use crate::copies::FactRows;
use crate::ir_embed::{caps_of, EmbedBody, EmbedGroup, EmbedInstr};
use crate::ir_refine::Refinement;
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

/// A call or a run with a result has no mutable argument with the root
/// group of a handle (for a run, its captured references).
pub open spec fn spec_no_cell(b: EmbedBody, rc: EmbedRc, i: EmbedInstr) -> bool {
    match i {
        EmbedInstr::CallRet { args, .. } => spec_args_no_cell(b, rc, args@),
        EmbedInstr::InvokeRet { clo, .. } => spec_args_no_cell(b, rc, crate::ir_embed::spec_caps(b.clos@, clo)),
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
        EmbedInstr::InvokeRet { clo, .. } => {
            let caps = caps_of(b.clos.as_slice(), *clo);
            args_no_cell(b, rc, caps.as_slice())
        },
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

// ---------------------------------------------------------------------------
// Moves of a handle
// ---------------------------------------------------------------------------

/// The body borrows through handle `h` at some node.
pub open spec fn spec_borrowed(rc: EmbedRc, h: usize) -> bool {
    exists|n: int| 0 <= n < rc.through@.len() && #[trigger] rc.through@[n] == Some(h)
}

/// Node `n` of the facts is a node of the body.
pub open spec fn spec_in_body(map: Refinement, n: usize) -> bool {
    n < map.node_of@.len() && map.node_of@[n as int] is Some
}

/// Place `p` of the rows is below the root of a handle that the body
/// borrows through.
pub open spec fn spec_held_place(rows: FactRows, rc: EmbedRc, p: usize) -> bool {
    p < rows.places@.len() && spec_borrowed(rc, rows.places@[p as int].root)
}

/// Variable `w` of the mirror is a reference to handle `h` itself: its one
/// group is the root group of `h` (not a wildcard group).
pub open spec fn spec_cell_arg(b: EmbedBody, w: usize, h: usize) -> bool {
    &&& w < b.groups@.len()
    &&& b.groups@[w as int]@.len() == 1
    &&& b.groups@[w as int]@[0].root == h
    &&& b.groups@[w as int]@[0].path@.len() == 0
    &&& !b.groups@[w as int]@[0].wild
}

/// The mirror node of node `n` of the facts is a `Call` with a mutable
/// argument that is a reference to handle `h` itself. B1rc can take the
/// object away from `h` at that call (`fp_handle`).
pub open spec fn spec_cell_call(b: EmbedBody, map: Refinement, n: usize, h: usize) -> bool {
    &&& spec_in_body(map, n)
    &&& map.node_of@[n as int]->0 < b.nodes@.len()
    &&& match b.nodes@[map.node_of@[n as int]->0 as int].instr {
        EmbedInstr::Call { args } => exists|k: int|
            0 <= k < args@.len() && (#[trigger] args@[k]).1 && spec_cell_arg(b, args@[k].0, h),
        _ => false,
    }
}

/// A node of the body moves the value of a handle that the body borrows
/// through: `moved_at(V, P)` with `owner(Rt, V)` at the root of the handle,
/// or `moved_part(M, P)` with `M` below that root. A move at a call with a
/// mutable argument that is a reference to the handle itself
/// (`spec_cell_call`) is not such a move: B1rc takes the object away there.
pub open spec fn spec_moves_handle(b: EmbedBody, rows: FactRows, map: Refinement, rc: EmbedRc) -> bool {
    ||| exists|i: int, j: int|
        0 <= i < rows.moved_at@.len() && 0 <= j < rows.owner@.len() && spec_in_body(map, (#[trigger] rows.moved_at@[i]).1)
            && (#[trigger] rows.owner@[j]).1 == rows.moved_at@[i].0 && spec_held_place(rows, rc, rows.owner@[j].0)
            && !spec_cell_call(b, map, rows.moved_at@[i].1, rows.places@[rows.owner@[j].0 as int].root)
    ||| exists|i: int|
        0 <= i < rows.moved_part@.len() && spec_in_body(map, (#[trigger] rows.moved_part@[i]).1) && spec_held_place(
            rows,
            rc,
            rows.moved_part@[i].0,
        ) && !spec_cell_call(b, map, rows.moved_part@[i].1, rows.places@[rows.moved_part@[i].0 as int].root)
}

/// B1rc has no move of a handle: a handle keeps its object until a `Free`
/// of it or a call that changes its root group (`fp_handle`). The body must
/// not move a handle that it borrows through, except at a call with a
/// mutable argument that is a reference to the handle itself. Else the run
/// of B1rc keeps an object that the program frees.
pub open spec fn spec_rc_moves_ok(b: EmbedBody, rows: FactRows, map: Refinement, rc: EmbedRc) -> bool {
    !spec_moves_handle(b, rows, map, rc)
}

/// The handles that the body borrows through, as flags below `len`; `None`
/// if a borrow names a handle at or above `len`.
fn borrowed_flags(rc: &EmbedRc, len: usize) -> (r: Option<Vec<bool>>)
    ensures
        r matches Some(b) ==> b@.len() == len && forall|h: usize| #[trigger] spec_borrowed(*rc, h) ==> h < len && b@[h as int],
{
    let mut b: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < len
        invariant
            k <= len,
            b@.len() == k,
            forall|i: int| 0 <= i < k ==> !b@[i],
        decreases len - k,
    {
        b.push(false);
        k += 1;
    }
    let mut n: usize = 0;
    while n < rc.through.len()
        invariant
            n <= rc.through@.len(),
            b@.len() == len,
            forall|n2: int| 0 <= n2 < n && #[trigger] rc.through@[n2] is Some ==> rc.through@[n2]->0 < len && b@[rc.through@[n2]->0 as int],
        decreases rc.through@.len() - n,
    {
        if let Some(h) = rc.through[n] {
            if h >= len {
                return None;
            }
            b.set(h, true);
        }
        n += 1;
    }
    assert forall|h: usize| #[trigger] spec_borrowed(*rc, h) implies h < len && b@[h as int] by {
        let n2 = choose|n2: int| 0 <= n2 < rc.through@.len() && #[trigger] rc.through@[n2] == Some(h);
        assert(rc.through@[n2] is Some);
    }
    Some(b)
}

/// True if place `p` is a place of the rows whose root has no flag in `b`.
fn free_place(rows: &FactRows, b: &[bool], p: usize) -> (r: bool)
    ensures
        r ==> p < rows.places@.len() && (rows.places@[p as int].root >= b@.len() || !b@[rows.places@[p as int].root as int]),
{
    p < rows.places.len() && {
        let root = rows.places[p].root;
        root >= b.len() || !b[root]
    }
}

/// True if node `n` of the facts is a node of the body.
fn in_body(map: &Refinement, n: usize) -> (r: bool)
    ensures
        r == spec_in_body(*map, n),
{
    n < map.node_of.len() && map.node_of[n].is_some()
}

/// True if variable `w` of the mirror is a reference to handle `h` itself.
fn cell_arg(b: &EmbedBody, w: usize, h: usize) -> (r: bool)
    ensures
        r == spec_cell_arg(*b, w, h),
{
    w < b.groups.len() && b.groups[w].len() == 1 && b.groups[w][0].root == h && b.groups[w][0].path.len() == 0
        && !b.groups[w][0].wild
}

/// True if the mirror node of node `n` of the facts is a `Call` with a
/// mutable argument that is a reference to handle `h` itself.
fn cell_call(b: &EmbedBody, map: &Refinement, n: usize, h: usize) -> (r: bool)
    ensures
        r == spec_cell_call(*b, *map, n, h),
{
    if !in_body(map, n) {
        return false;
    }
    let Some(m) = map.node_of[n] else {
        return false;
    };
    if m >= b.nodes.len() {
        return false;
    }
    match &b.nodes[m].instr {
        EmbedInstr::Call { args } => {
            let mut k: usize = 0;
            while k < args.len()
                invariant
                    k <= args@.len(),
                    spec_in_body(*map, n),
                    map.node_of@[n as int] == Some(m),
                    m < b.nodes@.len(),
                    b.nodes@[m as int].instr == (EmbedInstr::Call { args: *args }),
                    forall|k2: int| 0 <= k2 < k ==> !((#[trigger] args@[k2]).1 && spec_cell_arg(*b, args@[k2].0, h)),
                decreases args@.len() - k,
            {
                if args[k].1 && cell_arg(b, args[k].0, h) {
                    assert(map.node_of@[n as int]->0 == m);
                    assert(b.nodes@[m as int].instr == EmbedInstr::Call { args: *args });
                    assert(args@[k as int].1 && spec_cell_arg(*b, args@[k as int].0, h));
                    let ghost a = b.nodes@[m as int].instr->Call_args;
                    assert(a == *args);
                    assert(a@[k as int].1 && spec_cell_arg(*b, a@[k as int].0, h));
                    assert(exists|k2: int| 0 <= k2 < a@.len() && (#[trigger] a@[k2]).1 && spec_cell_arg(*b, a@[k2].0, h));
                    return true;
                }
                k += 1;
            }
            assert(!exists|k2: int| 0 <= k2 < args@.len() && (#[trigger] args@[k2]).1 && spec_cell_arg(*b, args@[k2].0, h));
            false
        },
        _ => false,
    }
}

/// Checks the moves of the handles (`spec_rc_moves_ok`).
///
/// No node of the body may move a handle that the body borrows through,
/// except at a call with a mutable argument that is a reference to the
/// handle itself. The check reads the mirror `m`, the rows of the facts and
/// the map of the body.
pub fn rc_moves_ok(m: &EmbedBody, rows: &FactRows, map: &Refinement, rc: &EmbedRc) -> (r: bool)
    ensures
        r ==> spec_rc_moves_ok(*m, *rows, *map, *rc),
{
    let Some(b) = borrowed_flags(rc, rows.roots) else {
        return false;
    };
    // The variables that a place below a borrowed handle root owns: only a
    // move of such a variable needs the scan of the owners below.
    let mut held: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < rows.vars
        invariant
            k <= rows.vars,
            held@.len() == k,
        decreases rows.vars - k,
    {
        held.push(false);
        k += 1;
    }
    let mut j: usize = 0;
    while j < rows.owner.len()
        invariant
            j <= rows.owner@.len(),
            held@.len() == rows.vars,
            b@.len() == rows.roots,
            forall|h: usize| #[trigger] spec_borrowed(*rc, h) ==> h < b@.len() && b@[h as int],
            forall|j2: int|
                0 <= j2 < j && spec_held_place(*rows, *rc, (#[trigger] rows.owner@[j2]).0) ==> rows.owner@[j2].1 < held@.len()
                    && held@[rows.owner@[j2].1 as int],
        decreases rows.owner@.len() - j,
    {
        let (rt, v) = rows.owner[j];
        if !free_place(rows, b.as_slice(), rt) {
            if v >= held.len() {
                return false;
            }
            held.set(v, true);
        }
        j += 1;
    }
    let mut i: usize = 0;
    while i < rows.moved_at.len()
        invariant
            i <= rows.moved_at@.len(),
            b@.len() == rows.roots,
            held@.len() == rows.vars,
            forall|h: usize| #[trigger] spec_borrowed(*rc, h) ==> h < b@.len() && b@[h as int],
            forall|j2: int|
                0 <= j2 < rows.owner@.len() && spec_held_place(*rows, *rc, (#[trigger] rows.owner@[j2]).0) ==> rows.owner@[j2].1 < held@.len()
                    && held@[rows.owner@[j2].1 as int],
            forall|i2: int, j2: int|
                0 <= i2 < i && 0 <= j2 < rows.owner@.len() && spec_in_body(*map, (#[trigger] rows.moved_at@[i2]).1)
                    && (#[trigger] rows.owner@[j2]).1 == rows.moved_at@[i2].0 && spec_held_place(*rows, *rc, rows.owner@[j2].0)
                    ==> spec_cell_call(*m, *map, rows.moved_at@[i2].1, rows.places@[rows.owner@[j2].0 as int].root),
        decreases rows.moved_at@.len() - i,
    {
        let (v, n) = rows.moved_at[i];
        if in_body(map, n) && v < held.len() && held[v] {
            let mut j: usize = 0;
            while j < rows.owner.len()
                invariant
                    i < rows.moved_at@.len(),
                    j <= rows.owner@.len(),
                    (v, n) == rows.moved_at@[i as int],
                    spec_in_body(*map, n),
                    b@.len() == rows.roots,
                    held@.len() == rows.vars,
                    forall|h: usize| #[trigger] spec_borrowed(*rc, h) ==> h < b@.len() && b@[h as int],
                    forall|j2: int|
                        0 <= j2 < rows.owner@.len() && spec_held_place(*rows, *rc, (#[trigger] rows.owner@[j2]).0) ==> rows.owner@[j2].1 < held@.len()
                            && held@[rows.owner@[j2].1 as int],
                    forall|j2: int|
                        0 <= j2 < j && (#[trigger] rows.owner@[j2]).1 == v && spec_held_place(*rows, *rc, rows.owner@[j2].0)
                            ==> spec_cell_call(*m, *map, n, rows.places@[rows.owner@[j2].0 as int].root),
                decreases rows.owner@.len() - j,
            {
                let (rt, w) = rows.owner[j];
                if w == v && !free_place(rows, b.as_slice(), rt) && (rt >= rows.places.len() || !cell_call(
                    m,
                    map,
                    n,
                    rows.places[rt].root,
                )) {
                    return false;
                }
                j += 1;
            }
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < rows.moved_part.len()
        invariant
            i <= rows.moved_part@.len(),
            b@.len() == rows.roots,
            forall|h: usize| #[trigger] spec_borrowed(*rc, h) ==> h < b@.len() && b@[h as int],
            forall|i2: int|
                0 <= i2 < i && spec_in_body(*map, (#[trigger] rows.moved_part@[i2]).1) && spec_held_place(*rows, *rc, rows.moved_part@[i2].0)
                    ==> spec_cell_call(*m, *map, rows.moved_part@[i2].1, rows.places@[rows.moved_part@[i2].0 as int].root),
        decreases rows.moved_part@.len() - i,
    {
        let (q, n) = rows.moved_part[i];
        if in_body(map, n) && !free_place(rows, b.as_slice(), q) && (q >= rows.places.len() || !cell_call(
            m,
            map,
            n,
            rows.places[q].root,
        )) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!

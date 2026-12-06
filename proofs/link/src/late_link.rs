//! # R-LATE: a `resume` of a captured continuation after the end of its clause
//!
//! `crates/weft-verified/src/kont_late.rs` has `late_quiet`, the decision of
//! rule R-LATE of the glue (`weft_sema::factgen::late`): each block on each
//! path of the clause body from the block of the make of the closure is
//! quiet. This file proves what the glue needs from it:
//!
//! * `lemma_path_reach`: each block of a run of the clause body from the
//!   start (a path along the successors) is in `spec_reach`.
//! * `thm_late_path_quiet`: if `spec_late_ok` holds, each block of such a
//!   run is quiet. So no code runs in the clause between the make and the
//!   exit of the clause frame.
//! * `late_resume_linked`: the exit of the clause frame (the verified
//!   `exit_clause`, which `exit_linked` of `lifecycle_link.rs` links to the
//!   model step of a return) ends the record. Then each resume of the record
//!   fails with `AlreadyDropped` and does not change it, also a resume by
//!   the closure after the clause.
//! * `thm_late_run`: the two together, for the result true of `late_quiet`.
//!
//! Limits: the quiet flags and the successors of the blocks come from the
//! glue, which is not verified; that a quiet terminator runs no code is an
//! argument about the interpreter. The effects model has no closure that
//! holds a continuation, so no model step stands for the failed resume:
//! the run stops there, and the weak facts of the `resume` node have more
//! paths than the run.

use vstd::prelude::*;
use crate::kont_late::*;
use crate::lifecycle::{Continuation, ContState, ContError};

verus! {

/// `path` is a run of the blocks from block `start`: each next block is a
/// successor of the block before it.
pub open spec fn path_ok(succ: Seq<Seq<usize>>, start: int, path: Seq<int>) -> bool {
    &&& path.len() > 0
    &&& path[0] == start
    &&& forall|i: int|
        0 <= i < path.len() - 1 ==> exists|k: int|
            0 <= k < succ[path[i]].len() && 0 <= path[i] < succ.len() && succ[path[i]][k]
                == #[trigger] path[i + 1]
}

/// Block `i` of a run from `start` is on a path of at most `i` edges.
pub proof fn lemma_path_reach(succ: Seq<Seq<usize>>, start: int, path: Seq<int>, i: int)
    requires
        path_ok(succ, start, path),
        0 <= i < path.len(),
    ensures
        spec_reach(succ, start, path[i], i as nat),
    decreases i,
{
    if i > 0 {
        lemma_path_reach(succ, start, path, i - 1);
        let j = i - 1;
        assert(0 <= j < path.len() - 1);
        let k = choose|k: int|
            0 <= k < succ[path[j]].len() && 0 <= path[j] < succ.len() && succ[path[j]][k]
                == #[trigger] path[j + 1];
        assert(spec_reach(succ, start, path[i], i as nat));
    }
}

/// With `spec_late_ok`, each block of a run of the clause body from the
/// block of the make is quiet.
pub proof fn thm_late_path_quiet(quiet: Seq<bool>, succ: Seq<Seq<usize>>, start: int, path: Seq<int>)
    requires
        spec_late_ok(quiet, succ, start),
        path_ok(succ, start, path),
        forall|i: int| 0 <= i < path.len() ==> 0 <= #[trigger] path[i] < quiet.len(),
    ensures
        forall|i: int| 0 <= i < path.len() ==> quiet[#[trigger] path[i]],
{
    assert forall|i: int| 0 <= i < path.len() implies quiet[#[trigger] path[i]] by {
        lemma_path_reach(succ, start, path, i);
    }
}

/// After the exit of the clause frame, a resume of the record fails and
/// does not change it.
pub fn late_resume_linked(k: &mut Continuation) -> (r: Result<(), ContError>)
    requires
        old(k).state == ContState::Dropped,
    ensures
        r == Err::<(), ContError>(ContError::AlreadyDropped),
        *final(k) == *old(k),
{
    k.resume()
}

/// R-LATE: if `late_quiet` gives true, each block of each run of the clause
/// body from the block of the make is quiet, and after the exit of the
/// clause frame a resume of its continuation fails. The run of the closure
/// stops at its `resume`.
pub fn thm_late_run(
    quiet: &[bool],
    succ: &[Vec<usize>],
    start: usize,
    Ghost(path): Ghost<Seq<int>>,
    k: &mut Continuation,
) -> (r: Option<Result<(), ContError>>)
    requires
        path_ok(succ_view(succ@), start as int, path),
        forall|i: int| 0 <= i < path.len() ==> 0 <= #[trigger] path[i] < quiet@.len(),
    ensures
        r is Some ==> forall|i: int| 0 <= i < path.len() ==> quiet@[#[trigger] path[i]],
        r is Some ==> r->0 == Err::<(), ContError>(ContError::AlreadyDropped),
        r is None ==> *final(k) == *old(k),
{
    if !late_quiet(quiet, succ, start) {
        return None;
    }
    proof {
        thm_late_path_quiet(quiet@, succ_view(succ@), start as int, path);
    }
    let _ = k.exit_clause();
    Some(late_resume_linked(k))
}

} // verus!

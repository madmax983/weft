//! The well-formed rules of the edges and exits of an IR body (`docs/ir.md`
//! 9.7, link step L0; track P stage P3, part 1: V1, V2, V3 and V7).
//!
//! The rules work on a small mirror of a body ([`WfBody`]): for each block,
//! its cleanup flag, its normal successors, its unwind successor and the
//! class of its terminator. `weft_ir::verify` makes the mirror and calls
//! [`edge_errors`]. The postcondition of [`edge_errors`] says that the
//! result is empty exactly when the spec `spec_edges_wf` holds, so the
//! verifier accepts a body only if the body has well-formed edges.
//!
//! The rules:
//!
//! - V1: the entry, the unwind exit and each successor are blocks of the
//!   body;
//! - V2: a normal edge stays on its side of the cleanup split, and an
//!   unwind edge goes to a cleanup block;
//! - V3: a cleanup block ends with `Goto` or `UnwindExit`;
//! - V7: only the unwind exit ends with `UnwindExit`, and the unwind exit
//!   ends with `Goto` or `UnwindExit`.
//!
//! The cell rules V4 to V6 are in `ir_cells` (part 2 of the stage), and V12
//! is in `ir_temps` (part 3).
//!
//! `proofs/link` includes this file. `proofs/verify-all.sh` verifies it.

use vstd::prelude::*;

verus! {

/// The class of a terminator, as the edge rules see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TermClass {
    /// `Goto`.
    Goto,
    /// `UnwindExit`.
    UnwindExit,
    /// Each other terminator.
    Other,
}

/// The mirror of one block.
#[derive(Debug)]
pub struct WfBlock {
    /// The block is on the cleanup side.
    pub cleanup: bool,
    /// The normal successors, in the order of the terminator.
    pub normal: Vec<usize>,
    /// The unwind successor, if the terminator has one.
    pub unwind: Option<usize>,
    /// The class of the terminator.
    pub term: TermClass,
}

/// The mirror of one body.
#[derive(Debug)]
pub struct WfBody {
    /// The entry block.
    pub entry: usize,
    /// The unwind exit block.
    pub unwind_exit: usize,
    /// The blocks.
    pub blocks: Vec<WfBlock>,
}

/// One broken edge rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeError {
    /// V1: block `to` is not a block of the body. `from` is the block of the
    /// edge, or `None` for the entry or the unwind exit.
    NoBlock {
        /// The block of the edge.
        from: Option<usize>,
        /// The missing block.
        to: usize,
    },
    /// V2: the edge from `at` to `to` breaks the cleanup split.
    CleanupEdge {
        /// The block of the edge.
        at: usize,
        /// The target of the edge.
        to: usize,
    },
    /// V3: cleanup block `at` ends with a terminator other than `Goto` or
    /// `UnwindExit`.
    CleanupTerm {
        /// The block.
        at: usize,
    },
    /// V7: `UnwindExit` is in a block that is not the unwind exit, or the
    /// unwind exit has another terminator.
    UnwindExit {
        /// The block.
        at: usize,
    },
}

/// The normal edge from block `i` to block `s` is well formed (V1, V2).
pub open spec fn spec_normal_ok(b: &WfBody, i: int, s: usize) -> bool {
    &&& (s as int) < b.blocks@.len()
    &&& b.blocks@[s as int].cleanup == b.blocks@[i].cleanup
}

/// The unwind edge of block `i` is well formed (V1, V2).
pub open spec fn spec_unwind_ok(b: &WfBody, i: int) -> bool {
    match b.blocks@[i].unwind {
        Some(u) => (u as int) < b.blocks@.len() && b.blocks@[u as int].cleanup,
        None => true,
    }
}

/// The terminator of block `i` is well formed (V3, V7).
pub open spec fn spec_term_ok(b: &WfBody, i: int) -> bool {
    let blk = b.blocks@[i];
    let is_exit = i == b.unwind_exit as int;
    match blk.term {
        TermClass::UnwindExit => is_exit,
        TermClass::Goto => true,
        TermClass::Other => !blk.cleanup && !is_exit,
    }
}

/// Block `i` is well formed.
pub open spec fn spec_block_ok(b: &WfBody, i: int) -> bool {
    &&& forall|j: int|
        0 <= j < b.blocks@[i].normal@.len() ==> #[trigger] spec_normal_ok(
            b,
            i,
            b.blocks@[i].normal@[j],
        )
    &&& spec_unwind_ok(b, i)
    &&& spec_term_ok(b, i)
}

/// The body has well-formed edges and exits: V1, V2, V3 and V7.
pub open spec fn spec_edges_wf(b: &WfBody) -> bool {
    &&& (b.entry as int) < b.blocks@.len()
    &&& (b.unwind_exit as int) < b.blocks@.len()
    &&& forall|i: int| 0 <= i < b.blocks@.len() ==> #[trigger] spec_block_ok(b, i)
}

/// The broken rules of block `i`, in the order of the edges.
fn block_errors(b: &WfBody, i: usize) -> (r: Vec<EdgeError>)
    requires
        i < b.blocks@.len(),
    ensures
        r@.len() == 0 <==> spec_block_ok(b, i as int),
{
    let mut out: Vec<EdgeError> = Vec::new();
    let blk = &b.blocks[i];
    let mut j: usize = 0;
    while j < blk.normal.len()
        invariant
            i < b.blocks@.len(),
            blk == b.blocks@[i as int],
            j <= blk.normal@.len(),
            out@.len() == 0 <==> forall|k: int|
                0 <= k < j ==> #[trigger] spec_normal_ok(b, i as int, blk.normal@[k]),
        decreases blk.normal.len() - j,
    {
        let s = blk.normal[j];
        if s >= b.blocks.len() {
            out.push(EdgeError::NoBlock { from: Some(i), to: s });
        } else if b.blocks[s].cleanup != blk.cleanup {
            out.push(EdgeError::CleanupEdge { at: i, to: s });
        }
        proof {
            if out@.len() == 0 {
                assert forall|k: int| 0 <= k < j + 1 implies #[trigger] spec_normal_ok(
                    b,
                    i as int,
                    blk.normal@[k],
                ) by {
                    if k == j as int {
                        assert(blk.normal@[k] == s);
                    }
                }
            } else {
                if !spec_normal_ok(b, i as int, s) {
                    assert(!spec_normal_ok(b, i as int, blk.normal@[j as int]));
                }
            }
        }
        j += 1;
    }
    if let Some(u) = blk.unwind {
        if u >= b.blocks.len() {
            out.push(EdgeError::NoBlock { from: Some(i), to: u });
        } else if !b.blocks[u].cleanup {
            out.push(EdgeError::CleanupEdge { at: i, to: u });
        }
    }
    let is_exit = i == b.unwind_exit;
    match blk.term {
        TermClass::UnwindExit => {
            if !is_exit {
                out.push(EdgeError::UnwindExit { at: i });
            }
        },
        TermClass::Goto => {},
        TermClass::Other => {
            if blk.cleanup {
                out.push(EdgeError::CleanupTerm { at: i });
            } else if is_exit {
                out.push(EdgeError::UnwindExit { at: i });
            }
        },
    }
    out
}

/// The broken edge rules of body `b` (V1, V2, V3, V7), in the order of the
/// checker: the entry, the unwind exit, then each block. The result is
/// empty exactly when the body has well-formed edges.
pub fn edge_errors(b: &WfBody) -> (r: Vec<EdgeError>)
    ensures
        r@.len() == 0 <==> spec_edges_wf(b),
{
    let n = b.blocks.len();
    let mut out: Vec<EdgeError> = Vec::new();
    if b.entry >= n {
        out.push(EdgeError::NoBlock { from: None, to: b.entry });
    }
    if b.unwind_exit >= n {
        out.push(EdgeError::NoBlock { from: None, to: b.unwind_exit });
    }
    let ghost head = out@.len() == 0;
    let mut i: usize = 0;
    while i < n
        invariant
            n == b.blocks@.len(),
            i <= n,
            head == ((b.entry as int) < n && (b.unwind_exit as int) < n),
            out@.len() == 0 <==> (head && forall|k: int|
                0 <= k < i ==> #[trigger] spec_block_ok(b, k)),
        decreases n - i,
    {
        let e = block_errors(b, i);
        let ghost before = out@.len() == 0;
        let mut k: usize = 0;
        while k < e.len()
            invariant
                k <= e@.len(),
                k > 0 ==> out@.len() > 0,
                k == 0 ==> (out@.len() == 0) == before,
            decreases e.len() - k,
        {
            out.push(e[k]);
            k += 1;
        }
        proof {
            assert(out@.len() == 0 <==> (before && e@.len() == 0));
            if out@.len() == 0 {
                assert forall|k: int| 0 <= k < i + 1 implies #[trigger] spec_block_ok(b, k) by {
                    if k == i as int {
                    }
                }
            }
        }
        i += 1;
    }
    out
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    fn blk(cleanup: bool, normal: Vec<usize>, unwind: Option<usize>, term: TermClass) -> WfBlock {
        WfBlock {
            cleanup,
            normal,
            unwind,
            term,
        }
    }

    fn good() -> WfBody {
        WfBody {
            entry: 0,
            unwind_exit: 2,
            blocks: vec![
                blk(false, vec![1], Some(2), TermClass::Other),
                blk(false, vec![], None, TermClass::Other),
                blk(true, vec![], None, TermClass::UnwindExit),
            ],
        }
    }

    #[test]
    fn a_well_formed_body_has_no_error() {
        assert!(edge_errors(&good()).is_empty());
    }

    #[test]
    fn each_broken_rule_is_reported() {
        let mut b = good();
        b.blocks[0].normal = vec![7];
        assert_eq!(
            edge_errors(&b),
            vec![EdgeError::NoBlock {
                from: Some(0),
                to: 7
            }]
        );
        let mut b = good();
        b.blocks[0].normal = vec![2];
        assert_eq!(
            edge_errors(&b),
            vec![EdgeError::CleanupEdge { at: 0, to: 2 }]
        );
        let mut b = good();
        b.blocks[0].unwind = Some(1);
        assert_eq!(
            edge_errors(&b),
            vec![EdgeError::CleanupEdge { at: 0, to: 1 }]
        );
        let mut b = good();
        b.blocks[2].term = TermClass::Other;
        assert_eq!(edge_errors(&b), vec![EdgeError::CleanupTerm { at: 2 }]);
        let mut b = good();
        b.blocks[1].term = TermClass::UnwindExit;
        assert_eq!(edge_errors(&b), vec![EdgeError::UnwindExit { at: 1 }]);
        let mut b = good();
        b.entry = 9;
        assert_eq!(
            edge_errors(&b),
            vec![EdgeError::NoBlock { from: None, to: 9 }]
        );
    }
}

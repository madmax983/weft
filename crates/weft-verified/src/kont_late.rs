//! Track P: a `resume` of a captured continuation after the end of its
//! clause (the rule R-LATE of `weft_sema::factgen`).
//!
//! A clause body can make a closure that captures the continuation of the
//! clause (a `Kont` capture). If the closure leaves the clause and runs
//! after the clause ends, its `resume` fails at run time: the clause frame
//! ends the continuation record when it leaves the stack
//! (`lifecycle::Continuation::exit_clause`), and a resume of an ended record
//! fails (`Continuation::resume`). The run stops there.
//!
//! The run can come before the end of the clause only if code runs in the
//! clause after the make of the closure. [`late_quiet`] decides the
//! condition on a mirror of the clause body: each block on a path from the
//! block of the make has a quiet terminator. A quiet terminator runs no code
//! (no call of a function value, no perform, no `resume`, no task and no
//! handler; the glue marks the terminators). Thus no other code runs
//! between the make and the end of the clause, and the scheduler switches
//! no task there (a quiet terminator does not wait).
//!
//! The postcondition gives the soundness direction: a true result means
//! that each block on each path from the start is quiet (`spec_late_ok`).
//! A false result keeps the body out of the proofs.
//!
//! `crates/weft-sema/src/factgen/mod.rs` (`late_konts`) calls [`late_quiet`].
//! `proofs/link` includes this file (`src/late_link.rs`).

use vstd::prelude::*;

verus! {

/// The successors of the blocks are in range.
pub open spec fn spec_succ_ok(succ: Seq<Seq<usize>>) -> bool {
    forall|i: int, k: int|
        0 <= i < succ.len() && 0 <= k < succ[i].len() ==> (#[trigger] succ[i][k]) < succ.len()
}

/// Block `j` is on a path of at most `n` edges from block `start`.
pub open spec fn spec_reach(succ: Seq<Seq<usize>>, start: int, j: int, n: nat) -> bool
    decreases n,
{
    if n == 0 {
        j == start
    } else {
        spec_reach(succ, start, j, (n - 1) as nat) || exists|i: int, k: int|
            0 <= i < succ.len() && 0 <= k < succ[i].len() && succ[i][k] == j && spec_reach(
                succ,
                start,
                i,
                (n - 1) as nat,
            )
    }
}

/// Each block on each path from block `start` is quiet.
pub open spec fn spec_late_ok(quiet: Seq<bool>, succ: Seq<Seq<usize>>, start: int) -> bool {
    forall|j: int, n: nat|
        0 <= j < quiet.len() && #[trigger] spec_reach(succ, start, j, n) ==> quiet[j]
}

/// The successors as sequences.
pub open spec fn succ_view(succ: Seq<Vec<usize>>) -> Seq<Seq<usize>> {
    Seq::new(succ.len(), |i: int| succ[i]@)
}

/// A set `seen` that holds `start` and the successors of each block in it
/// holds each block on each path from `start`.
pub proof fn lemma_closed_reach(succ: Seq<Seq<usize>>, seen: Seq<bool>, start: int, j: int, n: nat)
    requires
        seen.len() == succ.len(),
        0 <= start < seen.len(),
        seen[start],
        spec_succ_ok(succ),
        forall|i: int, k: int|
            0 <= i < succ.len() && 0 <= k < succ[i].len() && seen[i] ==> seen[
                #[trigger] succ[i][k] as int],
        0 <= j < seen.len(),
        spec_reach(succ, start, j, n),
    ensures
        seen[j],
    decreases n,
{
    if n > 0 {
        if spec_reach(succ, start, j, (n - 1) as nat) {
            lemma_closed_reach(succ, seen, start, j, (n - 1) as nat);
        } else {
            let (i, k) = choose|i: int, k: int|
                0 <= i < succ.len() && 0 <= k < succ[i].len() && succ[i][k] == j && spec_reach(
                    succ,
                    start,
                    i,
                    (n - 1) as nat,
                );
            lemma_closed_reach(succ, seen, start, i, (n - 1) as nat);
        }
    }
}

/// True only if each block on each path from `start` is quiet.
///
/// The spec is `spec_late_ok`. `quiet[i]` is the flag of block `i`, and
/// `succ[i]` its successors. False if `start` or a successor is out of
/// range, or if the lists have different lengths.
pub fn late_quiet(quiet: &[bool], succ: &[Vec<usize>], start: usize) -> (r: bool)
    ensures
        r ==> quiet@.len() == succ@.len() && start < quiet@.len() && spec_succ_ok(
            succ_view(succ@),
        ) && spec_late_ok(quiet@, succ_view(succ@), start as int),
{
    let n = quiet.len();
    if succ.len() != n || start >= n {
        return false;
    }
    let ghost sv = succ_view(succ@);
    // The successors are in range.
    let mut i = 0;
    while i < n
        invariant
            n == quiet@.len() == succ@.len(),
            sv == succ_view(succ@),
            0 <= i <= n,
            forall|a: int, k: int|
                0 <= a < i && 0 <= k < sv[a].len() ==> (#[trigger] sv[a][k]) < n,
        decreases n - i,
    {
        let row = &succ[i];
        let mut k = 0;
        while k < row.len()
            invariant
                n == quiet@.len() == succ@.len(),
                sv == succ_view(succ@),
                0 <= i < n,
                row@ == sv[i as int],
                0 <= k <= row.len(),
                forall|a: int, b: int|
                    0 <= a < i && 0 <= b < sv[a].len() ==> (#[trigger] sv[a][b]) < n,
                forall|b: int| 0 <= b < k ==> (#[trigger] sv[i as int][b]) < n,
            decreases row.len() - k,
        {
            if row[k] >= n {
                return false;
            }
            k += 1;
        }
        i += 1;
    }
    assert(spec_succ_ok(sv));
    // The blocks that the walk sees: `n` rounds from `start`.
    let mut seen: Vec<bool> = Vec::new();
    let mut i = 0;
    while i < n
        invariant
            0 <= i <= n,
            seen@.len() == i,
            forall|a: int| 0 <= a < i ==> seen@[a] == (a == start as int),
        decreases n - i,
    {
        seen.push(i == start);
        i += 1;
    }
    let mut round = 0;
    while round < n
        invariant
            n == quiet@.len() == succ@.len(),
            sv == succ_view(succ@),
            spec_succ_ok(sv),
            seen@.len() == n,
            start < n,
            seen@[start as int],
            0 <= round <= n,
        decreases n - round,
    {
        let mut i = 0;
        while i < n
            invariant
                n == quiet@.len() == succ@.len(),
                sv == succ_view(succ@),
                spec_succ_ok(sv),
                seen@.len() == n,
                start < n,
                seen@[start as int],
                0 <= i <= n,
            decreases n - i,
        {
            if seen[i] {
                let row = &succ[i];
                let mut k = 0;
                while k < row.len()
                    invariant
                        n == quiet@.len() == succ@.len(),
                        sv == succ_view(succ@),
                        spec_succ_ok(sv),
                        0 <= i < n,
                        row@ == sv[i as int],
                        seen@.len() == n,
                        start < n,
                        seen@[start as int],
                        0 <= k <= row.len(),
                    decreases row.len() - k,
                {
                    let t = row[k];
                    assert(sv[i as int][k as int] == t);
                    seen.set(t, true);
                    k += 1;
                }
            }
            i += 1;
        }
        round += 1;
    }
    // The check: the seen blocks are quiet and closed under the successors.
    let mut i = 0;
    while i < n
        invariant
            n == quiet@.len() == succ@.len(),
            sv == succ_view(succ@),
            spec_succ_ok(sv),
            seen@.len() == n,
            0 <= i <= n,
            forall|a: int| 0 <= a < i && #[trigger] seen@[a] ==> quiet@[a],
            forall|a: int, k: int|
                0 <= a < i && 0 <= k < sv[a].len() && seen@[a] ==> seen@[#[trigger] sv[a][k] as int],
        decreases n - i,
    {
        if seen[i] {
            if !quiet[i] {
                return false;
            }
            let row = &succ[i];
            let mut k = 0;
            while k < row.len()
                invariant
                    n == quiet@.len() == succ@.len(),
                    sv == succ_view(succ@),
                    spec_succ_ok(sv),
                    seen@.len() == n,
                    0 <= i < n,
                    seen@[i as int],
                    quiet@[i as int],
                    row@ == sv[i as int],
                    0 <= k <= row.len(),
                    forall|a: int| 0 <= a < i && #[trigger] seen@[a] ==> quiet@[a],
                    forall|a: int, b: int|
                        0 <= a < i && 0 <= b < sv[a].len() && seen@[a] ==> seen@[#[trigger] sv[a][b] as int],
                    forall|b: int| 0 <= b < k ==> seen@[#[trigger] sv[i as int][b] as int],
                decreases row.len() - k,
            {
                let t = row[k];
                if !seen[t] {
                    return false;
                }
                k += 1;
            }
        }
        i += 1;
    }
    proof {
        assert forall|j: int, m: nat|
            0 <= j < quiet@.len() && #[trigger] spec_reach(sv, start as int, j, m) implies quiet@[j] by {
            lemma_closed_reach(sv, seen@, start as int, j, m);
        }
    }
    true
}

} // verus!

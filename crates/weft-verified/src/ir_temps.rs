//! The rules of the temporaries and of the frame end of an IR body
//! (`docs/ir.md` 9.7, link step L0; track P stage P3, part 3: V12).
//!
//! The rules work on a small mirror of a body ([`TempBody`]): which locals
//! are temporaries, the locals of the `Live` statements of each block, and,
//! for each block that ends with `Return`, the kind of each statement
//! ([`EndOp`]). [`temp_errors`] gives the broken rules. Its postcondition
//! says that the result is empty exactly when `spec_temps_ok` holds:
//!
//! - each temporary has exactly one `Live` in the body;
//! - in a block that ends with `Return`, each statement after the end of a
//!   parameter, the capability or the continuation is also such an end.
//!
//! The other part of V12 (a `Dead` of a temporary on each path to an exit)
//! is V6: see `ir_cells`.
//!
//! `proofs/link` includes this file. `proofs/verify-all.sh` verifies it.

use vstd::prelude::*;

verus! {

/// The kind of one statement of a block that ends with `Return`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EndOp {
    /// The end (`Dead`) of a parameter, the capability or the continuation.
    Param,
    /// Each other statement, with the local that it names first, if any.
    Other(Option<usize>),
}

/// The mirror of one body for V12.
#[derive(Debug)]
pub struct TempBody {
    /// For each local: the local is a temporary.
    pub temp: Vec<bool>,
    /// For each block: the locals of its `Live` statements, in order.
    pub lives: Vec<Vec<usize>>,
    /// For each block that ends with `Return`: the kinds of its statements.
    pub ends: Vec<Option<Vec<EndOp>>>,
}

/// One broken rule of V12.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TempError {
    /// The temporary does not have exactly one `Live`. `block` is the block
    /// of its second `Live`, if it has one.
    TempLive {
        /// The temporary.
        local: usize,
        /// The block of the second `Live`.
        block: Option<usize>,
    },
    /// In block `at`, a statement that is not the end of a parameter comes
    /// after the end of one. `named` is the local that it names first.
    EndOrder {
        /// The block.
        at: usize,
        /// The local of the statement.
        named: Option<usize>,
    },
}

/// The number of times `l` is in `s`.
pub open spec fn spec_count(s: Seq<usize>, l: usize) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_count(s.drop_last(), l) + if s.last() == l {
            1nat
        } else {
            0nat
        }
    }
}

/// The number of `Live` statements of local `l` in the blocks `bl`.
pub open spec fn spec_lives(bl: Seq<Vec<usize>>, l: usize) -> nat
    decreases bl.len(),
{
    if bl.len() == 0 {
        0
    } else {
        spec_lives(bl.drop_last(), l) + spec_count(bl.last()@, l)
    }
}

/// The statements `e` of a block that ends with `Return` are in order: after
/// a `Param`, only `Param`.
pub open spec fn spec_end_ok(e: Seq<EndOp>) -> bool {
    forall|j: int, k: int|
        #![trigger e[j], e[k]]
        0 <= j < k < e.len() && e[j] == EndOp::Param ==> e[k] == EndOp::Param
}

/// The block `i` keeps the order of the frame end.
pub open spec fn spec_block_end_ok(b: &TempBody, i: int) -> bool {
    match b.ends@[i] {
        Some(e) => spec_end_ok(e@),
        None => true,
    }
}

/// The body keeps V12.
pub open spec fn spec_temps_ok(b: &TempBody) -> bool {
    &&& forall|l: int|
        0 <= l < b.temp@.len() && #[trigger] b.temp@[l] ==> spec_lives(b.lives@, l as usize) == 1
    &&& forall|i: int| 0 <= i < b.ends@.len() ==> #[trigger] spec_block_end_ok(b, i)
}

/// `x`, but at most 2.
pub open spec fn spec_clamp(x: nat) -> nat {
    if x > 2 {
        2
    } else {
        x
    }
}

/// One more `Live` before the clamp is one more after it, up to 2.
proof fn lemma_clamp_step(x: nat)
    ensures
        spec_clamp(x + 1) == if spec_clamp(x) < 2 {
            spec_clamp(x) + 1
        } else {
            2
        },
{
}

/// The counts of the `Live` statements of each local in the blocks before
/// block `i`, and in block `i` before statement `k`.
pub open spec fn spec_counted(bl: Seq<Vec<usize>>, l: usize, i: int, k: int) -> nat {
    spec_lives(bl.take(i), l) + spec_count(bl[i]@.take(k), l)
}

/// The broken rules of V12 in body `b`: first the temporaries, then the
/// order of the frame end of each block. The result is empty exactly when
/// the body keeps V12.
pub fn temp_errors(b: &TempBody) -> (r: Vec<TempError>)
    ensures
        r@.len() == 0 <==> spec_temps_ok(b),
{
    let n = b.temp.len();
    let mut out: Vec<TempError> = Vec::new();
    let mut counts: Vec<u8> = Vec::new();
    let mut second: Vec<Option<usize>> = Vec::new();
    let mut q: usize = 0;
    while q < n
        invariant
            q <= n,
            counts@.len() == q,
            second@.len() == q,
            forall|l: int| 0 <= l < q ==> #[trigger] counts@[l] == 0u8,
        decreases n - q,
    {
        counts.push(0);
        second.push(None);
        q += 1;
    }
    let ghost bl = b.lives@;
    let mut i: usize = 0;
    while i < b.lives.len()
        invariant
            n == b.temp@.len(),
            bl == b.lives@,
            i <= bl.len(),
            counts@.len() == n,
            second@.len() == n,
            forall|l: int|
                0 <= l < n ==> #[trigger] counts@[l] as nat == spec_clamp(
                    spec_lives(bl.take(i as int), l as usize),
                ),
        decreases b.lives.len() - i,
    {
        let lv = &b.lives[i];
        let mut k: usize = 0;
        while k < lv.len()
            invariant
                n == b.temp@.len(),
                bl == b.lives@,
                i < bl.len(),
                lv == bl[i as int],
                k <= lv@.len(),
                counts@.len() == n,
                second@.len() == n,
                forall|l: int|
                    0 <= l < n ==> #[trigger] counts@[l] as nat == spec_clamp(
                        spec_counted(bl, l as usize, i as int, k as int),
                    ),
            decreases lv.len() - k,
        {
            let l = lv[k];
            let ghost c0 = counts@;
            if l < n && counts[l] < 2 {
                let c = counts[l] + 1;
                counts.set(l, c);
                if c == 2 {
                    second.set(l, Some(i));
                }
            }
            proof {
                assert(lv@.take(k + 1).drop_last() =~= lv@.take(k as int));
                assert(lv@.take(k + 1).last() == l);
                assert forall|y: int| 0 <= y < n implies #[trigger] counts@[y] as nat == spec_clamp(
                    spec_counted(bl, y as usize, i as int, k + 1),
                ) by {
                    lemma_clamp_step(spec_counted(bl, y as usize, i as int, k as int));
                    assert(c0[y] as nat == spec_clamp(
                        spec_counted(bl, y as usize, i as int, k as int),
                    ));
                }
            }
            k += 1;
        }
        proof {
            assert(lv@.take(lv@.len() as int) =~= lv@);
            assert(bl.take(i + 1).drop_last() =~= bl.take(i as int));
            assert(bl.take(i + 1).last() == bl[i as int]);
        }
        i += 1;
    }
    proof {
        assert(bl.take(bl.len() as int) =~= bl);
    }
    let mut l: usize = 0;
    while l < n
        invariant
            n == b.temp@.len(),
            bl == b.lives@,
            l <= n,
            counts@.len() == n,
            second@.len() == n,
            forall|y: int| 0 <= y < n ==> #[trigger] counts@[y] as nat == spec_clamp(spec_lives(bl, y as usize)),
            out@.len() == 0 <==> forall|y: int|
                0 <= y < l && #[trigger] b.temp@[y] ==> spec_lives(bl, y as usize) == 1,
        decreases n - l,
    {
        if b.temp[l] && counts[l] != 1 {
            out.push(TempError::TempLive { local: l, block: second[l] });
        }
        proof {
            if out@.len() == 0 {
                assert forall|y: int| 0 <= y < l + 1 && #[trigger] b.temp@[y] implies spec_lives(
                    bl,
                    y as usize,
                ) == 1 by {
                    if y == l as int {
                        assert(counts@[y] as nat == spec_clamp(spec_lives(bl, y as usize)));
                    }
                }
            }
        }
        l += 1;
    }
    let ghost head = out@.len() == 0;
    let mut i: usize = 0;
    while i < b.ends.len()
        invariant
            i <= b.ends@.len(),
            out@.len() == 0 <==> (head && forall|y: int| 0 <= y < i ==> #[trigger] spec_block_end_ok(b, y)),
        decreases b.ends.len() - i,
    {
        if let Some(e) = &b.ends[i] {
            let ghost before = out@.len() == 0;
            let mut ended = false;
            let mut bad = false;
            let mut k: usize = 0;
            while k < e.len()
                invariant
                    k <= e@.len(),
                    ended <==> exists|j: int| 0 <= j < k && #[trigger] e@[j] == EndOp::Param,
                    bad ==> out@.len() > 0,
                    !bad ==> (out@.len() == 0) == before,
                    !bad <==> forall|j: int, m: int|
                        #![trigger e@[j], e@[m]]
                        0 <= j < m < k && e@[j] == EndOp::Param ==> e@[m] == EndOp::Param,
                decreases e.len() - k,
            {
                match e[k] {
                    EndOp::Param => {
                        ended = true;
                    },
                    EndOp::Other(local) => {
                        if ended && !bad {
                            out.push(TempError::EndOrder { at: i, named: local });
                            bad = true;
                        }
                    },
                }
                proof {
                    if !bad {
                        assert forall|j: int, m: int|
                            #![trigger e@[j], e@[m]]
                            0 <= j < m < k + 1 && e@[j] == EndOp::Param implies e@[m]
                                == EndOp::Param by {
                            if m == k as int && e@[m] != EndOp::Param {
                                assert(!ended);
                            }
                        }
                    } else if e@[k as int] != EndOp::Param && ended {
                        let j = choose|j: int| 0 <= j < k && #[trigger] e@[j] == EndOp::Param;
                        assert(e@[j] == EndOp::Param && e@[k as int] != EndOp::Param);
                    }
                }
                k += 1;
            }
            proof {
                assert(out@.len() == 0 <==> (before && spec_block_end_ok(b, i as int)));
            };
        }
        proof {
            if out@.len() == 0 {
                assert forall|y: int| 0 <= y < i + 1 implies #[trigger] spec_block_end_ok(b, y) by {}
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

    fn good() -> TempBody {
        TempBody {
            temp: vec![false, true, false],
            lives: vec![vec![1, 2], vec![]],
            ends: vec![
                None,
                Some(vec![EndOp::Other(Some(0)), EndOp::Param, EndOp::Param]),
            ],
        }
    }

    #[test]
    fn a_good_body_has_no_error() {
        assert!(temp_errors(&good()).is_empty());
    }

    #[test]
    fn a_temporary_with_no_live_or_two_is_an_error() {
        let mut b = good();
        b.lives[0] = vec![2];
        assert_eq!(
            temp_errors(&b),
            vec![TempError::TempLive {
                local: 1,
                block: None
            }]
        );
        let mut b = good();
        b.lives[1] = vec![1, 1];
        assert_eq!(
            temp_errors(&b),
            vec![TempError::TempLive {
                local: 1,
                block: Some(1)
            }]
        );
    }

    #[test]
    fn a_statement_after_the_end_of_a_parameter_is_an_error() {
        let mut b = good();
        b.ends[1] = Some(vec![
            EndOp::Param,
            EndOp::Other(Some(2)),
            EndOp::Other(None),
        ]);
        assert_eq!(
            temp_errors(&b),
            vec![TempError::EndOrder {
                at: 1,
                named: Some(2)
            }]
        );
    }
}

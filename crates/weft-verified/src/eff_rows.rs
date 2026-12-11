//! L5 (track P gap 8): the effect-row checks of the checker.
//!
//! A unit is a body or a function value. Its row is the set of effects that
//! the code around it serves: the effects that a signature states (W0702),
//! the effects that the row of a parameter type or of a receiving position
//! allows (W0705), or the effects of the root handlers of the runtime for a
//! body that the runtime starts (W0805, W0803). The performs of the unit are
//! the effects that leave it (`escapes_at`, `fn_arg_effect`,
//! `fn_flow_effect`). Effects are numbers here: the checker gives each
//! effect identity a number.
//!
//! [`row_outside`] gives the indexes of the performs whose effect is not in
//! the row. Its postcondition is exact: the result is `spec_outside`, the
//! indexes in their order. [`started_check`] gives the two results of a
//! body that the runtime starts: the performs whose effect is not a standard
//! effect (W0805), and, with no runtime, the performs of a standard effect
//! (W0803). Both results are empty exactly when `spec_row_ok` holds for the
//! row of the runtime (`spec_runtime_row`).
//!
//! `spec_row_ok(row, performs)` says that each perform has its effect in the
//! row. `proofs/link/src/rows_link.rs` builds a mirror of the unit (the
//! harness handles each effect of the row, and the unit performs each
//! effect) and proves that `spec_row_ok` holds exactly when the mirror
//! keeps the rules of the effects checker. Then E1 (effect safety) and E4
//! (lexical resolution) of `proofs/effects` hold for the mirror.
//!
//! `eff_names::effect_rules` calls these functions for W0702, W0805 and
//! W0803, on the numbers of the effect names (two numbers are equal exactly
//! when the names are equal). It decides W0705 on the facts `(P, I, E)`
//! directly (`eff_names::outside3`): no fact of a key `(P, I)` is outside
//! exactly when each perform of the key has its effect in the row of the
//! key. `proofs/link` includes this file.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The spec
// ---------------------------------------------------------------------------

/// Each perform has its effect in the row.
pub open spec fn spec_row_ok(row: Seq<usize>, performs: Seq<usize>) -> bool {
    forall|j: int| 0 <= j < performs.len() ==> row.contains(#[trigger] performs[j])
}

/// The indexes below `n` of the performs whose effect is not in the row, in
/// their order.
pub open spec fn spec_outside_upto(row: Seq<usize>, performs: Seq<usize>, n: int) -> Seq<usize>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if !row.contains(performs[n - 1]) {
        spec_outside_upto(row, performs, n - 1).push((n - 1) as usize)
    } else {
        spec_outside_upto(row, performs, n - 1)
    }
}

/// The indexes of the performs whose effect is not in the row, in their order.
pub open spec fn spec_outside(row: Seq<usize>, performs: Seq<usize>) -> Seq<usize> {
    spec_outside_upto(row, performs, performs.len() as int)
}

/// The indexes below `n` of the performs whose effect is in the row, in
/// their order.
pub open spec fn spec_inside_upto(row: Seq<usize>, performs: Seq<usize>, n: int) -> Seq<usize>
    decreases n,
{
    if n <= 0 {
        Seq::empty()
    } else if row.contains(performs[n - 1]) {
        spec_inside_upto(row, performs, n - 1).push((n - 1) as usize)
    } else {
        spec_inside_upto(row, performs, n - 1)
    }
}

/// The indexes of the performs whose effect is in the row, in their order.
pub open spec fn spec_inside(row: Seq<usize>, performs: Seq<usize>) -> Seq<usize> {
    spec_inside_upto(row, performs, performs.len() as int)
}

/// The row of the runtime for a body that it starts: the standard effects,
/// or no effect if the program has no runtime.
pub open spec fn spec_runtime_row(std_row: Seq<usize>, no_runtime: bool) -> Seq<usize> {
    if no_runtime {
        Seq::empty()
    } else {
        std_row
    }
}

/// W0805 of a body that the runtime starts: the performs whose effect is
/// not a standard effect (`unhandled_effect`).
pub open spec fn spec_unhandled(std_row: Seq<usize>, performs: Seq<usize>) -> Seq<usize> {
    spec_outside(std_row, performs)
}

/// W0803 of a body that the runtime starts: with no runtime, the performs
/// of a standard effect (`embedded_effect`).
pub open spec fn spec_embedded(std_row: Seq<usize>, no_runtime: bool, performs: Seq<usize>) -> Seq<usize> {
    if no_runtime {
        spec_inside(std_row, performs)
    } else {
        Seq::empty()
    }
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// The members of `spec_outside_upto`: exactly the indexes below `n` whose
/// effect is not in the row. Also each member of `spec_inside_upto` is an
/// index below `n` whose effect is in the row, and the two lengths add up to `n`.
pub proof fn lemma_upto(row: Seq<usize>, performs: Seq<usize>, n: int)
    requires
        0 <= n <= performs.len(),
        performs.len() < usize::MAX,
    ensures
        forall|j: int|
            0 <= j < n ==> (spec_outside_upto(row, performs, n).contains(j as usize) <==> !row.contains(
                #[trigger] performs[j],
            )),
        forall|k: int|
            0 <= k < spec_outside_upto(row, performs, n).len() ==> #[trigger] spec_outside_upto(
                row,
                performs,
                n,
            )[k] < n,
        forall|j: int|
            0 <= j < n ==> (spec_inside_upto(row, performs, n).contains(j as usize) <==> row.contains(
                #[trigger] performs[j],
            )),
        forall|k: int|
            0 <= k < spec_inside_upto(row, performs, n).len() ==> #[trigger] spec_inside_upto(
                row,
                performs,
                n,
            )[k] < n,
        spec_outside_upto(row, performs, n).len() + spec_inside_upto(row, performs, n).len() == n,
    decreases n,
{
    if n > 0 {
        lemma_upto(row, performs, n - 1);
        let o = spec_outside_upto(row, performs, n);
        let o1 = spec_outside_upto(row, performs, n - 1);
        let i = spec_inside_upto(row, performs, n);
        let i1 = spec_inside_upto(row, performs, n - 1);
        if !row.contains(performs[n - 1]) {
            assert(o == o1.push((n - 1) as usize));
            assert(i == i1);
            assert(o[o.len() - 1] == (n - 1) as usize);
            assert forall|j: int| 0 <= j < n implies (o.contains(j as usize) <==> !row.contains(
                #[trigger] performs[j],
            )) by {
                if j < n - 1 {
                    if o.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < o.len() && o[k] == j as usize;
                        if k < o1.len() {
                            assert(o1[k] == o[k]);
                        }
                    }
                    if o1.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < o1.len() && o1[k] == j as usize;
                        assert(o[k] == o1[k]);
                    }
                }
            }
            assert forall|k: int| 0 <= k < o.len() implies #[trigger] o[k] < n by {
                if k < o1.len() {
                    assert(o1[k] == o[k]);
                }
            }
            assert forall|j: int| 0 <= j < n implies (i.contains(j as usize) <==> row.contains(
                #[trigger] performs[j],
            )) by {
                if j == n - 1 {
                    if i.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < i.len() && i[k] == j as usize;
                        assert(i1[k] < n - 1);
                    }
                }
            }
        } else {
            assert(i == i1.push((n - 1) as usize));
            assert(o == o1);
            assert(i[i.len() - 1] == (n - 1) as usize);
            assert forall|j: int| 0 <= j < n implies (i.contains(j as usize) <==> row.contains(
                #[trigger] performs[j],
            )) by {
                if j < n - 1 {
                    if i.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < i.len() && i[k] == j as usize;
                        if k < i1.len() {
                            assert(i1[k] == i[k]);
                        }
                    }
                    if i1.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < i1.len() && i1[k] == j as usize;
                        assert(i[k] == i1[k]);
                    }
                }
            }
            assert forall|k: int| 0 <= k < i.len() implies #[trigger] i[k] < n by {
                if k < i1.len() {
                    assert(i1[k] == i[k]);
                }
            }
            assert forall|j: int| 0 <= j < n implies (o.contains(j as usize) <==> !row.contains(
                #[trigger] performs[j],
            )) by {
                if j == n - 1 {
                    if o.contains(j as usize) {
                        let k = choose|k: int| 0 <= k < o.len() && o[k] == j as usize;
                        assert(o1[k] < n - 1);
                    }
                }
            }
        }
    }
}

/// `spec_outside` is empty exactly when `spec_row_ok` holds.
pub proof fn lemma_outside_empty(row: Seq<usize>, performs: Seq<usize>)
    requires
        performs.len() < usize::MAX,
    ensures
        (spec_outside(row, performs).len() == 0) == spec_row_ok(row, performs),
{
    let n = performs.len() as int;
    lemma_upto(row, performs, n);
    let o = spec_outside(row, performs);
    if o.len() == 0 {
        assert forall|j: int| 0 <= j < performs.len() implies row.contains(#[trigger] performs[j]) by {
            if !row.contains(performs[j]) {
                assert(o.contains(j as usize));
            }
        }
    }
    if spec_row_ok(row, performs) && o.len() > 0 {
        let j = o[0] as int;
        assert(o.contains(j as usize));
        assert(0 <= j < n);
        assert(row.contains(performs[j]));
    }
}

/// With no runtime, the row of the runtime is empty: both results are empty
/// exactly when the body performs nothing. With a runtime, W0803 is empty
/// and W0805 is `spec_outside` of the standard effects. So both results are
/// empty exactly when `spec_row_ok` holds for the row of the runtime.
pub proof fn lemma_started(std_row: Seq<usize>, no_runtime: bool, performs: Seq<usize>)
    requires
        performs.len() < usize::MAX,
    ensures
        (spec_unhandled(std_row, performs).len() == 0 && spec_embedded(std_row, no_runtime, performs).len()
            == 0) == spec_row_ok(spec_runtime_row(std_row, no_runtime), performs),
{
    let n = performs.len() as int;
    lemma_upto(std_row, performs, n);
    lemma_outside_empty(std_row, performs);
    if no_runtime {
        let e: Seq<usize> = Seq::empty();
        assert(spec_runtime_row(std_row, no_runtime) == e);
        if spec_row_ok(e, performs) && n > 0 {
            assert(e.contains(performs[0]));
        }
        if !spec_row_ok(e, performs) {
            assert(n > 0);
        }
    }
}

// ---------------------------------------------------------------------------
// The checks (exec)
// ---------------------------------------------------------------------------

/// True if `row` holds `e`.
fn contains(row: &[usize], e: usize) -> (r: bool)
    ensures
        r == row@.contains(e),
{
    let mut i: usize = 0;
    while i < row.len()
        invariant
            i <= row.len(),
            forall|j: int| 0 <= j < i ==> row@[j] != e,
        decreases row.len() - i,
    {
        if row[i] == e {
            assert(row@[i as int] == e);
            return true;
        }
        i += 1;
    }
    proof {
        if row@.contains(e) {
            let j = choose|j: int| 0 <= j < row@.len() && row@[j] == e;
            assert(row@[j] != e);
        }
    }
    false
}

/// The indexes of the performs whose effect is in the row (`inside`) or
/// not in the row (`!inside`), in their order.
fn filter(row: &[usize], performs: &[usize], inside: bool) -> (r: Vec<usize>)
    requires
        performs.len() < usize::MAX,
    ensures
        r@ == if inside { spec_inside(row@, performs@) } else { spec_outside(row@, performs@) },
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < performs.len()
        invariant
            i <= performs.len(),
            performs.len() < usize::MAX,
            r@ == if inside {
                spec_inside_upto(row@, performs@, i as int)
            } else {
                spec_outside_upto(row@, performs@, i as int)
            },
        decreases performs.len() - i,
    {
        if contains(row, performs[i]) == inside {
            r.push(i);
        }
        i += 1;
    }
    r
}

/// The indexes of the performs whose effect is not in the row, in their
/// order (W0702, W0705). The result is empty exactly when `spec_row_ok`
/// holds.
pub fn row_outside(row: &[usize], performs: &[usize]) -> (r: Vec<usize>)
    requires
        performs.len() < usize::MAX,
    ensures
        r@ == spec_outside(row@, performs@),
        (r@.len() == 0) == spec_row_ok(row@, performs@),
{
    proof {
        lemma_outside_empty(row@, performs@);
    }
    filter(row, performs, false)
}

/// The checks of a body that the runtime starts.
///
/// `std_row` holds the standard effects, and `no_runtime` says that the program has no runtime.
/// The first result is W0805 (`unhandled_effect`), the second is W0803
/// (`embedded_effect`). Both are empty exactly when `spec_row_ok` holds for
/// the row of the runtime.
pub fn started_check(std_row: &[usize], no_runtime: bool, performs: &[usize]) -> (r: (Vec<usize>, Vec<usize>))
    requires
        performs.len() < usize::MAX,
    ensures
        r.0@ == spec_unhandled(std_row@, performs@),
        r.1@ == spec_embedded(std_row@, no_runtime, performs@),
        (r.0@.len() == 0 && r.1@.len() == 0) == spec_row_ok(spec_runtime_row(std_row@, no_runtime), performs@),
{
    proof {
        lemma_started(std_row@, no_runtime, performs@);
    }
    let unhandled = filter(std_row, performs, false);
    let embedded = if no_runtime {
        filter(std_row, performs, true)
    } else {
        Vec::new()
    };
    (unhandled, embedded)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outside_gives_the_effects_out_of_the_row() {
        assert_eq!(row_outside(&[1, 2], &[2, 3, 1, 4]), vec![1, 3]);
        assert!(row_outside(&[1, 2], &[2, 1, 2]).is_empty());
        assert_eq!(row_outside(&[], &[0]), vec![0]);
    }

    #[test]
    fn started_splits_the_codes() {
        // A runtime serves the standard effects 0 and 1.
        assert_eq!(started_check(&[0, 1], false, &[0, 2]), (vec![1], vec![]));
        // With no runtime, a standard effect is W0803.
        assert_eq!(started_check(&[0, 1], true, &[0, 2]), (vec![1], vec![0]));
        assert_eq!(started_check(&[0, 1], true, &[]), (vec![], vec![]));
    }
}

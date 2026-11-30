//! # The clause runs of a call, per operation (plan stage R0z P-OP)
//!
//! A call runs only the clauses of a local handler whose operation the
//! callee can perform to the handlers of the caller
//! (`frames::call_row_ops`, `clause::call_op_clauses`). The walk of the
//! callee gives a set `W` of operations. Two facts make the filter sound:
//!
//! * `lemma_filter_keeps_reached`: if the walk set `W` holds each operation
//!   that the callee can perform to the caller, then a clause whose
//!   operation reaches the handler at run time is in the kept set.
//! * `lemma_recursion_adds_nothing`: a recursive call performs the
//!   operations of the body again, through the handlers around the call.
//!   A handler only takes operations away (it serves them or passes them
//!   on). So the operations at each depth of the recursion are in the set
//!   of the body without the recursive call (`base`). This is why the walk
//!   gives no new operation for a recursive call (a call of a function that
//!   the walk visits, or a call that gives each function value parameter
//!   its own value again, `frames::same_params`).
//!
//! * `lemma_local_multi_no_caller_row`: a `multi` operation that a local
//!   handler serves does not reach a handler of a caller.
//!
//! A call of the top function of a walk (also through callees) that gives
//! each function value parameter a copy of itself again is the same
//! recursion (`frames::same_as_top`): `lemma_recursion_adds_nothing` holds
//! for it too.
//!
//! The model: an operation is an `int`. `passes` is the set of operations
//! that the handlers around the recursive call pass on to the caller.

use vstd::prelude::*;

verus! {

/// The kept clauses of a handler: the clauses (operation `o`, body `c`)
/// whose operation is in the walk set `w`. With no walk set (`None`), each
/// clause is kept.
pub open spec fn kept(w: Option<Set<int>>, o: int) -> bool {
    match w {
        None => true,
        Some(s) => s.contains(o),
    }
}

/// A clause of operation `o` runs at the call at run time only if the
/// callee performs `o` to the caller (`performed`). If the walk set holds
/// each such operation, the filter keeps the clause.
pub proof fn lemma_filter_keeps_reached(w: Option<Set<int>>, performed: Set<int>, o: int)
    requires
        performed.contains(o),
        w is Some ==> performed.subset_of(w->Some_0),
    ensures
        kept(w, o),
{
}

/// The operations that a recursive function performs to its caller at
/// recursion depth `d`: the operations of the body without the recursive
/// call (`base`), and the operations of the inner call that the handlers
/// around it pass on.
pub open spec fn ops_at(base: Set<int>, passes: Set<int>, d: nat) -> Set<int>
    decreases d,
{
    if d == 0 {
        base
    } else {
        base.union(ops_at(base, passes, (d - 1) as nat).intersect(passes))
    }
}

/// At each depth, the operations are in `base`.
pub proof fn lemma_recursion_adds_nothing(base: Set<int>, passes: Set<int>, d: nat)
    ensures
        ops_at(base, passes, d).subset_of(base),
    decreases d,
{
    if d > 0 {
        let prev = ops_at(base, passes, (d - 1) as nat);
        lemma_recursion_adds_nothing(base, passes, (d - 1) as nat);
        assert(ops_at(base, passes, d) == base.union(prev.intersect(passes)));
        let cur = ops_at(base, passes, d);
        assert forall|x: int| #[trigger] cur.contains(x) implies base.contains(x) by {
            if !base.contains(x) {
                assert(prev.contains(x));
            }
        }
    }
}

/// The whole statement for a recursive callee: if the walk set holds `base`,
/// a clause whose operation the callee performs at some depth is kept.
pub proof fn lemma_recursive_call_sound(
    w: Set<int>,
    base: Set<int>,
    passes: Set<int>,
    d: nat,
    o: int,
)
    requires
        base.subset_of(w),
        ops_at(base, passes, d).contains(o),
    ensures
        kept(Some(w), o),
{
    lemma_recursion_adds_nothing(base, passes, d);
}

/// A run of a parameter that no code writes runs a value of the argument
/// of the call. The operations that it performs are in the set of the
/// argument (`arg`). Through a local handler around the run, only the
/// operations that the handler passes on reach the caller. So the walk set
/// `arg ∩ passes` (or a superset) holds them.
pub proof fn lemma_param_run_sound(arg: Set<int>, passes: Set<int>, performed: Set<int>, o: int)
    requires
        performed.subset_of(arg),
        performed.contains(o),
        passes.contains(o),
    ensures
        kept(Some(arg.intersect(passes)), o),
{
}

/// A run node gets the re-entry edges of a handler of a caller only if a
/// `multi` operation of an applied summary can reach a handler of a caller
/// (`transfer::multi_served_here`, the P-OP follow-up). `served` is the set
/// of operations that a local handler around the node serves with no pass
/// on. If each `multi` operation that the value performs is in it, no
/// `multi` operation reaches a caller, so the edges of a caller are not
/// needed (the local re-entry edges stay).
pub proof fn lemma_local_multi_no_caller_row(
    performed: Set<int>,
    multi: Set<int>,
    served: Set<int>,
    o: int,
)
    requires
        forall|x: int| performed.contains(x) && multi.contains(x) ==> #[trigger] served.contains(x),
        performed.contains(o),
        multi.contains(o),
    ensures
        !performed.difference(served).intersect(multi).contains(o),
{
    assert(served.contains(o));
}

} // verus!

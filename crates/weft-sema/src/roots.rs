//! The roots of the argument places of a call: the third part of
//! `call_arg(P, A, I)` and `call_mut(P, M, I)`.
//!
//! W0312 compares the places of one call that have different roots. Two places
//! with one root are parts of one argument, so they can overlap. Each kind of
//! root has a range of its own, so two kinds never share a root.
//!
//! The fact generator of the IR (`crate::factgen`, `crate::analysis`) uses
//! these roots, and the checker reads them in its diagnostics. The old
//! lowering used the same roots until plan stage R3 removed it.

use weft_facts::CapId;

use crate::types::AdtId;

/// The size of the range of each kind. A round number keeps the roots easy to
/// read in a derivation. A real call does not have as many parameters, and a
/// real program does not have as many types or handlers.
const KIND: u32 = 1_000_000;

/// The index `i` in the range of a kind. An index at or after the end of the
/// range gets the last root of the range ([`KIND`] - 1). Then two such indexes
/// of one kind have one root, and W0312 does not compare their places. This
/// can occur only in a source text of more than some megabytes, with a
/// million parameters, types or handlers. Two kinds never share a root.
fn index(i: usize) -> u32 {
    u32::try_from(i).map_or(KIND - 1, |i| i.min(KIND - 1))
}

/// The root of parameter `i`. A parameter whose place is in another parameter
/// has the root of that parameter (`Lower::sig_root`).
pub fn param(i: usize) -> u32 {
    index(i)
}

/// The root of what function value argument `i` reaches: the places that the
/// value gets, and the places that the argument holds.
pub fn fn_arg(i: usize) -> u32 {
    KIND + index(i)
}

/// The root of the `rc` group of type `a`.
pub fn group(a: AdtId) -> u32 {
    2 * KIND + index(a.index())
}

/// The root of the footprint of the clauses of the handler with capability
/// `c`, at a call that reaches the handler.
pub fn clause(c: CapId) -> u32 {
    3 * KIND + c.0.min(KIND - 1)
}

/// The root of a function value that the call runs and that is not an
/// argument: a stored value, the value that the call runs, or a value inside
/// an argument that is not a callback.
pub const STORED: u32 = 4 * KIND;

/// The root of what the closure of a task does at its spawn node.
pub const TASK: u32 = 5 * KIND;

/// The root of the places that a reference of a callee keeps across a run.
///
/// See `Run::kept` (stage ALIASRUN). A change of the value
/// at the run node that makes such a reference invalid conflicts with it
/// (W0312).
pub const KEPT: u32 = 6 * KIND;

/// The root of a change of a function value that makes a [`KEPT`] place
/// invalid.
///
/// It is for a run at the `Main` node of a call (`RunKind::RunShared`), where the change makes a
/// reference of [`KEPT`] invalid (stage ALIASRUN). The node has no other
/// `call_mut` of the value.
pub const KEPT_CHANGE: u32 = 6 * KIND + 1;

/// The root of the places that a clause must not change at a call.
///
/// The callee performs an operation of the handler while it keeps a reference
/// into such a place (`OpPlaces::kept`), or it gives the clause a reference
/// into it (W0312).
pub const KEPT_OP: u32 = 6 * KIND + 2;

/// The root of the places that a task of the callee and other code of the
/// callee have at the same time (`Clash::Task`), with a change by one of the
/// two (root [`KEPT_CHANGE`]): W0312.
pub const KEPT_TASK: u32 = 6 * KIND + 3;

/// The root of a place that the body of a closure gives to a call which
/// changes the other place of the pair (`Clash::Call`, the change has the
/// root [`KEPT_CHANGE`]): W0312.
pub const KEPT_CALL: u32 = 6 * KIND + 4;

/// The root of a place that an argument has a reference into, where the
/// reference is behind the same argument.
///
/// The callee changes the place, and then it reads the references behind the
/// argument (`Summary::self_read`, the change has the root [`KEPT_CHANGE`]):
/// W0312.
pub const KEPT_SELF: u32 = 6 * KIND + 5;

/// The root of a place that a function value keeps a reference into across a
/// `multi` operation, where the callee changes the place after it runs the
/// value (the change has the root [`KEPT_CHANGE`]): W0312.
///
/// A later `resume` continues a copy of the frame of the value, with the old
/// reference (hole hunt round 25).
pub const KEPT_COPY: u32 = 6 * KIND + 6;

#[cfg(test)]
mod tests {
    use super::*;

    /// The kinds of roots do not overlap, also at the ends of their ranges.
    #[test]
    fn the_kinds_of_roots_are_apart() {
        for i in [0, 1, 10, 100, 800, KIND as usize, usize::MAX] {
            assert_eq!(param(i) / KIND, 0);
            assert_eq!(fn_arg(i) / KIND, 1);
            assert_eq!(group(AdtId(i)) / KIND, 2);
        }
        for c in [0, 1, 1000, u32::MAX] {
            assert_eq!(clause(CapId(c)) / KIND, 3);
        }
        assert_eq!(STORED / KIND, 4);
        assert_eq!(TASK / KIND, 5);
        assert_eq!(KEPT / KIND, 6);
        assert_eq!(KEPT_CHANGE / KIND, 6);
        assert_eq!(KEPT_OP / KIND, 6);
        assert_eq!(KEPT_TASK / KIND, 6);
        assert_eq!(KEPT_CALL / KIND, 6);
        assert_ne!(KEPT, KEPT_CHANGE);
        assert_ne!(KEPT_TASK, KEPT_CHANGE);
        assert_ne!(KEPT_CALL, KEPT_CHANGE);
        assert_eq!(KEPT_SELF / KIND, 6);
        assert_ne!(KEPT_SELF, KEPT_CHANGE);
        assert_eq!(KEPT_COPY / KIND, 6);
        assert_ne!(KEPT_COPY, KEPT_CHANGE);
        assert_ne!(KEPT_OP, KEPT);
        assert_ne!(KEPT_OP, KEPT_CHANGE);
        // The first roots: the old numbers 800 + i, 810 + i, 900 + a and
        // 1000 + c could be equal for two kinds.
        assert_ne!(fn_arg(0), STORED);
        assert_ne!(param(800), fn_arg(0));
        assert_ne!(fn_arg(100), group(AdtId(0)));
        assert_ne!(group(AdtId(100)), clause(CapId(0)));
        assert_eq!((param(3), fn_arg(3)), (3, KIND + 3));
    }
}

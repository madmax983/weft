//! The change test of a join of function sets with a widening.
//!
//! The analysis of `weft-sema` keeps a set of function values for each value
//! (`analysis::domain::AbsVal::fns`). A join is the union of two sets. When the
//! union has more than `max` values, the widening removes each item and adds the
//! value `unknown` (code of a caller). The fixpoint of the analysis visits a block
//! again only if a join changed the state, so the join must tell each change.
//!
//! The widening can make the union smaller than the old set. Thus the size of the
//! set does not show a change (plan stage R0z WIDEN32): a join of a new item into 32
//! items gives `{unknown}`, a set of size 1. If the old set had size 1 too, a test of
//! the size finds no change, the block keeps its old state, and the analysis loses
//! the items of the other path.
//!
//! [`join_changed`] gives the change from the sizes and three tests of the sets.
//! `lemma_join_changed` proves that it is true exactly when the widened union is
//! not equal to the old set.

use vstd::prelude::*;

verus! {

/// The widening: a set with more than `max` values loses its items and gets
/// `unknown`.
pub open spec fn spec_widen(s: Set<int>, items: Set<int>, unknown: int, max: nat) -> Set<int> {
    if s.len() > max {
        s.difference(items).insert(unknown)
    } else {
        s
    }
}

/// The change of a join, from the size `before` of the old set, the size `union`
/// of the union, and three tests: the old set has an item (`had_item`), the old
/// set has `unknown` (`had_unknown`), the other set has a value that is not an
/// item and not in the old set (`new_other`).
pub open spec fn spec_join_changed(
    before: nat,
    union: nat,
    max: nat,
    had_item: bool,
    had_unknown: bool,
    new_other: bool,
) -> bool {
    if union <= max {
        union != before
    } else {
        had_item || !had_unknown || new_other
    }
}

/// Returns true if a join changed the set (see the module text). The production
/// join of `weft-sema` (`analysis::domain::join_fns`) calls it.
pub const fn join_changed(
    before: usize,
    union: usize,
    max: usize,
    had_item: bool,
    had_unknown: bool,
    new_other: bool,
) -> (r: bool)
    ensures
        r == spec_join_changed(
            before as nat,
            union as nat,
            max as nat,
            had_item,
            had_unknown,
            new_other,
        ),
{
    if union <= max {
        union != before
    } else {
        had_item || !had_unknown || new_other
    }
}

/// A set `u` (each `Set` is finite) that holds `s` and has the size of `s` is `s`.
proof fn lemma_superset_same_len(s: Set<int>, u: Set<int>)
    requires
        s.subset_of(u),
        s.len() == u.len(),
    ensures
        s == u,
{
    if s != u {
        let x = choose|x: int| u.contains(x) && !s.contains(x);
        assert(exists|x: int| u.contains(x) && !s.contains(x)) by {
            if forall|x: int| u.contains(x) ==> s.contains(x) {
                assert(s =~= u);
            }
        }
        let r = u.remove(x);
        assert(s.subset_of(r));
        vstd::set_lib::lemma_len_subset(s, r);
    }
}

/// [`spec_join_changed`] is true exactly when the widened union of `s` and `o`
/// is not `s`, if the inputs are the sizes and the tests of `s` and `o`. The
/// three tests matter only when the union has more than `max` values.
pub proof fn lemma_join_changed(
    s: Set<int>,
    o: Set<int>,
    items: Set<int>,
    unknown: int,
    max: nat,
    had_item: bool,
    had_unknown: bool,
    new_other: bool,
)
    requires
        !items.contains(unknown),
        s.union(o).len() > max ==> (had_item <==> exists|v: int|
            s.contains(v) && items.contains(v)),
        s.union(o).len() > max ==> (had_unknown <==> s.contains(unknown)),
        s.union(o).len() > max ==> (new_other <==> exists|v: int|
            o.contains(v) && !items.contains(v) && !s.contains(v)),
    ensures
        spec_join_changed(s.len(), s.union(o).len(), max, had_item, had_unknown, new_other)
            <==> spec_widen(s.union(o), items, unknown, max) != s,
{
    let u = s.union(o);
    assert(s.subset_of(u));
    vstd::set_lib::lemma_len_subset(s, u);
    if u.len() <= max {
        if u.len() == s.len() {
            lemma_superset_same_len(s, u);
        }
    } else {
        let w = u.difference(items).insert(unknown);
        if !had_item && had_unknown && !new_other {
            assert(w =~= s);
        } else {
            if had_item {
                let v = choose|v: int| s.contains(v) && items.contains(v);
                assert(!w.contains(v));
            } else if !had_unknown {
                assert(w.contains(unknown));
            } else {
                let v = choose|v: int| o.contains(v) && !items.contains(v) && !s.contains(v);
                assert(w.contains(v));
            }
        }
    }
}

/// The case of stage WIDEN32: 32 items, a join of a 33rd item. The widened
/// union is `{unknown}`, a set of size 1, so the size of the old set (32) and the
/// size of the result do not tell the change; [`spec_join_changed`] does.
proof fn example_widen32()
{
    assert(spec_join_changed(32, 33, 32, true, false, false));
    // A set of one item that gets 32 more items: the union widens. The result
    // `{unknown}` has the size of the old set, but it changed.
    assert(spec_join_changed(1, 33, 32, true, false, false));
    // The widened set `{unknown}` gets an item: the union is small, it grows.
    assert(spec_join_changed(1, 2, 32, false, true, false));
    // A set with `unknown` and no item, and a join that brings only items: no
    // change after the widening.
    assert(!spec_join_changed(33, 34, 32, false, true, false));
}

} // verus!
#[cfg(test)]
mod tests {
    use super::join_changed;

    #[test]
    fn small_union_changes_when_it_grows() {
        assert!(join_changed(3, 4, 32, true, false, false));
        assert!(!join_changed(3, 3, 32, true, false, false));
    }

    #[test]
    fn widened_union_of_the_same_size_is_a_change() {
        // 1 item joined with 32 other items: the union of 33 widens to `{unknown}`.
        assert!(join_changed(1, 33, 32, true, false, false));
    }

    #[test]
    fn widened_set_that_gets_only_items_does_not_change() {
        assert!(!join_changed(33, 34, 32, false, true, false));
        assert!(join_changed(33, 34, 32, false, true, true));
    }
}

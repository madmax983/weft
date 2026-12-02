//! The reference-fragment rules of the fact templates (`docs/ir.md` 6.4),
//! as verified pure functions (plan stage P2 of track P).
//!
//! Each function takes what a template knows about a place (an [`Access`])
//! and gives the facts of one node as a [`Frag`]. It reads no state and
//! writes no facts: the templates (`weft_sema::factgen::templates`) put the
//! fragment into the facts at the node. These rules are the kernel of the
//! borrow model:
//!
//! - a borrow `Ref(q)` uses the variables of `q`, reads the pointers on the
//!   way, and gives the places of `q` ([`borrow`]);
//! - a copy of a reference points into the places of the value
//!   ([`copy_ref`]);
//! - a read of `q` uses the variables of `q` and reads `q` and its pointers
//!   ([`read`]); a mention evaluates `q` but does not read it ([`mention`]);
//!   a read through a reference reads what it points into
//!   ([`read_through`]);
//! - a write through a reference changes the places of `q`, uses and reads
//!   its pointers, and gives `writes_via` only when each change is at or
//!   below a place of the reference ([`write_through`]).
//!
//! The types are generic over the variable type `V` and the place type `P`
//! (`weft_facts::VarId` and `weft_facts::PlaceId` in the checker). Each
//! function has a postcondition that gives each list of the fragment
//! exactly, as a sequence. The important one for soundness is the
//! `writes_via` rule of [`write_through`]: a node with `writes_via` does not
//! invalidate the reference, so the rule must hold only when each change is
//! below a place that the reference can point into.
//!
//! `proofs/link` includes this file. `proofs/verify-all.sh` verifies it.

use vstd::prelude::*;

verus! {

/// What a template knows about one access of a place.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Access<V, P> {
    /// The variables that the access uses: the variables of the move paths
    /// that overlap the place, of its pointer locals and of its index locals.
    pub vars: Vec<V>,
    /// The fact places of the place (α).
    pub places: Vec<P>,
    /// The pointer places on the way, and the roots of the index locals: an
    /// access reads them.
    pub ptrs: Vec<P>,
    /// The root of the base local, if it is a source local: a use of a
    /// variable reads it.
    pub root: Option<P>,
}

/// The facts of one node, as plain lists.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frag<V, P> {
    /// `uses(v, n)`.
    pub uses: Vec<V>,
    /// `reads_at(n, a)`.
    pub reads: Vec<P>,
    /// `mutates_at(n, m)`.
    pub mutates: Vec<P>,
    /// `points_into(v, a)`.
    pub points_into: Vec<(V, P)>,
    /// `writes_via(n, v)`.
    pub writes_via: Vec<V>,
}

/// The sequence of an optional value: empty or one item.
pub open spec fn spec_opt<P>(o: Option<P>) -> Seq<P> {
    match o {
        Some(x) => seq![x],
        None => Seq::empty(),
    }
}

/// The pairs `(v, r)` for each `v` of `dest` and each `r` of `refs`, in the
/// order of `dest` first.
pub open spec fn spec_pairs<V, P>(dest: Seq<V>, refs: Seq<P>) -> Seq<(V, P)>
    decreases dest.len(),
{
    if dest.len() == 0 {
        Seq::empty()
    } else {
        spec_pairs(dest.drop_last(), refs) + refs.map_values(|r: P| (dest.last(), r))
    }
}

/// A copy of the items of `v`.
fn copy_all<T: Copy>(v: &[T]) -> (r: Vec<T>)
    ensures
        r@ == v@,
{
    let mut r: Vec<T> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            r@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
    }
    r
}

/// Adds the items of `v` at the end of `r`.
fn push_all<T: Copy>(r: &mut Vec<T>, v: &[T])
    ensures
        final(r)@ == old(r)@ + v@,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            r@ == old(r)@ + v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
    }
}

/// Adds the items of `o` at the end of `r`.
fn extend<V: Copy, P: Copy>(r: &mut Frag<V, P>, o: &Frag<V, P>)
    ensures
        final(r).uses@ == old(r).uses@ + o.uses@,
        final(r).reads@ == old(r).reads@ + o.reads@,
        final(r).mutates@ == old(r).mutates@ + o.mutates@,
        final(r).points_into@ == old(r).points_into@ + o.points_into@,
        final(r).writes_via@ == old(r).writes_via@ + o.writes_via@,
{
    push_all(&mut r.uses, o.uses.as_slice());
    push_all(&mut r.reads, o.reads.as_slice());
    push_all(&mut r.mutates, o.mutates.as_slice());
    push_all(&mut r.points_into, o.points_into.as_slice());
    push_all(&mut r.writes_via, o.writes_via.as_slice());
}

impl<V: Copy, P: Copy> Frag<V, P> {
    /// Adds the facts of `o`.
    pub fn extend(&mut self, o: &Self)
        ensures
            final(self).uses@ == old(self).uses@ + o.uses@,
            final(self).reads@ == old(self).reads@ + o.reads@,
            final(self).mutates@ == old(self).mutates@ + o.mutates@,
            final(self).points_into@ == old(self).points_into@ + o.points_into@,
            final(self).writes_via@ == old(self).writes_via@ + o.writes_via@,
    {
        extend(self, o);
    }
}

/// A read of the place: it uses its variables, and reads the place, its
/// pointers and the root of its variable.
pub fn read<V: Copy, P: Copy>(a: &Access<V, P>) -> (f: Frag<V, P>)
    ensures
        f.uses@ == a.vars@,
        f.reads@ == a.places@ + a.ptrs@ + spec_opt(a.root),
        f.mutates@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
{
    let mut reads = copy_all(a.places.as_slice());
    push_all(&mut reads, a.ptrs.as_slice());
    if let Some(r) = a.root {
        reads.push(r);
    }
    proof {
        assert(spec_opt(a.root) =~= match a.root {
            Some(x) => seq![x],
            None => Seq::empty(),
        });
    }
    Frag {
        uses: copy_all(a.vars.as_slice()),
        reads,
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
    }
}

/// A mention of the place (`Mention`): it uses its variables and reads its
/// pointers and index locals (the place is evaluated), but it does not read
/// the place.
pub fn mention<V: Copy, P: Copy>(a: &Access<V, P>) -> (f: Frag<V, P>)
    ensures
        f.uses@ == a.vars@,
        f.reads@ == a.ptrs@,
        f.mutates@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
{
    Frag {
        uses: copy_all(a.vars.as_slice()),
        reads: copy_all(a.ptrs.as_slice()),
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
    }
}

/// A borrow `Ref(q)`: it uses the variables of the place and reads its
/// pointers, but it does not read the place.
///
/// The value of the reference points into the places of `q` and into the
/// handle places `handles` of the `Rc` handles on the way (the second
/// result: the places of `q`, then `handles`). The caller can sort and
/// dedup the second result: the facts are sets.
pub fn borrow<V: Copy, P: Copy>(a: &Access<V, P>, handles: &[P]) -> (r: (Frag<V, P>, Vec<P>))
    ensures
        r.0.uses@ == a.vars@,
        r.0.reads@ == a.ptrs@,
        r.0.mutates@.len() == 0,
        r.0.points_into@.len() == 0,
        r.0.writes_via@.len() == 0,
        r.1@ == a.places@ + handles@,
{
    let mut refs = copy_all(a.places.as_slice());
    push_all(&mut refs, handles);
    (
        Frag {
            uses: copy_all(a.vars.as_slice()),
            reads: copy_all(a.ptrs.as_slice()),
            mutates: Vec::new(),
            points_into: Vec::new(),
            writes_via: Vec::new(),
        },
        refs,
    )
}

/// A copy of a reference value into the variables `dest`: each one can
/// point into each place of the value.
pub fn copy_ref<V: Copy, P: Copy>(dest: &[V], refs: &[P]) -> (f: Frag<V, P>)
    ensures
        f.points_into@ == spec_pairs(dest@, refs@),
        f.uses@.len() == 0,
        f.reads@.len() == 0,
        f.mutates@.len() == 0,
        f.writes_via@.len() == 0,
{
    let mut out: Vec<(V, P)> = Vec::new();
    let mut i: usize = 0;
    while i < dest.len()
        invariant
            i <= dest.len(),
            out@ == spec_pairs(dest@.subrange(0, i as int), refs@),
        decreases dest.len() - i,
    {
        let v = dest[i];
        let mut j: usize = 0;
        let ghost start = out@;
        while j < refs.len()
            invariant
                i < dest.len(),
                j <= refs.len(),
                v == dest@[i as int],
                out@ == start + refs@.subrange(0, j as int).map_values(|r: P| (v, r)),
            decreases refs.len() - j,
        {
            out.push((v, refs[j]));
            proof {
                assert(refs@.subrange(0, j as int + 1).map_values(|r: P| (v, r))
                    =~= refs@.subrange(0, j as int).map_values(|r: P| (v, r)).push((v, refs@[j as int])));
            }
            j += 1;
        }
        proof {
            let d = dest@.subrange(0, i as int + 1);
            assert(d.drop_last() =~= dest@.subrange(0, i as int));
            assert(d.last() == v);
            assert(refs@.subrange(0, refs@.len() as int) =~= refs@);
        }
        i += 1;
    }
    proof {
        assert(dest@.subrange(0, dest@.len() as int) =~= dest@);
    }
    Frag {
        uses: Vec::new(),
        reads: Vec::new(),
        mutates: Vec::new(),
        points_into: out,
        writes_via: Vec::new(),
    }
}

/// A read through a reference: the node reads each place that the value
/// points into (`print` of a reference).
pub fn read_through<V: Copy, P: Copy>(refs: &[P]) -> (f: Frag<V, P>)
    ensures
        f.reads@ == refs@,
        f.uses@.len() == 0,
        f.mutates@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
{
    Frag {
        uses: Vec::new(),
        reads: copy_all(refs),
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
    }
}

/// Some place of `ds` is above or at place `m`, by the relation `below`.
pub open spec fn spec_any_below<P>(m: P, ds: Seq<P>, below: spec_fn(P, P) -> bool) -> bool {
    exists|j: int| 0 <= j < ds.len() && #[trigger] below(m, ds[j])
}

/// Each place of `places` is at or below some place of `ds`, by `below`.
pub open spec fn spec_all_below<P>(places: Seq<P>, ds: Seq<P>, below: spec_fn(P, P) -> bool) -> bool {
    forall|i: int| 0 <= i < places.len() ==> #[trigger] spec_any_below(places[i], ds, below)
}

/// The exec function `f` has no precondition, and its result depends only
/// on its arguments.
pub open spec fn spec_det<P, F: Fn(P, P) -> bool>(f: F) -> bool {
    &&& forall|m: P, d: P| #[trigger] f.requires((m, d))
    &&& forall|m: P, d: P| #[trigger] f.ensures((m, d), true) ==> !f.ensures((m, d), false)
}

/// The relation that a [`spec_det`] function `f` computes.
pub open spec fn spec_rel<P, F: Fn(P, P) -> bool>(f: F) -> spec_fn(P, P) -> bool {
    |m: P, d: P| f.ensures((m, d), true)
}

/// A write through a reference to the place: it changes the places, uses
/// the variables of the pointer, and reads the pointers.
///
/// `via` is the variable of the reference and the places that it can point
/// into, if the write goes through a reference local to a value with no
/// reference in it. Then the node gets `writes_via` if each change is at or
/// below one of those places (`below(m, d)`: place `m` is at or below place
/// `d`; rule 4, C6). At run time the reference points to one place, and the
/// write changes that place or a place below it, so the reference stays
/// valid. This holds also if the analysis gives more than one place, or a
/// wildcard place (a walk in a loop, `docs/ir.md` 6.6).
///
/// `below` must have no precondition and give the same result for the
/// same arguments ([`spec_det`]). The postcondition gives `writes_via` exactly: the variable of `via` if the
/// place list is not empty and each place is at or below a place of `via`,
/// else nothing. The soundness of the borrow rules needs the `only if`
/// direction: a node with `writes_via` does not invalidate the reference.
pub fn write_through<V: Copy, P: Copy, F: Fn(P, P) -> bool>(
    a: &Access<V, P>,
    via: Option<(V, &[P])>,
    below: &F,
) -> (f: Frag<V, P>)
    requires
        spec_det(*below),
    ensures
        f.uses@ == a.vars@,
        f.reads@ == a.ptrs@,
        f.mutates@ == a.places@,
        f.points_into@.len() == 0,
        f.writes_via@ == match via {
            Some((v, ds)) => if a.places@.len() > 0 && spec_all_below(a.places@, ds@, spec_rel(*below)) {
                seq![v]
            } else {
                Seq::empty()
            },
            None => Seq::<V>::empty(),
        },
{
    let mut writes_via: Vec<V> = Vec::new();
    if let Some((v, ds)) = via {
        if !a.places.is_empty() && all_below(a.places.as_slice(), ds, below) {
            writes_via.push(v);
        }
    }
    Frag {
        uses: copy_all(a.vars.as_slice()),
        reads: copy_all(a.ptrs.as_slice()),
        mutates: copy_all(a.places.as_slice()),
        points_into: Vec::new(),
        writes_via,
    }
}

/// True if place `m` is at or below some place of `ds`.
fn any_below<P: Copy, F: Fn(P, P) -> bool>(
    m: P,
    ds: &[P],
    below: &F,
) -> (b: bool)
    requires
        spec_det(*below),
    ensures
        b == spec_any_below(m, ds@, spec_rel(*below)),
{
    let mut j: usize = 0;
    while j < ds.len()
        invariant
            j <= ds.len(),
            spec_det(*below),
            forall|k: int| 0 <= k < j ==> !(#[trigger] spec_rel(*below)(m, ds@[k])),
        decreases ds.len() - j,
    {
        let r = below(m, ds[j]);
        if r {
            assert(spec_rel(*below)(m, ds@[j as int]));
            return true;
        }
        assert(!spec_rel(*below)(m, ds@[j as int]));
        j += 1;
    }
    false
}

/// True if each place of `places` is at or below some place of `ds`.
fn all_below<P: Copy, F: Fn(P, P) -> bool>(
    places: &[P],
    ds: &[P],
    below: &F,
) -> (b: bool)
    requires
        spec_det(*below),
    ensures
        b == spec_all_below(places@, ds@, spec_rel(*below)),
{
    let mut i: usize = 0;
    while i < places.len()
        invariant
            i <= places.len(),
            spec_det(*below),
            forall|k: int| 0 <= k < i ==> #[trigger] spec_any_below(places@[k], ds@, spec_rel(*below)),
        decreases places.len() - i,
    {
        if !any_below(places[i], ds, below) {
            return false;
        }
        i += 1;
    }
    true
}

} // verus!

impl<V, P> Default for Access<V, P> {
    fn default() -> Self {
        Self {
            vars: Vec::new(),
            places: Vec::new(),
            ptrs: Vec::new(),
            root: None,
        }
    }
}

impl<V, P> Default for Frag<V, P> {
    fn default() -> Self {
        Self {
            uses: Vec::new(),
            reads: Vec::new(),
            mutates: Vec::new(),
            points_into: Vec::new(),
            writes_via: Vec::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn access() -> Access<u32, u32> {
        Access {
            vars: vec![1, 2],
            places: vec![10, 11],
            ptrs: vec![20],
            root: Some(30),
        }
    }

    #[test]
    fn read_reads_the_place_its_pointers_and_root() {
        let f = read(&access());
        assert_eq!(f.uses, vec![1, 2]);
        assert_eq!(f.reads, vec![10, 11, 20, 30]);
        assert!(f.mutates.is_empty() && f.points_into.is_empty() && f.writes_via.is_empty());
    }

    #[test]
    fn mention_does_not_read_the_place() {
        let f = mention(&access());
        assert_eq!(f.reads, vec![20]);
    }

    #[test]
    fn borrow_gives_the_places_then_the_handles() {
        let (f, refs) = borrow(&access(), &[40]);
        assert_eq!(f.reads, vec![20]);
        assert_eq!(refs, vec![10, 11, 40]);
    }

    #[test]
    fn copy_ref_pairs_each_dest_with_each_ref() {
        let f: Frag<u32, u32> = copy_ref(&[1, 2], &[5, 6]);
        assert_eq!(f.points_into, vec![(1, 5), (1, 6), (2, 5), (2, 6)]);
    }

    #[test]
    fn write_through_gives_writes_via_only_when_all_below() {
        let below = |m: u32, d: u32| m == d || m == d + 1;
        let ds = vec![10];
        let f = write_through(&access(), Some((7, ds.as_slice())), &below);
        assert_eq!(f.writes_via, vec![7]);
        assert_eq!(f.mutates, vec![10, 11]);
        let ds = vec![11];
        let f = write_through(&access(), Some((7, ds.as_slice())), &below);
        assert!(f.writes_via.is_empty());
        let empty: Access<u32, u32> = Access::default();
        let f = write_through(&empty, Some((7, ds.as_slice())), &below);
        assert!(f.writes_via.is_empty());
        let f = write_through(&access(), None, &below);
        assert!(f.writes_via.is_empty());
    }

    #[test]
    fn extend_appends_each_list() {
        let mut f = read(&access());
        f.extend(&mention(&access()));
        assert_eq!(f.uses, vec![1, 2, 1, 2]);
        assert_eq!(f.reads, vec![10, 11, 20, 30, 20]);
    }
}

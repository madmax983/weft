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
    /// `lends_mut(n, m)`.
    pub lends: Vec<P>,
    /// `rebound_at(v, n)`.
    pub rebound: Vec<V>,
    /// `scope_end(v, n)`.
    pub scope_end: Vec<V>,
    /// `unwound_at(v, n)`.
    pub unwound: Vec<V>,
}

/// The lists of the fragment that the six first rules do not give are
/// empty: `lends_mut`, `rebound_at`, `scope_end` and `unwound_at`.
pub open spec fn spec_no_ends<V, P>(f: Frag<V, P>) -> bool {
    &&& f.lends@.len() == 0
    &&& f.rebound@.len() == 0
    &&& f.scope_end@.len() == 0
    &&& f.unwound@.len() == 0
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
        final(r).lends@ == old(r).lends@ + o.lends@,
        final(r).rebound@ == old(r).rebound@ + o.rebound@,
        final(r).scope_end@ == old(r).scope_end@ + o.scope_end@,
        final(r).unwound@ == old(r).unwound@ + o.unwound@,
{
    push_all(&mut r.uses, o.uses.as_slice());
    push_all(&mut r.reads, o.reads.as_slice());
    push_all(&mut r.mutates, o.mutates.as_slice());
    push_all(&mut r.points_into, o.points_into.as_slice());
    push_all(&mut r.writes_via, o.writes_via.as_slice());
    push_all(&mut r.lends, o.lends.as_slice());
    push_all(&mut r.rebound, o.rebound.as_slice());
    push_all(&mut r.scope_end, o.scope_end.as_slice());
    push_all(&mut r.unwound, o.unwound.as_slice());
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
            final(self).lends@ == old(self).lends@ + o.lends@,
            final(self).rebound@ == old(self).rebound@ + o.rebound@,
            final(self).scope_end@ == old(self).scope_end@ + o.scope_end@,
            final(self).unwound@ == old(self).unwound@ + o.unwound@,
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
        spec_no_ends(f),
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
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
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
        spec_no_ends(f),
{
    Frag {
        uses: copy_all(a.vars.as_slice()),
        reads: copy_all(a.ptrs.as_slice()),
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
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
        spec_no_ends(r.0),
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
            lends: Vec::new(),
            rebound: Vec::new(),
            scope_end: Vec::new(),
            unwound: Vec::new(),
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
        spec_no_ends(f),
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
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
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
        spec_no_ends(f),
{
    Frag {
        uses: Vec::new(),
        reads: copy_all(refs),
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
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

/// The relation that a `spec_det` function `f` computes.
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
/// same arguments (`spec_det`). The postcondition gives `writes_via` exactly: the variable of `via` if the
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
        spec_no_ends(f),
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
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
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

// ---------------------------------------------------------------------------
// Part 2 of plan stage P2: bindings, ends and the `Main` node of a call.
// ---------------------------------------------------------------------------

/// A fragment with no facts.
const fn empty<V, P>() -> (f: Frag<V, P>)
    ensures
        f.uses@.len() == 0,
        f.reads@.len() == 0,
        f.mutates@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
        spec_no_ends(f),
{
    Frag {
        uses: Vec::new(),
        reads: Vec::new(),
        mutates: Vec::new(),
        points_into: Vec::new(),
        writes_via: Vec::new(),
        lends: Vec::new(),
        rebound: Vec::new(),
        scope_end: Vec::new(),
        unwound: Vec::new(),
    }
}

/// A new value of the variable `var` that points into the places `refs`.
///
/// It is the `N` variable of a variant step at `Live`, and the `W` variable
/// of a variant test (`docs/ir.md` 6.3): `rebound_at(var, n)` and
/// `points_into(var, r)` for each `r` of `refs`. The caller gives the
/// places of a borrow of the variant place (`borrow`).
pub fn bind<V: Copy, P: Copy>(var: V, refs: &[P]) -> (f: Frag<V, P>)
    ensures
        f.rebound@ == seq![var],
        f.points_into@ == spec_pairs(seq![var], refs@),
        f.uses@.len() == 0,
        f.reads@.len() == 0,
        f.mutates@.len() == 0,
        f.writes_via@.len() == 0,
        f.lends@.len() == 0,
        f.scope_end@.len() == 0,
        f.unwound@.len() == 0,
{
    let dest: Vec<V> = vec![var];
    proof {
        assert(dest@ =~= seq![var]);
    }
    let mut f = copy_ref(dest.as_slice(), refs);
    f.rebound = dest;
    f
}

/// The end of the variables `vars` (`Dead(l)`, the end of a callee frame,
/// the end of the drop pair or of a value that a callee drops):
/// `scope_end(v, n)` on a normal path, `unwound_at(v, n)` on a cleanup
/// path.
pub open spec fn spec_end_scope<V>(vars: Seq<V>, cleanup: bool) -> Seq<V> {
    if cleanup {
        Seq::empty()
    } else {
        vars
    }
}

/// The `unwound_at` part of an end (`spec_end_scope`).
pub open spec fn spec_end_unwound<V>(vars: Seq<V>, cleanup: bool) -> Seq<V> {
    if cleanup {
        vars
    } else {
        Seq::empty()
    }
}

/// The end of the variables `vars` at the node.
///
/// With `cleanup` the node is on a cleanup path: the unwinder leaves the scope (`unwound_at`), else
/// the scope ends (`scope_end`). Each variable of `vars` gets exactly one
/// of the two facts.
pub fn end<V: Copy, P: Copy>(vars: &[V], cleanup: bool) -> (f: Frag<V, P>)
    ensures
        f.scope_end@ == spec_end_scope(vars@, cleanup),
        f.unwound@ == spec_end_unwound(vars@, cleanup),
        f.uses@.len() == 0,
        f.reads@.len() == 0,
        f.mutates@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
        f.lends@.len() == 0,
        f.rebound@.len() == 0,
{
    let mut f = empty();
    if cleanup {
        f.unwound = copy_all(vars);
    } else {
        f.scope_end = copy_all(vars);
    }
    f
}

/// `frees_at(n, rt)` of the facts of a node, by the rules of
/// `spec/weft.dl` that read an end: some variable `v` with
/// `owner(rt, v)` has `scope_end(v, n)` or `unwound_at(v, n)`. `owner` is
/// the relation `owner` as a list of pairs.
pub open spec fn spec_frees<V, P>(owner: Seq<(P, V)>, scope_end: Seq<V>, unwound: Seq<V>, rt: P) -> bool {
    exists|i: int|
        0 <= i < owner.len() && owner[i].0 == rt && (scope_end.contains(#[trigger] owner[i].1)
            || unwound.contains(owner[i].1))
}

/// **An end frees exactly what its variables own.** The facts of `end`
/// free the root `rt` on each path (normal or cleanup) if and only if some
/// variable of `vars` owns `rt`. So `Dead(l)` frees the root of `l` when
/// `S(l)` owns it, on the normal path and on the cleanup path.
pub proof fn lemma_end_frees<V, P>(owner: Seq<(P, V)>, vars: Seq<V>, cleanup: bool, rt: P)
    ensures
        spec_frees(owner, spec_end_scope(vars, cleanup), spec_end_unwound(vars, cleanup), rt) == (exists|i: int|
            0 <= i < owner.len() && owner[i].0 == rt && vars.contains(#[trigger] owner[i].1)),
{
    let se = spec_end_scope(vars, cleanup);
    let uw = spec_end_unwound(vars, cleanup);
    if spec_frees(owner, se, uw, rt) {
        let i = choose|i: int|
            0 <= i < owner.len() && owner[i].0 == rt && (se.contains(#[trigger] owner[i].1) || uw.contains(
                owner[i].1,
            ));
        if cleanup {
            assert(!se.contains(owner[i].1));
        } else {
            assert(!uw.contains(owner[i].1));
        }
        assert(vars.contains(owner[i].1));
    }
    if exists|i: int| 0 <= i < owner.len() && owner[i].0 == rt && vars.contains(#[trigger] owner[i].1) {
        let i = choose|i: int| 0 <= i < owner.len() && owner[i].0 == rt && vars.contains(#[trigger] owner[i].1);
        assert(se.contains(owner[i].1) || uw.contains(owner[i].1));
    }
}

/// The parts of a summary at the `Main` node of a call, after σ.
///
/// σ maps them to places of the caller (`weft_sema::analysis::apply::main`).
/// The node
/// runs the callee: a call of a function item, a call of a function value
/// (`Invoke`), a run of a value by a callee, a `perform`, a `resume` and
/// the `on abort` function of an `UnwindValue`.
#[verifier::allow(autoderive_clone_without_spec)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallEff<P> {
    /// The places that the callee reads (part `reads`).
    pub reads: Vec<P>,
    /// The places that a local clause gives back to a callee that changes
    /// a place of a caller (stage R0h).
    pub back: Vec<P>,
    /// The places that the callee changes (part `muts`).
    pub changed: Vec<P>,
    /// The places that the values of the runs of the callee give back,
    /// where the callee changes the result (issue #156).
    pub ret_changed: Vec<P>,
    /// The places that the callee reads in such a result.
    pub ret_read: Vec<P>,
    /// The places of such a result that the callee lends to a function
    /// value: the node reads them and lends them.
    pub ret_lent: Vec<P>,
    /// The places that the callee lends to a function value that can
    /// change them (part `lends`).
    pub lends: Vec<P>,
}

/// `reads_at` of the `Main` node of a call.
pub open spec fn spec_call_reads<P>(reads: Seq<P>, ret_read: Seq<P>, ret_lent: Seq<P>) -> Seq<P> {
    reads + ret_read + ret_lent
}

/// `mutates_at` of the `Main` node of a call.
pub open spec fn spec_call_mutates<P>(back: Seq<P>, changed: Seq<P>, ret_changed: Seq<P>) -> Seq<P> {
    back + changed + ret_changed
}

/// `lends_mut` of the `Main` node of a call.
pub open spec fn spec_call_lends<P>(ret_lent: Seq<P>, lends: Seq<P>) -> Seq<P> {
    ret_lent + lends
}

/// The `Main` node of a call (`docs/ir.md` 6.4: "the summary parts").
///
/// It reads what the callee reads, it changes what the callee changes, and it
/// lends what the callee lends to a function value. A place of a result
/// that the callee lends is read and lent. The operands of the call are
/// `read` and `mention` fragments of their own.
pub fn call_main<V: Copy, P: Copy>(e: &CallEff<P>) -> (f: Frag<V, P>)
    ensures
        f.reads@ == spec_call_reads(e.reads@, e.ret_read@, e.ret_lent@),
        f.mutates@ == spec_call_mutates(e.back@, e.changed@, e.ret_changed@),
        f.lends@ == spec_call_lends(e.ret_lent@, e.lends@),
        f.uses@.len() == 0,
        f.points_into@.len() == 0,
        f.writes_via@.len() == 0,
        f.rebound@.len() == 0,
        f.scope_end@.len() == 0,
        f.unwound@.len() == 0,
{
    let mut f = empty();
    let mut reads = copy_all(e.reads.as_slice());
    push_all(&mut reads, e.ret_read.as_slice());
    push_all(&mut reads, e.ret_lent.as_slice());
    let mut mutates = copy_all(e.back.as_slice());
    push_all(&mut mutates, e.changed.as_slice());
    push_all(&mut mutates, e.ret_changed.as_slice());
    let mut lends = copy_all(e.ret_lent.as_slice());
    push_all(&mut lends, e.lends.as_slice());
    f.reads = reads;
    f.mutates = mutates;
    f.lends = lends;
    f
}

/// Some place of `ms` invalidates a reference to `p`, by the rule-3 test
/// `inv` (`strict_prefix` and `crosses_unstable` of `spec/weft.dl`).
pub open spec fn spec_any_inv<P>(ms: Seq<P>, p: P, inv: spec_fn(P, P) -> bool) -> bool {
    exists|j: int| 0 <= j < ms.len() && #[trigger] inv(ms[j], p)
}

/// `invalidated_at` of a reference to `p` at a node with these
/// `mutates_at` and `lends_mut` facts and no `writes_via` and no wildcard
/// place: the first and the fourth `invalidated_at` rule of
/// `spec/weft.dl`, with `inv` the rule-3 test.
pub open spec fn spec_kills<P>(mutates: Seq<P>, lends: Seq<P>, p: P, inv: spec_fn(P, P) -> bool) -> bool {
    spec_any_inv(mutates, p, inv) || spec_any_inv(lends, p, inv)
}

/// `spec_any_inv` of a concatenation.
pub proof fn lemma_any_inv_concat<P>(a: Seq<P>, b: Seq<P>, p: P, inv: spec_fn(P, P) -> bool)
    ensures
        spec_any_inv(a + b, p, inv) == (spec_any_inv(a, p, inv) || spec_any_inv(b, p, inv)),
{
    let ab = a + b;
    if spec_any_inv(ab, p, inv) {
        let j = choose|j: int| 0 <= j < ab.len() && #[trigger] inv(ab[j], p);
        if j < a.len() {
            assert(inv(a[j], p));
        } else {
            assert(ab[j] == b[j - a.len()]);
            assert(inv(b[j - a.len()], p));
        }
    }
    if spec_any_inv(a, p, inv) {
        let j = choose|j: int| 0 <= j < a.len() && #[trigger] inv(a[j], p);
        assert(ab[j] == a[j]);
        assert(inv(ab[j], p));
    }
    if spec_any_inv(b, p, inv) {
        let j = choose|j: int| 0 <= j < b.len() && #[trigger] inv(b[j], p);
        assert(ab[j + a.len()] == b[j]);
        assert(inv(ab[j + a.len()], p));
    }
}

/// **The kills of a call.** The `Main` node of a call invalidates a
/// reference to `p` if and only if a place that the callee changes (each
/// of `back`, `changed`, `ret_changed`) or lends (`ret_lent`, `lends`)
/// invalidates it. Thus no part of the summary is lost.
pub proof fn lemma_call_kills<P>(
    back: Seq<P>,
    changed: Seq<P>,
    ret_changed: Seq<P>,
    ret_lent: Seq<P>,
    lends: Seq<P>,
    p: P,
    inv: spec_fn(P, P) -> bool,
)
    ensures
        spec_kills(spec_call_mutates(back, changed, ret_changed), spec_call_lends(ret_lent, lends), p, inv) == (
        spec_any_inv(back, p, inv) || spec_any_inv(changed, p, inv) || spec_any_inv(ret_changed, p, inv)
            || spec_any_inv(ret_lent, p, inv) || spec_any_inv(lends, p, inv)),
{
    lemma_any_inv_concat(back, changed, p, inv);
    lemma_any_inv_concat(back + changed, ret_changed, p, inv);
    lemma_any_inv_concat(ret_lent, lends, p, inv);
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

impl<P> Default for CallEff<P> {
    fn default() -> Self {
        Self {
            reads: Vec::new(),
            back: Vec::new(),
            changed: Vec::new(),
            ret_changed: Vec::new(),
            ret_read: Vec::new(),
            ret_lent: Vec::new(),
            lends: Vec::new(),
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
            lends: Vec::new(),
            rebound: Vec::new(),
            scope_end: Vec::new(),
            unwound: Vec::new(),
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
    fn bind_rebinds_and_points_into_each_ref() {
        let f: Frag<u32, u32> = bind(3, &[5, 6]);
        assert_eq!(f.rebound, vec![3]);
        assert_eq!(f.points_into, vec![(3, 5), (3, 6)]);
    }

    #[test]
    fn end_gives_scope_end_or_unwound() {
        let f: Frag<u32, u32> = end(&[1, 2], false);
        assert_eq!(f.scope_end, vec![1, 2]);
        assert!(f.unwound.is_empty());
        let f: Frag<u32, u32> = end(&[1, 2], true);
        assert_eq!(f.unwound, vec![1, 2]);
        assert!(f.scope_end.is_empty());
    }

    #[test]
    fn call_main_reads_changes_and_lends() {
        let e = CallEff {
            reads: vec![1],
            back: vec![2],
            changed: vec![3],
            ret_changed: vec![4],
            ret_read: vec![5],
            ret_lent: vec![6],
            lends: vec![7],
        };
        let f: Frag<u32, u32> = call_main(&e);
        assert_eq!(f.reads, vec![1, 5, 6]);
        assert_eq!(f.mutates, vec![2, 3, 4]);
        assert_eq!(f.lends, vec![6, 7]);
        assert!(f.uses.is_empty() && f.rebound.is_empty());
    }

    #[test]
    fn extend_appends_each_list() {
        let mut f = read(&access());
        f.extend(&mention(&access()));
        assert_eq!(f.uses, vec![1, 2, 1, 2]);
        assert_eq!(f.reads, vec![10, 11, 20, 30, 20]);
    }
}

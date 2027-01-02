//! The mirror of the reference fragment of a component for the embedding
//! check (`weft_verified::ir_embed`; track P stage P4, part 2; the design:
//! `docs/plan/p4-l2ir.md`).
//!
//! [`mirrors`] builds the mirror of each body from the IR statements of the fact nodes and
//! from the facts. The instruction of a node that binds a reference comes
//! from its IR statement: a `Ref` of a whole local is a `Borrow`, a `Ref` of
//! `(*s)[i]` is a `Child` with label 0, a `Ref` of
//! `(*s).f[i]` is a `Child` of the variable of `s`, and a copy of a
//! reference local is a `Copy`. The check then compares the groups and the
//! facts of the checker with these instructions. Each other node is the
//! `Main` node of a call in B1: it uses the references that the facts use
//! there, and it changes the place of each reference that the facts mutate
//! there.
//!
//! Each closure body and each clause body of the component is an island of
//! the facts, with an entry node of its own (part 3, second step). Each one
//! is a mirror of its own ([`mirrors`]).
//!
//! The reference parameters (the kills at the entry node of parameter
//! locals) are bound at the start. The entry of a closure body or a clause
//! body binds all its kills at the start, and the captured references of the
//! maker that the body uses are parameters too. For a local with versions, a binding
//! statement binds the version whose group fits its instruction; each other
//! kill of a version is its end (part 3).
//!
//! B2+ (track P stage P8, part 2): a variable that a node of the body
//! binds to a new closure, or to a copy of such a closure value, is a
//! closure value (`closure_values`). The maker is a `MkClosure` whose
//! captured references are the references that the checker uses at the
//! node, and a copy is a `CopyClo`. A node that runs a closure value (a call
//! of its local) is an `Invoke`, and a node that gives closure values to a
//! call is a `CallClo`. The references that the checker uses there are the
//! explicit arguments, with the `is_mut` flags of a call. A captured
//! reference is mutable when a node that runs its closure value changes it
//! (`closure_kinds`). A function value with no maker in the body (a
//! parameter) stays a reference, as before.
//!
//! The borrowing fragment as built (track P, `docs/plan/core-ir.md` 6):
//! more glue encodings with the instructions that exist.
//!
//! - A kill that binds nothing is the end of the variable (`spec_ends`),
//!   for each variable, when no node reads it before a new binding
//!   (`ends_unread`): the start of a local ends the parts of its old value,
//!   and a part version that is not current ends.
//! - The test of a variant binds its `W` variable as a borrow of the
//!   variant place, as the template does (`templates::bind_variant`).
//! - The start `Live(t)` of the temporary that the value of an assignment
//!   starts with binds the `N` variable of a variant step of the target as
//!   a borrow of the variant place (`templates::live`). A new node right
//!   before it starts `t` (`live_allocs`).
//! - A result with the handle place `h.*` of an `Rc` handle and one group
//!   of its object is a borrow through the handle (`rc_result`), and so is
//!   a borrow through a reference into the object when no `Child` fits
//!   (`rc_via_ref`). The handle must be live at the node.
//! - The `scope` node binds the scope capability as a borrow of the
//!   capability local (`scope_binding`). New nodes start that local before
//!   the `scope` node and end it on an edge that does not go into the scope
//!   body (`scope_frame`).
//! - An aggregate with one operand that holds references, a copy of a part
//!   of a local (`copy x.f`), a write of a part with a variable of its own
//!   (`x.f = t`) and a borrow through the reference of a part
//!   (`&(*x.f).g`) are copies or children of one variable.
//! - An aggregate with no operand that the mirror follows (each operand a
//!   constant or a local whose variables have no place, such as `None`)
//!   and a constant (a function item) bind a new parameter with the
//!   groups of the destination (`fresh_binding`). An operand of an
//!   aggregate can be a part of a local with no dereference (`v[0]`).
//! - A call that changes a place of a local with no used reference above
//!   it (for example a clause that runs at the call) gets a new mutable
//!   reference to the place: a new node before the call borrows it
//!   (`temp_borrow`, `insert_before`).
//! - A `Kept` capture of a reference: `(*env.k)` in the closure body is the
//!   reference of the maker (`through_captures`).
//! - A variable whose places are not group paths and that no node of the
//!   body reads is not in the mirror.
//! - A move of a whole local whose references point behind its `Box` is a
//!   new borrow of the destination (`moved_borrow`, in a retry only).
//! - A variable that a closure body uses, with no use at a run and no `gen`
//!   fact in the body, has no mirror variable (`drop_vars`, in a retry only).
//! - An aggregate with more operands that hold references is a choice of a
//!   copy of each operand (`choice_binding`, in a retry only).
//! - A reference variable that a closure body or a clause body binds (a
//!   captured `r` with a new value in the other body) is a version in the
//!   body: a new mirror variable with the groups of its bindings in the
//!   body, which ends after each node that can run the other body
//!   (`split_rebinds`, in a retry only; `docs/plan/core-ir.md` 6, "New
//!   values of a captured reference in another body as built").
//! - The `Ret` node of a call that runs a closure body that gives a
//!   captured reference `s` a new value uses the old value of `s` and
//!   rebinds `s` in the facts. No code runs at the `Ret` node, so its
//!   instruction does not read `s`. If a later node reads `s`, the `Ret`
//!   node binds it with a borrow of one of its groups (`frame_binds`).
//! - A write of a whole `Kept` capture of a reference in a closure body
//!   (`env.k = t`, from `s = x` with a captured `s`) binds the variable of
//!   `s` in the maker, as an assignment to `s` does (`kept_store`, in a
//!   retry only; `docs/plan/core-ir.md` 6, "A captured reference that a
//!   closure rebinds and then reads as built").
//! - A kill of a reference variable at a node that runs no code and gives
//!   no new value to its local (a part of a captured local that a clause
//!   can write: the facts kill it at each node) is not its end, when a
//!   later node reads it: the variable keeps its value (`idle_kills`, in
//!   a retry only).
//! - A function item constant into a reference variable is a value with
//!   no reference (`More::Empty`), as an aggregate of constants (in a
//!   retry only).
//!
//! Wildcard places (`docs/plan/core-ir.md` 6, "Borrowing model: wildcard
//! places as built"): a place with a wildcard step or a side of a split
//! gives a wildcard group (`EmbedGroup::wild`): the labels before that step,
//! and each group at or below them (`group_path`). The mirror takes the two
//! sides of a split as places that overlap. A one-place wildcard step
//! (the place of the result of one call) is a wildcard step in a second
//! mirror (`Labels`, "One-place wildcard places as wildcard groups"): the
//! mirror is used only if `embed_errors` and `accepts` hold for it. A binding covers a wildcard source only with a wildcard group
//! at or above it (`from_source`, `covers`). A call does not invalidate a
//! reference through an explicit argument that is the reference itself
//! (rule 4 of W0301), and the anchor of a result does not count the
//! argument of the result.
//!
//! Results with no argument above them (`docs/plan/core-ir.md` 6,
//! "Function-value results as built"): a call whose result no argument is
//! above (a function value of a parameter that returns a function value,
//! `Vec.new()` for a vector of references), and each run of a closure
//! value with a result. The callee gives a reference that is valid when it
//! returns, into a group of the result. So the `Ret` node is a borrow of
//! the one group of the result, or a copy of a new parameter with the
//! groups of the result (`fresh_results`).
//!
//! Closure values in a struct or a tuple (`docs/plan/core-ir.md` 6,
//! "Closure values in a struct or a tuple as built"): B2+ reads a closure
//! value as its list of captured references. These are copies of one
//! closure value (`CopyClo`, `closure_values`):
//!
//! - a struct, a tuple or a variant whose only operand that holds
//!   references is a closure value;
//! - a copy of a part (`copy h.f`, also `copy env.k.f` of a `Kept`
//!   capture, `value_through_captures`) whose variable is a closure value;
//! - a write of a part (`h.f = c`) from a closure value.
//!
//! Function values that the mirror reads as references, next to closure
//! values (`docs/plan/core-ir.md` 6, "Function values of calls and scopes
//! as built"):
//!
//! - a copy of a whole local whose used versions are references (a
//!   function value with no maker, such as the result of `id(f)`) into a
//!   closure value is a maker that captures these references
//!   (`fn_value_copy`);
//! - in the retry `Retry::fn_refs`, a local that holds a closure and later
//!   such a function value is a reference: a closure into it is a copy of
//!   its one captured reference, or a value with no reference
//!   (`clo_as_ref`);
//! - in the retry `Retry::clo_aggs`, an aggregate whose operands are
//!   constants or closures with no captures of the mirror is a closure
//!   value with no captures (`closure_temp`);
//! - the value of a `scope` body that is a closure value is a closure
//!   value: the `Exit` node copies it (`exit_dest`, `CopyClo`).
//!
//! - a closure variable that a run of another body gives a new value (a
//!   task or a callback that assigns it): a new node right after the run
//!   makes it again, with a new borrow of each group of its places, and
//!   each maker of its family captures these borrows too
//!   (`foreign_clo_binds`). A run that reads the old value keeps it also
//!   when no later node reads the variable (`read_after_or_at`);
//! - the `Exit` and `PostValue` nodes of a `handle` that end more versions
//!   of the destination give a value to the version that a later node reads
//!   (`ended_at`), and an `AbortValue` node where the facts bind no value
//!   gets a new borrow of the groups of the destination (`abort_binds`);
//! - a mirror that fails the check of the embedding or `accepts` with no
//!   reason of the glue gets the retries of a kill that is not a binding,
//!   and each retry must hold with the nodes that no entry reaches
//!   (`unreached_into`);
//! - in the retry `Retry::clo_aggs`, an aggregate of such aggregates
//!   (`Some(G { x: || print(0) })`) is a closure value with no captures too
//!   (`closure_temp`).
//!
//! A retry of these can add the retry of the reason of its mirror
//! (`stacked_body`, `Retry::with_reason`).
//!
//! A `Kept` capture of a closure value is the cell of the variable: the
//! closure reads the value when it runs. So the maker does not capture it,
//! and each run of the closure value must also get a closure value of that
//! variable (`kept_runs_ok`). A run that gets more closure values is a
//! `CallClo` of all of them. A copy of a part with no reference from a
//! value that holds a closure value (`n = copy t.1`) is a `Nop`.
//!
//! Chains, elements and copies that the mirror does not follow
//! (`docs/plan/core-ir.md` 6, "Chains, elements and copies that the mirror
//! does not follow as built"):
//!
//! - a borrow through a reference into more child groups is a chain of
//!   `Child` instructions, with new references at new nodes before it
//!   (`More::Chain`);
//! - the field of the payload of a variant with one field has no step in
//!   the facts (`steps_fit`);
//! - the value of an element `v[i]` is a part of the value of `v`
//!   (`value_path`);
//! - a copy of a local whose variables have no place, into a variable
//!   with places, is a copy of a new parameter (`untracked`,
//!   `More::Untracked`);
//! - a result with more groups and a root that the body starts is a choice
//!   of borrows (`branch_borrows`).
//! - a call result with a wildcard group and a root that the body starts
//!   is a choice of a borrow of each group, at each depth below a
//!   wildcard group (`descend`). A group of the object of an `Rc` handle
//!   whose handle place is a group of the result too is a borrow through
//!   the handle (B1rc); below a wildcard group, the handle place is a
//!   wildcard group in each variable.
//!
//! Loads (`docs/plan/core-ir.md` 6, "Loads as built"): a copy through a
//! reference (`copy (*r).V.0`, `copy (*r)[i]`, `copy (*x.f).g`) is a
//! `Load` from the variable of `r` (`load_binding`). The held reference is
//! a variable that the checker uses at the node and whose groups the
//! destination covers (the value of the referent, or a version of the
//! slot). If the node uses no other reference, the slot holds a value of
//! the caller, and a new parameter is the held reference (`More::Load`,
//! `fresh_results`).
//!
//! Loops over the elements of a buffer (`docs/plan/core-ir.md` 6, "Loops
//! over the elements of a buffer as built"):
//!
//! - an iterator over the elements of `q` (`it = Iter(elems q)`) holds a
//!   reference to them: it is the borrow `&q[]`, with the step of one
//!   element (`proj_kinds`);
//! - `e = next it` of an element that is not a scalar is a `Copy` of the
//!   iterator (`next_binding`): the element is in the group of the
//!   elements;
//! - the step of an element of a slice joins the step before it
//!   (`FnFacts::child`), so it can add no label (`steps_fit`).
//!
//! Changes that B1 states with more invalidations than the checker
//! (`docs/plan/core-ir.md` 6, "Changes that B1 states with more
//! invalidations as built"): a change of only some places of a reference
//! with more places, a change of a part above a reference into another
//! part, and a capture with more places. The mirror has the larger change
//! (`coarse`): each node gets the invalidations of its instruction in its
//! `gen` facts (`coarse_gens`), also where the checker has no such
//! invalidation. The body is in only when `embed_errors` and `accepts` hold
//! with it, else it is out with the reason of the change. So two places
//! below one unknown place (`b` and `b.items` in one wildcard group) are
//! in when no node reads the place that the larger change kills.
//!
//! Split sides and inline fields (`docs/plan/core-ir.md` 6, "Split sides
//! and inline fields as built"): for a body that is out with a change of a
//! part above a reference, the mirror with fine labels gives a side of a
//! split the group of the elements of its collection, and an inline field
//! a group of its own (`group_path`). The body is in if `embed_errors` and
//! `accepts` hold for that mirror.
//!
//! A call that a `multi` resume runs again (`docs/plan/core-ir.md` 6,
//! "The `Ret` node of a call that a `multi` resume runs again"): a re-entry
//! edge from a `Copy` node goes into the `Ret` node of the call too. A new
//! `CallRet` node before the `Ret` node runs the call again, and the `Main`
//! node is a `Call` (`reentered_rets`). An argument that is invalid or
//! unbound on the re-entry gets a new variable: the path from the `Main`
//! node copies the argument into it, and the re-entry gives it the value
//! of the copy of the callee frame (`reentry_value`, "The arguments of a
//! call that a `multi` resume runs again"). The body is in only if
//! `embed_errors` and `accepts` hold.
//!
//! The copy of the frame that holds a reference (`docs/plan/core-ir.md` 6,
//! "The copy of the frame that holds a reference as built"): the facts
//! keep the value of `h` at a `multi` operation in a second variable `w`
//! (`handlers::replaced_refs`). A new node right after each node that
//! binds `h` before the operation binds `w` to the same value, and a new
//! node before the `Copy` node gives a version of a part the value of `w`
//! (`frame_copy_binds`). The nodes of a choice next to a `Copy` node
//! (`branch_borrows`) come after the new starts of the copied locals too
//! (`reentry_starts`). The body is in only if `embed_errors` and `accepts`
//! hold.
//!
//! A load after a call that changes the storage of its root
//! (`docs/plan/core-ir.md` 6, "Bindings right after a call"): the call
//! (`v.push(x)`) can put a new value into the slot that the load reads, so
//! the held reference is no longer the last store into the slot
//! (`ir_held::held_ok`). The node right after the call binds the held
//! reference again: a choice of a copy of its old value and of a copy of
//! each reference argument of the call that its groups hold
//! (`call_stores`). The mirror is used only if `embed_errors`, `accepts`,
//! `held_ok`, `stores_ok` and `refines` hold for it.
//!
//! Tasks of a function value and moves of a changed handle
//! (`docs/plan/core-ir.md` 6, "Tasks of function values and moved handles
//! as built"):
//!
//! - the handle of a task whose `spawn` runs nothing of the mirror (a
//!   function value of a caller, `s.spawn(f)`) is the result of the
//!   `spawn`: a new node right after it binds the handle, as the `Ret` node
//!   of a call (`opaque_task_binds`), or as a closure value with no
//!   captures;
//! - a call that changes an `rc` object and moves a handle of the object
//!   gets a mutable reference to the handle itself (`moved_cells`), so
//!   B1rc takes the object away there (`fp_handle`). In the retry
//!   `Retry::moved_handles`, a moved handle with no handle place gets a
//!   group of its own also when other handles of the object have one.
//!
//! A body that the fragment does not cover gives an error with the
//! reason. The verified check proves nothing about it.

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{is_one_step, is_wild_step, FnFacts, NodeId, PlaceId, Step, StepKind, VarId};
use weft_ir::{
    AggKind, BodyId, Callee, CaptureMode, DerefKind, IterSource, LocalId, Operand, Place, Proj,
    Rvalue, StmtKind, TermKind,
};
use weft_verified::copies::fact_graph;
use weft_verified::ir_embed::{
    accepts, embed_errors, EmbedBody, EmbedError, EmbedGroup, EmbedInstr, EmbedNode, VarKind,
};
use weft_verified::ir_held::held_ok;
use weft_verified::ir_rc::{rc_ok, EmbedRc};
use weft_verified::ir_refine::{refines, FactGraph, Refinement};
use weft_verified::ir_stores::stores_ok;

use super::nodes::{NodeKey, Phase, TERM};
use super::vars::VarKey;
use super::Component;

/// Why a component is not in the fragment.
pub type Out = &'static str;

/// The labels of the child groups of a component. A child group is the
/// memory behind an unstable step into the heap: the elements of a
/// collection (`Elem`) or the target of a `Box` (`Deref`). Its label names
/// the segment of the place from the start of the parent group to that step:
/// the inline steps (fields, stable elements, variant payloads) and the step
/// itself. Each kind of segment gets one label in the component.
///
/// With `fine` (the second field), a side of a split is the group of the
/// elements of its collection, and an inline field is a group of its own
/// ([`group_path`]).
///
/// With `one` (the third field), a one-place wildcard step is a wildcard
/// step ([`group_path`]).
#[derive(Default)]
struct Labels(BTreeMap<Vec<Step>, u32>, bool, bool);

impl Labels {
    /// The label of segment `seg`.
    fn of(&mut self, seg: &[Step]) -> Result<u32, Out> {
        if let Some(&l) = self.0.get(seg) {
            return Ok(l);
        }
        let l = u32::try_from(self.0.len()).map_err(|_| "too many labels")?;
        self.0.insert(seg.to_vec(), l);
        Ok(l)
    }
}

/// The step goes into a child group: an unstable step into the heap.
const fn into_kid(s: &Step) -> bool {
    s.unstable && matches!(s.kind, StepKind::Elem | StepKind::Deref)
}

/// The group of the steps of a place (B1, with the layout of B3): the
/// group path, the wildcard flag and the full labels. The group path has
/// one label for each step into a child group. An inline step (a field, an
/// element of an array, a variant payload) stays in the allocation of its
/// parent, so it adds no label.
///
/// A wildcard step ([`weft_facts::WILD`]) stands for any place at or below
/// its parent: the group is the wildcard group of the group path above the
/// step (each group at or below it). The full labels go on below the step,
/// with a new segment: they give the instruction of a borrow below a
/// wildcard place ([`from_source`]). A side of a split names some of the
/// elements below its parent, so it is a wildcard step too: the mirror
/// takes the two sides of a split as places that overlap (more kills than
/// the checker; a body where this changes the verdict is out).
///
/// With fine labels ([`Labels`]), a side of a split is the group of the
/// elements of its collection (the step of an element), and an inline
/// field is a group of its own below its parent. A change through one
/// side then does not kill the other side, and a change of one field does
/// not kill a reference below another field. [`mirrors`] uses these
/// groups only for a body that the other groups put out with a change of
/// a part above a reference, and only if the check of the embedding and
/// `accepts` hold. A one-place
/// wildcard step (the place of one reference, such as the result of one
/// call) is not a group path: the checker compares the places inside one
/// one-place wildcard place by their steps (`same_one`). With the third
/// flag of [`Labels`], it is a wildcard step: the wildcard group at its
/// base holds each place that the one-place wildcard place can be, so the
/// mirror has more invalidations than the checker. [`mirrors`] uses these
/// groups only for a body that the other groups put out with this reason,
/// and only if the check of the embedding and `accepts` hold.
fn group_path(labels: &mut Labels, steps: &[Step]) -> Result<PathOf, Out> {
    let mut full = Vec::new();
    let mut base: Option<Vec<u32>> = None;
    let mut seg = Vec::new();
    for s in steps {
        let inline = match s.kind {
            StepKind::Field { .. } | StepKind::Elem | StepKind::Deref => !s.unstable,
            StepKind::Variant { .. } => true,
            StepKind::Seg { .. } => false,
        };
        if is_one_step(s) && !labels.2 {
            return Err(NOT_GROUP_PATH);
        }
        // With fine labels, a side of a split is the group of the elements
        // of its collection: it names some elements, and B1 gives all the
        // elements of a collection one group. So the step is the step of
        // an element.
        if labels.1 && matches!(s.kind, StepKind::Seg { .. }) {
            seg.push(Step {
                kind: StepKind::Elem,
                unstable: s.unstable,
            });
            full.push(labels.of(&seg)?);
            seg.clear();
            continue;
        }
        // A side of a split names some of the elements above it: a place
        // at or below its parent. So it is a wildcard step too.
        if is_wild_step(s) || matches!(s.kind, StepKind::Seg { .. }) {
            if base.is_none() {
                base = Some(full.clone());
            }
            seg.clear();
            continue;
        }
        seg.push(*s);
        // With fine labels, an inline field is a group of its own below its
        // parent: a change of one field does not change the other fields.
        let fine_field = labels.1 && matches!(s.kind, StepKind::Field { .. }) && inline;
        if into_kid(s) || fine_field {
            full.push(labels.of(&seg)?);
            seg.clear();
        } else if !inline {
            return Err(NOT_GROUP_PATH);
        }
    }
    Ok(match base {
        Some(path) => PathOf {
            path,
            wild: true,
            full,
        },
        None => PathOf {
            path: full.clone(),
            wild: false,
            full,
        },
    })
}

/// The group of a place ([`group_path`]).
struct PathOf {
    /// The group path.
    path: Vec<u32>,
    /// The group is a wildcard group.
    wild: bool,
    /// The labels of all the steps into child groups, also below a
    /// wildcard step.
    full: Vec<u32>,
}

/// The places of a reference variable, and their groups in the same order.
type Groups = (Vec<PlaceId>, Vec<EmbedGroup>);

/// A place of a reference variable, with the root, the path and the
/// wildcard flag of its group, and its full labels ([`PathOf`]).
type PlaceGroup = (PlaceId, usize, Vec<u32>, bool, Vec<u32>);

/// The groups of each reference variable: one group for each of its places
/// (a may-point-to set, B1m), each as a root and a path of labels
/// ([`group_path`]). A variable with a place that is not a group gives the
/// reason; a body that touches it is out of the fragment.
///
/// It also gives the group of each place that a node changes
/// (`mutates_at`), with the same labels.
fn groups(
    f: &FnFacts,
    (fine, one): (bool, bool),
    handles: &[PlaceId],
) -> (
    BTreeMap<VarId, Result<Groups, Out>>,
    PlaceGroups,
    FullLabels,
) {
    let mut places: BTreeMap<VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let e = places.entry(v).or_default();
        if !e.contains(&p) {
            e.push(p);
        }
    }
    let mut labels = Labels(BTreeMap::new(), fine, one);
    let vars = places
        .into_iter()
        .map(|(v, ps)| (v, group(f, &mut labels, &ps)))
        .collect();
    // A change of a wildcard place changes a place at or below its base:
    // the change of the base group stands for it (B1 then changes each
    // group below the base, as the wildcard rules of W0301 do).
    let mut changed = BTreeMap::new();
    for &(_, m) in &f.mutates_at {
        if changed.contains_key(&m) {
            continue;
        }
        let g = group(f, &mut labels, &[m])
            .and_then(|(_, gs)| gs.into_iter().next().ok_or("a place with no group"))
            .map(|g| EmbedGroup { wild: false, ..g });
        changed.insert(m, g);
    }
    let mut full = BTreeMap::new();
    for &(_, p) in &f.points_into {
        if let Ok(x) = group_path(&mut labels, &f.place(p).steps) {
            full.insert(p, x.full);
        }
    }
    // The group of each handle place `h.*`: a new reference through a
    // handle has it (`handle_temps`).
    for &hp in handles {
        if let std::collections::btree_map::Entry::Vacant(e) = changed.entry(hp) {
            e.insert(
                group(f, &mut labels, &[hp])
                    .and_then(|(_, gs)| gs.into_iter().next().ok_or("a place with no group")),
            );
        }
    }
    (vars, changed, full)
}

/// The full labels of each place of a reference ([`PathOf`]).
type FullLabels = BTreeMap<PlaceId, Vec<u32>>;

/// The group of each changed place ([`groups`]).
type PlaceGroups = BTreeMap<PlaceId, Result<EmbedGroup, Out>>;

/// The groups of a variable with the places `ps`: one group for each place.
fn group(f: &FnFacts, labels: &mut Labels, ps: &[PlaceId]) -> Result<Groups, Out> {
    let mut gs = Vec::with_capacity(ps.len());
    for &p in ps {
        let info = f.place(p);
        let PathOf { path, wild, .. } = group_path(labels, &info.steps)?;
        let root = usize::try_from(info.root.0).map_err(|_| "a root id out of range")?;
        gs.push(EmbedGroup { root, path, wild });
    }
    Ok((ps.to_vec(), gs))
}

/// A copy of a set of groups.
fn copy_groups(gs: &[EmbedGroup]) -> Vec<EmbedGroup> {
    gs.iter()
        .map(|g| EmbedGroup {
            root: g.root,
            path: g.path.clone(),
            wild: g.wild,
        })
        .collect()
}

/// A mutation of group `m` invalidates a group of `p` (`spec_below` of
/// `ir_embed`): `p` is a strict child group of `m`, or `p` is a wildcard
/// group and one path is a prefix of the other.
fn group_below(m: &EmbedGroup, p: &EmbedGroup) -> bool {
    p.root == m.root
        && if p.wild {
            p.path.starts_with(&m.path) || m.path.starts_with(&p.path)
        } else {
            p.path.len() > m.path.len() && p.path.starts_with(&m.path)
        }
}

/// The two lists name the same groups, in the same order.
fn same_groups(a: &[EmbedGroup], b: &[EmbedGroup]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(x, y)| x.root == y.root && x.path == y.path && x.wild == y.wild)
}

/// The group `g` covers the group with the root `root`, the path `path` and
/// the flag `wild` (`spec_has` of `ir_embed`).
fn covers(g: &EmbedGroup, root: usize, path: &[u32], wild: bool) -> bool {
    g.root == root
        && if g.wild {
            path.starts_with(&g.path)
        } else {
            !wild && g.path == path
        }
}

/// The step kinds of the projections of a borrow below its base. `None` if
/// a projection is not a step of a place of the fragment (a dereference of a
/// reference, all elements, a side of a split).
fn proj_kinds(proj: &[Proj]) -> Option<Vec<StepKind>> {
    proj.iter()
        .map(|x| match x {
            Proj::Field(fi) => Some(StepKind::Field { id: fi.0 }),
            Proj::Variant(vi) => Some(StepKind::Variant { id: vi.0 }),
            // All the elements (`v[]`, the source of an iterator) have the
            // step of one element in the facts (`alpha`): the elements of
            // a buffer are one child group.
            Proj::Index(_) | Proj::Elems => Some(StepKind::Elem),
            Proj::Deref(DerefKind::Box) => Some(StepKind::Deref),
            Proj::Deref(_) | Proj::Split(..) => None,
        })
        .collect()
}

/// The place that a borrow in a closure body names in the maker, through
/// the captures. A reference that the environment holds (`ByMove`, or the
/// cell of a `Kept` capture) is `(*env.k)`: it is the captured reference of
/// the maker. A `ByRef` capture
/// is `(*env.k)` too: it is the captured variable of the maker. Other
/// places stay.
fn through_captures(p: &weft_ir::Program, body: BodyId, q: &Place) -> (BodyId, Place) {
    let (mut b, mut q) = (body, q.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..p.bodies.len() {
        let Some((c, k, mode)) = super::alpha::env_capture(p, b, &q) else {
            break;
        };
        if q.proj.get(1) != Some(&Proj::Deref(DerefKind::Ref)) {
            break;
        }
        let Some((maker, src)) = p.closures.get(c.index()).and_then(|d| {
            d.captures
                .get(k as usize)
                .map(|x| (d.maker, x.source.clone()))
        }) else {
            break;
        };
        let mut next = src;
        match mode {
            // `(*env.k).rest` is `(*src).rest`. A `Kept` capture is the
            // cell of the variable `src` of the maker, so `env.k` is the
            // value of `src` when the closure runs: the facts use the
            // variable of `src` at the node. No reference points into the
            // cell itself (V13); this is a borrow through the reference
            // that the cell holds.
            CaptureMode::ByMove | CaptureMode::Kept => {
                next.proj.extend(q.proj.iter().skip(1).cloned());
            }
            // `(*env.k).rest` is `src.rest`.
            CaptureMode::ByRef => next.proj.extend(q.proj.iter().skip(2).cloned()),
            _ => break,
        }
        b = maker;
        q = next;
    }
    (b, q)
}

/// The place of the maker that a read of a value in a closure body names,
/// through the `Kept` captures. A `Kept` capture is the cell of the
/// variable `src` of the maker, so `env.k.rest` (no dereference) is the
/// value of `src.rest` when the closure runs: the facts use the variable of
/// `src` at the node (as in [`through_captures`]). Other places stay.
fn value_through_captures(p: &weft_ir::Program, body: BodyId, q: &Place) -> (BodyId, Place) {
    let (mut b, mut q) = (body, q.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..p.bodies.len() {
        let Some((c, k, CaptureMode::Kept)) = super::alpha::env_capture(p, b, &q) else {
            break;
        };
        if q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) {
            break;
        }
        let Some((maker, mut next)) = p.closures.get(c.index()).and_then(|d| {
            d.captures
                .get(k as usize)
                .map(|x| (d.maker, x.source.clone()))
        }) else {
            break;
        };
        next.proj.extend(q.proj.iter().skip(1).cloned());
        b = maker;
        q = next;
    }
    (b, q)
}

/// The locals (of the maker, or of an outer maker) whose whole value a
/// `Kept` capture of closure `cid` holds. Closure `cid` is made in body
/// `body`. A `Kept` capture is the cell of the variable: the closure reads
/// the value of the variable when it runs, not when it is made.
fn kept_sources(
    p: &weft_ir::Program,
    body: BodyId,
    cid: weft_ir::ClosureId,
) -> BTreeSet<(BodyId, LocalId)> {
    let Some(d) = p.closures.get(cid.index()) else {
        return BTreeSet::new();
    };
    d.captures
        .iter()
        .filter(|c| c.mode == CaptureMode::Kept)
        .filter_map(|c| {
            let (b, q) = value_through_captures(p, body, &c.source);
            q.proj.is_empty().then(|| own(p, b, q.local))
        })
        .collect()
}

/// The move path of the part of a local that holds the value of place `q`
/// of body `b` (no dereference). For a place below an element of a
/// collection (`v[i]`, `x.f[i].g`), it is the move path above the first
/// element step: a move path stops at an element (`transfer::move_path`).
/// The value of an element is a part of the value of the collection, so
/// it holds some of the references of that value (B1m: one reference with
/// the set of the places of the value). `None` if `q` has a dereference,
/// all elements or a side of a split, or no move path.
fn value_path(
    p: &weft_ir::Program,
    b: BodyId,
    q: &Place,
) -> Option<(crate::analysis::Key, Vec<crate::analysis::PathStep>)> {
    let at = q
        .proj
        .iter()
        .position(|x| matches!(x, Proj::Index(_)))
        .unwrap_or(q.proj.len());
    let (pre, post) = q.proj.split_at(at);
    if !post
        .iter()
        .all(|x| matches!(x, Proj::Index(_) | Proj::Field(_) | Proj::Variant(_)))
    {
        return None;
    }
    let above = Place {
        local: q.local,
        proj: pre.to_vec(),
    };
    crate::analysis::transfer::move_path(p, b, &above)
        .ok()
        .flatten()
}

/// The local that owns local `l` of body `b`: the site local of an upvar.
fn own(p: &weft_ir::Program, b: BodyId, l: LocalId) -> (BodyId, LocalId) {
    super::alpha::owner_local(p, b, l).unwrap_or((b, l))
}

/// The number of steps of place `p`.
fn place_depth(f: &FnFacts, p: PlaceId) -> usize {
    let mut n = 0;
    let mut cur = f.place(p).parent;
    while let Some(q) = cur {
        n += 1;
        cur = f.place(q).parent;
    }
    n
}

/// A call changes only some places of a reference with more places, and
/// B1m changes each of them: the checker does not invalidate each variable
/// below the other places.
const COARSE_MORE_PLACES: &str = "a change of one place of a reference with more places";

/// A change through a reference at an inline part whose group is above the
/// group of a reference into another part: B1 changes the whole group, so
/// it invalidates more than the checker, which compares the places.
const COARSE_PART_ABOVE: &str = "a change of a part above a reference into another part";

/// A place with a one-place wildcard step, or with a step that is not
/// inline and not into a child group ([`group_path`]).
const NOT_GROUP_PATH: &str = "a place that is not a group path";
/// A copy of a closure value whose source no used variable is
/// ([`binding_into`]), or a copy of [`whole_clo_copy`] that the mirror
/// does not hold.
const CLO_COPY_NO_USE: Out = "a copy of a closure value with no use";

/// A kill of a variable that the mirror does not bind, read by a later
/// node ([`ends_unread`]).
const KILL_NOT_BOUND: Out = "a kill that is not a binding or the end of a version";
/// A join of versions whose mirror fails the check of the embedding or
/// `accepts`.
const JOIN_FAILS: Out =
    "a join of versions of a local that the checker facts of the joined variable do not accept";
/// A load of a slot that no variable that the node uses holds, at a node
/// that uses other references ([`load_binding`]).
const LOAD_OTHERS: Out = "a load of a slot that no used variable holds";
const KEPT_RUNS: Out = "a run of a closure value with no use of what it keeps";
/// Two edges into a node with other locals ([`live_locals`]), or a re-entry
/// whose starts do not fit ([`reentry_starts`]). A retry gives each set of
/// the edges into the `Copy` node of a re-entry its own starts
/// ([`Retry::rows`]).
const LOCALS_JOIN: Out = "locals that differ at a join";
/// A maker that captures a closure value that no `Kept` capture of it reads
/// ([`binding_into`]). A retry reads a closure value in a part of a local
/// through the `Kept` capture of the local ([`Retry::kept_parts`]).
const CLO_CAPTURES_CLO: Out = "a closure value that captures a closure value";
/// Makers of one closure family that capture other references, or joins of
/// other families ([`closure_kinds`]), when the mirror does not hold with
/// the captures of all the makers.
const OTHER_CAPTURES: Out = "closure values of one family with other captures";

/// An aggregate into a closure value with no operand that holds a
/// reference of the mirror ([`binding_into`]). The retry
/// [`Retry::clo_aggs`] reads it as a closure value with no captures.
const CLO_AGG_OUT: Out = "a closure value that is not in the fragment";

/// The reason of a binding that no version of the facts fits.
const NO_VERSION: Out = "no version fits the binding";

/// A closure value whose family has no maker in the mirror
/// ([`closure_kinds`]). A retry gives a family that no instruction binds or
/// reads no captured references ([`Retry::unmade`]).
const NO_MAKER: Out = "a closure value with no maker in the body";

/// A variable that a closure body or a clause body uses, that the body does
/// not bind, and that no run in another body uses.
const UNRUN: Out = "a captured reference with no use at a run";

/// A binding that the fragment does not cover ([`statement_binding`]).
const NOT_IN_FRAGMENT: Out = "a binding that is not in the fragment";
/// The reason of a load that the mirror cannot follow ([`load_binding`]).
/// A retry follows a load through a `Box` or an `Rc` handle
/// ([`Retry::owners`]).
const LOAD_OUT: Out = "a load that is not in the fragment";
/// The reason of a borrow of a local that has no root in the facts
/// ([`ref_binding`]). A retry reads a place of a `Kept` capture as a place
/// of the maker ([`Retry::kept`]).
const ROOTLESS: Out = "a borrow of a local with no root";
/// The reason of a change of a place that no reference of the mirror can
/// stand for. A retry gives each handle local of an `rc` group root with
/// no handle place a group `h.*` ([`Retry::handles`]).
const NO_REF: Out = "a change of a place with no reference to it";
/// The reason of a borrow outside the fragment, such as a borrow through an
/// `Rc` handle in a field (`&(*(*s).h).items`). A retry takes a handle in a
/// field of a root as a handle of B1rc ([`Retry::handles`],
/// [`field_handles`]).
const BORROW_OUT: Out = "a borrow that is not in the fragment";
/// The reason of a kill at the entry of a variable that is not a version
/// of a parameter. A retry takes a version of a part of a parameter as a
/// parameter ([`Retry::parts`]).
const ENTRY_KILL: Out = "a kill at the entry that is not a parameter";

/// A closure value that captures a reference with more places: B1m
/// changes each place of the captured reference at a run.
const COARSE_CAPTURE: &str = "a closure value that captures a reference with more places";

/// True if place `a` is a strict prefix of place `b`.
fn strictly_above(f: &FnFacts, a: PlaceId, b: PlaceId) -> bool {
    let mut cur = f.place(b).parent;
    while let Some(q) = cur {
        if q == a {
            return true;
        }
        cur = f.place(q).parent;
    }
    false
}

/// The local of each variable of the owner of a local: its `S` variable
/// and the variables of its versions.
pub(super) fn locals_of(c: &Component) -> BTreeMap<VarId, (BodyId, LocalId)> {
    let mut out = BTreeMap::new();
    for key in c.emitted.vars.keys() {
        if let VarKey::S(b, l) = key {
            if let Some(v) = c.emitted.vars.get(key) {
                out.insert(v, (*b, *l));
            }
        }
    }
    for part in &c.emitted.parts {
        if part.steps.is_empty() {
            for &v in &part.vars {
                out.insert(v, part.key);
            }
        }
    }
    out
}

/// A `W` variable of a mirror and its variant.
type Tested = (usize, u32);

/// A binding (the variable and its instruction).
type Binding = (usize, EmbedInstr);

/// A binding of a statement, with what the instruction needs more.
type Bound = (usize, EmbedInstr, More);

/// What the instruction of a binding needs more (`Bound`).
#[derive(Debug, PartialEq, Eq)]
enum More {
    /// Nothing.
    No,
    /// The labels of the child groups between the source and the last
    /// label of a `Child` (a chain: `&(*s)[i].f[j]` is `&(*t)[j]` with
    /// `t = &(*s)[i]`).
    Chain(Vec<u32>),
    /// A copy of a whole local that the mirror does not follow
    /// (`untracked`). The instruction is a `Nop` until `one_body` gives
    /// the copy a new parameter as its source (`fresh_results`).
    Untracked,
    /// A borrow through the `Rc` handle with this root (B1rc): the
    /// instruction is a `BorrowPath` of the group root of the object type.
    Rc(usize),
    /// As `Rc`, for a borrow through a reference into the object
    /// (`rc_via_ref`): the handle must be live at the node.
    RcVia(usize),
    /// A load (`copy (*r).p`) with the source `src`, of a slot that no
    /// variable that the node uses holds: a value of the caller. The
    /// instruction is a `Nop` until `one_body` gives the load a new
    /// parameter as the held reference (`fresh_results`).
    Load(usize),
    /// An aggregate with more operands that hold references
    /// ([`Retry::joins`]): the instruction copies the first one, and a new
    /// node next to the node copies each of these (`branch_borrows`).
    Choice(Vec<usize>),
    /// An aggregate of constants only ([`Retry::joins`]): the value holds no
    /// reference. As `Untracked`, but `fresh_results` can borrow the groups
    /// of the destination at the node.
    Empty,
    /// A maker that captures closure values and these references
    /// ([`Retry::clo_refs`]): the instruction is a `JoinClo` of the closure
    /// values, and a new closure value that captures the references joins
    /// it too ([`clo_ref_temps`]).
    CloRefs(Vec<usize>),
}

/// The variables of a mirror and what the glue knows of each one.
struct VarView<'a> {
    /// The used versions of the local of the owner (body, local) at the
    /// node.
    used: &'a dyn Fn((BodyId, LocalId)) -> Vec<usize>,
    /// The places of a variable, each with its group.
    group: &'a dyn Fn(usize) -> Option<Vec<PlaceGroup>>,
    /// The local of the owner of a variable.
    local: &'a dyn Fn(usize) -> Option<(BodyId, LocalId)>,
    /// The local whose value holds a closure variable: the local of the
    /// owner, and with [`Retry::kept_parts`] also the local of a part with a
    /// variable of its own (`h.f`).
    clo_local: &'a dyn Fn(usize) -> Option<(BodyId, LocalId)>,
    /// B2+: the variable is a closure value.
    clo: &'a dyn Fn(usize) -> bool,
    /// The variables that the checker uses at the node.
    all_used: &'a [usize],
    /// The killed `W` variables of the tests of base place `q` of body `b`
    /// at the node, each with its variant.
    tests: &'a dyn Fn(BodyId, &Place) -> Vec<Tested>,
    /// The killed `N` variables at the node of the assignments whose value
    /// starts with temporary `t` of body `b`, each with its base place and
    /// its variant.
    named: &'a dyn Fn(BodyId, LocalId) -> Vec<(usize, Place, u32)>,
    /// Some variable of the mirror holds a part or all of the value of the
    /// local of the owner.
    holds: &'a dyn Fn((BodyId, LocalId)) -> bool,
    /// The used variables at the node that hold the value of place `q` of
    /// body `b` with no dereference: the versions of the deepest part above
    /// `q` with a variable of its own, else the versions of the local.
    part_srcs: &'a dyn Fn(BodyId, &Place) -> Vec<usize>,
    /// Set when a load of a slot that no used variable holds takes a new
    /// parameter as its held reference while the node uses other
    /// references ([`LOAD_OTHERS`]).
    loose_load: &'a Cell<bool>,
    /// The killed versions at the node of the part with a variable of its
    /// own that place `q` of body `b` names (a move path below a local).
    part_dsts: &'a dyn Fn(BodyId, &Place) -> Vec<usize>,
    /// Set when a copy of a whole local binds a closure value from a used
    /// variable that no version of the local is ([`whole_clo_copy`]). The
    /// mirror must then hold (`one_body`).
    loose_clo: &'a Cell<bool>,
    /// Set when a closure that captures closure values only holds them
    /// (`JoinClo`, [`binding_into`]). The mirror must then hold, else the
    /// body is out with [`CLO_CAPTURES_CLO`].
    clo_join: &'a Cell<bool>,
    /// A function item constant into a closure value is a closure value
    /// with no captures ([`Retry::fn_items`]).
    fn_items: bool,
    /// A closure into a reference variable is a copy of its captured
    /// reference ([`Retry::fn_refs`], [`clo_as_ref`]).
    fn_refs: bool,
    /// An aggregate of closures with no captures into a closure value is a
    /// closure value with no captures ([`Retry::clo_aggs`]).
    clo_aggs: bool,
    /// A maker that captures closure values and references holds a new
    /// closure value with the references ([`Retry::clo_refs`]).
    clo_refs: bool,
    /// With [`Retry::moved_parts`], the one variable of the mirror of a
    /// local that the facts move at the node, else `None`.
    moved: &'a dyn Fn((BodyId, LocalId)) -> Option<usize>,
    /// Set to the variable of `moved` that a binding reads: the node uses
    /// it too.
    moved_use: &'a Cell<Option<usize>>,
    /// A move of a whole local whose references point behind its `Box` is a
    /// new borrow of the destination ([`Retry::moves`], [`moved_borrow`]).
    moves: bool,
    /// An aggregate with more operands that hold references is a choice of
    /// copies ([`Retry::joins`]).
    joins: bool,
    /// A load through a `Box` or an `Rc` handle reads a part of the value
    /// of the owner ([`Retry::owners`], [`above_box`]).
    owners: bool,
    /// A borrow of a place of a `Kept` capture with no dereference is a
    /// borrow of the place of the maker ([`Retry::kept`]).
    kept: bool,
    /// A load through an `Rc` handle whose owner holds no reference of
    /// the slot copies a used variable that holds it ([`Retry::handles`]).
    handles: bool,
    /// The variable gets a version with fewer groups ([`Retry::rebinds`]):
    /// a copy from it needs no destination group for each of its groups.
    /// The check of the embedding of the mirror decides the groups.
    split: &'a dyn Fn(usize) -> bool,
    /// [`Retry::bare`]: an operand that is a whole local with no variable
    /// in the mirror and no place holds no reference ([`placeless`]).
    bare: bool,
    /// [`Retry::mixed`].
    mixed: bool,
    /// [`Retry::empties`].
    empties: bool,
    /// [`Retry::kept_stores`].
    kept_stores: bool,
    /// [`Retry::widen`]: a borrow through a reference with more groups
    /// whose children have other labels is a copy ([`widen_copies`]).
    widen: bool,
}

/// The retries of [`mirrors`] for one body. The caller keeps the mirror of
/// a retry only if the check of the embedding and `accepts` hold for it,
/// and if it refines the facts.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Retry {
    /// The makers of one closure family capture the references of all of
    /// them ([`closure_kinds`]).
    merge: bool,
    /// A function item constant (`f = const noop`) is a closure value with
    /// no captures ([`closure_values`]), so a local that holds a function
    /// item and later a closure value is one closure value.
    fn_items: bool,
    /// A move of a whole local takes along the references that point
    /// behind its `Box` (`transfer::relocate_moved`): the destination is a
    /// new borrow of its own group ([`moved_borrow`]).
    moves: bool,
    /// A variable that a closure body or a clause body uses, with no use at
    /// a run in another body and no `gen` fact in the body, has no mirror
    /// variable ([`UNRUN`], [`drop_vars`]).
    unrun: bool,
    /// An aggregate with more operands that hold references (`(&a, &b)`,
    /// `More(&v[0], l)`) is a choice of a copy of each operand
    /// (`More::Choice`, `branch_borrows`).
    joins: bool,
    /// A load through a `Box` or an `Rc` handle (`copy (*b).f`) copies the
    /// variable of the owner `b` ([`above_box`], [`LOAD_OUT`]).
    owners: bool,
    /// A borrow of `env.k.rest` with no dereference, for a `Kept` capture
    /// `k` (the test of a variant of a captured value), is a borrow of
    /// `src.rest` of the maker (`value_through_captures`, [`ROOTLESS`]).
    kept: bool,
    /// The entry of the top body binds a version of a part of a parameter
    /// (`f.cur` of a by-value parameter `f`) as a parameter ([`ENTRY_KILL`]).
    parts: bool,
    /// A closure value in a part of a local (`h.f`) that a `Kept` capture
    /// of a maker reads is not a captured reference of the maker: the local
    /// of the part is the local of the closure variable ([`CLO_CAPTURES_CLO`],
    /// [`kept_runs_ok`]).
    kept_parts: bool,
    /// Each handle local of an `rc` group root with no handle place gets
    /// the group `h.*` ([`HANDLE_LABEL`]), so a call that changes the
    /// group root gets a new reference through each such handle
    /// ([`handle_temps`], [`NO_REF`]).
    handles: bool,
    /// A call that changes only some places of a mutable argument with
    /// more places: the argument is not mutable, and a new mutable
    /// reference to each changed place is an argument
    /// ([`COARSE_MORE_PLACES`]).
    narrow: bool,
    /// The edges into the `Copy` node of a re-entry with other locals after
    /// their nodes: each set of these edges gets its own starts of the
    /// copied locals ([`reentry_starts`], [`LOCALS_JOIN`]).
    rows: bool,
    /// A copy into a local whose groups have roots that start after the
    /// copy: a choice of borrows of the groups at the first node that can
    /// read or change the value ([`late_borrows`], [`NOT_AT_ENTRY`]).
    late: bool,
    /// A closure value that captures a reference with more places: each
    /// run of a closure value makes it again right before the run, with the
    /// captured references that are bound there ([`remake_before_runs`],
    /// [`COARSE_CAPTURE`]).
    remake: bool,
    /// With `merge`, a maker that captures fewer references than its family
    /// binds a version of the closure variable of its own: a new mirror
    /// variable with the captured references of that maker and the facts of
    /// the closure variable ([`split_versions`], [`OTHER_CAPTURES`]).
    versions: bool,
    /// A reference variable that a node of another island binds (a
    /// captured `r` that a closure body or a clause body gives a new
    /// value): the nodes of the body use a version of it with the groups
    /// of its bindings in the body ([`split_rebinds`], [`NO_VERSION`],
    /// [`COARSE_CAPTURE`]).
    rebinds: bool,
    /// A local that holds a closure value and later the copy of a function
    /// value with no maker (the result of a call, `x = id(f)`) is a
    /// reference, not a closure value ([`closure_values`],
    /// [`OTHER_CAPTURES`]). A closure that the local holds is then a copy of
    /// its one captured reference, or a new parameter if it captures no
    /// reference ([`clo_as_ref`]).
    fn_refs: bool,
    /// An aggregate into a closure value whose operands are constants or
    /// locals that only closures bind, and that hold no reference of the
    /// mirror, is a closure value with no captures ([`CLO_AGG_OUT`]).
    clo_aggs: bool,
    /// A maker that captures closure values and references: a new closure
    /// value right before it captures the references, and the maker holds
    /// it and the closure values (`JoinClo`, [`CLO_CAPTURES_CLO`],
    /// [`clo_ref_temps`]).
    clo_refs: bool,
    /// The `join` of a task into a local that is not a function value
    /// (`Option<fn()>`) whose variable points only into the places of the
    /// handle: the result is a closure value ([`closure_values`],
    /// [`TASK_RET`]). It holds each closure value that the run of the
    /// handle gets ([`task_binds`]).
    clo_rets: bool,
    /// A value node (a `Copy`, `PostValue` or `AbortValue` node) that ends a
    /// reference variable with more groups, or with a wildcard group, that
    /// a later node reads: the node is a new result (`fresh_results`), as
    /// for one group ([`KILL_NOT_BOUND`]).
    values: bool,
    /// The `spawn` of a task that is a function value with no maker in the
    /// body (a reference, such as a captured `f`): the handle is a copy of
    /// it, at a new node right after the `spawn` node ([`task_binds`],
    /// [`KILL_NOT_BOUND`]).
    fn_tasks: bool,
    /// A reference variable that a run of another body gives a new value,
    /// with a wildcard group or a group of an `rc` root: a new parameter
    /// right after the run is its value, as a result with no argument
    /// above it ([`foreign_ref_binds`], `fresh_results`,
    /// [`KILL_NOT_BOUND`]).
    foreign_rets: bool,
    /// The copy of a frame that holds a reference gets a borrow of its one
    /// group right after a node that runs no code where the facts kill it
    /// ([`frame_copy_binds`], [`KILL_NOT_BOUND`]).
    idle_frames: bool,
    /// A move of a part of a local (`x = move t.1`) whose source no used
    /// variable holds, at a node where the facts move the one variable of
    /// the local (a second part of a value that an earlier node moves from
    /// in part): the source is that variable ([`NO_VERSION`],
    /// `VarView::moved`).
    moved_parts: bool,
    /// An assignment to a whole local whose new value is a version that the
    /// mirror leaves out (a variable with a wildcard group, or with a place
    /// that is not a group path, that no node of the island reads), when no
    /// version of the mirror fits the value: the node binds nothing
    /// ([`NO_VERSION`], [`unread_version`]).
    unread: bool,
    /// An operand of an aggregate whose variables have no place holds no
    /// reference, so an aggregate of closure values and such operands is a
    /// closure value ([`closure_values`], [`NO_VERSION`]).
    bare: bool,
    /// An aggregate of closure values and references (`Both(&x, || f())`)
    /// is a closure value: it holds the closure values and a new closure
    /// value that captures the references (`JoinClo`, `More::CloRefs`,
    /// [`NOT_IN_FRAGMENT`]).
    mixed: bool,
    /// The destination of a copy gets the places of its source that it
    /// does not have ([`widen_copies`], [`NO_VERSION`]). A copy of a part
    /// of a local (`copy (e as V).0`) is a copy of the local. A borrow
    /// below the referent of a reference with more groups (`&(*x)[i]`) is
    /// a copy of the reference.
    widen: bool,
    /// A value with no reference (`More::Empty`) whose destination has a
    /// wildcard group with a root that a node starts is a choice of
    /// borrows of the groups at each depth (`fresh_results`, `descend`),
    /// and a local that only constants bind holds no reference
    /// ([`const_temp`], [`NOT_AT_ENTRY`]). A copy of a local whose
    /// variables have no place is a value with no reference too.
    empties: bool,
    /// A closure family with no maker whose variables no instruction binds
    /// or reads (the end of a result that no node reads) has no captured
    /// references ([`closure_kinds`], [`NO_MAKER`]).
    unmade: bool,
    /// The makers of one closure family capture other references: the
    /// family is wide, and each maker keeps its own captured references
    /// ([`closure_kinds`], [`OTHER_CAPTURES`], `EmbedBody::wide`). With
    /// `merge`, a family that holds other families and has a maker with
    /// other captures is wide in the same way.
    covers: bool,
    /// A write of a whole `Kept` capture of a reference in a closure body
    /// (`env.k = t`, from `s = x` with a captured `s`) binds the variable
    /// of the captured local of the maker ([`kept_store`],
    /// [`KILL_NOT_BOUND`]).
    kept_stores: bool,
    /// A kill at a node that runs no code and gives no new value to the
    /// local of a reference variable that a later node reads is not the
    /// end of the variable: the variable keeps its value ([`idle_kills`],
    /// [`KILL_NOT_BOUND`]).
    idle: bool,
    /// A `Copy` node that uses a copy of the frame that holds more versions
    /// of one part binds the one version that holds each group of the copy
    /// ([`frame_copy_binds`]). A retry whose mirror is out runs again with
    /// it (`mirrors`).
    part_versions: bool,
    /// A handle local of an `rc` group root with handle places, with no
    /// handle place itself, that a node moves gets a group of its own
    /// below its root (as `handles`, [`NO_REF`]): a call that changes the
    /// object and moves the handle gets a mutable reference to the handle
    /// (`moved_cells`).
    moved_handles: bool,
}

impl Retry {
    /// This retry with the retry of the chain of [`mirrors`] for the reason
    /// `why` added, or `None` if `why` has no retry or if this retry has it
    /// already. [`stacked_body`] adds them one after the other.
    fn with_reason(self, why: Out) -> Option<Self> {
        let mut r = self;
        if why == OTHER_CAPTURES {
            // A wide family (`covers`) after the merge of the captures.
            if r.merge {
                r.covers = true;
            }
            r.merge = true;
        } else if why == NO_VERSION {
            if r.fn_items && r.moves && r.moved_parts {
                r.unread = true;
                r.bare = true;
                r.clo_aggs = true;
            } else if r.fn_items && r.moves {
                r.moved_parts = true;
            } else {
                r.fn_items = true;
                r.moves = true;
            }
        } else if why == NO_REF {
            // The retries of the stage of `NO_REF`: a group `h.*` of each
            // handle local (`handles`), then a version of a variable that a
            // node of another island binds (`rebinds`).
            if r.handles {
                r.rebinds = true;
            }
            r.handles = true;
            r.owners = true;
            r.moves = true;
            r.fn_items = true;
        } else if why == UNRUN {
            r.unrun = true;
        } else if why == NOT_IN_FRAGMENT {
            r.joins = true;
        } else if why == LOAD_OUT {
            r.owners = true;
        } else if why == ROOTLESS {
            r.kept = true;
        } else if why == ENTRY_KILL {
            r.parts = true;
        } else if why == CLO_CAPTURES_CLO {
            if r.kept_parts {
                r.clo_refs = true;
            } else {
                r.kept_parts = true;
            }
        } else if why == COARSE_MORE_PLACES {
            r.narrow = true;
        } else if why == NOT_AT_ENTRY {
            if r.late {
                r.empties = true;
            }
            r.late = true;
        } else if why == LOCALS_JOIN {
            r.rows = true;
        } else if why == COARSE_CAPTURE {
            r.remake = true;
        } else if why == CLO_AGG_OUT {
            // A function item into a closure value (`g = noop`, then
            // `g = || f()`) has the same reason: the retry of `fn_items`.
            if r.clo_aggs {
                r.fn_items = true;
            }
            r.clo_aggs = true;
        } else if why == NO_MAKER {
            r.unmade = true;
        } else if why == TASK_RET {
            r.clo_rets = true;
        } else if why == KILL_NOT_BOUND {
            // A kill at a node that runs no code keeps the value (`idle`)
            // in each step: it changes only a mirror that is out.
            r.idle = true;
            if !r.values {
                r.values = true;
            } else if !r.fn_tasks {
                r.fn_tasks = true;
            } else if !r.foreign_rets {
                r.foreign_rets = true;
            } else {
                r.idle_frames = true;
            }
        } else {
            return None;
        }
        (r != self).then_some(r)
    }
}

/// True if the facts `f` have more than one variable "the copy of the
/// frame that holds `h`" (more `Copy` nodes), or more than one variable
/// with the name `h` (more versions of one part, [`Retry::part_versions`]).
fn shared_frame_copies(f: &FnFacts) -> bool {
    let fc = super::handlers::FRAME_COPY;
    let mut count: BTreeMap<&str, usize> = BTreeMap::new();
    for v in &f.vars {
        *count.entry(v.name.as_str()).or_default() += 1;
    }
    f.vars.iter().any(|v| {
        v.name.strip_prefix(fc).is_some_and(|rest| {
            if count.get(v.name.as_str()).is_some_and(|&n| n > 1) {
                return true;
            }
            let held = rest
                .strip_prefix(" `")
                .and_then(|x| x.strip_suffix('`'))
                .or_else(|| rest.strip_prefix(" the "));
            held.is_some_and(|h| count.get(h).is_some_and(|&n| n > 1))
        })
    })
}

/// [`one_body`] with the retry `retry`. If the mirror is out, the retry for
/// its reason is added ([`Retry::with_reason`]) and the body is mirrored
/// again, at most `STACKED` times. The caller checks the mirror.
fn stacked_body(
    p: &weft_ir::Program,
    cf: (&Component, &BTreeMap<NodeId, NodeKey>),
    gen: &BTreeSet<(VarId, NodeId)>,
    info: VarInfo<'_>,
    (body_id, top, retry): (BodyId, bool, Retry),
    nodes: &[usize],
    succs: &[Vec<usize>],
) -> Result<(EmbedBody, VarMap, RcBorrows), Out> {
    const STACKED: usize = 3;
    let mut r = retry;
    let mut out = one_body(p, cf, gen, info, (body_id, top, r), nodes, succs);
    for _ in 0..STACKED {
        let Err(why) = out else { break };
        let Some(next) = r.with_reason(why) else {
            break;
        };
        r = next;
        out = one_body(p, cf, gen, info, (body_id, top, r), nodes, succs);
    }
    out
}

/// The binding of a copy of the whole local `l` into the closure value
/// `dst`, when no used version of `l` is a closure value.
///
/// - A part of `l` has a closure variable of its own (`h.x`), and the
///   whole local has none: the one used closure variable whose local is
///   `l`, or that has no local, is the source (`CopyClo`).
/// - No variable holds a part of `l`, and the node uses no closure value:
///   the value holds no reference, so it is a closure value with no
///   captures (`MkClosure` with no captures).
///
/// `None` in each other case. The mirror must hold with the binding
/// (`VarView::loose_clo`).
fn whole_clo_copy(l: (BodyId, LocalId), dst: usize, view: &VarView<'_>) -> Option<Bound> {
    let parts: Vec<usize> = view
        .all_used
        .iter()
        .copied()
        .filter(|&i| (view.clo)(i) && (view.local)(i).is_none_or(|x| x == l))
        .collect();
    match parts.as_slice() {
        [src] => Some((dst, EmbedInstr::CopyClo { dst, src: *src }, More::No)),
        [] if !(view.holds)(l) && !view.all_used.iter().any(|&i| (view.clo)(i)) => Some((
            dst,
            EmbedInstr::MkClosure {
                clo: dst,
                caps: Vec::new(),
            },
            More::No,
        )),
        _ => None,
    }
}

/// The most aggregates in one another that [`closure_temp`] follows.
const TEMP_DEPTH: usize = 4;

/// True if the operand `o` of body `b` is a constant, or a local of `b`
/// that each assignment of the body binds to a closure (a temporary
/// `t = closure c()`), with one such assignment at least. A local that each
/// assignment binds to a struct, a tuple, a variant or a vector of such
/// operands (`Some(G { x: || print(0) })`) is such a local too, to a depth
/// of [`TEMP_DEPTH`].
fn closure_temp(p: &weft_ir::Program, b: BodyId, o: &Operand) -> bool {
    closure_temp_at(p, b, o, TEMP_DEPTH)
}

/// [`closure_temp`] with at most `depth` aggregates in one another.
fn closure_temp_at(p: &weft_ir::Program, b: BodyId, o: &Operand, depth: usize) -> bool {
    let q = match o {
        Operand::Const(_) => return true,
        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => q,
        _ => return false,
    };
    let Some(body) = p.bodies.get(b.index()) else {
        return false;
    };
    let into_q = |dest: &Place| dest.local == q.local;
    if body.blocks.iter().any(|blk| match &blk.term.kind {
        TermKind::Call { dest, .. }
        | TermKind::Perform { dest, .. }
        | TermKind::Resume { dest, .. }
        | TermKind::Handle { dest, .. }
        | TermKind::Scope { dest, .. }
        | TermKind::Join { dest, .. }
        | TermKind::Fork { dest, .. }
        | TermKind::IterNext { dest, .. } => into_q(dest),
        TermKind::Spawn { dest, .. } => dest.as_ref().is_some_and(into_q),
        _ => false,
    }) {
        return false;
    }
    let mut made = false;
    for st in body.blocks.iter().flat_map(|blk| &blk.stmts) {
        if let StmtKind::Assign(lhs, rv) = &st.kind {
            if lhs.local == q.local {
                let fits = match rv {
                    Rvalue::Aggregate(AggKind::Closure(_), _) => true,
                    Rvalue::Aggregate(
                        AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
                        ops,
                    ) => {
                        depth > 0
                            && !ops.is_empty()
                            && ops.iter().all(|x| closure_temp_at(p, b, x, depth - 1))
                    }
                    _ => false,
                };
                if !lhs.proj.is_empty() || !fits {
                    return false;
                }
                made = true;
            }
        }
    }
    made
}

/// True if the local `l` of body `b` is a temporary (not a parameter) that
/// only aggregates of constants bind (`_8 = Refs::End()`), with no other
/// binding: its value holds no reference.
fn empty_temp(p: &weft_ir::Program, b: BodyId, l: LocalId) -> bool {
    let Some(body) = p.bodies.get(b.index()) else {
        return false;
    };
    if body.params.contains(&l) {
        return false;
    }
    let into_l = |dest: &Place| dest.local == l;
    if body.blocks.iter().any(|blk| match &blk.term.kind {
        TermKind::Call { dest, .. }
        | TermKind::Perform { dest, .. }
        | TermKind::Resume { dest, .. }
        | TermKind::Handle { dest, .. }
        | TermKind::Scope { dest, .. }
        | TermKind::Join { dest, .. }
        | TermKind::Fork { dest, .. }
        | TermKind::IterNext { dest, .. } => into_l(dest),
        TermKind::Spawn { dest, .. } => dest.as_ref().is_some_and(into_l),
        _ => false,
    }) {
        return false;
    }
    let mut made = false;
    for st in body.blocks.iter().flat_map(|blk| &blk.stmts) {
        if let StmtKind::Assign(lhs, rv) = &st.kind {
            if lhs.local == l {
                let fits = lhs.proj.is_empty()
                    && match rv {
                        Rvalue::Aggregate(
                            AggKind::Struct(_)
                            | AggKind::Tuple
                            | AggKind::Variant(..)
                            | AggKind::Vec,
                            ops,
                        ) => ops.iter().all(|o| const_temp(p, b, o)),
                        _ => false,
                    };
                if !fits {
                    return false;
                }
                made = true;
            }
        }
    }
    made
}

/// True if the operand `o` of body `b` is a whole local whose value holds no
/// reference because its reference fields have no value: a temporary that
/// only one call binds, whose type is a struct with no type arguments, and
/// whose fields that can hold a reference are place fields. The builder
/// writes `Uninit` of each place field of a call result at the start of the
/// next block (ADR 0007, `docs/ir.md` 5.17), and no statement writes a part
/// of the local. So `mk()` in `[mk()]` holds no reference, also when its
/// place field `r: &u64 in self.b[]` points into the destination later.
fn unset_temp(p: &weft_ir::Program, c: &Component, b: BodyId, o: &Operand) -> bool {
    let q = match o {
        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => q,
        _ => return false,
    };
    let Some(body) = p.bodies.get(b.index()) else {
        return false;
    };
    if body.params.contains(&q.local) {
        return false;
    }
    let tys = &c.emitted.tys;
    let Some(decl) = body.locals.get(q.local.index()) else {
        return false;
    };
    let Some(weft_ir::Ty::Adt(a, args)) = tys.try_get(decl.ty) else {
        return false;
    };
    if !args.is_empty() {
        return false;
    }
    let Some(weft_ir::ty::AdtKind::Struct(fields)) = tys.adts().get(a.index()).map(|d| &d.kind)
    else {
        return false;
    };
    // The one binding: a call into the whole local, with a next block.
    let mut next = None;
    for blk in &body.blocks {
        let dest = match &blk.term.kind {
            TermKind::Call { dest, .. }
            | TermKind::Perform { dest, .. }
            | TermKind::Resume { dest, .. }
            | TermKind::Handle { dest, .. }
            | TermKind::Scope { dest, .. }
            | TermKind::Join { dest, .. }
            | TermKind::Fork { dest, .. }
            | TermKind::IterNext { dest, .. } => Some(dest),
            TermKind::Spawn { dest, .. } => dest.as_ref(),
            _ => None,
        };
        if dest.is_none_or(|d| d.local != q.local) {
            continue;
        }
        match &blk.term.kind {
            TermKind::Call {
                dest,
                next: Some(nb),
                ..
            } if dest.proj.is_empty() && next.is_none() => next = Some(*nb),
            _ => return false,
        }
    }
    let Some(nb) = next.and_then(|nb| body.blocks.get(nb.index())) else {
        return false;
    };
    let writes = body
        .blocks
        .iter()
        .flat_map(|blk| &blk.stmts)
        .any(|st| matches!(&st.kind, StmtKind::Assign(lhs, _) if lhs.local == q.local));
    if writes {
        return false;
    }
    // The `Uninit` statements at the start of the next block.
    let unset: Vec<&Place> = nb
        .stmts
        .iter()
        .map_while(|st| match &st.kind {
            StmtKind::Uninit(x) => Some(x),
            _ => None,
        })
        .collect();
    fields.iter().enumerate().all(|(i, fd)| {
        if fd.place {
            let Ok(i) = u32::try_from(i) else {
                return false;
            };
            unset
                .iter()
                .any(|x| x.local == q.local && x.proj == [Proj::Field(weft_ir::FieldIdx(i))])
        } else {
            !crate::props::ir_props(tys, fd.ty).holds_refs
        }
    })
}

/// True if the operand `o` of body `b` is a constant, or a whole local that
/// only constants bind (`_3 = const noop`): its value holds no reference.
fn const_temp(p: &weft_ir::Program, b: BodyId, o: &Operand) -> bool {
    let q = match o {
        Operand::Const(_) => return true,
        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => q,
        _ => return false,
    };
    let Some(body) = p.bodies.get(b.index()) else {
        return false;
    };
    if body.params.contains(&q.local) {
        return false;
    }
    let into_q = |dest: &Place| dest.local == q.local;
    if body.blocks.iter().any(|blk| match &blk.term.kind {
        TermKind::Call { dest, .. }
        | TermKind::Perform { dest, .. }
        | TermKind::Resume { dest, .. }
        | TermKind::Handle { dest, .. }
        | TermKind::Scope { dest, .. }
        | TermKind::Join { dest, .. }
        | TermKind::Fork { dest, .. }
        | TermKind::IterNext { dest, .. } => into_q(dest),
        TermKind::Spawn { dest, .. } => dest.as_ref().is_some_and(into_q),
        _ => false,
    }) {
        return false;
    }
    let mut made = false;
    for st in body.blocks.iter().flat_map(|blk| &blk.stmts) {
        if let StmtKind::Assign(lhs, rv) = &st.kind {
            if lhs.local == q.local {
                if !lhs.proj.is_empty() || !matches!(rv, Rvalue::Use(Operand::Const(_))) {
                    return false;
                }
                made = true;
            }
        }
    }
    made
}

/// The binding of a closure into a reference variable ([`Retry::fn_refs`]).
/// The mirror reads a function value as one reference that covers the
/// captured references of its closure (as a parameter of a function type).
/// So the closure is a copy of its one captured reference that the checker
/// uses at the node. If the node uses no variable (a closure with no
/// captures), the value holds no reference: a new parameter with the
/// groups of the destination, which `fresh_results` can borrow at the node
/// (`More::Empty`, as an aggregate of constants). `None` if the node uses a closure value or more than one variable.
fn clo_as_ref(f: &FnFacts, dsts: &[usize], view: &VarView<'_>) -> Option<Bound> {
    if view.all_used.iter().any(|&i| (view.clo)(i)) {
        return None;
    }
    match view.all_used {
        [] => fresh_binding(dsts, view).map(|(dst, instr, _)| (dst, instr, More::Empty)),
        [src] => from_source(f, &[*src], &[], dsts, view),
        _ => None,
    }
}

/// The binding of a copy of a function value with no maker in the body
/// (the result of a call, such as `id(f)`) into the closure value `dst`.
/// The used versions `srcs` of the copied local are references: the
/// mirror reads such a function value as a reference that covers the
/// captured references of its closure. So the copy is a maker of `dst`
/// that captures these references (`MkClosure`). A run of `dst` then uses
/// them, as a run of the copied local does.
///
/// `None` if `srcs` is empty, if a used variable is a closure value, or if
/// the node uses a variable that is not in `srcs`. The mirror must hold
/// with the binding (`VarView::loose_clo`).
fn fn_value_copy(srcs: &[usize], dst: usize, view: &VarView<'_>) -> Option<Bound> {
    if srcs.is_empty()
        || view
            .all_used
            .iter()
            .any(|&i| (view.clo)(i) || !srcs.contains(&i))
    {
        return None;
    }
    let caps = srcs.iter().map(|&i| (i, false)).collect();
    Some((dst, EmbedInstr::MkClosure { clo: dst, caps }, More::No))
}

/// True if the place `d` is the place `s` (or the root place `s`) plus
/// steps of the kinds `kinds`.
///
/// The facts give no step to the field of the payload of a variant with
/// one field: the variant step names that field (`alpha`). So a field kind
/// right after a variant kind can have no step in `d`. The facts also give
/// no step to an element that is inline in its buffer (an element of a
/// slice, `alpha`). Each one is an inline step, so it changes no group.
fn extends(f: &FnFacts, s: PlaceId, d: PlaceId, kinds: &[StepKind]) -> bool {
    let (ss, ds) = (&f.place(s).steps, &f.place(d).steps);
    f.place(s).root == f.place(d).root
        && ds.len() >= ss.len()
        && ds.iter().zip(ss).all(|(a, b)| a == b)
        && steps_fit(
            &ds.iter().skip(ss.len()).map(|x| x.kind).collect::<Vec<_>>(),
            kinds,
            None,
        )
}

/// The step kinds `steps` of the facts are the projection kinds `kinds`,
/// where a field kind right after a variant kind (`prev`) and an element
/// kind can have no step (`extends`).
fn steps_fit(steps: &[StepKind], kinds: &[StepKind], prev: Option<StepKind>) -> bool {
    match (steps.split_first(), kinds.split_first()) {
        (_, None) => steps.is_empty(),
        (s, Some((k, krest))) => {
            let payload = matches!(k, StepKind::Field { .. })
                && matches!(prev, Some(StepKind::Variant { .. }));
            // The element step of a slice joins the element step or the split
            // step before it, so it has no step of its own (`FnFacts::child`).
            let inline = payload || matches!(k, StepKind::Elem);
            (s.is_some_and(|(a, srest)| a == k && steps_fit(srest, krest, Some(*k))))
                || (inline && steps_fit(steps, krest, Some(*k)))
        }
    }
}

/// The binding of statement `st`: the variable that it binds (one of
/// `cands`, the killed variables with a local) and its instruction. For a
/// local with versions, the bound version is the one whose group is the
/// group of the instruction. `None` if the statement binds no reference.
/// `body` is the body of the statement.
///
/// A borrow `&x.p` of a local `x` and a borrow `&(*s).p` through a
/// reference `s` get their instruction from the inline steps and the
/// steps into child groups of `p` (B1 with the layout of B3). For a local,
/// no child group gives a `Borrow`, and more give a `BorrowPath`. Through a
/// reference, no child group gives a `Copy`, and one gives a `Child`.
///
/// The test of a variant `t = discriminant(q)` binds the `W` variable of
/// variant `v` of `q` (`templates::bind_variant`): its facts are the facts
/// of a borrow of the variant place `q.v`. So it gets the instruction of the
/// borrow `&q.v` (`view.tests` gives the `W` variables of `q` in `cands`).
///
/// The start `Live(t)` of the temporary that the value of an assignment
/// starts with binds the `N` variable of a variant step `q.v` of the
/// target (`templates::live`): its facts are the facts of a borrow of the
/// variant place `q.v` too. So it gets the instruction of the borrow `&q.v`
/// (`view.named` gives the `N` variables of `t`).
fn statement_binding(
    p: &weft_ir::Program,
    c: &Component,
    (body, st): (BodyId, &StmtKind),
    cands: &[usize],
    view: &VarView<'_>,
) -> Result<Option<Bound>, Out> {
    if let StmtKind::Live(t) = st {
        for (dst, base, v) in (view.named)(body, *t) {
            let place = super::vars::variant_place(&base, v);
            if let Some(b) = ref_binding(p, c, (body, &place), &[dst], view)? {
                return Ok(Some(b));
            }
        }
        return Ok(None);
    }
    let StmtKind::Assign(lhs, rv) = st else {
        return Ok(None);
    };
    if let Rvalue::Discriminant(q) = rv {
        for (dst, v) in (view.tests)(body, q) {
            let place = super::vars::variant_place(q, v);
            if let Some(b) = ref_binding(p, c, (body, &place), &[dst], view)? {
                return Ok(Some(b));
            }
        }
        return Ok(None);
    }
    // A write of a part `x.p` with a variable of its own binds a version
    // of that part (`view.part_dsts`); a write of a whole local binds a
    // version of the local.
    let dsts: Vec<usize> = if lhs.proj.is_empty() {
        let whole: Vec<usize> = cands
            .iter()
            .copied()
            .filter(|&d| (view.local)(d) == Some(own(p, body, lhs.local)))
            .collect();
        // A local with no variable of its own: the new value of the local
        // is the value of each part with a variable (`view.part_dsts`). The
        // binding gives one version of a part the references of the value
        // (B1m: one reference with the set of the places of the value), and
        // each other kill there is an end of a version (`ends_unread`). If
        // no version of a part fits, the node binds nothing, as before.
        if whole.is_empty() {
            let parts = (view.part_dsts)(body, lhs);
            if parts.is_empty() {
                return Ok(None);
            }
            return Ok(binding_into(p, c, body, (lhs, rv), &parts, view, false)
                .ok()
                .flatten());
        }
        whole
    } else {
        if let Some((mq, kept)) = kept_store(p, body, lhs, cands, view) {
            return binding_into(p, c, body, (&mq, rv), &kept, view, true);
        }
        (view.part_dsts)(body, lhs)
    };
    binding_into(p, c, body, (lhs, rv), &dsts, view, true)
}

/// [`Retry::kept_stores`]: the write `lhs = ..` of a whole `Kept` capture
/// `env.k` in the closure body `body` (the assignment `s = x` to a
/// captured `s`). A `Kept` capture is the cell of the variable `s` of the
/// maker, so the write gives `s` a new value: later reads of `env.k` in the
/// body, and of `s` in the maker after the run, read it. The facts kill the
/// variable of `s` at the node. So the write binds the killed variables of
/// the local `s` that are not closure values (`cands`), as an assignment
/// to the whole local `s` does. Gives the place of the maker and these
/// variables, or `None` if `lhs` is not such a write or no variable fits.
fn kept_store(
    p: &weft_ir::Program,
    body: BodyId,
    lhs: &Place,
    cands: &[usize],
    view: &VarView<'_>,
) -> Option<(Place, Vec<usize>)> {
    if !view.kept_stores || lhs.proj.len() != 1 {
        return None;
    }
    let (_, _, CaptureMode::Kept) = super::alpha::env_capture(p, body, lhs)? else {
        return None;
    };
    let (mb, mq) = value_through_captures(p, body, lhs);
    if mb == body || !mq.proj.is_empty() {
        return None;
    }
    let l = own(p, mb, mq.local);
    let kept: Vec<usize> = cands
        .iter()
        .copied()
        .filter(|&d| (view.local)(d) == Some(l) && !(view.clo)(d))
        .collect();
    (!kept.is_empty()).then_some((mq, kept))
}

/// The binding of the assignment `lhs = rv` to one of the variables
/// `dsts` (`statement_binding`). With `fresh`, a value that holds no
/// reference of the body binds a new parameter (`fresh_binding`). Without
/// it (a part of a local with no variable of its own), such a value binds
/// nothing.
fn binding_into(
    p: &weft_ir::Program,
    c: &Component,
    body: BodyId,
    (lhs, rv): (&Place, &Rvalue),
    dsts: &[usize],
    view: &VarView<'_>,
    fresh: bool,
) -> Result<Option<Bound>, Out> {
    if dsts.is_empty() {
        return Ok(None);
    }
    // B2+: a closure value. The maker captures the references that the
    // checker uses at the node, and a copy copies a closure value.
    //
    // A closure value in a part of a local (`closure_values`): a struct, a
    // tuple or a variant with one operand that holds references, a copy of
    // a part (`copy h.f`) and a write of a part (`h.f = c`) are copies of
    // one closure value.
    if let Some(&dst) = dsts.iter().find(|&&d| (view.clo)(d)) {
        let clo_src = |srcs: Vec<usize>| -> Result<Option<Bound>, Out> {
            let src = srcs
                .into_iter()
                .find(|&i| (view.clo)(i))
                .ok_or(CLO_COPY_NO_USE)?;
            Ok(Some((dst, EmbedInstr::CopyClo { dst, src }, More::No)))
        };
        return match rv {
            Rvalue::Aggregate(AggKind::Closure(cid), _) if lhs.proj.is_empty() => {
                // A closure value that a `Kept` capture reads (`kept_sources`)
                // is not a captured reference: the closure reads the cell of
                // the variable when it runs. Each run of the closure value
                // must use it (`kept_runs_ok`).
                let kept = kept_sources(p, body, *cid);
                let held: Vec<usize> = view
                    .all_used
                    .iter()
                    .copied()
                    .filter(|&i| {
                        (view.clo)(i) && !(view.clo_local)(i).is_some_and(|l| kept.contains(&l))
                    })
                    .collect();
                if !held.is_empty() {
                    // A closure that captures closure values and no other
                    // variable (`|| x` for a closure value `x` that the
                    // closure owns): a run of it can run each of them, so
                    // it is a closure value that holds them (`JoinClo`).
                    // The mirror must hold with it (`VarView::clo_join`).
                    if held.len() == view.all_used.len() {
                        view.clo_join.set(true);
                        return Ok(Some((
                            dst,
                            EmbedInstr::JoinClo { dst, srcs: held },
                            More::No,
                        )));
                    }
                    // A closure that captures closure values and references
                    // (`Retry::clo_refs`): a new closure value captures the
                    // references, and the closure holds it and the closure
                    // values (`clo_ref_temps`). Each other used variable
                    // must be a reference. The mirror must hold with it.
                    let refs: Vec<usize> = view
                        .all_used
                        .iter()
                        .copied()
                        .filter(|i| !held.contains(i))
                        .collect();
                    if view.clo_refs && refs.iter().all(|&i| !(view.clo)(i)) {
                        view.clo_join.set(true);
                        return Ok(Some((
                            dst,
                            EmbedInstr::JoinClo { dst, srcs: held },
                            More::CloRefs(refs),
                        )));
                    }
                    return Err(CLO_CAPTURES_CLO);
                }
                let caps = view
                    .all_used
                    .iter()
                    .filter(|&&i| !(view.clo)(i))
                    .map(|&i| (i, false))
                    .collect();
                Ok(Some((
                    dst,
                    EmbedInstr::MkClosure { clo: dst, caps },
                    More::No,
                )))
            }
            // A function item into a closure value: a closure value with no
            // captures (`Retry::fn_items`).
            Rvalue::Use(Operand::Const(_)) if view.fn_items && lhs.proj.is_empty() => Ok(Some((
                dst,
                EmbedInstr::MkClosure {
                    clo: dst,
                    caps: Vec::new(),
                },
                More::No,
            ))),
            Rvalue::Use(Operand::Copy(s) | Operand::Move(s)) if s.proj.is_empty() => {
                let l = own(p, body, s.local);
                let srcs = (view.used)(l);
                if srcs.iter().any(|&i| (view.clo)(i)) {
                    return clo_src(srcs);
                }
                match whole_clo_copy(l, dst, view).or_else(|| fn_value_copy(&srcs, dst, view)) {
                    Some(b) => {
                        view.loose_clo.set(true);
                        Ok(Some(b))
                    }
                    None => clo_src(srcs),
                }
            }
            Rvalue::Use(Operand::Copy(s) | Operand::Move(s))
                if !s.proj.iter().any(|x| matches!(x, Proj::Deref(_))) =>
            {
                let (sb, s) = value_through_captures(p, body, s);
                let srcs = (view.part_srcs)(sb, &s);
                // A part that holds a function value with no maker in the
                // body (a closure value that a capture reads): a maker of
                // `dst` that captures its references (`fn_value_copy`).
                if !srcs.iter().any(|&i| (view.clo)(i)) {
                    if let Some(b) = fn_value_copy(&srcs, dst, view) {
                        view.loose_clo.set(true);
                        return Ok(Some(b));
                    }
                }
                clo_src(srcs)
            }
            Rvalue::Aggregate(
                AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
                ops,
            ) if lhs.proj.is_empty() => {
                let mut held = Vec::new();
                for o in ops {
                    match o {
                        Operand::Const(_) => {}
                        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => {
                            let l = own(p, body, q.local);
                            if (view.holds)(l) {
                                held.push(l);
                            }
                        }
                        _ => return Err("a closure value that is not in the fragment"),
                    }
                }
                match held.as_slice() {
                    [l] => clo_src((view.used)(*l)),
                    // No operand holds a reference of the mirror, and each
                    // operand is a constant or a local that only closures
                    // bind (a closure with no captures of the mirror, such
                    // as `(|| print(0), 2)`): a closure value with no
                    // captures, as a copy of a local that holds no
                    // reference (`whole_clo_copy`). Only in the retry
                    // `Retry::clo_aggs`. The mirror must hold with it.
                    [] if view.clo_aggs
                        && !view.all_used.iter().any(|&i| (view.clo)(i))
                        && ops.iter().all(|o| {
                            closure_temp(p, body, o) || (view.bare && placeless(p, c, body, o))
                        }) =>
                    {
                        view.loose_clo.set(true);
                        Ok(Some((
                            dst,
                            EmbedInstr::MkClosure {
                                clo: dst,
                                caps: Vec::new(),
                            },
                            More::No,
                        )))
                    }
                    [] => Err(CLO_AGG_OUT),
                    // More closure values in one value (`[f, g]`): a closure
                    // value with the captured references of each one
                    // (`JoinClo`). Each operand must be a closure value.
                    ls => {
                        let mut srcs = Vec::with_capacity(ls.len());
                        // With `mixed`, the used references of the operands
                        // that hold no closure value.
                        let mut refs: Vec<usize> = Vec::new();
                        for &l in ls {
                            let used = (view.used)(l);
                            match used.iter().copied().find(|&i| (view.clo)(i)) {
                                Some(src) => srcs.push(src),
                                None if view.mixed && !used.is_empty() => {
                                    refs.extend(used);
                                }
                                None => return Err("a closure value that is not in the fragment"),
                            }
                        }
                        if refs.is_empty() {
                            return Ok(Some((dst, EmbedInstr::JoinClo { dst, srcs }, More::No)));
                        }
                        // A closure value and references
                        // (`Retry::mixed`): a new closure value captures
                        // the references (`clo_ref_temps`). The mirror must
                        // hold with it.
                        if srcs.is_empty()
                            || view
                                .all_used
                                .iter()
                                .any(|i| !srcs.contains(i) && !refs.contains(i))
                        {
                            return Err("a closure value that is not in the fragment");
                        }
                        view.clo_join.set(true);
                        Ok(Some((
                            dst,
                            EmbedInstr::JoinClo { dst, srcs },
                            More::CloRefs(refs),
                        )))
                    }
                }
            }
            _ => Err("a closure value that is not in the fragment"),
        };
    }
    let f = &c.facts;
    let out = match rv {
        // An iterator over the elements of `q` holds a reference to them:
        // its value is the borrow `&q[]` (`docs/ir.md` 6.4).
        Rvalue::Ref(q) | Rvalue::Iter(IterSource::Elems(q)) => {
            ref_binding(p, c, (body, q), dsts, view)?
        }
        Rvalue::Use(Operand::Copy(s) | Operand::Move(s)) if s.proj.is_empty() => {
            let o = own(p, body, s.local);
            from_source(f, &(view.used)(o), &[], dsts, view)
                .or_else(|| {
                    // With `Retry::empties`, a copy of a temporary whose
                    // values are aggregates of constants holds no
                    // reference (`More::Empty`).
                    (view.empties && empty_temp(p, body, s.local))
                        .then(|| fresh_binding(dsts, view))
                        .flatten()
                        .map(|(dst, instr, _)| (dst, instr, More::Empty))
                })
                .or_else(|| {
                    // A copy of a local that the mirror does not follow: a new
                    // parameter stands for its value (`More::Untracked`). No
                    // variable of the local has a place, so the value holds
                    // no reference of the facts: with `Retry::empties` it is
                    // a value with no reference (`More::Empty`), as the
                    // tail `q` of a list in `rs = q` after `More(x, q)`.
                    let dst = dsts
                        .iter()
                        .copied()
                        .find(|&d| (view.group)(d).is_some_and(|g| !g.is_empty()))?;
                    let more = if view.empties {
                        More::Empty
                    } else {
                        More::Untracked
                    };
                    untracked(p, c, o).then_some((dst, EmbedInstr::Nop, more))
                })
                .or_else(|| match rv {
                    Rvalue::Use(Operand::Move(_)) if view.moves => {
                        moved_borrow(c, (o, own(p, body, lhs.local)), lhs, dsts, view)
                    }
                    _ => None,
                })
        }
        // A part of the value of a local, with no dereference (`copy x.f`,
        // `copy x.V.0`): the value of a variable with references is one
        // reference with a set of groups (B1m), so its part is a copy of it.
        // The source is the variable of the part that holds the place: a
        // version of a part above it, else a version of the local. This is
        // the reading of a whole local with references (a parameter, a
        // copy): one reference with the set of the places of the value.
        Rvalue::Use(Operand::Copy(s) | Operand::Move(s))
            if !s.proj.iter().any(|x| matches!(x, Proj::Deref(_))) =>
        {
            let (sb, s) = value_through_captures(p, body, s);
            let mut srcs = (view.part_srcs)(sb, &s);
            // No used variable holds the part, and the facts move the one
            // variable of the local here (`Retry::moved_parts`): it is the
            // source, and the node uses it.
            if srcs.is_empty() {
                if let Some(m) = (view.moved)(own(p, sb, s.local)) {
                    view.moved_use.set(Some(m));
                    srcs.push(m);
                }
            }
            from_source(f, &srcs, &[], dsts, view)
        }
        // An aggregate (a struct, a tuple, a variant, a vector) with one
        // operand that holds references: its value holds the references of
        // that operand and no other, so it is a copy of it. With two such
        // operands it would hold two references, which is not one copy.
        //
        // An operand can be a part of a local with no dereference (`copy
        // v[i]`, `copy x.f`): its source is the variable of the part
        // (`part_srcs`), as for a copy of a part. An aggregate with no
        // operand that the mirror follows holds no reference of the body:
        // each operand is a constant or a local whose variables have no
        // place. It is a value of the caller, or no reference at all, so a
        // new parameter with the groups of the destination stands for it
        // (`More::Untracked`, `fresh_results`).
        Rvalue::Aggregate(
            AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
            ops,
        ) => {
            let mut held: Vec<Vec<usize>> = Vec::new();
            let mut placeless = true;
            for o in ops {
                match o {
                    Operand::Const(_) => {}
                    Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => {
                        let l = own(p, body, q.local);
                        if (view.holds)(l) {
                            held.push((view.used)(l));
                        } else {
                            placeless &= no_places(p, c, l);
                        }
                    }
                    Operand::Copy(q) | Operand::Move(q)
                        if !q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) =>
                    {
                        let l = own(p, body, q.local);
                        let (sb, q) = value_through_captures(p, body, q);
                        let srcs = (view.part_srcs)(sb, &q);
                        if !srcs.is_empty() {
                            held.push(srcs);
                        } else if (view.holds)(l) {
                            return Err(NOT_IN_FRAGMENT);
                        } else {
                            placeless &= no_places(p, c, l);
                        }
                    }
                    _ => return Err(NOT_IN_FRAGMENT),
                }
            }
            let consts = ops.iter().all(|o| matches!(o, Operand::Const(_)));
            match held.as_slice() {
                [srcs] => from_source(f, srcs, &[], dsts, view),
                [] if consts && fresh && view.joins => {
                    fresh_binding(dsts, view).map(|(dst, instr, _)| (dst, instr, More::Empty))
                }
                // With `Retry::empties`, an operand that is a local that only
                // constants bind (a function item in a temporary) holds no
                // reference: the value is a value with no reference, as for
                // an aggregate of constants (`More::Empty`). So does a call
                // result whose reference fields are place fields with no
                // value (`unset_temp`).
                [] if placeless
                    && fresh
                    && view.empties
                    && ops
                        .iter()
                        .all(|o| const_temp(p, body, o) || unset_temp(p, c, body, o)) =>
                {
                    fresh_binding(dsts, view).map(|(dst, instr, _)| (dst, instr, More::Empty))
                }
                [] if placeless && fresh => fresh_binding(dsts, view),
                more if view.joins => {
                    Some(choice_binding(f, more, dsts, view).ok_or(NOT_IN_FRAGMENT)?)
                }
                _ => return Err(NOT_IN_FRAGMENT),
            }
        }
        // A constant (a function item) holds no reference of the body: a
        // new parameter stands for it, as for an aggregate of constants.
        // With `Retry::empties`, it is a value with no reference
        // (`More::Empty`): `fresh_results` can borrow the groups of the
        // destination at the node.
        Rvalue::Use(Operand::Const(_)) if fresh => {
            fresh_binding(dsts, view).map(|(dst, instr, more)| {
                if view.empties {
                    (dst, instr, More::Empty)
                } else {
                    (dst, instr, more)
                }
            })
        }
        Rvalue::Aggregate(AggKind::Closure(_), _)
            if view.fn_refs && fresh && lhs.proj.is_empty() =>
        {
            clo_as_ref(f, dsts, view)
        }
        // A copy through a reference (`copy (*r).V.0`, `copy (*r)[i]`): a
        // load of a reference that the referent holds (`load_binding`).
        Rvalue::Use(Operand::Copy(s) | Operand::Move(s)) => {
            return load_binding(p, c, (body, s), dsts, view);
        }
        _ => return Err(NOT_IN_FRAGMENT),
    };
    out.map(Some).ok_or(NO_VERSION)
}

/// True if the statement `st` of body `b` at the fact node `n` writes a
/// whole local that has a version in `left_out` that the facts rebind at
/// `n` ([`Retry::unread`]). The mirror leaves that version out, because no
/// node of the island reads it.
fn unread_version(
    p: &weft_ir::Program,
    f: &FnFacts,
    (left_out, locals): (&BTreeSet<VarId>, &BTreeMap<VarId, (BodyId, LocalId)>),
    (b, st): (BodyId, &StmtKind),
    n: usize,
) -> bool {
    let StmtKind::Assign(lhs, _) = st else {
        return false;
    };
    if !lhs.proj.is_empty() {
        return false;
    }
    let l = own(p, b, lhs.local);
    f.rebound_at
        .iter()
        .any(|&(v, m)| m.index() == n && left_out.contains(&v) && locals.get(&v) == Some(&l))
}

/// True if the statement `st` writes a part of a local through fields
/// only (`h.r = ...`).
fn part_write(st: &StmtKind) -> bool {
    matches!(st, StmtKind::Assign(lhs, _)
        if !lhs.proj.is_empty() && lhs.proj.iter().all(|x| matches!(x, Proj::Field(_))))
}

/// The binding of a move `lhs = move o` of a whole local `o` whose
/// references point behind its `Box` ([`Retry::moves`]). The analysis takes
/// these references along (`transfer::relocate_moved`): the target of the
/// `Box` does not move, so after the move they point below the destination
/// local `d`. The fact variable of the destination has the group of the
/// source with the root of `d`.
///
/// The binding is a new borrow of that group (`BorrowPath` of `d`). The node
/// uses the variable of the source, so the check needs it valid at the move.
/// Conditions:
///
/// - `lhs` is `d` or a part of `d` through fields only (inline steps add no
///   label);
/// - the one used variable of `o` has one group: root `o`, a path that is
///   not empty (behind a `Box`), no wildcard;
/// - a destination has one group: root `d`, no wildcard, and its place is
///   the place of the source with the steps of `lhs` above it.
///
/// `None` in each other case.
fn moved_borrow(
    c: &Component,
    (o, d): ((BodyId, LocalId), (BodyId, LocalId)),
    lhs: &Place,
    dsts: &[usize],
    view: &VarView<'_>,
) -> Option<Bound> {
    if !lhs.proj.iter().all(|x| matches!(x, Proj::Field(_))) {
        return None;
    }
    let ro = local_root(c, o)?;
    let rd = local_root(c, d)?;
    if ro == rd {
        return None;
    }
    let srcs: Vec<usize> = (view.used)(o)
        .into_iter()
        .filter(|&i| !(view.clo)(i))
        .collect();
    let [src] = srcs.as_slice() else {
        return None;
    };
    let sg = (view.group)(*src)?;
    let [(ps, rs, path, false, _)] = sg.as_slice() else {
        return None;
    };
    if *rs != ro || path.is_empty() {
        return None;
    }
    let f = &c.facts;
    let kinds = proj_kinds(&lhs.proj)?;
    let src_steps = &f.place(*ps).steps;
    dsts.iter().copied().find_map(|dst| {
        let dg = (view.group)(dst)?;
        let [(pd, r, gd, false, _)] = dg.as_slice() else {
            return None;
        };
        // The place of the destination is the place of the source below
        // `lhs`: the steps of `lhs`, then the steps of the source place.
        let ds = &f.place(*pd).steps;
        let cut = ds.len().checked_sub(src_steps.len())?;
        let (pre, post) = ds.split_at(cut);
        let pre: Vec<StepKind> = pre.iter().map(|x| x.kind).collect();
        let fits = post == src_steps.as_slice() && steps_fit(&pre, &kinds, None);
        (*r == rd && !gd.is_empty() && fits).then(|| {
            (
                dst,
                EmbedInstr::BorrowPath {
                    dst,
                    x: rd,
                    path: gd.clone(),
                },
                More::No,
            )
        })
    })
}

/// The binding of an aggregate with more operands that hold references
/// ([`Retry::joins`]): `held` has the used variables of each such operand.
/// The value holds a reference of each operand, and the variable of the
/// facts has the places of all of them (B1m: one reference with a set of
/// places). Each operand must be a `Copy` into one destination. The node
/// copies the first one, and a new node next to it copies each other one
/// (`More::Choice`, `branch_borrows`): a run takes one of them. So the
/// check needs each operand valid where the destination is used.
fn choice_binding(
    f: &FnFacts,
    held: &[Vec<usize>],
    dsts: &[usize],
    view: &VarView<'_>,
) -> Option<Bound> {
    let mut dst = None;
    let mut srcs = Vec::new();
    for h in held {
        let (d, EmbedInstr::Copy { src, .. }, More::No) = from_source(f, h, &[], dsts, view)?
        else {
            return None;
        };
        if dst.is_some_and(|x| x != d) {
            return None;
        }
        dst = Some(d);
        srcs.push(src);
    }
    let dst = dst?;
    let (&first, rest) = srcs.split_first()?;
    Some((
        dst,
        EmbedInstr::Copy { dst, src: first },
        More::Choice(rest.to_vec()),
    ))
}

/// The binding of a borrow `&(*x.p).rest` through a part `x.p` whose
/// variable has more places than the destination ([`Retry::joins`]): the
/// value of `x` holds more references (`(&a, &b)`), and the variable of the
/// facts has the places of all of them, so no `Copy` or `Child` fits. Each
/// group of the destination is at or below a group of the one source, with
/// no wildcard. A new parameter with the groups of the destination stands
/// for the reference (`More::Untracked`, `fresh_results`): the check needs
/// it valid from the entry to each use, which is stricter than the borrow.
/// The node uses the source, so the check needs it valid there too.
fn part_subset(srcs: &[usize], dsts: &[usize], view: &VarView<'_>) -> Option<Bound> {
    let srcs: Vec<usize> = srcs.iter().copied().filter(|&i| !(view.clo)(i)).collect();
    let [src] = srcs.as_slice() else {
        return None;
    };
    let sg = (view.group)(*src)?;
    dsts.iter().copied().find_map(|dst| {
        let dg = (view.group)(dst)?;
        let below = !dg.is_empty()
            && dg.iter().all(|(_, rd, gd, wd, _)| {
                !wd && sg
                    .iter()
                    .any(|(_, rs, gs, ws, _)| !ws && rs == rd && gd.starts_with(gs))
            });
        below.then_some((dst, EmbedInstr::Nop, More::Untracked))
    })
}

/// The index of the root of local `o` in the groups, if `o` has a root.
fn local_root(c: &Component, o: (BodyId, LocalId)) -> Option<usize> {
    let root = c
        .emitted
        .roots
        .local_roots()
        .find(|(key, _)| *key == o)
        .map(|(_, r)| r)?;
    usize::try_from(c.facts.place(root).root.0).ok()
}

/// The binding of a copy `dst = copy q` through a reference (`q` is
/// `(*r).p` or `x.f.(*r).p`): a `Load` from the reference `r`.
///
/// - The source is the variable of `r`: the used version of the local, or
///   the variable of the part `x.f` (`part_srcs`). `r` has no dereference,
///   and the first dereference of `q` is through a reference. The steps
///   after it are fields, payloads, elements and `Box` targets: the slot
///   is in the referent, or in an allocation that the referent owns.
/// - The held reference is a variable that the checker uses at the node
///   and whose groups a group of the destination covers (the rule of a
///   copy): the value of the referent, or a version of the slot.
/// - Else the slot holds a value of the caller (a heap slot behind a
///   parameter with no store in the body). A new parameter with the groups
///   of the destination is the held reference (`More::Load`,
///   `fresh_results`). If the node uses other references, the body is in
///   only if `embed_errors` and `accepts` hold ([`LOAD_OTHERS`]).
///
/// A `ByRef` capture `(*env.k).p` is the place `x.p` of the maker
/// (`through_captures`): a copy of a part, as in `statement_binding`.
fn load_binding(
    p: &weft_ir::Program,
    c: &Component,
    (body, q): (BodyId, &Place),
    dsts: &[usize],
    view: &VarView<'_>,
) -> Result<Option<Bound>, Out> {
    const OUT: Out = LOAD_OUT;
    let f = &c.facts;
    let (qb, q) = through_captures(p, body, q);
    // A `Box` or an `Rc` dereference above the first dereference of a
    // reference is a step of the value of its owner ([`above_box`]), only
    // in the retry [`Retry::owners`].
    let step = |x: &Proj| match x {
        Proj::Deref(DerefKind::Ref) => true,
        Proj::Deref(_) => !view.owners,
        _ => false,
    };
    let Some(at) = q.proj.iter().position(step) else {
        let srcs = (view.part_srcs)(qb, &above_box(&q));
        if let Some(b) = from_source(f, &srcs, &[], dsts, view) {
            return Ok(Some(b));
        }
        // The slot is in an `rc` object: a used variable that holds a
        // reference of the object, as the copy of a reference.
        if view.handles {
            for &h in view.all_used {
                if (view.clo)(h) || srcs.contains(&h) {
                    continue;
                }
                if let Some(b @ (_, EmbedInstr::Copy { .. }, More::No)) =
                    from_source(f, &[h], &[], dsts, view)
                {
                    return Ok(Some(b));
                }
            }
        }
        return Err(NO_VERSION);
    };
    let (pre, post) = q.proj.split_at(at);
    let Some((Proj::Deref(DerefKind::Ref), rest)) = post.split_first() else {
        return Err(OUT);
    };
    if proj_kinds(rest).is_none() {
        return Err(OUT);
    }
    let srcs = if pre.is_empty() {
        (view.used)(own(p, qb, q.local))
    } else {
        (view.part_srcs)(
            qb,
            &above_box(&Place {
                local: q.local,
                proj: pre.to_vec(),
            }),
        )
    };
    let srcs: Vec<usize> = srcs
        .into_iter()
        .filter(|&i| !(view.clo)(i) && (view.group)(i).is_some_and(|g| !g.is_empty()))
        .collect();
    let [src] = srcs.as_slice() else {
        return Err("a load through a reference that is not one variable");
    };
    let src = *src;
    let others: Vec<usize> = view
        .all_used
        .iter()
        .copied()
        .filter(|&i| i != src && !(view.clo)(i))
        .collect();
    for &h in &others {
        if let Some((dst, EmbedInstr::Copy { src: held, .. }, More::No)) =
            from_source(f, &[h], &[], dsts, view)
        {
            return Ok(Some((dst, EmbedInstr::Load { dst, src, held }, More::No)));
        }
    }
    // No used variable holds the slot as a copy. The node can use other
    // references (the reference to the variant that a `match` tests, the
    // other parameters). The slot then holds a value of the caller too,
    // and a new parameter stands for it. The mirror then needs it valid
    // from the entry, so it has more invalidations than the facts. The
    // body is in only if `embed_errors` and `accepts` hold for it
    // (`one_body_with`), else it is out with [`LOAD_OTHERS`].
    if !others.is_empty() {
        view.loose_load.set(true);
    }
    let dst = dsts
        .iter()
        .copied()
        .find(|&d| (view.group)(d).is_some_and(|g| !g.is_empty()))
        .ok_or(NO_VERSION)?;
    Ok(Some((dst, EmbedInstr::Nop, More::Load(src))))
}

/// The place above the first `Box` or `Rc` dereference of `q` (`q` if it
/// has none). The facts have no part below such a step (`move_path`): the
/// variable of the owner (the `Box` or the `Rc` handle) holds the
/// references of the value behind it. A copy from it gives the destination
/// all the references of the owner. That can be more than the value holds,
/// so the mirror is only stricter. The caller keeps the mirror only if it
/// refines the facts ([`Retry::owners`]).
fn above_box(q: &Place) -> Place {
    let at = q
        .proj
        .iter()
        .position(|x| matches!(x, Proj::Deref(DerefKind::Box | DerefKind::Rc)))
        .unwrap_or(q.proj.len());
    Place {
        local: q.local,
        proj: q.proj.iter().take(at).cloned().collect(),
    }
}

/// True if the mirror does not follow the value of local `o`: no variable
/// of the facts for `o` (the local, a part of it, its cell) has a place
/// (`points_into`). A copy of it into a variable with places is then a
/// value whose references the facts do not give at the copy. Such a
/// reference does not come from a borrow of the body (a borrow gives its
/// variable a place), so it comes from the entry: a parameter (for example
/// a function value that a clause gets) or a capture. A new parameter with
/// the groups of the destination stands for it (`fresh_results`), and the
/// check needs it valid from the entry to the copy.
fn untracked(p: &weft_ir::Program, c: &Component, o: (BodyId, LocalId)) -> bool {
    !vars_of_local(p, c, o).is_empty() && no_places(p, c, o)
}

/// True if the operand `o` of body `b` is a whole local whose variables
/// have no place ([`no_places`]): its value holds no reference.
fn placeless(p: &weft_ir::Program, c: &Component, b: BodyId, o: &Operand) -> bool {
    match o {
        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => {
            no_places(p, c, own(p, b, q.local))
        }
        _ => false,
    }
}

/// No variable of the facts for local `o` (the local, a part of it, its
/// cell) has a place (`points_into`). Also true if `o` has no variable.
fn no_places(p: &weft_ir::Program, c: &Component, o: (BodyId, LocalId)) -> bool {
    let vars = vars_of_local(p, c, o);
    !c.facts.points_into.iter().any(|(v, _)| vars.contains(v))
}

/// The variables of the facts for local `o`: the local, a part of it, its
/// cell.
fn vars_of_local(p: &weft_ir::Program, c: &Component, o: (BodyId, LocalId)) -> BTreeSet<VarId> {
    let mut vars: BTreeSet<VarId> = BTreeSet::new();
    for key in c.emitted.vars.keys() {
        let hit = match key {
            VarKey::S(b, x) | VarKey::C(b, x) => own(p, *b, *x) == o,
            VarKey::H(b, pl) | VarKey::U(b, pl) => own(p, *b, pl.local) == o,
            _ => false,
        };
        if hit {
            if let Some(v) = c.emitted.vars.get(key) {
                vars.insert(v);
            }
        }
    }
    for part in &c.emitted.parts {
        if own(p, part.key.0, part.key.1) == o {
            vars.extend(part.vars.iter().copied());
        }
    }
    vars
}

/// The binding of a value that holds no reference of the body to one of
/// `dsts` (a destination with a group): a new parameter with the groups of
/// the destination stands for it (`More::Untracked`, `fresh_results`).
/// The check then needs the parameter valid from the entry to the node, so
/// the mirror has more invalidations than the value (which has no
/// reference at all, or a reference of the caller).
fn fresh_binding(dsts: &[usize], view: &VarView<'_>) -> Option<Bound> {
    let dst = dsts
        .iter()
        .copied()
        .find(|&d| (view.group)(d).is_some_and(|g| !g.is_empty()))?;
    Some((dst, EmbedInstr::Nop, More::Untracked))
}

/// A child or a copy of a used variable of `srcs` (the versions of one
/// local, or of one part): the pair of a destination (one of `dsts`) and a
/// source whose places fit `kinds` and whose groups fit one instruction. With more places (B1m),
/// each place of the source must have a place of the destination that
/// fits, with the same label.
fn from_source(
    f: &FnFacts,
    srcs: &[usize],
    kinds: &[StepKind],
    dsts: &[usize],
    view: &VarView<'_>,
) -> Option<Bound> {
    for &dst in dsts {
        let Some(dg) = (view.group)(dst) else {
            continue;
        };
        for &src in srcs {
            if (view.clo)(src) {
                continue;
            }
            let Some(sg) = (view.group)(src) else {
                continue;
            };
            if sg.is_empty() {
                continue;
            }
            // The label of the binding: `None` for a copy. A place of the
            // destination that is a place of the source with the steps
            // `kinds` gives it: the full labels below the source place,
            // also below a wildcard step ([`PathOf`]).
            let mut labels: Vec<Vec<u32>> = Vec::new();
            for (ps, rs, _, _, fs) in &sg {
                for (pd, rd, _, _, fd) in &dg {
                    if rd != rs || !fd.starts_with(fs) || !extends(f, *ps, *pd, kinds) {
                        continue;
                    }
                    let this = fd[fs.len()..].to_vec();
                    if !labels.contains(&this) {
                        labels.push(this);
                    }
                }
            }
            // With the label, a group of the destination must cover each
            // group of the source (`spec_all_in` of `ir_embed`): the same
            // place with the steps, or a wildcard group above it.
            let fits = |this: &[u32]| {
                sg.iter().all(|(_, rs, gs, ws, _)| {
                    let grown: Vec<u32> = if *ws {
                        gs.clone()
                    } else {
                        gs.iter().chain(this).copied().collect()
                    };
                    dg.iter().any(|(_, rd, gd, wd, _)| {
                        let d = EmbedGroup {
                            root: *rd,
                            path: gd.clone(),
                            wild: *wd,
                        };
                        covers(&d, *rs, &grown, *ws)
                    })
                })
            };
            let found = labels.iter().find(|l| fits(l)).or_else(|| {
                // The version of a variable of `split` has fewer groups
                // ([`split_rebinds`]): `embed_errors` checks the groups of
                // the binding on the mirror.
                labels.first().filter(|_| (view.split)(src))
            });
            let Some(mut via) = found.cloned() else {
                continue;
            };
            // More labels are a chain of children: the labels before the
            // last one go to new references (`Bound`).
            return match via.pop() {
                Some(label) if via.is_empty() => {
                    Some((dst, EmbedInstr::Child { dst, src, label }, More::No))
                }
                Some(label) => Some((dst, EmbedInstr::Child { dst, src, label }, More::Chain(via))),
                None => Some((dst, EmbedInstr::Copy { dst, src }, More::No)),
            };
        }
    }
    None
}

/// The binding of a borrow through the `Rc` handle at the root `h` (B1rc),
/// with the projections `rest` below the object: a `BorrowPath` of the
/// group root of the object type (`More::Rc`). The destination has the
/// handle place `h.*` and a place below the group root.
/// `weft_verified::ir_rc::rc_ok` checks the conditions of B1rc on the
/// result. `None` if no destination fits.
fn rc_borrow(
    c: &Component,
    h: usize,
    rest: &[Proj],
    dsts: &[usize],
    view: &VarView<'_>,
) -> Result<Option<Bound>, Out> {
    let f = &c.facts;
    let kinds = proj_kinds(rest).ok_or("a borrow that is not in the fragment")?;
    for &dst in dsts {
        let Some(dg) = (view.group)(dst) else {
            continue;
        };
        // The handle place `h.*` of the destination gives the group root.
        let Some(g) = dg.iter().find_map(|(pd, rd, _, _, _)| {
            (*rd == h && c.emitted.roots.is_handle(*pd))
                .then(|| c.emitted.roots.handle_group(*pd))
                .flatten()
        }) else {
            continue;
        };
        let x = usize::try_from(f.place(g).root.0).map_err(|_| "a root id out of range")?;
        for (pd, rd, gd, wd, _) in &dg {
            if *rd != x || *wd || !extends(f, g, *pd, &kinds) {
                continue;
            }
            // Always a `BorrowPath`: B1rc reads a borrow through a handle
            // from a `BorrowPath` (`ir_rc::rc_ok`).
            let instr = EmbedInstr::BorrowPath {
                dst,
                x,
                path: gd.clone(),
            };
            return Ok(Some((dst, instr, More::Rc(h))));
        }
    }
    Ok(None)
}

/// The binding of a borrow `&(*s).rest` through a reference `s` into the
/// object of an `Rc` handle (B1rc), when no `Child` of `s` fits
/// (`from_source`): the child groups of the handle place and of the object
/// can have different labels. The used reference of `s` must have two
/// groups: the handle place `h.*` of the handle root `h`, and a place of
/// the group root `x` of `h`. The destination must have a group of `h`
/// below the handle place, and a place that extends the place of `s` in `x`
/// with the steps `kinds`. Then the binding is a `BorrowPath` of `x`
/// through the handle (`More::RcVia`), as for `&(*h).rest`: while `s` is
/// valid, the handle holds the object that `s` points into. The node still
/// uses `s`, and the mirror must hold with the handle live at the node
/// (`handle_nodes`). `None` if this does not fit.
fn rc_via_ref(
    c: &Component,
    srcs: &[usize],
    kinds: &[StepKind],
    dsts: &[usize],
    view: &VarView<'_>,
) -> Option<Bound> {
    let f = &c.facts;
    let refs: Vec<usize> = srcs.iter().copied().filter(|&v| !(view.clo)(v)).collect();
    let [src] = refs.as_slice() else {
        return None;
    };
    let sg = (view.group)(*src)?;
    let [a, b] = sg.as_slice() else {
        return None;
    };
    for (hs, os) in [(a, b), (b, a)] {
        if hs.3 || os.3 || hs.2.is_empty() || !c.emitted.roots.is_handle(hs.0) {
            continue;
        }
        let Some(g) = c.emitted.roots.handle_group(hs.0) else {
            continue;
        };
        let Ok(x) = usize::try_from(f.place(g).root.0) else {
            continue;
        };
        let h = hs.1;
        if os.1 != x || h == x {
            continue;
        }
        for &dst in dsts {
            let Some(dg) = (view.group)(dst) else {
                continue;
            };
            // A group of the handle below the handle place of `s`.
            let below_handle = dg.iter().any(|(pd, rd, gd, wd, _)| {
                *rd == h && !*wd && gd.starts_with(&hs.2) && extends(f, hs.0, *pd, kinds)
            });
            if !below_handle {
                continue;
            }
            for (pd, rd, gd, wd, _) in &dg {
                if *rd != x || *wd || !extends(f, os.0, *pd, kinds) {
                    continue;
                }
                let instr = EmbedInstr::BorrowPath {
                    dst,
                    x,
                    path: gd.clone(),
                };
                return Some((dst, instr, More::RcVia(h)));
            }
        }
    }
    None
}

/// The binding of a borrow `&q` (in body `body`) to one of `dsts`: a
/// `Borrow` or a `BorrowPath` of a local, or a `Copy` or a `Child` of a
/// used reference. `None` if no destination fits.
fn ref_binding(
    p: &weft_ir::Program,
    c: &Component,
    (body, q): (BodyId, &Place),
    dsts: &[usize],
    view: &VarView<'_>,
) -> Result<Option<Bound>, Out> {
    let f = &c.facts;
    let (qb, q) = through_captures(p, body, q);
    // In the retry [`Retry::kept`], a place `env.k.rest` with no
    // dereference of a `Kept` capture (the test of a variant of a captured
    // value) is `src.rest` of the maker: the facts borrow the root of `src`.
    let (qb, q) = if view.kept && !q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) {
        value_through_captures(p, qb, &q)
    } else {
        (qb, q)
    };
    let owner = own(p, qb, q.local);
    // `&(*h).rest` for an `Rc` handle local `h` (B1rc): a borrow through
    // the handle at the root of `h`.
    if let Some((Proj::Deref(DerefKind::Rc), rest)) = q.proj.split_first() {
        let root = c
            .emitted
            .roots
            .local_roots()
            .find(|(key, _)| *key == owner)
            .map(|(_, r)| r)
            .ok_or(ROOTLESS)?;
        let h = usize::try_from(f.place(root).root.0).map_err(|_| "a root id out of range")?;
        return rc_borrow(c, h, rest, dsts, view);
    }
    // `&(*(*b)).rest` for a reference `b` to an `Rc` handle (B1rc): a borrow
    // through the handle that `b` points to. The used reference of `b` must
    // have one group, the root group of the handle.
    if let [Proj::Deref(DerefKind::Ref), Proj::Deref(DerefKind::Rc), rest @ ..] = q.proj.as_slice()
    {
        let srcs: Vec<usize> = (view.used)(owner)
            .into_iter()
            .filter(|&v| !(view.clo)(v))
            .collect();
        let [src] = srcs.as_slice() else {
            return Err("a borrow that is not in the fragment");
        };
        let sg = (view.group)(*src).unwrap_or_default();
        let [(_, h, path, false, _)] = sg.as_slice() else {
            return Err("a borrow that is not in the fragment");
        };
        if !path.is_empty() {
            return Err("a borrow that is not in the fragment");
        }
        return rc_borrow(c, *h, rest, dsts, view);
    }
    // `&(*(*s).h).rest` for a reference `s` to a value with an `Rc` handle
    // in a field (`Retry::handles`): a borrow through the handle in the
    // referent of `s` (`field_handles`). The used reference of `s` must
    // have one group, the root group of the referent.
    if view.handles {
        let at = q
            .proj
            .iter()
            .position(|x| matches!(x, Proj::Deref(DerefKind::Rc)))
            .unwrap_or(0);
        if let (Some((Proj::Deref(DerefKind::Ref), mid)), Some((_, rest))) = (
            q.proj.get(..at).and_then(<[Proj]>::split_first),
            q.proj.get(at..).and_then(<[Proj]>::split_first),
        ) {
            if !mid.is_empty() && mid.iter().all(|x| matches!(x, Proj::Field(_))) {
                let srcs: Vec<usize> = (view.used)(owner)
                    .into_iter()
                    .filter(|&v| !(view.clo)(v))
                    .collect();
                if let [src] = srcs.as_slice() {
                    if let [(_, h, path, false, _)] =
                        (view.group)(*src).unwrap_or_default().as_slice()
                    {
                        if path.is_empty() {
                            return rc_borrow(c, *h, rest, dsts, view);
                        }
                    }
                }
            }
        }
    }
    if let Some((Proj::Deref(DerefKind::Ref), rest)) = q.proj.split_first() {
        let kinds = proj_kinds(rest).ok_or("a borrow that is not in the fragment")?;
        let srcs = (view.used)(owner);
        // With `Retry::widen`, a borrow of a child (`&(*x)[i]`) through a
        // reference with more groups whose children have other labels (a
        // reference into the object of an `Rc` handle has the handle place
        // `h.*` and a group of the object): the destination has the groups
        // of the source too ([`widen_copies`]), so it is a copy of the
        // source. It is valid at fewer nodes than the child, so the mirror
        // is only stricter.
        return Ok(from_source(f, &srcs, &kinds, dsts, view)
            .or_else(|| rc_via_ref(c, &srcs, &kinds, dsts, view))
            .or_else(|| {
                (view.widen && !kinds.is_empty())
                    .then(|| from_source(f, &srcs, &[], dsts, view))
                    .flatten()
            }));
    }
    // `&(*x.p).rest`: a borrow through a reference that a part `x.p` of a
    // local holds (`p` has no dereference). The variable of that part
    // (`part_srcs`) is the source, as for `&(*s).rest`.
    if let Some(at) = q
        .proj
        .iter()
        .position(|x| matches!(x, Proj::Deref(DerefKind::Ref)))
    {
        let (pre, post) = q.proj.split_at(at);
        if pre.iter().any(|x| matches!(x, Proj::Deref(_))) {
            return Err("a borrow that is not in the fragment");
        }
        let kinds = post
            .split_first()
            .and_then(|(_, rest)| proj_kinds(rest))
            .ok_or("a borrow that is not in the fragment")?;
        let part = Place {
            local: q.local,
            proj: pre.to_vec(),
        };
        let srcs = (view.part_srcs)(qb, &part);
        return Ok(from_source(f, &srcs, &kinds, dsts, view)
            .or_else(|| view.joins.then(|| part_subset(&srcs, dsts, view)).flatten()));
    }
    let kinds = proj_kinds(&q.proj).ok_or("a borrow that is not in the fragment")?;
    let root = c
        .emitted
        .roots
        .local_roots()
        .find(|(key, _)| *key == owner)
        .map(|(_, r)| r)
        .ok_or(ROOTLESS)?;
    let x = usize::try_from(f.place(root).root.0).map_err(|_| "a root id out of range")?;
    for &dst in dsts {
        let Some(dg) = (view.group)(dst) else {
            continue;
        };
        // One place of the destination is the borrowed place.
        for (pd, rd, gd, wd, _) in dg {
            if rd != x || wd || !extends(f, root, pd, &kinds) {
                continue;
            }
            return Ok(Some((
                dst,
                if gd.is_empty() {
                    EmbedInstr::Borrow { dst, x }
                } else {
                    EmbedInstr::BorrowPath { dst, x, path: gd }
                },
                More::No,
            )));
        }
    }
    Ok(None)
}

/// The mirror of one body of a component: the entry body (with the handled
/// bodies that splice into it), a closure body or a clause body.
#[derive(Debug)]
pub struct Mirrored {
    /// The body.
    pub body: BodyId,
    /// The fact nodes of the body, in the order of the mirror: the entry
    /// node first.
    pub nodes: Vec<NodeId>,
    /// The mirror, or the reason when the body is not in the fragment.
    pub mirror: Result<EmbedBody, Out>,
    /// The mirror variable of each variable of the facts that has one
    /// (empty when the body is not in the fragment). The versions of a
    /// local that a join uses together share one mirror variable.
    pub vars: VarMap,
    /// The nodes of the facts that no entry reaches and that go into the
    /// body, each with its mirror node (`unreached_into`).
    pub landings: Vec<(NodeId, usize)>,
    /// The home of each mirror variable (`weft_verified::ir_held`): the
    /// root whose storage holds its value, or `None` (`mirror_homes`).
    pub homes: Vec<Option<usize>>,
    /// The mirror variable and the home of each variable of the facts
    /// with a mirror variable. The certificate
    /// (`weft_verified::cert::borrowing_cert`) checks them against the
    /// owner rows (`ir_held::homes_owned`), and computes the homes again
    /// from all the pairs (`ir_held::mirror_homes`).
    pub pairs: HomePairs,
    /// The variable of the facts of each pair of `pairs`. The verified
    /// `ir_held::homes_owned` checks the home of each pair against the
    /// owner rows of this variable.
    pub home_vars: Vec<usize>,
    /// The `rc` table of the mirror (B1rc): the group roots, the handles
    /// and the borrows through a handle (`rc_table`). Empty when the body
    /// is not in the fragment.
    pub rc: EmbedRc,
    /// The IR location of each node of the mirror
    /// (`super::stores::node_keys`): `None` for the entry node and for a
    /// node that the mirror adds. Empty when the body is not in the
    /// fragment.
    pub keys: Vec<Option<NodeKey>>,
}

/// The mirror variable and the home of each variable of the facts with a
/// mirror variable ([`Mirrored::pairs`]).
type HomePairs = Vec<(usize, Option<usize>)>;

/// The nodes of a mirror that borrow through an `Rc` handle, each with the
/// root of the handle.
type RcBorrows = Vec<(usize, usize)>;

/// A new reference of a call: the borrow, its group, and the handle with the
/// group of its handle place for a borrow through an `Rc` handle.
type NewRef = (EmbedInstr, EmbedGroup, Option<(usize, EmbedGroup)>);

/// The handles of an `rc` object inside an `rc` object (`Rc<Rc<T>>`,
/// `Retry::handles`). The one handle place of group root `r` is the handle
/// place `x.*` of the group root `x` of the outer objects: the handle in
/// each outer object. B1rc has no handle at a group root. If `x` has one
/// handle `h` (a local, or a root with the handle in a field) and no node
/// changes a place of `x`, then the handle in the object of `h` keeps its
/// value while `h` holds that object: `h` holds the inner object too. So `h`
/// is the handle of `r`, with the group of its own handle place, and a
/// change or a free of `h` is a change of both objects.
fn nest_handles(c: &Component, rc_handles: &mut RcHandles) {
    let f = &c.facts;
    let id = |p: PlaceId| usize::try_from(f.place(p).root.0).ok();
    let rc_roots: BTreeSet<usize> = c.emitted.roots.rc_groups().filter_map(id).collect();
    let changed: BTreeSet<usize> = f.mutates_at.iter().filter_map(|&(_, q)| id(q)).collect();
    let nested: Vec<(usize, usize)> = rc_handles
        .iter()
        .filter_map(|(r, hs)| match hs.as_slice() {
            [(x, _)] if rc_roots.contains(x) && !changed.contains(x) => Some((*r, *x)),
            _ => None,
        })
        .collect();
    for (r, x) in nested {
        let outer = match rc_handles.get(&x).map(Vec::as_slice) {
            Some([(h, Some(hg))]) if !rc_roots.contains(h) => (
                *h,
                EmbedGroup {
                    root: hg.root,
                    path: hg.path.clone(),
                    wild: false,
                },
            ),
            _ => continue,
        };
        rc_handles.insert(r, vec![(outer.0, Some(outer.1))]);
    }
}

/// The handle places `(*s).h.*` in a field of a root (`Retry::handles`):
/// each step above the last one (the handle step `.*`) is a field or a
/// variant payload in the allocation of the root, and the root has no
/// other handle place. Then the root is the handle of B1rc: a change of
/// the field is a change of the root group, and the handle place has the
/// group of the root with one label.
fn field_handles(c: &Component) -> BTreeSet<PlaceId> {
    let f = &c.facts;
    let mut per_root: BTreeMap<weft_facts::RootId, Vec<PlaceId>> = BTreeMap::new();
    for (hp, _) in c.emitted.roots.handle_groups() {
        per_root.entry(f.place(hp).root).or_default().push(hp);
    }
    per_root
        .into_values()
        .filter_map(|hs| match hs.as_slice() {
            [hp] => Some(*hp),
            _ => None,
        })
        .filter(|&hp| {
            let steps = &f.place(hp).steps;
            match steps.split_last() {
                Some((last, above)) => {
                    !above.is_empty()
                        && matches!(last.kind, StepKind::Deref)
                        && above.iter().all(|s| {
                            !s.unstable
                                && !is_wild_step(s)
                                && matches!(
                                    s.kind,
                                    StepKind::Field { .. } | StepKind::Variant { .. }
                                )
                        })
                }
                None => false,
            }
        })
        .collect()
}

/// The `rc` group roots with no handle in the body: no handle local and no
/// handle place `h.*` has the type. Only the callees have the objects: a
/// callee makes them, or a closure value holds them. The body cannot move or
/// drop a handle of them, and it cannot borrow from them. So for the body the
/// objects are as the referent of a reference parameter, and one object
/// stands for all of them: a change of one is then a change of each.
fn hidden_groups(c: &Component) -> BTreeSet<usize> {
    let f = &c.facts;
    let roots = &c.emitted.roots;
    let id = |p: PlaceId| usize::try_from(f.place(p).root.0).ok();
    let held: BTreeSet<usize> = roots
        .handle_groups()
        .chain(roots.local_handles())
        .filter_map(|(_, g)| id(g))
        .collect();
    roots
        .rc_groups()
        .filter_map(id)
        .filter(|r| !held.contains(r))
        .collect()
}

/// An empty `rc` table.
const fn no_rc() -> EmbedRc {
    EmbedRc {
        root: Vec::new(),
        handle: Vec::new(),
        through: Vec::new(),
    }
}

/// The `rc` table of mirror `m` (B1rc, `weft_verified::ir_rc`): the group
/// roots of the `rc` types, the handles (a handle place `h.*` right below a
/// root) with the group root of the object type, and
/// the nodes that borrow through a handle. A local that is not below
/// `m.nl` is not in the table.
fn rc_table(c: &Component, m: &EmbedBody, borrows: &[(usize, usize)]) -> EmbedRc {
    let f = &c.facts;
    let roots = &c.emitted.roots;
    let id = |p: PlaceId| usize::try_from(f.place(p).root.0).ok();
    let mut root = vec![false; m.nl];
    for g in roots.rc_groups() {
        if let Some(r) = id(g).and_then(|r| root.get_mut(r)) {
            *r = true;
        }
    }
    let mut handle = vec![None; m.nl];
    let fields = field_handles(c);
    for (hp, g) in roots.handle_groups() {
        // A handle place right below a root: the handle of a local, or the
        // handle that a reference parameter points to. A handle in a field
        // of a root (`Retry::handles`) only if a node borrows through it.
        let Some(parent) = f.place(hp).parent else {
            continue;
        };
        if f.place(parent).parent.is_some()
            && !(fields.contains(&hp)
                && id(parent).is_some_and(|h| borrows.iter().any(|&(_, x)| x == h)))
        {
            continue;
        }
        if let (Some(h), Some(r)) = (id(parent), id(g)) {
            if r < m.nl {
                if let Some(x) = handle.get_mut(h) {
                    *x = Some(r);
                }
            }
        }
    }
    // A group root with no handle in the body that a node borrows from
    // (`hidden_groups`): the root of a place that exists from the entry.
    for r in hidden_groups(c) {
        let borrowed = m.nodes.iter().any(|d| match &d.instr {
            EmbedInstr::Borrow { x, .. } | EmbedInstr::BorrowPath { x, .. } => *x == r,
            _ => false,
        });
        if let Some(x) = root.get_mut(r).filter(|_| borrowed) {
            *x = false;
        }
    }
    // A handle local with no handle place that a node borrows through
    // (`Retry::handles`): the group root of its type.
    for (hl, g) in roots.local_handles() {
        if let (Some(h), Some(r)) = (id(hl), id(g)) {
            if r < m.nl && borrows.iter().any(|&(_, x)| x == h) {
                if let Some(x @ None) = handle.get_mut(h) {
                    *x = Some(r);
                }
            }
        }
    }
    // A handle of an object inside an object (`nest_handles`): a borrow
    // through the outer handle `h` of a group root `x` that is the group of
    // the handle place at the root of the group of `h`. Then `h` is the
    // handle of `x`, and a group root is the handle of no group.
    let mut nested = false;
    for &(n, h) in borrows {
        let Some(EmbedInstr::BorrowPath { x, .. }) = m.nodes.get(n).map(|d| &d.instr) else {
            continue;
        };
        let Some(Some(outer)) = handle.get(h).copied() else {
            continue;
        };
        let inner = roots.handle_groups().any(|(hp, g)| {
            f.place(hp)
                .parent
                .is_some_and(|q| f.place(q).parent.is_none() && id(q) == Some(outer))
                && id(g) == Some(*x)
        });
        if outer != *x && inner && root.get(outer).copied().unwrap_or(false) {
            if let Some(e) = handle.get_mut(h) {
                *e = Some(*x);
                nested = true;
            }
        }
    }
    if nested {
        for (h, e) in handle.iter_mut().enumerate() {
            if root.get(h).copied().unwrap_or(false) {
                *e = None;
            }
        }
    }
    let mut through = vec![None; m.nodes.len()];
    for &(n, h) in borrows {
        if let Some(x) = through.get_mut(n) {
            *x = Some(h);
        }
    }
    EmbedRc {
        root,
        handle,
        through,
    }
}

/// The nodes of the facts that no entry reaches (`dead`), outside each
/// island, whose successors are all in the island `nodes` or are such
/// nodes too.
///
/// An example is a `handle landing` that no entry reaches, or the code
/// after a call of a function that never returns (`Summary::no_return`,
/// track P). No run gets to such a node. But the
/// facts of the checker invalidate variables there, and the invalid state
/// follows the edges into the body. So the mirror gets a `Nop` node for
/// each one, with the same `gen` and `uses` facts and the same edges, and
/// no kill. The locals of the node are those of its first successor (a
/// `Nop` keeps the locals). Returns each such node with its mirror node.
fn unreached_into(
    c: &Component,
    gen: &BTreeSet<(VarId, NodeId)>,
    nodes: &[usize],
    succs: &[Vec<usize>],
    dead: &[bool],
    vars: &VarMap,
    m: &mut EmbedBody,
) -> Vec<(NodeId, usize)> {
    let mut local: BTreeMap<usize, usize> =
        nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let f = &c.facts;
    let mut out = Vec::new();
    // A chain of such nodes: a node gets its mirror node after each of its
    // successors has one.
    loop {
        let mut grew = false;
        for (a, ss) in succs.iter().enumerate() {
            if !dead.get(a).copied().unwrap_or(false) || local.contains_key(&a) || ss.is_empty() {
                continue;
            }
            let Some(to) = ss
                .iter()
                .map(|b| local.get(b).copied())
                .collect::<Option<Vec<usize>>>()
            else {
                continue;
            };
            let Some(row) = to.first().and_then(|&t| m.live.get(t)).cloned() else {
                continue;
            };
            if to.iter().any(|&t| m.live.get(t) != Some(&row)) {
                continue;
            }
            let Ok(id) = u32::try_from(a) else {
                continue;
            };
            let id = NodeId(id);
            let mut gens: Vec<usize> = Vec::new();
            for &(v, n) in gen {
                if let (true, Some(&i)) = (n == id, vars.get(&v)) {
                    if !gens.contains(&i) {
                        gens.push(i);
                    }
                }
            }
            let mut uses: Vec<usize> = Vec::new();
            for &(v, n) in &f.uses {
                if let (true, Some(&i)) = (n == id, vars.get(&v)) {
                    if !uses.contains(&i) {
                        uses.push(i);
                    }
                }
            }
            local.insert(a, m.nodes.len());
            out.push((id, m.nodes.len()));
            m.nodes.push(EmbedNode {
                instr: EmbedInstr::Nop,
                succs: to,
                kill: Vec::new(),
                uses,
                gen: gens,
            });
            m.live.push(row);
            grew = true;
        }
        if !grew {
            break;
        }
    }
    out
}

/// For each node of the facts: true if no search from an entry of
/// `entries` along the edges `succs` reaches it.
fn unreached(entries: &[(BodyId, usize)], succs: &[Vec<usize>]) -> Vec<bool> {
    let mut dead = vec![true; succs.len()];
    let mut work: Vec<usize> = entries.iter().map(|&(_, n)| n).collect();
    while let Some(a) = work.pop() {
        match dead.get_mut(a) {
            Some(d) if *d => *d = false,
            _ => continue,
        }
        work.extend(succs.get(a).map_or(&[][..], Vec::as_slice));
    }
    dead
}

/// The mirror variable of each variable of the facts that has one.
pub type VarMap = BTreeMap<VarId, usize>;

/// The bodies of a component as islands of its facts: the entry of each
/// body (the entry body, then the closure bodies and the clause bodies,
/// each with its body id and its entry node), the nodes of each one (the
/// entry first, in the order of a search from it), the successors of each
/// node and whether a node has a predecessor.
pub(crate) struct Islands {
    /// The body and the entry node of each island.
    pub entries: Vec<(BodyId, usize)>,
    /// The nodes of each island, the entry first.
    pub members: Vec<Vec<usize>>,
    /// The successors of each node of the facts.
    pub succs: Vec<Vec<usize>>,
    /// A node has a predecessor.
    pub has_pred: Vec<bool>,
}

/// The islands of component `c` ([`Islands`]).
///
/// # Errors
///
/// The reason when the islands are not closed: two entries reach one node,
/// or an edge goes from one island into another.
pub(crate) fn islands(c: &Component) -> Result<Islands, Out> {
    islands_with(c, &|_, _| true)
}

/// As [`islands`], with only the edges `(a, b)` of the facts where
/// `keep(a, b)` holds.
///
/// # Errors
///
/// As [`islands`].
pub(crate) fn islands_with(
    c: &Component,
    keep: &dyn Fn(usize, usize) -> bool,
) -> Result<Islands, Out> {
    islands_extra(c, keep, &[])
}

/// The islands of component `c` with the edges for which `keep(a, b)`
/// holds, and the edges `extra` too ([`islands_with`]).
///
/// # Errors
///
/// As [`islands`].
pub(crate) fn islands_extra(
    c: &Component,
    keep: &dyn Fn(usize, usize) -> bool,
    extra: &[(usize, usize)],
) -> Result<Islands, Out> {
    let f = &c.facts;
    let edges: Vec<(usize, usize)> = f
        .cfg_edge
        .iter()
        .map(|&(a, b)| (a.index(), b.index()))
        .chain(extra.iter().copied())
        .collect();
    let e = &c.emitted;
    if e.entry_node != NodeId(0) {
        return Err("an entry that is not node 0");
    }
    let nn = f.nodes.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); nn];
    let mut has_pred = vec![false; nn];
    for &(a, b) in &edges {
        if !keep(a, b) {
            continue;
        }
        if let Some(s) = succs.get_mut(a) {
            s.push(b);
        }
        if let Some(h) = has_pred.get_mut(b) {
            *h = true;
        }
    }
    let mut entries = vec![(c.entry, 0usize)];
    entries.extend(
        e.closure_entries
            .iter()
            .chain(&e.clause_entries)
            .map(|&(b, n)| (b, n.index())),
    );
    // The island of each node. First, the searches do not go into a
    // re-entry node ([`reentry_nodes`]).
    let reentry = reentry_nodes(c);
    let skip = |m: usize| reentry.get(m).copied().unwrap_or(false);
    let mut owner: Vec<Option<usize>> = vec![None; nn];
    let mut members: Vec<Vec<usize>> = Vec::with_capacity(entries.len());
    for (i, &(_, en)) in entries.iter().enumerate() {
        match owner.get_mut(en) {
            Some(o @ None) => *o = Some(i),
            _ => return Err("bodies that share nodes"),
        }
        let mut seen = vec![en];
        grow(i, &mut seen, 0, &succs, &mut owner, &skip)?;
        members.push(seen);
    }
    // Then a re-entry node goes into the island of its predecessors (those
    // in an island) when its successors are in that island too (or in no
    // island). Else it is
    // in no island: an edge into the island of its successors from an
    // inert node (`ir_refine`), which the mirror of that island does not
    // run again. The checks `inert_gens` and `ir_refine::refines` decide
    // that its predecessors invalidate no variable that the island uses.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for (a, ss) in succs.iter().enumerate() {
        for &b in ss {
            if let Some(x) = preds.get_mut(b) {
                x.push(a);
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for r in (0..nn).filter(|&r| skip(r)) {
            if owner.get(r).copied().flatten().is_some() {
                continue;
            }
            let from: BTreeSet<usize> = preds
                .get(r)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .filter_map(|&a| owner.get(a).copied().flatten())
                .collect();
            let Some(&i) = from.iter().next().filter(|_| from.len() == 1) else {
                continue;
            };
            let to_ok = succs
                .get(r)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .all(|&b| owner.get(b).copied().flatten().is_none_or(|j| j == i));
            let Some(seen) = members.get_mut(i).filter(|_| to_ok) else {
                continue;
            };
            if let Some(o) = owner.get_mut(r) {
                *o = Some(i);
            }
            let start = seen.len();
            seen.push(r);
            grow(i, seen, start, &succs, &mut owner, &skip)?;
            changed = true;
        }
    }
    // An edge from one island into another. A node that no entry reaches
    // (a `handle landing` with no predecessor) never runs on a path from an
    // entry, so the mirrors leave it out, with its edges.
    for &(a, b) in &edges {
        if !keep(a, b) {
            continue;
        }
        let oa = owner.get(a).copied().flatten();
        let ob = owner.get(b).copied().flatten();
        if oa.is_some() && ob.is_some() && oa != ob {
            return Err("an edge between bodies");
        }
    }
    Ok(Islands {
        entries,
        members,
        succs,
        has_pred,
    })
}

/// Puts into island `i` each node that a search from the nodes
/// `seen[start..]` reaches and that is in no island, except the nodes
/// where `skip` holds. The search adds the nodes to `seen`.
///
/// # Errors
///
/// The search reaches a node of another island.
fn grow(
    i: usize,
    seen: &mut Vec<usize>,
    start: usize,
    succs: &[Vec<usize>],
    owner: &mut [Option<usize>],
    skip: &dyn Fn(usize) -> bool,
) -> Result<(), Out> {
    let mut at = start;
    while let Some(&n) = seen.get(at) {
        at += 1;
        for &m in succs.get(n).map_or(&[][..], Vec::as_slice) {
            match owner.get_mut(m) {
                Some(None) if skip(m) => {}
                Some(o @ None) => {
                    *o = Some(i);
                    seen.push(m);
                }
                Some(Some(j)) if *j == i => {}
                _ => return Err("bodies that share nodes"),
            }
        }
    }
    Ok(())
}

/// The re-entry nodes of component `c`: each `Copy` node of a node that a
/// `multi` resume runs again, with an edge to the `Ret` node of that node
/// (`nodes::reentry_edges`, `clause_reentry_edges`). The `Copy` node of a
/// `handle` that runs its clause twice has an edge to `Post`, so it is not
/// a re-entry node.
fn reentry_nodes(c: &Component) -> Vec<bool> {
    let t = &c.emitted.table;
    let edges: BTreeSet<(usize, usize)> = c
        .facts
        .cfg_edge
        .iter()
        .map(|&(a, b)| (a.index(), b.index()))
        .collect();
    let mut out = vec![false; c.facts.nodes.len()];
    for (key, node) in t.iter() {
        if key.phase != Phase::Copy {
            continue;
        }
        let ret = t.get(NodeKey {
            phase: Phase::Ret,
            ..*key
        });
        if let (Some(r), Some(x)) = (ret, out.get_mut(node.index())) {
            *x |= edges.contains(&(node.index(), r.index()));
        }
    }
    out
}

/// Builds the mirror of each body of component `c` of program `p`. `gen` is
/// `invalidated_at` of the checker on the facts of the component.
///
/// The nodes of a closure body or a clause body are an island of the facts:
/// its entry node (`closure entry`, `clause entry`) binds the parameters
/// and the captures (or the continuation), and no edge goes into it. A run
/// of the body in the maker is a node that uses the captured references (B2:
/// an invoke is a call). So each island is a B1 body of its own, with the
/// references that its entry binds as parameters.
///
/// # Errors
///
/// The reason when the islands of the component are not closed: two
/// entries reach one node, or an edge goes from one island into another.
pub fn mirrors(
    p: &weft_ir::Program,
    c: &Component,
    gen: &BTreeSet<(VarId, NodeId)>,
) -> Result<Vec<Mirrored>, Out> {
    let f = &c.facts;
    let Islands {
        entries,
        members,
        succs,
        has_pred,
    } = islands(c)?;
    // The nodes that no entry reaches ([`unreached_into`]).
    let dead = unreached(&entries, &succs);
    // The handle places `h.*` of the handles of locals and of reference
    // parameters (B1rc).
    let handles: Vec<PlaceId> = c.emitted.roots.handle_groups().map(|(hp, _)| hp).collect();
    let (gs, changed, full) = groups(f, (false, false), &handles);
    // The groups with fine labels ([`Labels`]), for a body that the groups
    // of the facts put out with a change of a part above a reference.
    let mut fine = None;
    // The groups with one-place wildcard steps as wildcard steps, with the
    // labels of the facts and with fine labels.
    let (mut one, mut one_fine) = (None, None);
    let locals = locals_of(c);
    let fact_homes = homes_of(f);
    // The IR location of each fact node. The node table must give each
    // fact node at most one location, else the mirror cannot name the IR
    // statement of a node.
    let fact_keys =
        super::stores::fact_keys(c).map_err(|_| "one fact node for two IR locations")?;
    // The graph of the facts, for the mirrors of a retry ([`Retry`]).
    let mut graph: Option<Option<FactGraph>> = None;
    let mut out = Vec::with_capacity(entries.len());
    for (i, &(b, en)) in entries.iter().enumerate() {
        let nodes = members.get(i).cloned().unwrap_or_default();
        let mirror = if has_pred.get(en).copied().unwrap_or(true) {
            Err("an edge into the entry")
        } else {
            one_body(
                p,
                (c, &fact_keys),
                gen,
                (&gs, &locals, &changed, &full),
                (b, i == 0, Retry::default()),
                &nodes,
                &succs,
            )
        };
        // A side of a split is a wildcard group above its collection, so a
        // change through it kills the other side. With fine labels it is
        // the group of the elements. That mirror is used only if the check
        // of the embedding and `accepts` hold for it.
        let mirror = match mirror {
            Err(why) if why == COARSE_PART_ABOVE => {
                let (fgs, fchanged, ffull) =
                    fine.get_or_insert_with(|| groups(f, (true, false), &handles));
                match one_body(
                    p,
                    (c, &fact_keys),
                    gen,
                    (fgs, &locals, fchanged, ffull),
                    (b, i == 0, Retry::default()),
                    &nodes,
                    &succs,
                ) {
                    Ok(x) if embed_errors(&x.0).is_empty() && accepts(&x.0) => Ok(x),
                    _ => Err(why),
                }
            }
            other => other,
        };
        // A one-place wildcard step is not a group path. With `one`, it is
        // a wildcard step: the mirror then has more invalidations than the
        // facts (the checker compares the places inside one one-place
        // wildcard place by their steps, `same_one`). That mirror is used
        // only if the check of the embedding and `accepts` hold for it. If
        // that mirror is out or the guard fails, the mirror with fine labels
        // and `one` is the next try.
        let mirror = match mirror {
            Err(why) if why == NOT_GROUP_PATH => {
                let tries = [false, true].into_iter().map(|fine_one| {
                    let (ogs, ochanged, ofull) = if fine_one {
                        one_fine.get_or_insert_with(|| groups(f, (true, true), &handles))
                    } else {
                        one.get_or_insert_with(|| groups(f, (false, true), &handles))
                    };
                    one_body(
                        p,
                        (c, &fact_keys),
                        gen,
                        (ogs, &locals, ochanged, ofull),
                        (b, i == 0, Retry::default()),
                        &nodes,
                        &succs,
                    )
                });
                tries
                    .flatten()
                    .find(|x| embed_errors(&x.0).is_empty() && accepts(&x.0))
                    .ok_or(why)
            }
            other => other,
        };
        // A mirror that is out: the retries for its reason ([`retry_stages`]),
        // in order. A mirror of a retry is used only if the check of the
        // embedding and `accepts` hold for it, and if it refines the facts
        // (`ir_refine::refines`). Else the next try runs. After the last
        // try the body is out with the reason of before.
        let finish = |mirror: Result<(EmbedBody, VarMap, RcBorrows), Out>| -> Mirrored {
            let (mirror, vars, landings, (homes, pairs, home_vars), rc) = match mirror {
                Ok((mut m, vars, borrows)) => {
                    let landings = unreached_into(c, gen, &nodes, &succs, &dead, &vars, &mut m);
                    if inert_gens(f, gen, &succs, &nodes, &landings) {
                        (
                            Err("an edge into the body from nodes that invalidate its references"),
                            VarMap::new(),
                            Vec::new(),
                            (Vec::new(), Vec::new(), Vec::new()),
                            no_rc(),
                        )
                    } else {
                        let homes = mirror_homes(&m, &vars, &fact_homes);
                        let rc = rc_table(c, &m, &borrows);
                        (Ok(m), vars, landings, homes, rc)
                    }
                }
                Err(why) => (
                    Err(why),
                    VarMap::new(),
                    Vec::new(),
                    (Vec::new(), Vec::new(), Vec::new()),
                    no_rc(),
                ),
            };
            let mut one = Mirrored {
                vars,
                landings,
                homes,
                pairs,
                home_vars,
                rc,
                body: b,
                nodes: nodes
                    .iter()
                    .filter_map(|&n| u32::try_from(n).ok().map(NodeId))
                    .collect(),
                mirror,
                keys: Vec::new(),
            };
            one.keys = super::stores::node_keys(&fact_keys, &one);
            one
        };
        let mut attempt_with = |retry: Retry, stacked: bool| -> Option<Mirrored> {
            let run = if stacked { stacked_body } else { one_body };
            let x = run(
                p,
                (c, &fact_keys),
                gen,
                (&gs, &locals, &changed, &full),
                (b, i == 0, retry),
                &nodes,
                &succs,
            )
            .ok()
            .filter(|x| embed_errors(&x.0).is_empty() && accepts(&x.0))?;
            let one = finish(Ok(x));
            // The nodes that no entry reaches (`unreached_into`) can
            // invalidate a reference that only a node of the retry
            // reads: the checks must hold with them too.
            let whole = one
                .mirror
                .as_ref()
                .is_ok_and(|m| embed_errors(m).is_empty() && accepts(m));
            if !whole {
                return None;
            }
            let graph = graph.get_or_insert_with(|| {
                let gv: Vec<(usize, usize)> =
                    gen.iter().map(|&(v, n)| (v.index(), n.index())).collect();
                fact_graph(&f.rows(), &gv)
            });
            // The certificate also checks the conditions of B1rc
            // (`ir_rc::rc_ok`): a retry whose mirror fails them is not
            // used, so the next try runs.
            let holds = match (&*graph, &one.mirror) {
                (Some(g), Ok(m)) => {
                    rc_ok(m, &one.rc) && refinement(g, &one).is_some_and(|r| refines(g, m, &r))
                }
                _ => false,
            };
            holds.then_some(one)
        };
        // A retry whose mirror is out is tried again with the choice of the
        // version of a part at a `Copy` node (`Retry::part_versions`).
        let shared = shared_frame_copies(f);
        let mut attempt = |retry: Retry, stacked: bool| -> Option<Mirrored> {
            attempt_with(retry, stacked).or_else(|| {
                (shared && !retry.part_versions)
                    .then(|| {
                        let r = Retry {
                            part_versions: true,
                            ..retry
                        };
                        attempt_with(r, stacked)
                    })
                    .flatten()
            })
        };
        let mut one = match mirror {
            Err(why) => retried_mirror(why, &mut attempt).unwrap_or_else(|| finish(Err(why))),
            // A mirror that fails the check of the embedding or `accepts`
            // with no reason of the glue: a kill of a version of a local
            // that the glue does not bind, or the nodes that no entry
            // reaches (`unreached_into`). The retries of a kill that is not
            // a binding run, and the first mirror that holds is used. Else
            // the mirror stays as it is.
            ok => {
                let base = finish(ok);
                let fails = base
                    .mirror
                    .as_ref()
                    .is_ok_and(|m| !embed_errors(m).is_empty() || !accepts(m));
                if fails {
                    retried_mirror(KILL_NOT_BOUND, &mut attempt).unwrap_or(base)
                } else {
                    base
                }
            }
        };
        // A load after a call that changes the storage of its root: the
        // node right after the call binds the held reference again
        // (`call_stores`). That mirror is used only if the check of the
        // embedding, `accepts`, `held_ok` and `stores_ok` hold for it, and
        // if it refines the facts. Else the change is undone.
        let edit = match &mut one.mirror {
            Ok(m) if !held_ok(m, &one.homes) => call_stores(m, &one.homes),
            _ => None,
        };
        if let Some(edit) = edit {
            // A new node borrows through no `Rc` handle.
            let n = one.mirror.as_ref().map_or(0, |m| m.nodes.len());
            one.rc.through.resize(n, None);
            let graph = graph.get_or_insert_with(|| {
                let gv: Vec<(usize, usize)> =
                    gen.iter().map(|&(v, n)| (v.index(), n.index())).collect();
                fact_graph(&f.rows(), &gv)
            });
            one.keys = super::stores::node_keys(&fact_keys, &one);
            let stores = super::stores::ir_stores(p, c, &one.keys);
            let holds = match (&*graph, &one.mirror) {
                (Some(g), Ok(m)) => {
                    embed_errors(m).is_empty()
                        && accepts(m)
                        && held_ok(m, &one.homes)
                        && refinement(g, &one).is_some_and(|r| refines(g, m, &r))
                        && stores_ok(
                            m,
                            &one.homes,
                            &super::stores::to_verified(p, c, &one, &stores),
                        )
                }
                _ => false,
            };
            if !holds {
                if let Ok(m) = &mut one.mirror {
                    undo_call_stores(m, &edit);
                }
                one.rc.through.truncate(edit.nodes);
                one.keys = super::stores::node_keys(&fact_keys, &one);
            }
        }
        out.push(one);
    }
    Ok(out)
}

/// The tries of one stage of the retries of [`mirrors`]: each retry, and
/// true if the retries of the reasons of its mirror are added
/// ([`stacked_body`]).
type Tries = Vec<(Retry, bool)>;

/// The stages of the retries of [`mirrors`], in order: the reasons of a
/// mirror that is out that a stage serves, and its tries.
fn retry_stages() -> Vec<(Vec<Out>, Tries)> {
    let r = Retry::default();
    // The retries of other captures, after a retry `base` (`CLO_AGG_OUT`,
    // `LOAD_OUT`): with the retries of the reasons of each mirror.
    let captures = |base: Retry| -> Tries {
        [
            base,
            Retry {
                merge: true,
                ..base
            },
            Retry {
                merge: true,
                versions: true,
                ..base
            },
            Retry {
                fn_refs: true,
                ..base
            },
            // A maker can run before the node that binds the reference of
            // another maker: then `merge` reads a reference with no value.
            Retry {
                covers: true,
                ..base
            },
        ]
        .into_iter()
        .map(|retry| (retry, true))
        .collect()
    };
    // The retries of the enum payloads (`unread`, `bare`, `mixed`,
    // `widen`, `empties`) together.
    let all_glue = Retry {
        joins: true,
        unread: true,
        bare: true,
        clo_aggs: true,
        mixed: true,
        widen: true,
        empties: true,
        ..r
    };
    let wide = Retry {
        handles: true,
        owners: true,
        moves: true,
        fn_items: true,
        ..r
    };
    let all_wide = Retry {
        handles: true,
        owners: true,
        moves: true,
        fn_items: true,
        ..all_glue
    };
    vec![
        // Makers of one closure family that capture other references: each
        // maker captures the references of all of them (`merge`). Else a
        // maker with fewer references binds a version of its own
        // (`versions`). Else a local that holds the copy of a function value
        // with no maker is a reference (`fn_refs`), with the retries of its
        // reasons.
        (
            vec![OTHER_CAPTURES],
            vec![
                (Retry { merge: true, ..r }, false),
                (
                    Retry {
                        merge: true,
                        versions: true,
                        ..r
                    },
                    false,
                ),
                (Retry { fn_refs: true, ..r }, true),
                (Retry { covers: true, ..r }, true),
            ],
        ),
        // An aggregate of closures with no captures into a closure value: a
        // closure value with no captures (`clo_aggs`).
        (
            vec![CLO_AGG_OUT],
            captures(Retry {
                clo_aggs: true,
                ..r
            }),
        ),
        // A local that holds a function item and then a closure value: the
        // function item is a closure value with no captures (`fn_items`).
        // Else a move of a second part of a value that the facts move: the
        // source is the one variable of the local (`moved_parts`), with the
        // retries of the reasons of its mirror.
        (
            vec![NO_VERSION],
            vec![
                (
                    Retry {
                        fn_items: true,
                        moves: true,
                        ..r
                    },
                    false,
                ),
                (
                    Retry {
                        fn_items: true,
                        moves: true,
                        moved_parts: true,
                        ..r
                    },
                    true,
                ),
            ],
        ),
        // A closure family with no maker that no instruction binds or reads:
        // no captured references (`unmade`), with the retries of the
        // reasons of its mirror.
        (vec![NO_MAKER], vec![(Retry { unmade: true, ..r }, true)]),
        // A variable of a closure body or a clause body with no use at a
        // run and no `gen` fact in the body: no mirror variable (`unrun`).
        (vec![UNRUN], vec![(Retry { unrun: true, ..r }, false)]),
        // An aggregate with more operands that hold references: a choice of
        // a copy of each operand (`joins`).
        // Else the closure values whose bindings read one another, with no
        // reference in the other operands (`bare`), with the retries of
        // the reasons of its mirror.
        (
            vec![NOT_IN_FRAGMENT],
            vec![
                (Retry { joins: true, ..r }, false),
                (
                    Retry {
                        joins: true,
                        unread: true,
                        bare: true,
                        clo_aggs: true,
                        ..r
                    },
                    true,
                ),
                // Else an aggregate of closure values and references is a
                // closure value (`mixed`).
                (
                    Retry {
                        joins: true,
                        mixed: true,
                        ..r
                    },
                    true,
                ),
                // Else all of them.
                (all_glue, true),
                (all_wide, true),
            ],
        ),
        // A load through a `Box` or an `Rc` handle: a copy of the variable
        // of the owner (`owners`), with the retries of other captures.
        (vec![LOAD_OUT], captures(Retry { owners: true, ..r })),
        // A borrow of a place of a `Kept` capture with no dereference: a
        // borrow of the place of the maker (`kept`), with the retries of
        // other captures.
        (vec![ROOTLESS], captures(Retry { kept: true, ..r })),
        // A kill at the entry of a version of a part of a parameter: a
        // parameter (`parts`).
        (vec![ENTRY_KILL], vec![(Retry { parts: true, ..r }, false)]),
        // A call that changes an `rc` group root with no handle place: a new
        // reference through each handle local of the type (`handles`). Else
        // a reference variable that a node of another island binds gets a
        // version too (`rebinds`). Else a handle local that a node moves
        // gets a group of its own (`moved_handles`), with the retries of the
        // reasons of its mirror.
        (
            vec![NO_REF, BORROW_OUT],
            vec![
                (wide, false),
                (
                    Retry {
                        rebinds: true,
                        ..wide
                    },
                    false,
                ),
                (
                    Retry {
                        moved_handles: true,
                        ..wide
                    },
                    true,
                ),
            ],
        ),
        // A maker with a `Kept` capture of a local whose part holds a
        // closure value: the part is not a captured reference
        // (`kept_parts`).
        // Else a maker that captures closure values and references holds a
        // new closure value with the references (`clo_refs`), with the
        // retries of the reasons of its mirror.
        (
            vec![CLO_CAPTURES_CLO],
            vec![
                (
                    Retry {
                        kept_parts: true,
                        ..r
                    },
                    false,
                ),
                (
                    Retry {
                        kept_parts: true,
                        clo_refs: true,
                        ..r
                    },
                    true,
                ),
            ],
        ),
        // A call that changes only some places of a mutable argument with
        // more places: new mutable references to the changed places
        // (`narrow`).
        (
            vec![COARSE_MORE_PLACES],
            vec![(Retry { narrow: true, ..r }, false)],
        ),
        // A copy whose groups have roots that start after it: a late choice
        // of borrows (`late`).
        // Else a value with no reference is a choice of borrows of its
        // groups (`empties`), with the retries of the reasons of its
        // mirror.
        (
            vec![NOT_AT_ENTRY],
            vec![
                (Retry { late: true, ..r }, false),
                (
                    Retry {
                        late: true,
                        empties: true,
                        ..r
                    },
                    true,
                ),
            ],
        ),
        // A re-entry whose edges into its `Copy` node have other locals:
        // each set of edges gets its own starts (`rows`).
        (vec![LOCALS_JOIN], vec![(Retry { rows: true, ..r }, false)]),
        // A closure value that captures a reference with more places: each
        // run makes the closure value again (`remake`).
        (
            vec![COARSE_CAPTURE],
            vec![(Retry { remake: true, ..r }, false)],
        ),
        // A `Copy` node of a `multi` resume that ends a join of versions
        // with more groups (a reference into the copied frame, or a
        // reference of the caller): a new result (`values`), with the
        // retries of the reasons of its mirror.
        (
            vec![JOIN_FAILS],
            vec![(
                Retry {
                    values: true,
                    idle: true,
                    ..r
                },
                true,
            )],
        ),
        // A value node that ends a reference variable with more groups that a
        // later node reads: a new result (`values`), with the retries of the
        // reasons of its mirror. In each try, a kill at a node that runs no
        // code keeps the value (`idle`).
        (
            vec![KILL_NOT_BOUND],
            vec![
                (
                    Retry {
                        values: true,
                        idle: true,
                        ..r
                    },
                    true,
                ),
                (
                    Retry {
                        values: true,
                        fn_tasks: true,
                        idle: true,
                        ..r
                    },
                    true,
                ),
                (
                    Retry {
                        values: true,
                        fn_tasks: true,
                        foreign_rets: true,
                        idle: true,
                        ..r
                    },
                    true,
                ),
                // Else a write of a whole `Kept` capture of a reference
                // binds the variable of the maker (`kept_stores`), with a
                // version of a variable that another body binds
                // (`rebinds`), with the retries of the reasons of its
                // mirror.
                (
                    Retry {
                        kept_stores: true,
                        idle: true,
                        ..r
                    },
                    true,
                ),
                (
                    Retry {
                        kept_stores: true,
                        rebinds: true,
                        idle: true,
                        ..r
                    },
                    true,
                ),
            ],
        ),
        // The `join` of a task into a local that is not a function value:
        // the result is a closure value (`clo_rets`), with the retries of
        // the reasons of its mirror.
        (
            vec![TASK_RET],
            vec![(
                Retry {
                    clo_rets: true,
                    ..r
                },
                true,
            )],
        ),
        // A reference variable that a node of another island binds: the
        // body reads a version of it with the groups of its bindings in the
        // body (`rebinds`). Else with the places of the source of each copy
        // (`widen`): a copy of the variable after a run that gives it a new
        // value has fewer places. Else a write of a whole `Kept` capture of
        // a reference binds the variable of the maker (`kept_stores`).
        (
            vec![NO_VERSION, COARSE_CAPTURE],
            vec![
                (Retry { rebinds: true, ..r }, false),
                (
                    Retry {
                        rebinds: true,
                        remake: true,
                        ..r
                    },
                    false,
                ),
                (
                    Retry {
                        rebinds: true,
                        widen: true,
                        ..r
                    },
                    false,
                ),
                (
                    Retry {
                        rebinds: true,
                        kept_stores: true,
                        ..r
                    },
                    false,
                ),
            ],
        ),
        // A binding into a version that no node reads binds nothing
        // (`unread`), and an operand with no place holds no reference
        // (`bare`). Else the destination of a copy gets the places of its
        // source (`widen`). With the retries of the reasons of the mirror.
        (
            vec![NO_VERSION],
            vec![
                (
                    Retry {
                        unread: true,
                        bare: true,
                        clo_aggs: true,
                        ..r
                    },
                    true,
                ),
                (
                    Retry {
                        unread: true,
                        bare: true,
                        clo_aggs: true,
                        widen: true,
                        ..r
                    },
                    true,
                ),
                // Else all of them, with a closure value and references in
                // one aggregate (`mixed`).
                (all_glue, true),
                (all_wide, true),
            ],
        ),
    ]
}

/// The first mirror of the tries of [`retry_stages`] for the reason `why`
/// that `attempt` keeps (`attempt` gives `None` for a mirror that is out,
/// that the check of the embedding or `accepts` rejects, or that does not
/// refine the facts), or `None` if no try gives one.
fn retried_mirror(
    why: Out,
    attempt: &mut dyn FnMut(Retry, bool) -> Option<Mirrored>,
) -> Option<Mirrored> {
    retry_stages()
        .into_iter()
        .filter(|(reasons, _)| reasons.contains(&why))
        .flat_map(|(_, tries)| tries)
        .find_map(|(retry, stacked)| attempt(retry, stacked))
}

/// Binds the held reference of a load again right after each call that can
/// change the storage of the root of the load, if `held_ok` fails on the
/// mirror `m` with the homes `homes`.
///
/// A call with a mutable argument whose group has the root `x` (for
/// example `v.push(x)` with `&mut v`) can put a new value into the slot of
/// `x`. The IR has no store of that value, so a load of the slot after the
/// call does not read the held reference (`ir_held::held_ok`). The callee
/// can put into the slot only a reference that it gets: the old value of
/// the slot or a reference argument. The checker gives the version of the
/// local the places of all of them (`points_into`).
///
/// So for each root `x` whose loads all have one held reference `h` with
/// the home `x`, and each call node that can change the storage of `x`
/// with one successor `s` that is a `Nop` with no other predecessor and
/// no facts, `s` binds `h` with a copy of itself (the old value stays),
/// and a new node next to `s` binds `h` with a copy of each reference
/// argument of the call whose groups `h` has (`branch_borrows`). The node
/// does not kill `h`: the facts do not rebind it, and a binding with no
/// kill keeps each invalidation of `h` (the check of the facts is only
/// stricter). `ir_stores::stores_ok` accepts the binding with no store of
/// the IR, because each edge into `s` comes from such a call
/// (`spec_after_call`).
///
/// Changes the mirror in place. Gives what changed ([`CallStores`]), or
/// `None` if no node changes. The caller then needs `embed_errors`,
/// `accepts`, `held_ok`, `stores_ok` and `refines`, else it undoes the
/// change ([`undo_call_stores`]).
fn call_stores(m: &mut EmbedBody, homes: &[Option<usize>]) -> Option<CallStores> {
    // The one held reference of the loads of each root, or `None` if the
    // loads of the root have other held references.
    let mut held: BTreeMap<usize, Option<usize>> = BTreeMap::new();
    for d in &m.nodes {
        let EmbedInstr::Load { src, held: h, .. } = d.instr else {
            continue;
        };
        let Some(x) = m.groups.get(src).and_then(|g| g.first()).map(|g| g.root) else {
            continue;
        };
        let e = held.entry(x).or_insert(Some(h));
        if *e != Some(h) {
            *e = None;
        }
    }
    let held: BTreeMap<usize, usize> = held
        .into_iter()
        .filter_map(|(x, h)| h.map(|h| (x, h)))
        .filter(|&(x, h)| homes.get(h).copied().flatten() == Some(x))
        .collect();
    if held.is_empty() {
        return None;
    }
    let mut preds: Vec<usize> = vec![0; m.nodes.len()];
    for d in &m.nodes {
        for &q in &d.succs {
            if let Some(c) = preds.get_mut(q) {
                *c += 1;
            }
        }
    }
    let same =
        |a: &EmbedGroup, b: &EmbedGroup| a.root == b.root && a.path == b.path && a.wild == b.wild;
    let groups_of = |v: usize| m.groups.get(v).map_or(&[][..], Vec::as_slice);
    // The binding nodes `(s, h, sources)`.
    let mut plan: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    for d in &m.nodes {
        let args: &[(usize, bool)] = match &d.instr {
            EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => args,
            _ => continue,
        };
        let [s] = d.succs.as_slice() else { continue };
        let s = *s;
        let quiet = m.nodes.get(s).is_some_and(|n| {
            matches!(n.instr, EmbedInstr::Nop)
                && n.kill.is_empty()
                && n.uses.is_empty()
                && n.gen.is_empty()
        });
        if s == 0 || !quiet || preds.get(s) != Some(&1) {
            continue;
        }
        // The root that the call changes, with its held reference.
        let mut hit = held.iter().filter(|&(&x, _)| {
            args.iter()
                .any(|&(a, is_mut)| is_mut && groups_of(a).iter().any(|g| g.root == x))
        });
        let (Some((_, &h)), None) = (hit.next(), hit.next()) else {
            continue;
        };
        // The reference arguments that the callee can put into the slot:
        // each group of the argument is a group of `h`.
        let srcs: Vec<usize> = args
            .iter()
            .filter(|&&(a, is_mut)| {
                !is_mut
                    && a != h
                    && m.clos.get(a).is_some_and(Option::is_none)
                    && !groups_of(a).is_empty()
                    && groups_of(a)
                        .iter()
                        .all(|g| groups_of(h).iter().any(|y| same(g, y)))
            })
            .map(|&(a, _)| a)
            .collect();
        plan.push((s, h, srcs));
    }
    if plan.is_empty() {
        return None;
    }
    let edit = CallStores {
        nodes: m.nodes.len(),
        live: m.live.len(),
        bound: plan.iter().map(|p| p.0).collect(),
    };
    for (s, h, srcs) in plan {
        if let Some(n) = m.nodes.get_mut(s) {
            n.instr = EmbedInstr::Copy { dst: h, src: h };
            n.uses = vec![h];
        }
        for a in srcs {
            branch_borrows(&mut m.nodes, s, EmbedInstr::Copy { dst: h, src: a });
            if let Some(n) = m.nodes.last_mut() {
                n.uses = vec![a];
            }
            // The new node has the locals of `s`.
            if let Some(l) = m.live.get(s).cloned() {
                m.live.push(l);
            }
        }
    }
    Some(edit)
}

/// What [`call_stores`] changed: the count of nodes and of rows of `live`
/// before, and the nodes that it made bindings (they were `Nop` nodes
/// with no facts).
struct CallStores {
    /// The count of nodes before.
    nodes: usize,
    /// The count of rows of `live` before.
    live: usize,
    /// The nodes that bind the held reference.
    bound: Vec<usize>,
}

/// Undoes the change `edit` of [`call_stores`] on the mirror `m`.
fn undo_call_stores(m: &mut EmbedBody, edit: &CallStores) {
    m.nodes.truncate(edit.nodes);
    m.live.truncate(edit.live);
    for d in &mut m.nodes {
        d.succs.retain(|&q| q < edit.nodes);
    }
    for &s in &edit.bound {
        if let Some(n) = m.nodes.get_mut(s) {
            n.instr = EmbedInstr::Nop;
            n.uses.clear();
        }
    }
}

/// The home of each variable of the facts (`weft_verified::ir_held`): the
/// root whose storage holds the value of the variable. It is the root of
/// the place of its owner in the facts (`owner(Rt, V)`): a version of a
/// local, the cell of a local that a closure captures `ByRef`, or a local
/// of a callee frame. A variable with owners of two roots has no home
/// (the check `ir_held::homes_owned` then refuses the body). Other
/// variables have no home.
///
/// The homes do not read the roots of the locals (`Roots::local_roots`),
/// which the roots of the stores of the IR read (`super::stores`). But the
/// fact generator makes the owner row of each local from that table, so a
/// wrong root there still moves the homes and the stores in the same way
/// (trusted-base item T5, narrowed to T1).
fn homes_of(f: &FnFacts) -> BTreeMap<VarId, usize> {
    let mut owned: BTreeMap<VarId, BTreeSet<usize>> = BTreeMap::new();
    for &(q, v) in &f.owner {
        if let Some(r) = f
            .places
            .get(q.index())
            .and_then(|p| usize::try_from(p.root.0).ok())
        {
            owned.entry(v).or_default().insert(r);
        }
    }
    owned
        .into_iter()
        .filter_map(|(v, rs)| match rs.iter().collect::<Vec<_>>().as_slice() {
            [r] => Some((v, **r)),
            _ => None,
        })
        .collect()
}

/// The home of each variable of mirror `m` (`weft_verified::ir_held`).
///
/// There is one pair for each variable of the facts with a mirror
/// variable: the mirror variable and the home of the variable of the facts.
/// The verified `ir_held::homes_owned` checks the pairs against the owner
/// rows of the facts (`weft_verified::cert::borrowing_cert`), and the
/// verified `ir_held::mirror_homes` decides the homes from all the pairs
/// (`spec_homes_of`). Each version of a local has its owner row
/// (`super::emit_parts` adds the owner rows before `Holders::finish`), so a
/// pair with no home is a variable that the facts do not own.
///
/// - A mirror variable of variables of the facts has their home. If they
///   do not all have the same home (or one has a home and one has no
///   home), no home is right for each binding of the mirror variable: then
///   no variable has a home, and the certificate refuses the body.
/// - A new parameter that is the held reference of a load (`More::Load`)
///   stands for the value in the slot at the start: its home is the root
///   of the groups of the source of each load of it.
/// - Each other variable has no home.
///
/// Gives the homes, the pairs, and the variable of the facts of each pair.
fn mirror_homes(
    m: &EmbedBody,
    vars: &VarMap,
    fact_homes: &BTreeMap<VarId, usize>,
) -> (Vec<Option<usize>>, HomePairs, Vec<usize>) {
    let of: Vec<usize> = vars.keys().map(|v| v.index()).collect();
    let pairs: Vec<(usize, Option<usize>)> = vars
        .iter()
        .map(|(v, &mv)| (mv, fact_homes.get(v).copied()))
        .collect();
    let homes = weft_verified::ir_held::mirror_homes(m, &pairs)
        .unwrap_or_else(|| vec![None; m.groups.len()]);
    (homes, pairs, of)
}

/// True if a node outside the body that reaches the body (an inert node of
/// `refinement`) invalidates a variable that the body uses. Then the facts
/// can have an error in the body that no mirror of the body has, and
/// `ir_refine::refines` fails: the body is out of the fragment.
fn inert_gens(
    f: &FnFacts,
    gen: &BTreeSet<(VarId, NodeId)>,
    succs: &[Vec<usize>],
    nodes: &[usize],
    landings: &[(NodeId, usize)],
) -> bool {
    let mut mapped: BTreeSet<usize> = nodes.iter().copied().collect();
    mapped.extend(landings.iter().map(|(n, _)| n.index()));
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); succs.len()];
    for (a, ss) in succs.iter().enumerate() {
        for &b in ss {
            if let Some(x) = preds.get_mut(b) {
                x.push(a);
            }
        }
    }
    let mut inert: BTreeSet<usize> = BTreeSet::new();
    let mut work: Vec<usize> = mapped
        .iter()
        .flat_map(|&q| preds.get(q).map_or(&[][..], Vec::as_slice))
        .copied()
        .filter(|a| !mapped.contains(a))
        .collect();
    while let Some(a) = work.pop() {
        if inert.insert(a) {
            work.extend(preds.get(a).map_or(&[][..], Vec::as_slice));
        }
    }
    let used: BTreeSet<VarId> = f
        .uses
        .iter()
        .filter(|&&(_, n)| mapped.contains(&n.index()))
        .map(|&(v, _)| v)
        .collect();
    gen.iter()
        .any(|&(v, n)| inert.contains(&n.index()) && used.contains(&v))
}

/// The map from the facts of the component to the mirror of one body
/// (`weft_verified::ir_refine::Refinement`).
///
/// Node `m.nodes[i]` of the facts
/// is node `i` of the mirror, and each variable of `m.vars` has its mirror
/// variable. `g` is the W0301 facts of the component
/// (`weft_check::proof::fact_graph`). `None` if a node of the lists is out
/// of range.
pub fn refinement(g: &FactGraph, m: &Mirrored) -> Option<Refinement> {
    let len = g.nodes.len();
    let nodes: Vec<usize> = m.nodes.iter().map(|n| n.index()).collect();
    let landings: Vec<(usize, usize)> = m.landings.iter().map(|&(n, i)| (n.index(), i)).collect();
    let vars: Vec<(usize, usize)> = m.vars.iter().map(|(v, &i)| (v.index(), i)).collect();
    let mut mapped = vec![false; len];
    for &n in nodes.iter().chain(landings.iter().map(|(n, _)| n)) {
        if let Some(x) = mapped.get_mut(n) {
            *x = true;
        }
    }
    let nv = g
        .nodes
        .iter()
        .flat_map(|d| d.kill.iter().chain(&d.uses).chain(&d.gen).copied())
        .map(|v| v.saturating_add(1))
        .max()
        .unwrap_or(0);
    // The inert nodes: the nodes outside the body with an edge into it,
    // and each predecessor of an inert node. The check needs them to
    // invalidate nothing (for example a `handle landing` that no entry
    // reaches). The check `ir_refine::refines` decides them.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); len];
    for (a, d) in g.nodes.iter().enumerate() {
        for &b in &d.succs {
            if let Some(x) = preds.get_mut(b) {
                x.push(a);
            }
        }
    }
    let mut inert = vec![false; len];
    let mut work: Vec<usize> = Vec::new();
    for (q, ps) in preds.iter().enumerate() {
        if mapped.get(q).copied().unwrap_or(false) {
            for &a in ps {
                if !mapped.get(a).copied().unwrap_or(false) {
                    work.push(a);
                }
            }
        }
    }
    while let Some(a) = work.pop() {
        match inert.get_mut(a) {
            Some(x) if !*x => *x = true,
            _ => continue,
        }
        work.extend(preds.get(a).map_or(&[][..], Vec::as_slice));
    }
    // The node map and the variable map: the verified copy of the lists
    // (`copies::body_map`, `spec_map_of`).
    weft_verified::copies::body_map(len, nv, &nodes, &landings, &vars, inert)
}

/// The groups of the variables, the local of each variable and the group
/// of each changed place.
type VarInfo<'a> = (
    &'a BTreeMap<VarId, Result<Groups, Out>>,
    &'a BTreeMap<VarId, (BodyId, LocalId)>,
    &'a PlaceGroups,
    &'a FullLabels,
);

/// B1+: the number of locals and the locals at each node of a mirror. A
/// local that some node starts (`Alloc`) does not exist at the entry; each
/// other local exists there. The locals follow the edges.
///
/// # Errors
///
/// The two sides of a join do not agree, or a node starts a local that
/// exists, or ends or borrows one that does not exist.
fn live_locals(
    out: &[EmbedNode],
    groups: &[Vec<EmbedGroup>],
    restarts: &BTreeSet<usize>,
) -> Result<(usize, Vec<Vec<bool>>), Out> {
    let root = |i: &EmbedInstr| match *i {
        EmbedInstr::Borrow { x, .. }
        | EmbedInstr::BorrowPath { x, .. }
        | EmbedInstr::Alloc { x }
        | EmbedInstr::Free { x } => Some(x),
        _ => None,
    };
    let nl = 1 + out
        .iter()
        .filter_map(|n| root(&n.instr))
        .chain(groups.iter().flatten().map(|g| g.root))
        .max()
        .unwrap_or(0);
    let mut start = vec![true; nl];
    for (k, n) in out.iter().enumerate() {
        if let EmbedInstr::Alloc { x } = n.instr {
            if let Some(s) = start.get_mut(x).filter(|_| !restarts.contains(&k)) {
                *s = false;
            }
        }
    }
    let mut live: Vec<Option<Vec<bool>>> = vec![None; out.len()];
    let mut work = Vec::new();
    if !out.is_empty() {
        live[0] = Some(start);
        work.push(0);
    }
    while let Some(n) = work.pop() {
        let row = live
            .get(n)
            .cloned()
            .flatten()
            .ok_or("a node out of range")?;
        let node = out.get(n).ok_or("a node out of range")?;
        let mut next = row.clone();
        match node.instr {
            EmbedInstr::Alloc { x } => {
                if row.get(x) != Some(&false) {
                    return Err("a start of a local that exists");
                }
                next[x] = true;
            }
            EmbedInstr::Free { x } => {
                if row.get(x) != Some(&true) {
                    return Err("an end of a local that does not exist");
                }
                next[x] = false;
            }
            EmbedInstr::Borrow { x, .. } | EmbedInstr::BorrowPath { x, .. }
                if row.get(x) != Some(&true) =>
            {
                return Err("a borrow of a local that does not exist");
            }
            _ => {}
        }
        for &m in &node.succs {
            match live.get_mut(m).ok_or("a node out of range")? {
                Some(old) if *old != next => return Err(LOCALS_JOIN),
                Some(_) => {}
                slot @ None => {
                    *slot = Some(next.clone());
                    work.push(m);
                }
            }
        }
    }
    let live = live
        .into_iter()
        .map(|r| r.unwrap_or_else(|| vec![false; nl]))
        .collect();
    Ok((nl, live))
}

/// The locals at each node of a mirror, as `live_locals` gives them, but
/// with no propagation along the edges out of the nodes `skip`. `None` for
/// a node that no other edge reaches.
fn locals_without(
    out: &[EmbedNode],
    nl: usize,
    skip: &[usize],
) -> Result<Vec<Option<Vec<bool>>>, Out> {
    let mut start = vec![true; nl];
    for n in out {
        if let EmbedInstr::Alloc { x } = n.instr {
            if let Some(s) = start.get_mut(x) {
                *s = false;
            }
        }
    }
    let mut live: Vec<Option<Vec<bool>>> = vec![None; out.len()];
    let mut work = Vec::new();
    if !out.is_empty() {
        live[0] = Some(start);
        work.push(0);
    }
    while let Some(n) = work.pop() {
        if skip.contains(&n) {
            continue;
        }
        let row = live
            .get(n)
            .cloned()
            .flatten()
            .ok_or("a node out of range")?;
        let node = out.get(n).ok_or("a node out of range")?;
        let mut next = row;
        match node.instr {
            EmbedInstr::Alloc { x } | EmbedInstr::Free { x } => {
                if let Some(b) = next.get_mut(x) {
                    *b = matches!(node.instr, EmbedInstr::Alloc { .. });
                }
            }
            _ => {}
        }
        for &m in &node.succs {
            match live.get_mut(m).ok_or("a node out of range")? {
                Some(_) => {}
                slot @ None => {
                    *slot = Some(next.clone());
                    work.push(m);
                }
            }
        }
    }
    Ok(live)
}

/// The re-entry of a `multi` resume (`docs/ir.md` 6.5, "Re-entry edges"):
/// the end of the copied region goes to the `Copy` node of the suspension
/// point, and the `Copy` node goes to its `Ret` node. The run then goes on
/// with a copy of the frames of the continuation (`copy_frames` of the
/// machine): each local of the copied frames is a new allocation, with a
/// copy of the value at the suspension point. The copied region ended these
/// locals (`Free`). So before each `Copy` node, the mirror starts each local
/// that exists at the `Ret` node but not at the end of the region: an
/// `Alloc` of the local, then a call that changes the new local through a
/// new mutable reference (it gives the local any value: the copy). These
/// are instructions of B1+, so the B1 theorems apply as for a `Live` of a
/// local and an assignment to it. A variable whose groups have the root of
/// such a local is invalid there: the call invalidates it (`gen`).
///
/// # Errors
///
/// A local exists at the end of the region but not at the `Ret` node, a
/// `Copy` node is reached only by its re-entry edges, or the successors of
/// a `Copy` node do not agree.
fn reentry_starts(
    out: &mut Vec<EmbedNode>,
    groups: &mut Vec<Vec<EmbedGroup>>,
    clos: &mut Vec<VarKind>,
    (copy_nodes, through): (&[usize], &[(usize, usize)]),
    unbound: &mut Vec<(usize, usize)>,
    rows: bool,
) -> Result<BTreeSet<usize>, Out> {
    const WHY: Out = LOCALS_JOIN;
    let mut restarts = BTreeSet::new();
    if copy_nodes.is_empty() {
        return Ok(restarts);
    }
    let root = |i: &EmbedInstr| match *i {
        EmbedInstr::Borrow { x, .. }
        | EmbedInstr::BorrowPath { x, .. }
        | EmbedInstr::Alloc { x }
        | EmbedInstr::Free { x } => Some(x),
        _ => None,
    };
    let nl = 1 + out
        .iter()
        .filter_map(|n| root(&n.instr))
        .chain(groups.iter().flatten().map(|g| g.root))
        .max()
        .unwrap_or(0);
    let live = locals_without(out, nl, copy_nodes)?;
    // The starts before each `Copy` node: the nodes whose edges into the
    // `Copy` node go through the starts (`None`: each node), and the locals
    // that start.
    let mut starts: Vec<(usize, Option<Vec<usize>>, Vec<usize>)> = Vec::new();
    for &c in copy_nodes {
        let Some(at_copy) = live.get(c).cloned().flatten() else {
            // No run reaches the `Copy` node.
            continue;
        };
        // With `rows`, the edges into the `Copy` node in sets of the same
        // locals after the node of the edge: each set gets its own starts.
        // Else one set: the locals that the first run into the node gives.
        let ins: Vec<(Vec<bool>, Option<Vec<usize>>)> = if rows {
            let mut by_row: BTreeMap<Vec<bool>, Vec<usize>> = BTreeMap::new();
            for (q, d) in out.iter().enumerate() {
                if !d.succs.contains(&c) {
                    continue;
                }
                let Some(mut row) = live.get(q).cloned().flatten() else {
                    continue;
                };
                if let EmbedInstr::Alloc { x } | EmbedInstr::Free { x } = d.instr {
                    if let Some(b) = row.get_mut(x) {
                        *b = matches!(d.instr, EmbedInstr::Alloc { .. });
                    }
                }
                by_row.entry(row).or_default().push(q);
            }
            by_row.into_iter().map(|(r, qs)| (r, Some(qs))).collect()
        } else {
            vec![(at_copy, None)]
        };
        let succs = out.get(c).map(|d| d.succs.clone()).unwrap_or_default();
        let mut sets: Vec<(Option<Vec<usize>>, Vec<usize>)> = Vec::new();
        for (at_in, from) in ins {
            let mut want: Option<Vec<usize>> = None;
            for &m in &succs {
                let at_ret = live.get(m).cloned().flatten().ok_or(WHY)?;
                let mut xs = Vec::new();
                for x in 0..nl {
                    match (at_in.get(x), at_ret.get(x)) {
                        (Some(false), Some(true)) => xs.push(x),
                        (Some(a), Some(b)) if a == b => {}
                        _ => return Err(WHY),
                    }
                }
                if want.as_ref().is_some_and(|w| *w != xs) {
                    return Err(WHY);
                }
                want = Some(xs);
            }
            sets.push((from, want.unwrap_or_default()));
        }
        // A binding of the `Copy` node points into a copied local (or
        // borrows through a copied handle, `through`): that local starts
        // again here. Else the node binds nothing, and its kill is an end
        // (the caller checks it with `ends_unread`). Each set of edges must
        // agree.
        let via = through.iter().find(|&&(n, _)| n == c).map(|&(_, h)| h);
        if let Some(d) = out.get_mut(c) {
            if let EmbedInstr::Borrow { dst, x } | EmbedInstr::BorrowPath { dst, x, .. } = d.instr {
                let x = via.unwrap_or(x);
                let n_in = sets.iter().filter(|(_, xs)| xs.contains(&x)).count();
                if n_in == 0 {
                    d.instr = EmbedInstr::Nop;
                    unbound.push((c, dst));
                } else if n_in != sets.len() {
                    return Err(WHY);
                }
            }
        }
        for (from, xs) in sets {
            if !xs.is_empty() {
                starts.push((c, from, xs));
            }
        }
    }
    let mut calls: Vec<(usize, EmbedGroup)> = Vec::new();
    // The nodes of a choice next to each `Copy` node (`branch_borrows`, of
    // a value with more groups): they have the edges of the `Copy` node,
    // so the locals start again before them too.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); out.len()];
    for (q, d) in out.iter().enumerate() {
        for &s in &d.succs {
            if let Some(ps) = preds.get_mut(s) {
                if !ps.contains(&q) {
                    ps.push(q);
                }
            }
        }
    }
    let twins: BTreeMap<usize, Vec<usize>> = copy_nodes
        .iter()
        .filter_map(|&c| {
            let d = out.get(c)?;
            let dst = bound_var(&d.instr)?;
            let ts = (0..out.len())
                .filter(|&t| {
                    t != c
                        && out
                            .get(t)
                            .is_some_and(|e| e.succs == d.succs && bound_var(&e.instr) == Some(dst))
                        && preds.get(t) == preds.get(c)
                })
                .collect();
            Some((c, ts))
        })
        .collect();
    for (c, mut from, xs) in starts {
        let qs = from
            .clone()
            .unwrap_or_else(|| preds.get(c).cloned().unwrap_or_default());
        for x in xs {
            let t = groups.len();
            let g = EmbedGroup {
                root: x,
                path: Vec::new(),
                wild: false,
            };
            groups.push(vec![EmbedGroup {
                root: x,
                path: Vec::new(),
                wild: false,
            }]);
            clos.push(None);
            restarts.insert(out.len());
            insert_from(out, &mut from, c, EmbedInstr::Alloc { x });
            insert_from(out, &mut from, c, EmbedInstr::Borrow { dst: t, x });
            let k = out.len();
            insert_from(
                out,
                &mut from,
                c,
                EmbedInstr::Call {
                    args: vec![(t, true)],
                },
            );
            if let Some(d) = out.get_mut(k) {
                d.uses.push(t);
            }
            calls.push((k, g));
        }
        // The edges of `qs` into each twin of `c` go from the last new
        // node instead.
        if let Some(&[last]) = from.as_deref() {
            for &tw in twins.get(&c).map_or(&[][..], Vec::as_slice) {
                for &q in &qs {
                    if let Some(d) = out.get_mut(q) {
                        d.succs.retain(|&s| s != tw);
                    }
                }
                if let Some(d) = out.get_mut(last) {
                    if !d.succs.contains(&tw) {
                        d.succs.push(tw);
                    }
                }
            }
        }
    }
    // The `gen` facts of the new calls: each reference with a group below
    // the root of the local, and each closure value with such a captured
    // reference (`spec_invalidates` of `ir_embed`).
    for (k, m) in calls {
        let hit = |i: usize| {
            groups
                .get(i)
                .is_some_and(|gi| gi.iter().any(|g| group_below(&m, g)))
        };
        let gen: Vec<usize> = (0..groups.len())
            .filter(|&v| match clos.get(v) {
                Some(Some(caps)) => caps.iter().any(|&(i, _)| hit(i)),
                _ => hit(v),
            })
            .collect();
        if let Some(d) = out.get_mut(k) {
            for v in gen {
                if !d.gen.contains(&v) {
                    d.gen.push(v);
                }
            }
        }
    }
    Ok(restarts)
}

/// The statement of the `Main` node with key `key`, with its body.
fn stmt_at(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, &StmtKind)> {
    if key.phase != Phase::Main || key.at == TERM {
        return None;
    }
    let st = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?
        .stmts
        .get(key.at as usize)?;
    Some((key.body, &st.kind))
}

/// B2+: the local that the call of the `Main` node with key `key` runs,
/// when the callee is a function value in a local (an invoke).
fn callee_local(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, LocalId)> {
    if key.phase != Phase::Main || key.at != TERM {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Call {
            callee: Callee::Value(Operand::Copy(q) | Operand::Move(q)),
            ..
        } if q.proj.is_empty() => Some(own(p, key.body, q.local)),
        _ => None,
    }
}

/// The part (the key of the local and the steps) of each version of a part
/// with a variable of its own.
type PartOf = BTreeMap<VarId, (crate::analysis::Key, Vec<crate::analysis::PathStep>)>;

/// B2+: the closure values of an island. A variable is a closure value if a
/// node of the island binds it to a new closure (`Aggregate` of a closure),
/// or to a copy of such a closure value. Each other variable is a reference (a
/// function value with no maker in the island too).
///
/// A closure value can be in a part of a local (track P, closure values in
/// a struct or a tuple). These are copies of a closure value too:
///
/// - a struct, a tuple or a variant whose only operand that holds
///   references is a closure value: the value holds the captured references
///   of that closure value and no other;
/// - a copy of a part of a local (`copy h.f`, no dereference) whose variable
///   (the deepest part above with a variable of its own, or the local) is a
///   closure value;
/// - a write of a part with a variable of its own (`h.f = c`) from a
///   closure value.
///
/// The binding (`statement_binding`) then gives each one a `CopyClo`, and
/// fails if the source is not a closure value.
fn closure_values(
    p: &weft_ir::Program,
    f: &FnFacts,
    keys: &BTreeMap<usize, NodeKey>,
    (locals, part_of): (&BTreeMap<VarId, (BodyId, LocalId)>, &PartOf),
    nodes: &[usize],
    (fn_items, fn_refs, clo_rets, bare, mixed): (bool, bool, bool, bool, bool),
) -> BTreeSet<VarId> {
    // With `clo_rets`, the places of each variable (`points_into`): the
    // result of a `join` into a local that is not a function value is a
    // closure value if its variable points only into places of the handle.
    let mut places: BTreeMap<VarId, BTreeSet<PlaceId>> = BTreeMap::new();
    if clo_rets {
        for &(v, q) in &f.points_into {
            places.entry(v).or_default().insert(q);
        }
    }
    // With `bare` (`Retry::bare`), the variables with a place: an operand
    // whose variables have no place holds no reference.
    let placed: Option<BTreeSet<VarId>> =
        bare.then(|| f.points_into.iter().map(|&(v, _)| v).collect());
    let mut kills: BTreeMap<usize, Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.rebound_at {
        kills.entry(n.index()).or_default().push(v);
    }
    let mut used: BTreeMap<usize, Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.uses {
        used.entry(n.index()).or_default().push(v);
    }
    // With `fn_refs`, a variable that a copy of a whole local binds from a
    // function value with no maker (a used variable of the local that is
    // not a closure value) is not a closure value (`banned`), and nor is a
    // copy of it. Each pass of the outer loop can ban more variables.
    let mut banned: BTreeSet<VarId> = BTreeSet::new();
    loop {
        let out = closure_values_with(
            p,
            (&kills, &used),
            keys,
            (locals, part_of),
            nodes,
            (
                fn_items,
                clo_rets.then_some(&places),
                placed.as_ref(),
                mixed,
            ),
            &banned,
        );
        if !fn_refs {
            return out;
        }
        let before = banned.len();
        for &g in nodes {
            let Some((sb, StmtKind::Assign(lhs, Rvalue::Use(Operand::Copy(q) | Operand::Move(q))))) =
                keys.get(&g).and_then(|&k| stmt_at(p, k))
            else {
                continue;
            };
            if !lhs.proj.is_empty() || !q.proj.is_empty() {
                continue;
            }
            let src = own(p, sb, q.local);
            let srcs: Vec<&VarId> = used
                .get(&g)
                .map_or(&[][..], Vec::as_slice)
                .iter()
                .filter(|v| locals.get(v) == Some(&src))
                .collect();
            if srcs.is_empty() || srcs.iter().any(|v| out.contains(v)) {
                continue;
            }
            let target = own(p, sb, lhs.local);
            for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                if locals.get(&v) == Some(&target) && out.contains(&v) {
                    banned.insert(v);
                }
            }
        }
        if banned.len() == before {
            return out;
        }
    }
}

/// The closure values of [`Retry::bare`] that [`closure_values`] does not
/// find because their bindings read one another (`fs = Next(|| f(), fs)`):
/// the largest set of variables with a place, not in `out`, such that each
/// binding of each one is a statement of the island that writes its whole
/// local with a closure, or with a copy or an aggregate whose operands are
/// constants or whole locals whose used variables with a place are in the
/// set or in `out`. A variable that another node binds is not in the set.
fn bare_closures(
    p: &weft_ir::Program,
    f: &FnFacts,
    keys: &BTreeMap<usize, NodeKey>,
    (locals, nodes): (&BTreeMap<VarId, (BodyId, LocalId)>, &[usize]),
    out: &BTreeSet<VarId>,
) -> BTreeSet<VarId> {
    let placed: BTreeSet<VarId> = f.points_into.iter().map(|&(v, _)| v).collect();
    let island: BTreeSet<usize> = nodes.iter().copied().collect();
    let mut used: NodeVars = BTreeMap::new();
    for &(v, n) in &f.uses {
        used.entry(n.index()).or_default().push(v);
    }
    let mut binds: BTreeMap<VarId, Vec<usize>> = BTreeMap::new();
    for &(v, n) in &f.rebound_at {
        binds.entry(v).or_default().push(n.index());
    }
    // The operands of the binding of `v` at node `g`, or `None` if the
    // binding is not of the form above.
    let operands = |v: VarId, g: usize| -> Option<(BodyId, Vec<Place>)> {
        if !island.contains(&g) {
            return None;
        }
        let (sb, StmtKind::Assign(lhs, rv)) = keys.get(&g).and_then(|&k| stmt_at(p, k))? else {
            return None;
        };
        if !lhs.proj.is_empty() || locals.get(&v) != Some(&own(p, sb, lhs.local)) {
            return None;
        }
        let ops: &[Operand] = match rv {
            Rvalue::Aggregate(AggKind::Closure(_), _) => &[],
            Rvalue::Aggregate(
                AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
                ops,
            ) => ops,
            Rvalue::Use(o @ (Operand::Copy(_) | Operand::Move(_))) => std::slice::from_ref(o),
            _ => return None,
        };
        let mut qs = Vec::new();
        for o in ops {
            match o {
                Operand::Const(_) => {}
                Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => qs.push(q.clone()),
                _ => return None,
            }
        }
        Some((sb, qs))
    };
    let mut set: BTreeSet<VarId> = binds
        .iter()
        .filter(|(v, ns)| {
            placed.contains(v) && !out.contains(v) && ns.iter().all(|&g| operands(**v, g).is_some())
        })
        .map(|(v, _)| *v)
        .collect();
    loop {
        let before = set.len();
        let keep: BTreeSet<VarId> = set
            .iter()
            .copied()
            .filter(|&v| {
                binds.get(&v).is_some_and(|ns| {
                    ns.iter().all(|&g| {
                        let Some((sb, qs)) = operands(v, g) else {
                            return false;
                        };
                        let used_here = used.get(&g).map_or(&[][..], Vec::as_slice);
                        qs.iter().all(|q| {
                            let l = own(p, sb, q.local);
                            used_here
                                .iter()
                                .filter(|w| locals.get(w) == Some(&l) && placed.contains(w))
                                .all(|w| set.contains(w) || out.contains(w))
                        })
                    })
                })
            })
            .collect();
        set = keep;
        if set.len() == before {
            return set;
        }
    }
}

/// [`Retry::widen`]: gives the destination of each copy of the island the
/// places of its source that it does not have. A copy of a whole local
/// (`x = copy y`), a borrow of the whole referent of a reference
/// (`x = &(*y)`, a copy of `y` in the mirror) or an aggregate
/// (`x = V(y, ..)`) at a node `g` binds each
/// variable of `x` that the facts rebind at `g` from each variable of the
/// operands that the facts use at `g`. When the source is a join of
/// versions (B1m, [`joined_versions`]), it has the places of each version,
/// and the destination can have fewer: no `Copy` fits. With the places of
/// the source, the destination is valid at fewer nodes than in the facts,
/// so the mirror is only stricter. The pass repeats until no group
/// changes, for chains of copies. Closure values do not change.
fn widen_copies(
    p: &weft_ir::Program,
    f: &FnFacts,
    (keys, locals): (&BTreeMap<usize, NodeKey>, &LocalsOf),
    (joined, clo_vars): (&BTreeMap<VarId, VarId>, &BTreeSet<VarId>),
    gs: &mut BTreeMap<VarId, Groups>,
) {
    let rep = |v: VarId| joined.get(&v).copied().unwrap_or(v);
    let mut pairs: Vec<(VarId, VarId)> = Vec::new();
    for (&g, &k) in keys {
        let Some((sb, StmtKind::Assign(lhs, rv))) = stmt_at(p, k) else {
            continue;
        };
        if !lhs.proj.is_empty() {
            continue;
        }
        let reborrow;
        // A borrow below the referent: only a source with more groups.
        let mut multi = false;
        let ops: Vec<&Operand> = match rv {
            Rvalue::Use(o) => vec![o],
            Rvalue::Ref(q) if q.proj.as_slice() == [Proj::Deref(DerefKind::Ref)] => {
                reborrow = Operand::Copy(Place {
                    local: q.local,
                    proj: Vec::new(),
                });
                vec![&reborrow]
            }
            // A borrow below the referent of a reference with more groups
            // (`&(*x)[i]`): its children can have other labels, so no
            // `Child` fits. The destination gets the groups of the source,
            // and the binding is a copy (`ref_binding`).
            Rvalue::Ref(q)
                if matches!(q.proj.split_first(), Some((Proj::Deref(DerefKind::Ref), rest))
                    if !rest.is_empty() && !rest.iter().any(|x| matches!(x, Proj::Deref(_)))) =>
            {
                reborrow = Operand::Copy(Place {
                    local: q.local,
                    proj: Vec::new(),
                });
                multi = true;
                vec![&reborrow]
            }
            Rvalue::Aggregate(
                AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
                ops,
            ) => ops.iter().collect(),
            _ => continue,
        };
        // A part of a local with no dereference (`copy (e as V).0`,
        // `copy x.f`) is a value of the local: the facts can give the
        // destination fewer places than the local holds (only the places of
        // the payload of one variant), so its source is each used variable
        // of the local, as for a copy of the whole local.
        let srcs: Vec<(BodyId, LocalId)> = ops
            .iter()
            .filter_map(|o| match o {
                Operand::Copy(q) | Operand::Move(q)
                    if !q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) =>
                {
                    Some(own(p, sb, q.local))
                }
                _ => None,
            })
            .collect();
        let target = own(p, sb, lhs.local);
        let dsts = f
            .rebound_at
            .iter()
            .filter(|&&(v, n)| n.index() == g && locals.get(&v) == Some(&target))
            .map(|&(v, _)| rep(v));
        let froms: Vec<VarId> = f
            .uses
            .iter()
            .filter(|&&(v, n)| n.index() == g && locals.get(&v).is_some_and(|l| srcs.contains(l)))
            .map(|&(v, _)| rep(v))
            .collect();
        for d in dsts {
            for &s in &froms {
                let more = gs.get(&s).is_some_and(|(pl, _)| pl.len() > 1);
                if d != s && !clo_vars.contains(&d) && !clo_vars.contains(&s) && (!multi || more) {
                    pairs.push((d, s));
                }
            }
        }
    }
    loop {
        let mut changed = false;
        for &(d, s) in &pairs {
            let Some(from) = gs.get(&s).map(|(pl, g)| (pl.clone(), copy_groups(g))) else {
                continue;
            };
            let Some(into) = gs.get_mut(&d) else {
                continue;
            };
            for (pl, g) in from.0.into_iter().zip(from.1) {
                if !into.0.contains(&pl) {
                    into.0.push(pl);
                    into.1.push(g);
                    changed = true;
                }
            }
        }
        if !changed {
            return;
        }
    }
}

/// The local of the destination of the `scope` whose `Exit` node has the
/// key `key`, if the destination is a whole local. The destination of a
/// `handle` is not here: its `PostValue` node also gives it a value (a new
/// result, `fresh_results`), and a closure value has no new results.
fn exit_dest(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, LocalId)> {
    if key.phase != Phase::Exit {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Scope { dest, .. } if dest.proj.is_empty() => Some(own(p, key.body, dest.local)),
        _ => None,
    }
}

/// The task local and the handle local of the `spawn` whose `Main` node
/// has the key `key`, if the task is a whole local and the handle goes to a
/// whole local.
fn spawn_locals(
    p: &weft_ir::Program,
    key: NodeKey,
) -> Option<((BodyId, LocalId), (BodyId, LocalId))> {
    if key.phase != Phase::Main || key.at != TERM {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Spawn {
            task: Operand::Copy(q) | Operand::Move(q),
            dest: Some(d),
            ..
        } if q.proj.is_empty() && d.proj.is_empty() => {
            Some((own(p, key.body, q.local), own(p, key.body, d.local)))
        }
        _ => None,
    }
}

/// The handle local of the `join` whose `Main` node has the key `key`, if
/// the handle is a whole local.
fn join_handle(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, LocalId)> {
    if key.phase != Phase::Main || key.at != TERM {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Join {
            task: Operand::Copy(q) | Operand::Move(q),
            ..
        } if q.proj.is_empty() => Some(own(p, key.body, q.local)),
        _ => None,
    }
}

/// The handle local and the destination local of the `join` whose `Ret`
/// node has the key `key`, if the destination is a whole local that can
/// hold a function value (`Props::callable`): the task gives a closure
/// value back. With `loose`, the destination can be each whole local that
/// holds no reference type (`Props::holds_refs`, such as `Option<fn()>`):
/// the caller must then find that the value is a closure value.
fn join_clo_result(
    p: &weft_ir::Program,
    key: NodeKey,
    loose: bool,
) -> Option<((BodyId, LocalId), (BodyId, LocalId))> {
    if key.phase != Phase::Ret || key.at != TERM {
        return None;
    }
    let body = p.bodies.get(key.body.index())?;
    let blk = body.blocks.get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Join {
            task: Operand::Copy(q) | Operand::Move(q),
            dest,
            ..
        } if q.proj.is_empty()
            && dest.proj.is_empty()
            && body
                .locals
                .get(dest.local.index())
                .is_some_and(|d| d.props.callable || (loose && !d.props.holds_refs)) =>
        {
            Some((own(p, key.body, q.local), own(p, key.body, dest.local)))
        }
        _ => None,
    }
}

/// The variables of a relation of the facts at each node (global index).
type NodeVars = BTreeMap<usize, Vec<VarId>>;

/// The local of each variable ([`locals_of`]).
type LocalsOf = BTreeMap<VarId, (BodyId, LocalId)>;

/// The places of each variable (`points_into`).
type VarPlaces = BTreeMap<VarId, BTreeSet<PlaceId>>;

/// The fixpoint of [`closure_values`] with no variable of `banned`.
fn closure_values_with(
    p: &weft_ir::Program,
    (kills, used): (&NodeVars, &NodeVars),
    keys: &BTreeMap<usize, NodeKey>,
    (locals, part_of): (&BTreeMap<VarId, (BodyId, LocalId)>, &PartOf),
    nodes: &[usize],
    (fn_items, places, placed, mixed): (bool, Option<&VarPlaces>, Option<&BTreeSet<VarId>>, bool),
    banned: &BTreeSet<VarId>,
) -> BTreeSet<VarId> {
    // The variable holds a part or all of the value of place `q` of body
    // `b` with no dereference: a version of the local, or a version of a
    // part at or above `q`.
    let of_place = |v: &VarId, b: BodyId, q: &Place| -> bool {
        if q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) {
            return false;
        }
        let (b, q) = value_through_captures(p, b, q);
        let q = &q;
        let l = own(p, b, q.local);
        if locals.get(v) == Some(&l) {
            return true;
        }
        let Some((key, path)) = value_path(p, b, q) else {
            return false;
        };
        part_of
            .get(v)
            .is_some_and(|(pk, ps)| *pk == key && path.starts_with(ps))
    };
    let mut out = BTreeSet::new();
    loop {
        let before = out.len();
        for &g in nodes {
            // The `Exit` node of a `scope` gives `dest` the value of `_0` of
            // the body: a copy of the closure value that the node uses
            // (`one_body_with`).
            if let Some(dest) = keys.get(&g).and_then(|&k| exit_dest(p, k)) {
                let used_here = used.get(&g).map_or(&[][..], Vec::as_slice);
                if used_here.iter().any(|v| out.contains(v)) {
                    for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                        if locals.get(&v) == Some(&dest) && !banned.contains(&v) {
                            out.insert(v);
                        }
                    }
                }
                continue;
            }
            // The closure value that a task gives back is a copy of the
            // handle (`task_binds`): the task can reach only what it
            // captures.
            //
            // With `places` (`Retry::clo_rets`), the destination can be a
            // local that is not a function value (`Option<fn()>`): its
            // variable must point only into places of the closure values of
            // the handle that the run uses.
            let strict = keys.get(&g).and_then(|&k| join_clo_result(p, k, false));
            let loose = keys
                .get(&g)
                .and_then(|&k| join_clo_result(p, k, true))
                .zip(places.filter(|_| strict.is_none()));
            if let Some((h, dest)) = strict.or_else(|| loose.map(|(x, _)| x)) {
                let main = keys.get(&g).and_then(|k| {
                    nodes.iter().copied().find(|m| {
                        keys.get(m).is_some_and(|mk| {
                            mk.phase == Phase::Main
                                && mk.at == TERM
                                && mk.body == k.body
                                && mk.block == k.block
                        })
                    })
                });
                let used_main = main
                    .and_then(|m| used.get(&m))
                    .map_or(&[][..], Vec::as_slice);
                let handles: Vec<&VarId> = used_main
                    .iter()
                    .filter(|v| out.contains(v) && locals.get(v) == Some(&h))
                    .collect();
                // The places of the handles, for a loose destination.
                let inside = |v: &VarId| match loose {
                    None => true,
                    Some((_, pl)) => pl.get(v).is_some_and(|vp| {
                        !vp.is_empty()
                            && vp.iter().all(|q| {
                                handles
                                    .iter()
                                    .any(|w| pl.get(w).is_some_and(|wp| wp.contains(q)))
                            })
                    }),
                };
                if !handles.is_empty() {
                    for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                        if locals.get(&v) == Some(&dest) && !banned.contains(&v) && inside(&v) {
                            out.insert(v);
                        }
                    }
                }
                continue;
            }
            // The handle of a task is a copy of the closure value of the
            // task (`task_binds`): a run of the handle (its `join`) runs the
            // task, with the captured references of the task.
            if let Some((task, dest)) = keys.get(&g).and_then(|&k| spawn_locals(p, k)) {
                let used_here = used.get(&g).map_or(&[][..], Vec::as_slice);
                if used_here
                    .iter()
                    .any(|v| out.contains(v) && locals.get(v) == Some(&task))
                {
                    for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                        if locals.get(&v) == Some(&dest) && !banned.contains(&v) {
                            out.insert(v);
                        }
                    }
                }
                continue;
            }
            let Some((sb, StmtKind::Assign(lhs, rv))) = keys.get(&g).and_then(|&k| stmt_at(p, k))
            else {
                continue;
            };
            let used_here = used.get(&g).map_or(&[][..], Vec::as_slice);
            let from_clo = |q: &Place| {
                used_here
                    .iter()
                    .any(|v| out.contains(v) && of_place(v, sb, q))
            };
            let made = match rv {
                Rvalue::Aggregate(AggKind::Closure(_), _) => lhs.proj.is_empty(),
                // A function item: a closure value with no captures, only
                // with `fn_items` (the caller checks that mirror).
                Rvalue::Use(Operand::Const(_)) => fn_items && lhs.proj.is_empty(),
                Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) => from_clo(q),
                Rvalue::Aggregate(
                    AggKind::Struct(_) | AggKind::Tuple | AggKind::Variant(..) | AggKind::Vec,
                    ops,
                ) if lhs.proj.is_empty() => {
                    // Each operand that holds references is a closure value:
                    // one is a copy of it, more are a `JoinClo`. With
                    // `placed`, a variable with no place holds no reference
                    // (`Retry::bare`).
                    let holds_refs = |v: &VarId| placed.is_none_or(|ps| ps.contains(v));
                    let mut held = 0usize;
                    let mut clos = 0usize;
                    for o in ops {
                        if let Operand::Copy(q) | Operand::Move(q) = o {
                            if used_here
                                .iter()
                                .any(|v| holds_refs(v) && of_place(v, sb, q))
                            {
                                held += 1;
                                clos += usize::from(from_clo(q));
                            }
                        }
                    }
                    // With `mixed` (`Retry::mixed`), an aggregate of closure
                    // values and references is a closure value too.
                    held > 0 && (clos == held || (mixed && clos > 0))
                }
                _ => false,
            };
            if !made {
                continue;
            }
            let target = own(p, sb, lhs.local);
            let part = if lhs.proj.is_empty() {
                None
            } else {
                match crate::analysis::transfer::move_path(p, sb, lhs) {
                    Ok(Some((key, path))) => Some((key, path)),
                    _ => continue,
                }
            };
            for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                let hit = match &part {
                    None => locals.get(&v) == Some(&target),
                    Some((key, path)) => part_of
                        .get(&v)
                        .is_some_and(|(pk, ps)| pk == key && ps == path),
                };
                if hit && !banned.contains(&v) {
                    out.insert(v);
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
}

/// The guard of the references that a callee frame holds ([`frame_binds`])
/// failed.
const FRAME_FAILS: &str = "a reference that a callee frame holds, which the mirror cannot bind";

/// [`one_body_with`] with the new encodings of track P: the references that
/// a callee frame holds ([`frame_binds`]), the new references of a call
/// through the referent of a reference parameter or through an `Rc` handle
/// ([`handle_temps`]), and the reference to a handle that a call moves. If
/// that mirror is out, the mirror with none of them is the result, so a body
/// keeps the mirror (or the reason) that it had before them. `retry` gives
/// the retries of [`mirrors`] ([`Retry`]).
fn one_body(
    p: &weft_ir::Program,
    cf: (&Component, &BTreeMap<NodeId, NodeKey>),
    gen: &BTreeSet<(VarId, NodeId)>,
    info: VarInfo<'_>,
    (body_id, top, retry): (BodyId, bool, Retry),
    nodes: &[usize],
    succs: &[Vec<usize>],
) -> Result<(EmbedBody, VarMap, RcBorrows), Out> {
    match one_body_with(p, cf, gen, info, (body_id, top, true, retry), nodes, succs) {
        Ok(x) => Ok(x),
        Err(_) => one_body_with(p, cf, gen, info, (body_id, top, false, retry), nodes, succs),
    }
}

/// The mirror of one island: `nodes` (global indices, the entry first) of
/// body `body`. `top` is true for the entry body of the component: its
/// entry binds only parameters.
#[allow(clippy::too_many_lines)]
fn one_body_with(
    p: &weft_ir::Program,
    (c, fact_keys): (&Component, &BTreeMap<NodeId, NodeKey>),
    gen: &BTreeSet<(VarId, NodeId)>,
    (all_groups, locals, mut_groups, full): VarInfo<'_>,
    (body_id, top, extra, retry): (BodyId, bool, bool, Retry),
    nodes: &[usize],
    succs: &[Vec<usize>],
) -> Result<(EmbedBody, VarMap, RcBorrows), Out> {
    let f = &c.facts;
    let e = &c.emitted;
    let body = p.bodies.get(body_id.index()).ok_or("no body")?;
    let local: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let keys: BTreeMap<usize, NodeKey> = fact_keys
        .iter()
        .filter(|(n, _)| local.contains_key(&n.index()))
        .map(|(n, k)| (n.index(), *k))
        .collect();
    // The variables that the facts touch in the island, with a group.
    let mut touched: BTreeSet<VarId> = BTreeSet::new();
    for &(v, n) in f.rebound_at.iter().chain(&f.uses).chain(gen) {
        if local.contains_key(&n.index()) {
            touched.insert(v);
        }
    }
    let used_here: BTreeSet<VarId> = f
        .uses
        .iter()
        .filter(|&&(_, n)| local.contains_key(&n.index()))
        .map(|&(v, _)| v)
        .collect();
    // The part of each version of a part with a variable of its own.
    let part_of: PartOf = e
        .parts
        .iter()
        .filter(|x| !x.steps.is_empty())
        .flat_map(|x| x.vars.iter().map(move |&v| (v, (x.key, x.steps.clone()))))
        .collect();
    let mut clo_vars = closure_values(
        p,
        f,
        &keys,
        (locals, &part_of),
        nodes,
        (
            retry.fn_items,
            retry.fn_refs,
            retry.clo_rets,
            retry.bare,
            retry.mixed,
        ),
    );
    if retry.bare {
        let more = bare_closures(p, f, &keys, (locals, nodes), &clo_vars);
        clo_vars.extend(more);
    }
    // The roots of the locals of the component.
    let local_roots: BTreeSet<usize> = e
        .roots
        .local_roots()
        .filter_map(|(_, r)| usize::try_from(f.place(r).root.0).ok())
        .collect();
    // The roots of the referents of the reference parameters: they exist
    // from the entry of the body.
    let mut entry_roots: BTreeSet<usize> = f
        .roots
        .iter()
        .enumerate()
        .filter(|(_, r)| {
            matches!(
                r.kind,
                weft_facts::RootKind::Param | weft_facts::RootKind::Arg
            )
        })
        .map(|(i, _)| i)
        .collect();
    // A new reference of a call that borrows a root of `entry_roots`.
    let mut arg_temps = false;
    // A mutable argument with more places that the call changes only in
    // part: new mutable references to the changed places (`Retry::narrow`).
    let mut narrowed = false;
    // The handles of the `rc` group roots: for each group root, each handle
    // place `h.*` of a local or of a reference parameter with the root of
    // its handle (B1rc).
    let mut rc_handles: RcHandles = BTreeMap::new();
    let fields = field_handles(c);
    for (hp, g) in e.roots.handle_groups() {
        let Some(parent) = f.place(hp).parent else {
            continue;
        };
        // A handle in a field of a root (`(*s).h`, `Retry::handles`): the
        // root is the handle, if it has no other handle place.
        if f.place(parent).parent.is_some() && !(retry.handles && fields.contains(&hp)) {
            continue;
        }
        let (Ok(h), Ok(r)) = (
            usize::try_from(f.place(parent).root.0),
            usize::try_from(f.place(g).root.0),
        ) else {
            continue;
        };
        // The group of the handle place: a group of `h` below its root. A
        // handle in a field has one label: the field is in the root group.
        let below_root = f.place(parent).parent.is_none();
        let hg = match mut_groups.get(&hp) {
            Some(Ok(g))
                if g.root == h
                    && !g.path.is_empty()
                    && !g.wild
                    && (below_root || g.path.len() == 1) =>
            {
                Some(EmbedGroup {
                    root: g.root,
                    path: g.path.clone(),
                    wild: false,
                })
            }
            _ => None,
        };
        rc_handles.entry(r).or_default().push((h, hg));
    }
    // An `rc` group root with no handle place: each handle local of its
    // type gets a group of its own below its root, as the handle place
    // `h.*` that no place of the facts goes through
    // (`Retry::handles`).
    if retry.handles && extra {
        let mut made: RcHandles = BTreeMap::new();
        for (hp, g) in e.roots.local_handles() {
            let (Ok(h), Ok(r)) = (
                usize::try_from(f.place(hp).root.0),
                usize::try_from(f.place(g).root.0),
            ) else {
                continue;
            };
            // A root with handle places: a handle local of its type with
            // no handle place gets a group of its own too, if a node moves
            // it (`Retry::moved_handles`).
            if let Some(hs) = rc_handles.get(&r) {
                let moves = || {
                    f.owner.iter().any(|&(q, w)| {
                        usize::try_from(f.place(q).root.0).is_ok_and(|x| x == h)
                            && f.moved_at.iter().any(|&(v, _)| v == w)
                    })
                };
                if !retry.moved_handles || hs.iter().any(|x| x.0 == h) || !moves() {
                    continue;
                }
            }
            made.entry(r).or_default().push((
                h,
                Some(EmbedGroup {
                    root: h,
                    path: vec![HANDLE_LABEL],
                    wild: false,
                }),
            ));
        }
        for (r, hs) in made {
            rc_handles.entry(r).or_default().extend(hs);
        }
        nest_handles(c, &mut rc_handles);
    }
    // The `rc` group roots: B1rc borrows from them only through a handle.
    let mut rc_roots: BTreeSet<usize> = e
        .roots
        .rc_groups()
        .filter_map(|g| usize::try_from(f.place(g).root.0).ok())
        .collect();
    // A group root with no handle in the body (`hidden_groups`) is as the
    // referent of a reference parameter: it exists from the entry. The
    // mirror must then hold (`arg_temps`).
    if retry.handles && extra {
        let hidden = hidden_groups(c);
        rc_roots.retain(|r| !hidden.contains(r));
        entry_roots.extend(hidden);
    }
    // The new references through a handle (an index of `temps`): the handle
    // and the group of its handle place.
    let mut temp_handles: BTreeMap<usize, (usize, EmbedGroup)> = BTreeMap::new();
    // The handle locals that a node moves (`moved_at` of the value of the
    // local, or `moved_part` below its root), for each fact node.
    let handle_locals: BTreeSet<usize> = rc_handles.values().flatten().map(|x| x.0).collect();
    let mut moved_handles: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let root_of = |q: PlaceId| usize::try_from(f.place(q).root.0).ok();
    if extra && !handle_locals.is_empty() {
        // The handle roots that each variable owns a place of: one pass over
        // the owners, so the moves cost no scan of the owners each.
        let mut owned_handles: BTreeMap<VarId, BTreeSet<usize>> = BTreeMap::new();
        for &(q, w) in &f.owner {
            if let Some(h) = root_of(q).filter(|h| handle_locals.contains(h)) {
                owned_handles.entry(w).or_default().insert(h);
            }
        }
        for &(v, n) in &f.moved_at {
            if let Some(hs) = owned_handles.get(&v) {
                moved_handles
                    .entry(n.index())
                    .or_default()
                    .extend(hs.iter().copied());
            }
        }
        for &(q, n) in &f.moved_part {
            if let Some(h) = root_of(q).filter(|h| handle_locals.contains(h)) {
                moved_handles.entry(n.index()).or_default().insert(h);
            }
        }
    }
    // A move of a handle at a call: the call gets a new mutable reference
    // to the handle (the root group `h`), so B1rc can take the object away
    // there (`fp_handle`). The mirror must then hold (`cell_temps`).
    let mut cell_temps = false;
    // The key of each variable.
    let key_of: BTreeMap<VarId, VarKey> = e
        .vars
        .keys()
        .filter_map(|key| e.vars.get(key).map(|id| (id, key.clone())))
        .collect();
    // The `W` variables: the test of a variant of a base place.
    let tests: BTreeMap<VarId, (BodyId, Place, u32)> = e
        .vars
        .keys()
        .filter_map(|key| match key {
            VarKey::W(b, base, v) => e.vars.get(key).map(|id| (id, (*b, base.clone(), *v))),
            _ => None,
        })
        .collect();
    // The `N` variables: the variant steps of the target of an assignment
    // whose value starts with a temporary.
    let named: BTreeMap<VarId, (BodyId, LocalId, Place, u32)> = e
        .vars
        .keys()
        .filter_map(|key| match key {
            VarKey::N(b, t, base, v) => e.vars.get(key).map(|id| (id, (*b, *t, base.clone(), *v))),
            _ => None,
        })
        .collect();
    let mut gs: BTreeMap<VarId, Groups> = BTreeMap::new();
    // The variables with a group that the mirror leaves out: no node of the
    // island reads them (`Retry::unread`).
    let mut left_out: BTreeSet<VarId> = BTreeSet::new();
    for v in touched {
        if clo_vars.contains(&v) {
            // B2+: the group of a closure value is not used. Its captured
            // references have the groups.
            if let Some(&(_, pl)) = f.points_into.iter().find(|&&(w, _)| w == v) {
                let root =
                    usize::try_from(f.place(pl).root.0).map_err(|_| "a root id out of range")?;
                gs.insert(
                    v,
                    (
                        vec![pl],
                        vec![EmbedGroup {
                            root,
                            path: Vec::new(),
                            wild: false,
                        }],
                    ),
                );
            }
            continue;
        }
        match all_groups.get(&v) {
            // A variable with a wildcard group and no use in the island: no
            // node reads it, so the mirror leaves it out, as a variable
            // with no group.
            Some(Ok((_, g))) if g.iter().any(|x| x.wild) && !used_here.contains(&v) => {
                left_out.insert(v);
            }
            Some(Ok((pl, g))) => {
                gs.insert(v, (pl.clone(), copy_groups(g)));
            }
            // A variable whose places are not group paths, with no use in
            // the island: no node reads it, so the mirror leaves it out (its
            // kills and its `gen` facts too).
            Some(Err(_)) if !used_here.contains(&v) => {
                left_out.insert(v);
            }
            Some(Err(why)) => return Err(why),
            None => {}
        }
    }
    // B1m: the versions of a local that one node uses together (a join of
    // the paths that give the local its values) are one variable of the
    // mirror, with the places of each version. The versions of a heap slot
    // that one node uses together are one variable too (`slot_of`).
    let slot_of: BTreeMap<VarId, usize> = e
        .slots
        .iter()
        .enumerate()
        .flat_map(|(i, s)| s.vars.iter().map(move |&v| (v, i)))
        .collect();
    let joined = joined_versions(f, &local, (locals, &slot_of), &clo_vars, &gs);
    for (v, r) in &joined {
        if let Some((pl, g)) = gs.remove(v) {
            if let Some(into) = gs.get_mut(r) {
                for (p, g) in pl.into_iter().zip(g) {
                    if !into.0.contains(&p) {
                        into.0.push(p);
                        into.1.push(g);
                    }
                }
            }
        }
    }
    if retry.widen {
        widen_copies(p, f, (&keys, locals), (&joined, &clo_vars), &mut gs);
    }
    let mut index: BTreeMap<VarId, usize> = gs.keys().enumerate().map(|(i, v)| (*v, i)).collect();
    for (v, r) in &joined {
        if let Some(&i) = index.get(r) {
            index.insert(*v, i);
        }
    }
    let nn = nodes.len();
    let at = |n: NodeId| local.get(&n.index()).copied();
    // The facts of a version are facts of its variable (once).
    let add = |to: &mut Vec<Vec<usize>>, v: VarId, n: NodeId| {
        if let (Some(&i), Some(k)) = (index.get(&v), at(n).and_then(|x| to.get_mut(x))) {
            if !k.contains(&i) {
                k.push(i);
            }
        }
    };
    let mut kill: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.rebound_at {
        add(&mut kill, v, n);
    }
    let mut uses: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.uses {
        add(&mut uses, v, n);
    }
    let mut gens: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in gen {
        add(&mut gens, v, n);
    }
    let mut muts: Vec<Vec<PlaceId>> = vec![Vec::new(); nn];
    for &(n, m) in &f.mutates_at {
        if let Some(x) = at(n).and_then(|x| muts.get_mut(x)) {
            x.push(m);
        }
    }
    let vars: Vec<VarId> = gs.keys().copied().collect();
    let group_of = |i: usize| vars.get(i).and_then(|v| gs.get(v)).map(|g| g.1.as_slice());
    let local_of = |i: usize| vars.get(i).and_then(|v| locals.get(v)).copied();
    // The local whose value holds a closure variable (`VarView::clo_local`).
    let clo_local = |i: usize| {
        local_of(i).or_else(|| {
            vars.get(i)
                .and_then(|v| part_of.get(v))
                .filter(|_| retry.kept_parts)
                .map(|(pk, _)| own(p, pk.0, pk.1))
        })
    };
    let is_clo = |i: usize| vars.get(i).is_some_and(|v| clo_vars.contains(v));
    // A place field of a struct behind a parameter: the caller gives its
    // value (`Holders::entry_slot`).
    let is_slot = |i: usize| {
        vars.get(i)
            .is_some_and(|v| e.slots.iter().any(|s| s.entry.contains(v)))
    };
    let mut per_local: BTreeMap<(BodyId, LocalId), usize> = BTreeMap::new();
    for i in 0..vars.len() {
        if let Some(l) = local_of(i) {
            *per_local.entry(l).or_default() += 1;
        }
    }
    // A version of a local with more than one (track P stage P1), or a
    // variable of joined versions (B1m).
    let join_tops: BTreeSet<VarId> = joined.values().copied().collect();
    let is_version = |i: usize| {
        local_of(i).is_some_and(|l| per_local.get(&l).is_some_and(|&k| k > 1))
            || vars.get(i).is_some_and(|v| join_tops.contains(v))
    };
    // `Retry::rebinds`: the reference variables that a node of another
    // island binds, with no binding at the entry of the body. The variable
    // "the copy of the frame that `f` runs" is not one: a kill of it in a
    // clause body is a node where its value is new (`handlers::new_at`),
    // not a value that the clause gives. The copy holds the value of the
    // time of the operation, and the facts of this body check it from its
    // kills in this body (`docs/plan/core-ir.md` 6).
    let split: BTreeSet<usize> = if retry.rebinds {
        let foreign: BTreeSet<VarId> = f
            .rebound_at
            .iter()
            .filter(|(_, n)| !local.contains_key(&n.index()))
            .map(|&(v, _)| v)
            .collect();
        (0..vars.len())
            .filter(|&i| {
                !is_clo(i)
                    && vars
                        .get(i)
                        .is_some_and(|v| foreign.contains(v) && !frame_runs_var(&f.var(*v).name))
                    && !kill.first().is_some_and(|k| k.contains(&i))
            })
            .collect()
    } else {
        BTreeSet::new()
    };
    // The root of each local of the component (B1+).
    let root_of = |key: (BodyId, LocalId)| -> Option<usize> {
        e.roots
            .local_roots()
            .find(|(k, _)| *k == key)
            .and_then(|(_, r)| usize::try_from(f.place(r).root.0).ok())
    };
    let lifetime = |n: usize, key: Option<NodeKey>| -> Option<EmbedInstr> {
        let key = key.filter(|key| n != 0 && key.phase == Phase::Main && key.at != TERM)?;
        let st = p
            .bodies
            .get(key.body.index())?
            .blocks
            .get(key.block.index())?
            .stmts
            .get(key.at as usize)?;
        match st.kind {
            StmtKind::Live(l) => root_of(own(p, key.body, l)).map(|x| EmbedInstr::Alloc { x }),
            StmtKind::Dead(l) => root_of(own(p, key.body, l)).map(|x| EmbedInstr::Free { x }),
            _ => None,
        }
    };
    let mut params = Vec::new();
    // The kills that bind nothing: the end of the value of a variable.
    let mut ends: Vec<(usize, usize)> = Vec::new();
    // The `scope` nodes that bind the scope capability: the node, the
    // root of the capability local and the scope body.
    let mut scope_starts: Vec<(usize, usize, BodyId)> = Vec::new();
    let mut out: Vec<EmbedNode> = Vec::with_capacity(nn);
    let mut rets = call_rets(
        p,
        &keys,
        nodes,
        succs,
        &kill,
        &|i| group_of(i).is_some(),
        &local_of,
    )?;
    // The result of a `join` is a result of a run of the handle only when
    // the handle is a closure value (`task_binds`) and the result is a
    // reference (`task_rets`). Else its kill stays an end.
    let join_of = |main: usize| {
        nodes
            .get(main)
            .and_then(|g| keys.get(g))
            .and_then(|&k| join_handle(p, k))
    };
    rets.retain(|_, &mut (main, dst)| {
        let Some(h) = join_of(main) else {
            return true;
        };
        !is_clo(dst)
            && uses
                .get(main)
                .is_some_and(|u| u.iter().any(|&i| is_clo(i) && local_of(i) == Some(h)))
    });
    // The `Main` nodes of the `join`s with a result (`task_rets`).
    let mut task_rets: Vec<usize> = Vec::new();
    // The new references of the calls that change a local in place: the
    // node of the call, the borrow and its group.
    let mut temps: Vec<(usize, EmbedInstr, EmbedGroup)> = Vec::new();
    // The starts of the locals at the nodes whose `Live` binds a variable:
    // the node and the `Alloc`.
    let mut live_allocs: Vec<(usize, EmbedInstr)> = Vec::new();
    // The uses at a node that ends a local: the node and the uses.
    let mut late_calls: Vec<(usize, EmbedInstr)> = Vec::new();
    // The borrows through a reference into an `Rc` object (`rc_via_ref`):
    // the node and the handle root.
    let mut via_handles: Vec<(usize, usize)> = Vec::new();
    // A change that B1 states with more invalidations than the checker
    // (`Coarse`): the first such reason. The mirror then must hold with the
    // larger change, else the body is out with this reason.
    let mut coarse: Option<&'static str> = None;
    // The new references of chains of children (they are in `temps` too).
    let mut chains = 0usize;
    // The nodes that borrow through an `Rc` handle, each with the root of
    // the handle (B1rc).
    let mut rc_borrows: Vec<(usize, usize)> = Vec::new();
    // The `Main` nodes of the calls with a result that no argument is above.
    let mut fresh: Vec<usize> = Vec::new();
    // The new nodes of a choice of copies (`More::Choice`).
    let mut choices: Vec<(usize, EmbedInstr)> = Vec::new();
    // The makers of closure values and references, each with the
    // references (`More::CloRefs`).
    let mut clo_refs: Vec<(usize, Vec<usize>)> = Vec::new();
    // A load with a new parameter at a node with other references (`load_binding`).
    let loose_load = Cell::new(false);
    // The nodes of `fresh` that copy a local that the mirror does not
    // follow (`untracked`): only a new parameter can stand for it.
    let mut untracked: Vec<usize> = Vec::new();
    // The `Ret` nodes of the new values of the copy of the frame that a
    // callee runs (`foreign_ref_binds`).
    let mut frame_rets: Vec<usize> = Vec::new();
    // The `Ret` nodes of values with no reference (`More::Empty`).
    let mut empties: Vec<usize> = Vec::new();
    // The nodes of `untracked` that load a value of the caller, each with
    // the source of the load.
    let mut loads: Vec<(usize, usize)> = Vec::new();
    // A copy of a whole local that binds a closure value from a used
    // variable that no version of the local is (`whole_clo_copy`).
    let loose_clo = Cell::new(false);
    // A source in a `ByMove` capture of a closure body (`part_srcs`): the
    // mirror must hold with it.
    let env_srcs = Cell::new(false);
    // A closure that holds the closure values that it captures
    // (`VarView::clo_join`).
    let clo_join = Cell::new(false);
    // The handle locals that exist before each node (`Retry::handles`): a
    // borrow through a handle needs the handle in scope (B1rc, `rc_step`).
    let pre_live: Vec<BTreeSet<usize>> = if retry.handles {
        let starts: Vec<Option<EmbedInstr>> = nodes
            .iter()
            .enumerate()
            .map(|(n, g)| lifetime(n, keys.get(g).copied()))
            .collect();
        let lsuccs: Vec<Vec<usize>> = nodes
            .iter()
            .map(|g| {
                succs
                    .get(*g)
                    .into_iter()
                    .flatten()
                    .filter_map(|s| local.get(s).copied())
                    .collect()
            })
            .collect();
        must_live(&starts, &lsuccs, &handle_locals)
    } else {
        Vec::new()
    };
    // The handle `h` is in scope at node `n`, or no retry asks for it.
    let in_scope =
        |n: usize, h: usize| !retry.handles || pre_live.get(n).is_some_and(|l| l.contains(&h));
    for (n, &global) in nodes.iter().enumerate() {
        let mut extra_uses: Vec<usize> = Vec::new();
        // The variable of `VarView::moved` that the binding reads.
        let moved_use: Cell<Option<usize>> = Cell::new(None);
        // A use of two versions of one local: a join of the paths that give
        // the local its values. B1 has one variable for each use.
        let mut seen_locals = BTreeSet::new();
        for &i in uses.get(n).map_or(&[][..], Vec::as_slice) {
            if let Some(l) = local_of(i) {
                if !seen_locals.insert(l) {
                    return Err("a use of two versions of a local (a join)");
                }
            }
        }
        let key = keys.get(&global).copied();
        let k = kill.get(n).cloned().unwrap_or_default();
        let bound = if let Some(&(main, dst)) = rets.get(&n) {
            Some((dst, EmbedInstr::Ret { dst, call: main }, More::No))
        } else if n == 0 {
            // The entry binds the reference parameters at the start (to the
            // places of the caller). The entry of a closure body or a clause
            // body has no statement: it binds the parameters and the
            // captures (or the continuation).
            if top {
                for &v in &k {
                    let param =
                        |(b, l): (BodyId, LocalId)| b == body_id && body.params.contains(&l);
                    // In the retry `Retry::parts`, a version of a part of a
                    // parameter (`f.cur` of a parameter `f`) is a parameter
                    // too: the caller gives the value of the part.
                    let part = || {
                        retry.parts
                            && vars
                                .get(v)
                                .and_then(|x| part_of.get(x))
                                .is_some_and(|(pk, _)| param(*pk))
                    };
                    if !local_of(v).is_some_and(param) && !part() && !is_slot(v) {
                        return Err(ENTRY_KILL);
                    }
                }
            } else if key.is_some() {
                return Err("an entry with a statement");
            }
            params.extend(k.iter().copied());
            None
        } else {
            let used_of = |l: (BodyId, LocalId)| -> Vec<usize> {
                uses.get(n)
                    .map_or(&[][..], Vec::as_slice)
                    .iter()
                    .copied()
                    .filter(|&i| local_of(i) == Some(l))
                    .collect()
            };
            let placed_group = |i: usize| {
                vars.get(i).and_then(|v| gs.get(v)).map(|(pl, g)| {
                    pl.iter()
                        .zip(g)
                        .map(|(p, g)| {
                            let fl = full.get(p).cloned().unwrap_or_else(|| g.path.clone());
                            (*p, g.root, g.path.clone(), g.wild, fl)
                        })
                        .collect()
                })
            };
            let tests_here = |b: BodyId, q: &Place| -> Vec<Tested> {
                k.iter()
                    .filter_map(|&i| match vars.get(i).and_then(|v| tests.get(v)) {
                        Some((tb, base, var)) if *tb == b && base == q => Some((i, *var)),
                        _ => None,
                    })
                    .collect()
            };
            let named_here = |b: BodyId, t: LocalId| -> Vec<(usize, Place, u32)> {
                k.iter()
                    .filter_map(|&i| match vars.get(i).and_then(|v| named.get(v)) {
                        Some((nb, nt, base, var)) if *nb == b && *nt == t => {
                            Some((i, base.clone(), *var))
                        }
                        _ => None,
                    })
                    .collect()
            };
            let holds = |l: (BodyId, LocalId)| -> bool {
                (0..vars.len()).any(|i| {
                    local_of(i) == Some(l)
                        || vars
                            .get(i)
                            .and_then(|v| key_of.get(v))
                            .is_some_and(|k| match k {
                                VarKey::S(b, x) | VarKey::C(b, x) => own(p, *b, *x) == l,
                                VarKey::H(b, pl) | VarKey::U(b, pl) => own(p, *b, pl.local) == l,
                                _ => false,
                            })
                        || vars
                            .get(i)
                            .and_then(|v| part_of.get(v))
                            .is_some_and(|(pk, _)| own(p, pk.0, pk.1) == l)
                })
            };
            let part_srcs = |b: BodyId, q: &Place| -> Vec<usize> {
                // A place in a `ByMove` capture of a closure body
                // (`env.k.rest`, no dereference): the closure owns the
                // value, and its variable is `E(c, k)`. The used versions of
                // it are the source, as for a local with no part of its own.
                if !q.proj.iter().any(|x| matches!(x, Proj::Deref(_))) {
                    if let Some((cid, k, CaptureMode::ByMove)) = super::alpha::env_capture(p, b, q)
                    {
                        let srcs = uses
                            .get(n)
                            .map_or(&[][..], Vec::as_slice)
                            .iter()
                            .copied()
                            .filter(|&i| {
                                vars.get(i).and_then(|v| key_of.get(v)).is_some_and(|x| {
                                    matches!(x, VarKey::E(eb, ek) if *ek == k
                                        && p.closure_of(*eb).is_some_and(|(c, _)| c == cid))
                                })
                            })
                            .collect::<Vec<usize>>();
                        if !srcs.is_empty() {
                            env_srcs.set(true);
                        }
                        return srcs;
                    }
                }
                let l = own(p, b, q.local);
                let Some((key, path)) = value_path(p, b, q) else {
                    return Vec::new();
                };
                // The deepest part above `q` with a variable of its own.
                let mut above: Option<&[crate::analysis::PathStep]> = None;
                for (pk, ps) in part_of.values() {
                    if *pk != key {
                        continue;
                    }
                    if path.starts_with(ps) {
                        if above.is_none_or(|d| ps.len() > d.len()) {
                            above = Some(ps);
                        }
                    } else if ps.starts_with(&path) {
                        // A part below `q` with a variable of its own: the
                        // value of `q` holds more than one variable.
                        return Vec::new();
                    }
                }
                match above {
                    Some(ps) => uses
                        .get(n)
                        .map_or(&[][..], Vec::as_slice)
                        .iter()
                        .copied()
                        .filter(|&i| {
                            vars.get(i)
                                .and_then(|v| part_of.get(v))
                                .is_some_and(|(pk, x)| *pk == key && x.as_slice() == ps)
                        })
                        .collect(),
                    None => used_of(l),
                }
            };
            let part_dsts = |b: BodyId, q: &Place| -> Vec<usize> {
                let Ok(Some((key, path))) = crate::analysis::transfer::move_path(p, b, q) else {
                    // A store to a place field of a struct behind a parameter
                    // (`p.r = &p.b[0]`): the node gives a new value to the one
                    // slot that it kills (`Holders::entry_var`).
                    return k.iter().copied().filter(|&i| is_slot(i)).collect();
                };
                // A write of a whole local with no variable of its own
                // binds a version of a part of it: the value of the local
                // holds the references of that part (`statement_binding`).
                k.iter()
                    .copied()
                    .filter(|&i| {
                        vars.get(i)
                            .and_then(|v| part_of.get(v))
                            .is_some_and(|(pk, ps)| *pk == key && (path.is_empty() || *ps == path))
                    })
                    .collect()
            };
            // `Retry::moved_parts`: the one variable of the local that the
            // facts move at the node.
            let moved_of = |l: (BodyId, LocalId)| -> Option<usize> {
                if !retry.moved_parts || per_local.get(&l) != Some(&1) {
                    return None;
                }
                let i = (0..vars.len()).find(|&i| local_of(i) == Some(l))?;
                let v = vars.get(i)?;
                f.moved_at
                    .iter()
                    .any(|&(w, m)| w == *v && m.index() == global)
                    .then_some(i)
            };
            let view = VarView {
                used: &used_of,
                group: &placed_group,
                local: &local_of,
                clo_local: &clo_local,
                clo: &is_clo,
                all_used: uses.get(n).map_or(&[][..], Vec::as_slice),
                tests: &tests_here,
                named: &named_here,
                holds: &holds,
                part_srcs: &part_srcs,
                part_dsts: &part_dsts,
                loose_clo: &loose_clo,
                clo_join: &clo_join,
                loose_load: &loose_load,
                fn_items: retry.fn_items,
                fn_refs: retry.fn_refs,
                clo_aggs: retry.clo_aggs,
                bare: retry.bare,
                mixed: retry.mixed,
                empties: retry.empties,
                clo_refs: retry.clo_refs,
                moved: &moved_of,
                moved_use: &moved_use,
                moves: retry.moves,
                joins: retry.joins,
                widen: retry.widen,
                owners: retry.owners,
                kept: retry.kept,
                handles: retry.handles,
                split: &|i| split.contains(&i),
                kept_stores: retry.kept_stores,
            };
            let cands: Vec<usize> = k
                .iter()
                .copied()
                .filter(|&d| local_of(d).is_some())
                .collect();
            match key.filter(|_| !k.is_empty()) {
                Some(key) if key.phase == Phase::Main && key.at != TERM => match stmt_at(p, key) {
                    Some((sb, st)) => match statement_binding(p, c, (sb, st), &cands, &view) {
                        // `Retry::unread`: the new value of the local is a
                        // version that no node of the island reads, so the
                        // node binds nothing. Each kill of the node is the
                        // end of a version (`ends_unread`).
                        Err(why)
                            if why == NO_VERSION
                                && retry.unread
                                && unread_version(p, f, (&left_out, locals), (sb, st), global) =>
                        {
                            None
                        }
                        // `Retry::unread`: a write of a part whose versions
                        // at the node have no use in the facts. The node
                        // binds nothing, and each kill of the node is the
                        // end of a version (`ends_unread`).
                        Err(why)
                            if why == NO_VERSION
                                && retry.unread
                                && part_write(st)
                                && cands.iter().all(|&d| {
                                    vars.get(d)
                                        .is_some_and(|v| !f.uses.iter().any(|&(w, _)| w == *v))
                                }) =>
                        {
                            None
                        }
                        other => other?,
                    },
                    None => None,
                },
                Some(key) if key.phase == Phase::Main => {
                    if let Some((it, dest)) = next_binding(p, key) {
                        // The element of an iterator: a copy of it.
                        let dsts: Vec<usize> = cands
                            .iter()
                            .copied()
                            .filter(|&d| local_of(d) == Some(dest))
                            .collect();
                        from_source(&c.facts, &used_of(it), &[], &dsts, &view)
                    } else {
                        match scope_binding(p, c, key, &cands, &view)? {
                            Some(((dst, b), sb)) => {
                                if let EmbedInstr::Borrow { x, .. } = b {
                                    scope_starts.push((n, x, sb));
                                }
                                Some((dst, b, More::No))
                            }
                            None => None,
                        }
                    }
                }
                _ => None,
            }
        };
        if let Some(u) = moved_use.take() {
            extra_uses.push(u);
        }
        // A chain of children (`&(*s)[i].f[j]`): each label before the
        // last one is a `Child` into a new reference, at a new node before
        // the node (`insert_before`). The node is a `Child` of the last new
        // reference. Nothing runs between these nodes, so the new
        // references are valid at the node.
        let bound = match bound {
            Some((dst, EmbedInstr::Child { src, label, .. }, More::Chain(via))) => {
                let mut g = match group_of(src) {
                    Some([g]) => EmbedGroup {
                        root: g.root,
                        path: g.path.clone(),
                        wild: g.wild,
                    },
                    _ => return Err(NO_VERSION),
                };
                let mut from = src;
                for l in via {
                    let t = vars.len() + temps.len();
                    if !g.wild {
                        g.path.push(l);
                    }
                    let instr = EmbedInstr::Child {
                        dst: t,
                        src: from,
                        label: l,
                    };
                    let tg = EmbedGroup {
                        root: g.root,
                        path: g.path.clone(),
                        wild: g.wild,
                    };
                    temps.push((n, instr, tg));
                    chains += 1;
                    from = t;
                }
                extra_uses.push(from);
                Some((
                    dst,
                    EmbedInstr::Child {
                        dst,
                        src: from,
                        label,
                    },
                ))
            }
            // A copy of a whole local that the mirror does not follow: the
            // node gets its source as a result with no argument above it
            // (`fresh_results`).
            Some((dst, _, More::Untracked)) => {
                fresh.push(n);
                untracked.push(n);
                Some((dst, EmbedInstr::Ret { dst, call: n }))
            }
            // A value with no reference: as `Untracked`, and
            // `fresh_results` can borrow the groups of the destination.
            Some((dst, _, More::Empty)) => {
                fresh.push(n);
                untracked.push(n);
                empties.push(n);
                Some((dst, EmbedInstr::Ret { dst, call: n }))
            }
            Some((dst, instr, More::Rc(h))) => {
                rc_borrows.push((n, h));
                Some((dst, instr))
            }
            Some((dst, instr, More::RcVia(h))) => {
                rc_borrows.push((n, h));
                via_handles.push((n, h));
                Some((dst, instr))
            }
            // A load of a value of the caller: a new parameter is the held
            // reference (`fresh_results`).
            Some((dst, _, More::Load(src))) => {
                fresh.push(n);
                untracked.push(n);
                loads.push((n, src));
                Some((dst, EmbedInstr::Ret { dst, call: n }))
            }
            // A choice of copies: a new node next to the node copies each
            // other operand (`branch_borrows`, before `fresh_results`).
            Some((dst, instr, More::Choice(srcs))) => {
                for src in srcs {
                    choices.push((n, EmbedInstr::Copy { dst, src }));
                }
                Some((dst, instr))
            }
            // A maker of closure values and references: a new closure value
            // captures the references (`clo_ref_temps`).
            Some((dst, instr, More::CloRefs(refs))) => {
                clo_refs.push((n, refs));
                Some((dst, instr))
            }
            b => b.map(|(dst, instr, _)| (dst, instr)),
        };
        // Each other kill is the end of an old version.
        let dst = bound.as_ref().map(|b| b.0);
        if n != 0 {
            for &v in &k {
                if Some(v) != dst && !is_version(v) {
                    ends.push((n, v));
                }
            }
        }
        let instr = if let Some((_, instr)) = bound {
            // The start `Live(t)` of a temporary that binds an `N`
            // variable (`statement_binding`): the node is the borrow, and a
            // new node right before it starts the local (`live_allocs`).
            if let Some(a) = lifetime(n, key).filter(|a| matches!(a, EmbedInstr::Alloc { .. })) {
                live_allocs.push((n, a));
            }
            instr
        } else if let Some(i) = lifetime(n, key) {
            // B1+: `Live(l)` is an `Alloc` of the root of `l`, and `Dead(l)`
            // on a normal path is a `Free` (`frees_at`). A kill there (the
            // parts of the old value of the local) is an end.
            // The use of a clause that runs before the local ends (hole hunt
            // round 47): a new node right before the end has the use.
            let used = uses.get(n).map_or(&[][..], Vec::as_slice);
            if !used.is_empty() {
                if matches!(i, EmbedInstr::Alloc { .. }) || used.iter().any(|&v| is_clo(v)) {
                    return Err("a start or an end of a local with a use");
                }
                let args = used.iter().map(|&v| (v, false)).collect();
                late_calls.push((n, EmbedInstr::Call { args }));
            }
            i
        } else {
            // A call in B1: the used references, and the changed ones. B2+:
            // the used closure values are the closure of an invoke or the
            // closure arguments of a call.
            let (clos_used, used): (Vec<usize>, Vec<usize>) = uses
                .get(n)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .partition(|&i| is_clo(i));
            // The `Ret` node of a call whose callee runs a closure body that
            // gives a captured closure value `c` a new value (`x = y` in
            // the body): the facts use the old value of `c` and rebind `c`
            // there. No code runs at the `Ret` node, so its instruction
            // does not read `c`: the node ends `c` (the use stays in the
            // facts of the node). A node of the body that reads `c` after
            // it is an `Unbound` error: the mirror does not know the new
            // value.
            //
            // The same for a reference that the closure body gives a new
            // value (`s = &z[0]` in the body of `twice(|| ..)`): the facts
            // use the old value of `s` at the `Ret` node and rebind `s`
            // there, but no code runs there. The node ends `s`, and if a
            // later node reads `s`, the `Ret` node binds it
            // (`frame_binds`).
            let at_ret = key.is_some_and(|k| k.phase == Phase::Ret);
            let (clos_used, used): (Vec<usize>, Vec<usize>) = if at_ret {
                (
                    clos_used.into_iter().filter(|c| !k.contains(c)).collect(),
                    used.into_iter().filter(|v| !k.contains(v)).collect(),
                )
            } else {
                (clos_used, used)
            };
            let ms = muts.get(n).map_or(&[][..], Vec::as_slice);
            let gen_here = gens.get(n).map_or(&[][..], Vec::as_slice);
            let mut args = Vec::new();
            let mut narrow_args = Vec::new();
            for &i in &used {
                let v = vars.get(i).ok_or("a variable out of range")?;
                let places = gs.get(v).map(|g| &g.0).ok_or("no group")?;
                let changed = places.iter().filter(|p| ms.contains(p)).count();
                // B1m: a mutable argument changes each of its places. With
                // a change of only some of them, the checker must invalidate
                // each variable below the others too.
                if changed > 0 && changed < places.len() {
                    let ga = group_of(i).unwrap_or(&[]);
                    // A reference `w` with the groups of the argument and
                    // with `writes_via` at the node, that the node does not
                    // use (the source of a receiver temporary, such as the
                    // result of a callback): each change at the node is at
                    // or below the place of `w` in the run. So the call
                    // changes through `w`, and `w` is an argument of the
                    // call too (the mirror uses more than the facts). B1m
                    // then keeps `w` (rule 4 for the own argument), as the
                    // checker does.
                    let own = (!ga.is_empty())
                        .then(|| {
                            f.writes_via.iter().find_map(|&(wn, wv)| {
                                let w = *index.get(&wv)?;
                                (wn.index() == global
                                    && w != i
                                    && !used.contains(&w)
                                    && group_of(w).is_some_and(|gw| same_groups(gw, ga)))
                                .then_some(w)
                            })
                        })
                        .flatten();
                    if let Some(w) = own {
                        let missed = (0..vars.len()).any(|v| {
                            v != w
                                && !gen_here.contains(&v)
                                && group_of(v).is_some_and(|gv| {
                                    ga.iter().any(|m| gv.iter().any(|p| group_below(m, p)))
                                })
                        });
                        if missed {
                            coarse.get_or_insert(COARSE_MORE_PLACES);
                        }
                        args.push((i, false));
                        args.push((w, true));
                        extra_uses.push(w);
                        continue;
                    }
                    let missed = (0..vars.len()).any(|w| {
                        w != i
                            && !gen_here.contains(&w)
                            && group_of(w).is_some_and(|gw| {
                                ga.iter().any(|m| gw.iter().any(|p| group_below(m, p)))
                            })
                    });
                    // With `narrow`, the argument is not mutable, and a new
                    // mutable reference to each changed place of it is an
                    // argument (`temp_borrow`).
                    if missed && retry.narrow {
                        let changed_places: Vec<PlaceId> =
                            places.iter().copied().filter(|q| ms.contains(q)).collect();
                        narrowed = true;
                        args.push((i, false));
                        for m in changed_places {
                            let t = vars.len() + temps.len();
                            let (instr, g) = temp_borrow(t, m, mut_groups, &local_roots)
                                .or_else(|_| temp_borrow(t, m, mut_groups, &entry_roots))
                                .map_err(|_| COARSE_MORE_PLACES)?;
                            let below = (0..vars.len()).any(|w| {
                                !gen_here.contains(&w)
                                    && group_of(w)
                                        .is_some_and(|gw| gw.iter().any(|q| group_below(&g, q)))
                            });
                            if below || n == 0 {
                                return Err(COARSE_MORE_PLACES);
                            }
                            temps.push((n, instr, g));
                            narrow_args.push((t, true));
                            extra_uses.push(t);
                        }
                        continue;
                    }
                    if missed {
                        coarse.get_or_insert(COARSE_MORE_PLACES);
                    }
                }
                args.push((i, changed > 0));
            }
            args.extend(narrow_args);
            // A change through a reference at an inline part (a field)
            // whose group is above the group of a reference into another
            // part: B1 changes the whole allocation, so it kills more than
            // the checker, which compares the places. A wildcard group
            // (an unknown place at or below its base) kills each group that
            // it overlaps. Where the checker does not invalidate such a
            // reference here, the mirror states the larger change
            // (`coarse_gens`).
            for &(a, is_mut) in &args {
                let Some((pas, gas)) = vars.get(a).and_then(|v| gs.get(v)) else {
                    continue;
                };
                if is_mut
                    && pas.iter().zip(gas).any(|(pa, ga)| {
                        // The argument itself keeps its group (rule 4: a
                        // change through a reference leaves it valid).
                        vars.iter().enumerate().any(|(w, v)| {
                            w != a
                                && !gen_here.contains(&w)
                                && gs.get(v).is_some_and(|(pws, gws)| {
                                    pws.iter().zip(gws).any(|(pw, gw)| {
                                        group_below(ga, gw) && !strictly_above(f, *pa, *pw)
                                    })
                                })
                        })
                    })
                {
                    coarse.get_or_insert(COARSE_PART_ABOVE);
                }
            }
            // A change of a place that no used reference names, above the
            // place of a reference: B1 cannot state it, or it changes the
            // nearest used reference above the place (`widen_mut`).
            for &m in ms {
                let named = args.iter().any(|&(i, _)| {
                    vars.get(i)
                        .and_then(|v| gs.get(v))
                        .is_some_and(|g| g.0.contains(&m))
                });
                if !named
                    && gs
                        .values()
                        .any(|g| g.0.iter().any(|&q| strictly_above(f, m, q)))
                {
                    // A reference with one place can stand for `m`, and a
                    // reference such that each change at the node is at or
                    // below its place (`writes_via` of a version of it):
                    // `m` is then below the place that it has in the run.
                    let place_of = |i: usize| -> Option<Option<PlaceId>> {
                        let via = f
                            .writes_via
                            .iter()
                            .any(|&(wn, wv)| wn.index() == global && index.get(&wv) == Some(&i));
                        if via {
                            return Some(None);
                        }
                        match vars.get(i).and_then(|v| gs.get(v)) {
                            Some((pl, _)) if pl.len() == 1 => pl.first().copied().map(Some),
                            _ => None,
                        }
                    };
                    let widened = widen_mut(
                        f,
                        m,
                        &mut args,
                        &place_of,
                        &|i| group_of(i),
                        gen_here,
                        vars.len(),
                    )?;
                    if !widened {
                        // No used reference is above `m`: the call changes
                        // a local in place. That is a call with a new
                        // mutable reference to `m` (`temp_borrow`).
                        let t = vars.len() + temps.len();
                        // The new references: a borrow of a local, of the
                        // referent of a reference parameter, or of the
                        // object of each handle of an `rc` group root.
                        let made: Vec<NewRef> = match temp_borrow(t, m, mut_groups, &local_roots) {
                            Ok((instr, g)) => vec![(instr, g, None)],
                            Err(why) if !extra => return Err(why),
                            Err(why) => {
                                // A referent of a reference parameter
                                // (`Param`, `Arg`) exists from the entry:
                                // the new reference is a borrow of it. The
                                // mirror must then hold (`arg_temps`).
                                if let Ok((instr, g)) = temp_borrow(t, m, mut_groups, &entry_roots)
                                {
                                    arg_temps = true;
                                    vec![(instr, g, None)]
                                } else {
                                    // A handle that the call moves gets a
                                    // reference to itself instead (below).
                                    let moved = moved_handles.get(&global);
                                    let made = handle_temps(t, m, mut_groups, &rc_handles, &|h| {
                                        in_scope(n, h)
                                            && !(retry.handles
                                                && moved.is_some_and(|x| x.contains(&h)))
                                    });
                                    // A handle of the object that the
                                    // call moves (`Retry::handles`): the
                                    // new reference is a mutable reference
                                    // to the handle itself, so B1rc takes
                                    // the object away at the call
                                    // (`fp_handle`). The mirror must then
                                    // hold (`cell_temps`).
                                    let cells = moved_cells(t, m, mut_groups, &rc_handles, &|h| {
                                        in_scope(n, h)
                                            && retry.handles
                                            && moved.is_some_and(|x| x.contains(&h))
                                    });
                                    if made.is_empty() && cells.is_empty() {
                                        // No handle of the group exists at
                                        // the node (`let a = new()`): the
                                        // body reaches an object of the
                                        // group only through its reference
                                        // variables. If the node makes each
                                        // of them invalid, the change is a
                                        // change of no place of the mirror.
                                        let hidden = retry.handles
                                            && mut_groups
                                                .get(&m)
                                                .and_then(|g| g.as_ref().ok())
                                                .is_some_and(|g| {
                                                    rc_handles.contains_key(&g.root)
                                                        && all_gone(vars.len(), gen_here, |w| {
                                                            group_of(w).is_some_and(|gw| {
                                                                gw.iter().any(|q| q.root == g.root)
                                                            })
                                                        })
                                                });
                                        if hidden {
                                            continue;
                                        }
                                        return Err(why);
                                    }
                                    cell_temps |= !cells.is_empty();
                                    made.into_iter()
                                        .map(|(instr, g, h, hg)| (instr, g, Some((h, hg))))
                                        .chain(cells.into_iter().map(|(instr, g)| (instr, g, None)))
                                        .collect()
                                }
                            }
                        };
                        for (instr, g, through) in made {
                            let t = vars.len() + temps.len();
                            let instr = match instr {
                                EmbedInstr::BorrowPath { x, path, .. } => {
                                    EmbedInstr::BorrowPath { dst: t, x, path }
                                }
                                EmbedInstr::Borrow { x, .. } => EmbedInstr::Borrow { dst: t, x },
                                other => other,
                            };
                            // A variable whose places in the facts are not
                            // at or below `m` (a destination of a copy with
                            // the places of its source, `Retry::widen`):
                            // the facts do not invalidate it here, and the
                            // mirror does. That is only stricter, so the
                            // check of the mirror decides.
                            let under_m = |w: usize| {
                                vars.get(w).is_none_or(|&v| {
                                    f.points_into.iter().any(|&(pv, q)| {
                                        pv == v && (q == m || strictly_above(f, m, q))
                                    })
                                })
                            };
                            let below = (0..vars.len()).any(|w| {
                                !gen_here.contains(&w)
                                    && under_m(w)
                                    && group_of(w)
                                        .is_some_and(|gw| gw.iter().any(|q| group_below(&g, q)))
                            });
                            let above = args.iter().any(|&(i, is_mut)| {
                                is_mut
                                    && group_of(i)
                                        .is_some_and(|ga| ga.iter().any(|q| group_below(q, &g)))
                            });
                            if below || above || n == 0 {
                                return Err("a change of a place with no reference to it");
                            }
                            if let Some(x) = through {
                                temp_handles.insert(temps.len(), x);
                            }
                            temps.push((n, instr, g));
                            args.push((t, true));
                            extra_uses.push(t);
                        }
                    }
                }
            }
            // A move of a handle that a reference of the body depends on
            // (a group of the handle below its root): a new mutable
            // reference to the handle is an argument of the call. Each
            // reference that it invalidates must be in `gen` here.
            for &h in moved_handles.get(&global).into_iter().flatten() {
                let g = EmbedGroup {
                    root: h,
                    path: Vec::new(),
                    wild: false,
                };
                let below =
                    |w: usize| group_of(w).is_some_and(|gw| gw.iter().any(|q| group_below(&g, q)));
                let depends = (0..vars.len()).any(below);
                let missed = (0..vars.len()).any(|w| below(w) && !gen_here.contains(&w));
                let taken = args
                    .iter()
                    .any(|&(i, _)| group_of(i).is_some_and(|ga| ga.iter().any(|q| q.root == h)));
                if !extra || !depends || missed || taken || n == 0 {
                    continue;
                }
                let t = vars.len() + temps.len();
                temps.push((n, EmbedInstr::Borrow { dst: t, x: h }, g));
                args.push((t, true));
                extra_uses.push(t);
                cell_temps = true;
            }
            // Two new references at one node, one above the other: the call
            // would invalidate one of its own arguments.
            let mine: Vec<&EmbedGroup> = temps.iter().filter(|x| x.0 == n).map(|x| &x.2).collect();
            if mine.iter().any(|a| mine.iter().any(|b| group_below(a, b))) {
                return Err("a change of a place with no reference to it");
            }
            let result = rets
                .values()
                .find(|&&(main, _)| main == n)
                .map(|&(_, dst)| dst);
            // A copy of a part of a value that holds a closure value, where
            // the part holds no reference (`n = copy t.1`), or the length,
            // the variant or the closure test of such a value, or the bounds
            // check of an index (`a[1]` of an array of closures): the
            // statement reads the value but runs nothing and touches no
            // reference.
            let reads_only = args.is_empty()
                && ms.is_empty()
                && result.is_none()
                && key
                    .and_then(|k| stmt_at(p, k))
                    .is_some_and(|(_, st)| match st {
                        StmtKind::Assign(_, Rvalue::Use(Operand::Copy(q) | Operand::Move(q))) => {
                            !q.proj.iter().any(|x| matches!(x, Proj::Deref(_)))
                        }
                        StmtKind::Assign(
                            _,
                            Rvalue::Len(_) | Rvalue::Discriminant(_) | Rvalue::ClosureIs(..),
                        )
                        | StmtKind::Bounds(..) => true,
                        _ => false,
                    });
            if reads_only {
                EmbedInstr::Nop
            } else if !clos_used.is_empty() {
                // B2 has no result of a run that the mirror can state
                // (`EmbedInstr::Invoke` and `EmbedInstr::CallClo` bind
                // nothing). The `Ret` node gets the result as a new
                // reference (`fresh_results`).
                // The `join` of a task with a result: a run of the handle
                // with a result (`task_rets`), not a new result.
                let joined = result.and(key).and_then(|k| join_handle(p, k));
                if joined.is_some() {
                    task_rets.push(n);
                } else if result.is_some() {
                    fresh.push(n);
                }
                let callee = key.and_then(|k| callee_local(p, k)).or(joined);
                let invoked: Vec<usize> = clos_used
                    .iter()
                    .copied()
                    .filter(|&i| callee.is_some() && local_of(i) == callee)
                    .collect();
                // A run of a closure value that uses other closure values
                // (a closure value that its `Kept` captures read, or a closure
                // argument) is a call that gets all of them: the run can run
                // each one (`CallClo`).
                match invoked.as_slice() {
                    [clo] if clos_used.len() == 1 => EmbedInstr::Invoke { clo: *clo, args },
                    [] | [_] => EmbedInstr::CallClo {
                        args,
                        clos: clos_used,
                    },
                    _ => return Err("an invoke with a closure value as an argument"),
                }
            } else if let Some(dst) = result {
                if let Some(instr) = call_ret_instr(&args, dst, &|i| group_of(i))? {
                    instr
                } else {
                    // No argument is above the result: the `Ret` node
                    // gets the result as a new reference (`fresh_results`).
                    fresh.push(n);
                    if args.is_empty() {
                        EmbedInstr::Nop
                    } else {
                        EmbedInstr::Call { args }
                    }
                }
            } else if args.is_empty() {
                EmbedInstr::Nop
            } else {
                EmbedInstr::Call { args }
            }
        };
        let succ = succs
            .get(global)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(|m| local.get(m).copied())
            .collect();
        out.push(EmbedNode {
            instr,
            succs: succ,
            kill: k,
            uses: uses
                .get(n)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .chain(extra_uses)
                .collect(),
            gen: gens.get(n).cloned().unwrap_or_default(),
        });
    }
    // The `Copy` node of a `multi` resume binds each variable whose places
    // are all in the copied frames: in the copy, it points to the same
    // place of the copy of its local (`copy_frames`). With one group that
    // is not a wildcard, that is a borrow of the group (`fresh_results`);
    // the copied local starts again before the node (`reentry_starts`).
    // The mirror binds the one such variable that a node reads after the
    // node; each other kill there stays an end.
    let copy_nodes: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter(|(_, g)| keys.get(g).is_some_and(|k| k.phase == Phase::Copy))
        .map(|(n, _)| n)
        .collect();
    // The `Exit` node of a `handle` or a `scope` gives `dest` the value of
    // `_0` of the body: the one reference that its instruction reads. The
    // `PostValue` node of a `handle` and the `AbortValue` node of an abort
    // give `dest` the value of a clause, which the facts of the clause
    // check: a new result, as at a `Copy` node (`fresh_results`).
    // An assignment through a dereference (`(*w.x).cur = t`, a store into
    // a `Box` or a referent) binds no variable of a part, so its node is a
    // `Call` of the stored reference. If a later node reads the variable
    // that the node ends (the checker binds the stored value to it), the
    // node is a copy of the stored reference too. Such a body is in only if
    // `embed_errors` and `accepts` hold (`stored_copy`).
    let mut stored_copy = false;
    let mut stored_dsts: BTreeSet<usize> = BTreeSet::new();
    // The variables that node `n` ends: the ends of `ends`, and each
    // version of a local that the node kills. A `handle` whose clauses are
    // in other islands gives its destination local more versions, and its
    // `Exit` and `PostValue` nodes kill each of them. The node gives a
    // value to the version that a later node reads.
    let ended_at = |out: &[EmbedNode], ends: &[(usize, usize)], n: usize| -> Vec<usize> {
        let mut vs: Vec<usize> = ends.iter().filter(|e| e.0 == n).map(|e| e.1).collect();
        for &v in out.get(n).map_or(&[][..], |d| d.kill.as_slice()) {
            if is_version(v) && !vs.contains(&v) {
                vs.push(v);
            }
        }
        vs
    };
    for (n, &g) in nodes.iter().enumerate() {
        let exit = keys.get(&g).is_some_and(|k| k.phase == Phase::Exit);
        let stored = keys
            .get(&g)
            .copied()
            .and_then(|k| stmt_at(p, k))
            .is_some_and(|(_, st)| {
                matches!(st, StmtKind::Assign(lhs, _)
                    if lhs.proj.iter().any(|x| matches!(x, Proj::Deref(_))))
            });
        if !exit && !stored {
            continue;
        }
        // The value of `_0` of the body is a closure value: the node copies
        // it into the closure value that a later node reads (`CopyClo`).
        if exit {
            if let Some(EmbedInstr::CallClo { args, clos }) = out.get(n).map(|d| &d.instr) {
                let read: Vec<usize> = ends
                    .iter()
                    .filter(|&&(m, v)| m == n && is_clo(v) && !ends_unread(&out, &[(m, v)]))
                    .map(|&(_, v)| v)
                    .collect();
                if let ([src], true, [dst]) = (clos.as_slice(), args.is_empty(), read.as_slice()) {
                    let (src, dst) = (*src, *dst);
                    if let Some(d) = out.get_mut(n) {
                        d.instr = EmbedInstr::CopyClo { dst, src };
                    }
                    ends.retain(|&(m, v)| !(m == n && v == dst));
                }
                continue;
            }
        }
        let src = match out.get(n).map(|d| &d.instr) {
            Some(EmbedInstr::Call { args }) if args.iter().all(|a| !a.1) => {
                let mut vs: Vec<usize> = args.iter().map(|a| a.0).collect();
                vs.dedup();
                match vs.as_slice() {
                    [v] if !is_clo(*v) => *v,
                    _ => continue,
                }
            }
            _ => continue,
        };
        let read: Vec<usize> = ended_at(&out, &ends, n)
            .into_iter()
            .filter(|&v| !is_clo(v) && !ends_unread(&out, &[(n, v)]))
            .collect();
        let [dst] = read.as_slice() else { continue };
        let dst = *dst;
        let fits = match (group_of(dst), group_of(src)) {
            (Some(gd), Some(gs)) => gs.iter().all(|x| {
                gd.iter()
                    .any(|y| y.root == x.root && y.path == x.path && y.wild == x.wild)
            }),
            _ => false,
        };
        if !fits {
            continue;
        }
        if let Some(d) = out.get_mut(n) {
            d.instr = EmbedInstr::Copy { dst, src };
        }
        if !exit {
            stored_copy = true;
            stored_dsts.insert(dst);
        }
        ends.retain(|&(m, v)| !(m == n && v == dst));
    }
    // A call result that binds such a variable (`w.x = Box.new(..)` gives
    // `w.x.cur` a value with no reference) is not read before the store:
    // the node is an end of the variable, not a new result.
    let dead: Vec<(usize, usize)> = out
        .iter()
        .enumerate()
        .filter_map(|(n, d)| match d.instr {
            EmbedInstr::Ret { dst, call }
                if call == n
                    && stored_dsts.contains(&dst)
                    && !loads.iter().any(|&(m, _)| m == n)
                    && ends_unread(&out, &[(n, dst)]) =>
            {
                Some((n, dst))
            }
            _ => None,
        })
        .collect();
    for (n, dst) in dead {
        if let Some(d) = out.get_mut(n) {
            d.instr = EmbedInstr::Nop;
        }
        fresh.retain(|&m| m != n);
        untracked.retain(|&m| m != n);
        ends.push((n, dst));
    }
    let value_nodes: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter(|(_, g)| {
            keys.get(g).is_some_and(|k| {
                matches!(k.phase, Phase::Copy | Phase::PostValue | Phase::AbortValue)
            })
        })
        .map(|(n, _)| n)
        .collect();
    // A value node (the value of a clause or of a `handle`) that ends one
    // reference variable that a later node reads: the node gives it a new
    // value, a result with no argument above it (`fresh_results`). The
    // variable has one group that is not a wildcard, or each group with
    // `Retry::values`.
    for &c in &value_nodes {
        if !matches!(out.get(c).map(|d| &d.instr), Some(EmbedInstr::Nop)) {
            continue;
        }
        let fits = |v: usize| match group_of(v) {
            Some([g]) => !g.wild || retry.values,
            Some(gs) => retry.values && !gs.is_empty(),
            None => false,
        };
        let read: Vec<usize> = ended_at(&out, &ends, c)
            .into_iter()
            .filter(|&v| !is_clo(v) && fits(v) && !ends_unread(&out, &[(c, v)]))
            .collect();
        // An `AbortValue` node where the facts bind no variable: no clause
        // that the call can run gives the `handle` a value there
        // (`handlers::call_clauses`), so no run takes the path. A variable
        // that can be unbound at the node and that a later node reads gets
        // a new borrow of its groups right after the node, as a value of a
        // clause (`abort_binds`).
        if read.is_empty() {
            abort_binds(
                &mut out,
                (&ends, &params),
                (c, vars.len()),
                (&keys, nodes),
                &|v| {
                    if is_clo(v) {
                        return None;
                    }
                    group_of(v)
                        .filter(|gs| {
                            !gs.is_empty()
                                && gs.iter().all(|g| !g.wild && !rc_roots.contains(&g.root))
                        })
                        .map(|gs| gs.iter().map(|g| (g.root, g.path.clone())).collect())
                },
            );
        }
        if let [dst] = read.as_slice() {
            let dst = *dst;
            if let Some(d) = out.get_mut(c) {
                d.instr = EmbedInstr::Ret { dst, call: c };
            }
            fresh.push(c);
            ends.retain(|&(n, v)| !(n == c && v == dst));
        }
    }
    // A `Copy` node of a `multi` resume that ends a closure value that a
    // later node reads, and each captured reference of it: the copy of the
    // frames gives the closure value new captured references
    // (`copy_clo_binds`). The body is in only if `embed_errors` and
    // `accepts` hold (`copy_clo`).
    let copy_caps = copy_clo_binds(&mut out, &mut ends, &copy_nodes, &|i| is_clo(i), &group_of);
    let copy_clo = !copy_caps.is_empty();
    // The references that the frame of a callee holds across a `multi`
    // row (`frame_binds`): the `Ret` node of the call binds them, and a
    // re-entry of the frame reads them.
    // The group of the handle place `h.*` of each handle local `h`.
    let handle_places: BTreeMap<usize, EmbedGroup> = rc_handles
        .values()
        .flatten()
        .filter_map(|(h, hg)| {
            hg.as_ref().map(|g| {
                (
                    *h,
                    EmbedGroup {
                        root: g.root,
                        path: g.path.clone(),
                        wild: false,
                    },
                )
            })
        })
        .collect();
    // A `Copy` node of a `multi` resume that ends a reference through an
    // `Rc` handle of the copied frame, which a later node reads: the copy
    // of the handle holds the same object, so the node borrows through the
    // new handle again (`copy_rc_binds`). The body is in only if
    // `embed_errors` and `accepts` hold (`copy_rc`).
    let mut copy_rc = copy_rc_binds(
        &mut out,
        &mut ends,
        &copy_nodes,
        &|i| is_clo(i),
        &group_of,
        (&rc_handles, &handle_places),
    );
    rc_borrows.extend(copy_rc.iter().copied());
    let mut frames = if extra {
        frame_binds(
            &mut out,
            &mut ends,
            (&keys, nodes),
            &group_of,
            (&rc_roots, &handle_places),
            retry
                .handles
                .then_some((&rc_handles, &in_scope as &dyn Fn(usize, usize) -> bool)),
        )
    } else {
        FrameBinds::default()
    };
    let frame_bound = !frames.bound.is_empty();
    rc_borrows.append(&mut frames.rc);
    // An end of a variable that is not a version: the node gives the
    // variable a value that the mirror does not follow (for example the
    // start of a local, which ends the parts of its old value). The mirror
    // makes the variable unbound there. That is correct only when no node
    // reads the variable before a new binding.
    // A use of more than one version of one part (a join of the paths that
    // give the part its values): on each edge into the node, the mirror
    // copies the version that is bound there into a new variable, and the
    // node uses that variable (`part_joins`).
    // The handle of a task (`task_binds`): a new node after the `spawn`
    // node copies the closure value of the task into the handle.
    let task_bound = task_binds(
        &mut out,
        &ends,
        (&keys, nodes, p),
        &|i| is_clo(i),
        &local_of,
        (retry.clo_rets, retry.fn_tasks),
    );
    let task_bound = opaque_task_binds(
        &mut out,
        &ends,
        (&keys, nodes, p),
        &|i| is_clo(i),
        &local_of,
        &mut fresh,
    ) || task_bound;
    // A closure value that a run of another body gives a new value
    // (`foreign_clo_binds`): a new node right after the run makes it again,
    // with new borrows of the groups of its places. The places are the
    // places of the variable and of each version of its local that a node
    // of another island binds.
    let foreign_vars: BTreeSet<VarId> = f
        .rebound_at
        .iter()
        .filter(|(_, n)| !local.contains_key(&n.index()))
        .map(|&(v, _)| v)
        .collect();
    // The variables of the facts that can hold the value of a closure
    // variable after a run: the variable, and each version of its local
    // that a node of another island binds.
    let foreign_of = |i: usize| -> Vec<VarId> {
        let Some(&v) = vars.get(i) else {
            return Vec::new();
        };
        // The local that holds the value of a variable (of a part too).
        let owner = |w: &VarId| {
            locals
                .get(w)
                .copied()
                .or_else(|| part_of.get(w).map(|(pk, _)| own(p, pk.0, pk.1)))
                .or_else(|| match key_of.get(w) {
                    Some(VarKey::S(b, x) | VarKey::C(b, x)) => Some(own(p, *b, *x)),
                    Some(VarKey::H(b, pl) | VarKey::U(b, pl)) => Some(own(p, *b, pl.local)),
                    _ => None,
                })
        };
        let l = owner(&v);
        let mut vs: Vec<VarId> = foreign_vars
            .iter()
            .copied()
            .filter(|w| *w == v || (l.is_some() && owner(w) == l))
            .collect();
        if !vs.contains(&v) {
            vs.push(v);
        }
        vs
    };
    let first_temp = vars.len();
    let foreign_groups = |i: usize| -> Option<Vec<EmbedGroup>> {
        let mut all: Vec<EmbedGroup> = Vec::new();
        for w in foreign_of(i) {
            match all_groups.get(&w) {
                Some(Ok((_, g))) if g.iter().all(|x| !rc_roots.contains(&x.root)) => {
                    for x in g {
                        if !all
                            .iter()
                            .any(|y| y.root == x.root && y.path == x.path && y.wild == x.wild)
                        {
                            all.push(EmbedGroup {
                                root: x.root,
                                path: x.path.clone(),
                                wild: x.wild,
                            });
                        }
                    }
                }
                _ => return None,
            }
        }
        (!all.is_empty()).then_some(all)
    };
    let clo_frame_bound = foreign_clo_binds(
        &mut out,
        &ends,
        (&mut temps, first_temp),
        (&keys, nodes),
        &|i| is_clo(i),
        &foreign_groups,
    );
    // A reference variable that a run of another body gives a new value:
    // a new borrow of its group right after the run (`foreign_ref_binds`).
    // The copy of the frame that a callee runs gets a new value at each
    // kill of the facts.
    // A use of a version of a part at a join of versions (`part_joins`)
    // reads the version that is bound on the edge into the node, not an
    // ended version: such a use needs no new value of the ended version.
    let pre_joined: BTreeSet<(usize, usize)> = part_joins(&out, &ends, &params, &|i| {
        if is_clo(i) {
            None
        } else {
            vars.get(i).and_then(|v| part_of.get(v)).cloned()
        }
    })
    .iter()
    .flat_map(|j| j.members.iter().map(move |&v| (j.node, v)))
    .collect();
    let clo_frame_bound = foreign_ref_binds(
        &mut out,
        (&ends, &pre_joined),
        (&keys, nodes),
        &|i| is_clo(i),
        &foreign_groups,
        retry
            .foreign_rets
            .then_some((&mut fresh, &mut untracked, &mut frame_rets)),
        &|i| {
            !is_clo(i)
                && vars.get(i).is_some_and(|v| {
                    let name = &f.var(*v).name;
                    name.starts_with(super::handlers::FRAME_RUNS) && name.ends_with("` runs")
                })
        },
    ) || clo_frame_bound;
    // A variable "the copy of the frame that holds `h`" of the facts
    // (`handlers::replaced_refs`): the node that binds `h` before the
    // operation binds it too. A new node right after it copies the new
    // value (`frame_copy_binds`).
    // The name of the copy of the frame that holds the variable `i`.
    let frame_copy_of = |i: usize| -> Option<[String; 2]> {
        let name = &f.var(*vars.get(i)?).name;
        let fc = super::handlers::FRAME_COPY;
        Some([format!("{fc} `{name}`"), format!("{fc} the {name}")])
    };
    // `w` is the copy of the frame that holds `h`.
    let holds = |w: usize, h: usize| {
        !is_clo(w)
            && !is_clo(h)
            && vars.get(w).is_some_and(|v| {
                frame_copy_of(h).is_some_and(|names| names.contains(&f.var(*v).name))
            })
    };
    let is_frame_copy = |w: usize| {
        !is_clo(w)
            && vars
                .get(w)
                .is_some_and(|v| f.var(*v).name.starts_with(super::handlers::FRAME_COPY))
    };
    // The reads of a version of a part together with another version of
    // the same part: a join of versions (`part_joins`) can state them.
    let joint = joint_reads(&out, &|i| {
        if is_clo(i) {
            None
        } else {
            vars.get(i).and_then(|v| part_of.get(v)).cloned()
        }
    });
    let frame_copied = frame_copy_binds(
        &mut out,
        (&mut ends, &joint),
        (&is_frame_copy, &holds),
        (&copy_nodes, retry.part_versions, retry.idle_frames),
        &group_of,
    );
    let joins = part_joins(&out, &ends, &params, &|i| {
        if is_clo(i) {
            None
        } else {
            vars.get(i).and_then(|v| part_of.get(v)).cloned()
        }
    });
    let read_by_join: BTreeSet<(usize, usize)> = joins
        .iter()
        .flat_map(|j| j.members.iter().map(move |&v| (j.node, v)))
        .collect();
    // A variable that the node of a borrow ends, next to the variable that
    // it binds, and that no node invalidates: the mirror has no variable
    // for it (`free_aliases`).
    let mut dropped = free_aliases(&mut out, &mut ends, &|i| is_clo(i), &group_of, &|i| {
        index
            .iter()
            .filter(|&(_, &j)| j == i)
            .all(|(v, _)| !gen.iter().any(|&(w, _)| w == *v))
    });
    // A `Copy` node whose only use was such a variable can borrow through
    // the copy of the handle now (`copy_rc_binds`).
    if !dropped.is_empty() {
        let more = copy_rc_binds(
            &mut out,
            &mut ends,
            &copy_nodes,
            &|i| is_clo(i),
            &group_of,
            (&rc_handles, &handle_places),
        );
        rc_borrows.extend(more.iter().copied());
        copy_rc.extend(more);
    }
    // The local of a variable, of a part too.
    let home = |i: usize| {
        let v = vars.get(i)?;
        locals
            .get(v)
            .copied()
            .or_else(|| part_of.get(v).map(|(pk, _)| own(p, pk.0, pk.1)))
            .or_else(|| match key_of.get(v) {
                Some(VarKey::S(b, x) | VarKey::C(b, x)) => Some(own(p, *b, *x)),
                Some(VarKey::H(b, pl) | VarKey::U(b, pl)) => Some(own(p, *b, pl.local)),
                _ => None,
            })
    };
    let idle = retry.idle
        && !ends_unread_but(&out, &ends, &read_by_join)
        && idle_kills(
            p,
            &mut out,
            &mut ends,
            (&keys, nodes),
            (&|i| is_clo(i), &home),
        );
    if !ends_unread_but(&out, &ends, &read_by_join) {
        return Err(KILL_NOT_BOUND);
    }
    if !top {
        // The captured references of the maker that the body uses: the
        // run of the body in the maker uses them (B2), so they are bound at
        // the start, as parameters. The body never binds them.
        //
        // With `Retry::unrun`, a variable with no use at a run, no `gen`
        // fact in the body and no place in an instruction other than as an
        // argument has no mirror variable (`drop_vars`): the facts can never
        // make it invalid in the body, so `ir_refine::refines` permits it.
        //
        // A captured reference that the body reads and then gives a new
        // value (`let q = s; s = &z[0]` in the body) is bound in the body,
        // but a node reads it before each binding: that node reads the
        // value of the maker, so it is a parameter too.
        let bound_here: BTreeSet<usize> = kill
            .iter()
            .flatten()
            .copied()
            .filter(|&i| !read_before_bound(&out, i))
            .collect();
        let mut unrun: Vec<usize> = Vec::new();
        for &i in uses.iter().flatten() {
            if !bound_here.contains(&i) && !params.contains(&i) && !unrun.contains(&i) {
                // A run in another body of the component uses it.
                let v = vars.get(i).copied();
                if !f
                    .uses
                    .iter()
                    .any(|&(w, n)| Some(w) == v && !local.contains_key(&n.index()))
                {
                    let gen_here = gen
                        .iter()
                        .any(|&(w, n)| Some(w) == v && local.contains_key(&n.index()));
                    if !retry.unrun || is_clo(i) || gen_here {
                        return Err(UNRUN);
                    }
                    // A variable that the body reads and then gives a new
                    // value keeps a place in the instruction of the binding,
                    // so it has a mirror variable: a parameter, as for a
                    // use at a run (the node reads the value of the maker).
                    if !kill.iter().flatten().any(|&k| k == i) {
                        unrun.push(i);
                        continue;
                    }
                }
                params.push(i);
            }
        }
        if !unrun.is_empty() {
            if drop_vars(&mut out, &unrun).len() != unrun.len() {
                return Err(UNRUN);
            }
            ends.retain(|&(_, x)| !unrun.contains(&x));
            dropped.extend(unrun);
        }
    }
    // A run of a closure value whose `Kept` captures read other closure
    // values: the run gets the one closure variable of each such local too
    // (`kept_runs_add`). The body is in only if `embed_errors` and
    // `accepts` hold with it.
    // A maker of closure values and references: a new closure value right
    // before it captures the references (`clo_ref_temps`). Its variable is
    // a new reference of `temps`: the loop of `temps` below gives it its
    // groups and its kind.
    let clo_temps = clo_ref_temps(&mut out, &mut temps, vars.len(), &clo_refs, &group_of);
    // A run of a closure value that the run gives a new value (a task that
    // assigns a kept closure value that it also gets): the run reads the
    // value before it changes it. A kill there would make the variable
    // unbound for that read, so the node keeps the old value. A mirror with
    // fewer kills only has more invalid variables (`ir_refine::refines`
    // permits it).
    for d in &mut out {
        let run: Vec<usize> = match &d.instr {
            EmbedInstr::Invoke { clo, .. } => vec![*clo],
            EmbedInstr::CallClo { clos, .. } => clos.clone(),
            _ => continue,
        };
        d.kill.retain(|x| !run.contains(x));
    }
    let kept_added = kept_runs_add(&mut out, vars.len(), &|i| is_clo(i), &clo_local);
    // Makers of one family with other captures: with `merge`, each maker
    // captures the references of all of them (`closure_kinds`). The caller
    // ([`mirrors`]) keeps that mirror only if it holds.
    let clos = closure_kinds(
        &mut out,
        vars.len(),
        &|i| is_clo(i),
        &|i, n| {
            vars.get(i).and_then(|v| gs.get(v)).is_some_and(|g| {
                muts.get(n)
                    .is_some_and(|ms| g.0.iter().any(|q| ms.contains(q)))
            })
        },
        (
            retry.merge,
            retry.merge && retry.versions,
            retry.unmade,
            retry.covers,
        ),
    )?;
    // With `merge` (and no versions), a maker that captures a reference
    // that is not bound at the maker binds it again right before the maker
    // (`bind_merged_caps`). The caller keeps that mirror only if it holds.
    if retry.merge && !retry.versions {
        bind_merged_caps(&mut out, &ends, &params, None);
    }
    if !kept_runs_ok(&out, vars.len(), &|i| is_clo(i), &clo_local) {
        return Err(KEPT_RUNS);
    }
    // The `join` of a task with a result: a run of the handle whose result
    // is below a captured reference of the task (`task_ret_instr`).
    // The `join`s of `task_rets` whose run also gets kept closure values:
    // the node, the result and the closure values of the run.
    let mut kept_rets: Vec<(usize, usize, Vec<usize>)> = Vec::new();
    for &n in &task_rets {
        let dst = rets
            .values()
            .find(|&&(main, _)| main == n)
            .map(|&(_, d)| d)
            .ok_or(TASK_RET)?;
        let clo = match out.get(n).map(|d| &d.instr) {
            Some(EmbedInstr::Invoke { clo, args }) if args.is_empty() => *clo,
            // The run also gets the closure values that the `Kept` captures
            // of the task read (`kept_runs_add`): a new closure value holds
            // all of them, right before the run (`kept_task_rets`).
            Some(EmbedInstr::CallClo { args, clos: cs }) if args.is_empty() && cs.len() > 1 => {
                kept_rets.push((n, dst, cs.clone()));
                continue;
            }
            _ => return Err(TASK_RET),
        };
        let caps = clos.get(clo).cloned().flatten().ok_or(TASK_RET)?;
        let instr = task_ret_instr(clo, &caps, dst, &|i| group_of(i)).ok_or(TASK_RET)?;
        if let Some(d) = out.get_mut(n) {
            d.instr = instr;
        }
    }
    // B1m: a closure value has one group for each captured reference, and
    // the flag `is_mut` changes each place of the reference.
    for k in clos.iter().flatten() {
        if k.iter()
            .any(|&(i, _)| group_of(i).is_some_and(|g| g.len() > 1))
        {
            coarse.get_or_insert(COARSE_CAPTURE);
        }
    }
    let mut groups: Vec<Vec<EmbedGroup>> = gs.into_values().map(|(_, g)| g).collect();
    for (v, g) in frames.bound {
        if let Some(x) = groups.get_mut(v) {
            *x = g;
        }
    }
    for &v in &dropped {
        // A dropped variable has no node and no group. The facts have no
        // `gen` fact for its variable, so `ir_refine::refines` permits no
        // mirror variable for it.
        if let Some(x) = groups.get_mut(v) {
            x.clear();
        }
        index.retain(|_, i| *i != v);
    }
    for &(o, rep) in &frames.merged {
        // The merged variable has no node: it has no group either, so no
        // node invalidates it.
        if let Some(x) = groups.get_mut(o) {
            x.clear();
        }
        for i in index.values_mut() {
            if *i == o {
                *i = rep;
            }
        }
    }
    let mut clos = clos;
    let has_temps = temps.len() > chains + clo_temps.len();
    let any_temps = !temps.is_empty();
    let first_join = vars.len() + temps.len();
    let mut tails = BTreeMap::new();
    for (k, j) in joins.iter().enumerate() {
        apply_join(&mut out, j, first_join + k, &mut tails);
        // A maker that captures the join: each closure kind of the family
        // of the maker captures the new variable in place of the versions,
        // so the kind of the closure value is the list of the maker
        // (`spec_kinds_ok`). Another maker of the same versions has a join
        // of its own, so its family keeps its kinds here.
        if let Some(EmbedInstr::MkClosure { clo, .. }) = out.get(j.node).map(|d| &d.instr) {
            let family = closure_family(&out, *clo);
            for (c, caps) in clos.iter_mut().enumerate() {
                let Some(caps) = caps else { continue };
                if family.contains(&c) && caps.iter().any(|a| j.members.contains(&a.0)) {
                    *caps = joined_list(caps, j, first_join + k);
                }
            }
        }
    }
    // The nodes of the new references through a handle, with the handle.
    let mut handle_nodes: Vec<(usize, usize)> = via_handles;
    for (j, (n, instr, g)) in temps.into_iter().enumerate() {
        // A new closure value of `clo_ref_temps`: its node is in the mirror
        // already, and its kind is the captured references of the maker
        // there (with the flags of `closure_kinds`).
        if let Some(&(k, ref gv)) = clo_temps.get(&j) {
            let caps = match out.get(k).map(|d| &d.instr) {
                Some(EmbedInstr::MkClosure { caps, .. }) => caps.clone(),
                _ => Vec::new(),
            };
            groups.push(copy_groups(gv));
            clos.push(Some(caps));
            continue;
        }
        let mut gv = vec![g];
        if let Some((h, hg)) = temp_handles.remove(&j) {
            gv.push(hg);
            handle_nodes.push((out.len(), h));
            rc_borrows.push((out.len(), h));
        }
        groups.push(gv);
        clos.push(None);
        insert_before(&mut out, n, instr);
    }
    if any_temps {
        temp_gens(&mut out, &groups, &clos, vars.len());
    }
    for (n, a) in live_allocs.into_iter().chain(late_calls) {
        insert_before(&mut out, n, a);
    }
    for j in &joins {
        let mut g: Vec<EmbedGroup> = Vec::new();
        for &v in &j.members {
            for x in copy_groups(groups.get(v).map_or(&[][..], Vec::as_slice)) {
                if !g
                    .iter()
                    .any(|y| y.root == x.root && y.path == x.path && y.wild == x.wild)
                {
                    g.push(x);
                }
            }
        }
        groups.push(g);
        clos.push(None);
    }
    let has_part_joins = !joins.is_empty();
    if has_part_joins {
        temp_gens(&mut out, &groups, &clos, first_join);
    }
    let first_new = groups.len();
    let chose = !choices.is_empty();
    for (r, instr) in choices {
        branch_borrows(&mut out, r, instr);
    }
    // With `Retry::late`, the root of the local of a variable.
    let own_root = |i: usize| local_of(i).and_then(root_of);
    // A result through an `Rc` handle: the handle place `h.*` of a handle
    // local `h` and one group of the `rc` group root of `h`.
    let rc_result = |gd: &[EmbedGroup]| -> Option<(usize, usize, Vec<u32>)> {
        let [a, b] = gd else {
            return None;
        };
        [(a, b), (b, a)].into_iter().find_map(|(hg, og)| {
            if hg.wild || og.wild {
                return None;
            }
            let hs = rc_handles.get(&og.root)?;
            hs.iter().find_map(|(h, place)| {
                place
                    .as_ref()
                    .filter(|g| g.root == hg.root && g.path == hg.path)
                    .map(|_| (*h, og.root, og.path.clone()))
            })
        })
    };
    // A group of the `rc` group root of a handle `h` whose handle place
    // `h.*` is a group of the result: the handle and the group of its
    // handle place (`descend` borrows through the handle). A wildcard group
    // of the handle place counts too (the copy of the frame of a callee),
    // and the group stays a wildcard group: the mirror is only stricter.
    let rc_place = |gd: &[EmbedGroup], og: &EmbedGroup| -> Option<(usize, EmbedGroup)> {
        rc_handles.get(&og.root)?.iter().find_map(|(h, place)| {
            let pg = place.as_ref()?;
            gd.iter()
                .find(|g| g.root == pg.root && g.path == pg.path)
                .map(|g| {
                    let hg = EmbedGroup {
                        root: pg.root,
                        path: pg.path.clone(),
                        wild: g.wild,
                    };
                    (*h, hg)
                })
        })
    };
    let mut rc_rets: Vec<(usize, usize)> = Vec::new();
    let (probe, descended) = fresh_results(
        &mut out,
        &mut groups,
        &mut clos,
        &mut params,
        (&fresh, &untracked, &loads, &frame_rets),
        (&empties, retry.empties),
        (
            retry.late.then_some(&own_root as &LateOwn<'_>),
            Some(&rc_result as &RcResult<'_>),
            &rc_place as &RcPlace<'_>,
            &mut rc_rets,
        ),
    )?;
    // The handle must exist at the `Ret` node, and the mirror must hold
    // (`handle_nodes`).
    handle_nodes.extend(rc_rets.iter().copied());
    rc_borrows.append(&mut rc_rets);
    if groups.len() > first_new {
        temp_gens(&mut out, &groups, &clos, first_new);
    }
    // With `merge` (and no versions), a maker that captures a result that
    // is not bound at the maker: now that the results have their borrows,
    // the maker binds them again (`bind_merged_caps`).
    if retry.merge && !retry.versions {
        bind_merged_caps(&mut out, &ends, &params, Some(nn));
        // A captured reference that is still not bound at the maker (it
        // has more bindings): a new parameter with its groups stands for
        // it, as for a result with no argument above it.
        let first_param = groups.len();
        merged_params(&mut out, (&mut groups, &mut clos, &mut params), &ends);
        if groups.len() > first_param {
            temp_gens(&mut out, &groups, &clos, first_param);
        }
    }
    let first_arg = groups.len();
    let mut frame_args: Vec<FrameArgs> = Vec::new();
    let rerun = reentered_rets(
        &mut out,
        &rets,
        (&mut groups, &mut clos, &mut params),
        (
            &|i| {
                !is_clo(i)
                    && vars.get(i).is_some_and(|v| {
                        let name = &f.var(*v).name;
                        name.starts_with(super::handlers::FRAME_RUNS) && name.ends_with("` runs")
                    })
            },
            &rc_place as &RcPlace<'_>,
        ),
        &mut frame_args,
    );
    if groups.len() > first_arg {
        temp_gens(&mut out, &groups, &clos, first_arg);
    }
    for &(n, x, sb) in &scope_starts {
        let into_body = |m: usize| {
            nodes
                .get(m)
                .and_then(|g| keys.get(g))
                .is_some_and(|k| inside(p, k.body, sb))
        };
        scope_frame(&mut out, n, x, &into_body, &groups, &clos)?;
    }
    // A local of a spliced body (a scope body, a handled body) with no
    // `Live`: the body gets it at its start, as a parameter, and the mirror
    // has no node for that start. If no reference points into it, its end is
    // a `Nop`: the local then exists from the entry to the end of the mirror.
    let allocs: BTreeSet<usize> = out
        .iter()
        .filter_map(|n| match n.instr {
            EmbedInstr::Alloc { x } => Some(x),
            _ => None,
        })
        .collect();
    let own_roots: BTreeSet<usize> = (0..body.locals.len())
        .filter_map(|i| u32::try_from(i).ok())
        .filter_map(|i| root_of(own(p, body_id, LocalId(i))))
        .collect();
    for n in &mut out {
        if let EmbedInstr::Free { x } = n.instr {
            if !allocs.contains(&x)
                && !own_roots.contains(&x)
                && groups.iter().flatten().all(|g| g.root != x)
            {
                n.instr = EmbedInstr::Nop;
            }
        }
    }
    // A `multi` resume runs the code after a suspension point again on a
    // copy of the frames (`Phase::Copy`): the locals of the copied frames
    // start again before the `Copy` node (`reentry_starts`).
    let fresh_end = groups.len();
    let mut unbound = Vec::new();
    let restarts = reentry_starts(
        &mut out,
        &mut groups,
        &mut clos,
        (&copy_nodes, &copy_rc),
        &mut unbound,
        retry.rows,
    )?;
    if !ends_unread(&out, &unbound) {
        return Err(KILL_NOT_BOUND);
    }
    // A borrow through a handle: the handle must exist at the borrow
    // (`handle_nodes`).
    let mut frame_rc = frame_arg_binds(&mut out, &frame_args);
    handle_nodes.extend(frame_rc.iter().copied());
    rc_borrows.append(&mut frame_rc);
    // The new borrows of the captured references, right before the `Copy`
    // node (after the new starts of the copied locals).
    for (c, instr) in copy_caps {
        insert_before(&mut out, c, instr);
    }
    let reentered = groups.len() > fresh_end;
    if reentered {
        temp_gens(&mut out, &groups, &clos, fresh_end);
    }
    // A copy of a reference through a handle (`Retry::handles`): the
    // destination gets the group of each handle place of the source too
    // (`handle_copies`), and each node gets the invalidations of its
    // instruction in its `gen` facts (a `Free` of the handle).
    if retry.handles {
        handle_copies(&out, &mut groups, &handle_places);
    }
    // With `Retry::remake`, each run of a closure value makes it again.
    if retry.remake {
        remake_before_runs(&mut out, &clos);
    }
    // A `join` whose run also gets kept closure values: a run of a new
    // closure value that holds all of them (`kept_task_rets`).
    if !kept_rets.is_empty() {
        kept_task_rets(&mut out, &mut groups, &mut clos, &kept_rets)?;
    }
    // With `Retry::versions`, a maker with fewer captured references than
    // its family binds a version of its own.
    if retry.merge && retry.versions {
        split_versions(&mut out, &mut groups, &mut clos, &params)?;
    }
    // With `Retry::rebinds`, each variable of `split` gets a version.
    if !split.is_empty() {
        // The fact nodes of the calls with an argument root of a function
        // value, a stored value, an `rc` group, a clause or a task.
        let fn_roots: BTreeSet<usize> = f
            .call_arg
            .iter()
            .chain(&f.call_mut)
            .filter(|&&(_, _, r)| r >= crate::roots::fn_arg(0))
            .map(|&(n, _, _)| n.index())
            .collect();
        let runs: Vec<(usize, Vec<usize>)> = (0..nn)
            .filter_map(|n| {
                let g = nodes.get(n)?;
                let key = keys.get(g)?;
                let runs_clo = matches!(
                    out.get(n).map(|d| &d.instr),
                    Some(
                        EmbedInstr::Invoke { .. }
                            | EmbedInstr::InvokeRet { .. }
                            | EmbedInstr::CallClo { .. }
                    )
                );
                if !runs_clo && !runs_code(p, *key, fn_roots.contains(g)) {
                    return None;
                }
                // The edges out of the terminator: not into another node
                // of the same terminator.
                let next: Vec<usize> = out
                    .get(n)?
                    .succs
                    .iter()
                    .copied()
                    .filter(|&s| {
                        !nodes.get(s).and_then(|g| keys.get(g)).is_some_and(|k| {
                            k.body == key.body && k.block == key.block && k.at == key.at
                        })
                    })
                    .collect();
                Some((n, next))
            })
            .collect();
        // The end nodes of the versions, for each edge (`split_rebinds`).
        let mut made = BTreeMap::new();
        // The roots of the parameters of this closure body or clause body
        // (`Arg` roots): what the caller of one run gives.
        let own_args: BTreeSet<usize> =
            f.roots
                .iter()
                .enumerate()
                .filter(|(r, x)| {
                    x.kind == weft_facts::RootKind::Arg && u32::try_from(*r).is_ok_and(|r| {
                        matches!(
                            e.roots.role(weft_facts::RootId(r)),
                            Some(super::alpha::Role::Param(b, _) | super::alpha::Role::Held(b, _))
                                if b == body_id
                        )
                    })
                })
                .map(|(r, _)| r)
                .collect();
        for &i in &split {
            let w = groups.len();
            split_rebinds(
                &mut out,
                (&mut groups, &mut clos),
                i,
                (&runs, &rc_borrows),
                &mut made,
            );
            if !top && params.contains(&i) && read_before_bound(&out, w) {
                entry_version(&mut groups, &mut params, (i, w), &own_args);
            }
        }
    }
    let (nl, live) = live_locals(&out, &groups, &restarts)?;
    let wide = wide_vars(&out, &clos);
    let mut m = EmbedBody {
        nodes: out,
        groups,
        params,
        nl,
        live,
        clos,
        wide,
    };
    // A change that B1 states with more invalidations than the checker
    // (`coarse`): each node gets the invalidations of its instruction in
    // its `gen` facts (`coarse_gens`). The guard below decides the body.
    if coarse.is_some() || retry.handles {
        coarse_gens(&mut m);
    }
    // A copy of a joined closure value (a field of a struct with more
    // closure values): the mirror must hold with the larger change.
    if joined_copy_gens(&mut m) && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(JOINED_COPY);
    }
    // A mirror whose check of the embedding fails only with `Gen` errors
    // gets each invalidation of its instructions too: with a wildcard
    // group, B1 invalidates a reference to the same place as the mutable
    // argument, but rule 3 of the checker needs a strict child place. More
    // `gen` facts only make the mirror stricter, and `accepts` decides the
    // body.
    if only_gen_errors(&m) {
        coarse_gens(&mut m);
    }
    // A variable of joined versions has the facts of each version. The
    // checker found no error for each version, but the facts of the joined
    // variable can have more invalidations than one version. Then the body
    // is out of the fragment (not a disagreement): B1m cannot state the
    // join with these facts.
    // A new reference of a call that changes a local in place: the check
    // of the facts must hold with it, else the body is out.
    // A reference that the frame of a callee holds: the mirror must hold
    // with the new borrows at the `Ret` node.
    // A closure value that a run of another body gives a new value: the
    // mirror must hold with the new make (`foreign_clo_binds`).
    // A kill that is not an end (`idle_kills`): the mirror must hold with
    // the old value.
    if idle && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KILL_NOT_BOUND);
    }
    if clo_frame_bound && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KILL_NOT_BOUND);
    }
    // A copy of the new value of `h` into the variable of its copied frame
    // (`frame_copy_binds`): the mirror must hold with it.
    if frame_copied && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KILL_NOT_BOUND);
    }
    if frame_bound && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(FRAME_FAILS);
    }
    // A new reference through a handle: the handle must exist at the
    // borrow (B1rc borrows from the object that it holds), and the mirror
    // must hold.
    let handle_live = handle_nodes.iter().all(|&(k, h)| {
        m.live
            .get(k)
            .and_then(|l| l.get(h))
            .copied()
            .unwrap_or(false)
    });
    if (has_temps && !embed_errors(&m).is_empty())
        || ((arg_temps || cell_temps || !handle_nodes.is_empty())
            && (!embed_errors(&m).is_empty() || !accepts(&m) || !handle_live))
    {
        return Err("a change of a place with no reference to it");
    }
    // A join of versions of a part: the copy of the bound version must be
    // valid at the read. If a node between the copy and the read
    // invalidates it, B1 cannot state the join, and the body is out.
    if has_part_joins && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(
            "a join of versions of a part that the copy of the bound version does not state",
        );
    }
    // New mutable references to the changed places of an argument with
    // more places: the mirror must hold with them.
    if narrowed && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(COARSE_MORE_PLACES);
    }
    // A change that B1 states with more invalidations than the checker
    // (`coarse`): the mirror must hold with the larger change. Then the
    // proof holds for the facts too (`ir_refine::refines` compares the
    // invalidations). Else the body is out with the reason of the change.
    if let Some(why) = coarse {
        if !embed_errors(&m).is_empty() || !accepts(&m) {
            return Err(why);
        }
    }
    if !joined.is_empty() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(JOIN_FAILS);
    }
    // A new parameter of a result with no argument above it must be valid
    // from the entry to the result. If the check fails with it, a probe
    // tells a fault of the facts from a body that is only out of the
    // fragment: the mirror with a borrow of one group of the result.
    // The new references of a re-entry live from their borrow to the call
    // right after it: the check of the shape must hold with them.
    if reentered && !embed_errors(&m).is_empty() {
        return Err(LOCALS_JOIN);
    }
    // A call that a `multi` resume runs again: the mirror runs the call
    // again before its `Ret` node (`reentered_rets`). It must hold with
    // that node.
    if rerun && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(RET_PREDS);
    }
    // A result whose groups have a root that the body starts: the borrows
    // and the descents of `descend` must hold, else the body is out.
    if descended && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(NOT_AT_ENTRY);
    }
    // A copy of a closure value from a used variable that no version of the
    // copied local is (`whole_clo_copy`): the mirror must hold with it.
    if env_srcs.get() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(NO_VERSION);
    }
    if clo_join.get() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(CLO_CAPTURES_CLO);
    }
    if loose_clo.get() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(CLO_COPY_NO_USE);
    }
    // A store through a dereference that binds the variable that a later
    // node reads: the mirror must hold with the copy.
    if copy_clo && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KILL_NOT_BOUND);
    }
    if stored_copy && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KILL_NOT_BOUND);
    }
    // The handle of a task and the result of its `join`: the mirror must
    // hold with them (`task_binds`, `task_rets`).
    if (task_bound || !task_rets.is_empty()) && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(TASK_MIRROR);
    }
    // A variable with no mirror variable, or a borrow through a copied
    // handle at a `Copy` node: the mirror must hold with them.
    if (!dropped.is_empty() || !copy_rc.is_empty())
        && (!embed_errors(&m).is_empty() || !accepts(&m))
    {
        return Err(KILL_NOT_BOUND);
    }
    // A choice of copies of the operands of an aggregate: the mirror must
    // hold with it.
    if chose && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(NOT_IN_FRAGMENT);
    }
    // A run that gets the closure values that its `Kept` captures read:
    // the mirror must hold with them.
    if kept_added && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(KEPT_RUNS);
    }
    // A load whose held reference is a new parameter at a node that uses
    // other references: the mirror must hold with the new parameter.
    if loose_load.get() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err(LOAD_OTHERS);
    }
    // A closure that a clause stored runs in this body and reads a reference
    // local of the clause: no node of this body binds that local.
    let of_clause = |v: usize| {
        local_of(v).is_some_and(|k| {
            let mut clauses = p.handlers.iter().flat_map(|h| h.clauses.iter());
            clauses.any(|c| c.1 == k.0)
        })
    };
    let shared = m.nodes.iter().any(|d| match &d.instr {
        EmbedInstr::Invoke { args, .. } | EmbedInstr::CallClo { args, .. } => args
            .iter()
            .any(|&(v, _)| of_clause(v) && !m.nodes.iter().any(|x| binds(&x.instr, v))),
        _ => false,
    });
    if shared && !embed_errors(&m).is_empty() {
        return Err(CLAUSE_LOCAL);
    }
    // The new variables of `reentered_rets` are not results.
    if first_arg > first_new && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        let mut m = m;
        for (r, dst, x, path) in probe {
            if let Some(d) = m.nodes.get_mut(r) {
                d.instr = borrow_of(dst, x, path);
                d.uses.retain(|&v| v < first_new);
            }
        }
        // The probe gives a verdict only when it has the shape of a
        // mirror and its facts have a use of an invalid reference.
        if !embed_errors(&m).is_empty() || accepts(&m) {
            return Err(NOT_AT_ENTRY);
        }
        return Ok((m, index, rc_borrows));
    }
    Ok((m, index, rc_borrows))
}

/// A run of a closure value that reads a reference local of a clause, in a
/// body that is not the clause: `clear = || a.clear()` in a clause with the
/// local `a: &Vec<u64>`, and `clear()` after the `handle`. The mirror of the
/// body has no binding of `a`.
const CLAUSE_LOCAL: Out = "a run of a closure value that reads a reference local of a clause";

/// A `Ret` node with edges from more than its call and the `Copy` nodes of
/// a re-entry, or a `Ret` node of a re-entry that the mirror does not hold
/// ([`reentered_rets`]).
const RET_PREDS: Out = "a result node with more than one edge into it";

/// The `Ret` nodes of the calls that a `multi` resume runs again: a
/// re-entry edge from a `Copy` node goes into the `Ret` node of the call
/// too. B1 needs the call as the only node before its `Ret` node
/// (`spec_ret_node_ok`): the `Ret` node copies the hidden result of that
/// call. On the re-entry the call returns again, with a new result.
///
/// So a new node before the `Ret` node runs the call again: a `CallRet`
/// with the arguments of the call, with the edges into the `Ret` node (from
/// the `Main` node and from each `Copy` node). The `Main` node becomes a
/// `Call` with the same arguments, and the `Ret` node binds the result of
/// the new node. The new node uses the arguments and invalidates what the
/// call invalidates (the `gen` of the `Main` node): on the path from the
/// `Main` node, these invalidations come again, and on the re-entry the
/// `Copy` node lends the same places. So the mirror has at least the
/// invalidations of the facts. The caller uses the mirror only if the
/// check of the embedding and `accepts` hold for it.
///
/// On the re-entry the callee does not read the arguments of the call
/// again: the copy of its frame holds a copy of them. So an argument that
/// can be invalid or unbound after a `Copy` node (a temporary that ended,
/// a version that the `Copy` node kills) gets a new variable for the new
/// node. The node from the `Main` node copies the argument into it, and
/// the re-entry path gives it its value on the re-entry
/// ([`reentry_value`], [`frame_arg_binds`]). This needs one such argument
/// and one variable "the copy of the frame that `f` runs" (`is_frame_var`)
/// at each `Copy` node: the facts use it there, so they check the copy of
/// the frame at the re-entry. Each other case stays as before.
///
/// Returns true if a node is new.
fn reentered_rets(
    out: &mut Vec<EmbedNode>,
    rets: &BTreeMap<usize, (usize, usize)>,
    (groups, clos, params): (
        &mut Vec<Vec<EmbedGroup>>,
        &mut Vec<VarKind>,
        &mut Vec<usize>,
    ),
    (is_frame_var, rc_place): (&dyn Fn(usize) -> bool, &RcPlace<'_>),
    frame_args: &mut Vec<FrameArgs>,
) -> bool {
    let mut any = false;
    for (&n, &(main, _)) in rets {
        let into: Vec<usize> = (0..out.len())
            .filter(|&m| out.get(m).is_some_and(|d| d.succs.contains(&n)))
            .collect();
        if into.iter().all(|&m| m == main) {
            continue;
        }
        let Some(call) = out.get(main) else { continue };
        let EmbedInstr::CallRet {
            args,
            arg,
            up,
            path,
        } = &call.instr
        else {
            continue;
        };
        if !matches!(
            out.get(n).map(|d| &d.instr),
            Some(EmbedInstr::Ret { call: c, .. }) if *c == main
        ) {
            continue;
        }
        let plain = EmbedInstr::Call { args: args.clone() };
        let gen = call.gen.clone();
        let (arg, up, path) = (*arg, *up, path.clone());
        let mut new_args = args.clone();
        // The frame variables that each `Copy` node into the `Ret` node
        // uses: the copy of the frame of the call.
        let copies: Vec<(usize, Vec<usize>)> = into
            .iter()
            .filter(|&&m| m != main)
            .map(|&m| {
                let fvs = out.get(m).map_or_else(Vec::new, |d| {
                    d.uses
                        .iter()
                        .copied()
                        .filter(|&v| is_frame_var(v))
                        .collect()
                });
                (m, fvs)
            })
            .collect();
        // One frame variable, the same at each `Copy` node.
        let fv = copies
            .first()
            .and_then(|(_, fvs)| fvs.first().copied())
            .filter(|&fv| copies.iter().all(|(_, fvs)| fvs.as_slice() == [fv]));
        // The arguments that can be invalid or unbound after a `Copy` node.
        let bad: Vec<usize> = (0..new_args.len())
            .filter(|&i| {
                new_args.get(i).is_some_and(|&(a, _)| {
                    copies
                        .iter()
                        .any(|(m, _)| invalid_after(out, *m, a) || unbound_after(out, *m, a))
                })
            })
            .collect();
        // The groups of the result of the call (the `Ret` node).
        let dst_groups = match out.get(n).map(|d| &d.instr) {
            Some(EmbedInstr::Ret { dst, .. }) => groups.get(*dst).map(|g| copy_groups(g)),
            _ => None,
        }
        .unwrap_or_default();
        // The roots that a node starts or ends: a local of the body.
        let started: BTreeSet<usize> = out
            .iter()
            .filter_map(|d| match d.instr {
                EmbedInstr::Alloc { x } | EmbedInstr::Free { x } => Some(x),
                _ => None,
            })
            .collect();
        // Each such argument gets a new variable and a value on the
        // re-entry (`reentry_value`). The other arguments stay.
        let mut binds: Vec<(usize, usize)> = Vec::new();
        let mut frame: Option<Reentry> = None;
        if let (Some(fv), [i]) = (fv, bad.as_slice()) {
            let a = new_args.get(*i).map(|x| x.0);
            let got = a.and_then(|a| {
                let ags = groups.get(a).map(|g| copy_groups(g))?;
                let fgs = groups.get(fv).map(|g| copy_groups(g))?;
                reentry_value(
                    out,
                    (groups, clos, params),
                    (&copies, fv),
                    (&ags, &fgs, &dst_groups, &path),
                    (&started, rc_place),
                )
                .map(|(gs, r)| (a, gs, r))
            });
            if let (Some((a, gs, r)), Some(x)) = (got, new_args.get_mut(*i)) {
                let t = groups.len();
                groups.push(gs);
                clos.push(None);
                binds.push((t, a));
                x.0 = t;
                frame = Some(r);
            }
        }
        let instr = EmbedInstr::CallRet {
            args: new_args.clone(),
            arg,
            up,
            path,
        };
        let uses: Vec<usize> = new_args.iter().map(|a| a.0).collect();
        let k = out.len();
        insert_before(out, n, instr);
        if let Some(d) = out.get_mut(k) {
            d.uses = uses;
            d.gen = gen;
        }
        // The path from the `Main` node copies each argument into its new
        // variable here. The path from the `Copy` nodes copies the frame
        // variable into it after the new starts of the copied locals
        // (`frame_arg_binds`).
        let mut from = Some(vec![main]);
        for &(t, a) in &binds {
            let c = out.len();
            insert_from(out, &mut from, k, EmbedInstr::Copy { dst: t, src: a });
            if let Some(d) = out.get_mut(c) {
                d.kill = vec![t];
                d.uses = vec![a];
            }
        }
        let last = from.and_then(|f| f.first().copied());
        if let (Some(value), Some(last), [(var, _)]) = (frame, last, binds.as_slice()) {
            frame_args.push(FrameArgs {
                call: k,
                main: last,
                var: *var,
                value,
            });
        }
        if let Some(d) = out.get_mut(main) {
            d.instr = plain;
        }
        if let Some(EmbedNode {
            instr: EmbedInstr::Ret { call, .. },
            ..
        }) = out.get_mut(n)
        {
            *call = k;
        }
        any = true;
    }
    any
}

/// The value of an argument of a call on the re-entry ([`reentered_rets`]).
enum Reentry {
    /// A copy of a variable: the frame variable, or a new parameter.
    Copy(usize),
    /// A choice: a copy of a new parameter (if any), or a borrow of one of
    /// the groups (through the `Rc` handle, if any).
    Choice(Option<usize>, Vec<(EmbedGroup, Option<usize>)>),
}

/// The groups `d` of a result cover each group of `src`, then `path` (the
/// `spec_result_ok` of `ir_embed`).
fn result_fits(d: &[EmbedGroup], src: &[EmbedGroup], path: &[u32]) -> bool {
    src.iter().all(|s| {
        let p: Vec<u32> = if s.wild {
            s.path.clone()
        } else {
            s.path.iter().chain(path).copied().collect()
        };
        d.iter().any(|g| {
            g.root == s.root
                && if g.wild {
                    p.starts_with(&g.path)
                } else {
                    !s.wild && g.path == p
                }
        })
    })
}

/// The value of the argument with the groups `ags` of a call on the
/// re-entry from the `Copy` nodes `copies`, and the groups of its new
/// variable ([`reentered_rets`]). The argument can be invalid there: the
/// callee frame of the re-entry does not read it again, it holds a copy
/// of it (the frame variable `fv`, with the groups `fgs`).
///
/// - If `fv` is valid after each `Copy` node and the result (with the
///   groups `dst`) covers the groups of `fv` too: a copy of `fv`, and the
///   new variable has the groups of the argument and of `fv`.
/// - Else a choice over the groups of the argument: a borrow of each group
///   whose root a node starts (the re-entry starts the copied locals
///   again), and a new parameter with the other groups. The copy in the
///   callee frame holds the value of the argument at the call, so it is in
///   these groups. The facts bind the result again at the `Ret` node, and
///   the caller checks the copy of its frames, as for a result with no
///   argument above it (`fresh_results`). The new parameter must be valid
///   from the entry to the re-entry, and the borrowed local must exist
///   there, so this is stricter than the facts.
///
/// A group of the `rc` group root of a handle that a node starts, with the
/// handle place in the groups of the argument, is one borrow through the
/// handle (B1rc): the borrow gives the handle place too, so the handle
/// place is not a choice of its own.
///
/// `None` if neither fits (a wildcard group with a root in `started`).
fn reentry_value(
    out: &mut [EmbedNode],
    (groups, clos, params): (
        &mut Vec<Vec<EmbedGroup>>,
        &mut Vec<VarKind>,
        &mut Vec<usize>,
    ),
    (copies, fv): (&[(usize, Vec<usize>)], usize),
    (ags, fgs, dst, path): (&[EmbedGroup], &[EmbedGroup], &[EmbedGroup], &[u32]),
    (started, rc_place): (&BTreeSet<usize>, &RcPlace<'_>),
) -> Option<(Vec<EmbedGroup>, Reentry)> {
    let mut both = copy_groups(ags);
    for g in copy_groups(fgs) {
        if !both
            .iter()
            .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
        {
            both.push(g);
        }
    }
    if copies.iter().all(|(m, _)| !invalid_after(out, *m, fv)) && result_fits(dst, &both, path) {
        return Some((both, Reentry::Copy(fv)));
    }
    // A group of the `rc` group root of a handle that a node starts, with
    // the handle place in the groups of the argument: one borrow through
    // the handle gives both groups (B1rc). So the handle place is not a
    // group of its own in the choice.
    let through: Vec<(EmbedGroup, EmbedGroup)> = ags
        .iter()
        .filter_map(|g| {
            let (h, hg) = rc_place(ags, g)?;
            started
                .contains(&h)
                .then(|| (copy_groups(std::slice::from_ref(g)), hg))
        })
        .filter_map(|(g, hg)| g.into_iter().next().map(|g| (g, hg)))
        .collect();
    let (own, other): (Vec<EmbedGroup>, Vec<EmbedGroup>) = copy_groups(ags)
        .into_iter()
        .filter(|g| {
            !through
                .iter()
                .any(|(_, hg)| hg.root == g.root && hg.path == g.path)
        })
        .partition(|g| {
            started.contains(&g.root)
                || through
                    .iter()
                    .any(|(x, _)| x.root == g.root && x.path == g.path && x.wild == g.wild)
        });
    if ags.is_empty() || own.iter().any(|g| g.wild) {
        return None;
    }
    let param = (!other.is_empty()).then(|| {
        let t = groups.len();
        groups.push(other);
        clos.push(None);
        params.push(t);
        if let Some(e) = out.first_mut() {
            e.kill.push(t);
        }
        t
    });
    // A group of the `rc` group root of a handle whose handle place is a
    // group of the argument: the borrow goes through the handle (B1rc).
    let own = own
        .into_iter()
        .map(|g| {
            let h = rc_place(ags, &g).map(|(h, _)| h);
            (g, h)
        })
        .collect();
    Some((copy_groups(ags), Reentry::Choice(param, own)))
}

/// True if variable `v` of the mirror `out` can be invalid right after node
/// `m`: the node invalidates it, or it can be invalid at the node and the
/// node does not rebind it (the least fixpoint of the checker facts of the
/// mirror, as `accepts` computes it).
fn invalid_after(out: &[EmbedNode], m: usize, v: usize) -> bool {
    let succ: Vec<Vec<usize>> = out.iter().map(|d| d.succs.clone()).collect();
    let gen: Vec<bool> = out.iter().map(|d| d.gen.contains(&v)).collect();
    let kill: Vec<bool> = out.iter().map(|d| d.kill.contains(&v)).collect();
    if succ.iter().flatten().any(|&q| q >= out.len()) {
        return true;
    }
    let at = weft_verified::dataflow::propagate(&succ, &gen, &kill);
    out.get(m).is_none_or(|d| {
        d.gen.contains(&v) || (at.get(m).copied().unwrap_or(true) && !d.kill.contains(&v))
    })
}

/// True if variable `v` of the mirror `out` can be unbound right after node
/// `m`: a node kills it with no binding (an end), and a path from there to
/// `m` (and `m` itself) has no binding of `v`.
fn unbound_after(out: &[EmbedNode], m: usize, v: usize) -> bool {
    let succ: Vec<Vec<usize>> = out.iter().map(|d| d.succs.clone()).collect();
    if succ.iter().flatten().any(|&q| q >= out.len()) {
        return true;
    }
    let ends: Vec<bool> = out
        .iter()
        .map(|d| d.kill.contains(&v) && !binds(&d.instr, v))
        .collect();
    let bound: Vec<bool> = out.iter().map(|d| binds(&d.instr, v)).collect();
    let at = weft_verified::dataflow::propagate(&succ, &ends, &bound);
    out.get(m).is_none_or(|d| {
        (d.kill.contains(&v) && !binds(&d.instr, v))
            || (at.get(m).copied().unwrap_or(true) && !binds(&d.instr, v))
    })
}

/// The new variable of an argument of a call that a `multi` resume runs
/// again ([`reentered_rets`]).
struct FrameArgs {
    /// The new `CallRet` node.
    call: usize,
    /// The last node from the `Main` node before `call`.
    main: usize,
    /// The new variable of the argument.
    var: usize,
    /// Its value on the re-entry.
    value: Reentry,
}

/// The re-entry path into the new `CallRet` node of [`reentered_rets`]
/// gives the new variable of the argument its value on the re-entry
/// ([`Reentry`]), right before the node (after the new starts of the
/// copied locals, `reentry_starts`). Each edge into the node from a node
/// other than the last node from the `Main` node is a re-entry edge.
fn frame_arg_binds(out: &mut Vec<EmbedNode>, frame_args: &[FrameArgs]) -> Vec<(usize, usize)> {
    let mut through = Vec::new();
    for fa in frame_args {
        let preds: Vec<usize> = (0..out.len())
            .filter(|&q| q != fa.main && out.get(q).is_some_and(|d| d.succs.contains(&fa.call)))
            .collect();
        if preds.is_empty() {
            continue;
        }
        let t = fa.var;
        // Each instruction of the choice, with the handle of a borrow
        // through a handle.
        let mut all: Vec<(EmbedInstr, Option<usize>)> = match &fa.value {
            Reentry::Copy(src) => vec![(EmbedInstr::Copy { dst: t, src: *src }, None)],
            Reentry::Choice(param, own) => param
                .iter()
                .map(|&src| (EmbedInstr::Copy { dst: t, src }, None))
                .chain(own.iter().map(|(g, h)| {
                    let instr = match h {
                        Some(_) => EmbedInstr::BorrowPath {
                            dst: t,
                            x: g.root,
                            path: g.path.clone(),
                        },
                        None => borrow_of(t, g.root, g.path.clone()),
                    };
                    (instr, *h)
                }))
                .collect(),
        };
        if all.is_empty() {
            continue;
        }
        let (first, first_h) = all.remove(0);
        let uses_of = |i: &EmbedInstr| match *i {
            EmbedInstr::Copy { src, .. } => vec![src],
            _ => Vec::new(),
        };
        let c = out.len();
        let first_uses = uses_of(&first);
        insert_from(out, &mut Some(preds), fa.call, first);
        if let Some(d) = out.get_mut(c) {
            d.kill = vec![t];
            d.uses = first_uses;
        }
        if let Some(h) = first_h {
            through.push((c, h));
        }
        for (instr, h) in all {
            let u = uses_of(&instr);
            let b = out.len();
            branch_borrows(out, c, instr);
            if let Some(d) = out.get_mut(b) {
                d.uses = u;
            }
            if let Some(h) = h {
                through.push((b, h));
            }
        }
    }
    through
}

/// The probe of a new parameter: the `Ret` node, the result, and the root
/// and path of the first group of the result.
type Probe = (usize, usize, usize, Vec<u32>);

/// A result with no argument above it whose new parameter is not valid
/// from the entry to the result.
const NOT_AT_ENTRY: Out =
    "a result with no argument above it, with groups that the entry does not give";

/// `dst = &x`, or `dst = &x.p` through the child groups `path`.
fn borrow_of(dst: usize, x: usize, path: Vec<u32>) -> EmbedInstr {
    if path.is_empty() {
        EmbedInstr::Borrow { dst, x }
    } else {
        EmbedInstr::BorrowPath { dst, x, path }
    }
}

/// The handle, the group root and the path of a borrow through an `Rc`
/// handle that gives a reference with the groups (`fresh_results`). `None`
/// if the groups are not the handle place `h.*` of one handle `h` and one
/// group of the `rc` group root of `h`.
type RcResult<'a> = dyn Fn(&[EmbedGroup]) -> Option<(usize, usize, Vec<u32>)> + 'a;

/// The handle `h` and the group of its handle place `h.*`, for a group of
/// the `rc` group root of `h` in the groups of a result, when the handle
/// place is a group of the result too (`descend`). `None` if no handle of
/// the root has its handle place in the groups.
type RcPlace<'a> = dyn Fn(&[EmbedGroup], &EmbedGroup) -> Option<(usize, EmbedGroup)> + 'a;

/// The root of the local of a variable, for the late bindings of
/// `fresh_results` (`Retry::late`).
type LateOwn<'a> = dyn Fn(usize) -> Option<usize> + 'a;

/// The calls of [`fresh_results`]: the calls with a new result, the copies of
/// a local that the mirror does not follow, the loads of a value of the
/// caller (the call and the source), and the `Ret` nodes of the copy of the
/// frame that a callee runs.
type FreshSets<'a> = (&'a [usize], &'a [usize], &'a [(usize, usize)], &'a [usize]);

/// The `Ret` nodes of the calls `fresh`: no argument of the call is above
/// the result (for example a function value of a parameter that returns a
/// function value, or `Vec.new()` for a vector of references). The callee
/// gives a reference that is valid when it returns, into a group of the
/// result (the facts, `points_into`). So the `Ret` node is not a `Ret`.
///
/// - The result has one group that is not a wildcard: the `Ret` node is a
///   borrow of that group (`Borrow` or `BorrowPath`). A B1 borrow points to
///   each allocation of the group (the indices are free).
/// - Otherwise (a wildcard group, or more groups): a new parameter gets
///   the groups of the result, and the `Ret` node copies it. A parameter
///   starts in each group of its set (B1m), at each depth of a wildcard
///   group. The check then needs the new parameter valid from the entry
///   to the result: this is stricter than the facts. The roots of the
///   groups must exist at the entry (no `Alloc` starts them).
///
/// - More groups, none a wildcard, with a root that a node of the body
///   starts (so no new parameter can have it): a choice of borrows, one
///   node for each group (`branch_borrows`).
///
/// - Two groups, the handle place `h.*` of an `Rc` handle `h` and a group
///   of the `rc` group root of `h` (`rc_result`): a borrow of that group
///   through the handle (B1rc), at the `Ret` node. Each such node and its
///   handle go to `through`.
///
/// The call node stays a `Call` (or a `Nop`) with its arguments.
///
/// A copy of a whole local that the mirror does not follow (`untracked`)
/// is a `Ret` node of itself in `fresh` and in `copies`. Only a new
/// parameter stands for it: the references of such a value come from the
/// entry (a parameter of the body), so a borrow at the node would not show
/// the changes between the entry and the node.
///
/// - A wildcard group, or more groups, with a root that a node of the body
///   starts (so no new parameter can have it), of a call result (not a
///   copy or a load of a value of the caller): a choice of a borrow of
///   each group, at each depth below a wildcard group (`descend`). A group
///   of the `rc` group root of a handle `h`, with the handle place `h.*`
///   in the groups too (`rc_place`), is a borrow through the handle. Below
///   a wildcard group of the object, the handle place is a wildcard group
///   in each variable: so each child group of the descent keeps it, and
///   the mirror is only stricter.
///
/// Gives, for each new parameter, the `Ret` node, the result, and the root
/// and path of its first group: a borrow there is the probe of `one_body`.
/// The flag is true if a result uses `descend`.
///
/// # Errors
///
/// A result that is a closure value: B2 has no closure value of a call.
/// A new parameter with a group whose root a node of the body starts.
fn fresh_results(
    out: &mut Vec<EmbedNode>,
    groups: &mut Vec<Vec<EmbedGroup>>,
    clos: &mut Vec<VarKind>,
    params: &mut Vec<usize>,
    (fresh, copies, loads, frames): FreshSets<'_>,
    (empties, empty_descents): (&[usize], bool),
    (late, rc_result, rc_place, through): (
        Option<&LateOwn<'_>>,
        Option<&RcResult<'_>>,
        &RcPlace<'_>,
        &mut RcBorrows,
    ),
) -> Result<(Vec<Probe>, bool), Out> {
    let mut probe = Vec::new();
    let mut alts = Vec::new();
    let mut descents = Vec::new();
    let mut wide_handles: Vec<Vec<EmbedGroup>> = Vec::new();
    // The locals that a node starts do not exist at the entry.
    let started: BTreeSet<usize> = out
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Alloc { x } => Some(x),
            _ => None,
        })
        .collect();
    for r in 0..out.len() {
        let Some(EmbedInstr::Ret { dst, call }) = out.get(r).map(|d| &d.instr) else {
            continue;
        };
        let (dst, call) = (*dst, *call);
        if !fresh.contains(&call) {
            continue;
        }
        if clos.get(dst).is_some_and(Option::is_some) {
            return Err("a result that is a closure value");
        }
        let gd = groups.get(dst).ok_or("no group")?;
        // A value with no reference (`More::Empty`) with a root that a node
        // starts: a borrow of its groups at the node, as for a result.
        let copy = copies.contains(&call)
            && !(empties.contains(&call) && gd.iter().any(|g| started.contains(&g.root)));
        // Two groups of a reference through an `Rc` handle (B1rc): the
        // handle place `h.*` and a group of the object root. The callee
        // gives a reference into the object that the handle holds, so the
        // `Ret` node is a borrow through the handle (`rc_result`).
        if let Some((h, x, path)) = rc_result.filter(|_| !copy).and_then(|f| f(gd)) {
            through.push((r, h));
            if let Some(d) = out.get_mut(r) {
                d.instr = EmbedInstr::BorrowPath { dst, x, path };
            }
            continue;
        }
        let new = match gd.as_slice() {
            [g] if !g.wild && !copy => borrow_of(dst, g.root, g.path.clone()),
            // More groups, none a wildcard, with a root that a node starts:
            // a choice of borrows, one for each group (`branch_borrows`).
            [first, rest @ ..]
                if !copy
                    && gd.iter().all(|g| !g.wild)
                    && gd.iter().any(|g| started.contains(&g.root)) =>
            {
                for g in rest {
                    alts.push((r, borrow_of(dst, g.root, g.path.clone())));
                }
                borrow_of(dst, first.root, first.path.clone())
            }
            // A wildcard group with a root that a node starts: the callee
            // gives a reference that is valid when it returns, at some depth
            // below the group (`descend`). With `Retry::empties`, a value
            // with no reference (`More::Empty`) too: as for a result, the
            // borrows are only stricter.
            _ if (!copies.contains(&call) || (empty_descents && !copy))
                && !loads.iter().any(|&(m, _)| m == call)
                && gd.iter().any(|g| started.contains(&g.root)) =>
            {
                // A group of the `rc` group root of a handle whose handle
                // place is a group of the result: the descent borrows it
                // through the handle (B1rc). Below a wildcard group of the
                // object, the handle place becomes a wildcard group in each
                // variable (`wide_handles`), so each child group of the
                // descent keeps it.
                let handles: Vec<Option<(usize, EmbedGroup)>> =
                    gd.iter().map(|g| rc_place(gd, g)).collect();
                for (g, hp) in gd.iter().zip(&handles) {
                    if let Some((_, hg)) = hp.as_ref().filter(|_| g.wild) {
                        wide_handles.push(copy_groups(std::slice::from_ref(hg)));
                    }
                }
                let rc: Vec<Option<usize>> =
                    handles.iter().map(|hp| hp.as_ref().map(|x| x.0)).collect();
                let t = groups.len();
                groups.push(copy_groups(gd));
                clos.push(None);
                descents.push((r, t, rc, Vec::new()));
                if let Some(d) = out.get_mut(r) {
                    d.uses.push(t);
                }
                EmbedInstr::Copy { dst, src: t }
            }
            [first, ..] => {
                // A new parameter points into a local that exists at the
                // entry: else no start state has it.
                if gd.iter().any(|g| started.contains(&g.root)) {
                    // With `Retry::late`, a copy whose groups have roots
                    // that start after the node: a choice of borrows of
                    // the groups right before the first node that can
                    // read or change the value (`late_borrows`).
                    let Some((x, first_borrow, rest)) = late
                        .filter(|_| copy)
                        .and_then(|own| late_borrows(out, r, dst, gd, own))
                    else {
                        return Err(NOT_AT_ENTRY);
                    };
                    let k = out.len();
                    insert_before(out, x, first_borrow);
                    for instr in rest {
                        alts.push((k, instr));
                    }
                    if let Some(d) = out.get_mut(r) {
                        d.instr = EmbedInstr::Nop;
                    }
                    continue;
                }
                // The copy of the frame that a callee runs (`frames`), with
                // groups whose roots are the roots of parameters: the callee
                // made the references of the frame from what it got, so the
                // new value is a choice of borrows at each depth below each
                // group, from the parameter (`descend`, `base_chain`). The
                // check needs the parameter bound and valid at the node.
                let bases: Vec<Option<usize>> = gd
                    .iter()
                    .map(|g| {
                        params.iter().copied().find(|&b| {
                            clos.get(b).is_some_and(Option::is_none)
                                && groups.get(b).is_some_and(|bg| {
                                    matches!(bg.as_slice(), [x] if x.root == g.root && x.path.is_empty() && !x.wild)
                                })
                        })
                    })
                    .collect();
                if frames.contains(&call) && bases.iter().all(Option::is_some) {
                    let rc = vec![None; gd.len()];
                    let all = copy_groups(gd);
                    let t = groups.len();
                    groups.push(all);
                    clos.push(None);
                    descents.push((r, t, rc, bases));
                    if let Some(d) = out.get_mut(r) {
                        d.uses.push(t);
                        d.instr = EmbedInstr::Copy { dst, src: t };
                    }
                    continue;
                }
                let t = groups.len();
                probe.push((r, dst, first.root, first.path.clone()));
                groups.push(copy_groups(gd));
                clos.push(None);
                params.push(t);
                if let Some(e) = out.first_mut() {
                    e.kill.push(t);
                }
                if let Some(d) = out.get_mut(r) {
                    d.uses.push(t);
                }
                match loads.iter().find(|&&(m, _)| m == call) {
                    Some(&(_, src)) => EmbedInstr::Load { dst, src, held: t },
                    None => EmbedInstr::Copy { dst, src: t },
                }
            }
            [] => return Err("no group"),
        };
        if let Some(d) = out.get_mut(r) {
            d.instr = new;
        }
    }
    for (r, instr) in alts {
        branch_borrows(out, r, instr);
    }
    let descended = !descents.is_empty();
    // A handle place that a descent keeps is a wildcard group: it stands
    // for each group at or below it, so the mirror is only stricter.
    for hg in wide_handles.iter().flatten() {
        for g in groups.iter_mut().flatten() {
            if !g.wild && g.root == hg.root && g.path == hg.path {
                g.wild = true;
            }
        }
    }
    for (r, t, rc, bases) in descents {
        descend(out, (groups, clos), r, (t, &rc, &bases), through);
    }
    Ok((probe, descended))
}

/// The late binding of the copy at node `r` into `dst` with the groups
/// `gd` (`Retry::late`), when the root of each group starts after `r`. At
/// `r` the value cannot point into a local that does not exist, so each
/// reference into these groups comes into the value later, through a
/// change of the local of `dst`. The walk from `r` follows the only
/// successor of each node. It stops at the first node that uses or kills
/// `dst`, that borrows, starts or ends the root of the local of `dst`
/// (`own`), or that has `gen` facts. Each node before it must be a `Nop`,
/// an `Alloc` or a `Free`. Each root of `gd` must start on the walk (and
/// not end again). Then the binding is a choice of borrows of the groups
/// right before that node: it is not later than a change that can store a
/// reference into the value.
///
/// Gives the node, the first borrow and the other borrows. `None` if a
/// group is a wildcard group, the walk meets another node, a node with no
/// successor or with more than one, or a root does not start.
fn late_borrows(
    out: &[EmbedNode],
    r: usize,
    dst: usize,
    gd: &[EmbedGroup],
    own: &dyn Fn(usize) -> Option<usize>,
) -> Option<(usize, EmbedInstr, Vec<EmbedInstr>)> {
    if gd.iter().any(|g| g.wild) {
        return None;
    }
    let home = own(dst)?;
    let mut started: BTreeSet<usize> = BTreeSet::new();
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    let mut k = match out.get(r)?.succs.as_slice() {
        [s] => *s,
        _ => return None,
    };
    loop {
        if !seen.insert(k) {
            return None;
        }
        let d = out.get(k)?;
        let touches = match d.instr {
            EmbedInstr::Borrow { x, .. }
            | EmbedInstr::BorrowPath { x, .. }
            | EmbedInstr::Alloc { x }
            | EmbedInstr::Free { x } => x == home,
            _ => false,
        };
        if touches || d.uses.contains(&dst) || d.kill.contains(&dst) || !d.gen.is_empty() {
            break;
        }
        match d.instr {
            EmbedInstr::Alloc { x } => {
                started.insert(x);
            }
            EmbedInstr::Free { x } => {
                if started.contains(&x) || gd.iter().any(|g| g.root == x) {
                    return None;
                }
            }
            EmbedInstr::Nop => {}
            _ => return None,
        }
        k = match d.succs.as_slice() {
            [s] => *s,
            _ => return None,
        };
    }
    if !gd.iter().all(|g| started.contains(&g.root)) {
        return None;
    }
    let mut bs = gd.iter().map(|g| borrow_of(dst, g.root, g.path.clone()));
    let first = bs.next()?;
    Some((k, first, bs.collect()))
}

/// The labels of the mirror `out` with the groups `groups`: each label of
/// a group path, of a `BorrowPath` and of a `Child`, and one more label
/// that no group has. A route below a wildcard group goes through these
/// child groups.
fn all_labels(out: &[EmbedNode], groups: &[Vec<EmbedGroup>]) -> Vec<u32> {
    let mut ls: BTreeSet<u32> = groups
        .iter()
        .flatten()
        .flat_map(|g| g.path.iter().copied())
        .collect();
    for d in out {
        match &d.instr {
            EmbedInstr::BorrowPath { path, .. } => ls.extend(path.iter().copied()),
            EmbedInstr::Child { label, .. } => {
                ls.insert(*label);
            }
            _ => {}
        }
    }
    let other = ls.last().map_or(0, |&l| l.saturating_add(1));
    ls.insert(other);
    ls.into_iter().collect()
}

/// Puts the binding of the new reference `t` before the `Ret` node `r`
/// (`fresh_results`): a choice of one path for each group of `t`, after
/// each edge into `r`. A group that is not a wildcard group is a borrow of
/// it. A wildcard group is a borrow of its base into a new reference `u`,
/// then a loop that goes one child group down (`u2 = &(*u).l`, `u = copy
/// u2`, for each label `l` of the mirror) or out (`t = copy u`). So a run
/// can give `t` each group at or below the base, at each depth. The callee
/// gives a reference that is valid when it returns, into a group of the
/// result, so a borrow at the `Ret` node stands for it (as for a result
/// with one group). The first successor of each new node is on a path to
/// `r` with no loop: `ir_refine` follows the first successors.
///
/// `rc` gives, for each group of the result, the handle `h` if the group is
/// a group of the `rc` group root of `h` and the handle place `h.*` is a
/// group of the result too. Then the borrow of the group is a `BorrowPath`
/// through the handle (B1rc), and the node goes to `through`: the handle
/// must be live there (`handle_nodes`). For a wildcard group, the handle
/// place of `t` is a wildcard group (`fresh_results`), and `u` and `u2`
/// have it too: the borrow is a reference of the handle, and each child
/// group keeps it.
fn descend(
    out: &mut Vec<EmbedNode>,
    (groups, clos): (&mut Vec<Vec<EmbedGroup>>, &mut Vec<VarKind>),
    r: usize,
    (t, rc, bases): (usize, &[Option<usize>], &[Option<usize>]),
    through: &mut RcBorrows,
) {
    let labels = all_labels(out, groups);
    // The nodes that stand for a borrow from a base variable: the node,
    // the base, the group and the variable that the chain binds, and the
    // next node (`base_chain`).
    let mut chains: Vec<(usize, usize, EmbedGroup, usize, usize)> = Vec::new();
    let all = groups.get(t).map(|g| copy_groups(g)).unwrap_or_default();
    // Each edge into `r` goes to the first new node.
    let first = out.len();
    for d in out.iter_mut() {
        for x in &mut d.succs {
            if *x == r {
                *x = first;
            }
        }
    }
    let node =
        |instr: EmbedInstr, succs: Vec<usize>, kill: Vec<usize>, uses: Vec<usize>| EmbedNode {
            instr,
            succs,
            kill,
            uses,
            gen: Vec::new(),
        };
    // The borrow of the group at `path` of root `x` into `dst`: through
    // the handle `h`, a `BorrowPath` (`ir_rc::rc_ok`).
    let borrow = |dst: usize, x: usize, path: Vec<u32>, h: Option<usize>| match h {
        Some(_) => EmbedInstr::BorrowPath { dst, x, path },
        None => borrow_of(dst, x, path),
    };
    // The choice: a `Nop` with an edge to the start of each path.
    let fork = out.len();
    out.push(node(EmbedInstr::Nop, Vec::new(), Vec::new(), Vec::new()));
    let mut starts = Vec::new();
    for (i, g) in all.iter().enumerate().take(rc.len()) {
        let h = rc.get(i).copied().flatten();
        if let Some(h) = h {
            through.push((out.len(), h));
        }
        let base = bases.get(i).copied().flatten().filter(|_| h.is_none());
        if !g.wild {
            starts.push(out.len());
            if let Some(b) = base {
                chains.push((out.len(), b, copy_group(g), t, r));
                out.push(node(EmbedInstr::Nop, Vec::new(), Vec::new(), Vec::new()));
                continue;
            }
            out.push(node(
                borrow(t, g.root, g.path.clone(), h),
                vec![r],
                vec![t],
                Vec::new(),
            ));
            continue;
        }
        // Through a handle: the wildcard group of the handle place too.
        let hw = h.and_then(|h| all.iter().find(|w| w.wild && w.root == h));
        let one = || {
            let mut gs = copy_groups(std::slice::from_ref(g));
            gs.extend(
                hw.map(|w| copy_groups(std::slice::from_ref(w)))
                    .unwrap_or_default(),
            );
            vec![gs]
        };
        let u = groups.len();
        groups.extend(one());
        clos.push(None);
        let u2 = groups.len();
        groups.extend(one());
        clos.push(None);
        let b = out.len();
        let head = b + 1;
        let exit = b + 2;
        starts.push(b);
        if let Some(base) = base {
            chains.push((b, base, copy_group(g), u, head));
            out.push(node(EmbedInstr::Nop, Vec::new(), Vec::new(), Vec::new()));
        } else {
            out.push(node(
                borrow(u, g.root, g.path.clone(), h),
                vec![head],
                vec![u],
                Vec::new(),
            ));
        }
        out.push(node(EmbedInstr::Nop, vec![exit], Vec::new(), Vec::new()));
        out.push(node(
            EmbedInstr::Copy { dst: t, src: u },
            vec![r],
            vec![t],
            vec![u],
        ));
        for &l in &labels {
            let c = out.len();
            out.push(node(
                EmbedInstr::Child {
                    dst: u2,
                    src: u,
                    label: l,
                },
                vec![c + 1],
                vec![u2],
                vec![u],
            ));
            out.push(node(
                EmbedInstr::Copy { dst: u, src: u2 },
                vec![head],
                vec![u],
                vec![u2],
            ));
            if let Some(h) = out.get_mut(head) {
                h.succs.push(c);
            }
        }
    }
    if let Some(f) = out.get_mut(fork) {
        f.succs = starts;
    }
    for (at, base, g, dst, next) in chains {
        let start = base_chain(out, (groups, clos), (base, &g), (dst, next));
        if let Some(d) = out.get_mut(at) {
            d.succs = vec![start];
        }
    }
}

/// A copy of the group `g`.
fn copy_group(g: &EmbedGroup) -> EmbedGroup {
    EmbedGroup {
        root: g.root,
        path: g.path.clone(),
        wild: g.wild,
    }
}

/// Puts new nodes into `out` that give `dst` a reference into the group of
/// `g` (its root and path, not as a wildcard group) from the variable
/// `base`, whose one group is the root of `g`: a `Copy` for an empty path,
/// else a `Child` for each label of the path, through a new variable for
/// each group above `g`. The last node goes to `next`. Gives the first new
/// node. The borrow is from a variable that is bound at the node, so the
/// check of the mirror needs `base` there and valid (`descend`).
fn base_chain(
    out: &mut Vec<EmbedNode>,
    (groups, clos): (&mut Vec<Vec<EmbedGroup>>, &mut Vec<VarKind>),
    (base, g): (usize, &EmbedGroup),
    (dst, next): (usize, usize),
) -> usize {
    let start = out.len();
    let node = |instr: EmbedInstr, succs: Vec<usize>, kill: usize, src: usize| EmbedNode {
        instr,
        succs,
        kill: vec![kill],
        uses: vec![src],
        gen: Vec::new(),
    };
    if g.path.is_empty() {
        out.push(node(
            EmbedInstr::Copy { dst, src: base },
            vec![next],
            dst,
            base,
        ));
        return start;
    }
    let mut cur = base;
    for (j, &label) in g.path.iter().enumerate() {
        let last = j + 1 == g.path.len();
        let target = if last {
            dst
        } else {
            let v = groups.len();
            groups.push(vec![EmbedGroup {
                root: g.root,
                path: g.path.iter().take(j + 1).copied().collect(),
                wild: false,
            }]);
            clos.push(None);
            v
        };
        let succ = if last { next } else { out.len() + 1 };
        out.push(node(
            EmbedInstr::Child {
                dst: target,
                src: cur,
                label,
            },
            vec![succ],
            target,
            cur,
        ));
        cur = target;
    }
    start
}

/// Puts a new node with instruction `instr` (a borrow of the result of the
/// node `r`) next to node `r`: each edge into `r` also goes to the new node,
/// and the new node goes to each successor of `r`, with the facts of `r`. So
/// a run takes `r` or the new node: the borrow of one group of the result
/// or the borrow of another. The callee gives a reference into one group of
/// the result, and a B1 borrow points to each allocation of its group.
fn branch_borrows(out: &mut Vec<EmbedNode>, r: usize, instr: EmbedInstr) {
    let k = out.len();
    for d in out.iter_mut() {
        if d.succs.contains(&r) {
            d.succs.push(k);
        }
    }
    let Some(d) = out.get(r) else {
        return;
    };
    let node = EmbedNode {
        instr,
        succs: d.succs.clone(),
        kill: d.kill.clone(),
        uses: d.uses.clone(),
        gen: d.gen.clone(),
    };
    out.push(node);
}

/// With [`Retry::merge`], each maker of a closure family captures the
/// references of all the makers of the family. A maker that runs before
/// the binding of such a reference (`let x: fn() = || print(0)`, then
/// `if d { x = || print(v[0]) }`) captures a reference that can be unbound
/// there. If the reference has one binding in the mirror, and the binding
/// is a borrow of a local or a copy of a reference, a new node right
/// before the maker does that binding again. A closure value with more
/// captured references is only stricter.
///
/// The new node kills the reference, a mapped variable: `ir_refine::refines`
/// permits it only where the facts have the reference valid. The caller
/// uses the mirror only if `embed_errors` and `accepts` hold for it (a
/// source that is not bound at the new node is an error of the check).
///
/// With `late` (a second pass after `fresh_results`, which gives the `Ret`
/// nodes of the results their borrows and copies), a new copy whose source
/// is not bound there gets a new node for the source too, at most
/// [`MERGED_ROUNDS`] times.
fn bind_merged_caps(
    out: &mut Vec<EmbedNode>,
    ends: &[(usize, usize)],
    params: &[usize],
    late: Option<usize>,
) {
    // The pairs of a node and a reference that it reads: first each
    // captured reference of each maker, then (with `late`) the source of
    // each new copy: a copy of a node from index `late` on (a node that no
    // fact node has), and each copy that a round adds.
    let mut todo: Vec<(usize, usize)> = Vec::new();
    for (n, d) in out.iter().enumerate() {
        match &d.instr {
            EmbedInstr::MkClosure { caps, .. } => todo.extend(caps.iter().map(|&(r, _)| (n, r))),
            EmbedInstr::Copy { src, .. } if late.is_some_and(|f| n >= f) => todo.push((n, *src)),
            _ => {}
        }
    }
    let rounds = if late.is_some() { MERGED_ROUNDS } else { 1 };
    for _ in 0..rounds {
        let mut adds: Vec<(usize, EmbedInstr)> = Vec::new();
        for &(n, r) in &todo {
            if !unbound_at(out, ends, params, r)
                .get(n)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            let bs: Vec<&EmbedInstr> = out
                .iter()
                .map(|x| &x.instr)
                .filter(|i| binds(i, r))
                .collect();
            let instr = match bs.as_slice() {
                [EmbedInstr::Borrow { dst, x }] => EmbedInstr::Borrow { dst: *dst, x: *x },
                [EmbedInstr::BorrowPath { dst, x, path }] => EmbedInstr::BorrowPath {
                    dst: *dst,
                    x: *x,
                    path: path.clone(),
                },
                [EmbedInstr::Copy { dst, src }] => EmbedInstr::Copy {
                    dst: *dst,
                    src: *src,
                },
                _ => continue,
            };
            adds.push((n, instr));
        }
        todo.clear();
        for (n, instr) in adds {
            let k = out.len();
            let copy = match instr {
                EmbedInstr::Copy { dst, src } => Some((dst, src)),
                _ => None,
            };
            insert_before(out, n, instr);
            if let (Some((dst, src)), Some(x)) = (copy, out.get_mut(k)) {
                x.kill = vec![dst];
                x.uses = vec![src];
                todo.push((k, src));
            }
        }
        if todo.is_empty() {
            break;
        }
    }
}

/// With [`Retry::merge`], after [`bind_merged_caps`]: a captured reference
/// `r` of a maker that is not bound at the maker (it has more than one
/// binding in the mirror) gets a new parameter `p` with the groups of `r`,
/// and a new node right before the maker copies `p` into `r`. A parameter
/// starts in each group of its set (B1m), so it must be valid from the
/// entry to the maker: that is stricter than the facts. The new node kills
/// `r`, a mapped variable: `ir_refine::refines` permits it only where the
/// facts have `r` valid. The caller uses the mirror only if `embed_errors`
/// and `accepts` hold for it.
fn merged_params(
    out: &mut Vec<EmbedNode>,
    (groups, clos, params): (
        &mut Vec<Vec<EmbedGroup>>,
        &mut Vec<VarKind>,
        &mut Vec<usize>,
    ),
    ends: &[(usize, usize)],
) {
    let mut todo: Vec<(usize, usize)> = Vec::new();
    for (n, d) in out.iter().enumerate() {
        if let EmbedInstr::MkClosure { caps, .. } = &d.instr {
            for &(r, _) in caps {
                let unbound = unbound_at(out, ends, params, r)
                    .get(n)
                    .copied()
                    .unwrap_or(false);
                if unbound && !todo.contains(&(n, r)) {
                    todo.push((n, r));
                }
            }
        }
    }
    for (n, r) in todo {
        let Some(g) = groups.get(r).map(|g| copy_groups(g)) else {
            continue;
        };
        if g.is_empty() {
            continue;
        }
        let p = groups.len();
        groups.push(g);
        clos.push(None);
        params.push(p);
        let k = out.len();
        insert_before(out, n, EmbedInstr::Copy { dst: r, src: p });
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![r];
            x.uses = vec![p];
        }
    }
}

/// The most rounds of [`bind_merged_caps`] after the results
/// (`fresh_results`): a new copy can read a reference that is not bound
/// there either.
const MERGED_ROUNDS: usize = 4;

/// The reference variable that the instruction binds ([`binds_var`]).
const fn bound_var(i: &EmbedInstr) -> Option<usize> {
    match *i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Load { dst, .. } => Some(dst),
        _ => None,
    }
}

/// The instruction gives `v` a new value (`spec_binds` of `ir_embed`).
const fn binds(i: &EmbedInstr, v: usize) -> bool {
    match *i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::CopyClo { dst, .. }
        | EmbedInstr::JoinClo { dst, .. }
        | EmbedInstr::Load { dst, .. } => dst == v,
        EmbedInstr::MkClosure { clo, .. } => clo == v,
        _ => false,
    }
}

/// True if no node of the mirror `out` uses variable `v` after an end
/// `(n, v)` of `ends` (a kill that binds nothing) on a path with no binding
/// of `v`. The walk starts at the successors of `n` and stops at a node that
/// binds `v`. A use in the facts counts, so this is at least as strict as
/// the `unb` of the check (`spec_bound_ok`), which reads the uses of the
/// instructions.
fn ends_unread(out: &[EmbedNode], ends: &[(usize, usize)]) -> bool {
    ends_unread_but(out, ends, &BTreeSet::new())
}

/// [`ends_unread`], but a use `(m, v)` of `skip` does not count: the node
/// `m` uses `v` in the facts only, and its instruction reads a copy of the
/// version that is bound (`part_joins`).
fn ends_unread_but(
    out: &[EmbedNode],
    ends: &[(usize, usize)],
    skip: &BTreeSet<(usize, usize)>,
) -> bool {
    for &(n, v) in ends {
        let mut seen = vec![false; out.len()];
        let mut work: Vec<usize> = out.get(n).map_or_else(Vec::new, |d| d.succs.clone());
        while let Some(m) = work.pop() {
            match seen.get_mut(m) {
                Some(s) if !*s => *s = true,
                _ => continue,
            }
            let Some(d) = out.get(m) else {
                return false;
            };
            if d.uses.contains(&v) && !skip.contains(&(m, v)) {
                return false;
            }
            if !binds(&d.instr, v) {
                work.extend(d.succs.iter().copied());
            }
        }
    }
    true
}

/// The most nodes of the region before a join of versions (`part_joins`).
const JOIN_REGION: usize = 64;

/// A use of more than one version of one part at one node: the node of the
/// mirror, the versions (variables of the mirror), and the edges where the
/// mirror copies the bound version into the new variable: the source, the
/// target and the version.
struct PartJoin {
    node: usize,
    members: Vec<usize>,
    edges: Vec<(usize, usize, usize)>,
}
/// The reference variables that an instruction reads, when the glue can
/// give the instruction another variable for them (`apply_join`). For a
/// maker, the captured references: the closure kinds then capture the
/// join too.
fn join_operands(i: &EmbedInstr) -> Vec<usize> {
    match i {
        EmbedInstr::Call { args } => args.iter().map(|a| a.0).collect(),
        EmbedInstr::Read { src } | EmbedInstr::Write { src } => vec![*src],
        EmbedInstr::MkClosure { caps, .. } => caps.iter().map(|a| a.0).collect(),
        _ => Vec::new(),
    }
}

/// The nodes of the mirror `out` where `v` can be unbound (the `unb` of
/// `ir_embed::spec_bound_ok`): the entry if `v` is not a parameter, each
/// node that ends `v`, and each successor of such a node that does not bind
/// `v`.
fn unbound_at(out: &[EmbedNode], ends: &[(usize, usize)], params: &[usize], v: usize) -> Vec<bool> {
    let mut unb = vec![false; out.len()];
    let mut work: Vec<usize> = ends.iter().filter(|e| e.1 == v).map(|e| e.0).collect();
    if !params.contains(&v) {
        work.push(0);
    }
    while let Some(n) = work.pop() {
        match unb.get_mut(n) {
            Some(u) if !*u => *u = true,
            _ => continue,
        }
        if let Some(d) = out.get(n) {
            if !binds(&d.instr, v) {
                work.extend(d.succs.iter().copied());
            }
        }
    }
    unb
}

/// A node of the mirror `out` reads `v` on a path from the entry with no
/// binding of `v` before the node: `v` must be a parameter, else the check
/// of the embedding finds an `Unbound` error at that node.
fn read_before_bound(out: &[EmbedNode], v: usize) -> bool {
    let unb = unbound_at(out, &[], &[], v);
    out.iter()
        .zip(&unb)
        .any(|(d, &u)| u && reads_var(&d.instr, v))
}

/// The uses of more than one version of one part at one node of the mirror
/// `out`. The facts give each version of a part (a place below a local,
/// with a variable of its own, `part_of`) a variable, and they end each
/// version that is not current at each node. At a join of two paths that
/// give the part different versions, the node uses each version, but only
/// one is bound on each path. A join is taken only when, on each edge into
/// the node, exactly one of the versions that the instruction reads is
/// bound: that is the current value of the part on that edge.
fn part_joins(
    out: &[EmbedNode],
    ends: &[(usize, usize)],
    params: &[usize],
    part: &dyn Fn(usize) -> Option<(crate::analysis::Key, Vec<crate::analysis::PathStep>)>,
) -> Vec<PartJoin> {
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); out.len()];
    for (p, d) in out.iter().enumerate() {
        for &q in &d.succs {
            if let Some(ps) = preds.get_mut(q) {
                if !ps.contains(&p) {
                    ps.push(p);
                }
            }
        }
    }
    let mut unb: BTreeMap<usize, Vec<bool>> = BTreeMap::new();
    let mut joins: Vec<PartJoin> = Vec::new();
    for (n, d) in out.iter().enumerate() {
        let ops = join_operands(&d.instr);
        let mut by_part: Vec<(_, Vec<usize>)> = Vec::new();
        for v in ops {
            let Some(pk) = part(v) else { continue };
            match by_part.iter_mut().find(|(k, _)| *k == pk) {
                Some((_, vs)) => {
                    if !vs.contains(&v) {
                        vs.push(v);
                    }
                }
                None => by_part.push((pk, vec![v])),
            }
        }
        for (_, members) in by_part {
            if members.len() < 2 || n == 0 {
                continue;
            }
            for &v in &members {
                unb.entry(v)
                    .or_insert_with(|| unbound_at(out, ends, params, v));
            }
            // The versions that are bound at the exit of node `p`.
            let bound = |p: usize| -> Vec<usize> {
                members
                    .iter()
                    .copied()
                    .filter(|v| {
                        out.get(p).is_some_and(|dp| binds(&dp.instr, *v))
                            || !unb.get(v).and_then(|u| u.get(p)).copied().unwrap_or(true)
                    })
                    .collect()
            };
            // The region before the node where more than one version can
            // be bound: the copies go on the edges into it.
            let mut region = vec![n];
            let mut work = vec![n];
            let mut edges = Vec::new();
            let mut ok = true;
            while let Some(q) = work.pop() {
                for &p in preds.get(q).map_or(&[][..], Vec::as_slice) {
                    if region.contains(&p) {
                        continue;
                    }
                    if let [v] = bound(p).as_slice() {
                        edges.push((p, q, *v));
                        continue;
                    }
                    let touches = out.get(p).is_none_or(|dp| {
                        members
                            .iter()
                            .any(|&v| binds(&dp.instr, v) || ends.contains(&(p, v)))
                    });
                    if p == 0 || touches || region.len() >= JOIN_REGION {
                        ok = false;
                    } else {
                        region.push(p);
                        work.push(p);
                    }
                }
                if !ok {
                    break;
                }
            }
            if ok && !edges.is_empty() {
                joins.push(PartJoin {
                    node: n,
                    members,
                    edges,
                });
            }
        }
    }
    joins
}

/// Gives the join `j` the new variable `x`: a `Copy` into `x` of the bound
/// version on each edge into the node, and the instruction of the node
/// reads `x` in place of the versions. The node keeps the uses of the
/// versions in its facts.
///
/// Two joins can have the same edge `p -> q`. `tails` keeps, for each
/// edge, the last node of its chain of copies. The next copy goes after
/// that node, so the edge becomes `p -> copy1 -> copy2 -> q`.
fn apply_join(
    out: &mut Vec<EmbedNode>,
    j: &PartJoin,
    x: usize,
    tails: &mut BTreeMap<(usize, usize), usize>,
) {
    for &(p, q, src) in &j.edges {
        let k = out.len();
        let tail = tails.get(&(p, q)).copied().unwrap_or(p);
        if let Some(d) = out.get_mut(tail) {
            for s in &mut d.succs {
                if *s == q {
                    *s = k;
                }
            }
        }
        tails.insert((p, q), k);
        out.push(EmbedNode {
            instr: EmbedInstr::Copy { dst: x, src },
            succs: vec![q],
            kill: vec![x],
            uses: vec![src],
            gen: Vec::new(),
        });
    }
    if let Some(d) = out.get_mut(j.node) {
        match &mut d.instr {
            EmbedInstr::Call { args: list } | EmbedInstr::MkClosure { caps: list, .. } => {
                *list = joined_list(list, j, x);
            }
            EmbedInstr::Read { src } | EmbedInstr::Write { src } if j.members.contains(src) => {
                *src = x;
            }
            _ => {}
        }
        if !d.uses.contains(&x) {
            d.uses.push(x);
        }
    }
}

/// The binding of the scope capability at the `Main` node of a `scope`
/// (`templates::scope_main`). When the capability is a loan of the scope
/// (`tasks::scope_cap_value`), its facts are the facts of a borrow of the
/// root of the capability local of the scope body. So it gets the
/// instruction of the borrow `&s` of that local, with the scope body.
/// `None` for each other terminator.
fn scope_binding(
    p: &weft_ir::Program,
    c: &Component,
    key: NodeKey,
    cands: &[usize],
    view: &VarView<'_>,
) -> Result<Option<(Binding, BodyId)>, Out> {
    let Some(TermKind::Scope { scope, .. }) = p
        .bodies
        .get(key.body.index())
        .and_then(|b| b.blocks.get(key.block.index()))
        .map(|blk| &blk.term.kind)
    else {
        return Ok(None);
    };
    let Some(sb) = p.scopes.get(scope.index()).map(|d| d.body) else {
        return Ok(None);
    };
    let Some(cap) = p.bodies.get(sb.index()).and_then(|b| {
        b.locals
            .iter()
            .position(|d| d.kind == weft_ir::LocalKind::ScopeCap)
            .and_then(|i| u32::try_from(i).ok())
    }) else {
        return Ok(None);
    };
    let owner = own(p, sb, LocalId(cap));
    let dsts: Vec<usize> = cands
        .iter()
        .copied()
        .filter(|&d| (view.local)(d) == Some(owner))
        .collect();
    let whole = Place {
        local: LocalId(cap),
        proj: Vec::new(),
    };
    Ok(ref_binding(p, c, (sb, &whole), &dsts, view)?.map(|(d, i, _)| ((d, i), sb)))
}

/// The iterator local and the element local of the `IterNext` terminator
/// with key `key` (`templates::iter_next`). The element of an iterator over
/// a buffer is a reference into the elements that the iterator points
/// into, so the node is a copy of the iterator into the element local
/// ([`from_source`] with no steps). An element that is a scalar, or a
/// reference that an element holds, has other places: no copy fits it.
/// `None` for each other terminator, and for places that are not whole
/// locals.
fn next_binding(
    p: &weft_ir::Program,
    key: NodeKey,
) -> Option<((BodyId, LocalId), (BodyId, LocalId))> {
    if key.at != TERM {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::IterNext { iter, dest, .. } if iter.proj.is_empty() && dest.proj.is_empty() => {
            Some((own(p, key.body, iter.local), own(p, key.body, dest.local)))
        }
        _ => None,
    }
}

/// The new reference `t` of a call that changes place `m` of a local in
/// place (a mutable place argument, such as `v.push(1)` on a local `v`):
/// a `Borrow` of the local, or a `BorrowPath` to the group of `m`, and its
/// group. The call then has `t` as a mutable argument. This is the meaning
/// of a mutable place argument: the call gets a new reference to the place.
///
/// # Errors
///
/// The place is not a group path, or its root is not the root of a local.
fn temp_borrow(
    t: usize,
    m: PlaceId,
    mut_groups: &BTreeMap<PlaceId, Result<EmbedGroup, Out>>,
    local_roots: &BTreeSet<usize>,
) -> Result<(EmbedInstr, EmbedGroup), Out> {
    const WHY: Out = "a change of a place with no reference to it";
    let g = match mut_groups.get(&m) {
        Some(Ok(g)) => EmbedGroup {
            root: g.root,
            path: g.path.clone(),
            wild: false,
        },
        _ => return Err(WHY),
    };
    if !local_roots.contains(&g.root) {
        return Err(WHY);
    }
    let instr = if g.path.is_empty() {
        EmbedInstr::Borrow { dst: t, x: g.root }
    } else {
        EmbedInstr::BorrowPath {
            dst: t,
            x: g.root,
            path: g.path.clone(),
        }
    };
    Ok((instr, g))
}

/// The references that the frame of a callee holds across a `multi` row.
/// The callee suspends, and the frame of the call stays in the
/// continuation with its references. The facts rebind them at the `Ret`
/// node of the call: from there on, a change of their places invalidates
/// them. A re-entry of the copied frame (its `Copy` node) reads them.
///
/// The mirror has one variable for the references that the `Ret` node
/// binds this way (each other one is the same mirror variable: its uses,
/// kills and `gen` facts go to it), with the groups of all of them. The
/// `Ret` node, a `Nop`, binds it with a new borrow of one of its groups
/// (`Borrow` or `BorrowPath`, a wildcard group at its base). A wildcard
/// group at a handle local (`b..`: the frame got the handle by reference)
/// is the dependency on the handle: in B1rc, the group of its handle place
/// `h.*`. A borrow of an `rc` group root is not a borrow of B1rc, so a
/// reference with only such groups stays an end.
///
/// If the facts kill the variables again at the `FrameEnd` node of the
/// call, that node binds them ([`last_kill_of_call`]).
///
/// Gives the variables that the mirror binds here, each with its new
/// groups, and the merged variables with the variable that stands for
/// them. The caller then needs the check of the embedding and `accepts`.
fn frame_binds<'g>(
    out: &mut [EmbedNode],
    ends: &mut Vec<(usize, usize)>,
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
    (rc_roots, handle_places): (&BTreeSet<usize>, &BTreeMap<usize, EmbedGroup>),
    through: Option<Through<'_>>,
) -> FrameBinds {
    let mut res = FrameBinds::default();
    let rets: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter(|(_, g)| keys.get(g).is_some_and(|k| k.phase == Phase::Ret))
        .map(|(n, _)| n)
        .collect();
    for n in rets {
        if !matches!(out.get(n).map(|d| &d.instr), Some(EmbedInstr::Nop)) {
            continue;
        }
        let mut read: Vec<usize> = ends
            .iter()
            .filter(|&&(m, v)| m == n && !ends_unread(out, &[(m, v)]))
            .map(|&(_, v)| v)
            .collect();
        // A variable with only groups of `rc` group roots (a version of a
        // slot in an `rc` object, `Retry::handles`) that a later node kills
        // again: that later kill binds it, so this node does not.
        if through.is_some() {
            let first = last_kill_of_call(out, ends, (keys, nodes), n, &read);
            let rc_only = |v: usize| {
                group_of(v).is_some_and(|gs| {
                    !gs.is_empty() && gs.iter().all(|g| rc_roots.contains(&g.root))
                })
            };
            read.retain(|&v| !(rc_only(v) && killed_after(out, first, v)));
        }
        let Some(&rep) = read.first() else {
            continue;
        };
        // The groups of all of them.
        let mut union: Vec<EmbedGroup> = Vec::new();
        for &v in &read {
            for g in group_of(v).unwrap_or(&[]) {
                let g = match handle_places.get(&g.root) {
                    Some(hg) if g.wild && g.path.is_empty() => EmbedGroup {
                        root: hg.root,
                        path: hg.path.clone(),
                        wild: false,
                    },
                    _ => EmbedGroup {
                        root: g.root,
                        path: g.path.clone(),
                        wild: g.wild,
                    },
                };
                if !union
                    .iter()
                    .any(|y| y.root == g.root && y.path == g.path && y.wild == g.wild)
                {
                    union.push(g);
                }
            }
        }
        // The borrow: a group that is not of a handle local or of an `rc`
        // group root.
        let plain = union
            .iter()
            .find(|g| !rc_roots.contains(&g.root) && !handle_places.contains_key(&g.root))
            .or_else(|| union.iter().find(|g| !rc_roots.contains(&g.root)));
        let at_node = last_kill_of_call(out, ends, (keys, nodes), n, &read);
        let instr = match (plain, through) {
            (Some(at), _) => borrow_of(rep, at.root, at.path.clone()),
            // Only groups of `rc` group roots (`Retry::handles`): a borrow
            // through a handle of the root of a group that is not a
            // wildcard group (B1rc), with the group of its handle place.
            (None, Some((handles, in_scope))) => {
                let Some((h, hg, x, path)) =
                    rc_bind(out, &union, &read, at_node, handles, in_scope)
                else {
                    continue;
                };
                union.push(hg);
                res.rc.push((at_node, h));
                EmbedInstr::BorrowPath { dst: rep, x, path }
            }
            (None, None) => continue,
        };
        for &o in read.iter().skip(1) {
            for d in out.iter_mut() {
                subst_var(d, o, rep);
            }
            res.merged.push((o, rep));
        }
        if let Some(d) = out.get_mut(at_node) {
            d.instr = instr;
        }
        ends.retain(|&(m, w)| !(m == at_node && read.contains(&w)));
        res.bound.push((rep, union));
    }
    res
}

/// The destination of each `Copy` and `Load` gets each group of a handle
/// place (`handle_places`) that the source (the held reference of a load)
/// has (`Retry::handles`). B1rc reads a group of an `rc` group root only
/// with the group of a handle place in the same set (`wit`), so a copy of
/// a reference into an `rc` object keeps the handle. More groups make the
/// copy stricter: a change of the handle invalidates it.
fn handle_copies(
    out: &[EmbedNode],
    groups: &mut [Vec<EmbedGroup>],
    handle_places: &BTreeMap<usize, EmbedGroup>,
) {
    let is_handle = |g: &EmbedGroup| {
        handle_places
            .get(&g.root)
            .is_some_and(|h| h.path == g.path && !g.wild)
    };
    loop {
        let mut changed = false;
        for d in out {
            let (dst, src) = match d.instr {
                EmbedInstr::Copy { dst, src } => (dst, src),
                EmbedInstr::Load { dst, held, .. } => (dst, held),
                _ => continue,
            };
            let add: Vec<EmbedGroup> = groups
                .get(src)
                .into_iter()
                .flatten()
                .filter(|g| is_handle(g))
                .filter(|g| {
                    !groups
                        .get(dst)
                        .is_some_and(|x| x.iter().any(|y| y.root == g.root && y.path == g.path))
                })
                .map(|g| EmbedGroup {
                    root: g.root,
                    path: g.path.clone(),
                    wild: false,
                })
                .collect();
            if let Some(x) = groups.get_mut(dst).filter(|_| !add.is_empty()) {
                x.extend(add);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
}

/// A node after node `at` kills variable `v` (the walk starts at the
/// successors of `at`).
fn killed_after(out: &[EmbedNode], at: usize, v: usize) -> bool {
    let mut seen = vec![false; out.len()];
    let mut work: Vec<usize> = out.get(at).map_or_else(Vec::new, |d| d.succs.clone());
    while let Some(m) = work.pop() {
        match seen.get_mut(m) {
            Some(s) if !*s => *s = true,
            _ => continue,
        }
        let Some(d) = out.get(m) else {
            continue;
        };
        if d.kill.contains(&v) {
            return true;
        }
        work.extend(d.succs.iter().copied());
    }
    false
}

/// The borrow through a handle for [`frame_binds`] (`Retry::handles`):
/// the first group of `union` that is not a wildcard group and whose root is
/// an `rc` group root, and a handle of that root with a group of its handle
/// place, in scope at `at` and at each node that reads a variable of `read`.
/// Gives the handle, the group of its handle place, the group root and the
/// path.
fn rc_bind(
    out: &[EmbedNode],
    union: &[EmbedGroup],
    read: &[usize],
    at: usize,
    handles: &RcHandles,
    in_scope: &dyn Fn(usize, usize) -> bool,
) -> Option<(usize, EmbedGroup, usize, Vec<u32>)> {
    let readers: Vec<usize> = out
        .iter()
        .enumerate()
        .filter(|(_, d)| read.iter().any(|v| d.uses.contains(v)))
        .map(|(m, _)| m)
        .collect();
    for g in union.iter().filter(|g| !g.wild) {
        for (h, hg) in handles.get(&g.root).map_or(&[][..], Vec::as_slice) {
            let Some(hg) = hg else { continue };
            if in_scope(at, *h) && readers.iter().all(|&m| in_scope(m, *h)) {
                let hg = EmbedGroup {
                    root: hg.root,
                    path: hg.path.clone(),
                    wild: false,
                };
                return Some((*h, hg, g.root, g.path.clone()));
            }
        }
    }
    None
}

/// The handles of each `rc` group root: each handle local with its handle
/// place `h.*`.
type RcHandles = BTreeMap<usize, Vec<(usize, Option<EmbedGroup>)>>;

/// The label of the group `h.*` of a handle local `h` with no handle
/// place in the facts (`Retry::handles`). No path of the facts has it.
const HANDLE_LABEL: u32 = u32::MAX;

/// The references through an `Rc` handle that a `Copy` node of a `multi`
/// resume binds again (B1rc). The copy of the frames gives each handle of
/// the frames a new copy, which holds the same object. If a later node
/// reads the one reference that the node ends, and its groups are the
/// handle place `h.*` of a handle `h` and one group below the group root
/// of the object of `h` that is not a wildcard group, then the node is a
/// `BorrowPath` of that group through `h`, as the first borrow. The handle
/// starts again before the node (`reentry_starts`). Gives each such node
/// with its handle.
fn copy_rc_binds<'g>(
    out: &mut [EmbedNode],
    ends: &mut Vec<(usize, usize)>,
    copy_nodes: &[usize],
    is_clo: &dyn Fn(usize) -> bool,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
    (rc_handles, handle_places): (&RcHandles, &BTreeMap<usize, EmbedGroup>),
) -> Vec<(usize, usize)> {
    let mut res = Vec::new();
    for &c in copy_nodes {
        // A call with no arguments touches no reference, as a `Nop`: the
        // `Copy` node of a variable with no mirror variable
        // (`free_aliases`).
        let quiet = out.get(c).is_some_and(|d| match &d.instr {
            EmbedInstr::Nop => true,
            EmbedInstr::Call { args } => args.is_empty(),
            _ => false,
        });
        if !quiet {
            continue;
        }
        let read: Vec<usize> = ends
            .iter()
            .filter(|&&(n, v)| n == c && !is_clo(v) && !ends_unread(out, &[(n, v)]))
            .map(|&(_, v)| v)
            .collect();
        let [v] = read.as_slice() else { continue };
        let v = *v;
        let Some([a, b]) = group_of(v) else { continue };
        let same = |g: &EmbedGroup, h: &EmbedGroup| g.root == h.root && g.path == h.path && !g.wild;
        let found = [(a, b), (b, a)].into_iter().find_map(|(hg, og)| {
            let (&h, _) = handle_places.iter().find(|(_, p)| same(hg, p))?;
            let of_root = rc_handles.get(&og.root)?;
            (!og.wild && !og.path.is_empty() && of_root.iter().any(|(x, _)| *x == h))
                .then(|| (h, og.root, og.path.clone()))
        });
        let Some((h, x, path)) = found else { continue };
        let Some(d) = out.get_mut(c) else { continue };
        d.instr = EmbedInstr::BorrowPath { dst: v, x, path };
        ends.retain(|&(n, w)| !(n == c && w == v));
        res.push((c, h));
    }
    res
}

/// The variables that the node of a borrow ends next to the variable that
/// it binds, when a later node reads them and no node invalidates them
/// (`free`: the facts have no `gen` fact for the variable). The groups of
/// the bound variable must hold each group of the ended one. The mirror
/// then has no variable for them: they leave the facts and the arguments
/// of each node. `ir_refine::refines` permits a variable of the facts with
/// no mirror variable when it has no `gen` fact in the body, and the facts
/// of the checker can never make it invalid. A variable in another operand
/// of an instruction stays. Gives the dropped variables.
///
/// A `Copy` node can also end the variable next to the variable that it
/// binds (`h = t`, after `t = &b.v[0]`, for the shadow variable "`rc`
/// object behind `h`", `handlers::rc_shadows`). The same rule applies: the
/// groups of the destination must hold each group of the ended variable,
/// and the variable is not the source.
fn free_aliases<'g>(
    out: &mut [EmbedNode],
    ends: &mut Vec<(usize, usize)>,
    is_clo: &dyn Fn(usize) -> bool,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
    free: &dyn Fn(usize) -> bool,
) -> Vec<usize> {
    let has = |gs: &[EmbedGroup], g: &EmbedGroup| {
        gs.iter()
            .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
    };
    // The groups of `dst` hold each group of `v`.
    let holds_all = |dst: usize, v: usize| match (group_of(dst), group_of(v)) {
        (Some(w), Some(gv)) => !gv.is_empty() && gv.iter().all(|g| has(w, g)),
        _ => false,
    };
    let in_args = |d: &EmbedNode, v: usize| match &d.instr {
        EmbedInstr::Call { .. }
        | EmbedInstr::Invoke { .. }
        | EmbedInstr::InvokeRet { .. }
        | EmbedInstr::CallClo { .. }
        | EmbedInstr::Nop
        | EmbedInstr::Alloc { .. }
        | EmbedInstr::Free { .. } => true,
        EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } => *dst != v,
        EmbedInstr::Copy { dst, src } => {
            *dst != v
                && *src != v
                && !d.uses.contains(&v)
                && (!d.kill.contains(&v) || holds_all(*dst, v))
        }
        _ => !d.uses.contains(&v) && !d.kill.contains(&v),
    };
    let cands: Vec<usize> = ends
        .iter()
        .filter(|&&(n, v)| {
            !is_clo(v)
                && free(v)
                && !ends_unread(out, &[(n, v)])
                && out.get(n).is_some_and(|d| match &d.instr {
                    EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } => {
                        *dst != v && holds_all(*dst, v)
                    }
                    EmbedInstr::Copy { dst, src } => *dst != v && *src != v && holds_all(*dst, v),
                    _ => false,
                })
        })
        .map(|&(_, v)| v)
        .collect();
    let mut dropped = Vec::new();
    for v in cands {
        if dropped.contains(&v) || !out.iter().all(|d| in_args(d, v)) {
            continue;
        }
        remove_var(out, v);
        ends.retain(|&(_, x)| x != v);
        dropped.push(v);
    }
    dropped
}

/// Removes variable `v` from the facts and the arguments of each node.
fn remove_var(out: &mut [EmbedNode], v: usize) {
    for d in out.iter_mut() {
        d.kill.retain(|&x| x != v);
        d.uses.retain(|&x| x != v);
        d.gen.retain(|&x| x != v);
        if let EmbedInstr::Call { args }
        | EmbedInstr::Invoke { args, .. }
        | EmbedInstr::CallClo { args, .. } = &mut d.instr
        {
            args.retain(|a| a.0 != v);
        }
    }
}

/// Removes each variable of `vs` that is only in the facts of the nodes and
/// in the arguments of calls, never in another operand of an instruction
/// ([`Retry::unrun`]). Gives the removed variables.
fn drop_vars(out: &mut [EmbedNode], vs: &[usize]) -> Vec<usize> {
    let mut done = Vec::new();
    for &v in vs {
        let only_args = out.iter().all(|d| match &d.instr {
            EmbedInstr::Call { .. }
            | EmbedInstr::Invoke { .. }
            | EmbedInstr::InvokeRet { .. }
            | EmbedInstr::CallClo { .. }
            | EmbedInstr::Nop
            | EmbedInstr::Alloc { .. }
            | EmbedInstr::Free { .. } => true,
            EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } => *dst != v,
            _ => !d.uses.contains(&v) && !d.kill.contains(&v),
        });
        if only_args {
            remove_var(out, v);
            done.push(v);
        }
    }
    done
}

/// `w` is the copy of the frame that holds `h` ([`frame_copy_binds`]).
type FrameHolds<'a> = dyn Fn(usize, usize) -> bool + 'a;

/// The variables of the copied frames whose old value a `Copy` node reads
/// (`handlers::replaced_refs`). A later `resume` runs a copy of the frames
/// of the time of a `multi` operation. When a run after the operation gives
/// the reference `h` a new value, the copy still has the old value. The
/// facts state the old value with a second variable `w`, "the copy of the
/// frame that holds `h`": its places are the places of a version of `h`,
/// the nodes that bind `h` before the operation kill it, and the `Copy`
/// node uses it. No instruction of the mirror binds `w`, so each such kill
/// is an end, and the `Copy` node reads `w` unbound.
///
/// For each end `(n, w)` that a later node reads, where node `n` binds a
/// reference `d` with one instruction and has one successor, a new node
/// right after `n` binds `w` to the same value: the borrow of `n` (a
/// `Borrow` or a `BorrowPath`) with `w` as its destination, a `Copy` of `d`
/// if the groups of `w` cover the groups of `d`, else the instruction of
/// `n` (a `Child` or a `Copy`) with `w` as its destination. The new node
/// kills `w` and uses the source, and node `n` no longer kills `w`. The
/// facts kill `w` at `n`, so `ir_refine::refines` permits the move only
/// where the facts have `w` valid. A node `n` that invalidates `w` in the
/// facts gets no new node. The new node invalidates nothing. The caller
/// uses the mirror only if `embed_errors` and `accepts` hold for it.
///
/// With `versions` (`Retry::part_versions`), two more cases bind (program
/// 387): a binding of `h` from a source with other places is a new borrow
/// of the one group of `w`, and a `Copy` node of more versions of one part
/// binds the version that holds each group of `w`.
///
/// If more versions hold each group of `w`, the `Copy` node binds the
/// version that each `Copy` into `w` reads ([`copied_version`]): `w` is a
/// copy of that version. A read of the version at a node that reads
/// another version of the part too (`joint`, [`joint_reads`]) does not
/// stop the new node: the join of the versions (`part_joins`) reads the
/// version that is bound on each edge into the node.
///
/// Returns true if a node is new.
fn frame_copy_binds<'g>(
    out: &mut Vec<EmbedNode>,
    (ends, joint): (&mut Vec<(usize, usize)>, &JoinedUses),
    (is_frame_copy, holds): (&dyn Fn(usize) -> bool, &FrameHolds<'_>),
    (copy_nodes, versions, idle_frames): (&[usize], bool, bool),
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> bool {
    let read: Vec<(usize, usize)> = ends
        .iter()
        .copied()
        .filter(|&(n, w)| is_frame_copy(w) && !ends_unread(out, &[(n, w)]))
        .collect();
    // Each group of `src`, then `tail`, is a group of `w` (`spec_all_in`).
    let all_in = |w: usize, src: usize, tail: &[u32]| match (group_of(w), group_of(src)) {
        (Some(gw), Some(gs)) => gs.iter().all(|x| {
            let path: Vec<u32> = if x.wild {
                x.path.clone()
            } else {
                x.path.iter().chain(tail).copied().collect()
            };
            gw.iter().any(|y| covers(y, x.root, &path, x.wild))
        }),
        _ => false,
    };
    let has = |w: usize, x: usize, path: &[u32]| {
        group_of(w).is_some_and(|gw| gw.iter().any(|y| covers(y, x, path, false)))
    };
    let mut any = false;
    for (n, w) in read {
        let Some(d) = out.get(n) else { continue };
        let [next] = d.succs[..] else { continue };
        if d.gen.contains(&w) {
            continue;
        }
        // A node that runs no code (a `Nop`, such as the start of the
        // `handle`) where the facts kill `w`: the facts give `w` the places
        // of its one group there. A borrow of that group right after the
        // node states the same: `w` is valid at the `Copy` node only if the
        // group does not change after the node.
        if idle_frames && matches!(d.instr, EmbedInstr::Nop) {
            if let Some([g]) = group_of(w) {
                if !g.wild {
                    let instr = borrow_of(w, g.root, g.path.clone());
                    if let Some(d) = out.get_mut(n) {
                        d.kill.retain(|&x| x != w);
                    }
                    let k = out.len();
                    insert_from(out, &mut Some(vec![n]), next, instr);
                    if let Some(x) = out.get_mut(k) {
                        x.kill = vec![w];
                        x.uses = Vec::new();
                    }
                    ends.retain(|&e| e != (n, w));
                    any = true;
                }
            }
            continue;
        }
        // Only a binding of `h` binds `w`.
        if !bound_var(&d.instr).is_some_and(|h| holds(w, h)) {
            continue;
        }
        // The instruction that binds `w`, and the variable that it reads.
        let bind = match d.instr {
            EmbedInstr::Borrow { dst, x } if dst != w && has(w, x, &[]) => {
                Some((EmbedInstr::Borrow { dst: w, x }, None))
            }
            EmbedInstr::BorrowPath { dst, x, ref path } if dst != w && has(w, x, path) => Some((
                EmbedInstr::BorrowPath {
                    dst: w,
                    x,
                    path: path.clone(),
                },
                None,
            )),
            EmbedInstr::Child { dst, src, .. }
            | EmbedInstr::Copy { dst, src }
            | EmbedInstr::Load { dst, src, .. }
                if dst != w && dst != src && all_in(w, dst, &[]) =>
            {
                Some((EmbedInstr::Copy { dst: w, src: dst }, Some(dst)))
            }
            EmbedInstr::Child { dst, src, label } if dst != w && all_in(w, src, &[label]) => {
                Some((EmbedInstr::Child { dst: w, src, label }, Some(src)))
            }
            EmbedInstr::Copy { dst, src } if dst != w && all_in(w, src, &[]) => {
                Some((EmbedInstr::Copy { dst: w, src }, Some(src)))
            }
            _ => None,
        };
        // With `versions` (`Retry::part_versions`): a binding of `h` whose
        // source has places that `w` does not have (`h = q` before a loop
        // that gives `h` its value at the operation, `h = &z[0]`). The
        // facts kill `w` only at `n`, so `w` is valid at the `Copy` node
        // only if its one group does not change after `n`. A new borrow of
        // that group right after `n` states this: it is invalid at least
        // where the facts have `w` invalid.
        let bind = bind.or_else(|| match group_of(w) {
            Some([g]) if versions && !g.wild => Some((borrow_of(w, g.root, g.path.clone()), None)),
            _ => None,
        });
        let Some((instr, src)) = bind else { continue };
        if let Some(d) = out.get_mut(n) {
            d.kill.retain(|&x| x != w);
        }
        let k = out.len();
        insert_from(out, &mut Some(vec![n]), next, instr);
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![w];
            x.uses = src.into_iter().collect();
        }
        ends.retain(|&e| e != (n, w));
        any = true;
    }
    // The ends of a version `h` of a part that a node after a `Copy` node
    // reads: the copy holds the version of the time of the operation, and
    // its value is the value of `w`, which the `Copy` node uses. A new node
    // right before the `Copy` node copies `w` into `h` (before the new
    // starts of the copied locals, `reentry_starts`). The new node stays
    // only if it binds `h` for each read.
    //
    // With `versions` (`Retry::part_versions`): more versions of one part
    // have the same name, so `w` can hold more than one of them. The copy binds
    // the one version that holds each group of `w`, if a node binds `w`.
    // Each `Copy` node that uses a copy of the frame for `h` gets its new
    // node, and the new nodes stay only if together they bind `h` for each
    // read.
    let mut plan: Vec<(usize, Vec<(usize, usize)>)> = Vec::new();
    for &c in copy_nodes {
        let Some(d) = out.get(c) else { continue };
        let ws: Vec<usize> = d
            .uses
            .iter()
            .copied()
            .filter(|&w| is_frame_copy(w))
            .collect();
        for w in ws {
            let read: BTreeSet<usize> = ends
                .iter()
                .copied()
                .filter(|&(n, h)| holds(w, h) && !ends_unread(out, &[(n, h)]))
                .map(|(_, h)| h)
                .collect();
            let fits: Vec<usize> = read
                .iter()
                .copied()
                .filter(|&h| all_in(h, w, &[]))
                .collect();
            let h = match fits[..] {
                [h] if versions || read.len() == 1 => h,
                _ => match copied_version(out, w, &fits) {
                    Some(h) => h,
                    None => continue,
                },
            };
            let killed = out
                .get(c)
                .is_some_and(|d| d.kill.contains(&h) || d.gen.contains(&h));
            // A copy of the frame that no node binds is not a source: the
            // mirror can have no variable for it (`free_aliases`).
            let bound = !versions || out.iter().any(|d| binds(&d.instr, w));
            if killed || !bound {
                continue;
            }
            match plan.iter_mut().find(|(x, _)| versions && *x == h) {
                Some((_, at)) => at.push((c, w)),
                None => plan.push((h, vec![(c, w)])),
            }
            break;
        }
    }
    for (h, at) in plan {
        let read: Vec<(usize, usize)> = ends
            .iter()
            .copied()
            .filter(|&(n, x)| x == h && !ends_unread(out, &[(n, x)]))
            .collect();
        if read.is_empty() {
            continue;
        }
        let k = out.len();
        for &(c, w) in &at {
            let m = out.len();
            insert_before(out, c, EmbedInstr::Copy { dst: h, src: w });
            if let Some(x) = out.get_mut(m) {
                x.kill = vec![h];
                x.uses = vec![w];
            }
        }
        // Keep the new nodes only if they bind `h` for each read, or if
        // the read is a join of versions (`joint`). Such an end stays an
        // end: the join (`part_joins`) reads the version that is bound.
        if read.iter().all(|&e| ends_unread_but(out, &[e], joint)) {
            ends.retain(|e| !read.contains(e) || !ends_unread(out, &[*e]));
            any = true;
        } else {
            let back: BTreeMap<usize, usize> = at
                .iter()
                .enumerate()
                .map(|(i, &(c, _))| (k + i, c))
                .collect();
            out.truncate(k);
            for d in out.iter_mut() {
                for s in &mut d.succs {
                    if let Some(&c) = back.get(s) {
                        *s = c;
                    }
                }
            }
        }
    }
    any
}

/// The one version of `fits` that each `Copy` into the copy of the frame
/// `w` reads (`Copy { dst: w, src }`), or `None` if there is no such copy
/// or if they read more versions ([`frame_copy_binds`]). A binding of `w`
/// that is not such a copy (a new borrow of a group of `w`) does not
/// count: it does not read a version.
fn copied_version(out: &[EmbedNode], w: usize, fits: &[usize]) -> Option<usize> {
    let mut found = None;
    for d in out {
        if let EmbedInstr::Copy { dst, src } = d.instr {
            if dst == w && fits.contains(&src) {
                if found.is_some_and(|x| x != src) {
                    return None;
                }
                found = Some(src);
            }
        }
    }
    found
}

/// The uses `(n, v)` of the mirror `out` where the instruction of node `n`
/// reads the version `v` of a part together with another version of the
/// same part (`part` gives the part of a variable, [`join_operands`]).
/// A join of versions (`part_joins`) can state such a use.
fn joint_reads(
    out: &[EmbedNode],
    part: &dyn Fn(usize) -> Option<(crate::analysis::Key, Vec<crate::analysis::PathStep>)>,
) -> JoinedUses {
    let mut res = JoinedUses::new();
    for (n, d) in out.iter().enumerate() {
        let ops = join_operands(&d.instr);
        for &v in &ops {
            let Some(pk) = part(v) else { continue };
            if ops.iter().any(|&w| w != v && part(w).as_ref() == Some(&pk)) {
                res.insert((n, v));
            }
        }
    }
    res
}

/// The closure values that a `Copy` node of a `multi` resume binds again.
///
/// The copy of the frames starts each copied local again, so a closure
/// value of the frame captures new references: the facts kill the closure
/// value and its captured references at the `Copy` node. If a later node
/// reads the closure value, its one maker in the mirror has captured
/// references that the node also ends, and each of them has one group that
/// is not a wildcard group, then the `Copy` node makes the closure value
/// again with the same captured references (it uses them and does not end
/// them). Each captured reference gets a new borrow of its group on a new
/// node right before the `Copy` node (the result: the `Copy` node and the
/// instruction). That new node kills a mapped variable: the facts kill it
/// at the `Copy` node and do not use it there (`ir_refine::spec_quiet`).
fn copy_clo_binds<'g>(
    out: &mut [EmbedNode],
    ends: &mut Vec<(usize, usize)>,
    copy_nodes: &[usize],
    is_clo: &dyn Fn(usize) -> bool,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> Vec<(usize, EmbedInstr)> {
    let mut res = Vec::new();
    for &c in copy_nodes {
        if !matches!(out.get(c).map(|d| &d.instr), Some(EmbedInstr::Nop)) {
            continue;
        }
        let read: Vec<usize> = ends
            .iter()
            .filter(|&&(n, v)| n == c && is_clo(v) && !ends_unread(out, &[(n, v)]))
            .map(|&(_, v)| v)
            .collect();
        let [k] = read.as_slice() else { continue };
        let k = *k;
        let makers: Vec<&Vec<(usize, bool)>> = out
            .iter()
            .filter_map(|d| match &d.instr {
                EmbedInstr::MkClosure { clo, caps } if *clo == k => Some(caps),
                _ => None,
            })
            .collect();
        let [caps] = makers.as_slice() else { continue };
        let caps: Vec<(usize, bool)> = (*caps).clone();
        let binds: Option<Vec<EmbedInstr>> = caps
            .iter()
            .map(|&(i, _)| match group_of(i) {
                Some([g]) if !g.wild && !is_clo(i) && ends.contains(&(c, i)) => {
                    Some(borrow_of(i, g.root, g.path.clone()))
                }
                _ => None,
            })
            .collect();
        let Some(binds) = binds else { continue };
        let Some(d) = out.get_mut(c) else { continue };
        d.kill.retain(|v| !caps.iter().any(|x| x.0 == *v));
        for &(i, _) in &caps {
            if !d.uses.contains(&i) {
                d.uses.push(i);
            }
        }
        d.instr = EmbedInstr::MkClosure {
            clo: k,
            caps: caps.clone(),
        };
        ends.retain(|&(n, v)| !(n == c && (v == k || caps.iter().any(|x| x.0 == v))));
        res.extend(binds.into_iter().map(|b| (c, b)));
    }
    res
}

/// The locals of `known` that exist before each node on each path from the
/// entry (node 0), with the `Alloc` and `Free` of `starts`
/// (`Retry::handles`). A local that some node starts does not exist at the
/// entry; each other local of `known` exists there. At a join, a local
/// exists only if it exists on each edge into the node. A node that no path
/// reaches has no local.
fn must_live(
    starts: &[Option<EmbedInstr>],
    succs: &[Vec<usize>],
    known: &BTreeSet<usize>,
) -> Vec<BTreeSet<usize>> {
    let started: BTreeSet<usize> = starts
        .iter()
        .filter_map(|i| match i {
            Some(EmbedInstr::Alloc { x }) => Some(*x),
            _ => None,
        })
        .collect();
    let nn = starts.len();
    let mut before: Vec<Option<BTreeSet<usize>>> = vec![None; nn];
    if nn == 0 {
        return Vec::new();
    }
    if let Some(b) = before.get_mut(0) {
        *b = Some(known.difference(&started).copied().collect());
    }
    let mut work = vec![0usize];
    while let Some(n) = work.pop() {
        let Some(Some(cur)) = before.get(n).cloned() else {
            continue;
        };
        let mut after = cur;
        match starts.get(n) {
            Some(Some(EmbedInstr::Alloc { x })) => {
                after.insert(*x);
            }
            Some(Some(EmbedInstr::Free { x })) => {
                after.remove(x);
            }
            _ => {}
        }
        for &s in succs.get(n).map_or(&[][..], Vec::as_slice) {
            let Some(slot) = before.get_mut(s) else {
                continue;
            };
            let next = match slot {
                None => after.clone(),
                Some(old) => old.intersection(&after).copied().collect(),
            };
            if slot.as_ref() != Some(&next) {
                *slot = Some(next);
                work.push(s);
            }
        }
    }
    before.into_iter().map(Option::unwrap_or_default).collect()
}

/// The node of the call of `Ret` node `n` that binds the variables `read`
/// ([`frame_binds`]). The facts can kill them again after the `Ret` node,
/// at the `FrameEnd` node of the call (a call that stores references into
/// the referent of a parameter: the facts kill the variables of that slot
/// at each node up to the end of the call). If the `FrameEnd` node is the
/// one successor of the node, has no instruction, ends each variable of
/// `read`, uses none of them, and a later node reads one of them, the
/// binding goes there. Else the binding is at `n`.
fn last_kill_of_call(
    out: &[EmbedNode],
    ends: &[(usize, usize)],
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    n: usize,
    read: &[usize],
) -> usize {
    let key = |i: usize| nodes.get(i).and_then(|g| keys.get(g));
    let Some(k) = key(n) else { return n };
    let mut at = n;
    while let Some([s]) = out.get(at).map(|d| d.succs.as_slice()) {
        let s = *s;
        let same_call = key(s).is_some_and(|ks| {
            ks.phase == Phase::FrameEnd
                && ks.body == k.body
                && ks.block == k.block
                && ks.at == k.at
                && ks.dest == k.dest
        });
        let fits = out.get(s).is_some_and(|d| {
            matches!(d.instr, EmbedInstr::Nop)
                && read
                    .iter()
                    .all(|v| ends.contains(&(s, *v)) && !d.uses.contains(v))
        });
        let needed = read.iter().any(|&v| !ends_unread(out, &[(s, v)]));
        if !(same_call && fits && needed) {
            break;
        }
        at = s;
    }
    at
}

/// The handles of each `rc` group root and the test that handle `h` is in
/// scope at node `n` ([`frame_binds`], `Retry::handles`).
type Through<'a> = (&'a RcHandles, &'a dyn Fn(usize, usize) -> bool);

/// The result of [`frame_binds`].
#[derive(Default)]
struct FrameBinds {
    /// The variables that a `Ret` node binds, each with its new groups.
    bound: Vec<(usize, Vec<EmbedGroup>)>,
    /// The merged variables, each with the variable that stands for it.
    merged: Vec<(usize, usize)>,
    /// The nodes that bind through an `Rc` handle, each with the handle
    /// (`Retry::handles`).
    rc: Vec<(usize, usize)>,
}

/// The reference variable `from` of node `d` is the variable `to`: in its
/// facts and in its arguments (two arguments of one variable are one, with
/// the `is_mut` flag of either).
fn subst_var(d: &mut EmbedNode, from: usize, to: usize) {
    let fix = |xs: &mut Vec<usize>| {
        for x in xs.iter_mut() {
            if *x == from {
                *x = to;
            }
        }
        let mut seen = BTreeSet::new();
        xs.retain(|x| seen.insert(*x));
    };
    fix(&mut d.kill);
    fix(&mut d.uses);
    fix(&mut d.gen);
    let fix_args = |args: &mut Vec<(usize, bool)>| {
        let mut merged: Vec<(usize, bool)> = Vec::new();
        for &(v, m) in args.iter() {
            let v = if v == from { to } else { v };
            match merged.iter_mut().find(|x| x.0 == v) {
                Some(x) => x.1 |= m,
                None => merged.push((v, m)),
            }
        }
        *args = merged;
    };
    match &mut d.instr {
        EmbedInstr::Call { args }
        | EmbedInstr::CallRet { args, .. }
        | EmbedInstr::Invoke { args, .. }
        | EmbedInstr::CallClo { args, .. }
        | EmbedInstr::MkClosure { caps: args, .. } => fix_args(args),
        EmbedInstr::Child { src, .. }
        | EmbedInstr::Copy { src, .. }
        | EmbedInstr::Read { src }
        | EmbedInstr::Write { src } => {
            if *src == from {
                *src = to;
            }
        }
        EmbedInstr::Load { src, held, .. } => {
            if *src == from {
                *src = to;
            }
            if *held == from {
                *held = to;
            }
        }
        _ => {}
    }
}

/// True if each variable of `0..nv` with `below` is in `gen`: the node makes
/// it invalid.
fn all_gone(nv: usize, gen: &[usize], below: impl Fn(usize) -> bool) -> bool {
    (0..nv).all(|w| !below(w) || gen.contains(&w))
}

/// The new references of a call that changes place `m` of an `rc` object
/// with no reference to it (for example `mut(B)` of the callee): for each
/// handle `h` of the group root of `m` (`handles`), a borrow through `h`
/// (B1rc: a `BorrowPath` of the group root, from the object that `h` holds
/// at the borrow), with the group of `m` and the group of the handle place
/// `h.*`. The call can change each object of the group, so it gets a new
/// reference through each handle. Gives the instruction, the group of `m`,
/// the handle and the group of its handle place, for each handle. Empty if
/// the root of `m` is not an `rc` group root with a handle.
fn handle_temps(
    t: usize,
    m: PlaceId,
    mut_groups: &BTreeMap<PlaceId, Result<EmbedGroup, Out>>,
    handles: &RcHandles,
    in_scope: &dyn Fn(usize) -> bool,
) -> Vec<(EmbedInstr, EmbedGroup, usize, EmbedGroup)> {
    let Some(Ok(g)) = mut_groups.get(&m) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (h, hg) in handles.get(&g.root).map_or(&[][..], Vec::as_slice) {
        let (h, Some(hg)) = (*h, hg) else {
            return Vec::new();
        };
        if !in_scope(h) {
            continue;
        }
        out.push((
            EmbedInstr::BorrowPath {
                dst: t,
                x: g.root,
                path: g.path.clone(),
            },
            EmbedGroup {
                root: g.root,
                path: g.path.clone(),
                wild: false,
            },
            h,
            EmbedGroup {
                root: hg.root,
                path: hg.path.clone(),
                wild: false,
            },
        ));
    }
    out
}

/// The new references of a call that changes place `m` of an `rc` object
/// and moves a handle of the object: for each handle `h` of the group
/// root of `m` (`handles`) with `moved(h)`, a mutable borrow of the handle
/// itself (`Borrow` of the root group `h`). B1rc can take the object away
/// from `h` at the call (`fp_handle`, `spec_cell_call` of
/// `weft_verified::ir_rc`). Empty if the root of `m` has no such handle.
fn moved_cells(
    t: usize,
    m: PlaceId,
    mut_groups: &BTreeMap<PlaceId, Result<EmbedGroup, Out>>,
    handles: &RcHandles,
    moved: &dyn Fn(usize) -> bool,
) -> Vec<(EmbedInstr, EmbedGroup)> {
    let Some(Ok(g)) = mut_groups.get(&m) else {
        return Vec::new();
    };
    handles
        .get(&g.root)
        .map_or(&[][..], Vec::as_slice)
        .iter()
        .filter(|(h, _)| moved(*h))
        .map(|&(h, _)| {
            (
                EmbedInstr::Borrow { dst: t, x: h },
                EmbedGroup {
                    root: h,
                    path: Vec::new(),
                    wild: false,
                },
            )
        })
        .collect()
}

/// Puts a new node with instruction `instr` (a borrow of a new reference,
/// or a `Child` of a chain) before node `n` of the mirror `out`: each edge
/// into `n` goes to the new node, and the new node goes to `n`. The new
/// node kills the reference that it binds, so the checker facts of the
/// mirror see the new value. A `Child` uses its source.
fn insert_before(out: &mut Vec<EmbedNode>, n: usize, instr: EmbedInstr) {
    let k = out.len();
    for d in out.iter_mut() {
        for s in &mut d.succs {
            if *s == n {
                *s = k;
            }
        }
    }
    let (kill, uses) = match instr {
        EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } => {
            (vec![dst], Vec::new())
        }
        EmbedInstr::Child { dst, src, .. } => (vec![dst], vec![src]),
        EmbedInstr::Call { ref args } => (Vec::new(), args.iter().map(|a| a.0).collect()),
        _ => (Vec::new(), Vec::new()),
    };
    out.push(EmbedNode {
        instr,
        succs: vec![n],
        kill,
        uses,
        gen: Vec::new(),
    });
}

/// [`insert_before`] for the edges into `n` from the nodes `from` only
/// (`None`: from each node). Then `from` is the new node.
fn insert_from(
    out: &mut Vec<EmbedNode>,
    from: &mut Option<Vec<usize>>,
    n: usize,
    instr: EmbedInstr,
) {
    let k = out.len();
    match from {
        None => insert_before(out, n, instr),
        Some(qs) => {
            for &q in qs.iter() {
                if let Some(d) = out.get_mut(q) {
                    for s in &mut d.succs {
                        if *s == n {
                            *s = k;
                        }
                    }
                }
            }
            insert_before(out, n, instr);
            // `insert_before` moved each other edge into `n` to the new node
            // too: give these edges back to `n`.
            for (q, d) in out.iter_mut().enumerate() {
                if q != k && !qs.contains(&q) {
                    for s in &mut d.succs {
                        if *s == k {
                            *s = n;
                        }
                    }
                }
            }
        }
    }
    *from = Some(vec![k]);
}

/// The handle of a task (`docs/plan/core-ir.md` 6, "Tasks that give a
/// value back as built"). The `spawn` node runs the closure value of the
/// task (a `CallClo` or an `Invoke`) and ends the handle `h`, a closure
/// value too (`closure_values`). If a later node reads `h`, a new node
/// right after the `spawn` node binds it: a `CopyClo` of the closure value
/// of the task. So the handle holds the captured references of the task,
/// and its `join` is a run of them (`task_rets`). The new node uses the
/// closure value of the task, and the `spawn` node has one successor.
///
/// A closure value that the `join` gives back (`join_clo_result`) is a
/// copy of the handle: the task can reach only what it captures, so the
/// closure value captures at most the captured references of the task. A
/// new node right after the `Ret` node of the `join` binds it.
///
/// With `clo_rets` (`Retry::clo_rets`), the destination can be a local that
/// is not a function value (`join_clo_result`), and a run that also gets the
/// closure values that the `Kept` captures of the task read
/// (`kept_runs_add`) gives back a closure value that holds all of them
/// (`JoinClo`): the task can give back such a value too.
///
/// With `fn_tasks` (`Retry::fn_tasks`), the task of a `spawn` can be a
/// function value with no maker in the body: the node is a `Call` that
/// uses it as a reference. A new node right after the `spawn` node then
/// copies it into the handle, if the handle is a reference too (`Copy`).
///
/// The caller uses the mirror only if `embed_errors` and `accepts` hold.
///
/// Returns true if a node is new.
/// The handle of a task whose `spawn` node runs no closure value and no
/// reference of the mirror (a function value of a caller, such as `f` of
/// `fn a<T>(f: fn() -> T)`). The handle holds the references of the result
/// of the task, so it is a result of the `spawn`: a new node right after
/// the `spawn` node binds it, as the `Ret` node of a call with a result
/// (`fresh_results`). Only for a handle `h` that is a reference variable of
/// the destination local, that the `spawn` node ends and that a later node
/// reads, and only if the `spawn` node has one successor. A handle that is
/// a closure value is a closure value with no captures (`MkClosure`).
///
/// The caller uses the mirror only if `embed_errors` and `accepts` hold.
///
/// Returns true if a node is new.
fn opaque_task_binds(
    out: &mut Vec<EmbedNode>,
    ends: &[(usize, usize)],
    (keys, nodes, p): (&BTreeMap<usize, NodeKey>, &[usize], &weft_ir::Program),
    is_clo: &dyn Fn(usize) -> bool,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
    fresh: &mut Vec<usize>,
) -> bool {
    let mut any = false;
    for (n, g) in nodes.iter().enumerate() {
        let Some((_, dest)) = keys.get(g).and_then(|&k| spawn_locals(p, k)) else {
            continue;
        };
        let Some(d) = out.get(n) else { continue };
        // A run of a closure value or of a reference: `task_binds`.
        if !matches!(d.instr, EmbedInstr::Nop) || !d.uses.is_empty() {
            continue;
        }
        let hs: Vec<usize> = ends
            .iter()
            .filter(|&&(m, v)| {
                let into_dest = local_of(v) == Some(dest);
                m == n && into_dest && !ends_unread(out, &[(m, v)])
            })
            .map(|&(_, v)| v)
            .collect();
        let (&[h], &[next]) = (hs.as_slice(), d.succs.as_slice()) else {
            continue;
        };
        let k = out.len();
        // A handle that is a closure value holds the captured references of
        // the task: the task is a value with none in the mirror, so the
        // handle is a closure value with no captures.
        let instr = if is_clo(h) {
            EmbedInstr::MkClosure {
                clo: h,
                caps: Vec::new(),
            }
        } else {
            EmbedInstr::Ret { dst: h, call: k }
        };
        insert_from(out, &mut Some(vec![n]), next, instr);
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![h];
            x.uses = Vec::new();
        }
        if !is_clo(h) {
            fresh.push(k);
        }
        any = true;
    }
    any
}

fn task_binds(
    out: &mut Vec<EmbedNode>,
    ends: &[(usize, usize)],
    (keys, nodes, p): (&BTreeMap<usize, NodeKey>, &[usize], &weft_ir::Program),
    is_clo: &dyn Fn(usize) -> bool,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
    (clo_rets, fn_tasks): (bool, bool),
) -> bool {
    let mut any = false;
    for (n, g) in nodes.iter().enumerate() {
        let Some((task, dest)) = keys.get(g).and_then(|&k| spawn_locals(p, k)) else {
            continue;
        };
        let Some(d) = out.get(n) else { continue };
        let clos: &[usize] = match &d.instr {
            EmbedInstr::Invoke { clo, .. } => std::slice::from_ref(clo),
            EmbedInstr::CallClo { clos, .. } => clos,
            // A task that is a reference (`fn_tasks`): the handle copies it.
            EmbedInstr::Call { args } if fn_tasks => {
                let srcs: Vec<usize> = args
                    .iter()
                    .map(|a| a.0)
                    .filter(|&c| !is_clo(c) && local_of(c) == Some(task))
                    .collect();
                let hs: Vec<usize> = ends
                    .iter()
                    .filter(|&&(m, v)| {
                        m == n
                            && !is_clo(v)
                            && local_of(v) == Some(dest)
                            && !ends_unread(out, &[(m, v)])
                    })
                    .map(|&(_, v)| v)
                    .collect();
                let (&[src], &[h], &[next]) = (srcs.as_slice(), hs.as_slice(), d.succs.as_slice())
                else {
                    continue;
                };
                let k = out.len();
                insert_from(
                    out,
                    &mut Some(vec![n]),
                    next,
                    EmbedInstr::Copy { dst: h, src },
                );
                if let Some(x) = out.get_mut(k) {
                    x.kill = vec![h];
                    x.uses = vec![src];
                }
                any = true;
                continue;
            }
            _ => continue,
        };
        let srcs: Vec<usize> = clos
            .iter()
            .copied()
            .filter(|&c| local_of(c) == Some(task))
            .collect();
        let hs: Vec<usize> = ends
            .iter()
            .filter(|&&(m, v)| {
                m == n && is_clo(v) && local_of(v) == Some(dest) && !ends_unread(out, &[(m, v)])
            })
            .map(|&(_, v)| v)
            .collect();
        let (&[src], &[h], &[next]) = (srcs.as_slice(), hs.as_slice(), d.succs.as_slice()) else {
            continue;
        };
        let k = out.len();
        insert_from(
            out,
            &mut Some(vec![n]),
            next,
            EmbedInstr::CopyClo { dst: h, src },
        );
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![h];
            x.uses = vec![src];
        }
        any = true;
    }
    // The closure value that a `join` gives back: a new node right after
    // the `Ret` node copies the handle into it. The `Main` node of the
    // `join` is the one node before the `Ret` node, and it runs the handle.
    for (n, g) in nodes.iter().enumerate() {
        let Some((handle, dest)) = keys.get(g).and_then(|&k| join_clo_result(p, k, clo_rets))
        else {
            continue;
        };
        let Some(d) = out.get(n) else { continue };
        let preds: Vec<usize> = (0..out.len())
            .filter(|&m| out.get(m).is_some_and(|x| x.succs.contains(&n)))
            .collect();
        let [main] = preds.as_slice() else { continue };
        let all: &[usize] = match out.get(*main).map(|x| &x.instr) {
            Some(EmbedInstr::Invoke { clo, args }) if args.is_empty() => std::slice::from_ref(clo),
            Some(EmbedInstr::CallClo { args, clos }) if args.is_empty() => clos,
            _ => continue,
        };
        let all: Vec<usize> = all.to_vec();
        let srcs: Vec<usize> = all
            .iter()
            .copied()
            .filter(|&c| local_of(c) == Some(handle))
            .collect();
        let gs: Vec<usize> = ends
            .iter()
            .filter(|&&(m, v)| {
                m == n && is_clo(v) && local_of(v) == Some(dest) && !ends_unread(out, &[(m, v)])
            })
            .map(|&(_, v)| v)
            .collect();
        let (&[src], &[dst], &[next]) = (srcs.as_slice(), gs.as_slice(), d.succs.as_slice()) else {
            continue;
        };
        let (instr, uses) = if clo_rets && all.len() > 1 {
            (
                EmbedInstr::JoinClo {
                    dst,
                    srcs: all.clone(),
                },
                all,
            )
        } else {
            (EmbedInstr::CopyClo { dst, src }, vec![src])
        };
        let k = out.len();
        insert_from(out, &mut Some(vec![n]), next, instr);
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![dst];
            x.uses = uses;
        }
        any = true;
    }
    any
}

/// A closure value that a run of another body (a closure body or a task)
/// gives a new value. The facts kill the closure variable `v` at the node
/// of the run (the `Main` node of a `spawn`, or the `Ret` node of a call),
/// and a later node reads it. The mirror does not know the closure value
/// that the other body makes. Its places in the facts (`points_into`) are
/// the places that its captured references can point into. So a new node
/// right after the node makes `v` again (`MkClosure`). `groups_of` gives
/// the groups of these places: the places of `v` and of each version of
/// its local that another island binds.
///
/// The captured references of the new make are the captured references of
/// the makers of the family of `v` (the copies, `closure_kinds`), and a new
/// reference for each group of the places of `v`. Each maker of the family
/// captures these new references too, so all makers have one list: a new
/// node right before each maker borrows each group (`temps`, with `first`:
/// the first variable of the new references). A closure value with more
/// captured references is only stricter.
///
/// The new node kills `v`, a mapped variable: `ir_refine::refines`
/// permits it only where the facts have `v` valid. The run reads the old
/// value of `v`, so it does not kill `v`. The caller uses the mirror only
/// if `embed_errors` and `accepts` hold for it.
///
/// Returns true if a node is new.
fn foreign_clo_binds(
    out: &mut Vec<EmbedNode>,
    ends: &[(usize, usize)],
    (temps, first): (&mut Vec<(usize, EmbedInstr, EmbedGroup)>, usize),
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    is_clo: &dyn Fn(usize) -> bool,
    groups_of: &dyn Fn(usize) -> Option<Vec<EmbedGroup>>,
) -> bool {
    let read: Vec<(usize, usize)> = ends
        .iter()
        .copied()
        .filter(|&(n, v)| is_clo(v) && read_after_or_at(out, n, v))
        .collect();
    // The families of the closure values (union-find over the copies). The
    // variables of the mirror are below `first`.
    let mut up: Vec<usize> = (0..first).collect();
    for d in out.iter() {
        if let EmbedInstr::CopyClo { dst, src } = d.instr {
            let (a, b) = (find(&up, dst), find(&up, src));
            if let Some(x) = up.get_mut(a) {
                *x = b;
            }
        }
    }
    // For each family: its new references with their groups, and the nodes
    // that make one of its closure values again.
    let mut added: BTreeMap<usize, Vec<(usize, EmbedGroup)>> = BTreeMap::new();
    let mut remade: Vec<usize> = Vec::new();
    let mut next_var = first + temps.len();
    for (n, v) in read {
        let Some(d) = out.get(n) else { continue };
        let &[next] = d.succs.as_slice() else {
            continue;
        };
        // The node runs code of another body: a run of a closure value, or
        // the `Ret` node of a call.
        let ret = nodes
            .get(n)
            .and_then(|g| keys.get(g))
            .is_some_and(|k| k.phase == Phase::Ret);
        let runs = matches!(
            d.instr,
            EmbedInstr::Invoke { .. } | EmbedInstr::CallClo { .. }
        );
        let ends_call = matches!(
            d.instr,
            EmbedInstr::Nop | EmbedInstr::Call { .. } | EmbedInstr::Ret { .. }
        );
        if !(runs || (ret && ends_call)) {
            continue;
        }
        let Some(gs) = groups_of(v) else {
            continue;
        };
        let fam = find(&up, v);
        let refs = added.entry(fam).or_default();
        for g in gs {
            if !refs
                .iter()
                .any(|(_, x)| x.root == g.root && x.path == g.path && x.wild == g.wild)
            {
                refs.push((next_var, g));
                next_var += 1;
            }
        }
        // The run reads `v` (the old value): the new node kills it, not
        // the run.
        if let Some(d) = out.get_mut(n) {
            d.kill.retain(|&x| x != v);
        }
        let k = out.len();
        insert_from(
            out,
            &mut Some(vec![n]),
            next,
            EmbedInstr::MkClosure {
                clo: v,
                caps: Vec::new(),
            },
        );
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![v];
        }
        remade.push(k);
    }
    if remade.is_empty() {
        return false;
    }
    // The captured references of the makers of each family.
    let mut own: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for (k, d) in out.iter().enumerate() {
        if let EmbedInstr::MkClosure { clo, caps } = &d.instr {
            if !remade.contains(&k) {
                let e = own.entry(find(&up, *clo)).or_default();
                for c in caps {
                    if !e.iter().any(|x| x.0 == c.0) {
                        e.push(*c);
                    }
                }
            }
        }
    }
    // The first variable of `temps` must be `first + temps.len()`: give
    // each new reference its binding nodes in the order of the variables.
    let mut binds: Vec<(usize, usize, EmbedGroup)> = Vec::new();
    for (k, d) in out.iter_mut().enumerate() {
        let EmbedInstr::MkClosure { clo, caps } = &mut d.instr else {
            continue;
        };
        let fam = find(&up, *clo);
        let Some(refs) = added.get(&fam) else {
            continue;
        };
        if remade.contains(&k) {
            caps.clone_from(own.get(&fam).unwrap_or(&Vec::new()));
        }
        for (t, g) in refs {
            caps.push((*t, false));
            if !d.uses.contains(t) {
                d.uses.push(*t);
            }
            binds.push((
                *t,
                k,
                EmbedGroup {
                    root: g.root,
                    path: g.path.clone(),
                    wild: g.wild,
                },
            ));
        }
        for c in caps.iter() {
            if !d.uses.contains(&c.0) {
                d.uses.push(c.0);
            }
        }
    }
    // The variable of a new reference is `first + j` for the slot `j` of
    // `temps`: each new reference gets one slot (its first binding), in the
    // order of the variables. Its other bindings are new nodes now.
    binds.sort_by_key(|b| b.0);
    let mut seen: BTreeSet<usize> = BTreeSet::new();
    for (t, k, g) in binds {
        let instr = borrow_of(t, g.root, g.path.clone());
        if seen.insert(t) {
            temps.push((k, instr, g));
        } else {
            insert_before(out, k, instr);
        }
    }
    true
}

/// The root and the path of a group with no wildcard ([`abort_binds`]).
type RootPath = (usize, Vec<u32>);

/// The `AbortValue` node `c` of the mirror `out` binds no variable, and a
/// later node reads a variable (below `nv`) that can be unbound at `c`
/// (`unbound_at`) and that `c` does not kill. The facts bind no value of
/// the `handle` at `c`: no clause that the call can run ends there, so no
/// run takes the path. The facts have the variable valid on the path, and
/// the mirror must bind it: one new node right after `c` borrows one group
/// of `groups_of` into the variable, and a new node next to it borrows each
/// other group (`branch_borrows`). Only when exactly one variable needs it
/// and `c` has one successor.
///
/// The new node kills the variable, a mapped variable:
/// `ir_refine::refines` permits it only where the facts have it valid. The
/// caller uses the mirror only if `embed_errors` and `accepts` hold for it.
fn abort_binds(
    out: &mut Vec<EmbedNode>,
    (ends, params): (&[(usize, usize)], &[usize]),
    (c, nv): (usize, usize),
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    groups_of: &dyn Fn(usize) -> Option<Vec<RootPath>>,
) {
    let abort = nodes
        .get(c)
        .and_then(|g| keys.get(g))
        .is_some_and(|k| k.phase == Phase::AbortValue);
    let Some(d) = out.get(c) else { return };
    if !abort || !matches!(d.instr, EmbedInstr::Nop) {
        return;
    }
    let &[next] = d.succs.as_slice() else { return };
    let want: Vec<(usize, Vec<RootPath>)> = (0..nv)
        .filter(|v| !params.contains(v) && !d.kill.contains(v))
        .filter_map(|v| groups_of(v).map(|gs| (v, gs)))
        .filter(|(v, _)| {
            unbound_at(out, ends, params, *v)
                .get(c)
                .copied()
                .unwrap_or(false)
                && !ends_unread(out, &[(c, *v)])
        })
        .collect();
    let [(v, gs)] = want.as_slice() else { return };
    let k = out.len();
    for (j, (root, path)) in gs.iter().enumerate() {
        let instr = borrow_of(*v, *root, path.clone());
        if j == 0 {
            insert_from(out, &mut Some(vec![c]), next, instr);
            if let Some(x) = out.get_mut(k) {
                x.kill = vec![*v];
                x.uses = Vec::new();
            }
        } else {
            branch_borrows(out, k, instr);
        }
    }
}

/// True if the fact node with the key `key` runs no code and gives no
/// new value to the local `home`: a statement that runs no function (a
/// start or an end of a local, a bounds check, a mention or a `print`, and
/// an assignment, an uninit or a consume of another local), a `Goto`, a
/// `Switch`, a `Return`, an `UnwindExit`, an `Unreachable` or a `handle`,
/// the `Exit` node of a `handle` into another local, or a `FrameEnd` or
/// `Landing` node. The `Main` node of a `handle` puts the handler in
/// place: the handled body runs at nodes of its own. The exit of a
/// `handle` only gives the value of the handled body to its destination:
/// the clauses run at the `Post` node. A `FrameEnd` node ends frames that
/// returned, and a `Landing` node ends the frames of the clauses. The end
/// of a frame runs only the unwind actions of its values (an `on abort`
/// function or a drop), and these do not write a local of the component.
/// With no `home`, only a node that writes no place counts.
fn runs_no_code(p: &weft_ir::Program, key: NodeKey, home: Option<(BodyId, LocalId)>) -> bool {
    let Some(blk) = p
        .bodies
        .get(key.body.index())
        .and_then(|b| b.blocks.get(key.block.index()))
    else {
        return false;
    };
    let other = |q: &Place| home.is_some_and(|h| own(p, key.body, q.local) != h);
    match key.phase {
        Phase::Main if key.at != TERM => blk.stmts.get(key.at as usize).is_some_and(|st| match &st
            .kind
        {
            StmtKind::Live(_)
            | StmtKind::Dead(_)
            | StmtKind::Bounds(..)
            | StmtKind::Mention(_)
            | StmtKind::Print(_) => true,
            StmtKind::Assign(q, _) | StmtKind::Uninit(q) | StmtKind::Consume(q) => other(q),
            _ => false,
        }),
        Phase::Main => matches!(
            blk.term.kind,
            TermKind::Goto(_)
                | TermKind::Switch { .. }
                | TermKind::Return
                | TermKind::UnwindExit
                | TermKind::Unreachable
                | TermKind::Handle { .. }
        ),
        Phase::Exit => matches!(&blk.term.kind, TermKind::Handle { dest, .. } if other(dest)),
        Phase::FrameEnd | Phase::Landing => true,
        _ => false,
    }
}

/// True if a body of the program starts a task (`spawn`, `fork`, `scope`
/// or `detach`): a task can run at each node of another task.
fn has_tasks(p: &weft_ir::Program) -> bool {
    p.bodies.iter().flat_map(|b| &b.blocks).any(|blk| {
        matches!(
            blk.term.kind,
            TermKind::Spawn { .. }
                | TermKind::Fork { .. }
                | TermKind::Scope { .. }
                | TermKind::ScopeWait { .. }
                | TermKind::Detach { .. }
        )
    })
}

/// The local of a mirror variable, of a part too ([`idle_kills`]).
type VarHome<'a> = dyn Fn(usize) -> Option<(BodyId, LocalId)> + 'a;

/// The kills of the ends `ends` at a node that runs no code and gives no
/// new value to the local of the variable (`Retry::idle`,
/// [`runs_no_code`], `home` gives the local of a variable), and that does
/// not invalidate the variable. The facts can kill a reference variable at
/// such a node (a part of a captured local that another body can write),
/// but the value of the variable does not change there. If a later node
/// reads the variable, the kill is not its end: the mirror variable keeps
/// the value of its last binding. A new value that another body gives
/// comes at a node that runs that body, and the mirror binds it there
/// (`foreign_ref_binds`). A closure value keeps each kill, and so does each
/// variable of a program with tasks ([`has_tasks`]).
///
/// Removes these ends from `ends` and from the kills of their nodes.
/// Returns true if an end is removed. The caller uses the mirror only if
/// `embed_errors` and `accepts` hold for it.
fn idle_kills(
    p: &weft_ir::Program,
    out: &mut [EmbedNode],
    ends: &mut Vec<(usize, usize)>,
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    (is_clo, home): (&dyn Fn(usize) -> bool, &VarHome<'_>),
) -> bool {
    if has_tasks(p) {
        return false;
    }
    let idle: Vec<(usize, usize)> = ends
        .iter()
        .copied()
        .filter(|&(n, v)| {
            n != 0
                && !is_clo(v)
                && out.get(n).is_some_and(|d| {
                    !matches!(
                        d.instr,
                        EmbedInstr::Invoke { .. } | EmbedInstr::CallClo { .. }
                    ) && !d.gen.contains(&v)
                })
                && nodes
                    .get(n)
                    .and_then(|g| keys.get(g))
                    .is_some_and(|&k| runs_no_code(p, k, home(v)))
                && read_after_or_at(out, n, v)
        })
        .collect();
    for &(n, v) in &idle {
        if let Some(d) = out.get_mut(n) {
            d.kill.retain(|&x| x != v);
        }
    }
    ends.retain(|e| !idle.contains(e));
    !idle.is_empty()
}

/// True if a node after node `n` of the mirror `out` reads `v` before a
/// new binding, or if the instruction of node `n` reads `v` itself. A run
/// that reads the old value of `v` (a captured reference of the closure
/// value that it runs) must not kill `v`, also when no later node reads
/// `v`: the kill ends `v` before the run reads it ([`foreign_clo_binds`],
/// [`foreign_ref_binds`]).
fn read_after_or_at(out: &[EmbedNode], n: usize, v: usize) -> bool {
    out.get(n).is_some_and(|d| reads_var(&d.instr, v)) || !ends_unread(out, &[(n, v)])
}

/// True if node `n` of the mirror `out` runs code of another body
/// ([`runs_other_body`]), or if a chain of nodes that end `v` (each the one
/// node before the next) goes back from `n` to such a node that gives back a
/// value (a `Ret` node, or a run of a closure value). The facts end
/// the variable of a made closure at each node up to its new value, and
/// the new value comes from the run ([`foreign_ref_binds`]).
fn after_run(
    out: &[EmbedNode],
    n: usize,
    v: usize,
    ended: &BTreeSet<(usize, usize)>,
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
) -> bool {
    let mut m = n;
    for _ in 0..out.len() {
        if runs_other_body(out, m, (keys, nodes)) {
            // At the end of a chain, only a run that can give back a value
            // counts: a result of a call, or a run of a closure value.
            return m == n
                || out.get(m).is_some_and(|d| {
                    matches!(
                        d.instr,
                        EmbedInstr::Ret { .. }
                            | EmbedInstr::Invoke { .. }
                            | EmbedInstr::CallClo { .. }
                    )
                });
        }
        let mut preds = out
            .iter()
            .enumerate()
            .filter(|(_, d)| d.succs.contains(&m))
            .map(|(k, _)| k);
        let (Some(q), None) = (preds.next(), preds.next()) else {
            return false;
        };
        if !ended.contains(&(q, v)) {
            return false;
        }
        m = q;
    }
    false
}

/// True if the node `n` of the mirror `out` runs code of another body: a
/// run of a closure value, or the `Ret` node of a call ([`foreign_clo_binds`]).
fn runs_other_body(
    out: &[EmbedNode],
    n: usize,
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
) -> bool {
    let Some(d) = out.get(n) else {
        return false;
    };
    let ret = nodes
        .get(n)
        .and_then(|g| keys.get(g))
        .is_some_and(|k| k.phase == Phase::Ret);
    let runs = matches!(
        d.instr,
        EmbedInstr::Invoke { .. } | EmbedInstr::CallClo { .. }
    );
    runs || (ret
        && matches!(
            d.instr,
            EmbedInstr::Nop | EmbedInstr::Call { .. } | EmbedInstr::Ret { .. }
        ))
}

/// The uses of the versions of a part at a join of versions: the node and
/// the version ([`foreign_ref_binds`]).
type JoinedUses = BTreeSet<(usize, usize)>;

/// A reference variable that a run of another body (a closure body or a
/// task) gives a new value (`apply(|| { r = &v[0] })`). The facts kill the
/// variable `v` at the node of the run, and a later node reads it. As in
/// [`foreign_clo_binds`], the mirror does not know the reference that the
/// other body makes. Its places in the facts (`points_into`) are the places
/// that it can point into: the groups of `groups_of`. A new node right after
/// the node borrows one group into `v`, and a new node next to it borrows
/// each other group (`branch_borrows`).
///
/// The new node kills `v`, a mapped variable: `ir_refine::refines` permits
/// it only where the facts have `v` valid. The run does not kill `v`. A run
/// that invalidates `v` in the facts gets no new node. The
/// caller uses the mirror only if `embed_errors` and `accepts` hold for it.
///
/// With `rets` (`Retry::foreign_rets`), a variable whose groups are not all
/// groups that a borrow can give (a wildcard group, a group of an `rc`
/// root) gets a new node right after the run that is a result with no
/// argument above it: a new parameter with the groups of `v`
/// (`fresh_results`, with the node in `fresh` and in `untracked`). The new
/// parameter must be valid from the entry to the node: that is stricter
/// than the facts.
///
/// The variable "the copy of the frame that `f` runs" (`is_frame_var`,
/// `handlers::frame_vars`) is the copy of the frame of a callee that a later
/// `resume` runs. Its places are the places below the references that the
/// callee got (wildcard places). The facts kill it where its value is new:
/// at the `Ret` node of the call, at the last node before the call, at a
/// start of the `handle`, and at the `Return` nodes for a re-entry through
/// a handler of a caller. The `Copy` node uses it. With `rets`, each such
/// kill that a later node reads gets the new node, also at a node that
/// runs no code. The callee made the references of the frame from its
/// arguments, as the callee of a result does: so the new node is not in
/// `untracked`, and for a group with a root that a node starts it is a
/// choice of borrows at each depth below the group (`fresh_results`,
/// `descend`). Before, these kills stayed ends, and the `Copy` node read
/// the variable unbound.
///
/// `joined` are the uses of a version of a part at a join of versions
/// (`part_joins`): such a use reads the version that is bound on the edge
/// into the node, so it needs no new value of an ended version.
///
/// Returns true if a node is new.
fn foreign_ref_binds(
    out: &mut Vec<EmbedNode>,
    (ends, joined): (&[(usize, usize)], &JoinedUses),
    (keys, nodes): (&BTreeMap<usize, NodeKey>, &[usize]),
    is_clo: &dyn Fn(usize) -> bool,
    groups_of: &dyn Fn(usize) -> Option<Vec<EmbedGroup>>,
    mut rets: Option<(&mut Vec<usize>, &mut Vec<usize>, &mut Vec<usize>)>,
    is_frame_var: &dyn Fn(usize) -> bool,
) -> bool {
    let read: Vec<(usize, usize)> = ends
        .iter()
        .copied()
        .filter(|&(n, v)| {
            !is_clo(v)
                && (out
                    .get(n)
                    .is_some_and(|d| reads_var(&d.instr, v) && !joined.contains(&(n, v)))
                    || !ends_unread_but(out, &[(n, v)], joined))
        })
        .collect();
    let ended: BTreeSet<(usize, usize)> = ends.iter().copied().collect();
    let mut any = false;
    for (n, v) in read {
        // A run that invalidates `v` in the facts can change a group of `v`
        // after the other body gives `v` its new value. A new borrow after
        // the run does not state that change, so the node stays as it is.
        let inval = out.get(n).is_some_and(|d| d.gen.contains(&v));
        let Some(&[next]) = out.get(n).map(|d| d.succs.as_slice()) else {
            continue;
        };
        // The next node ends `v` again (the variable of a made closure,
        // which the facts end at each node up to its new value): the last
        // end binds `v`, unless the node itself reads `v`.
        let reads = out.get(n).is_some_and(|d| reads_var(&d.instr, v));
        if ended.contains(&(next, v)) && !reads {
            continue;
        }
        // The copy of the frame that a callee runs gets its new value at
        // each node where the facts kill it, also at a node that runs no
        // code (`rets` only).
        let frame = is_frame_var(v) && rets.is_some();
        if inval || !(frame || after_run(out, n, v, &ended, (keys, nodes))) {
            continue;
        }
        let gs = groups_of(v).filter(|gs| !gs.is_empty() && gs.iter().all(|g| !g.wild));
        let Some(gs) = gs else {
            // A new parameter is the new value (`rets`).
            if let Some((fresh, untracked, frames)) = rets.as_mut() {
                if let Some(d) = out.get_mut(n) {
                    d.kill.retain(|&x| x != v);
                }
                let k = out.len();
                insert_from(
                    out,
                    &mut Some(vec![n]),
                    next,
                    EmbedInstr::Ret { dst: v, call: k },
                );
                if let Some(x) = out.get_mut(k) {
                    x.kill = vec![v];
                    x.uses = Vec::new();
                }
                fresh.push(k);
                // The copy of a frame holds references that the callee
                // made from its arguments, as a result of a call does: with
                // a root that a node starts, the new value is a choice of
                // borrows at each depth (`descend`), not a new parameter.
                if is_frame_var(v) {
                    frames.push(k);
                } else {
                    untracked.push(k);
                }
                any = true;
            }
            continue;
        };
        if let Some(d) = out.get_mut(n) {
            d.kill.retain(|&x| x != v);
        }
        // One node for each group: a run takes one of them (B1m: one
        // reference with a set of places).
        let k = out.len();
        for (j, g) in gs.iter().enumerate() {
            let instr = borrow_of(v, g.root, g.path.clone());
            if j == 0 {
                insert_from(out, &mut Some(vec![n]), next, instr);
                if let Some(x) = out.get_mut(k) {
                    x.kill = vec![v];
                    x.uses = Vec::new();
                }
            } else {
                branch_borrows(out, k, instr);
            }
        }
        any = true;
    }
    any
}

/// Makes each closure value again right before each node that runs it or
/// passes it to a call (`Retry::remake`): a new `MkClosure` node with the
/// captured references of the closure value. A closure captures its
/// references by place, so a run reads the references that are bound at
/// the run, also after a new value of a captured reference. The closure
/// value of the mirror holds the references of its make: after a change
/// that invalidates a captured reference, it stays invalid until it is made
/// again. The new node kills the closure value where the facts do not kill
/// it, so `ir_refine::refines` permits it only where the facts have the
/// closure value valid (`spec_f_valid`). The new node invalidates nothing.
fn remake_before_runs(out: &mut Vec<EmbedNode>, clos: &[Option<Vec<(usize, bool)>>]) {
    let caps_of = |c: usize| clos.get(c).cloned().flatten().filter(|k| !k.is_empty());
    let mut runs: Vec<(usize, EmbedInstr)> = Vec::new();
    for (n, d) in out.iter().enumerate() {
        let cs: Vec<usize> = match &d.instr {
            EmbedInstr::Invoke { clo, .. } => vec![*clo],
            EmbedInstr::CallClo { clos: cs, .. } => cs.clone(),
            _ => Vec::new(),
        };
        for c in cs {
            if let Some(caps) = caps_of(c) {
                runs.push((n, EmbedInstr::MkClosure { clo: c, caps }));
            }
        }
    }
    for (n, instr) in runs {
        let (kill, uses) = match &instr {
            EmbedInstr::MkClosure { clo, caps } => (vec![*clo], caps.iter().map(|a| a.0).collect()),
            _ => (Vec::new(), Vec::new()),
        };
        insert_before(out, n, instr);
        if let Some(d) = out.last_mut() {
            d.kill = kill;
            d.uses = uses;
        }
    }
}

/// A closure variable whose makers capture other references
/// (`Retry::versions`). The kind of the variable is the list of its family
/// (`closure_kinds` with `merge`), but a maker can capture fewer
/// references. Each such maker binds a version: a new mirror variable whose
/// kind is the list of that maker. All makers of a variable with the same
/// list bind the same version. A copy of a version into a variable of
/// another kind binds a version of that variable with the list of the
/// source.
///
/// A version has the facts of its closure variable at each node: the
/// checker kills, uses and invalidates it where it does so to the closure
/// variable. Its list is a part of the list of the closure variable, so
/// each invalidation of the version is an invalidation of the closure
/// variable, and the facts have it. A node that reads the closure variable
/// (an `Invoke`, a `CallClo`, a `CopyClo`) reads the one version or the
/// closure variable that its binding on each path into the node gives
/// ([`reaching_bindings`]). A version is not a variable of the facts: the
/// refinement (`ir_refine::refines`) maps the closure variable only. The
/// caller checks the mirror (`embed_errors` and `accepts`).
///
/// # Errors
///
/// A node that reads a closure variable that two bindings can reach, or a
/// join (`JoinClo`) of a version.
fn split_versions(
    out: &mut [EmbedNode],
    groups: &mut Vec<Vec<EmbedGroup>>,
    clos: &mut Vec<VarKind>,
    params: &[usize],
) -> Result<(), Out> {
    let mut vs = Versions::default();
    for d in out.iter_mut() {
        if let EmbedInstr::MkClosure { clo, caps } = &mut d.instr {
            if let Some(v) = vs.of(*clo, caps, groups, clos) {
                *clo = v;
            }
        }
    }
    // A copy of a version: the destination gets a version too. Each round
    // can give a variable new bindings, so the bindings that reach a node
    // change. The rounds stop when no copy changes (each change makes a
    // copy read a version, and a version stays).
    let mut reach: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
    for _ in 0..=out.len() {
        reach = vs
            .split()
            .into_iter()
            .map(|c| {
                let r = reaching_bindings(out, c, &vs.mine(c), params.contains(&c));
                (c, r)
            })
            .collect();
        let mut changed = false;
        for (n, d) in out.iter_mut().enumerate() {
            let EmbedInstr::CopyClo { dst, src } = &mut d.instr else {
                continue;
            };
            let Some([v]) = reach.get(src).and_then(|r| r.get(n)).map(Vec::as_slice) else {
                continue;
            };
            let v = *v;
            if v == *src {
                continue;
            }
            let list = clos.get(v).cloned().flatten().unwrap_or_default();
            if let Some(w) = vs.of(*dst, &list, groups, clos) {
                *dst = w;
            }
            *src = v;
            changed = true;
        }
        if !changed {
            break;
        }
    }
    for (&c, r) in &reach {
        for (n, d) in out.iter_mut().enumerate() {
            let at = r.get(n).map_or(&[][..], Vec::as_slice);
            let reads_c = match &d.instr {
                EmbedInstr::Invoke { clo, .. } | EmbedInstr::InvokeRet { clo, .. } => *clo == c,
                EmbedInstr::CallClo { clos: cs, .. } => cs.contains(&c),
                EmbedInstr::CopyClo { src, .. } => *src == c,
                EmbedInstr::JoinClo { srcs, .. } => srcs.contains(&c),
                _ => false,
            };
            let v = match at {
                _ if !reads_c => continue,
                [] => continue,
                [x] if *x == c => continue,
                [x] => *x,
                _ => return Err(OTHER_CAPTURES),
            };
            match &mut d.instr {
                EmbedInstr::Invoke { clo, .. } | EmbedInstr::InvokeRet { clo, .. } => *clo = v,
                EmbedInstr::CallClo { clos: cs, .. } => {
                    for x in cs.iter_mut().filter(|x| **x == c) {
                        *x = v;
                    }
                }
                _ => return Err(OTHER_CAPTURES),
            }
        }
    }
    // The facts of the closure variable for each version. A closure
    // variable that no node binds now only holds the facts for the
    // refinement: no node reads it where it is bound, and it captures
    // nothing (each of its bindings is a version).
    for c in vs.split() {
        let bound = params.contains(&c)
            || out.iter().any(|d| match &d.instr {
                EmbedInstr::MkClosure { clo: x, .. }
                | EmbedInstr::CopyClo { dst: x, .. }
                | EmbedInstr::JoinClo { dst: x, .. } => *x == c,
                _ => false,
            });
        if !bound {
            if let Some(k) = clos.get_mut(c) {
                *k = Some(Vec::new());
            }
        }
        let mine = vs.mine(c);
        for d in out.iter_mut() {
            for set in [&mut d.kill, &mut d.uses, &mut d.gen] {
                if set.contains(&c) {
                    set.extend(mine.iter().copied());
                }
            }
        }
    }
    Ok(())
}

/// True if the terminator of the node with key `key` can run code of
/// another island: a call with an argument root of a function value, of a
/// stored value, of an `rc` group or of a task (`fn_root`) can run a
/// closure body, a `perform` or a `resume` can run a clause body, and the
/// phases of a `handle` or of a `scope` after its start can run the code
/// of a clause after its `resume`, or of a task. A node that runs a closure
/// value (an `Invoke`, a `CallClo`) runs code of another island too.
fn runs_code(p: &weft_ir::Program, key: NodeKey, fn_root: bool) -> bool {
    if key.at != TERM {
        return false;
    }
    let Some(block) = p
        .bodies
        .get(key.body.index())
        .and_then(|b| b.blocks.get(key.block.index()))
    else {
        return false;
    };
    match block.term.kind {
        TermKind::Goto(_)
        | TermKind::Switch { .. }
        | TermKind::Return
        | TermKind::UnwindExit
        | TermKind::Unreachable
        | TermKind::Assert { .. }
        | TermKind::IterNext { .. } => false,
        TermKind::Handle { .. } | TermKind::Scope { .. } => key.phase != Phase::Main,
        TermKind::Call { .. } => fn_root,
        _ => true,
    }
}

/// Gives each use of variable `from` in the operands of `instr`, and each
/// binding of it, to variable `to`.
fn rename_var(instr: &mut EmbedInstr, from: usize, to: usize) {
    let r = |x: &mut usize| {
        if *x == from {
            *x = to;
        }
    };
    match instr {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Ret { dst, .. } => r(dst),
        EmbedInstr::Child { dst, src, .. }
        | EmbedInstr::Copy { dst, src }
        | EmbedInstr::CopyClo { dst, src } => {
            r(dst);
            r(src);
        }
        EmbedInstr::Read { src } | EmbedInstr::Write { src } => r(src),
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => {
            for a in args.iter_mut() {
                r(&mut a.0);
            }
        }
        EmbedInstr::Invoke { clo, args } => {
            r(clo);
            for a in args.iter_mut() {
                r(&mut a.0);
            }
        }
        EmbedInstr::InvokeRet { clo, .. } => r(clo),
        EmbedInstr::CallClo { args, clos } => {
            for a in args.iter_mut() {
                r(&mut a.0);
            }
            clos.iter_mut().for_each(r);
        }
        EmbedInstr::MkClosure { clo, caps } => {
            r(clo);
            for a in caps.iter_mut() {
                r(&mut a.0);
            }
        }
        EmbedInstr::JoinClo { dst, srcs } => {
            r(dst);
            srcs.iter_mut().for_each(r);
        }
        EmbedInstr::Load { dst, src, held } => {
            r(dst);
            r(src);
            r(held);
        }
        EmbedInstr::Alloc { .. } | EmbedInstr::Free { .. } | EmbedInstr::Nop => {}
    }
}

/// The instruction binds the reference variable `v`.
const fn binds_var(instr: &EmbedInstr, v: usize) -> bool {
    match instr {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Load { dst, .. } => *dst == v,
        _ => false,
    }
}

/// The instruction reads the variable `v`.
fn reads_var(instr: &EmbedInstr, v: usize) -> bool {
    match instr {
        EmbedInstr::Child { src, .. }
        | EmbedInstr::Copy { src, .. }
        | EmbedInstr::CopyClo { src, .. }
        | EmbedInstr::Read { src }
        | EmbedInstr::Write { src } => *src == v,
        EmbedInstr::Load { src, held, .. } => *src == v || *held == v,
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => {
            args.iter().any(|a| a.0 == v)
        }
        EmbedInstr::Invoke { clo, args } => *clo == v || args.iter().any(|a| a.0 == v),
        EmbedInstr::InvokeRet { clo, .. } => *clo == v,
        EmbedInstr::CallClo { args, clos } => args.iter().any(|a| a.0 == v) || clos.contains(&v),
        EmbedInstr::MkClosure { caps, .. } => caps.iter().any(|a| a.0 == v),
        EmbedInstr::JoinClo { srcs, .. } => srcs.contains(&v),
        _ => false,
    }
}

/// A node and the edges out of it that get a new node.
type Edges = (usize, Vec<usize>);

/// The version `w` of the captured reference `i` in a closure body or a
/// clause body, when a node reads `w` before each binding of it
/// ([`split_rebinds`]): that node reads the value from before the run. So
/// `w` is a parameter. The facts have one variable for `i` in all the
/// bodies, so its places also come from the bindings in this body
/// (`r = x`, with `x` a parameter of the body). A value from before the
/// run cannot point into what the caller of this run gives: the `Arg` roots
/// `own_args` of the parameters of this body. A caller of the body states
/// that value with the places of its arguments (`call_arg`). So the groups
/// of `w` and of `i` are the groups of `i` with no root of `own_args`. If
/// no group stays, nothing changes. The caller checks the mirror
/// (`embed_errors`, `accepts` and `refines`).
fn entry_version(
    groups: &mut [Vec<EmbedGroup>],
    params: &mut Vec<usize>,
    (i, w): (usize, usize),
    own_args: &BTreeSet<usize>,
) {
    let Some(old) = groups.get(w) else {
        return;
    };
    let kept: Vec<EmbedGroup> = old
        .iter()
        .filter(|g| !own_args.contains(&g.root))
        .map(|g| EmbedGroup {
            root: g.root,
            path: g.path.clone(),
            wild: g.wild,
        })
        .collect();
    if kept.is_empty() {
        return;
    }
    if let Some(g) = groups.get_mut(i) {
        *g = copy_groups(&kept);
    }
    if let Some(g) = groups.get_mut(w) {
        *g = kept;
    }
    if !params.contains(&w) {
        params.push(w);
    }
}

/// A version of the reference variable `i`, which a node of another island
/// binds (`Retry::rebinds`: a captured `r` that a closure body or a clause
/// body gives a new value). The facts give `i` the places of each binding,
/// also of the bindings in the other island. So a copy of `i` in this body
/// has more places than the binding of `i` that reaches the copy, and a
/// closure value that captures `i` has more places (B1m).
///
/// The version is a new mirror variable that the instructions of the body
/// read and bind in place of `i`. Its groups are the groups that its
/// bindings in the body give (the group of a `Borrow` or a `BorrowPath`,
/// the groups of the source of a `Copy` or a `Child`), or the groups of
/// `i` if a binding has no such groups. The version has the facts of `i`
/// at each node, with two changes:
///
/// - A node that the facts kill `i` at with no binding of it, and that
///   reads it (the `Ret` node of a call that runs a closure value that
///   gives `r` a new value), does not kill the version. A new node right
///   after it ends the version.
/// - A new node after each terminator that can run code of another island
///   (`runs`, [`runs_code`]) ends the version. A node of the body that
///   reads it after that is an `Unbound` error of the mirror: the mirror
///   does not know the value that the other island gives.
///
/// `made` gives the end node of each edge `(n, s)` that a call for another
/// variable put in. Such an edge gets no new node: the end node of the
/// edge ends this version too.
///
/// The new nodes kill only the version, which is not a variable of the
/// facts: `ir_refine::refines` permits them. The variable `i` keeps the
/// facts for the refinement, and no instruction reads or binds it. It gets
/// the groups of the version, so the check of the embedding compares the
/// invalidations of its facts with these groups. The caller checks the
/// mirror (`embed_errors` and `accepts`).
fn split_rebinds(
    out: &mut Vec<EmbedNode>,
    (groups, clos): (&mut Vec<Vec<EmbedGroup>>, &mut Vec<VarKind>),
    i: usize,
    (runs, rc_borrows): (&[Edges], &[(usize, usize)]),
    made: &mut BTreeMap<(usize, usize), usize>,
) {
    let w = groups.len();
    groups.push(copy_groups(groups.get(i).map_or(&[][..], Vec::as_slice)));
    clos.push(None);
    for caps in clos.iter_mut().flatten() {
        for a in caps.iter_mut() {
            if a.0 == i {
                a.0 = w;
            }
        }
    }
    let mut ends: Vec<(usize, Vec<usize>)> = Vec::new();
    for (n, d) in out.iter_mut().enumerate() {
        rename_var(&mut d.instr, i, w);
        if d.uses.contains(&i) {
            d.uses.push(w);
        }
        if d.gen.contains(&i) {
            d.gen.push(w);
        }
        if d.kill.contains(&i) {
            if binds_var(&d.instr, w) || !reads_var(&d.instr, w) {
                d.kill.push(w);
            } else {
                ends.push((n, d.succs.clone()));
            }
        }
    }
    ends.extend(runs.iter().cloned());
    // The groups that the bindings of the version give.
    let mut mine: Vec<EmbedGroup> = Vec::new();
    let mut known = true;
    for (n, d) in out.iter().enumerate() {
        if !binds_var(&d.instr, w) {
            continue;
        }
        // A borrow through an `Rc` handle `h` (B1rc) has the group of the
        // handle place `h.*` too.
        for &(_, h) in rc_borrows.iter().filter(|x| x.0 == n) {
            for g in groups.get(i).map_or(&[][..], Vec::as_slice) {
                if g.root == h
                    && !mine
                        .iter()
                        .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
                {
                    mine.push(EmbedGroup {
                        root: g.root,
                        path: g.path.clone(),
                        wild: g.wild,
                    });
                }
            }
        }
        let add = |g: EmbedGroup, mine: &mut Vec<EmbedGroup>| {
            if !mine
                .iter()
                .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
            {
                mine.push(g);
            }
        };
        match &d.instr {
            EmbedInstr::Borrow { x, .. } => add(
                EmbedGroup {
                    root: *x,
                    path: Vec::new(),
                    wild: false,
                },
                &mut mine,
            ),
            EmbedInstr::BorrowPath { x, path, .. } => add(
                EmbedGroup {
                    root: *x,
                    path: path.clone(),
                    wild: false,
                },
                &mut mine,
            ),
            EmbedInstr::Copy { src, .. } | EmbedInstr::Load { held: src, .. } if *src != w => {
                for g in groups.get(*src).map_or(&[][..], Vec::as_slice) {
                    add(
                        EmbedGroup {
                            root: g.root,
                            path: g.path.clone(),
                            wild: g.wild,
                        },
                        &mut mine,
                    );
                }
            }
            EmbedInstr::Child { src, label, .. } if *src != w => {
                for g in groups.get(*src).map_or(&[][..], Vec::as_slice) {
                    let mut path = g.path.clone();
                    if !g.wild {
                        path.push(*label);
                    }
                    add(
                        EmbedGroup {
                            root: g.root,
                            path,
                            wild: g.wild,
                        },
                        &mut mine,
                    );
                }
            }
            _ => known = false,
        }
    }
    if known && !mine.is_empty() {
        if let Some(g) = groups.get_mut(w) {
            *g = copy_groups(&mine);
        }
        if let Some(g) = groups.get_mut(i) {
            *g = mine;
        }
    }
    // The ends of the version: a new node on each edge out of these nodes.
    // An edge that has an end node of another version already (`made`)
    // gets no second node: that node ends this version too.
    for (n, next) in ends {
        for s in next {
            if let Some(&k) = made.get(&(n, s)) {
                if let Some(d) = out.get_mut(k) {
                    if !d.kill.contains(&w) {
                        d.kill.push(w);
                    }
                }
                continue;
            }
            let k = out.len();
            let Some(d) = out.get_mut(n) else { continue };
            if !d.succs.contains(&s) {
                continue;
            }
            made.insert((n, s), k);
            for x in &mut d.succs {
                if *x == s {
                    *x = k;
                }
            }
            out.push(EmbedNode {
                instr: EmbedInstr::Nop,
                succs: vec![s],
                kill: vec![w],
                uses: Vec::new(),
                gen: Vec::new(),
            });
        }
    }
}

/// One version of [`split_versions`].
struct Version {
    /// The closure variable.
    clo: usize,
    /// The captured references of the version.
    caps: Vec<(usize, bool)>,
    /// The mirror variable of the version.
    var: usize,
}

/// The versions of [`split_versions`].
#[derive(Default)]
struct Versions(Vec<Version>);

impl Versions {
    /// The version of the closure variable `c` with the list `caps`, a new
    /// one if there is none. `None` if `caps` is the kind of `c`, or if
    /// `c` is not a closure variable.
    fn of(
        &mut self,
        c: usize,
        caps: &[(usize, bool)],
        groups: &mut Vec<Vec<EmbedGroup>>,
        clos: &mut Vec<VarKind>,
    ) -> Option<usize> {
        let kind = clos.get(c)?.as_deref()?;
        if kind == caps {
            return None;
        }
        if let Some(x) = self.0.iter().find(|x| x.clo == c && x.caps == caps) {
            return Some(x.var);
        }
        let v = groups.len();
        let g = copy_groups(groups.get(c).map_or(&[][..], Vec::as_slice));
        groups.push(g);
        clos.push(Some(caps.to_vec()));
        self.0.push(Version {
            clo: c,
            caps: caps.to_vec(),
            var: v,
        });
        Some(v)
    }

    /// The closure variables with a version.
    fn split(&self) -> Vec<usize> {
        let mut cs: Vec<usize> = self.0.iter().map(|x| x.clo).collect();
        cs.sort_unstable();
        cs.dedup();
        cs
    }

    /// The versions of the closure variable `c`.
    fn mine(&self, c: usize) -> Vec<usize> {
        self.0
            .iter()
            .filter(|x| x.clo == c)
            .map(|x| x.var)
            .collect()
    }
}

/// The bindings of the closure variable `c` that reach each node of `out`:
/// `c` (a binding of `c` itself, or the entry if `c` is a parameter) or one
/// of its versions `mine` (a `MkClosure` or a `CopyClo` into it). A kill of
/// `c` that binds neither ends the binding.
fn reaching_bindings(out: &[EmbedNode], c: usize, mine: &[usize], param: bool) -> Vec<Vec<usize>> {
    let mut reach: Vec<Vec<usize>> = vec![Vec::new(); out.len()];
    let mut seen = vec![false; out.len()];
    if let Some(x) = reach.first_mut() {
        if param {
            x.push(c);
        }
    }
    let ours = |x: usize| x == c || mine.contains(&x);
    let mut work: Vec<usize> = if out.is_empty() { Vec::new() } else { vec![0] };
    while let Some(n) = work.pop() {
        let Some(d) = out.get(n) else { continue };
        let after: Vec<usize> = match &d.instr {
            EmbedInstr::MkClosure { clo: x, .. }
            | EmbedInstr::CopyClo { dst: x, .. }
            | EmbedInstr::JoinClo { dst: x, .. }
                if ours(*x) =>
            {
                vec![*x]
            }
            _ if d.kill.contains(&c) => Vec::new(),
            _ => reach.get(n).cloned().unwrap_or_default(),
        };
        for &m in &d.succs {
            let Some(r) = reach.get_mut(m) else { continue };
            let mut grew = false;
            for &x in &after {
                if !r.contains(&x) {
                    r.push(x);
                    grew = true;
                }
            }
            if grew || !seen.get(m).copied().unwrap_or(true) {
                if let Some(s) = seen.get_mut(m) {
                    *s = true;
                }
                work.push(m);
            }
        }
    }
    reach
}

/// A copy of a joined closure value that the mirror states with more
/// captures than the facts ([`joined_copy_gens`]).
const JOINED_COPY: Out = "a copy of a part of a value with more closure values";

/// The copies of a joined closure value (`JoinClo`) with the larger change.
///
/// The mirror makes a value with more closure values (`P { a: f, b: g }`)
/// one closure value with the captured references of each one. A copy of
/// a part (`let P(x, y) = p`) copies all of them. The facts are field
/// sensitive: `x` points only into the places of `f`. So a change of a
/// place of `g` invalidates `x` in the mirror, but not in the facts, and the
/// check of the embedding fails (`Gen`). The mirror is not wrong: it holds
/// more captures, and so it is only stricter.
///
/// The variables of the copies are the destinations of the `CopyClo`
/// nodes whose source is the destination of a `JoinClo` or such a copy.
/// If the check of the embedding fails only with `Gen` errors of these
/// variables, each node gets the invalidations of its instruction of these
/// variables (`coarse_gens`). `ir_refine::refines` needs only the
/// invalidations of the facts at a node, so the mirror can have more. The
/// caller uses the mirror only if `embed_errors` and `accepts` hold for
/// it. A `Gen` error of another variable stays: it can show a fault of the
/// facts.
///
/// Returns true if a node gets a new `gen` fact.
fn joined_copy_gens(m: &mut EmbedBody) -> bool {
    let mut copies: BTreeSet<usize> = BTreeSet::new();
    let mut joins: BTreeSet<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::JoinClo { dst, .. } => Some(dst),
            _ => None,
        })
        .collect();
    if joins.is_empty() {
        return false;
    }
    // The copies of a copy too. Each round adds a variable, or stops.
    for _ in 0..=m.nodes.len() {
        let mut grew = false;
        for d in &m.nodes {
            if let EmbedInstr::CopyClo { dst, src } = d.instr {
                if joins.contains(&src) {
                    copies.insert(dst);
                    grew |= joins.insert(dst);
                }
            }
        }
        if !grew {
            break;
        }
    }
    let errs = embed_errors(m);
    let only_copies = !errs.is_empty()
        && errs
            .iter()
            .all(|e| matches!(e, EmbedError::Gen { var, .. } if copies.contains(var)));
    if !only_copies {
        return false;
    }
    let old: Vec<Vec<usize>> = m.nodes.iter().map(|d| d.gen.clone()).collect();
    coarse_gens(m);
    let mut changed = false;
    for (d, before) in m.nodes.iter_mut().zip(old) {
        let wide = std::mem::replace(&mut d.gen, before);
        for v in wide {
            if copies.contains(&v) && !d.gen.contains(&v) {
                d.gen.push(v);
                changed = true;
            }
        }
    }
    changed
}

/// True if the check of the embedding fails on `m` only with
/// [`EmbedError::Gen`] errors.
fn only_gen_errors(m: &EmbedBody) -> bool {
    let errs = embed_errors(m);
    !errs.is_empty() && errs.iter().all(|e| matches!(e, EmbedError::Gen { .. }))
}

/// The `gen` facts of a change that B1 states with more invalidations than
/// the checker (`coarse`): each node gets each variable that its
/// instruction invalidates (`spec_invalidates` of `ir_embed`). A free of a
/// root invalidates each reference with a group of that root. A mutable
/// argument of a call, or a mutable capture of a closure value that the
/// call runs, invalidates each reference with a group below its group
/// (`group_below`), but not the explicit argument that is the reference
/// itself (rule 4). A closure value is invalid when one of its captured
/// references is.
///
/// `ir_refine::refines` needs only the invalidations of the facts at a
/// node, and the mirror can have more. So with these facts the mirror
/// states the larger change. The caller uses the mirror only if
/// `embed_errors` and `accepts` hold for it: a use of a reference after
/// the larger change puts the body out.
fn coarse_gens(m: &mut EmbedBody) {
    /// An argument with its `is_mut` flag.
    type Arg = (usize, bool);
    let groups = &m.groups;
    let clos = &m.clos;
    let caps = |c: usize| clos.get(c).cloned().flatten().unwrap_or_default();
    for d in &mut m.nodes {
        // The mutable effective arguments, each with the explicit argument
        // variable that it is (`None` for a captured reference).
        let (explicit, captured): (Vec<Arg>, Vec<Arg>) = match &d.instr {
            EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => {
                (args.clone(), Vec::new())
            }
            EmbedInstr::Invoke { clo, args } => (args.clone(), caps(*clo)),
            EmbedInstr::InvokeRet { clo, .. } => (Vec::new(), caps(*clo)),
            EmbedInstr::CallClo { args, clos: cs } => {
                (args.clone(), cs.iter().flat_map(|&c| caps(c)).collect())
            }
            _ => (Vec::new(), Vec::new()),
        };
        let muts: Vec<(Option<usize>, &EmbedGroup)> = explicit
            .iter()
            .map(|a| (Some(a.0), a))
            .chain(captured.iter().map(|a| (None, a)))
            .filter(|(_, a)| a.1)
            .flat_map(|(own, a)| groups.get(a.0).into_iter().flatten().map(move |g| (own, g)))
            .collect();
        let free = match d.instr {
            EmbedInstr::Free { x } => Some(x),
            _ => None,
        };
        // The reference `own` (`None` for a captured reference) has a
        // group of `gs` that the instruction invalidates.
        let hit = |own: Option<usize>, gs: &[EmbedGroup]| {
            gs.iter().any(|g| match free {
                Some(x) => g.root == x,
                None => muts
                    .iter()
                    .any(|&(arg, mg)| (own.is_none() || arg != own) && group_below(mg, g)),
            })
        };
        for v in 0..groups.len() {
            let inv = match clos.get(v) {
                Some(Some(cs)) => cs
                    .iter()
                    .any(|&(i, _)| hit(None, groups.get(i).map_or(&[][..], Vec::as_slice))),
                _ => hit(Some(v), groups.get(v).map_or(&[][..], Vec::as_slice)),
            };
            if inv && !d.gen.contains(&v) {
                d.gen.push(v);
            }
        }
    }
}

/// The `gen` facts of the new references (the variables from `first` on):
/// each node whose instruction invalidates one of them gets it in its
/// `gen` (`spec_invalidates` of `ir_embed`: a free of its root, or a
/// mutable argument of a call, or a mutable capture of a closure value that
/// the call runs, above its group). A new reference lives from its borrow
/// to the call right after it, so these facts change no verdict.
fn temp_gens(out: &mut [EmbedNode], groups: &[Vec<EmbedGroup>], clos: &[VarKind], first: usize) {
    for d in out.iter_mut() {
        let mut_groups: Vec<&EmbedGroup> = {
            let caps = |c: usize| clos.get(c).cloned().flatten().unwrap_or_default();
            let eff: Vec<(usize, bool)> = match &d.instr {
                EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => args.clone(),
                EmbedInstr::Invoke { clo, args } => {
                    args.iter().copied().chain(caps(*clo)).collect()
                }
                EmbedInstr::InvokeRet { clo, .. } => caps(*clo),
                EmbedInstr::CallClo { args, clos: cs } => args
                    .iter()
                    .copied()
                    .chain(cs.iter().flat_map(|&c| caps(c)))
                    .collect(),
                _ => Vec::new(),
            };
            eff.iter()
                .filter(|a| a.1)
                .filter_map(|a| groups.get(a.0))
                .flatten()
                .collect()
        };
        for (t, gt) in groups.iter().enumerate().skip(first) {
            let hit = gt.iter().any(|g| match d.instr {
                EmbedInstr::Free { x } => g.root == x,
                _ => mut_groups.iter().any(|m| group_below(m, g)),
            });
            if hit && !d.gen.contains(&t) {
                d.gen.push(t);
            }
        }
    }
}

/// True if body `b` is body `top` or a body inside it.
fn inside(p: &weft_ir::Program, b: BodyId, top: BodyId) -> bool {
    let mut cur = Some(b);
    // A parent has a lower id, so the walk ends.
    for _ in 0..=p.bodies.len() {
        match cur {
            Some(x) if x == top => return true,
            Some(x) => cur = p.bodies.get(x.index()).and_then(|d| d.parent),
            None => return false,
        }
    }
    false
}

/// The frame of the scope capability local `x` around the `scope` node `n`
/// of the mirror `out` ([`scope_binding`]). The local of the scope body
/// starts when the scope starts: a new node before `n` is an `Alloc` of
/// `x`, and each edge into `n` goes to it. The scope body ends the local
/// (its `Dead`). An edge of `n` that does not go into the scope body (the
/// abort of the scope before its body runs) goes through a new node that
/// is a `Free` of `x`. Its `gen` has each variable that the free
/// invalidates (`spec_invalidates` of `ir_embed`), so the check of the
/// facts holds there. The new nodes come after the nodes of the facts.
///
/// # Errors
///
/// The node is the entry, or the mirror has too many nodes.
fn scope_frame(
    out: &mut Vec<EmbedNode>,
    n: usize,
    x: usize,
    into_body: &dyn Fn(usize) -> bool,
    groups: &[Vec<EmbedGroup>],
    clos: &[VarKind],
) -> Result<(), Out> {
    if n == 0 {
        return Err("a scope at the entry");
    }
    let alloc = out.len();
    for d in out.iter_mut() {
        for s in &mut d.succs {
            if *s == n {
                *s = alloc;
            }
        }
    }
    out.push(EmbedNode {
        instr: EmbedInstr::Alloc { x },
        succs: vec![n],
        kill: Vec::new(),
        uses: Vec::new(),
        gen: Vec::new(),
    });
    let rooted = |v: usize| groups.get(v).is_some_and(|g| g.iter().any(|g| g.root == x));
    let gen: Vec<usize> = (0..groups.len())
        .filter(|&v| match clos.get(v) {
            Some(Some(caps)) => caps.iter().any(|&(i, _)| rooted(i)),
            _ => rooted(v),
        })
        .collect();
    let succs = out
        .get(n)
        .map(|d| d.succs.clone())
        .ok_or("a node out of range")?;
    let mut next = Vec::with_capacity(succs.len());
    for t in succs {
        if into_body(t) {
            next.push(t);
            continue;
        }
        next.push(out.len());
        out.push(EmbedNode {
            instr: EmbedInstr::Free { x },
            succs: vec![t],
            kill: Vec::new(),
            uses: Vec::new(),
            gen: gen.clone(),
        });
    }
    if let Some(d) = out.get_mut(n) {
        d.succs = next;
    }
    Ok(())
}

/// B1m: the versions of a local that one node of the island (`local`) uses
/// together, as a map from each version to the version that stands for the
/// group of versions (the first one). Closure values are not joined.
///
/// The versions of a heap slot (`slot_of`: the slot of each version,
/// `holders::SlotVersions`) that one node uses together are joined in the
/// same way. A store into the slot gives one value to all of them (for
/// example `q.r = &q.b[0]` through an `Rc` handle, whose reference points
/// into the handle place and into the object), so the joined variable is
/// a copy of the stored reference. The joined variable has the groups, the
/// kills, the uses and the `gen` facts of each version: the mirror is only
/// stricter.
fn joined_versions(
    f: &FnFacts,
    local: &BTreeMap<usize, usize>,
    (locals, slot_of): (&LocalsOf, &BTreeMap<VarId, usize>),
    clo_vars: &BTreeSet<VarId>,
    gs: &BTreeMap<VarId, Groups>,
) -> BTreeMap<VarId, VarId> {
    let mut at: BTreeMap<(usize, (BodyId, LocalId)), Vec<VarId>> = BTreeMap::new();
    let mut at_slot: BTreeMap<(usize, usize), Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.uses {
        if !local.contains_key(&n.index()) || clo_vars.contains(&v) || !gs.contains_key(&v) {
            continue;
        }
        let e = if let Some(&l) = locals.get(&v) {
            at.entry((n.index(), l)).or_default()
        } else if let Some(&s) = slot_of.get(&v) {
            at_slot.entry((n.index(), s)).or_default()
        } else {
            continue;
        };
        if !e.contains(&v) {
            e.push(v);
        }
    }
    // A union-find: each link goes to a smaller version, so the walk ends.
    let mut up: BTreeMap<VarId, VarId> = BTreeMap::new();
    let top = |up: &BTreeMap<VarId, VarId>, mut v: VarId| {
        while let Some(&u) = up.get(&v) {
            v = u;
        }
        v
    };
    for vs in at.values().chain(at_slot.values()) {
        if let Some((&first, rest)) = vs.split_first() {
            for &w in rest {
                let (a, b) = (top(&up, first), top(&up, w));
                if a != b {
                    up.insert(a.max(b), a.min(b));
                }
            }
        }
    }
    up.keys().map(|&v| (v, top(&up, v))).collect()
}

/// The `Ret` nodes of the calls of an island (`nodes`, global indices, the
/// entry first): for each `Ret` node (a local index) whose call binds a
/// reference, the `Main` node of the call and the bound variable. The
/// `Main` node must be the only node with an edge into the `Ret` node,
/// other than the `Copy` nodes of a re-entry ([`reentered_rets`]). The
/// bound variable is the one kill of the local of the destination that has
/// a group. Each other kill there must be the end of a version.
fn call_rets(
    p: &weft_ir::Program,
    keys: &BTreeMap<usize, NodeKey>,
    nodes: &[usize],
    succs: &[Vec<usize>],
    kill: &[Vec<usize>],
    has_group: &dyn Fn(usize) -> bool,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
) -> Result<BTreeMap<usize, (usize, usize)>, Out> {
    let local: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for (i, &g) in nodes.iter().enumerate() {
        for m in succs.get(g).map_or(&[][..], Vec::as_slice) {
            if let Some(&j) = local.get(m) {
                if let Some(ps) = preds.get_mut(j) {
                    ps.push(i);
                }
            }
        }
    }
    let mut out = BTreeMap::new();
    for (n, &g) in nodes.iter().enumerate() {
        let Some(key) = keys
            .get(&g)
            .filter(|k| k.phase == Phase::Ret && k.at == TERM)
        else {
            continue;
        };
        let k = kill.get(n).map_or(&[][..], Vec::as_slice);
        if k.is_empty() {
            continue;
        }
        // A `perform` is a call with the footprint of the handler (B2,
        // `lemma_perform_is_call`): the clause gives its result at the
        // `resume`, and nothing runs between the `resume` and the `Ret`
        // node. The glue takes such a result only when the `Ret` node
        // follows the `Main` node of the `perform` alone. A `resume` is the
        // same: its result is the value of the handled body (`docs/ir.md`
        // 6.4), a new result for the clause.
        // The `join` of a task gives the result of the task: a run of the
        // handle (`task_rets`). As for a `perform`, a result that does not
        // fit stays an end.
        let Some((dest, perform)) = p
            .bodies
            .get(key.body.index())
            .and_then(|b| b.blocks.get(key.block.index()))
            .and_then(|blk| match &blk.term.kind {
                weft_ir::TermKind::Call { dest, .. } => Some((dest, false)),
                weft_ir::TermKind::Perform { dest, .. }
                | weft_ir::TermKind::Resume { dest, .. }
                | weft_ir::TermKind::Join { dest, .. } => Some((dest, true)),
                _ => None,
            })
        else {
            continue;
        };
        if !dest.proj.is_empty() {
            if perform {
                continue;
            }
            return Err("a result that goes to a part of a local");
        }
        let target = own(p, key.body, dest.local);
        let dsts: Vec<usize> = k
            .iter()
            .copied()
            .filter(|&d| local_of(d) == Some(target) && has_group(d))
            .collect();
        let [dst] = dsts.as_slice() else {
            if dsts.is_empty() || perform {
                continue;
            }
            return Err("a result with more than one version");
        };
        // A re-entry edge of a `multi` resume goes from a `Copy` node into
        // the `Ret` node of the suspension point (`reentry_nodes`): the call
        // returns again on the copy. The other edges come from the call.
        let is_copy = |m: usize| {
            nodes
                .get(m)
                .and_then(|g| keys.get(g))
                .is_some_and(|k| k.phase == Phase::Copy)
        };
        let from_call: Vec<usize> = preds
            .get(n)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .copied()
            .filter(|&m| !is_copy(m))
            .collect();
        let [main] = from_call.as_slice() else {
            if perform {
                continue;
            }
            return Err(RET_PREDS);
        };
        let is_main = |m: usize| {
            nodes.get(m).and_then(|g| keys.get(g)).is_some_and(|m| {
                m.phase == Phase::Main && m.at == TERM && m.body == key.body && m.block == key.block
            })
        };
        let main = if is_main(*main) {
            *main
        } else {
            // A callee that runs a function value of its arguments: the
            // nodes of that run (`Phase::Task` of the call, or the static
            // copy of a closure body, nodes of another body) are between
            // the `Main` node and the `Ret` node. The `Ret` node gets a new
            // node before it ([`reentered_rets`]), or a new result
            // (`fresh_results`).
            let other_body = nodes.get(*main).and_then(|g| keys.get(g)).is_some_and(|m| {
                m.body != key.body
                    || (matches!(m.phase, Phase::Task(_)) && m.block == key.block && m.at == TERM)
            });
            let mains: Vec<usize> = (0..nodes.len()).filter(|&m| is_main(m)).collect();
            match (other_body, mains.as_slice()) {
                (true, [m]) => *m,
                _ if perform => continue,
                _ => return Err("a result node that does not follow its call"),
            }
        };
        out.insert(n, (main, *dst));
    }
    Ok(out)
}

/// The `Main` node of a call whose result `dst` is a reference: a
/// `CallRet`. The result is below the groups of an argument (the one with
/// the longest group paths). Its anchor is the root of each group of that
/// argument (`up` is the length of the group paths, so they must have one
/// length): the callee returns a reference in a group of `dst`
/// (`points_into`), and a group root never dies at a call. So the result
/// can stay valid when the call invalidates the argument (the `in` form of
/// ADR 0005). With more places (B1m), each group of the argument with the
/// path of the result must be a group of `dst`. `None` if no argument is
/// above the result (`fresh_results`).
fn call_ret_instr<'g>(
    args: &[(usize, bool)],
    dst: usize,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> Result<Option<EmbedInstr>, Out> {
    group_of(dst).ok_or("no group")?;
    Ok(
        ret_anchor(args, dst, group_of, true).map(|(arg, up, path)| EmbedInstr::CallRet {
            args: args.to_vec(),
            arg,
            up,
            path,
        }),
    )
}

/// The argument of `args` below whose anchor the result `dst` is, the
/// number of labels up to the anchor and the path of the result
/// ([`call_ret_instr`]). With `own`, a mutable argument that is the
/// argument of the result itself does not count for its anchor (rule 4 of
/// W0301 for the explicit arguments of a call).
fn ret_anchor<'g>(
    args: &[(usize, bool)],
    dst: usize,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
    own: bool,
) -> Option<(usize, usize, Vec<u32>)> {
    let gd = group_of(dst)?;
    let mut best: Option<(usize, usize, Vec<u32>)> = None;
    for (k, &(i, _)) in args.iter().enumerate() {
        let Some(ga) = group_of(i) else { continue };
        let Some(first) = ga.first() else { continue };
        let up = first.path.len();
        if ga.iter().any(|g| g.path.len() != up) {
            continue;
        }
        // The anchor of each group of the argument (its root, a wildcard
        // group for a wildcard group) must survive the call
        // (`spec_anchor_one` of `ir_embed`).
        let anchor_dies = ga.iter().any(|g| {
            let a = EmbedGroup {
                root: g.root,
                path: Vec::new(),
                wild: g.wild,
            };
            // With `own`, the argument itself does not count: its anchor
            // is above it.
            args.iter().any(|&(m, is_mut)| {
                is_mut
                    && !(own && m == i)
                    && group_of(m).is_some_and(|gm| gm.iter().any(|x| group_below(x, &a)))
            })
        });
        if anchor_dies {
            continue;
        }
        // The paths of the result below the first group of the argument.
        let mut paths: Vec<Vec<u32>> = vec![Vec::new()];
        for d in gd {
            if d.root == first.root && d.path.starts_with(&first.path) {
                paths.push(d.path.get(up..).map(<[u32]>::to_vec).unwrap_or_default());
            }
        }
        for path in paths {
            // `d` covers each group of the argument with the path
            // (`spec_result_ok` of `ir_embed`).
            let fits = ga.iter().all(|g| {
                let grown: Vec<u32> = if g.wild {
                    g.path.clone()
                } else {
                    g.path.iter().chain(&path).copied().collect()
                };
                gd.iter().any(|d| covers(d, g.root, &grown, g.wild))
            });
            if fits && best.as_ref().is_none_or(|b| up > b.1) {
                best = Some((k, up, path));
            }
        }
    }
    best
}

/// The handle of a task or the result of its `join`, with a mirror that
/// does not hold (`task_binds`, `task_rets`).
const TASK_MIRROR: Out = "a task handle or a task result that the mirror does not state";

/// The result of a task that the mirror cannot state: no captured
/// reference of the task is above it (`task_ret_instr`).
const TASK_RET: Out = "a result of a task that no captured reference is above";

/// The `Main` node of the `join` of a task whose result `dst` is a
/// reference: an `InvokeRet` of the handle `clo`, with the captured
/// references `caps` of the task. The task can reach only what it captures,
/// so its result is below a captured reference. As for a `CallRet`
/// ([`call_ret_instr`]), the result is below the groups of the captured
/// reference with the longest group paths, its anchor is the root of each
/// group, and each group of the captured reference with the path of the
/// result must be a group of `dst`. A run has no explicit argument, so no
/// mutable captured reference can be at or above the anchor
/// (`spec_anchor_cap_one` of `ir_embed`). `None` if no captured reference
/// fits. The mirror then has no result (no new result: that would read the
/// task rules of the checker).
fn task_ret_instr<'g>(
    clo: usize,
    caps: &[(usize, bool)],
    dst: usize,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> Option<EmbedInstr> {
    let (arg, up, path) = ret_anchor(caps, dst, group_of, false)?;
    Some(EmbedInstr::InvokeRet { clo, arg, up, path })
}

/// The new closure values of the makers that capture closure values and
/// references ([`Retry::clo_refs`]). For each one `(n, refs)`: the node `n`
/// is a `JoinClo` of the closure values, and a new closure value `t` (the
/// next variable of `temps`, after the `nv` variables of the facts)
/// captures `refs` (`MkClosure`), at a new node right before `n`. The node
/// `n` holds `t` too, and uses it. Nothing runs between the two nodes, so
/// the references are valid at the new node when the facts use them at `n`.
/// `closure_kinds` then gives `t` its captured references with the flags of
/// the runs of the family of `n`.
///
/// Returns, for each index of `temps` that is such a closure value, the new
/// node and the groups of the variable: each group of `refs`.
fn clo_ref_temps<'g>(
    out: &mut Vec<EmbedNode>,
    temps: &mut Vec<(usize, EmbedInstr, EmbedGroup)>,
    nv: usize,
    makers: &[(usize, Vec<usize>)],
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> BTreeMap<usize, (usize, Vec<EmbedGroup>)> {
    let mut made = BTreeMap::new();
    for (n, refs) in makers {
        let t = nv + temps.len();
        let k = out.len();
        let caps: Vec<(usize, bool)> = refs.iter().map(|&i| (i, false)).collect();
        insert_before(out, *n, EmbedInstr::MkClosure { clo: t, caps });
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![t];
            x.uses.clone_from(refs);
        }
        if let Some(d) = out.get_mut(*n) {
            if let EmbedInstr::JoinClo { srcs, .. } = &mut d.instr {
                srcs.push(t);
            }
            d.uses.push(t);
        }
        let mut gt: Vec<EmbedGroup> = Vec::new();
        for &i in refs {
            for g in copy_groups(group_of(i).unwrap_or(&[])) {
                if !gt
                    .iter()
                    .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
                {
                    gt.push(g);
                }
            }
        }
        made.insert(temps.len(), (k, gt));
        // The entry of `temps` only keeps the index: the loop of `temps`
        // makes no node for it.
        temps.push((
            *n,
            EmbedInstr::Nop,
            EmbedGroup {
                root: 0,
                path: Vec::new(),
                wild: false,
            },
        ));
    }
    made
}

/// The `join`s of tasks with a result whose run also gets the closure
/// values that the `Kept` captures of the task read (`kept_runs_add`): a
/// `CallClo` of the handle and of these values. For each one `(n, dst,
/// cs)`: a new closure value `t` holds the closure values `cs` (`JoinClo`,
/// with the captured references of each one, one list after the other), at
/// a new node right before the run. The run is a run of `t` whose result
/// `dst` is below a captured reference of `t` (`task_ret_instr`). The run
/// passes the same references as the `CallClo`. The new value lives from its
/// node to the run, and the new node is the only node between them, so the
/// `gen` facts of `t` are the invalidations of the run (`temp_gens`).
///
/// # Errors
///
/// [`TASK_RET`] if no captured reference is above the result.
fn kept_task_rets(
    out: &mut Vec<EmbedNode>,
    groups: &mut Vec<Vec<EmbedGroup>>,
    clos: &mut Vec<VarKind>,
    rets: &[(usize, usize, Vec<usize>)],
) -> Result<(), Out> {
    for (n, dst, cs) in rets {
        let t = groups.len();
        let mut caps: Vec<(usize, bool)> = Vec::new();
        let mut gt: Vec<EmbedGroup> = Vec::new();
        for &c in cs {
            caps.extend(clos.get(c).cloned().flatten().ok_or(TASK_RET)?);
            for g in copy_groups(groups.get(c).map_or(&[][..], Vec::as_slice)) {
                if !gt
                    .iter()
                    .any(|x| x.root == g.root && x.path == g.path && x.wild == g.wild)
                {
                    gt.push(g);
                }
            }
        }
        let instr = {
            let group_of = |i: usize| groups.get(i).map(Vec::as_slice);
            task_ret_instr(t, &caps, *dst, &group_of).ok_or(TASK_RET)?
        };
        groups.push(gt);
        clos.push(Some(caps));
        let k = out.len();
        insert_before(
            out,
            *n,
            EmbedInstr::JoinClo {
                dst: t,
                srcs: cs.clone(),
            },
        );
        if let Some(x) = out.get_mut(k) {
            x.kill = vec![t];
            x.uses.clone_from(cs);
        }
        if let Some(d) = out.get_mut(*n) {
            d.instr = instr;
            d.uses.push(t);
        }
        temp_gens(out, groups, clos, t);
    }
    Ok(())
}

/// A change of place `m` that no used reference names (for example
/// `mut(w.entities)` with a reference to `w`): the call changes the used
/// reference with the nearest place above `m`, or a used reference such
/// that each change at the node is at or below its place in the run
/// (`writes_via`, also with more places). In B1 the callee can then
/// change each group below that reference. This is more than the change
/// of `m`, so each variable below the group of that reference must be in
/// `gen` (the checker invalidates it). Otherwise B1 cannot state the change.
/// `Ok(false)` if no used reference is above `m`.
fn widen_mut<'g>(
    f: &FnFacts,
    m: PlaceId,
    args: &mut [(usize, bool)],
    place_of: &dyn Fn(usize) -> Option<Option<PlaceId>>,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
    gen_here: &[usize],
    nv: usize,
) -> Result<bool, Out> {
    const WHY: Out = "a change of a place with no reference to it";
    let mut best: Option<(usize, usize)> = None;
    for (k, &(i, _)) in args.iter().enumerate() {
        // `Some(None)`: each change at the node is at or below the place of
        // the reference in the run (`writes_via`).
        let depth = match place_of(i) {
            Some(None) => usize::MAX,
            Some(Some(pl)) if strictly_above(f, pl, m) => place_depth(f, pl),
            _ => continue,
        };
        if best.is_none_or(|(_, d)| depth > d) {
            best = Some((k, depth));
        }
    }
    let Some((k, _)) = best else {
        return Ok(false);
    };
    let a = args.get(k).map(|x| x.0).ok_or(WHY)?;
    let ga = group_of(a).ok_or(WHY)?;
    for v in (0..nv).filter(|&v| v != a) {
        let Some(gv) = group_of(v) else { continue };
        let below = ga.iter().any(|m| gv.iter().any(|p| group_below(m, p)));
        if below && !gen_here.contains(&v) {
            return Err(WHY);
        }
    }
    if let Some(x) = args.get_mut(k) {
        x.1 = true;
    }
    Ok(true)
}

/// The family of variable `c`: the root of its tree in `up`.
fn find(up: &[usize], mut c: usize) -> usize {
    for _ in 0..up.len() {
        match up.get(c) {
            Some(&u) if u != c => c = u,
            _ => break,
        }
    }
    c
}

/// The runs that miss a closure value that the `Kept` captures of the run
/// closure value read ([`kept_runs_ok`]): the run gets the closure variable
/// of each such local, and of each local that an added closure value keeps
/// (the run of the added value runs it too). Only a local with exactly one closure variable in
/// the mirror is added: that variable is the value that the cell holds at
/// the run, if it is bound there (`embed_errors` finds an unbound use). An
/// `Invoke` becomes a `CallClo` of the invoked value and the added values.
/// The node uses the added variables too: the mirror uses more than the
/// facts, and `refines` permits that. The node does not kill an added
/// variable: the run reads the value before the run gives the cell a new
/// one.
///
/// Returns true if a run changed.
fn kept_runs_add(
    out: &mut [EmbedNode],
    nv: usize,
    is_clo: &dyn Fn(usize) -> bool,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
) -> bool {
    let mut up: Vec<usize> = (0..nv).collect();
    for d in out.iter() {
        if let EmbedInstr::CopyClo { dst, src } = d.instr {
            let (a, b) = (find(&up, dst), find(&up, src));
            if let Some(x) = up.get_mut(a) {
                *x = b;
            }
        }
    }
    let mut kept: BTreeMap<usize, BTreeSet<(BodyId, LocalId)>> = BTreeMap::new();
    for d in out.iter() {
        if let EmbedInstr::MkClosure { clo, .. } = d.instr {
            for &i in &d.uses {
                if let Some(l) = local_of(i).filter(|_| is_clo(i)) {
                    kept.entry(find(&up, clo)).or_default().insert(l);
                }
            }
        }
    }
    // The one closure variable of each local, if it has exactly one.
    let mut of_local: BTreeMap<(BodyId, LocalId), Option<usize>> = BTreeMap::new();
    for i in (0..nv).filter(|&i| is_clo(i)) {
        if let Some(l) = local_of(i) {
            of_local
                .entry(l)
                .and_modify(|x| *x = None)
                .or_insert(Some(i));
        }
    }
    let mut changed = false;
    for d in out.iter_mut() {
        let clos: Vec<usize> = match &d.instr {
            EmbedInstr::Invoke { clo, .. } => vec![*clo],
            EmbedInstr::CallClo { clos, .. } => clos.clone(),
            _ => continue,
        };
        let mut added: Vec<usize> = Vec::new();
        // An added closure value can keep closure values too (`|| x` with a
        // kept `x` that keeps `y`): the walk also reads the added ones.
        let mut at = 0;
        while let Some(&c) = clos.get(at).or_else(|| added.get(at - clos.len())) {
            at += 1;
            for l in kept.get(&find(&up, c)).into_iter().flatten() {
                if clos
                    .iter()
                    .chain(&added)
                    .any(|&c2| local_of(c2) == Some(*l))
                {
                    continue;
                }
                if let Some(Some(i)) = of_local.get(l) {
                    added.push(*i);
                }
            }
        }
        if added.is_empty() {
            continue;
        }
        let instr = std::mem::replace(&mut d.instr, EmbedInstr::Nop);
        d.instr = match instr {
            EmbedInstr::Invoke { clo, args } => EmbedInstr::CallClo {
                args,
                clos: std::iter::once(clo).chain(added.iter().copied()).collect(),
            },
            EmbedInstr::CallClo { args, mut clos } => {
                clos.extend(added.iter().copied());
                EmbedInstr::CallClo { args, clos }
            }
            other => other,
        };
        for i in added {
            if !d.uses.contains(&i) {
                d.uses.push(i);
            }
            // The run reads the value that the cell holds before it runs. A
            // kill of the variable at the node (the run gives the cell a new
            // value) would make it unbound for that read: the node keeps the
            // old value. A mirror with fewer kills only has more invalid
            // variables (`ir_refine::refines` permits it).
            d.kill.retain(|&x| x != i);
        }
        changed = true;
    }
    changed
}

/// The closure values that the `Kept` captures of a closure read are not
/// captured references of the maker (`statement_binding`): the closure
/// reads the cell of the variable when it runs. So each run of a closure
/// value of the family of the maker (an `Invoke`, or a `CallClo` that gets
/// it) must also get a closure value of each such variable: the run then
/// passes the captured references of the value that the cell holds at
/// that time. A `MkClosure` node uses these closure values.
fn kept_runs_ok(
    out: &[EmbedNode],
    nv: usize,
    is_clo: &dyn Fn(usize) -> bool,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
) -> bool {
    let mut up: Vec<usize> = (0..nv).collect();
    for d in out {
        if let EmbedInstr::CopyClo { dst, src } = d.instr {
            let (a, b) = (find(&up, dst), find(&up, src));
            if let Some(x) = up.get_mut(a) {
                *x = b;
            }
        }
    }
    let mut kept: BTreeMap<usize, BTreeSet<Option<(BodyId, LocalId)>>> = BTreeMap::new();
    for d in out {
        if let EmbedInstr::MkClosure { clo, .. } = d.instr {
            for &i in &d.uses {
                if is_clo(i) {
                    kept.entry(find(&up, clo)).or_default().insert(local_of(i));
                }
            }
        }
    }
    out.iter().all(|d| {
        let clos: &[usize] = match &d.instr {
            EmbedInstr::Invoke { clo, .. } => std::slice::from_ref(clo),
            EmbedInstr::CallClo { clos, .. } => clos,
            _ => return true,
        };
        clos.iter().all(|&c| {
            kept.get(&find(&up, c)).is_none_or(|ls| {
                ls.iter()
                    .all(|l| l.is_some() && clos.iter().any(|&c2| local_of(c2) == *l))
            })
        })
    })
}

/// B2+: the wide closure values of the mirror (`EmbedBody::wide`): each
/// closure value that a `MkClosure`, a `CopyClo` or a `JoinClo` binds with
/// other captured references than its kind, and each closure value that a
/// copy or a join of a wide closure value binds. An empty list if there is
/// none. The verified check (`ir_embed::spec_kinds_ok`) decides if the kind
/// of each one covers what the instruction gives it.
fn wide_vars(out: &[EmbedNode], clos: &[VarKind]) -> Vec<bool> {
    let kind = |c: usize| clos.get(c).and_then(Option::as_ref);
    let mut wide = vec![false; clos.len()];
    for d in out {
        let (dst, given): (usize, Option<Vec<(usize, bool)>>) = match &d.instr {
            EmbedInstr::MkClosure { clo, caps } => (*clo, Some(caps.clone())),
            EmbedInstr::CopyClo { dst, src } => (*dst, kind(*src).cloned()),
            EmbedInstr::JoinClo { dst, srcs } => {
                let all: Option<Vec<Vec<(usize, bool)>>> =
                    srcs.iter().map(|&c| kind(c).cloned()).collect();
                (*dst, all.map(|l| l.concat()))
            }
            _ => continue,
        };
        if kind(dst).cloned() != given {
            if let Some(w) = wide.get_mut(dst) {
                *w = true;
            }
        }
    }
    // A copy or a join of a wide closure value is wide.
    let mut changed = true;
    while changed {
        changed = false;
        for d in out {
            let (dst, srcs): (usize, &[usize]) = match &d.instr {
                EmbedInstr::CopyClo { dst, src } => (*dst, std::slice::from_ref(src)),
                EmbedInstr::JoinClo { dst, srcs } => (*dst, srcs),
                _ => continue,
            };
            let from_wide = srcs.iter().any(|&c| wide.get(c).copied().unwrap_or(false));
            if from_wide {
                if let Some(w) = wide.get_mut(dst) {
                    if !*w {
                        *w = true;
                        changed = true;
                    }
                }
            }
        }
    }
    if wide.contains(&true) {
        wide
    } else {
        Vec::new()
    }
}

/// B2+: the kind of each variable of a mirror (`EmbedBody::clos`): the
/// captured references of each closure value, `None` for a reference.
///
/// A copy joins its two closure values into one family. Each closure value
/// of a family has one list of captured references: the references that
/// its makers capture. All the makers of a family must capture the same
/// references. With `merge`, a family whose makers capture other references
/// captures the references of all of them, in the order of the makers, and
/// each maker uses them. A closure value with more captures is only
/// stricter. With `own` too, each maker keeps its own captured references
/// (with the `is_mut` flags of the family), and the kind of the closure
/// variable is the list of the family: [`split_versions`] then gives such a
/// maker a version of its own. A `JoinClo` gives its
/// family the captured references of the families of its sources, one list
/// after the other, and a run of it is a run of each of them. The `is_mut` flag of a
/// captured reference is true when a node that runs a closure value of the
/// family (an `Invoke` of it, or a `CallClo` with it) changes the place of
/// the reference (`mutated(i, n)`: `mutates_at`), or passes the reference
/// as a mutable explicit argument. With `unmade`, a family with no maker
/// that no instruction binds or reads has no captured references. With
/// `merge` and not `own`, a family that holds other families can also have
/// makers: each maker captures the references of the families that it
/// holds, if its own captured references are among them.
///
/// A family that holds itself, or that holds other families at other
/// joins, is wide: it captures each reference of each family that it holds,
/// one time, and each maker of it keeps its own captured references
/// ([`wide_vars`]). With `covers`, a family whose makers capture other
/// references is wide in the same way.
///
/// # Errors
///
/// A family with no maker in the mirror ([`NO_MAKER`]), with makers that capture other
/// references (if not `merge` and not `covers`), or a family that holds other families and
/// also has a maker (with `merge`: a maker with a captured reference that
/// the family does not hold).
fn closure_kinds(
    out: &mut [EmbedNode],
    nv: usize,
    is_clo: &dyn Fn(usize) -> bool,
    mutated: &dyn Fn(usize, usize) -> bool,
    (merge, own, unmade, covers): (bool, bool, bool, bool),
) -> Result<Vec<VarKind>, Out> {
    // The family of each variable (union-find over the copies).
    let mut up: Vec<usize> = (0..nv).collect();
    for d in out.iter() {
        if let EmbedInstr::CopyClo { dst, src } = d.instr {
            let (a, b) = (find(&up, dst), find(&up, src));
            if let Some(x) = up.get_mut(a) {
                *x = b;
            }
        }
    }
    // The captured references of each family, and the nodes that run it.
    // A `JoinClo` gives its family the families of its sources (`joins`).
    let mut caps_of: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut makers: BTreeMap<usize, Vec<Vec<usize>>> = BTreeMap::new();
    let mut joins: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    // The families with joins of other families: they are wide (each
    // family that they hold, in one list).
    let mut multi: BTreeSet<usize> = BTreeSet::new();
    let mut runs: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (n, d) in out.iter().enumerate() {
        match &d.instr {
            EmbedInstr::MkClosure { clo, caps } => {
                let vs: Vec<usize> = caps.iter().map(|c| c.0).collect();
                makers.entry(find(&up, *clo)).or_default().push(vs);
            }
            EmbedInstr::JoinClo { dst, srcs } => {
                let fam = find(&up, *dst);
                let fs: Vec<usize> = srcs.iter().map(|&c| find(&up, c)).collect();
                match joins.get_mut(&fam) {
                    Some(old) if *old != fs => {
                        for f in fs {
                            if !old.contains(&f) {
                                old.push(f);
                            }
                        }
                        multi.insert(fam);
                    }
                    Some(_) => {}
                    None => {
                        joins.insert(fam, fs);
                    }
                }
            }
            EmbedInstr::Invoke { clo, .. } | EmbedInstr::InvokeRet { clo, .. } => {
                let fam = find(&up, *clo);
                runs.entry(fam).or_default().push(n);
            }
            EmbedInstr::CallClo { clos, .. } => {
                for &c in clos {
                    let fam = find(&up, c);
                    runs.entry(fam).or_default().push(n);
                }
            }
            _ => {}
        }
    }
    // Makers of one family with other captures: each maker of the family
    // captures the references of all its makers, in the order of the
    // makers. With `merge`, each maker captures all of them: the caller
    // checks that mirror. With `covers`, the family is wide and each maker
    // keeps its own captured references (`mixed`).
    let mut mixed: BTreeSet<usize> = BTreeSet::new();
    for (fam, lists) in makers {
        let mut all: Vec<usize> = Vec::new();
        for i in lists.iter().flatten() {
            if !all.contains(i) {
                all.push(*i);
            }
        }
        if !merge && lists.iter().any(|l| *l != all) {
            if !covers {
                return Err(OTHER_CAPTURES);
            }
            mixed.insert(fam);
        }
        caps_of.insert(fam, all);
    }
    // With `merge` (and no versions), a family that holds other families
    // and also has makers: each maker captures the references of the
    // families that it holds (as the copies of a `JoinClo`), if its own
    // captured references are among them (checked below).
    let mut joined_makers: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    if merge && !own {
        for f in joins.keys() {
            if let Some(all) = caps_of.remove(f) {
                joined_makers.insert(*f, all);
            }
        }
    }
    if joins.keys().any(|f| caps_of.contains_key(f)) {
        return Err(OTHER_CAPTURES);
    }
    // A run of a family that holds other families can run each of them
    // (`JoinClo`): the runs of a family are its own runs and the runs of
    // each family that holds it. The walk stops after one round for each
    // family, so a family that holds itself is out.
    let fams = joins.len() + caps_of.len();
    for _ in 0..=fams {
        let mut changed = false;
        for (fam, fs) in &joins {
            let rs = runs.get(fam).cloned().unwrap_or_default();
            for f in fs {
                let e = runs.entry(*f).or_default();
                for &n in &rs {
                    if !e.contains(&n) {
                        e.push(n);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    // The flag of the captured reference `i` of family `fam`: a run of the
    // family passes the reference as a mutable explicit argument, or
    // changes its place.
    let flag = |fam: usize, i: usize| {
        let rs = runs.get(&fam).map_or(&[][..], Vec::as_slice);
        rs.iter().any(|&n| {
            mutated(i, n)
                || out.get(n).is_some_and(|d| match &d.instr {
                    EmbedInstr::Invoke { args, .. } | EmbedInstr::CallClo { args, .. } => {
                        args.contains(&(i, true))
                    }
                    _ => false,
                })
        })
    };
    let mut full: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for (fam, vs) in &caps_of {
        full.insert(*fam, vs.iter().map(|&i| (i, flag(*fam, i))).collect());
    }
    // The captured references of a family that holds other families: the
    // captured references of each one, one list after the other.
    for _ in 0..=fams {
        let mut changed = false;
        for (fam, fs) in &joins {
            if full.contains_key(fam) || multi.contains(fam) {
                continue;
            }
            if fs.iter().all(|f| full.contains_key(f)) {
                let caps: Vec<(usize, bool)> = fs
                    .iter()
                    .filter_map(|f| full.get(f))
                    .flatten()
                    .copied()
                    .collect();
                full.insert(*fam, caps);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    // A family that holds itself (`fs = Next(c, fs)`), or that holds
    // other families at other joins, has no list of each one after the
    // other. It is wide: it captures each reference of each family that it
    // holds (through more joins too), one time, with a flag that is true if
    // the flag of one of them is true. Such a list covers the captured
    // references of each value of the family (`EmbedBody::wide`).
    let wide_fams: Vec<usize> = joins
        .keys()
        .copied()
        .filter(|f| !full.contains_key(f))
        .collect();
    let mut wide_caps: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for &f in &wide_fams {
        let mut seen: Vec<usize> = vec![f];
        let mut k = 0;
        let mut caps: Vec<(usize, bool)> = Vec::new();
        while let Some(&g) = seen.get(k) {
            k += 1;
            for &(i, m) in full.get(&g).map_or(&[][..], Vec::as_slice) {
                match caps.iter_mut().find(|x| x.0 == i) {
                    Some(x) => x.1 |= m,
                    None => caps.push((i, m)),
                }
            }
            for &h in joins.get(&g).map_or(&[][..], Vec::as_slice) {
                if !seen.contains(&h) {
                    seen.push(h);
                }
            }
        }
        wide_caps.insert(f, caps);
    }
    full.extend(wide_caps);
    for (f, mine) in &joined_makers {
        let held = full.get(f).map_or(&[][..], Vec::as_slice);
        if !mine.iter().all(|i| held.iter().any(|x| x.0 == *i)) {
            // A family that holds itself or other families (`fs =
            // Next(c, fs)`), with a maker that captures a reference that
            // the families that it holds do not capture (`g = || v.clear()`
            // and then `g = f` for an `f` of `fs`). With `covers`, the
            // family is wide: it captures each reference of the families
            // that it holds and each reference of its makers, and each
            // maker keeps its own captured references (`mixed`). A closure
            // value with more captures is only stricter.
            if !covers {
                return Err(OTHER_CAPTURES);
            }
            let mut caps = held.to_vec();
            for &i in mine {
                if !caps.iter().any(|x| x.0 == i) {
                    caps.push((i, flag(*f, i)));
                }
            }
            full.insert(*f, caps);
            mixed.insert(*f);
        }
    }
    for d in out.iter_mut() {
        if let EmbedInstr::MkClosure { clo, caps } = &mut d.instr {
            if let Some(c) = full.get(&find(&up, *clo)) {
                let fam = find(&up, *clo);
                if own || wide_fams.contains(&fam) || mixed.contains(&fam) {
                    // The own captured references of the maker, with the
                    // flags of the family.
                    let mine: Vec<usize> = caps.iter().map(|x| x.0).collect();
                    caps.clone_from(c);
                    caps.retain(|x| mine.contains(&x.0));
                } else {
                    caps.clone_from(c);
                }
                // A maker uses each reference that it captures.
                for &(i, _) in caps.iter() {
                    if !d.uses.contains(&i) {
                        d.uses.push(i);
                    }
                }
            }
        }
    }
    // With `unmade`, the families that an instruction binds or reads: a
    // family with no maker and none of these has no captured references.
    let none: Vec<(usize, bool)> = Vec::new();
    let touched: BTreeSet<usize> = out
        .iter()
        .flat_map(|d| match &d.instr {
            EmbedInstr::MkClosure { clo, .. }
            | EmbedInstr::Invoke { clo, .. }
            | EmbedInstr::InvokeRet { clo, .. } => vec![*clo],
            EmbedInstr::CopyClo { dst, src } => vec![*dst, *src],
            EmbedInstr::JoinClo { dst, srcs } => {
                srcs.iter().copied().chain(std::iter::once(*dst)).collect()
            }
            EmbedInstr::CallClo { clos, .. } => clos.clone(),
            _ => Vec::new(),
        })
        .map(|c| find(&up, c))
        .collect();
    let mut kinds = vec![None; nv];
    for (i, k) in kinds.iter_mut().enumerate() {
        if is_clo(i) {
            let caps = full
                .get(&find(&up, i))
                .or_else(|| (unmade && !touched.contains(&find(&up, i))).then_some(&none))
                .ok_or(NO_MAKER)?;
            *k = Some(caps.clone());
        }
    }
    Ok(kinds)
}

/// The closure values of the mirror `out` that get their captured
/// references from the closure value `clo`: `clo`, and each destination of
/// a `CopyClo` or a `JoinClo` with a source in the family.
fn closure_family(out: &[EmbedNode], clo: usize) -> BTreeSet<usize> {
    let mut family = BTreeSet::from([clo]);
    loop {
        let before = family.len();
        for d in out {
            match &d.instr {
                EmbedInstr::CopyClo { dst, src } if family.contains(src) => {
                    family.insert(*dst);
                }
                EmbedInstr::JoinClo { dst, srcs } if srcs.iter().any(|v| family.contains(v)) => {
                    family.insert(*dst);
                }
                _ => {}
            }
        }
        if family.len() == before {
            return family;
        }
    }
}

/// The list `list` of the arguments of a call or of the captured
/// references of a maker at the join `j` ([`apply_join`]): the first version
/// of the join is the new variable `x`, and the other versions go away. The
/// argument is mutable if one of the versions is.
fn joined_list(list: &[(usize, bool)], j: &PartJoin, x: usize) -> Vec<(usize, bool)> {
    let is_mut = list.iter().any(|a| j.members.contains(&a.0) && a.1);
    let mut new: Vec<(usize, bool)> = Vec::new();
    for &(v, m) in list {
        if j.members.contains(&v) || v == x {
            if !new.iter().any(|a| a.0 == x) {
                new.push((x, is_mut));
            }
        } else {
            new.push((v, m));
        }
    }
    new
}

/// True if `name` is the name of a variable "the copy of the frame that `f`
/// runs" (`handlers::frame_vars`).
fn frame_runs_var(name: &str) -> bool {
    name.starts_with(super::handlers::FRAME_RUNS) && name.ends_with("` runs")
}

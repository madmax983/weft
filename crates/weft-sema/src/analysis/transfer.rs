//! The transfer functions of the analysis (`docs/ir.md` 6.6).
//!
//! There is one function for each statement kind and for each terminator
//! kind: `Switch`, `Goto`, `Return`, the terminators with no effect on the
//! state, a `Call` of a function item, which applies the summary of the
//! callee (`super::apply`, stage F5), a `Perform` through the capability of
//! a caller (`super::unknown`, stage F6), and a `Call` of a function value
//! that the body knows: a closure of the component or an item (stage F11,
//! [`value_out`]). The other terminators that run another body give
//! [`AlphaError::Later`]. A run node that changes a place of a local that
//! can hold a linear value can put one there.
//!
//! - `Ref(q)` gives `refs = α(q)` and the handle places of each `Deref(Rc)`
//!   on `q`.
//! - `Use(copy q)` gives the value at `q`, with the structure of its move
//!   paths. `Use(move q)` gives it too, and then `q` has no value.
//! - An aggregate gives the values of its operands as its parts. A closure
//!   aggregate gives the closure, the cell roots of its `ByRef` captures and
//!   what its `ByMove` captures hold.
//! - α of `Deref(Ref)` reads the state: the places that the reference points
//!   into ([`held_at`]).

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use weft_facts::{FnFacts, PlaceId};
use weft_ir::ty::AdtKind;
use weft_ir::{
    AggKind, BodyId, Const, LocalId, Operand, Place, Program, Proj, Rvalue, StmtKind, TermKind, Ty,
    TyId, TyTable,
};

use super::apply::Give;
use super::domain::{AbsVal, FnVal, Key, PathStep, State, Tree};
use crate::factgen::alpha::{self, Alpha, AlphaError, Role, Roots};
use crate::props::ir_props;

/// What the transfer functions read and write besides the state: the IR, the
/// types, and the places of the facts of the component.
pub struct Cx<'a> {
    /// The program.
    pub p: &'a Program,
    /// The types. α adds the instances of generic field types.
    pub tys: &'a mut TyTable,
    /// The facts of the component: α adds its roots and places here.
    pub facts: &'a mut FnFacts,
    /// The roots of the component.
    pub roots: &'a mut Roots,
    /// The summary of each function that a call can run.
    pub sums: &'a super::summary::Summaries,
    /// The blocks of the component that are in a cycle of the CFG.
    pub cycles: &'a super::widen::Cycles,
    /// The handlers of the component: the handled bodies that run now, and
    /// what the runs of each handler found (plan stage F14).
    pub hx: &'a mut super::clause::Handlers,
}

/// The state on an edge of a test of a dispatch (plan stage R0z Z6).
///
/// It is the state `st` where the function values of the closure value
/// `value` (`weft_ir::Dispatch`) are only those of a closure for which `keep`
/// is true. `None` if no function value stays: the edge gets no state (the arm
/// or the rest of the tests is dead).
///
/// The analysis (`super::edges`) and the facts (the same function, through
/// `crate::factgen` `emit_blocks`) make the same cut. A value that is not a
/// closure (`Unknown`, a value of a caller, a function item) never stays:
/// `super::edges` notes such a value at the first test (`DISPATCH_MISS`).
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn dispatch_cut(
    p: &Program,
    body: BodyId,
    st: &State,
    value: &weft_ir::Place,
    keep: &dyn Fn(weft_ir::ClosureId) -> bool,
) -> Result<Option<State>, AlphaError> {
    let k = key(p, body, value.local)?;
    let mut out = st.clone();
    let any = out.cut_fns(k, &|f| match f {
        FnVal::Closure(c) | FnVal::Made(c, _) => keep(*c),
        _ => false,
    });
    Ok(any.then_some(out))
}

/// True if each function value of the closure value `value` in state `st`
/// is a closure of `known` (plan stage R0z Z6): the first test of a dispatch.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn dispatch_known(
    p: &Program,
    body: BodyId,
    st: &State,
    value: &weft_ir::Place,
    known: &dyn Fn(weft_ir::ClosureId) -> bool,
) -> Result<bool, AlphaError> {
    let k = key(p, body, value.local)?;
    Ok(st.value(k, &[]).flat().fns.iter().all(|f| match f {
        FnVal::Closure(c) | FnVal::Made(c, _) => known(*c),
        _ => false,
    }))
}

/// The key of local `l` of body `body`: the site local of an upvar local.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn key(p: &Program, body: BodyId, l: LocalId) -> Result<Key, AlphaError> {
    alpha::owner_local(p, body, l)
}

/// The place as a move path: its local and its steps.
///
/// A place is a move path if each projection is a field or a variant. `None`
/// for a place through a dereference, an index,
/// the elements or a split, and for a place at or below a `Kept` capture of
/// a closure body: it is the cell of a variable of the maker (`docs/ir.md`
/// 5.1.7), not a part of the environment.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn move_path(
    p: &Program,
    body: BodyId,
    place: &Place,
) -> Result<Option<(Key, Vec<PathStep>)>, AlphaError> {
    // A captured capability is a part of the environment too (stage R0d):
    // its field holds the value that stands for it (`factgen::env_value`).
    if let Some((_, _, mode)) = alpha::env_capture(p, body, place) {
        if !matches!(
            mode,
            weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::ByMove | weft_ir::CaptureMode::Cap
        ) {
            return Ok(None);
        }
    }
    // A capture through the environment local of a copy region (plan stage
    // R0k-b2) is a cell that the closure value holds, not a part of the
    // value: no move path.
    if matches!(
        p.body(body).and_then(|b| b.local_kind(place.local)),
        Some(weft_ir::LocalKind::CopyEnv(_))
    ) {
        return Ok(None);
    }
    let k = key(p, body, place.local)?;
    let mut path = Vec::new();
    for pr in &place.proj {
        match pr {
            Proj::Field(f) => path.push(PathStep::Field(f.0)),
            Proj::Variant(v) => path.push(PathStep::Variant(v.0)),
            _ => return Ok(None),
        }
    }
    Ok(Some((k, path)))
}

/// The variable of the maker that a whole `Kept` capture `place` names.
///
/// In an instantiated closure body (`docs/ir.md` 6.5) a new value of the
/// capture is a new value of the variable (a strong update), as at an
/// assignment of the variable in the maker.
///
/// # Errors
///
/// The errors of α.
pub fn kept_whole(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    place: &Place,
) -> Result<Option<Key>, AlphaError> {
    if place.proj.len() != 1 || !cx.roots.is_instantiated(alpha::unit_root(cx.p, body)) {
        return Ok(None);
    }
    let Some((_, _, weft_ir::CaptureMode::Kept)) = alpha::env_capture(cx.p, body, place) else {
        return Ok(None);
    };
    let a = alpha(cx, body, st, place)?;
    Ok(match a.places.as_slice() {
        [q] => cx
            .roots
            .path_of(cx.facts, *q)
            .filter(|(_, path)| path.is_empty())
            .map(|(k, _)| k),
        _ => None,
    })
}

/// The places that the references in the value at fact place `at` point
/// into (`docs/ir.md` 6.3).
///
/// For a place of a local, they are the places of its value in the state
/// (of the move path that names it, or of a move path above it). For a
/// place of the pointee of a parameter, they are the wildcard place of the
/// pointees behind the parameter (`*p..`).
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] for a place that no root of the
/// component has.
pub fn held_at(
    p: &Program,
    st: &State,
    facts: &mut FnFacts,
    roots: &mut Roots,
    at: PlaceId,
    field: Option<(weft_ir::AdtId, u32)>,
) -> Result<Vec<PlaceId>, AlphaError> {
    // A place field points into the place that its struct states for it.
    if let Some(sp) = field.and_then(|(a, f)| roots.field_place(a, f)).cloned() {
        let parent = facts.places.get(at.index()).and_then(|i| i.parent);
        if let Some(out) = parent.and_then(|base| field_places(facts, base, &sp)) {
            return Ok(out);
        }
    }
    let root = facts
        .places
        .get(at.index())
        .map(|i| i.root)
        .ok_or_else(|| AlphaError::BadPlace("no fact place".to_string()))?;
    match roots.role(root) {
        Some(Role::Local(_)) => {
            let (k, path) = roots
                .path_of(facts, at)
                .ok_or_else(|| AlphaError::BadPlace("no move path".to_string()))?;
            Ok(st.value(k, &path).flat().refs.into_iter().collect())
        }
        Some(Role::Param(body, i) | Role::Held(body, i)) => {
            let name = param_name(p, body, i);
            let h = roots.held(facts, body, i, &name);
            let mut out = vec![facts.wildcard(h)];
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        // A reference in an `rc` object points into a place that each
        // handle of the group can reach: the wildcard place of each field of
        // the group that its type can point into (`Roots::group_targets`),
        // and the places that the body stored there (stage F13).
        Some(Role::Group) => {
            let mut top = at;
            while let Some(up) = facts.places.get(top.index()).and_then(|i| i.parent) {
                top = up;
            }
            let mut out = roots.group_targets(facts, top, at);
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        // A reference in a local of the frame of a callee (a value that a
        // closure put there): the frame root ends at the end of the call, so
        // the wildcard place of the root is enough (stage F13).
        Some(Role::Frame(_) | Role::State(_)) => {
            let mut top = at;
            while let Some(up) = facts.places.get(top.index()).and_then(|i| i.parent) {
                top = up;
            }
            let mut out = vec![facts.wildcard(top)];
            // What the callee put into its frame (issue #171).
            out.extend(roots.frame_held(top));
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        // A reference in what the result of a run points into: the place
        // behind the result ([`Roots::gret_behind`]).
        Some(Role::Gret(..)) => {
            let mut out: Vec<PlaceId> = roots.gret_behind(facts, root).into_iter().collect();
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        // A reference in the value of a capture points into what the
        // references of the capture point into (the summary of a closure,
        // `docs/ir.md` 6.7), or into a value that the body stored there.
        Some(Role::Capture(b, k)) => {
            let mut out = vec![roots.capture_held_of(p, facts, b, k)];
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        Some(Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k)) => {
            let h = roots.capture_deep_of(p, facts, b, k);
            let mut out = vec![facts.wildcard(h)];
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        // The cell of a variable holds no reference of its own: the value
        // of the variable has them.
        Some(Role::Cell(_)) => Ok(Vec::new()),
        // A reference in a place of a caller points into a place of a
        // caller.
        Some(Role::Caller) => {
            let c = roots.caller(facts);
            let mut out = vec![facts.wildcard(c)];
            out.extend(stored_at(facts, st, at));
            Ok(out)
        }
        None => Err(AlphaError::BadPlace(
            "a place with no root of the component".to_string(),
        )),
    }
}

/// The places that the references stored in a heap slot that overlaps the
/// fact place `at` can point into (`docs/ir.md` 6.6): a value that the body
/// puts behind a reference parameter, and reads back later (a loop reads in
/// the next iteration what the iteration before stored). A place below a
/// wildcard place counts as its base.
pub(super) fn stored_at(facts: &FnFacts, st: &State, at: PlaceId) -> Vec<PlaceId> {
    if st.behind().is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (q, refs) in st.behind() {
        if slot_overlaps(facts, *q, at) {
            out.extend(refs.iter().copied());
        }
    }
    out
}

/// The function values stored in a heap slot that overlaps the fact place
/// `at` (stage F13, [`stored_at`]).
fn stored_fns_at(facts: &FnFacts, st: &State, at: PlaceId) -> BTreeSet<FnVal> {
    let mut out = BTreeSet::new();
    for (q, fns) in st.behind_fns() {
        if slot_overlaps(facts, *q, at) {
            out.extend(fns.iter().cloned());
        }
    }
    out
}

/// True if the heap slot of place `q` overlaps the fact place `at`: one is
/// at or below the other, and a place below a wildcard place counts as its
/// base.
pub fn slot_overlaps(facts: &FnFacts, q: PlaceId, at: PlaceId) -> bool {
    let norm = |p: PlaceId| facts.wild_base(p).unwrap_or(p);
    let below = |x: PlaceId, y: PlaceId| {
        let mut cur = Some(x);
        while let Some(c) = cur {
            if c == y {
                return true;
            }
            cur = facts.places.get(c.index()).and_then(|i| i.parent);
        }
        false
    };
    let (a, b) = (norm(at), norm(q));
    below(a, b) || below(b, a)
}

/// Each place of `places` that no local of the component owns gets the
/// references `refs` and the function values `fns` in its heap slot (a weak
/// update, `docs/ir.md` 6.6; function values from stage F13).
fn store_heap(
    facts: &FnFacts,
    roots: &Roots,
    st: &mut State,
    places: &[PlaceId],
    refs: &[PlaceId],
    fns: &BTreeSet<FnVal>,
) {
    if refs.is_empty() && fns.is_empty() {
        return;
    }
    for &q in places {
        if roots.path_of(facts, q).is_none() {
            st.store_behind(q, refs.iter().copied());
            st.store_fns_behind(q, fns.iter().cloned());
        }
    }
}

/// The places of the stated place `sp` of a place field (in terms of
/// `self`), for the struct at fact place `base`. `None` for a stated place
/// that is not in terms of `self` alone.
pub fn field_places(
    facts: &mut FnFacts,
    base: PlaceId,
    sp: &crate::program::SigPlace,
) -> Option<Vec<PlaceId>> {
    use crate::program::{SigRoot, SigStep};
    if sp.root != SigRoot::Param(0) {
        return None;
    }
    let mut q = base;
    for s in &sp.steps {
        q = match s {
            SigStep::Step(step, text) => facts.child(q, *step, text),
            SigStep::Wild => facts.wildcard(q),
            SigStep::Held | SigStep::Seg { .. } => return None,
        };
    }
    Some(vec![q])
}

/// The text of parameter `i` of body `body`: its name.
pub fn param_name(p: &Program, body: BodyId, i: u32) -> String {
    p.bodies
        .get(body.index())
        .and_then(|b| {
            b.params
                .get(i as usize)
                .and_then(|l| b.locals.get(l.index()))
        })
        .and_then(|d| d.name.clone())
        .unwrap_or_else(|| format!("parameter {i}"))
}

/// α of `place` of body `body` in state `st`: a `Deref(Ref)` gives the
/// places that the reference points into ([`held_at`]).
///
/// # Errors
///
/// The errors of [`alpha::alpha_with`] and of [`held_at`].
pub fn alpha(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    place: &Place,
) -> Result<Alpha, AlphaError> {
    let p = cx.p;
    alpha::alpha_with(
        p,
        cx.tys,
        cx.facts,
        cx.roots,
        body,
        place,
        &mut |facts, roots, at, field| held_at(p, st, facts, roots, at, field),
    )
}

/// The type of `place` of body `body`.
pub(crate) fn place_ty(cx: &mut Cx<'_>, body: BodyId, place: &Place) -> Result<TyId, AlphaError> {
    alpha::place_ty(cx.p, cx.tys, body, place)
        .ok_or_else(|| AlphaError::BadPlace(format!("{place:?} has no type")))
}

/// The value at `place` of body `body` in state `st`, with no move.
///
/// A move path gives its tree. Another place (through a pointer, an element)
/// gives the places that its references point into, and a linear part from
/// its type.
///
/// # Errors
///
/// The errors of α.
pub fn place_value(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    place: &Place,
) -> Result<Tree, AlphaError> {
    let st = &*cx.hx.waiting.with_locals(cx.p, body, st);
    if let Some((k, path)) = move_path(cx.p, body, place)? {
        let mut v = if path.is_empty() {
            st.value(k, &path)
        } else {
            // The tops above the part hold the values that came in as a
            // whole: the part has only what its type and its function
            // values let it have ([`part_of_whole`]).
            let (node, mut above) = st.value_parts(k, &path);
            if let Ok(t) = place_ty(cx, body, place) {
                part_of_whole(cx, t, &mut above);
            }
            match node {
                Some(mut n) => {
                    n.join_top(&above);
                    n
                }
                None => Tree::leaf(above),
            }
        };
        // The whole value above the part can hold more than one function
        // value (`let w = two(); w.0`), and the part only one.
        if v.top.many && !path.is_empty() {
            let t = place_ty(cx, body, place)?;
            v.top.many = super::apply::several_fns(cx.tys, t);
        }
        return Ok(v);
    }
    if let Some(v) = copy_env_value(cx, body, st, place)? {
        return Ok(v);
    }
    // A `Kept` capture of an instantiated closure is the variable of the
    // maker: its value in the state (the closure body runs with the values
    // of the maker, `docs/ir.md` 6.5).
    if let Some((c, k, weft_ir::CaptureMode::Kept)) = alpha::env_capture(cx.p, body, place) {
        // A capture of a capture through the environment local of a copy
        // region (plan stage R0k-b2): the value of that capture.
        if place.proj.len() == 1 && cx.roots.is_instantiated(alpha::unit_root(cx.p, body)) {
            let src = cx.p.closures.get(c.index()).and_then(|d| {
                d.captures
                    .get(k as usize)
                    .map(|x| (d.maker, x.source.clone()))
            });
            if let Some((maker, src)) = src {
                if let Some(v) = copy_env_value(cx, maker, st, &src)? {
                    return Ok(v);
                }
            }
        }
        if cx.roots.is_instantiated(alpha::unit_root(cx.p, body)) && !place.has_deref() {
            let a = alpha(cx, body, st, place)?;
            let paths: Option<Vec<(Key, Vec<PathStep>)>> = a
                .places
                .iter()
                .map(|&q| cx.roots.path_of(cx.facts, q))
                .collect();
            if let Some(paths) = paths.filter(|ps| !ps.is_empty()) {
                let mut v = AbsVal::none();
                for (k, path) in paths {
                    v.join(&st.value(k, &path).flat());
                }
                return Ok(Tree::leaf(v));
            }
        }
    }
    let t = place_ty(cx, body, place)?;
    let props = ir_props(cx.tys, t);
    let mut v = AbsVal::of_type(props.linear);
    // A function value through a pointer or in an element: the values that
    // the places can hold (stage F12, `docs/ir.md` 6.6).
    if crate::props::ir_has_fns(cx.tys, t) {
        let a = alpha(cx, body, st, place)?;
        // A place in an `rc` object: the function values of the handles on
        // the way (an `Rc.new` of a value with a closure gives the handle
        // the closure), not a value that the analysis does not know (stage
        // F13).
        let mut by_handle = BTreeSet::new();
        let mut handle_refs = Vec::new();
        for &h in &a.handles {
            let Some(holder) = cx.facts.places.get(h.index()).and_then(|i| i.parent) else {
                continue;
            };
            let fs = fns_at(cx, st, holder);
            if has_env(&fs) {
                handle_refs.extend(held_at(cx.p, st, cx.facts, cx.roots, holder, None)?);
            }
            by_handle.extend(fs);
        }
        v.many =
            a.places.iter().any(|&at| many_at(cx, st, at)) && super::apply::several_fns(cx.tys, t);
        let mut inner = BTreeSet::new();
        for &at in &a.places {
            let group = cx
                .facts
                .places
                .get(at.index())
                .is_some_and(|i| matches!(cx.roots.role(i.root), Some(Role::Group)));
            if group && !a.handles.is_empty() {
                if !props.holds_refs {
                    v.add_refs(handle_refs.iter().copied());
                }
                v.fns.extend(by_handle.iter().cloned());
                let slot = stored_fns_at(cx.facts, st, at);
                if !props.holds_refs && has_env(&slot) {
                    let stored = stored_at(cx.facts, st, at);
                    // A closure in an `rc` object that points into the group
                    // can point into the object itself: the copy depends on
                    // the handles on the way, as a reference through them
                    // (class H-RC1 of the review of stage F13: `h.f = d.f;
                    // d = newh()` frees the object that the closure reads).
                    let into_group = stored.iter().any(|r| {
                        cx.facts
                            .places
                            .get(r.index())
                            .is_some_and(|i| matches!(cx.roots.role(i.root), Some(Role::Group)))
                    });
                    if into_group {
                        v.add_refs(a.handles.iter().copied());
                    }
                    v.add_refs(stored);
                }
                // The copy of a closure that owns a linear value moves it
                // out of the object, as out of an element (below).
                if super::apply::owns_fns(cx.tys, t)
                    && by_handle.iter().chain(&slot).any(|f| linear_closure(cx, f))
                {
                    v.linear = true;
                    v.empty = false;
                }
                v.fns.extend(slot);
                continue;
            }
            let mut fs = fns_of_role(cx, st, at);
            // The places that the environments of the closures there point
            // into (hole H2 of the review of the ABC preview: `fs[0]`). The
            // environment of a value of a caller is the place of the caller.
            if !props.holds_refs && has_env(&fs) {
                v.refs
                    .extend(held_at(cx.p, st, cx.facts, cx.roots, at, None)?);
            }
            // A closure that owns a linear value (`fs[0]` with
            // `let fs = [|| t]`): the copy of the element moves it out.
            let linear = cx
                .roots
                .path_of(cx.facts, at)
                .is_some_and(|(k, path)| st.value(k, &path).flat().linear);
            if linear
                && super::apply::owns_fns(cx.tys, t)
                && (has_unknown(&fs) || fs.iter().any(|f| linear_closure(cx, f)))
            {
                v.linear = true;
                v.empty = false;
            }
            // A value that only a closure there owns ([`AbsVal::inner`]).
            if let Some(x) = local_at(cx, st, at) {
                inner.extend(x.inner.iter().cloned());
                fs.retain(|f| !x.inner.contains(f));
            }
            v.fns.extend(fs);
            // A place that no local owns: the values of its heap slot, with
            // the references that the store put there (stage F13).
            if cx.roots.path_of(cx.facts, at).is_none() {
                let slot = stored_fns_at(cx.facts, st, at);
                if !props.holds_refs && has_env(&slot) {
                    v.add_refs(stored_at(cx.facts, st, at));
                }
                v.fns.extend(slot);
            }
        }
        inner.retain(|f| !v.fns.contains(f));
        v.fns.extend(inner.iter().cloned());
        v.inner = inner;
    }
    // A value of a type parameter can be a result of a function value of the
    // interface (`let b = [f()]; b[0]` with `f: fn() -> T`): only its places
    // are of interest there.
    if props.holds_refs || props.generic {
        let a = alpha(cx, body, st, place)?;
        let mut held = Vec::new();
        let field = match place.proj.split_last() {
            Some((Proj::Field(f), base)) => {
                let base = Place {
                    local: place.local,
                    proj: base.to_vec(),
                };
                match alpha::place_ty(cx.p, cx.tys, body, &base).and_then(|t| cx.tys.try_get(t)) {
                    Some(Ty::Adt(a, _)) => Some((*a, f.0)),
                    _ => None,
                }
            }
            _ => None,
        };
        for &at in &a.places {
            held.extend(held_at(cx.p, st, cx.facts, cx.roots, at, field)?);
        }
        held.extend(handles_held(cx, st, &a.handles)?);
        if !props.holds_refs {
            held.retain(|&q| can_be_result(cx, q));
        }
        v.add_refs(held);
    }
    Ok(Tree::leaf(v))
}

/// True if place `q` is a result of a function value of the interface
/// ([`Role::Gret`]).
pub(crate) fn is_result(cx: &Cx<'_>, q: PlaceId) -> bool {
    cx.facts
        .places
        .get(q.index())
        .is_some_and(|i| matches!(cx.roots.role(i.root), Some(Role::Gret(..))))
}

/// True if place `q` can stand for a result of a function value of the
/// interface ([`is_result`]), for a value of a type parameter.
///
/// The body of a closure does not see the results of the function around it.
/// What its parameters and its captures point into stands for them: the node
/// that runs the closure knows the places (`let w = [f()]; let k = || w.pop()`,
/// hole hunt round 86).
pub(crate) fn can_be_result(cx: &Cx<'_>, q: PlaceId) -> bool {
    let role = cx
        .facts
        .places
        .get(q.index())
        .and_then(|i| cx.roots.role(i.root));
    match role {
        Some(Role::Gret(..)) => true,
        Some(
            Role::Param(b, _)
            | Role::Held(b, _)
            | Role::CaptureHeld(b, _)
            | Role::CaptureDeep(b, _),
        ) => alpha::unit_closure(cx.p, b).is_some(),
        _ => false,
    }
}

/// The results of function values of the interface ([`Role::Gret`]) that code
/// with the arguments and the captures of `sigma` can reach.
///
/// The body of a closure does not see that a value of a type parameter can hold
/// a reference. So `|| { y = x }` with `x: T` does not say what it puts into
/// `y`. The run node uses these places for it ([`generic_place`]).
fn results_in_reach(
    cx: &mut Cx<'_>,
    st: &State,
    sigma: &super::apply::Sigma,
) -> Result<Vec<PlaceId>, AlphaError> {
    if cx.roots.grets().next().is_none() {
        return Ok(Vec::new());
    }
    let mut work: Vec<PlaceId> = sigma
        .args
        .iter()
        .chain(&sigma.captures)
        .flatten()
        .chain(&sigma.others)
        .copied()
        .collect();
    let mut seen = BTreeSet::new();
    while let Some(q) = work.pop() {
        if !seen.insert(q) || is_result(cx, q) {
            continue;
        }
        work.extend(held_at(cx.p, st, cx.facts, cx.roots, q, None)?);
    }
    seen.retain(|&q| is_result(cx, q));
    Ok(seen.into_iter().collect())
}

/// True if place `q` is in a local whose type names a type parameter.
fn generic_place(cx: &Cx<'_>, q: PlaceId) -> bool {
    cx.roots
        .path_of(cx.facts, q)
        .and_then(|(k, _)| cx.p.body(k.0)?.local(k.1))
        .is_some_and(|d| cx.tys.mentions_param(d.ty))
}

/// What the `rc` objects of the handle places `handles` hold, as far as the
/// handles know it: the places that the references in each handle value
/// point into.
///
/// `Rc.new(G { x: r })` moves the reference `r` into the object, and the
/// handle value then has the places of `r`. A place in the object is a place
/// of the group, and [`held_at`] gives only the places of the group and of the
/// stores there. So a read of a reference through a handle needs these
/// places too.
fn handles_held(
    cx: &mut Cx<'_>,
    st: &State,
    handles: &[PlaceId],
) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    for h in handles {
        if let Some(holder) = cx.facts.places.get(h.index()).and_then(|i| i.parent) {
            out.extend(held_at(cx.p, st, cx.facts, cx.roots, holder, None)?);
        }
    }
    Ok(out)
}

/// The value of capture `e.k` through the environment local `e` of a copy
/// region (plan stage R0k-b2), or `None` for another place.
///
/// The cell belongs to the closure value of the region, as at a run of a
/// closure that a callee made (`apply::made_sigma`): the references of the
/// capture are the references of the value. Its function values are those of
/// the capture ([`made_held`]: the value of a made closure holds the values of
/// its `Kept` captures), or [`FnVal::Unknown`]: never the closure itself.
///
/// # Errors
///
/// The errors of α.
fn copy_env_value(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    place: &Place,
) -> Result<Option<Tree>, AlphaError> {
    let Some((c, k)) = alpha::copy_env_capture(cx.p, body, place) else {
        return Ok(None);
    };
    if place.proj.len() != 1 {
        return Err(AlphaError::Later(
            "a place below a capture of the environment of a copy region (stage R0k-b2)",
        ));
    }
    let value = cx
        .p
        .copy_env_value(body, place.local)
        .cloned()
        .ok_or_else(|| AlphaError::BadPlace("an environment local with no region".to_string()))?;
    let whole = place_value(cx, body, st, &value)?.flat();
    let t = place_ty(cx, body, place)?;
    let props = ir_props(cx.tys, t);
    let fns_ty = crate::props::ir_has_fns(cx.tys, t);
    let mut v = AbsVal::of_type(props.linear);
    // The value can be each closure of the region (plan stage R0z Z3:
    // copies of the same closure). The cell is a cell of one of them.
    let cs = cx.p.copy_env_closures(body, place.local);
    if cs.len() > 1 {
        return copy_env_value_of(cx, body, st, (&cs, k), &whole, (t, fns_ty));
    }
    if fns_ty {
        // The closure that the cell holds, if the copy knows it: one closure
        // of the function gives the cell its one value.
        let known =
            cx.p.regions
                .iter()
                .find(|r| r.body == body && r.env_local == Some(place.local))
                .and_then(|r| r.env_fns.iter().find(|(x, _)| *x == k).map(|(_, f)| *f));
        if has_made(&whole.fns, c) {
            v.fns = made_held(cx.p, c, k, &whole.fns);
        } else if let Some(f) = known {
            v.fns.insert(FnVal::Closure(f));
        } else {
            v.fns.insert(FnVal::Unknown);
        }
    }
    if props.holds_refs || fns_ty || props.generic {
        v.refs = whole.refs;
        v.cells.clear();
    }
    // A `Kept` capture whose variable is a variable of the frame of the
    // region: the value of the variable too (`apply::made_sigma`).
    // While the state has the value of the variable, its function values are
    // those of the capture.
    if let Some((sb, src)) = super::apply::frame_capture_source(cx.p, c, k as usize, body) {
        let known = st.tree(key(cx.p, sb, src.local)?).is_some();
        let of = cx.hx.waiting.of_maker(cx.p, sb, st);
        let sv = place_value(cx, sb, &of, &src)?.flat();
        if known && fns_ty {
            v.fns.clone_from(&sv.fns);
        }
        v.join(&sv);
    }
    Ok(Some(Tree::leaf(v)))
}

/// [`copy_env_value`] for a region whose value can be each closure of
/// `cs` (plan stage R0z Z3, `weft_ir::CopyRegion::also`): the join of the
/// value of capture `k` of each of them that the value of the closure in
/// state `st` can be. A closure whose cell the state does
/// not know adds an unknown function value; the references are those of the
/// whole closure value `whole`.
fn copy_env_value_of(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    (cs, k): (&[weft_ir::ClosureId], u32),
    whole: &AbsVal,
    (t, fns_ty): (TyId, bool),
) -> Result<Option<Tree>, AlphaError> {
    let props = ir_props(cx.tys, t);
    let mut v = AbsVal::of_type(props.linear);
    if props.holds_refs || fns_ty || props.generic {
        v.refs.clone_from(&whole.refs);
    }
    // The closures that the value can be in this state (plan stage R0z Z3,
    // fix 2): the cell of the capture is a cell of one of them. If the state
    // names none of them, each closure of the region.
    let held: Vec<weft_ir::ClosureId> = cs
        .iter()
        .copied()
        .filter(|&c| whole.fns.contains(&FnVal::Closure(c)) || has_made(&whole.fns, c))
        .collect();
    let cs: &[weft_ir::ClosureId] = if held.is_empty() || whole.fns.contains(&FnVal::Unknown) {
        cs
    } else {
        &held
    };
    for &c in cs {
        let src = super::apply::frame_capture_source(cx.p, c, k as usize, body);
        let known = match &src {
            Some((sb, q)) => st.tree(key(cx.p, *sb, q.local)?).is_some(),
            None => false,
        };
        if let (Some((sb, q)), true) = (&src, known) {
            let of = cx.hx.waiting.of_maker(cx.p, *sb, st);
            let sv = place_value(cx, *sb, &of, q)?.flat();
            v.join(&sv);
        } else if fns_ty {
            if has_made(&whole.fns, c) {
                v.fns.extend(made_held(cx.p, c, k, &whole.fns));
            } else {
                v.fns.insert(FnVal::Unknown);
            }
        }
    }
    Ok(Some(Tree::leaf(v)))
}

/// The value of operand `op` of body `body` in state `st`. The move of a
/// `move` operand is not done here ([`moves`]).
///
/// # Errors
///
/// The errors of α.
pub fn operand(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<Tree, AlphaError> {
    match op {
        Operand::Copy(q) | Operand::Move(q) => place_value(cx, body, st, q),
        Operand::Const(Const::Fn(f, targs)) => {
            let mut v = AbsVal::plain();
            v.fns.insert(FnVal::Item(*f, targs.clone()));
            Ok(Tree::leaf(v))
        }
        Operand::Const(_) => Ok(Tree::leaf(AbsVal::plain())),
    }
}

/// Takes the linear flag out of `above`, the value of a whole that holds a
/// part of type `t` ([`place_value`]), if the part cannot hold a linear
/// value: its type is not linear, and it holds no function value that can
/// be linear. In `p: (T, fn())` with a linear `T`, the part `p.1` is no
/// linear value if the function values of `p` are function items or
/// closures with no linear capture.
fn part_of_whole(cx: &mut Cx<'_>, t: TyId, above: &mut AbsVal) {
    if !above.linear || crate::props::ir_maybe_linear(cx.tys, t) {
        return;
    }
    if crate::props::ir_has_fns(cx.tys, t) || cx.tys.mentions_param(t) {
        // A value of a function type with no function value that the
        // analysis knows: it can be linear.
        if above.fns.is_empty() && above.inner.is_empty() {
            return;
        }
        let fns: Vec<FnVal> = above.fns.iter().chain(&above.inner).cloned().collect();
        if fns.iter().any(|f| maybe_linear_fn(cx, f)) {
            return;
        }
    }
    above.linear = false;
    above.empty = true;
}

/// True if function value `f` can be a linear value: a closure with a
/// linear capture ([`linear_closure`]), or with a capture that is no
/// reference and that can hold a linear value or a function value (`|| g()`
/// owns `g`; a `Kept` capture shares a linear variable), or a value that the
/// analysis does not know (of a caller, of a capture). A function item is
/// not linear.
fn maybe_linear_fn(cx: &mut Cx<'_>, f: &FnVal) -> bool {
    match f {
        FnVal::Item(..) => false,
        FnVal::Closure(c) | FnVal::Made(c, _) => {
            if linear_closure(cx, f) {
                return true;
            }
            let p = cx.p;
            let Some(decl) = p.closures.get(c.index()) else {
                return true;
            };
            decl.captures.iter().enumerate().any(|(k, cap)| {
                !matches!(
                    cap.mode,
                    weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Cap
                ) && alpha::capture_ty(p, cx.tys, *c, u32::try_from(k).unwrap_or(u32::MAX))
                    .is_none_or(|t| {
                        crate::props::ir_maybe_linear(cx.tys, t)
                            || crate::props::ir_has_fns(cx.tys, t)
                            || cx.tys.mentions_param(t)
                    })
            })
        }
        _ => true,
    }
}

/// True if the definition of struct or enum type `t` is linear.
fn declared_linear(tys: &TyTable, t: TyId) -> bool {
    match tys.try_get(t) {
        Some(Ty::Adt(a, _)) => tys.adts().get(a.index()).is_some_and(|d| d.linear),
        _ => false,
    }
}

/// True if `t` is an enum type.
fn is_enum(tys: &TyTable, t: TyId) -> bool {
    match tys.try_get(t) {
        Some(Ty::Adt(a, _)) => tys
            .adts()
            .get(a.index())
            .is_some_and(|d| matches!(d.kind, AdtKind::Enum(_))),
        _ => false,
    }
}

/// The value of rvalue `rv` of body `body` in state `st`.
///
/// # Errors
///
/// The errors of α.
pub fn rvalue(cx: &mut Cx<'_>, body: BodyId, st: &State, rv: &Rvalue) -> Result<Tree, AlphaError> {
    match rv {
        Rvalue::Use(op) => operand(cx, body, st, op),
        Rvalue::Ref(q) => {
            let a = alpha(cx, body, st, q)?;
            Ok(Tree::leaf(AbsVal::refs(
                a.places.iter().chain(&a.handles).copied(),
            )))
        }
        Rvalue::Binary(..)
        | Rvalue::Unary(..)
        | Rvalue::Len(_)
        | Rvalue::Discriminant(_)
        | Rvalue::ClosureIs(..)
        | Rvalue::Concat(_)
        | Rvalue::Iter(weft_ir::IterSource::Range(..)) => Ok(Tree::leaf(AbsVal::plain())),
        Rvalue::Aggregate(kind, ops) => aggregate(cx, body, st, kind, ops),
        Rvalue::Iter(weft_ir::IterSource::Elems(q)) => iter_value(cx, body, st, q),
    }
}

/// The value of an iterator over the elements `q` (`docs/ir.md` 5.14): it
/// points into the places of the elements and into the handle places on
/// the way, as a borrow of `q`. It is `@ uniq` if the value of the local of
/// `q` is (RT18).
///
/// # Errors
///
/// The errors of α.
fn iter_value(cx: &mut Cx<'_>, body: BodyId, st: &State, q: &Place) -> Result<Tree, AlphaError> {
    let a = alpha(cx, body, st, q)?;
    let mut v = AbsVal::refs(a.places.iter().chain(&a.handles).copied());
    v.uniq = st.value(key(cx.p, body, q.local)?, &[]).flat().uniq;
    Ok(Tree::leaf(v))
}

/// The value that `IterNext` gives to `dest` from the iterator at `iter`.
///
/// An element of a type that can hold a reference is a reference into the
/// elements (the places of the iterator, and its `@ uniq` mode); a scalar
/// element is a copy (`docs/ir.md` 5.14).
///
/// # Errors
///
/// The errors of α.
pub fn next_value(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    iter: &Place,
    dest: &Place,
) -> Result<Tree, AlphaError> {
    let t = place_ty(cx, body, dest)?;
    let props = ir_props(cx.tys, t);
    if !props.holds_refs && !props.generic {
        return Ok(Tree::leaf(AbsVal::plain()));
    }
    let mut it = place_value(cx, body, st, iter)?.flat();
    if !props.holds_refs {
        it.refs.retain(|&q| is_result(cx, q));
    }
    let mut v = AbsVal::refs(it.refs);
    v.uniq = it.uniq;
    Ok(Tree::leaf(v))
}

/// `IterNext(iter, dest)`: `dest` gets the next element ([`next_value`]).
/// The `done` edge gets the same state: the block there ends `dest`.
///
/// # Errors
///
/// The errors of α.
fn iter_next(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    iter: &Place,
    dest: &Place,
) -> Result<(), AlphaError> {
    let v = next_value(cx, body, st, iter, dest)?;
    bind_result(cx, body, st, &[], dest, v)
}

/// The value of an aggregate: the values of its operands as its parts.
fn aggregate(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    kind: &AggKind,
    ops: &[Operand],
) -> Result<Tree, AlphaError> {
    let mut parts = Vec::with_capacity(ops.len());
    for op in ops {
        parts.push(operand(cx, body, st, op)?);
    }
    let fields = |parts: Vec<Tree>| {
        let mut t = Tree::leaf(AbsVal::plain());
        for (i, x) in parts.into_iter().enumerate() {
            t.kids
                .insert(PathStep::Field(u32::try_from(i).unwrap_or(u32::MAX)), x);
        }
        t
    };
    match kind {
        AggKind::Tuple => Ok(fields(parts)),
        AggKind::Struct(t) => {
            let mut out = fields(parts);
            out.top.linear = declared_linear(cx.tys, *t);
            out.top.empty = !out.top.linear;
            out.mark_own_linear();
            Ok(out)
        }
        AggKind::Variant(t, v) => {
            let payload = fields(parts);
            let mut out = Tree::leaf(AbsVal::of_type(declared_linear(cx.tys, *t)));
            if is_enum(cx.tys, *t) {
                out.kids.insert(PathStep::Variant(v.0), payload);
            }
            Ok(out)
        }
        AggKind::Array | AggKind::Vec => {
            let mut v = AbsVal::plain();
            let mut holders = 0_usize;
            for x in &parts {
                let x = x.flat();
                holders = holders.saturating_add(usize::from(!x.fns.is_empty()));
                v.join(&x);
            }
            v.many = holders > 1;
            for (op, x) in ops.iter().zip(&parts) {
                if let (true, Operand::Copy(q) | Operand::Move(q)) = (x.flat().many, op) {
                    let t = place_ty(cx, body, q)?;
                    v.many |= super::apply::several_fns(cx.tys, t);
                }
            }
            Ok(Tree::leaf(v))
        }
        AggKind::Closure(c) => closure_value(cx, body, *c, &parts),
    }
}

/// The value of a closure aggregate of closure `c` in body `body`, with the
/// values `parts` of its operands (`docs/ir.md` 5.22, 6.6): the closure
/// itself, the cell root of the variable of each `ByRef` capture (a move of
/// the variable does not end the cell, O3-11), and what each `ByMove`
/// capture holds. A `Kept` capture shares the cell of the variable: no
/// reference points into it (V13), so it adds no place; a call reads the
/// variable.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] for a closure that does not exist.
fn closure_value(
    cx: &mut Cx<'_>,
    body: BodyId,
    c: weft_ir::ClosureId,
    parts: &[Tree],
) -> Result<Tree, AlphaError> {
    let p = cx.p;
    let decl = p
        .closures
        .get(c.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no closure c{}", c.0)))?;
    let mut v = AbsVal::plain();
    v.fns.insert(FnVal::Closure(c));
    // The cells of the `ByRef` captures, and those that no other capture
    // points into (`AbsVal::cells`).
    let mut cells = BTreeSet::new();
    for (cap, part) in decl.captures.iter().zip(parts) {
        match cap.mode {
            weft_ir::CaptureMode::ByRef => {
                let owner = if cap.source.proj.is_empty() {
                    let k = key(p, body, cap.source.local)?;
                    let env = p
                        .bodies
                        .get(k.0.index())
                        .and_then(|b| b.locals.get(k.1.index()))
                        .is_some_and(|d| d.kind == weft_ir::LocalKind::Env);
                    (!env).then_some(k)
                } else {
                    None
                };
                match owner {
                    Some(k) => {
                        let cell = cx.roots.cell(p, cx.tys, cx.facts, k)?;
                        cells.insert(cell);
                    }
                    // A capture of a capture of the maker: the place that
                    // the reference of the maker points into.
                    None => v.refs.extend(part.flat().refs),
                }
            }
            weft_ir::CaptureMode::ByMove => {
                let f = part.flat();
                v.refs.extend(f.refs);
                // A function value that the closure owns: the closure runs
                // it through its value (stage F12), so the value of the
                // closure can be it too (a call of the closure applies it).
                v.inner
                    .extend(f.fns.iter().filter(|x| **x != FnVal::Closure(c)).cloned());
                v.fns.extend(f.fns);
                v.many |= f.many;
                v.caps.extend(f.caps);
                v.tasks.extend(f.tasks);
                v.linear |= f.linear;
            }
            // A `Kept` capture shares the cell of its variable: no
            // reference points into the cell, but the closure can read the
            // references in the value (stage F12: a closure that leaves its
            // maker, or a closure that another closure gives back, holds
            // them).
            weft_ir::CaptureMode::Kept => v.refs.extend(part.flat().refs),
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont => {}
        }
    }
    v.empty = !v.linear;
    v.cells = cells.difference(&v.refs).copied().collect();
    v.refs.extend(cells);
    Ok(Tree::leaf(v))
}

/// The whole locals that rvalue `rv` moves into its value, with the steps
/// of their place in the value: `move t` as the value, or as a part of a
/// tuple, a struct or a variant.
pub fn moved_wholes(rv: &Rvalue) -> Vec<(Vec<PathStep>, LocalId)> {
    let whole = |op: &Operand| match op {
        Operand::Move(q) if q.proj.is_empty() => Some(q.local),
        _ => None,
    };
    let field = |i: usize| PathStep::Field(u32::try_from(i).unwrap_or(u32::MAX));
    match rv {
        Rvalue::Use(op) => whole(op).map(|l| (Vec::new(), l)).into_iter().collect(),
        Rvalue::Aggregate(AggKind::Tuple | AggKind::Struct(_), ops) => ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| whole(op).map(|l| (vec![field(i)], l)))
            .collect(),
        Rvalue::Aggregate(AggKind::Variant(_, v), ops) => ops
            .iter()
            .enumerate()
            .filter_map(|(i, op)| whole(op).map(|l| (vec![PathStep::Variant(v.0), field(i)], l)))
            .collect(),
        _ => Vec::new(),
    }
}

/// The operands of rvalue `rv`.
pub fn rvalue_operands(rv: &Rvalue) -> Vec<&Operand> {
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => vec![o],
        Rvalue::Binary(_, _, a, b) | Rvalue::Iter(weft_ir::IterSource::Range(a, b)) => vec![a, b],
        Rvalue::Aggregate(_, os) | Rvalue::Concat(os) => os.iter().collect(),
        Rvalue::Ref(_)
        | Rvalue::Len(_)
        | Rvalue::Discriminant(_)
        | Rvalue::ClosureIs(..)
        | Rvalue::Iter(weft_ir::IterSource::Elems(_)) => Vec::new(),
    }
}

/// After the operands `ops` of a node: each `move` of a move path leaves
/// no value there.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local does not exist.
pub fn moves<'o>(
    p: &Program,
    body: BodyId,
    st: &mut State,
    ops: impl IntoIterator<Item = &'o Operand>,
) -> Result<(), AlphaError> {
    for op in ops {
        if let Operand::Move(q) = op {
            if let Some((k, path)) = move_path(p, body, q)? {
                st.clear(k, &path);
            }
        }
    }
    Ok(())
}

/// The transfer of a statement.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a construct of a later
/// stage.
pub fn stmt(cx: &mut Cx<'_>, body: BodyId, st: &mut State, s: &StmtKind) -> Result<(), AlphaError> {
    match s {
        StmtKind::Live(l) => live(cx.p, body, st, *l),
        StmtKind::Dead(l) => dead(cx.p, body, st, *l),
        StmtKind::Assign(p, rv) => assign(cx, body, st, p, rv),
        StmtKind::Drop(p) => drop_place(cx.p, body, st, p),
        StmtKind::Consume(p) => consume(cx.p, body, st, p),
        StmtKind::Uninit(p) => uninit(cx.p, body, st, p),
        StmtKind::Bounds(p, i) => bounds(cx.p, body, st, p, i),
        StmtKind::Mention(p) => mention(cx.p, body, st, p),
        StmtKind::Print(ops) => print(cx.p, body, st, ops),
        StmtKind::UnwindValue(p, _) => unwind_value(cx.p, body, st, p),
        StmtKind::UnwindKont(l) => unwind_kont(cx.p, body, st, *l),
    }
}

/// `Live(l)`: a new variable with no value.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn live(p: &Program, body: BodyId, st: &mut State, l: LocalId) -> Result<(), AlphaError> {
    st.clear(key(p, body, l)?, &[]);
    Ok(())
}

/// The body that makes a closure that keeps a variable ([`keeper`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Keeper {
    /// The body of the variable.
    Own,
    /// Only bodies inside it: a scope body or a handled body, where the
    /// variable is an upvar local (hole hunt round 67).
    Inner,
}

/// The maker of the closures that keep variable `k` (`Kept`): `None` if no
/// closure keeps it.
pub(crate) fn keeper(p: &Program, k: Key) -> Option<Keeper> {
    let mut out = None;
    for c in &p.closures {
        let keeps = c.captures.iter().any(|cap| {
            cap.mode == weft_ir::CaptureMode::Kept
                && cap.source.proj.is_empty()
                && key(p, c.maker, cap.source.local) == Ok(k)
        });
        if keeps && c.maker == k.0 {
            return Some(Keeper::Own);
        }
        if keeps {
            out = Some(Keeper::Inner);
        }
    }
    out
}

/// `Dead(l)`: the local has no value after its end, but a variable that a
/// closure keeps (`Kept`) keeps its last value.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn dead(p: &Program, body: BodyId, st: &mut State, l: LocalId) -> Result<(), AlphaError> {
    // A closure that keeps the variable (`Kept`) reads its last value when
    // it runs after the end of the variable (a closure that a loop makes
    // from a local of the loop body).
    let k = key(p, body, l)?;
    let kept = keeper(p, k).is_some();
    // A task handle that ends with its local: the task runs on (plan stage
    // F18).
    let ts: Vec<weft_ir::SpawnId> = st
        .tree(k)
        .map(|t| t.flat().tasks.into_iter().collect())
        .unwrap_or_default();
    st.lose_tasks(ts);
    if !kept {
        st.clear(k, &[]);
    }
    Ok(())
}

/// `Assign(place, rv)`: the value of `rv`, the moves, then the new value.
///
/// The moves of the operands come after their values. A move path gets the
/// value (a strong update). A place through a pointer or an element joins
/// the value into the move path of each local that it can be (a weak
/// update).
///
/// # Errors
///
/// The errors of α and of [`rvalue`].
pub fn assign(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    place: &Place,
    rv: &Rvalue,
) -> Result<(), AlphaError> {
    let mut v = rvalue(cx, body, st, rv)?;
    relocate_moved(cx, body, st, place, rv, &mut v)?;
    let dest = match move_path(cx.p, body, place)? {
        Some(d) => Some(d),
        None => kept_whole(cx, body, st, place)?.map(|k| (k, Vec::new())),
    };
    let a = if dest.is_some() {
        None
    } else {
        Some(alpha(cx, body, st, place)?)
    };
    // The holes of a whole local that moves go with its value.
    let mut carried: Vec<Vec<PathStep>> = Vec::new();
    for (steps, l) in moved_wholes(rv) {
        let k = key(cx.p, body, l)?;
        for h in st.holes_below(k, &[]) {
            carried.push(steps.iter().copied().chain(h).collect());
        }
    }
    moves(cx.p, body, st, rvalue_operands(rv))?;
    if let Some((k, path)) = dest {
        st.write(k, &path, v);
        for h in carried {
            let at: Vec<PathStep> = path.iter().copied().chain(h).collect();
            st.add_hole(k, &at);
        }
        return Ok(());
    }
    let flat = Tree::leaf(v.flat());
    // A task handle behind a reference or in an element: no local holds it
    // for sure (plan stage F18).
    st.lose_tasks(flat.top.tasks.iter().copied());
    let targets: BTreeSet<(Key, Vec<PathStep>)> = a
        .iter()
        .flat_map(|a| a.places.iter())
        .filter_map(|&q| cx.roots.path_of(cx.facts, q))
        .collect();
    for (k, path) in targets {
        let had = !st.value(k, &path).flat().fns.is_empty();
        st.add(k, &path, &flat);
        if had && !flat.top.fns.is_empty() {
            st.add(k, &path, &Tree::leaf(AbsVal::several()));
        }
    }
    if let Some(a) = &a {
        let refs: Vec<PlaceId> = flat.top.refs.iter().copied().collect();
        store_heap(cx.facts, cx.roots, st, &a.places, &refs, &flat.top.fns);
    }
    Ok(())
}

/// Relocates the references behind a `Box` of a whole local that moves.
///
/// For `place = move t`, the references of the value `v` that point behind a pointer of
/// `t` go with the value: the target of a `Box` does not move, and it is a place of the
/// new owner now (follow-up F8.1, ADR 0007: a place field of a `!Move` value behind a
/// `Box` points into the value, and it stays valid after a move of the `Box`). Each such reference of the value `v` points into the same place below `place`. A
/// reference into a part of `t` that is not behind a pointer stays: the move ends that
/// part.
///
/// # Errors
///
/// The errors of α.
pub fn relocate_moved(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    place: &Place,
    rv: &Rvalue,
    v: &mut Tree,
) -> Result<(), AlphaError> {
    let Rvalue::Use(Operand::Move(t)) = rv else {
        return Ok(());
    };
    if !t.proj.is_empty() || place.has_deref() {
        return Ok(());
    }
    let mut refs = BTreeSet::new();
    v.places(&mut refs);
    if refs.is_empty() {
        return Ok(());
    }
    let from = cx.roots.local(cx.p, cx.tys, cx.facts, body, t.local)?;
    let Some(from) = cx.facts.places.get(from.index()).map(|i| i.root) else {
        return Ok(());
    };
    // The references behind a pointer of `t`, with the steps from the root.
    let mut moved: Vec<(PlaceId, Vec<(weft_facts::Step, String)>)> = Vec::new();
    for &r in &refs {
        let Some(info) = cx.facts.places.get(r.index()) else {
            continue;
        };
        if info.root != from
            || !info
                .steps
                .iter()
                .any(|s| matches!(s.kind, weft_facts::StepKind::Deref))
        {
            continue;
        }
        let mut chain = Vec::new();
        let mut at = r;
        while let Some(parent) = cx.facts.places.get(at.index()).and_then(|i| i.parent) {
            let Some(i) = cx.facts.places.get(at.index()) else {
                break;
            };
            let Some(&step) = i.steps.last() else {
                break;
            };
            let before = cx
                .facts
                .places
                .get(parent.index())
                .map_or(0, |x| x.display.len());
            chain.push((step, i.display.get(before..).unwrap_or("").to_string()));
            at = parent;
        }
        chain.reverse();
        moved.push((r, chain));
    }
    if moved.is_empty() {
        return Ok(());
    }
    let a = alpha(cx, body, st, place)?;
    let [to] = a.places.as_slice() else {
        return Ok(());
    };
    let mut map: BTreeMap<PlaceId, PlaceId> = BTreeMap::new();
    for (r, chain) in moved {
        let mut cur = *to;
        for (step, text) in &chain {
            cur = cx.facts.child(cur, *step, text);
        }
        map.insert(r, cur);
    }
    v.map_refs(&mut |set: &mut BTreeSet<PlaceId>| {
        let hit: Vec<PlaceId> = set
            .iter()
            .filter(|r| map.contains_key(r))
            .copied()
            .collect();
        for r in &hit {
            set.remove(r);
            if let Some(&n) = map.get(r) {
                set.insert(n);
            }
        }
        !hit.is_empty()
    });
    Ok(())
}

/// `Drop(p)`: the old value behind a pointer goes away. The state does not
/// change: the `Assign` after it gives the new value.
///
/// # Errors
///
/// None at stage F3.
pub const fn drop_place(
    _p: &Program,
    _body: BodyId,
    _st: &mut State,
    _place: &Place,
) -> Result<(), AlphaError> {
    Ok(())
}

/// `Consume(p)`: the linear value at `p` is finished. The move path has no
/// value after it.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn consume(p: &Program, body: BodyId, st: &mut State, place: &Place) -> Result<(), AlphaError> {
    if let Some((k, path)) = move_path(p, body, place)? {
        st.clear(k, &path);
    }
    Ok(())
}

/// `Uninit(p)`: the move path has no value.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn uninit(p: &Program, body: BodyId, st: &mut State, place: &Place) -> Result<(), AlphaError> {
    if let Some((k, path)) = move_path(p, body, place)? {
        st.clear(k, &path);
    }
    Ok(())
}

/// `Bounds(q, i)`: a read. Only a `move` of the index changes the state.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local does not exist.
pub fn bounds(
    p: &Program,
    body: BodyId,
    st: &mut State,
    _place: &Place,
    i: &Operand,
) -> Result<(), AlphaError> {
    moves(p, body, st, [i])
}

/// `Mention(q)`: no change.
///
/// # Errors
///
/// None.
pub const fn mention(
    _p: &Program,
    _body: BodyId,
    _st: &mut State,
    _place: &Place,
) -> Result<(), AlphaError> {
    Ok(())
}

/// `Print(ops)`: a read of each operand. A `move` operand moves.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local does not exist.
pub fn print(p: &Program, body: BodyId, st: &mut State, ops: &[Operand]) -> Result<(), AlphaError> {
    moves(p, body, st, ops)
}

/// `UnwindValue(p, a)`: the unwinder finishes the value; the `Dead` after it
/// ends the local.
///
/// # Errors
///
/// None.
pub const fn unwind_value(
    _p: &Program,
    _body: BodyId,
    _st: &mut State,
    _place: &Place,
) -> Result<(), AlphaError> {
    Ok(())
}

/// `UnwindKont(k)`: no change in this component.
///
/// # Errors
///
/// None.
pub const fn unwind_kont(
    _p: &Program,
    _body: BodyId,
    _st: &mut State,
    _k: LocalId,
) -> Result<(), AlphaError> {
    Ok(())
}

/// A task handle that goes to a callee, an operation or a continuation
/// leaves the values of the component (plan stage F18): its sites are lost
/// in state `st` after terminator `t` of body `body`.
///
/// A callee that joins a task handle on each path to its `Return` ends the
/// task on the normal edges (part `joins`, O3-9): its handle is not lost
/// there. On the abort edge (`abort`), only a callee that also joins the
/// handle on each path of an abort (part `abort_joins`) ends the task: an
/// abort before the `join` leaves the task running, and the handle is lost
/// (follow-up F19.3, E-1).
pub fn lose_given(cx: &mut Cx<'_>, body: BodyId, st: &mut State, t: &TermKind, abort: bool) {
    let ts = given_tasks(cx, body, st, t, abort);
    if !ts.is_empty() {
        st.lose_tasks(ts);
    }
}

/// The task sites that [`lose_given`] loses.
///
/// They are the sites of the handles that terminator `t` takes in state
/// `st` (before it): on the normal edges (`abort` false) the handles that
/// the callee does not join on each path to its `Return`, on an abort
/// (`abort`) the handles that it does not join on each path of an abort.
pub fn given_tasks(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    t: &TermKind,
    abort: bool,
) -> std::collections::BTreeSet<weft_ir::SpawnId> {
    if cx.p.spawns.is_empty() {
        return std::collections::BTreeSet::new();
    }
    let joined = super::tasks::joined_ops(cx, body, st, t);
    let mut ops: Vec<&Operand> = match t {
        TermKind::Call { args, .. } | TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Resume { arg, .. } => vec![arg],
        _ => Vec::new(),
    };
    if let TermKind::Call {
        callee: weft_ir::Callee::Value(f),
        ..
    } = t
    {
        ops.push(f);
    }
    ops.retain(|o| {
        !joined
            .iter()
            .any(|(j, early)| std::ptr::eq(*j, *o) && (*early || !abort))
    });
    if ops.is_empty() {
        return std::collections::BTreeSet::new();
    }
    super::tasks::operand_tasks(cx, body, st, ops).unwrap_or_default()
}

/// The transfer of terminator `t` of block `block`, on its normal edges.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a terminator that runs another body or
/// a task with no summary yet (stages F6 and later).
pub fn term(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: weft_ir::BlockId,
    st: &mut State,
    t: &TermKind,
) -> Result<(), AlphaError> {
    lose_given(cx, body, st, t, false);
    weak_values_stay(cx, body, st, t)?;
    match t {
        TermKind::Goto(_) => goto(st),
        TermKind::Switch { on, .. } => switch(cx.p, body, st, on),
        TermKind::Return => ret(st),
        TermKind::Unreachable | TermKind::UnwindExit => Ok(()),
        TermKind::Assert { cond, .. } => moves(cx.p, body, st, [cond]),
        // A runtime resume node (plan stage R0z Z4b): a resume point of the
        // clause, with no run of the block.
        TermKind::Call { .. } if cx.p.resume_run_at(body, block).is_some() => {
            super::clause::runtime_resume_term(cx, (body, block), st, t)
        }
        TermKind::Call { .. } => {
            *st = call_fixpoint(cx, (body, block), st, t)?.1;
            Ok(())
        }
        TermKind::Perform {
            cap: weft_ir::CapOperand::Row(e),
            op,
            args,
            dest,
            ..
        } => perform_row(cx, (body, block), st, (None, *e, *op), args, dest),
        TermKind::Perform {
            cap: weft_ir::CapOperand::Local(cap),
            op,
            args,
            dest,
            ..
        } => match super::clause::captured_cap(cx.p, cx.tys, body, cap) {
            // A perform through a capability that the closure captures: an
            // operation of a handler outside the closure; the node that runs
            // the closure runs the clause (plan stage F16).
            Some((_, e)) => perform_row(cx, (body, block), st, (Some(cap), e, *op), args, dest),
            None => match super::clause::passes_to_caller(cx.p, body, cap, *op)
                .or_else(|| super::clause::passes_to_capture(cx.p, body, cap, *op).map(|x| x.1))
            {
                // A handler with no clause for the operation passes it on,
                // and no local handler of the body serves it: an operation of
                // a handler of a caller, or of the handler of a capability
                // that the closure captures (stage R0d).
                Some(e) => perform_row(cx, (body, block), st, (Some(cap), e, *op), args, dest),
                None => super::clause::perform_local(cx, body, st, (cap, *op, args), dest),
            },
        },
        TermKind::Resume {
            kont, arg, dest, ..
        } => super::clause::resume(cx, body, st, (kont, arg, dest)),
        TermKind::IterNext { iter, dest, .. } => iter_next(cx, body, st, iter, dest),
        TermKind::Handle { handler, dest, .. } => {
            super::clause::handle(cx, body, st, *handler, dest)
        }
        TermKind::Scope { scope, dest, .. } => super::tasks::scope(cx, body, st, *scope, dest),
        TermKind::ScopeWait { orphans, .. } => {
            // A child failure runs the `fail` clause of a local handler of
            // the site of the scope (plan stage F18).
            let before = super::clause::runs_clauses(cx, body, t).then(|| st.clone());
            super::tasks::scope_wait(cx, body, st, orphans)?;
            super::clause::call_clauses(cx, (body, block), before.as_ref(), st, t)
        }
        TermKind::Spawn {
            site,
            scope,
            task,
            dest,
            ..
        } => super::tasks::spawn(cx, (body, block), st, (*site, scope), task, dest.as_ref()),
        TermKind::Join { task, dest, .. } => {
            // A child failure runs the `fail` clause of a local handler.
            let before = super::clause::runs_clauses(cx, body, t).then(|| st.clone());
            super::tasks::join(cx, body, st, task, dest)?;
            super::clause::call_clauses(cx, (body, block), before.as_ref(), st, t)
        }
        TermKind::Detach { task, .. } => super::tasks::detach(cx, body, st, task),
        TermKind::Fork { branches, dest, .. } => {
            // A child failure runs the `fail` clause of a local handler.
            let before = super::clause::runs_clauses(cx, body, t).then(|| st.clone());
            super::tasks::fork(cx, (body, block), st, branches, dest)?;
            super::clause::call_clauses(cx, (body, block), before.as_ref(), st, t)
        }
    }
}

/// The transfer of the call `t` from the state `st` where its callee runs
/// ([`state_in_call`]): the call, then the clauses that it runs.
///
/// # Errors
///
/// The errors of the transfer functions.
fn call_term(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &mut State,
    t: &TermKind,
) -> Result<(), AlphaError> {
    match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, targs),
            args,
            dest,
            ..
        } => {
            let before = super::clause::runs_clauses(cx, body, t).then(|| st.clone());
            call(cx, body, block, st, *f, targs, args, dest)?;
            super::clause::call_clauses(cx, (body, block), before.as_ref(), st, t)
        }
        TermKind::Call {
            callee: weft_ir::Callee::Value(f),
            args,
            dest,
            ..
        } => {
            // A function item or a parameter runs the clauses of a local
            // handler of its row (plan stage F17.2): they get the places of
            // the state before the call.
            let before = super::clause::runs_clauses(cx, body, t).then(|| st.clone());
            call_value(cx, body, block, st, f, args, dest)?;
            super::clause::call_clauses(cx, (body, block), before.as_ref(), st, t)
        }
        _ => Ok(()),
    }
}

/// The state that the callee of the call `t` can see, from the state `st`
/// before the call.
///
/// The callee can perform an operation of a local handler, or run a function
/// value, and then run a function value. So the last one can see what the
/// clause or the other function value changed (`two(|| s, || { s = &z[0] })`).
/// The state is `st` with the values after these changes: a fixpoint. It is
/// `st` if the call runs no function value. A linear value does not come in
/// ([`State::join_values`]).
///
/// # Errors
///
/// The errors of the transfer functions, and [`AlphaError::Later`] if the
/// state does not reach a fixpoint.
pub fn state_in_call(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    t: &TermKind,
) -> Result<State, AlphaError> {
    if runs_values(cx, t) {
        Ok(call_fixpoint(cx, (body, block), st, t)?.0)
    } else {
        Ok(st.clone())
    }
}

/// True if the call `t` can run a function value.
fn runs_values(cx: &Cx<'_>, t: &TermKind) -> bool {
    match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => cx.sums.get(*f).map_or(true, |s| !s.runs.is_empty()),
        TermKind::Call { .. } => true,
        _ => false,
    }
}

/// The state of [`state_in_call`], and the state after the call from it.
///
/// The last round of the fixpoint runs the call from the state that it gives,
/// so the caller does not run the call again.
fn call_fixpoint(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    t: &TermKind,
) -> Result<(State, State), AlphaError> {
    if !runs_values(cx, t) {
        let mut after = st.clone();
        call_term(cx, (body, block), &mut after, t)?;
        return Ok((st.clone(), after));
    }
    let clauses = super::clause::runs_clauses(cx, body, t);
    let p = cx.p;
    let mut from = st.clone();
    let mut rounds = super::widen::Rounds::<()>::default();
    for _ in 0..super::widen::Rounds::<()>::MOST {
        rounds.next();
        let mut after = from.clone();
        call_term(cx, (body, block), &mut after, t)?;
        let to = (&mut *cx.facts, &*cx.roots);
        let once = |f: &FnVal| once_value(p, f);
        if !rounds.join(to, (), &mut from, &mut |s| {
            s.join_values(&after, &once, clauses)
        }) {
            return Ok((from, after));
        }
    }
    Err(AlphaError::Later(
        "the values that a call changes do not reach a fixpoint (stage F17)",
    ))
}

/// `Goto`: no change.
///
/// # Errors
///
/// None.
pub const fn goto(_st: &mut State) -> Result<(), AlphaError> {
    Ok(())
}

/// `Switch`: a read of its operand; a `move` operand moves.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local does not exist.
pub fn switch(p: &Program, body: BodyId, st: &mut State, on: &Operand) -> Result<(), AlphaError> {
    moves(p, body, st, [on])
}

/// `Return`: no change; the frame ends.
///
/// # Errors
///
/// None.
pub const fn ret(_st: &mut State) -> Result<(), AlphaError> {
    Ok(())
}

/// The id of the run node of the terminator of block `block` of body
/// `body`: the splits and the one-place instances of a call are its own.
pub const fn run_inst(body: BodyId, block: weft_ir::BlockId) -> u32 {
    body.0.saturating_mul(1 << 16).saturating_add(block.0)
}

/// The body of the run node with the instance number `inst` ([`run_inst`]).
#[must_use]
pub const fn inst_body(inst: u32) -> BodyId {
    BodyId(inst >> 16)
}

/// What a `Call` of the function item `f` with the type arguments `targs`
/// gives: σ, the value of the result, the places that it changes, and the
/// values that go behind its reference arguments.
pub struct CallOut {
    /// σ of the run node.
    pub sigma: super::apply::Sigma,
    /// The summary of the callee.
    pub summary: super::summary::Summary,
    /// The value of the result.
    pub ret: Tree,
    /// The places that the call changes, with their callee root indexes.
    pub muts: Vec<(PlaceId, u32)>,
    /// The values that go behind the reference arguments that the call
    /// changes.
    pub stores: Vec<(PlaceId, Vec<PlaceId>)>,
    /// The summaries of the function values that the callee runs (part
    /// `runs`, stage F12).
    pub apps: Vec<Applied>,
    /// The function values that the callee puts into places of the caller
    /// (part `put_fns`, stage F13). Their references are in `stores`.
    pub put_fns: Vec<(PlaceId, BTreeSet<FnVal>)>,
    /// The task sites of the handles that a result of a type parameter
    /// gives back from the arguments of the type parameter (plan stage F20,
    /// O3-9 `through_id`).
    pub back_tasks: BTreeSet<weft_ir::SpawnId>,
    /// The nested slots of the node (`nested_slots`, plan stage R0z Z9c-C,
    /// part 2): empty if the node has none.
    pub late: Vec<SlotKey>,
    /// For each value with `TaskOf::apart`: the apps of its second run, with
    /// no places for the arguments (`apart_apps`, ADR 0029 stage F4). Their
    /// `Applied::task_run` is the index of the run.
    pub caps_only: Vec<Applied>,
    /// The apps that the runs of each parameter reach, for a callee with the
    /// part `held_results` (`ran_by`).
    pub ran: BTreeMap<(u32, bool), Ran>,
}

/// Adds to `Run::handled` of each plain run of a parameter of `f` the
/// effects that [`super::construn::const_run_handled`] gives for the
/// constant arguments `args` (plan stage R0z O97B, class r09).
fn const_handled(
    cx: &Cx<'_>,
    f: weft_ir::FnId,
    args: &[Operand],
    runs: &mut [super::summary::Run],
) {
    let vals: Vec<Option<i128>> = args
        .iter()
        .map(|o| match o {
            Operand::Const(weft_ir::Const::Int(v, _)) => Some(*v),
            Operand::Const(weft_ir::Const::Bool(x)) => Some(i128::from(*x)),
            _ => None,
        })
        .collect();
    if vals.iter().all(Option::is_none) {
        return;
    }
    let mut memo: BTreeMap<u32, Option<BTreeSet<String>>> = BTreeMap::new();
    for run in runs.iter_mut() {
        if run.capture || run.result || run.task || run.via_only {
            continue;
        }
        let more = memo.entry(run.param).or_insert_with(|| {
            super::construn::const_run_handled(cx.p, cx.tys, f, run.param, &vals)
        });
        if let Some(more) = more {
            run.handled.extend(more.iter().cloned());
        }
    }
}

/// The run node of a `Call` of function item `f` of block `block`, in state
/// `st` before it (`docs/ir.md` 6.7).
///
/// # Errors
///
/// Returns [`AlphaError::Later`] if `f` has no summary yet, and the errors of
/// σ.
#[allow(clippy::too_many_arguments)]
pub fn call_out(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: weft_ir::BlockId,
    st: &State,
    f: weft_ir::FnId,
    targs: &[TyId],
    args: &[Operand],
    dest: &Place,
) -> Result<CallOut, AlphaError> {
    let sums = cx.sums;
    let p = cx.p;
    let mut summary = sums.get(f).map_err(AlphaError::Later)?.clone();
    // Plan stage R0z C10: a re-entrant parameter needs the self call or an
    // inert value, else the node notes the reason of main.
    super::reentry::reentry_args(cx, body, st, f, &summary, args);
    // A runtime resume node (plan stage R0z Z4b): the block of the call is a
    // resumer, and its `resume` is the resume point of the node. Its code
    // touches no place outside its own frame, so the call does not apply its
    // summary.
    if p.resume_run_at(body, block).is_some() {
        summary.runs.clear();
    }
    // The effects that a local handler of the callee serves around each
    // run of a parameter, for the constant arguments of this call (plan
    // stage R0z O97B, class r09: a recursion that adds a handler for some
    // values of an argument). Both sets are must sets, so their union is.
    const_handled(cx, f, args, &mut summary.runs);
    let decl = p
        .fns
        .get(f.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))?;
    let inst = run_inst(body, block);
    note_back(cx, (body, block), st)?;
    let mut sigma = super::apply::sigma(cx, body, st, decl, targs, args, inst)?;
    sigma.cyclic = cx.cycles.has(body, block);
    // A clause that the call runs can get a reference into a local of the
    // callee (plan stage F15, `clause::given`).
    let gives = summary.gives_frame
        && p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .is_some_and(|blk| {
                super::clause::call_handlers(cx, body, &blk.term.kind)
                    .iter()
                    .any(|&h| super::clause::gives_refs(p, cx.tys, h))
            });
    if summary.ret_in_frame() || gives {
        let frame = cx.roots.frame(cx.facts, inst, &decl.name);
        sigma.frame = Some(frame);
        frame_held(cx, frame, &summary, &sigma)?;
    }
    sigma.local_ops = p
        .body(body)
        .and_then(|b| b.blocks.get(block.index()))
        .is_some_and(|blk| crate::factgen::frames::row_local(p, cx.tys, sums, &blk.term.kind));
    let ret_ty = place_ty(cx, body, dest)?;
    sigma.ret_ty = Some(ret_ty);
    let ret = super::apply::ret_value(cx, &summary, &sigma, ret_ty)?;
    let muts = super::apply::muts(cx, &summary, &sigma)?;
    let mut stores = super::apply::stores(cx, &summary, &sigma, &muts)?;
    // The function values that the callee runs, and the function values of
    // the result (stage F12).
    let r = Run0 {
        body,
        block,
        inst,
        st,
        op: None,
        from: None,
        env: &[],
        holds: super::apply::Holds::default(),
    };
    // The values that the callee puts into places of the caller (stage F13).
    let (put_refs, mut put_fns) = put_values(
        cx,
        r,
        &summary,
        &mut sigma,
        Given::Args(args),
        &mut |_, _| Ok((BTreeSet::from([FnVal::Unknown]), BTreeSet::new())),
    )?;
    stores.extend(put_refs);
    let mut apps = Apps {
        nest_ok: true,
        ..Apps::default()
    };
    let given = Given::Args(args);
    let back = apply_runs(
        cx,
        r,
        &summary.runs,
        &sigma,
        &mut |cx, run| param_fns(cx, r, run, given),
        &|_| false,
        0,
        &mut apps,
    )?;
    let ran = if summary.held_results.is_empty() && summary.held_over.is_empty() {
        BTreeMap::new()
    } else {
        ran_by(&apps, &back)
    };
    // The places that the values of the runs give back, where the callee
    // changes the result (issue #156).
    back.into_sigma(&mut sigma);
    let mut ret = ret;
    super::apply::add_gives(cx, &summary, &sigma, &mut ret);
    if !sigma.gives.is_empty() {
        stores.extend(super::apply::stores(cx, &summary, &sigma, &muts)?);
        let more = put_gives(cx, &summary, &sigma, &[])?;
        stores.extend(more.stores);
        put_fns.extend(more.put_fns);
    }
    apps.settle();
    add_served(cx, (body, block), &mut apps.out);
    let late = nested_slots(
        cx,
        (body, block),
        (&summary, &sigma),
        &stores,
        &put_fns,
        &mut apps,
    );
    let mut fs = ret_fns(cx, r, &summary, given, &mut |_, _| {
        Ok((BTreeSet::from([FnVal::Unknown]), BTreeSet::new()))
    })?;
    // The callee can give back a function value that a clause of a local
    // handler gives it (stage R0h, D3 form F).
    if let Some((f, q)) = cx.hx.given_back.get(&(body, block)) {
        fs.0.extend(f.iter().cloned());
        fs.1.extend(q.iter().copied());
    }
    // A result of a type parameter can be a function value of an argument
    // (`Box.new(f)`, `v.pop()`).
    if crate::props::ir_has_fns(cx.tys, ret_ty) && cx.tys.mentions_param(decl.ret) {
        // The function values of each argument that can hold a linear closure
        // of a type parameter.
        let mut linear = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let fns = reach_fns(cx, body, st, a)?;
            fs.0.extend(fns.iter().cloned());
            fs.1.extend(reach_refs(cx, body, st, a)?);
            if decl
                .params
                .get(i)
                .is_some_and(|&t| cx.tys.mentions_param(t))
                && operand(cx, body, st, a)?.flat().linear
            {
                linear.push(fns);
            }
        }
        // A linear closure of an argument of a type parameter can come back
        // (plan stage F20: `keep(|| commit(t))`), but not a closure that the
        // callee only runs (`fn run<T>(f: fn() -> T) -> T { f() }`).
        let mut back = fs.0.clone();
        drop_makers(cx, &mut back, ret_ty);
        if linear
            .iter()
            .any(|fns| has_unknown(fns) || fns.is_subset(&back))
        {
            ret.set_linear();
        }
    }
    // A task handle of an argument of a type parameter can come back in a
    // result of a type parameter (`let u = id(t); u.join()`, O3-9). A `join`
    // of the result ends the task of the handle: so the handle must be the
    // only one that can come back (F-2 of the review of group F, follow-up
    // F20.2). Only one parameter names a type parameter, it is not a
    // reference, and the argument holds the handle of one task site. A
    // callee with two such arguments can give one back and the other away
    // (`pick(t1, t2, k)`), and a callee with a reference to a container can
    // give back a handle of the container.
    let mut back_tasks = BTreeSet::new();
    if cx.tys.mentions_param(decl.ret) {
        let given: Vec<usize> = decl
            .params
            .iter()
            .enumerate()
            .filter(|(_, &t)| cx.tys.mentions_param(t))
            .map(|(i, _)| i)
            .collect();
        if let &[i] = given.as_slice() {
            let by_value = decl
                .params
                .get(i)
                .is_some_and(|&t| !super::sig::is_ref(cx.tys, t));
            if let (true, Some(a)) = (by_value, args.get(i)) {
                let tasks = operand(cx, body, st, a)?.flat().tasks;
                if tasks.len() == 1 {
                    back_tasks = tasks;
                }
            }
        }
        ret.top.tasks.extend(back_tasks.iter().copied());
    }
    let same = if cx.hx.given_back.contains_key(&(body, block)) {
        None
    } else {
        same_value(cx.tys, decl).and_then(|i| args.get(i))
    };
    let ret = if let Some(a) = same {
        let mut same = operand(cx, body, st, a)?;
        // The argument says by itself if it is linear.
        ret.top.linear = false;
        ret.top.empty = true;
        same.join(&ret);
        same
    } else {
        let mut ret = with_fns(cx, ret, ret_ty, fs);
        ret.top.many |= rets_many(cx, r, (&summary.ret.fns, summary.ret.many), given)?;
        let inner = args_inner(cx, body, st, args)?;
        ret.top.inner = inner.intersection(&ret.top.fns).cloned().collect();
        ret
    };
    let ret = back_ret(cx, inst, ret, ret_ty);
    Ok(CallOut {
        sigma,
        summary,
        ret,
        muts,
        stores,
        apps: apps.out,
        put_fns,
        back_tasks,
        late,
        caps_only: apps.caps_only,
        ran,
    })
}

/// The parameter whose value a result of `decl` always is: the result has the
/// type of a type parameter `T`, one parameter has type `T`, and no other
/// parameter names a type parameter. The body can make no other value of
/// type `T` (`fn id<T>(x: T) -> T`). So the result has each part of the
/// argument where the argument has it: `id((f, g)).0` is `f`.
fn same_value(tys: &TyTable, decl: &weft_ir::FnDecl) -> Option<usize> {
    if !matches!(tys.try_get(decl.ret), Some(Ty::Param(_))) {
        return None;
    }
    let mut named = decl
        .params
        .iter()
        .enumerate()
        .filter(|(_, &t)| tys.mentions_param(t));
    match (named.next(), named.next()) {
        (Some((i, &t)), None) if t == decl.ret => Some(i),
        _ => None,
    }
}

/// The nested slots of the run node of a call of a function item at block
/// `block` of body `body` (plan stage R0z Z9c-C, part 2): the keys that the
/// runs of depth 1 ask for (`Apps::nested`, [`nested_how`]), if the node can
/// have them. Else each one notes [`NESTED_TASK_RUN`] (the rule of main), and
/// its apps are plain apps again. The node keeps the rule of main for each of
/// these:
///
/// - R-NMULTI (with change C4 of the design review): more than one key at
///   the node (two values of the callee, two entries of the callee or of the
///   closure, two tasks), the callee has more than one entry in its part
///   `runs`, or a key has no app (the value applied before).
/// - R-NSLOT: the node runs a value as a task of an item slot
///   (`Applied::task_run`): two slots of one call are in sequence in the
///   facts, so the summary of the body would lose the tasks that run at the
///   same time.
/// - R-NCLAUSE: a clause of a local handler can run at the node, or at a
///   call node of the body of the closure or of a body inside it (as
///   R-VCLAUSE of [`capture_slots`]).
/// - R-AGAIN: the node is in a cycle of the body.
/// - R-NSTORE: the callee or a value that it runs stores a reference or a
///   function value into a place of the caller (the facts apply it at
///   `Ret`, after the late slot nodes; issue #104).
/// - R-NKIFACE, R-NKSTORE (plan stage R0z NREF): a body with a local that
///   can hold a reference or an `rc` handle, and an app of the node that is
///   a value of the interface or that gives a captured local such a value
///   ([`known_refs_apps`]).
fn nested_slots(
    cx: &Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    (summary, sigma): (&super::summary::Summary, &super::apply::Sigma),
    stores: &[(PlaceId, Vec<PlaceId>)],
    put_fns: &[(PlaceId, BTreeSet<FnVal>)],
    apps: &mut Apps,
) -> Vec<SlotKey> {
    if apps.nested.is_empty() {
        return Vec::new();
    }
    let keys: Vec<SlotKey> = apps.nested.iter().map(|(k, _)| *k).collect();
    let ok = match keys.as_slice() {
        [key @ SlotKey::Nested { closure, .. }] => {
            let term =
                cx.p.bodies
                    .get(body.index())
                    .and_then(|b| b.blocks.get(block.index()))
                    .map(|b| &b.term.kind);
            let clauses = term.is_none_or(|t| {
                !crate::factgen::frames::clause_handlers(cx.p, cx.tys, cx.sums, body, t).is_empty()
            });
            summary.runs.len() == 1
                && apps.out.iter().any(|a| a.nested == Some(*key))
                && apps.out.iter().all(|a| a.task_run.is_none())
                && !clauses
                && !inner_call_clauses(cx, *closure)
                && !sigma.cyclic
                && stores.is_empty()
                && put_fns.is_empty()
                && apps
                    .out
                    .iter()
                    .all(|a| a.stores.is_empty() && a.put_fns.is_empty())
                && known_refs_apps(cx, body, &apps.out)
        }
        _ => false,
    };
    if ok {
        return keys;
    }
    for _ in &keys {
        super::clause::note_pending(crate::factgen::Unsupported {
            group: crate::irbuild::scope::Group::C,
            reason: NESTED_TASK_RUN.to_string(),
        });
    }
    for a in &mut apps.out {
        if a.nested.take().is_some() {
            a.task_how = None;
        }
    }
    apps.nested.clear();
    Vec::new()
}

/// The changes of the states of the summaries `apps` that a run node
/// applies: the values that go into places of the caller, a linear value
/// in a changed place, the new value of each captured variable that a
/// closure rebinds.
///
/// `fns`: an argument of the run node can hold a linear value. A function
/// item puts only the values of its arguments into the places of the caller
/// (a function value behind a reference stays with the old pipeline), so
/// the summary of an item gives a linear closure to a place only with
/// `fns`. A closure and code of a caller can make one.
pub(crate) fn apply_apps(cx: &mut Cx<'_>, st: &mut State, apps: &[Applied], fns: bool) {
    for app in apps {
        let fns = fns || app.kind != super::apply::RunKind::Item;
        for (q, refs) in &app.stores {
            if let Some((k, path)) = cx.roots.path_of(cx.facts, *q) {
                st.add(k, &path, &Tree::leaf(AbsVal::refs(refs.iter().copied())));
            } else {
                st.store_behind(*q, refs.iter().copied());
            }
        }
        apply_put_fns(cx, st, &app.put_fns, &app.summary, &BTreeSet::new());
        // A change of a closure through a capture gives the place of the
        // capture a value of the type of the capture: no linear value goes
        // there if the type can hold no linear value and no function value
        // (issue #59: `let f3 = h1(2, tx); f3()` with `|| p0 += 1`).
        let plain = plain_env(cx, app);
        let changed: Vec<PlaceId> = app
            .muts
            .iter()
            .map(|(q, _)| *q)
            .filter(|q| !plain.contains(q))
            .collect();
        for (k, path) in can_get_linear_with(cx, &changed, fns) {
            if known_fn_slot(cx, app, k, &path) {
                continue;
            }
            st.add(k, &path, &Tree::leaf(AbsVal::of_type(true)));
        }
        // A closure that a callee runs (`late`) can run on no path: the
        // local keeps its old value too (a weak update; class D-REBIND of
        // stage F17: a closure that keeps a capability stayed in the local).
        for (k, v) in &app.rebinds {
            if app.late || app.alt {
                st.add(*k, &[], v);
            } else {
                st.write(*k, &[], v.clone());
            }
        }
        // The stores into the parts of such a variable that can come after its new
        // value (`|| { h = H { r: a }; h.r = b }`, hole hunt round 57).
        let part = |cx: &Cx<'_>, q: PlaceId| {
            let info = cx.facts.places.get(q.index());
            let at = cx.roots.path_of(cx.facts, q);
            at.filter(|(k, _)| {
                info.is_some_and(|i| i.parent.is_some()) && app.late_parts.contains(k)
            })
        };
        for (q, refs) in &app.stores {
            if let Some((k, path)) = part(cx, *q) {
                st.add(k, &path, &Tree::leaf(AbsVal::refs(refs.iter().copied())));
            }
        }
        let fns = app.put_fns.iter().filter(|x| part(cx, x.0).is_some());
        let put_fns: Vec<(PlaceId, BTreeSet<FnVal>)> = fns.cloned().collect();
        apply_put_fns(cx, st, &put_fns, &app.summary, &BTreeSet::new());
    }
}

/// True if the closure run `app` puts only known function values that own
/// no linear value into the part `path` of the local with key `k`, and the
/// part can hold nothing else.
///
/// The type of the part holds function values, and the type of the local
/// cannot be linear, so only a linear closure can make the part linear. The
/// part `put_fns` of the closure gives each function value that goes to the
/// part or below it, and [`apply_put_fns`] gives the part these values. Thus
/// the part gets no linear value of the type (`j.f = || v.clear()` in a
/// closure that captures `j` by reference, with `struct J { f: fn() }`, and
/// `l[0] = || print(2)` with `l: Vec<fn()>`).
fn known_fn_slot(cx: &mut Cx<'_>, app: &Applied, k: Key, path: &[PathStep]) -> bool {
    if app.closure.is_none() || app.summary.unknown_runs {
        return false;
    }
    let Some(local_ty) =
        cx.p.bodies
            .get(k.0.index())
            .and_then(|b| b.locals.get(k.1.index()))
            .map(|d| d.ty)
    else {
        return false;
    };
    if crate::props::ir_maybe_linear(cx.tys, local_ty) {
        return false;
    }
    let place = weft_ir::Place {
        local: k.1,
        proj: path
            .iter()
            .map(|s| match s {
                PathStep::Field(i) => weft_ir::Proj::Field(weft_ir::FieldIdx(*i)),
                PathStep::Variant(v) => weft_ir::Proj::Variant(weft_ir::VariantIdx(*v)),
            })
            .collect(),
    };
    let has_fns = crate::factgen::alpha::place_ty(cx.p, cx.tys, k.0, &place)
        .is_some_and(|t| crate::props::ir_has_fns(cx.tys, t));
    if !has_fns {
        return false;
    }
    let mut found = false;
    for (q, fns) in &app.put_fns {
        let at = cx.roots.path_of(cx.facts, *q);
        if at
            .as_ref()
            .is_none_or(|(kq, pq)| *kq != k || !pq.starts_with(path))
        {
            continue;
        }
        found = true;
        let known = fns.iter().all(|f| match f {
            FnVal::Item(..) => true,
            FnVal::Closure(_) | FnVal::Made(..) => !linear_closure(cx, f),
            _ => false,
        });
        if !known {
            return false;
        }
    }
    found
}

/// The run node runs one value in place of the other ones. Each entry of
/// `runs` has the new apps of one of these values and its entries of
/// [`Apps::reached`].
///
/// A `once` value that a capture of one of them holds moves for sure only if
/// each of them moves it (`let q = if b { || g() } else { noop }; q()` does
/// not run `g` on each path). A value moves what the values that it runs move
/// (`|| h()` with `let h = || g()`).
fn once_of_each(apps: &mut Apps, runs: &[(Range<usize>, Range<usize>)]) {
    if runs.len() < 2 {
        return;
    }
    let of: Vec<BTreeSet<usize>> = runs
        .iter()
        .map(|(out, asked)| apps.runs_of(out, asked))
        .collect();
    let moves = |apps: &Apps, at: &BTreeSet<usize>, src: &(BodyId, Place)| {
        at.iter()
            .filter_map(|&i| apps.out.get(i))
            .any(|a| a.once.contains(src))
    };
    let all: BTreeSet<usize> = of.iter().flatten().copied().collect();
    for i in all {
        let once = apps.out.get(i).map(|a| a.once.clone()).unwrap_or_default();
        for src in once {
            if of.iter().all(|at| moves(apps, at, &src)) {
                continue;
            }
            if let Some(a) = apps.out.get_mut(i) {
                if !a.once_unsure.contains(&src) {
                    a.once_unsure.push(src);
                }
            }
        }
    }
}

/// True if the function value `f` is a closure that moves a value that can
/// be linear into its environment (a `ByMove` capture of such a type).
pub(crate) fn linear_closure(cx: &mut Cx<'_>, f: &FnVal) -> bool {
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
        return false;
    };
    let p = cx.p;
    let Some(decl) = p.closures.get(c.index()) else {
        return false;
    };
    decl.captures
        .iter()
        .enumerate()
        .filter(|(_, cap)| cap.mode == weft_ir::CaptureMode::ByMove)
        .any(|(k, _)| {
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            crate::factgen::alpha::capture_ty(p, cx.tys, *c, k)
                .is_some_and(|t| crate::props::ir_maybe_linear(cx.tys, t))
        })
}

/// Takes the linear closures out of `fns`, the function values of a result
/// (or of a place) of type `t`, that cannot be there.
///
/// [`with_results`] keeps the maker beside the values that its runs give
/// back. The run used up the maker `f` of `let f = || { commit(t); || () }`,
/// so the result of `|| f()` is not linear. The type tells the two apart: a
/// run gives back a value with fewer levels of functions
/// ([`super::apply::fn_depth`]). A closure that stays can own the maker
/// (`|| { f(); () }`): then the maker stays too.
fn drop_makers(cx: &mut Cx<'_>, fns: &mut BTreeSet<FnVal>, t: TyId) {
    let most = super::apply::fn_depth(cx.tys, t, usize::MAX);
    let mut makers = BTreeSet::new();
    for f in fns.iter() {
        if linear_closure(cx, f) && least_depth(cx, f) > most {
            makers.insert(f.clone());
        }
    }
    if !makers.is_empty() && !fns.difference(&makers).any(|f| can_hold_fns(cx, f)) {
        fns.retain(|f| !makers.contains(f));
    }
}

/// The smallest depth ([`super::apply::fn_depth`]) that the type of the
/// closure `f` can have; 0 for another function value.
fn least_depth(cx: &mut Cx<'_>, f: &FnVal) -> usize {
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
        return 0;
    };
    let p = cx.p;
    let ret = p
        .closures
        .get(c.index())
        .and_then(|d| p.bodies.get(d.body.index()))
        .and_then(|b| b.locals.get(b.ret.index()));
    ret.map_or(0, |l| {
        super::apply::fn_depth(cx.tys, l.ty, 0).saturating_add(1)
    })
}

/// True if the environment of `f` can hold a function value. An item has no
/// environment. The environment of a value of a caller is not known.
fn can_hold_fns(cx: &mut Cx<'_>, f: &FnVal) -> bool {
    let c = match f {
        FnVal::Closure(c) | FnVal::Made(c, _) => *c,
        FnVal::Item(..) => return false,
        _ => return true,
    };
    let p = cx.p;
    let Some(decl) = p.closures.get(c.index()) else {
        return true;
    };
    (0..decl.captures.len()).any(|k| {
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        crate::factgen::alpha::capture_ty(p, cx.tys, c, k)
            .is_none_or(|t| super::apply::fn_depth(cx.tys, t, usize::MAX) > 0)
    })
}

/// The places of the captures of the closure of `app` (`Sigma::captures`:
/// the variable of a `Kept` or `ByRef` capture, the value of the closure for
/// a `ByMove` capture) that only captures of a type that can hold no linear
/// value and no function value stand for (issue #59). A change of the
/// closure there gives the place a value of that type, so no linear value.
fn plain_env(cx: &mut Cx<'_>, app: &Applied) -> BTreeSet<PlaceId> {
    let Some(c) = app.closure else {
        return BTreeSet::new();
    };
    let Some(decl) = cx.p.closures.get(c.index()) else {
        return BTreeSet::new();
    };
    let mut plain = BTreeSet::new();
    let mut other = BTreeSet::new();
    for (j, cap) in decl.captures.iter().enumerate() {
        if matches!(
            cap.mode,
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont
        ) {
            continue;
        }
        let places = app.sigma.captures.get(j).cloned().unwrap_or_default();
        // The type of the captured variable (or of the value of a `ByMove`
        // capture): the place of the capture holds a value of it.
        let ok = crate::factgen::alpha::place_ty(cx.p, cx.tys, decl.maker, &cap.source)
            .is_some_and(|t| {
                !crate::props::ir_maybe_linear(cx.tys, t) && !crate::props::ir_has_fns(cx.tys, t)
            });
        if ok {
            plain.extend(places);
        } else {
            other.extend(places);
        }
    }
    plain.retain(|q| !other.contains(q));
    plain
}

/// The places that the values `apps` of a run node change and that can get
/// a function value there: not the environment of a closure that changes
/// only captures that can hold no function value ([`plain_env`]). In
/// `par(f, g)` a run of `f` that counts does not put `g` into `f`.
fn app_changes(cx: &mut Cx<'_>, apps: &[Applied]) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for a in apps {
        let plain = plain_env(cx, a);
        let given: BTreeSet<PlaceId> = a.sigma.args.iter().flatten().copied().collect();
        out.extend(
            a.muts
                .iter()
                .map(|(q, _)| *q)
                .filter(|q| given.contains(q) || !plain.contains(q)),
        );
    }
    out
}

/// A run node with the arguments `args` that changes the places `changed`
/// can put a function value of an argument there (`v.push(f)`): each move
/// path of such a place whose local can hold a function value gets the
/// function values of the arguments (a weak update).
///
/// A place that no local owns gets the values in its heap slot (stage F13).
/// `results` has the values that runs of the arguments give back
/// ([`arg_results`]): they can go there too.
///
/// # Errors
///
/// The errors of α.
fn store_fns(
    cx: &mut Cx<'_>,
    body: BodyId,
    (before, st): (&State, &mut State),
    args: &[Operand],
    results: &AbsVal,
    changed: &[PlaceId],
) -> Result<(), AlphaError> {
    let mut fns = BTreeSet::new();
    let inner = args_inner(cx, body, st, args)?;
    // The number of arguments that hold a function value.
    let mut sources = 0_usize;
    let mut many = false;
    // The places that the environments of the function values point into:
    // the stored value holds them (hole H2 of the review of the ABC preview:
    // `fs.push(mk())`).
    let mut refs = BTreeSet::new();
    // An argument that points to a place that can hold a function value:
    // the callee can store one behind it.
    let mut behind = false;
    for a in args {
        if let Operand::Copy(q) | Operand::Move(q) = a {
            let t = place_ty(cx, body, q)?;
            if crate::props::ir_has_fns(cx.tys, t) {
                if is_ref_ty(cx.tys, t) || ir_props(cx.tys, t).holds_refs {
                    behind = true;
                }
                if !is_ref_ty(cx.tys, t) {
                    let v = operand(cx, body, st, a)?.flat();
                    sources = sources.saturating_add(usize::from(!v.fns.is_empty()));
                    many |= v.many;
                    fns.extend(v.fns);
                    refs.extend(v.refs);
                }
            }
        }
        if let Operand::Const(Const::Fn(f, t)) = a {
            sources = sources.saturating_add(1);
            fns.insert(FnVal::Item(*f, t.clone()));
        }
    }
    fns.extend(results.fns.iter().cloned());
    refs.extend(results.refs.iter().copied());
    if fns.is_empty() {
        return Ok(());
    }
    many |= sources > 1;
    for &q in changed {
        // The call can store a value next to the ones that the place had.
        let several = many || holds_fns(cx, before, q);
        match cx.roots.path_of(cx.facts, q) {
            Some((k, path)) => {
                let holds =
                    cx.p.bodies
                        .get(k.0.index())
                        .and_then(|b| b.locals.get(k.1.index()))
                        .is_some_and(|d| crate::props::ir_has_fns(cx.tys, d.ty));
                if holds {
                    let mut v = AbsVal::none();
                    v.fns.clone_from(&fns);
                    v.inner = inner.intersection(&fns).cloned().collect();
                    v.refs.clone_from(&refs);
                    v.many = several;
                    st.add(k, &path, &Tree::leaf(v));
                }
            }
            // A place that no local owns (behind a reference, in an `rc`
            // object): its heap slot gets the values (stage F13).
            None if behind => {
                st.store_fns_behind(q, fns.iter().cloned());
                st.store_behind(q, refs.iter().copied());
                if several {
                    st.store_many_behind(q);
                }
            }
            None => {}
        }
    }
    Ok(())
}

/// True if `t` is a reference type.
fn is_ref_ty(tys: &TyTable, t: TyId) -> bool {
    matches!(tys.try_get(t), Some(Ty::Ref(_)))
}

/// `Call` of a function item: the summary of the callee. The values that go
/// behind its reference arguments join into the move paths that they name
/// (a weak update); the moved arguments leave no value; the result binds to
/// `dest`.
///
/// # Errors
///
/// The errors of [`call_out`] and of α.
#[allow(clippy::too_many_arguments)]
pub(crate) fn call(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: weft_ir::BlockId,
    st: &mut State,
    f: weft_ir::FnId,
    targs: &[TyId],
    args: &[Operand],
    dest: &Place,
) -> Result<(), AlphaError> {
    let fns = args_linear(cx, body, st, args)?;
    let before = st.clone();
    let inner = args_inner(cx, body, st, args)?;
    let out = call_out(cx, body, block, st, f, targs, args, dest)?;
    // The nested slots of the node (plan stage R0z Z9c-C, part 2): the fact
    // generator makes their task nodes after the last run of the analysis.
    note_late_slots(cx, (body, block), &out.late);
    for (q, refs) in &out.stores {
        if let Some((k, path)) = cx.roots.path_of(cx.facts, *q) {
            st.add(k, &path, &Tree::leaf(AbsVal::refs(refs.iter().copied())));
        } else {
            st.store_behind(*q, refs.iter().copied());
        }
    }
    apply_put_fns(cx, st, &out.put_fns, &out.summary, &inner);
    let mut changed: Vec<PlaceId> = out.muts.iter().map(|(q, _)| *q).collect();
    let mut results = AbsVal::none();
    if !changed.is_empty() {
        let params = cx.p.fns.get(f.index()).map(|d| d.params.clone());
        for i in 0..args.len() {
            let params = params.as_deref().unwrap_or_default();
            results.join(&arg_results(cx, (body, block), &before, params, args, i)?);
        }
    }
    let fns = fns || results.linear;
    for (k, path) in can_get_linear_with(cx, &changed, fns) {
        st.add(k, &path, &Tree::leaf(AbsVal::of_type(true)));
    }
    apply_apps(cx, st, &out.apps, fns);
    note_multi_apps(cx, (body, block), &out.apps)?;
    changed.extend(app_changes(cx, &out.apps));
    store_fns(cx, body, (&before, st), args, &results, &changed)?;
    bind_result(cx, body, st, args, dest, out.ret)?;
    st.find_tasks(&out.back_tasks);
    Ok(())
}

/// Notes a run node whose function values can resume more than once (a
/// `multi` operation of a handler of a caller, OL-R2a, plan stage F16): an
/// applied summary is `multi`. The node gets re-entry edges
/// (`super::clause::Handlers::dyn_rows`). Only in a program that declares a
/// `multi` operation and a handler.
fn note_multi_apps(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    apps: &[Applied],
) -> Result<(), AlphaError> {
    check_cap_apps(cx, (body, block), apps)?;
    super::clause::note_cap_apps(cx, (body, block), apps);
    if cx.p.handlers.is_empty() || !crate::factgen::frames::has_multi_ops(cx.tys) {
        return Ok(());
    }
    // An applied summary whose `multi` operations each go to a local
    // handler that serves them resumes only through that handler: the local
    // re-entry edges of the node (`frames::Frames::reentries`) hold it, and
    // no handler of a caller resumes it (plan stage R0z P-OP follow-up, as
    // `frames::row_multi` for a call of a function item).
    let rows: Vec<&Applied> = apps
        .iter()
        .filter(|a| a.summary.multi && !multi_served_here(cx, body, block, a))
        .collect();
    // A closure in a closure performs through a capability that both of them
    // capture: the handler is outside this body too, as for the row.
    let captured = apps.iter().any(|a| {
        a.summary.performs.iter().any(|pf| {
            matches!(pf.cap, super::summary::CapIface::Cap(_)) && multi_effect(cx.tys, &pf.effect)
        })
    }) && crate::factgen::frames::captures_multi_again(cx.p, cx.tys, body)
        || apps.iter().any(|a| multi_outside(cx, body, a));
    if captured || !rows.is_empty() {
        cx.hx.dyn_rows.insert((body, block));
    }
    if captured {
        cx.hx.real_rows.insert((body, block));
    }
    // Code of a caller for a value of the interface: the caller gives the
    // value and applies its `multi` part at its own node (issue #56).
    if rows.iter().any(|a| !(a.code && a.run.is_some())) {
        cx.hx.real_rows.insert((body, block));
    }
    Ok(())
}

/// True if the applied closure `a` performs a `multi` operation through a
/// capability of a handler that is outside the closure of body `body`, and
/// whose clause can resume more than once.
///
/// The closure comes from outside too (`let h = || pick(); let zz = || { h();
/// print(e) }`): a later `resume` runs the rest of body `body` again (hole hunt
/// round 73).
fn multi_outside(cx: &Cx<'_>, body: BodyId, a: &Applied) -> bool {
    use super::clause;
    use crate::factgen::alpha::{unit_closure, unit_root};
    let (p, Some(c)) = (cx.p, a.closure) else {
        return false;
    };
    unit_closure(p, body).is_some()
        && a.summary.performs.iter().any(|pf| {
            let super::summary::CapIface::Cap(k) = pf.cap else {
                return false;
            };
            multi_effect(cx.tys, &pf.effect)
                && clause::capture_handler(p, c, k).is_some_and(|h| {
                    let outside = p
                        .handlers
                        .get(h.index())
                        .is_none_or(|d| unit_root(p, d.handled) != unit_root(p, body));
                    outside
                        && clause::serving_all(p, cx.tys, h)
                            .0
                            .iter()
                            .any(|&x| clause::multi_twice(p, x))
                })
        })
}

/// True if the effect with identity `id` has a `multi` operation.
fn multi_effect(tys: &TyTable, id: &str) -> bool {
    tys.effects()
        .iter()
        .any(|e| e.identity == id && e.ops.iter().any(|o| o.multi))
}

/// True if each `multi` operation of the applied summary `a` at the run
/// node at block `block` of body `body` goes to a local handler that serves
/// it ([`note_multi_apps`]). Code of a caller, a perform through a captured
/// capability, or a `multi` part that no perform explains does not count.
fn multi_served_here(cx: &Cx<'_>, body: BodyId, block: weft_ir::BlockId, a: &Applied) -> bool {
    use crate::factgen::frames::{resolve, Dest};
    if a.code || a.summary.unknown_multi {
        return false;
    }
    let Some(TermKind::Call {
        caps: weft_ir::CapArgs::Lexical(env),
        ..
    }) =
        cx.p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| &b.term.kind)
    else {
        return false;
    };
    let tys: &TyTable = cx.tys;
    let mut explained = false;
    for pf in a
        .summary
        .performs
        .iter()
        .filter(|pf| multi_effect(tys, &pf.effect))
    {
        explained = true;
        if !matches!(pf.cap, super::summary::CapIface::Row) {
            return false;
        }
        match resolve(cx.p, tys, *env, &pf.effect, true) {
            Dest::Past => return false,
            Dest::Handler { handler, .. } => {
                if super::clause::serving_all(cx.p, tys, handler).1 {
                    return false;
                }
            }
        }
    }
    explained
}

/// True if body `body` is in a clause (also through the makers of closures),
/// before the handled body of handler `h` on the way up, whose `handle` is
/// outside the handled body of `h`: the clause runs
/// with the handlers of the site of its own handler, so a closure that
/// performs through the capability of `h` runs outside `h` there (W0313;
/// plan stage R0k-b2, the review probes `q01` and `q03`: 85 `from_maker`).
fn clause_outside(p: &Program, body: BodyId, h: weft_ir::HandlerId) -> bool {
    let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return false;
    };
    // From `body` up (a closure goes to its maker): the handled body of `h`
    // first means that the node runs in it; a clause first runs with the
    // handlers of the site of its handler, which has `h` only if the clause is
    // inside the handled body of `h`.
    let mut at = Some(body);
    for _ in 0..=p.bodies.len() {
        let Some(x) = at else { return false };
        if x == hb {
            return false;
        }
        let Some(d) = p.body(x) else { return false };
        if matches!(d.kind, weft_ir::BodyKind::Clause(..)) {
            return !lexically_inside(p, x, hb);
        }
        at = match d.kind {
            weft_ir::BodyKind::Closure(c) => p.closures.get(c.index()).map(|cd| cd.maker),
            _ => d.parent,
        };
    }
    false
}

/// The escapes (W0313, `clause::Escape::Given`) of the closures of the summaries
/// `apps` that a task starts in body `body` (plan stage R0k-b2): an operation
/// through a captured capability of a local handler `h`, where `body` is in a
/// clause outside the handled body of `h` ([`clause_outside`]).
pub(crate) fn note_task_escapes(cx: &mut Cx<'_>, body: BodyId, apps: &[Applied]) {
    for a in apps {
        for pf in &a.summary.performs {
            let super::summary::CapIface::Cap(k) = pf.cap else {
                continue;
            };
            let caps = a
                .sigma
                .captures
                .get(k as usize)
                .cloned()
                .unwrap_or_default();
            for q in caps {
                let h = match cx.roots.role(cx.facts.place(q).root) {
                    Some(crate::factgen::alpha::Role::Local(key)) => {
                        match cx.p.body(key.0).map(|x| x.kind) {
                            Some(weft_ir::BodyKind::Handled(h)) => Some(h),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(h) = h.filter(|&h| clause_outside(cx.p, body, h)) {
                    let e = (h, super::clause::Escape::Given);
                    if !cx
                        .hx
                        .escapes
                        .iter()
                        .any(|x| super::clause::Escape::same_report(x, &e))
                    {
                        cx.hx.escapes.push(e);
                    }
                }
            }
        }
    }
}

/// Notes a run of closure `c` at block `block` of body `body` that performs
/// through its capture `k` of the capability of handler `h`, where the
/// capability is not live (rule D, form 3, "kept across the resume"; plan
/// stage R0z Q01, `clause::kept_nodes`).
///
/// Only in a clause whose `handle` is outside the handled body of `h`
/// ([`clause_outside`]): the rule of the run before the `resume`
/// ([`check_cap_apps`]), which gives W0313 while the capability is live.
fn note_dead_cap(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    c: Option<weft_ir::ClosureId>,
    k: u32,
    h: weft_ir::HandlerId,
) {
    let Some(c) = c else { return };
    if clause_outside(cx.p, body, h) {
        cx.hx
            .dead_caps
            .entry((body, block))
            .or_default()
            .insert((c, k, h));
    }
}

/// Notes the function values of the callee operand `callee` of the call of
/// a function value at block `block` of body `body`, in state `st` before
/// the call (R-KEPT-SOLE, plan stage R0z Q01; `clause::Handlers::run_values`).
///
/// Only for a node in a clause of a program with handlers. A callee with no
/// function value that the analysis follows is a value that it does not
/// know, as in [`value_out_ty`].
///
/// # Errors
///
/// The errors of α.
fn note_run_values(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    callee: &Operand,
) -> Result<(), AlphaError> {
    if cx.p.handlers.is_empty() || super::clause::enclosing_clause(cx.p, body).is_none() {
        return Ok(());
    }
    let mut fns = operand(cx, body, st, callee)?.flat().fns;
    if fns.is_empty() {
        fns.insert(FnVal::Unknown);
    }
    cx.hx
        .run_values
        .entry((body, block))
        .or_default()
        .extend(fns);
    Ok(())
}

/// True if body `x` is body `a` or a body inside it (through the parent
/// chain).
fn lexically_inside(p: &Program, x: BodyId, a: BodyId) -> bool {
    let mut at = Some(x);
    for _ in 0..=p.bodies.len() {
        match at {
            Some(y) if y == a => return true,
            Some(y) => at = p.body(y).and_then(|b| b.parent),
            None => return false,
        }
    }
    false
}

/// Checks the performs through a captured capability of the summaries that
/// a run node applies (plan stage F16): the capability names a local
/// handler whose clauses the node runs (`clause::call_handlers`). A
/// capability that left its handler (a closure that runs after its
/// `handle`, W0313) is not in scope.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for such a perform that the node does not
/// run the clause of.
fn check_cap_apps(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    apps: &[Applied],
) -> Result<(), AlphaError> {
    let later = AlphaError::Later("a capability that leaves its handler (stage F17)");
    for a in apps {
        for pf in &a.summary.performs {
            let super::summary::CapIface::Cap(k) = pf.cap else {
                continue;
            };
            let caps = a
                .sigma
                .captures
                .get(k as usize)
                .cloned()
                .unwrap_or_default();
            if caps.is_empty() {
                // The closure ran after its `handle` ended: a capability that
                // left its handler was found, and W0313 rejects the program.
                if !cx.hx.escapes.is_empty() {
                    continue;
                }
                // The run is a run outside the handler of the capture (stage
                // R0g). W0313 must reject the program: a closure that leaves
                // the handler must show in a component of the program (also
                // in a component of another function, for a closure that a
                // callee made). `factgen::emit` checks it at the end, and
                // else the old pipeline checks the program.
                let Some(h) = a
                    .closure
                    .and_then(|c| super::clause::capture_handler(cx.p, c, k))
                else {
                    return Err(later);
                };
                let copy = a.closure.is_none_or(|c| {
                    cx.p.closures
                        .get(c.index())
                        .is_none_or(|d| super::clause::in_copy(cx.p, d.body))
                });
                super::clause::note_pending_escape(h, false, copy);
                note_dead_cap(cx, (body, block), a.closure, k, h);
                continue;
            }
            let Some(t) =
                cx.p.body(body)
                    .and_then(|b| b.blocks.get(block.index()))
                    .map(|b| b.term.kind.clone())
            else {
                return Err(later);
            };
            let hs = super::clause::call_handlers(cx, body, &t);
            for q in caps {
                // A capture of a capture of the closure body of the node
                // (stage R0d): the node that runs the closure body runs the
                // clause (`apply::main`).
                if super::clause::env_cap_of(cx.p, cx.facts, cx.roots, q).is_some() {
                    continue;
                }
                // A capability of the maker of the closure body of the node
                // that the closure body captures too (plan stage R0z Z8): the
                // node that runs the closure body runs the clause
                // (`apply::main`).
                if super::clause::maker_cap_of(cx.p, cx.facts, cx.roots, body, q).is_some() {
                    continue;
                }
                let h = match cx.roots.role(cx.facts.place(q).root) {
                    Some(crate::factgen::alpha::Role::Local(key)) => {
                        match cx.p.body(key.0).map(|x| x.kind) {
                            Some(weft_ir::BodyKind::Handled(h)) => Some(h),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                // A clause of the handler itself runs the closure: the clause
                // runs outside its handler (V046). The perform gave the
                // closure to code that can keep it (W0313). A clause of
                // another handler whose `handle` is outside the handled body
                // runs outside the handler too ([`clause_outside`]).
                if let Some(h) = h.filter(|&h| clause_outside(cx.p, body, h)) {
                    cx.hx.escapes.push((h, super::clause::Escape::Given));
                    continue;
                }
                if !h.is_some_and(|h| hs.contains(&h)) {
                    // A capability that left its handler gives W0313 at the
                    // `handle` (`clause::Escape`), so W0313 rejects the
                    // program: the run is not checked.
                    if !cx.hx.escapes.is_empty() {
                        continue;
                    }
                    // The node does not run the clause (a task runs the
                    // closure, or the handler ended): W0313 or W0314 must
                    // reject the program (stage R0g, `factgen::emit`).
                    let Some(h) = h else {
                        return Err(later);
                    };
                    let copy = a.closure.is_none_or(|c| {
                        cx.p.closures
                            .get(c.index())
                            .is_none_or(|d| super::clause::in_copy(cx.p, d.body))
                    });
                    super::clause::note_pending_escape(h, true, copy);
                }
            }
        }
    }
    Ok(())
}

/// The most levels of values that a run node applies through the runs of
/// the values that it runs (`f` runs `g`, which runs `h`). Each value applies
/// one time at a run node, so a chain costs one application for each
/// closure (Q3-2), and the memo of the walk (`Apps::reach`) gives the result
/// of each level one time (plan stage R0z Z10). The bound is only a limit of
/// the resources (the stack and the time of a run node): a deeper chain stays
/// with the old pipeline.
const RUN_DEPTH: usize = 1024;

/// The depth bound of a run node before plan stage R0z Z10. A node whose
/// chain is deeper ([`Apps::deep`]) can ask for at most [`DEEP_ASKS`] values
/// (a limit of the resources: a chain of closures that hold each other in
/// their values, as `once` closures do, asks for each deeper value at each
/// level). A node with no deeper chain has no such limit, as before.
const SHALLOW_DEPTH: usize = 64;

/// The most values that a run node with a chain deeper than
/// [`SHALLOW_DEPTH`] asks to apply (`Apps::reached`); a node that asks for
/// more stays with the old pipeline.
const DEEP_ASKS: usize = 4 * RUN_DEPTH;

/// How a run node gives the arguments to a function value that it runs.
#[derive(Clone, Copy, Debug)]
pub enum Given<'o> {
    /// The operands of the call.
    Args(&'o [Operand]),
    /// A callee runs the value with arguments that the run node does not
    /// know: each parameter gets these places (the places that the callee
    /// gives to the run, part `runs`). The flag says if code of a caller
    /// there can resume more than once (the row of its function type).
    Opaque(&'o [PlaceId], bool),
}

impl Given<'_> {
    /// The places of a run, `None` for the arguments of a call.
    fn places(&self) -> Option<Vec<PlaceId>> {
        match self {
            Given::Args(_) => None,
            Given::Opaque(ps, _) => Some(ps.to_vec()),
        }
    }
}

/// A run of a function value of the interface (a parameter or a capture):
/// the summary of the body gets it (part `runs`).
#[derive(Clone, Debug)]
pub struct RunOf {
    /// The parameter, or the capture.
    pub param: u32,
    /// True for a capture of a closure.
    pub capture: bool,
    /// True for a run of a result of a run of the parameter
    /// (`FnVal::ParamResult`).
    pub result: bool,
    /// The places that the run node gives to the run.
    pub places: Vec<PlaceId>,
    /// The places that the references at or behind `places` point into, at
    /// each depth (`apply::held_closure` at the run node). A
    /// place of the frame in `places` holds references into them: the
    /// part `frame_held` of the summary (issue #171).
    pub deep: Vec<PlaceId>,
    /// Code of a caller there can resume more than once (the row of the
    /// function type of the value).
    pub multi: bool,
    /// The run can be on another thread (code of a caller, ADR 0006).
    pub task: bool,
    /// The block of the run node: a path to a `Return` that does not pass a
    /// run node can return with no run (`Run::maybe`).
    pub block: weft_ir::BlockId,
    /// The run node runs the value again on one path (`Run::seq`; the fact
    /// generator sets it, plan stage R0z Z9a).
    pub seq: bool,
    /// `seq` with no cycle that only the re-entry of a `multi` operation
    /// makes (`Run::seq_loop`).
    pub seq_loop: bool,
    /// The run is in a task of the body (a spawn or a `fork` branch runs it;
    /// the fact generator sets it, plan stage R0z Z9a): not the worst way of
    /// code of a caller, which can run it on another thread too (`task`).
    pub in_task: bool,
    /// The run node can end with no run: a callee runs the value on some
    /// paths only (its run is `maybe`), or code of a caller gets it. Its
    /// block does not count as a block that runs the value (hole H5b of the
    /// second review of the ABC preview). The fact generator sets it too, if
    /// a path of the nodes from the entry to a `Return` passes no run node:
    /// a run in a `handle` or a `scope` that some paths do not reach (hole
    /// hunt round 18, `crate::factgen` `unsure_runs`).
    pub maybe: bool,
    /// The run node gives the value to a callee that can abort before it
    /// runs the value, or the body can abort before the run node
    /// (`Run::late`; the fact generator sets the second part).
    pub late: bool,
    /// The callee, or the body, can lose the value in an abort that a handler
    /// of its own catches (`Run::caught`).
    pub caught: bool,
    /// The body of the run node.
    pub body: BodyId,
    /// The values of the interface whose run comes before on a path where
    /// code of a caller can resume more than once (`Run::after`; filled by
    /// the fact generator, `crate::factgen` `runs_after`).
    pub after: BTreeSet<super::summary::RunKey>,
    /// The run node only gives the value to code of a caller as an argument
    /// (`Run::via_only`, stage R0e fix 3).
    pub via_only: bool,
    /// The values of the interface whose code gets the value
    /// (`Run::via`).
    pub via: Vec<super::summary::Via>,
    /// Each run as a task (`task`) comes from code of the value itself
    /// (`Run::self_via`, issue #165). True with no `task`.
    pub self_via: bool,
    /// The effects that a local handler serves around the run
    /// (`Run::handled`, plan stage R0z O97B, part 1).
    pub handled: BTreeSet<String>,
    /// The places that a reference of a callee keeps across the run
    /// (`Run::kept` of the callee, through σ), and then the places that a
    /// reference of the body keeps across the run node (the fact
    /// generator adds them, `crate::factgen` `kept_runs`; stage ALIASRUN).
    pub kept: Vec<PlaceId>,
    /// The nodes of the run in the facts of the body (the fact generator
    /// sets them): the liveness of the references there gives `kept`.
    pub nodes: Vec<weft_facts::NodeId>,
    /// The places of each position of the run (`Run::by_arg`, stage
    /// ALIASRUN); `None` if they are not known.
    pub by_arg: Option<Vec<Vec<PlaceId>>>,
    /// The task of the facts of the body that runs the value (the fact
    /// generator sets it): the references that are live while the task can
    /// run are kept across the run (`kept`, stage ALIASRUN).
    pub task_id: Option<weft_facts::TaskId>,
    /// A task of a scope of the maker of the closure body runs the value
    /// (`tasks::MakerRun`).
    pub maker: bool,
    /// The body changes a place that a result of the run points into
    /// (`Run::ret_changed`, issue #156; the fact generator sets it).
    pub ret_changed: bool,
    /// The change can be behind a reference in that place (`Run::ret_deep`).
    pub ret_deep: bool,
    /// The body reads a place that a result of the run points into
    /// (`Run::ret_read`, issue #156).
    pub ret_read: bool,
    /// The run node discards the result (`Run::ret_dropped`).
    pub ret_dropped: bool,
    /// The result has a root of its own (`Role::Gret`), so the values of the
    /// body show where it goes (`Run::ret_local`).
    pub ret_rooted: bool,
    /// The places behind each position of the run (`Run::held_by_arg`,
    /// issue #157); `None` if they are not known.
    pub held_by_arg: Option<Vec<Vec<PlaceId>>>,
    /// A run of the caller passed `held_by_arg` up to this run (issue #157).
    pub held_seen: bool,
    /// The places that the tasks of a callee change and read while code of
    /// a caller runs the value (`Run::during` of the callee, issue #180): the
    /// body gives the value to that code (`via_up`).
    pub during: (Vec<PlaceId>, Vec<PlaceId>),
    /// The places that a callee gave to an earlier run and that are gone at
    /// this run (`Run::lost`, through σ), and those of the body itself
    /// (`crate::factgen` `lost_runs`).
    pub lost: Vec<PlaceId>,
}

impl RunOf {
    /// The entry of a value of the interface that task `t` (a `fork` branch)
    /// captures and does not run: a run on some paths only, with no places
    /// and no result. `key` is the parameter or the capture, true for a
    /// capture, and true for a result of the value.
    pub fn kept_by_task(
        key: super::summary::RunKey,
        (body, block, node): (BodyId, weft_ir::BlockId, weft_facts::NodeId),
        t: weft_facts::TaskId,
    ) -> Self {
        Self {
            param: key.0,
            capture: key.1,
            result: key.2,
            places: Vec::new(),
            deep: Vec::new(),
            multi: false,
            task: true,
            block,
            seq: false,
            seq_loop: false,
            in_task: true,
            maybe: true,
            late: true,
            caught: false,
            body,
            after: BTreeSet::new(),
            via_only: false,
            via: Vec::new(),
            self_via: false,
            handled: BTreeSet::new(),
            kept: Vec::new(),
            lost: Vec::new(),
            nodes: vec![node],
            by_arg: None,
            task_id: Some(t),
            maker: false,
            ret_changed: false,
            ret_deep: false,
            ret_read: false,
            ret_dropped: true,
            ret_rooted: false,
            held_by_arg: None,
            held_seen: false,
            during: (Vec::new(), Vec::new()),
        }
    }
}

/// How a callee runs a value as a task (`Applied::task_how`, stage R0f):
/// `TaskHow` and `Run::many` of the entry of the part `runs`, with the places
/// of σ of the callee.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TaskOf {
    /// `TaskHow::thread`.
    pub thread: bool,
    /// `TaskHow::twice`.
    pub twice: bool,
    /// `TaskHow::apart` holds at the run node: the arguments are separate
    /// (ADR 0029, stage F4). `CallOut::caps_only` has the second run.
    pub apart: bool,
    /// `Run::many`.
    pub many: bool,
    /// `Run::many` of a run that is not the worst way of a function with no
    /// body (`TaskHow::no_body`): the callee itself runs the value more than
    /// once, also when it runs it as code of a caller (ONCE-a of the R0z hole
    /// report: `fn y(f: fn(fn())) { f(|| f(..)) }`).
    pub own_many: bool,
    /// `Run::task_seq` (plan stage R0z Z9a).
    pub seq: bool,
    /// `TaskHow::foreign`.
    pub foreign: bool,
    /// A clause of the callee runs the value as a task
    /// (`tasks::clause_tasks`): only `foreign` of an item with a body says so.
    pub clause: bool,
    /// `TaskHow::with`.
    pub with: BTreeSet<(u32, bool)>,
    /// The places of `TaskHow::writes`.
    pub writes: Vec<PlaceId>,
    /// The places of `TaskHow::reads`.
    pub reads: Vec<PlaceId>,
    /// `TaskHow::waits`.
    pub waits: BTreeSet<super::summary::Waited>,
}

/// One summary that a run node of a function value applies (`docs/ir.md`
/// 6.7): of a value that the callee can be, or of a value that such a
/// value runs (part `runs`).
#[derive(Clone, Debug)]
pub struct Applied {
    /// For a value that the callee runs as a task (`task_run`): how the
    /// callee runs it, with the places of σ of the callee (stage R0f: a
    /// call of a function value has no summary of one callee).
    pub task_how: Option<TaskOf>,
    /// The kind of the run node.
    pub kind: super::apply::RunKind,
    /// The name of the callee, for the diagnostics.
    pub name: String,
    /// σ of the run node.
    pub sigma: super::apply::Sigma,
    /// The summary.
    pub summary: super::summary::Summary,
    /// The value of the result, for a value of the callee itself.
    pub ret: Option<Tree>,
    /// The places that the run changes, with their callee root indexes.
    pub muts: Vec<(PlaceId, u32)>,
    /// The references that go into places of the caller (a weak update):
    /// the part `stores` of an item, and the part `puts` of a closure.
    pub stores: Vec<(PlaceId, Vec<PlaceId>)>,
    /// The captured variables that the run gives a whole new value (part
    /// `rebinds`): the key of the variable and its new value.
    pub rebinds: Vec<(Key, Tree)>,
    /// The variables of `rebinds` that can get a store into a part after the
    /// new value (part `late_parts`).
    pub late_parts: BTreeSet<Key>,
    /// The variables that the run uses (part `uses`): the index of each
    /// `Kept` and `ByRef` capture and its source, in the body of its maker.
    pub uses: Vec<(u32, BodyId, Place)>,
    /// The places of `once` values that the run moves: the source of a
    /// capture that holds a `once` closure and that the run calls.
    pub once: Vec<(BodyId, Place)>,
    /// The values of the arguments of a run (part `runs`) that hold a `once`
    /// closure: the run moves them, and a run again uses them (W0502).
    pub once_args: Vec<(BodyId, Operand)>,
    /// The body gives the value to code of a caller (hole hunt round 83).
    pub to_code: bool,
    /// The run happens again at the `Ret` node (a value that runs another
    /// value `Many` times, OR3).
    pub again: bool,
    /// With `again`: the run happens again on one path (plan stage R0z Z9a,
    /// review round 2). An app that is `again` only because the callee runs
    /// the value on more than one exclusive path (`Run::many` with no
    /// `Run::seq`) runs at most one time on each path.
    pub seq: bool,
    /// `seq` with no cycle that only the re-entry of a `multi` operation of
    /// the callee makes (`Run::seq_loop`, review round 3).
    pub seq_loop: bool,
    /// With `again`: the run happens one time, at the `Main` node or at the
    /// `Ret` node (a body that runs two values can run them in each order).
    /// A `once` value runs once then (no W0502: `fn both(f, g) { f(); g() }`
    /// with one `once` closure, stage F12-fix3 finding (a)).
    pub order: bool,
    /// The run happens at the `Ret` node, after the parts of the summary of
    /// the run node (a value that a callee runs: the callee can change a
    /// place before it runs the value, which then reads a reference into
    /// it).
    pub late: bool,
    /// With `late`: after the run, the callee can perform or abort
    /// (`Run::then`, follow-up F19.4): code of a handler of the caller can
    /// run at the node while a task that the value starts runs.
    pub then: bool,
    /// The callee can abort before its run of the value (`Run::before`).
    pub before: bool,
    /// A run of a function value of the interface: code of a caller here,
    /// and an entry of the part `runs` of the summary of the body.
    pub run: Option<RunOf>,
    /// The callee runs the value as a task: the index of its entry of the
    /// part `runs` of the summary of the callee (plan stage F19). The run
    /// node applies it at its task nodes.
    pub task_run: Option<usize>,
    /// The parameter of the callee whose value the run is (part `runs` of
    /// the summary of the callee), for a run that a callee does.
    pub callee_param: Option<u32>,
    /// The closure whose summary this is (a closure of the component, or
    /// one that a callee made); `None` for an item and for code of a
    /// caller.
    pub closure: Option<weft_ir::ClosureId>,
    /// The summary is code of a caller (map N2): the value that the caller
    /// gives applies its own aborts where the caller runs it.
    pub code: bool,
    /// The places that code of a caller can change through the environment
    /// of the function value (the wildcard places of the references of the
    /// value): `lends_mut` and `reads_at` at the node.
    pub lends: Vec<PlaceId>,
    /// The function values that the run puts into places of the caller
    /// (part `put_fns`, stage F13). Their references are in `stores`.
    pub put_fns: Vec<(PlaceId, BTreeSet<FnVal>)>,
    /// The places that code of a caller can read and that the body can
    /// name: the places behind the parameters of the body and the `rc`
    /// groups that their types reach (`reads_at` at the node; the summary
    /// oracle found them, `docs/ir.md` 8.5).
    pub reads: Vec<PlaceId>,
    /// The places that the references of a capture point into, for each
    /// capture of a closure that can hold a reference to a value that holds
    /// a reference. The run can read through the chain, so the node uses
    /// the variables of the references on it, as for a call argument
    /// (`factgen::templates::deep_uses`, class C-RR of the self-attack of
    /// stage F16).
    pub deep: Vec<PlaceId>,
    /// The places that the tasks of a callee change while the callee runs
    /// the value (`Run::during` of the callee, stage R0e fix, OR7). The run
    /// node checks the places of the value against them (W0312), and a
    /// value of the interface gives them to the part `runs` of the body.
    pub during_writes: Vec<PlaceId>,
    /// The values of the interface of the body that the callee can run before
    /// this value, and between two runs of it (`Run::turns` of the callee,
    /// hole hunt round 26).
    pub turns: super::summary::Turns,
    /// The places that the other values change that the callee can run between
    /// two runs of this value (hole hunt round 26).
    pub between: Vec<PlaceId>,
    /// The places that the other values change that the callee can run after a
    /// run of this value (hole hunt round 28).
    pub behind: Vec<PlaceId>,
    /// The places that the tasks of the callee read while it runs the value.
    pub during_reads: Vec<PlaceId>,
    /// The places that the callee can change after it runs the value
    /// (`Run::rest`): a task that the value starts can still run then.
    pub rest_writes: Vec<PlaceId>,
    /// The places that the callee can read after it runs the value.
    pub rest_reads: Vec<PlaceId>,
    /// `Run::rest_caught` of the callee.
    pub rest_caught: bool,
    /// The places that the function values change that the body gives to a run
    /// (`super::summary::Run::given`).
    pub given_writes: Vec<PlaceId>,
    /// The places that these function values read.
    pub given_reads: Vec<PlaceId>,
    /// `super::summary::Run::given_race`.
    pub given_race: bool,
    /// The places that the callee changes while it holds a result of the
    /// value (`Run::over`).
    pub over: Vec<PlaceId>,
    /// Each run gives back its own part of what it gets, or a place of a
    /// capture (`TaskHow::apart`): the callee compares the first ones with
    /// `over` itself, as it compares what it gives to the run.
    pub over_apart: bool,
    /// The results that the closure of the app holds across the values that it
    /// runs (part `held_results` of its summary, hole hunt round 30).
    pub held: Vec<HeldRun>,
    /// The places that the callee itself changes after it runs the value
    /// (`Run::later`).
    pub later: Vec<PlaceId>,
    /// The callee only gives the value to code of a caller (`Run::via_only`),
    /// and that code can run it more than once (stage R0e fix 3, H19): the
    /// worst way unless the run node knows the code (`transfer::via_twice`).
    pub via_twice: bool,
    /// The spawn sites of the tasks of a scope of a maker that run the
    /// value (`TaskHow::tasks`, stage R0f): the run node gives the places
    /// of the value to these tasks too.
    pub maker_tasks: Vec<u32>,
    /// With `maker_tasks`: how the callee runs the value at the same time as
    /// these tasks (`tasks::maker_hows`), and the values of the interface of
    /// the body that it runs with them (index, true for a capture).
    pub maker_hows: Vec<MakerHow>,
    /// For a value of the interface (`run`): the parameters of the callee
    /// whose runs reach the value, also through the values that they run,
    /// and also a run that does not apply the value again (a value applies
    /// one time at a run node). The task nodes of a call find the values of
    /// the interface that the callee runs with a task (`TaskHow::with`) by
    /// them (plan stage R0z Z9c-A, C1).
    pub reach: Vec<u32>,
    /// The capture of the closure of the run node whose run (an entry of
    /// the part `runs` of the summary of the closure) gives the app: the
    /// key of its capture slot (plan stage R0z Z9c-B, part 1).
    pub callee_capture: Option<u32>,
    /// For a value of the interface (`run`): the captures of the closure of
    /// the run node whose runs reach the value, as [`Applied::reach`] for
    /// the parameters (plan stage R0z Z9c-B, part 1).
    pub cap_reach: Vec<u32>,
    /// The nested slot of the run node that runs the value (plan stage R0z
    /// Z9c-C, part 2): the app goes to the late slot nodes of the key, and
    /// `task_how` has how the closure of the key runs the value.
    pub nested: Option<SlotKey>,
    /// The effects that a local handler of a callee serves around this run
    /// (`Run::handled` of the entries on the way, plan stage R0z O97B, part
    /// 1). Only a function item and code of a caller use it: they perform
    /// with the handlers of the frame that runs them.
    pub handled: BTreeSet<String>,
    /// A value on the way from the run node to this app is not a function
    /// item (a closure, a `Made` closure, an unknown value), or a run on the
    /// way is a task (plan stage R0z O97B, part 1). The app then does not
    /// perform with the handlers of the frames of the callees: `handled`
    /// does not grow, and the run node does not add its own handlers.
    pub sealed: bool,
    /// The value is a closure that a callee made (`FnVal::Made`, plan stage
    /// R0z O97B, part 2).
    pub made: bool,
    /// The run node can run another value in place of this one: the callee
    /// value, or the run of a summary on the way to this app, has more than
    /// one function value (stage R0zrm P101). A capture that the app
    /// rebinds then keeps its old value too (a weak update of part
    /// `rebinds`).
    pub alt: bool,
    /// The value is code of a caller whose function type states no row
    /// (plan stage R0z O97B, part 2): its effects pass through, so it can
    /// perform each effect of the handlers of the node.
    pub open_row: bool,
    /// The value stands for a value that a callee gives to a value that it
    /// runs (an unknown value of `Given::Opaque` below the first depth,
    /// plan stage R0z O97B, part 2): the callee itself, or the run node
    /// through another app, applies the values that it can be.
    pub stand_in: bool,
    /// The callee can return with no run of the value (`Run::maybe`, a run
    /// as a task, or a value that it only gives to code of a caller): a
    /// closure that owns a linear value and that the callee takes from a
    /// place of the caller can go away with no run.
    pub unsure: bool,
    /// The sources in `once` that the closure moves on some paths only.
    pub once_unsure: Vec<(BodyId, Place)>,
    /// The places behind the references of the captures that hold a `once`
    /// closure, where the run takes it out (`let c = || rs(r); c()` with
    /// `r = &fs`): the owner of the place moves (hole hunt round 25).
    pub once_refs: Vec<PlaceId>,
    /// The run takes a closure of `once_refs` out on some paths only.
    pub once_refs_unsure: bool,
    /// The sources in `once` that the closure runs more than once.
    pub once_twice: Vec<(BodyId, Place)>,
    /// The operations of each effect that the value can perform to the
    /// handlers of the frame that runs it (a function item:
    /// [`crate::factgen::frames::item_row_ops`], plan stage R0z O97B,
    /// P-OP). `None`: each operation of each effect of its row.
    pub ops: Option<std::collections::BTreeMap<String, BTreeSet<u32>>>,
}

/// How a callee runs a value at the same time as the tasks of a scope of a
/// maker that run it, and the values of the interface of the body (index,
/// true for a capture) that it runs with them.
pub type MakerHow = (TaskOf, Vec<(u32, bool)>);

impl Applied {
    /// The tasks of the sites `tasks` run the value too (`maker_tasks`), and
    /// `how` has how the callee runs it with them (`maker_hows`).
    fn add_maker(&mut self, tasks: &[u32], how: Option<&MakerHow>) {
        for &t in tasks {
            if !self.maker_tasks.contains(&t) {
                self.maker_tasks.push(t);
            }
        }
        self.maker_hows.extend(how.cloned());
    }
}

/// A late slot of a run node (plan stage R0z Z9c-B, S1).
///
/// The fact generator makes its four task nodes after the last run of the
/// analysis (`crate::factgen::nodes::NodeTable::late_slot_nodes`), for a
/// value that the callee runs as a task and that no argument of the node
/// gives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlotKey {
    /// Capture `capture` of closure `closure`, the callee: the closure runs
    /// the value of the capture as a task (part 1, `VALUE_TASKS`).
    Capture {
        /// The closure that the node runs.
        closure: weft_ir::ClosureId,
        /// The capture of the closure.
        capture: u32,
    },
    /// A nested slot (plan stage R0z Z9c-C, part 2, F18): the callee runs
    /// the closure `closure` of the component as plain code (entry `outer`
    /// of the part `runs` of the callee), and the closure runs a parameter
    /// of the body as a task that ends before the closure returns (entry
    /// `inner` of the part `runs` of the closure).
    Nested {
        /// The entry of the part `runs` of the callee that runs the closure.
        outer: u32,
        /// The closure that the callee runs.
        closure: weft_ir::ClosureId,
        /// The entry of the part `runs` of the closure that runs the task.
        inner: u32,
    },
}

/// The places that the references of the captures of closure `decl` point
/// into at the run node (σ(`CaptureHeld(k)`)), for each capture whose value
/// can hold a reference to a value that holds a reference (`kr:
/// &Vec<&i64>`). The run can read through the chain (class C-RR of the
/// self-attack of stage F16): see [`Applied::deep`].
fn capture_chains(
    cx: &mut Cx<'_>,
    decl: &weft_ir::ClosureDecl,
    sigma: &super::apply::Sigma,
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for (k, cap) in decl.captures.iter().enumerate() {
        if matches!(
            cap.mode,
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont
        ) {
            continue;
        }
        let deep = alpha::place_ty(cx.p, cx.tys, decl.maker, &cap.source)
            .is_some_and(|t| crate::factgen::templates::refs_to_refs(cx.tys, t));
        if !deep {
            continue;
        }
        if let Some(hs) = sigma.cap_helds.get(k) {
            out.extend(hs.iter().copied());
        }
    }
    out.sort();
    out.dedup();
    out
}

/// What a `Call` of a function value gives: the summaries that it applies
/// and the value of the result.
#[derive(Clone, Debug)]
pub struct ValueOut {
    /// The summaries, the values of the callee first.
    pub apps: Vec<Applied>,
    /// The value of the result: the join of the results of the values of the
    /// callee.
    pub ret: Tree,
    /// The callee can be a `once` closure: the call moves it (W0502 at a
    /// second call, also through a copy of the local, B12-fn-once).
    pub once: bool,
    /// The capture slots of the node (`capture_slots`, plan stage R0z
    /// Z9c-B, part 1): empty if the node has none.
    pub late: Vec<SlotKey>,
}

/// True if body `body` is a closure body whose facts are in the terms of
/// its interface: the summary of the closure (`super::summarize::closure`).
pub fn in_interface(cx: &Cx<'_>, body: BodyId) -> bool {
    alpha::unit_closure(cx.p, body).is_some_and(|cb| !cx.roots.is_instantiated(cb))
}

/// The function values that a value at fact place `at` can be (`docs/ir.md` 6.6).
///
/// They are the values of the move path of a local that holds the place, a value of a parameter
/// (`FnVal::Param`) or of a capture (`FnVal::Capture`) for a place of the interface, the
/// values of the variable of the cell of a `ByRef` capture, and [`FnVal::Unknown`] for
/// another place (a place of a caller, of an `rc` object, of a callee frame). A place
/// that no local owns also gives the values of its heap slot (stage F13).
pub fn fns_at(cx: &Cx<'_>, st: &State, at: PlaceId) -> BTreeSet<FnVal> {
    let mut out = fns_of_role(cx, st, at);
    // A place that no local owns: the values that the body stored in its
    // heap slot too (stage F13).
    if !st.behind_fns().is_empty() && cx.roots.path_of(cx.facts, at).is_none() {
        out.extend(stored_fns_at(cx.facts, st, at));
    }
    out
}

/// True if a value of type `t` (with `result`: a result of a run) can give a
/// reference to a place that holds a function value: `fn() -> &Vec<fn()>`,
/// or `&Vec<fn()>` for a result (round 35 of the hole hunt).
fn runs_give_refs_to_fns(tys: &TyTable, t: TyId, result: bool) -> bool {
    /// The most types that the walk looks at.
    const TYPES: usize = 256;
    let mut seen = BTreeSet::new();
    let mut work = vec![(t, result)];
    while let Some((x, result)) = work.pop() {
        if !crate::props::ir_has_fns(tys, x) || !seen.insert((x, result)) {
            continue;
        }
        if seen.len() > TYPES {
            return true;
        }
        match tys.try_get(x) {
            Some(Ty::Fn(f)) => work.push((f.ret, true)),
            Some(Ty::Ref(_)) if result => return true,
            // An argument can be behind a reference of the definition.
            Some(Ty::Adt(..)) if result && crate::props::ir_has_refs(tys, x) => return true,
            _ => work.extend(parts_of(tys, x).into_iter().map(|y| (y, result))),
        }
    }
    false
}

/// The function values at fact place `at` by the role of its root
/// ([`fns_at`], with no heap slot).
fn fns_of_role(cx: &Cx<'_>, st: &State, at: PlaceId) -> BTreeSet<FnVal> {
    let mut out = BTreeSet::new();
    let Some(root) = cx.facts.places.get(at.index()).map(|i| i.root) else {
        out.insert(FnVal::Unknown);
        return out;
    };
    match cx.roots.role(root) {
        Some(Role::Local(_)) => match cx.roots.path_of(cx.facts, at) {
            Some((k, path)) => out.extend(st.value(k, &path).flat().fns),
            None => {
                out.insert(FnVal::Unknown);
            }
        },
        // A place behind a parameter whose type cannot hold a function
        // value gives none (`world: &World` with no function field). In a
        // closure body, parameter 0 is the environment.
        Some(Role::Param(b, i) | Role::Held(b, i)) => {
            let closure = cx.p.closure_of(b).is_some();
            let ty =
                cx.p.bodies
                    .get(b.index())
                    .and_then(|body| body.params.get(i as usize))
                    .and_then(|&l| cx.p.bodies.get(b.index())?.local(l))
                    .map(|d| d.ty);
            let may_hold =
                ty.is_none_or(|t| crate::props::ir_has_fns(cx.tys, t) || cx.tys.mentions_param(t));
            if may_hold && !(closure && i == 0) {
                let i = if closure { i - 1 } else { i };
                out.insert(FnVal::Param(i));
                // The place can be one that a run of the value gives a
                // reference to (`m()[0]` with `m: fn() -> &Vec<fn()>`).
                if ty.is_some_and(|t| runs_give_refs_to_fns(cx.tys, t, false)) {
                    out.insert(FnVal::ParamResult(i));
                }
            }
        }
        // The references that a value of a type parameter can hold say
        // nothing about a function value in it. The caller knows the type,
        // and it finds the functions of the value (`env_value`).
        Some(Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k))
            if cx.roots.is_generic_held(b, k) => {}
        Some(Role::Capture(b, k) | Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k)) => {
            out.insert(FnVal::Capture(k));
            let ty = cx.p.closure_of(b).and_then(|(_, d)| {
                // The type of the whole local holds the type of a part.
                capture_local_ty(cx.p, d.maker, d.captures.get(k as usize)?)
            });
            if ty.is_some_and(|t| runs_give_refs_to_fns(cx.tys, t, false)) {
                out.insert(FnVal::CaptureResult(k));
            }
        }
        // A place of a result of a value of the interface: a result again.
        Some(Role::Gret(i, capture)) => {
            out.insert(if capture {
                FnVal::CaptureResult(i)
            } else {
                FnVal::ParamResult(i)
            });
        }
        Some(Role::Cell(k)) => out.extend(st.value(k, &[]).flat().fns),
        // A place of the `rc` objects of a definition that no instance of
        // which can hold a function value gives none (`Rc<E>` with no
        // function field; issue #56: a closure that captures `&rc.hp` does
        // not run code of a caller).
        Some(Role::Group)
            if cx
                .roots
                .group_adt(root)
                .and_then(|a| cx.tys.adts().get(a.index()))
                .is_some_and(|d| {
                    let fns = d.row(weft_ir::ty::TyProp::Fns);
                    !fns.always && fns.params.is_empty()
                }) => {}
        _ => {
            out.insert(FnVal::Unknown);
        }
    }
    out
}

/// The inner types `T` of the `Rc<T>` handles that a value of type `t` can
/// hold or reach: through its parts, its references and the type arguments
/// of its containers (stage F13). A function value in an `rc` object that a
/// callee reads is a value that a handle of an argument reaches.
pub(crate) fn rc_inners(tys: &mut TyTable, t: TyId) -> Vec<TyId> {
    use weft_ir::ty::AdtKind;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut work = vec![t];
    while let Some(x) = work.pop() {
        if !seen.insert(x) || seen.len() > 256 {
            continue;
        }
        if let Some((weft_ir::ty::Lang::Rc, args)) = tys.lang(x) {
            out.extend(args.first().copied());
        }
        match tys.try_get(x).cloned() {
            Some(Ty::Tuple(ts)) => work.extend(ts),
            Some(Ty::Array(y, _) | Ty::Slice(y) | Ty::Ref(y)) => work.push(y),
            Some(Ty::Adt(a, args)) => {
                let kind = tys.adts().get(a.index()).map(|d| d.kind.clone());
                match kind {
                    Some(AdtKind::Struct(fs)) => {
                        for f in fs {
                            work.push(crate::irbuild::subst(tys, f.ty, &args));
                        }
                    }
                    Some(AdtKind::Enum(vs)) => {
                        for v in vs {
                            for f in v.fields {
                                work.push(crate::irbuild::subst(tys, f, &args));
                            }
                        }
                    }
                    Some(AdtKind::Extern { .. }) | None => work.extend(args),
                }
            }
            _ => {}
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The function values, and the places of their environments, that the
/// body stored in the `rc` objects that a value of type `t` can reach
/// ([`rc_inners`], the heap slots of the group roots, stage F13).
fn rc_stored(cx: &mut Cx<'_>, st: &State, t: TyId) -> (BTreeSet<FnVal>, BTreeSet<PlaceId>) {
    let mut fns = BTreeSet::new();
    let mut refs = BTreeSet::new();
    if st.behind_fns().is_empty() {
        return (fns, refs);
    }
    for inner in rc_inners(cx.tys, t) {
        let g = cx.roots.group(cx.tys, cx.facts, inner);
        let slot = stored_fns_at(cx.facts, st, g);
        if !slot.is_empty() {
            refs.extend(stored_at(cx.facts, st, g));
        }
        fns.extend(slot);
    }
    (fns, refs)
}

/// The function values that the value of operand `op` can be at one time
/// ([`reach_fns`]), with no value that only another one of them owns
/// ([`AbsVal::own_fns`]).
///
/// A run of the value runs one of them. The flag says if the operand can hold more than one of them at the same time
/// ([`AbsVal::many`]).
///
/// # Errors
///
/// The errors of α.
pub fn own_fns(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<(BTreeSet<FnVal>, bool), AlphaError> {
    let v = operand(cx, body, st, op)?.flat();
    // Only the references of a type with references lead to a value that the
    // operand can be. The references of a function value are its environment:
    // `|| run(&fs)` is not a closure of `fs`.
    let mut levels = 2;
    let mut rc = BTreeSet::new();
    if let Operand::Copy(q) | Operand::Move(q) = op {
        let t = place_ty(cx, body, q)?;
        let holds = |cx: &Cx<'_>, t| ir_props(cx.tys, t).holds_refs || cx.tys.mentions_param(t);
        if let Some(&Ty::Ref(x)) = cx.tys.try_get(t) {
            if !holds(cx, x) {
                levels = 1;
                rc = rc_stored(cx, st, t).0;
            }
        }
        if !holds(cx, t) {
            let mut out: BTreeSet<FnVal> = v.own_fns().cloned().collect();
            out.extend(rc_stored(cx, st, t).0);
            return Ok((out, v.many));
        }
    }
    let mut out = if levels == 1 {
        let mut out = rc;
        out.extend(v.refs.iter().flat_map(|&r| fns_at(cx, st, r)));
        out
    } else {
        reach_fns(cx, body, st, op)?
    };
    if v.inner.is_empty() && v.refs.is_empty() {
        return Ok((out, v.many));
    }
    // The values on the way: a value that one of them can be is not only in
    // a closure.
    let seen = reach_values(cx, body, st, op, levels)?;
    let own: BTreeSet<FnVal> = seen.iter().flat_map(AbsVal::own_fns).cloned().collect();
    let inner: BTreeSet<&FnVal> = seen
        .iter()
        .flat_map(|v| &v.inner)
        .filter(|f| !own.contains(f))
        .collect();
    out.retain(|f| !inner.contains(f));
    Ok((out, seen.iter().any(|v| v.many)))
}

/// The function values that only a closure of the arguments `args` owns
/// ([`AbsVal::inner`]): a result or a changed place that gets the values of
/// an argument does not get them as values of its own.
fn args_inner(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    args: &[Operand],
) -> Result<BTreeSet<FnVal>, AlphaError> {
    let mut some = false;
    for a in args {
        some |= !operand(cx, body, st, a)?.flat().inner.is_empty();
    }
    let mut all = AbsVal::none();
    if some {
        for a in args {
            for v in reach_values(cx, body, st, a, 2)? {
                all.join(&v);
            }
        }
    }
    Ok(all.inner)
}

/// The value of operand `op`, and the values that its references lead to, as
/// [`reach_fns`] visits them: `levels` levels, and `fn_levels` for more than
/// one.
fn reach_values(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
    levels: usize,
) -> Result<Vec<AbsVal>, AlphaError> {
    let mut seen = vec![operand(cx, body, st, op)?.flat()];
    let mut level: Vec<PlaceId> = seen.iter().flat_map(|v| v.refs.iter().copied()).collect();
    let levels = match op {
        Operand::Copy(q) | Operand::Move(q) if levels > 1 => {
            let t = place_ty(cx, body, q)?;
            fn_levels(cx.tys, t)
        }
        _ => levels,
    };
    for _ in 0..levels {
        let mut next = Vec::new();
        for &r in &level {
            if let Some(v) = local_at(cx, st, r) {
                seen.push(v);
            } else if many_at(cx, st, r) {
                seen.push(AbsVal::several());
            }
            if let Ok(h) = held_at(cx.p, st, cx.facts, cx.roots, r, None) {
                next.extend(h);
            }
        }
        next.sort();
        next.dedup();
        level = next;
    }
    Ok(seen)
}

/// True if the value at fact place `at` can hold more than one function
/// value at the same time ([`AbsVal::many`]).
fn many_at(cx: &Cx<'_>, st: &State, at: PlaceId) -> bool {
    local_at(cx, st, at).map_or_else(
        || {
            st.behind_many()
                .iter()
                .any(|&q| slot_overlaps(cx.facts, q, at))
        },
        |v| v.many,
    )
}

/// The value at fact place `at`, if a local or the cell of a local has it.
fn local_at(cx: &Cx<'_>, st: &State, at: PlaceId) -> Option<AbsVal> {
    let root = cx.facts.places.get(at.index())?.root;
    match cx.roots.role(root)? {
        Role::Local(_) => {
            let (k, path) = cx.roots.path_of(cx.facts, at)?;
            Some(st.value(k, &path).flat())
        }
        Role::Cell(k) => Some(st.value(k, &[]).flat()),
        _ => None,
    }
}

/// The most levels of `fn_levels`.
pub const FN_LEVELS: usize = 8;

/// The number of references on the way from a value of type `t` to a function
/// value in it, at most: 3 for `&(&Vec<&fn()>, u64)`. It is at least 2, and not
/// more than [`FN_LEVELS`] (a type can have itself as a part).
///
/// The walk of [`reach_fns`] stops there: a function value that is behind a
/// reference in the environment of a closure is no value that the callee runs.
/// With two levels for each type, `g(&(&(&(|| w.clear(), 1), 1), 1))` had no run
/// of the closure (hole hunt round 35).
fn fn_levels(tys: &mut TyTable, t: TyId) -> usize {
    fn_depth(tys, t).max(2)
}

/// The number of references on the way from a value of type `t` to a function
/// value in it, at most ([`fn_levels`]): 0 if it has none behind a reference.
fn fn_depth(tys: &mut TyTable, t: TyId) -> usize {
    let mut out = 0;
    let mut level = BTreeSet::from([t]);
    for n in 0..=FN_LEVELS {
        let mut inline = BTreeSet::new();
        for &x in &level {
            super::apply::parts(tys, x, &mut inline);
        }
        level.clear();
        for x in inline {
            match tys.try_get(x) {
                Some(Ty::Fn(_) | Ty::Param(_)) => out = out.max(n),
                Some(Ty::Ref(y)) => {
                    level.insert(*y);
                }
                _ => {}
            }
        }
        if level.is_empty() {
            break;
        }
    }
    out
}

/// The function values that a callee can run through the value of operand
/// `op` of body `body` in state `st`: the values that it is, and the values
/// behind its references (`fn_levels`).
///
/// # Errors
///
/// The errors of α.
pub fn reach_fns(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<BTreeSet<FnVal>, AlphaError> {
    let ty = match op {
        Operand::Copy(q) | Operand::Move(q) => Some(place_ty(cx, body, q)?),
        Operand::Const(_) => None,
    };
    let v = operand(cx, body, st, op)?.flat();
    let mut out = v.fns;
    // A value of a type parameter can be a function value, or hold one
    // (V075, plan stage F20): a caller gives the type.
    let Some(t) = ty.filter(|&t| crate::props::ir_has_fns(cx.tys, t) || cx.tys.mentions_param(t))
    else {
        return Ok(out);
    };
    // The values that the body stored in an `rc` object that a handle of the
    // value reaches (stage F13).
    out.extend(rc_stored(cx, st, t).0);
    let mut level: Vec<PlaceId> = v.refs.into_iter().collect();
    for _ in 0..fn_levels(cx.tys, t) {
        let mut next = Vec::new();
        for &r in &level {
            out.extend(fns_at(cx, st, r));
            if let Ok(h) = held_at(cx.p, st, cx.facts, cx.roots, r, None) {
                next.extend(h);
            }
        }
        next.sort();
        next.dedup();
        level = next;
    }
    Ok(out)
}

/// The places that a run node gives to code of a caller with the arguments
/// `args`: the places that the references of each argument point into (the
/// places of a reference argument). The run gets what the references there
/// point into too (`super::apply::opaque_sigma`).
///
/// # Errors
///
/// The errors of α.
fn given_places(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    args: &[Operand],
) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    for a in args {
        let v = operand(cx, body, st, a)?.flat();
        out.extend(v.refs.iter().copied());
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// Gives the callee frame root `frame` of a run node with σ `sigma` the
/// places that the references in the frame point into (part `frame_held` of
/// `summary`, issue #171): a value that gets a place of the frame reaches
/// them (`held_at`).
///
/// # Errors
///
/// The errors of α.
fn frame_held(
    cx: &mut Cx<'_>,
    frame: PlaceId,
    summary: &super::summary::Summary,
    sigma: &super::apply::Sigma,
) -> Result<(), AlphaError> {
    let mut held = Vec::new();
    for ip in &summary.frame_held {
        held.extend(super::apply::iplaces(cx, sigma, ip)?);
    }
    cx.roots.add_frame_held(frame, held);
    Ok(())
}

/// A value that a node applies, with the places of the run (`None` for a value
/// of the callee), the lane of the run (`Apps::lane`), and the places that the
/// value holds from an earlier run (`Run0::holds`).
type Mode = (FnVal, Option<Vec<PlaceId>>, Option<usize>, HoldsKey);

/// The parts of [`super::apply::Holds`].
pub(super) type HoldsKey = (Vec<PlaceId>, Vec<PlaceId>);

/// [`Mode`] of a value that a run gives places.
type GivenKey = (FnVal, Vec<PlaceId>, Option<usize>, HoldsKey);

/// The applications of one run node: the summaries in order, and the value
/// that each one is for. A value applies one time as a value of the callee
/// (with the arguments of the call) and one time for each set of places
/// that a run gives it: a value can be both, and two runs can give it other
/// places (follow-up F13.2: a closure that a callee made holds the values
/// that it runs in its own value).
#[derive(Default)]
struct Apps {
    /// The summaries.
    out: Vec<Applied>,
    /// `CallOut::caps_only`.
    caps_only: Vec<Applied>,
    /// The last summary of each value that the node applies.
    seen: std::collections::HashMap<FnVal, usize>,
    /// Each value that the node applies, with `None` for a value of the
    /// callee (`Given::Args`) and the places of a run (`Given::Opaque`), and
    /// the lane of the run ([`Self::lane`]).
    ///
    /// The index of its app, for [`Self::again`].
    modes: BTreeMap<Mode, usize>,
    /// What each made closure holds from the runs that gave it, for all runs
    /// of the node ([`Self::holds_of`]).
    holds: BTreeMap<FnVal, [BTreeSet<PlaceId>; 2]>,
    /// The references of the operands that have each made closure
    /// ([`Self::also_holds`]).
    operands: BTreeMap<FnVal, BTreeSet<PlaceId>>,
    /// The other ways to the apps of `out`: a value that the node applied
    /// before with the same places runs again from another frame
    /// (hole hunt round 26). [`Self::settle`] joins them into the apps.
    ways: Vec<Way>,
    /// The lane of the run that [`apply_runs`] applies now: the index of the
    /// entry of the part `runs` of the callee, if the callee runs that value
    /// as a task or while a task runs, else none. A value that two lanes
    /// reach (`fn bg(f, g) { scope { s => s.spawn(f); g() } }`,
    /// `bg(|| h(), || h())`) applies one time for each lane: its two runs can
    /// be at the same time (W0405).
    lane: Option<usize>,
    /// The app of each value that a run gives places (`Given::Opaque`), by
    /// the value and the places (stage ALIASRUN, `Run::by_arg`).
    at_places: std::collections::HashMap<GivenKey, usize>,
    /// Each value that the node asks to apply, in order, also a value that
    /// it applied before (a value applies one time, so `seen` does not show
    /// a second run of it). [`apply_runs`] finds a value that two runs reach
    /// with it (class H-ORD of the final check of group C: `both(h, || h())`).
    reached: Vec<FnVal>,
    /// The values that the node applied only because another value of a run
    /// owns them or can hold them (`own_fns`, `made_held`), and the values
    /// inside them: the first run of
    /// one of them is no second run ([`Apps::give_again`]).
    owned: BTreeSet<FnVal>,
    /// The node applies a value deeper than [`SHALLOW_DEPTH`] (plan stage
    /// R0z Z10): it can ask for at most [`DEEP_ASKS`] values.
    deep: bool,
    /// For each depth `d`, the values that the node asks to apply at depth
    /// `d` while [`apply_runs`] applies a value at depth `d - 1`: the values
    /// that the value runs (plan stage R0z Z10).
    kids: Vec<Option<BTreeSet<FnVal>>>,
    /// The values that the application of each value asks to apply at the
    /// next depth (the values that it runs), from each fresh application in
    /// [`apply_runs`]: a later application of the value adds only the value
    /// to `reached` (gap G5 of stage C1.5). The values of the deeper levels
    /// are the values of these values (plan stage R0z Z10: one level each,
    /// so a chain costs one entry for each level).
    inner: std::collections::HashMap<FnVal, BTreeSet<FnVal>>,
    /// The memo of the walk through `inner` (plan stage R0z Z10): for each
    /// value, the result of the walk from it ([`Reach`]).
    memo: std::collections::HashMap<FnVal, Reach>,
    /// Each value that a walk of `memo` went through. A change of `inner`
    /// or `seen` for one of them clears `memo`.
    memo_seen: std::collections::HashSet<FnVal>,
    /// The run node can give nested slots (plan stage R0z Z9c-C, part 2):
    /// only a call of a function item ([`call_out`]).
    nest_ok: bool,
    /// The entry of the part `runs` of the callee whose value the node
    /// applies now (depth 1), for a nested slot ([`Nest`]).
    nest: Option<Nest>,
    /// The nested slots that the runs of depth 1 ask for ([`nested_how`]).
    nested: Vec<(SlotKey, TaskOf)>,
    /// The self form of the node (plan stage R0z C10,
    /// [`super::reentry::self_code`]), while the node applies the closure
    /// that the code of the parameter gets.
    self_code: Option<super::reentry::SelfCode>,
    /// The next application is a run of a part `runs` of a summary
    /// ([`apply_runs`], stage HELD-NESTED): its places are the places of
    /// the arguments of that run, so code of a caller gets the places that
    /// the references there point into too (`Held`). [`apply_value_at`]
    /// takes it.
    run_args: bool,
}

/// The frames of one more way from the run node to an app
/// ([`Apps::ways`]).
#[derive(Clone, Debug)]
struct Way {
    /// The index of the app.
    app: usize,
    /// As [`Applied::handled`].
    handled: BTreeSet<String>,
    /// As [`Applied::sealed`].
    sealed: bool,
}

/// A part of [`Apps::reached`]: the first index and the index after the last.
type Part = (usize, usize);

/// The result of the walk from a value through [`Apps::inner`] (plan stage
/// R0z Z10): the keys of the interface of the body that the walk reaches,
/// and if a value of the walk that is no value of the interface can resume
/// more than once.
#[derive(Clone, Debug, Default)]
struct Reach {
    /// The keys of the interface ([`RunKey`](super::summary::RunKey)).
    keys: BTreeSet<super::summary::RunKey>,
    /// A value of the walk can resume more than once.
    multi: bool,
}

impl Apps {
    /// The indexes of the apps of value `v`.
    fn apps_of(&self, v: &FnVal) -> BTreeSet<usize> {
        let at = self.at_places.iter().filter(|(key, _)| key.0 == *v);
        at.map(|(_, &k)| k)
            .chain(self.seen.get(v).copied())
            .collect()
    }

    /// The places that the closure `g` of an operand with the references
    /// `refs` can hold too: another operand of the node has the same closure
    /// with other references (one run node can give back two closures of one
    /// literal, hole hunt round 61). None if this is the first operand, or if
    /// it has no new reference.
    fn also_holds(&mut self, g: &FnVal, refs: &BTreeSet<PlaceId>) -> Vec<PlaceId> {
        match self.operands.entry(g.clone()) {
            std::collections::btree_map::Entry::Vacant(e) => {
                e.insert(refs.clone());
                Vec::new()
            }
            std::collections::btree_map::Entry::Occupied(mut e) => {
                let have = e.get_mut();
                if refs.is_subset(have) {
                    return Vec::new();
                }
                have.extend(refs);
                have.iter().copied().collect()
            }
        }
    }

    /// Adds `more` to what the closure `g` holds, and gives all of it. One
    /// set for each closure: a new set for each run gives an app for each path
    /// to the closure, and their number grows with a power of the depth.
    fn holds_of(&mut self, facts: &FnFacts, g: &FnVal, more: &HoldsKey) -> HoldsKey {
        let [refs, deep] = self.holds.entry(g.clone()).or_default();
        add_above(facts, refs, &more.0);
        add_above(facts, deep, &more.1);
        (
            refs.iter().copied().collect(),
            deep.iter().copied().collect(),
        )
    }

    /// The apps of a run: the new ones `out`, and the ones of the values
    /// `asked` ([`Self::reached`]) and of each value that they run. A value
    /// that the node applied before has no new app.
    fn runs_of(&self, out: &Range<usize>, asked: &Range<usize>) -> BTreeSet<usize> {
        let mut apps: BTreeSet<usize> = out.clone().collect();
        let mut done = BTreeSet::new();
        let mut work: Vec<&FnVal> = self
            .reached
            .get(asked.clone())
            .unwrap_or_default()
            .iter()
            .collect();
        while let Some(v) = work.pop() {
            if done.insert(v) {
                apps.extend(self.seen.get(v));
                work.extend(self.inner.get(v).into_iter().flatten());
            }
        }
        apps
    }

    /// Adds the places of the function values that the callee gives to a run
    /// (`Run::given`, `Run::given_race`) to the app of value `g`.
    fn add_given(&mut self, g: &FnVal, (writes, reads): (&[PlaceId], &[PlaceId]), race: bool) {
        if let Some(a) = self.seen.get(g).and_then(|&k| self.out.get_mut(k)) {
            a.given_race |= race;
            for (have, more) in [(&mut a.given_writes, writes), (&mut a.given_reads, reads)] {
                have.extend(more.iter().copied());
                have.sort();
                have.dedup();
            }
        }
    }

    /// Adds the places that the callee accesses after a run (`Run::rest`)
    /// to the app of value `g` and to the apps of the values that it runs.
    fn add_rest(
        &mut self,
        g: &FnVal,
        (writes, reads, later): (&[PlaceId], &[PlaceId], &[PlaceId]),
        caught: bool,
    ) {
        if writes.is_empty() && reads.is_empty() && !caught {
            return;
        }
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            if let Some(a) = self.seen.get(&v).and_then(|&k| self.out.get_mut(k)) {
                a.rest_caught |= caught;
                for (have, more) in [
                    (&mut a.rest_writes, writes),
                    (&mut a.rest_reads, reads),
                    (&mut a.later, later),
                ] {
                    have.extend(more.iter().copied());
                    have.sort();
                    have.dedup();
                }
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
        }
    }

    /// Notes one more way to app `k` of value `v`, and to the apps of the
    /// values that it runs. A value that is no function item runs its values
    /// with its own handlers, so the walk stops there.
    fn again(&mut self, v: &FnVal, k: usize) {
        let mut done: BTreeSet<usize> = BTreeSet::from([k]);
        let mut work = vec![(v.clone(), k)];
        while let Some((v, k)) = work.pop() {
            self.ways.push(Way {
                app: k,
                handled: BTreeSet::new(),
                sealed: false,
            });
            if !matches!(v, FnVal::Item(..)) {
                continue;
            }
            for g in self.inner.get(&v).into_iter().flatten() {
                if let Some(&j) = self.seen.get(g) {
                    if done.insert(j) {
                        work.push((g.clone(), j));
                    }
                }
            }
        }
    }

    /// Joins the ways into the apps: an effect of an app is handled on the way
    /// only if it is handled on each way.
    fn settle(&mut self) {
        for w in std::mem::take(&mut self.ways) {
            let Some(a) = self.out.get_mut(w.app) else {
                continue;
            };
            a.sealed |= w.sealed;
            a.handled.retain(|e| w.handled.contains(e));
            if let Some(x) = a.run.as_mut() {
                x.handled.retain(|e| w.handled.contains(e));
            }
        }
    }

    /// Value `g`, which the node applied before, runs again (hole hunt round
    /// 26): `two(|| h(f), || h(f))`. With `up`, the callee gives it to that
    /// code of a caller ([`via_up`]).
    ///
    /// If the node gave the value to code of a caller before (issue #180),
    /// `Run::via` gets the code of the new run, and an entry of code that gets
    /// the value again says so (`Via::again`). Each value that `g` runs runs
    /// again too.
    fn give_again(&mut self, g: &FnVal, up: Option<&[super::summary::Via]>) {
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
            if self.owned.remove(&v) || matches!(v, FnVal::Unknown) {
                continue;
            }
            let app = self.seen.get(&v).and_then(|&k| self.out.get_mut(k));
            let run = app
                .and_then(|a| {
                    a.again = true;
                    a.seq = true;
                    a.seq_loop = true;
                    a.order = false;
                    a.run.as_mut()
                })
                .filter(|x| x.via_only && !x.via.is_empty());
            if let Some(x) = run {
                match up.filter(|_| v == *g) {
                    // Code with no name: the worst way.
                    Some([]) => x.via.clear(),
                    Some(more) => {
                        for m in more {
                            let same = x
                                .via
                                .iter_mut()
                                .find(|h| (h.key(), h.arg) == (m.key(), m.arg));
                            match same {
                                Some(h) => h.again = true,
                                None => x.via.push(m.clone()),
                            }
                        }
                        x.via.sort();
                    }
                    None => {
                        for h in &mut x.via {
                            h.again = true;
                        }
                    }
                }
            }
        }
    }

    /// The tasks `tasks` of a scope of a maker run value `g` too
    /// ([`Applied::add_maker`]): the apps of `g` and of the values that it
    /// runs get them.
    fn add_maker(&mut self, g: &FnVal, tasks: &[u32], how: Option<&MakerHow>) {
        if tasks.is_empty() {
            return;
        }
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            if let Some(a) = self.seen.get(&v).and_then(|&k| self.out.get_mut(k)) {
                a.add_maker(tasks, how);
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
        }
    }

    /// Code keeps references into the places `kept` across each run of value
    /// `g` (`Run::kept`): the apps of `g` and of the values that it runs get
    /// them.
    fn add_kept(&mut self, g: &FnVal, kept: &[PlaceId]) {
        if kept.is_empty() {
            return;
        }
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            if let Some(a) = self.seen.get(&v).and_then(|&k| self.out.get_mut(k)) {
                let have = match a.run.as_mut() {
                    Some(x) => &mut x.kept,
                    None => &mut a.sigma.kept,
                };
                have.extend(kept.iter().copied());
                have.sort();
                have.dedup();
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
        }
    }

    /// The places `lost` can be gone at a run of value `g` (`Run::lost`): the
    /// apps of `g` and of the values that it runs get them.
    fn add_lost(&mut self, g: &FnVal, lost: &[PlaceId]) {
        if lost.is_empty() {
            return;
        }
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            if let Some(a) = self.seen.get(&v).and_then(|&k| self.out.get_mut(k)) {
                let have = match a.run.as_mut() {
                    Some(x) => &mut x.lost,
                    None => &mut a.sigma.lost,
                };
                have.extend(lost.iter().copied());
                have.sort();
                have.dedup();
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
        }
    }

    /// The callee changes the places `over` while it holds a result of value
    /// `g` (`Run::over`).
    ///
    /// The app of `g` gets them: its result holds what the values that it
    /// runs give back. The code of a caller that `g` runs gets them too: the
    /// caller that gives that value knows its result.
    fn add_over(&mut self, g: &FnVal, over: &[PlaceId]) {
        if over.is_empty() {
            return;
        }
        let mut done: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![g.clone()];
        while let Some(v) = work.pop() {
            if !done.insert(v.clone()) {
                continue;
            }
            if let Some(a) = self.seen.get(&v).and_then(|&k| self.out.get_mut(k)) {
                if v == *g || a.run.is_some() {
                    a.over.extend(over.iter().copied());
                    a.over.sort();
                    a.over.dedup();
                }
            }
            work.extend(self.inner.get(&v).into_iter().flatten().cloned());
        }
    }

    /// Clears the memo of the walk if `v` is a value that a walk went
    /// through: its values (`inner`) or its app (`seen`) change now.
    fn touch(&mut self, v: &FnVal) {
        if self.memo_seen.contains(v) {
            self.memo.clear();
            self.memo_seen.clear();
        }
    }

    /// Notes that the app of value `v` is `apps.out[at]` (`seen`). The app
    /// of an item or of a closure has the summary of the value, so a new app
    /// of such a value that has an app keeps the result of each walk through
    /// it. Each other new app can change a walk ([`Apps::touch`]).
    fn note_app(&mut self, v: &FnVal, at: usize) {
        let same = matches!(v, FnVal::Item(..) | FnVal::Closure(_) | FnVal::Made(_, _))
            && self.seen.contains_key(v);
        if !same {
            self.touch(v);
        }
        self.seen.insert(v.clone(), at);
    }

    /// The walk from `v` through `inner` ([`Reach`]): `iface` gives the key
    /// of a value of the interface, and `multi` tells if a value can resume
    /// more than once. A value whose walk is in the memo gives its result
    /// with no new walk, so each level of a chain costs one step (plan stage
    /// R0z Z10). The result is the same as a walk with no memo: a change of
    /// a value of a walk clears the memo ([`Apps::touch`]).
    fn reach(
        &mut self,
        v: &FnVal,
        iface: &dyn Fn(&FnVal) -> Option<super::summary::RunKey>,
        multi: &dyn Fn(&Self, &FnVal) -> bool,
    ) -> Reach {
        if let Some(r) = self.memo.get(v) {
            return r.clone();
        }
        let mut out = Reach::default();
        let mut seen: BTreeSet<FnVal> = BTreeSet::new();
        let mut work: Vec<FnVal> = vec![v.clone()];
        while let Some(x) = work.pop() {
            if !seen.insert(x.clone()) {
                continue;
            }
            if x != *v {
                if let Some(r) = self.memo.get(&x) {
                    out.keys.extend(r.keys.iter().copied());
                    out.multi |= r.multi;
                    continue;
                }
            }
            match iface(&x) {
                Some(k) => {
                    out.keys.insert(k);
                }
                None => out.multi |= multi(self, &x),
            }
            work.extend(self.inner.get(&x).into_iter().flatten().cloned());
        }
        self.memo_seen.extend(seen);
        self.memo.insert(v.clone(), out.clone());
        out
    }
}

/// The entry of the part `runs` of the callee whose value a run node
/// applies at depth 1 (plan stage R0z Z9c-C, part 2): the facts that a
/// nested slot needs from the callee (conditions 2 and 3 of the design).
#[derive(Clone, Debug)]
struct Nest {
    /// The index of the entry of the part `runs` of the callee.
    outer: u32,
    /// The value is a closure of the component.
    closure: Option<weft_ir::ClosureId>,
    /// The callee runs the value as plain code, at most one time on each
    /// path, and no value of the callee is code of a caller.
    plain_once: bool,
    /// The places that the tasks of the callee change while it runs the
    /// value (`Run::during`), sorted.
    during_writes: Vec<PlaceId>,
    /// The places that the tasks of the callee read while it runs the
    /// value, sorted.
    during_reads: Vec<PlaceId>,
    /// The places of the run of the value (`Run::args` of the callee), sorted:
    /// the places of a value that the callee gives to the closure (part 3 of
    /// the design of Z9c, `FnVal::Unknown`: the worst way of code of a
    /// caller at the slot).
    args: Vec<PlaceId>,
}

/// The run node of a `Call` of the function value `callee` of block `block`
/// of body `body`, in state `st` before it (`docs/ir.md` 6.7).
///
/// The value can be function items, closures of the component, closures
/// that a callee made, and function values of the interface or that the
/// analysis does not know (code of a caller, map N2). Each one applies its
/// summary, and the values that it runs apply theirs (part `runs`).
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a construct of a later stage, and the
/// errors of σ.
#[allow(clippy::too_many_arguments)]
pub fn value_out(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: weft_ir::BlockId,
    st: &State,
    callee: &Operand,
    args: &[Operand],
    dest: &Place,
) -> Result<ValueOut, AlphaError> {
    let ret_ty = place_ty(cx, body, dest)?;
    let mut out = value_out_ty(cx, (body, block), st, callee, args, ret_ty)?;
    add_served(cx, (body, block), &mut out.apps);
    Ok(out)
}

/// True if app `a` performs with the handlers of the frames on the way
/// from the run node (plan stage R0z O97B, part 1): no closure, no unknown
/// value and no task is on the way (`Applied::sealed`).
pub fn lexical_app(a: &Applied) -> bool {
    !a.sealed
        && a.task_run.is_none()
        && a.task_how.is_none()
        && a.nested.is_none()
        && !a.run.as_ref().is_some_and(|x| x.task || x.in_task)
}

/// Adds the effects that a local handler serves at the run node of block
/// `block` of body `body` (`crate::factgen::frames::served_at`) to the run
/// of each value of the interface of `apps` that performs with the
/// handlers of the node (`RunOf::handled`, plan stage R0z O97B, part 1).
fn add_served(cx: &Cx<'_>, (body, block): (BodyId, weft_ir::BlockId), apps: &mut [Applied]) {
    let Some(t) =
        cx.p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| &b.term.kind)
    else {
        return;
    };
    let served = crate::factgen::frames::served_at(cx.p, cx.tys, t);
    if served.is_empty() {
        return;
    }
    for a in apps.iter_mut() {
        if !lexical_app(a) {
            continue;
        }
        // The node runs the clauses of a function item itself, as a call of the
        // item does: the item lends only the places of `code_lends`.
        if a.kind == super::apply::RunKind::Item && !a.summary.performs.is_empty() {
            a.sigma.local_ops = a.summary.performs.iter().all(|pf| {
                matches!(pf.cap, super::summary::CapIface::Row) && served.contains(&pf.effect)
            });
        }
        if let Some(x) = a.run.as_mut() {
            x.handled.extend(served.iter().cloned());
        }
    }
}

/// [`value_out`] with the type `ret_ty` of the result, for a run with no
/// destination: a task (plan stage F18).
///
/// # Errors
///
/// The errors of [`value_out`].
pub fn value_out_ty(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    callee: &Operand,
    args: &[Operand],
    ret_ty: TyId,
) -> Result<ValueOut, AlphaError> {
    let callee_val = operand(cx, body, st, callee)?.flat();
    let mut fns = callee_val.fns.clone();
    // A local that holds no value here (it moved): the call stops with a
    // fault at run time, and the use of the local is W0302 or W0502. No
    // closure runs.
    if let Operand::Copy(q) | Operand::Move(q) = callee {
        if fns.is_empty() && q.proj.is_empty() && !st.may_hold(key(cx.p, body, q.local)?) {
            return Ok(ValueOut {
                apps: Vec::new(),
                ret: Tree::leaf(AbsVal::of_type(ir_props(cx.tys, ret_ty).linear)),
                once: false,
                late: Vec::new(),
            });
        }
    }
    // A value that the analysis does not follow is code of a caller.
    if fns.is_empty() {
        fns.insert(FnVal::Unknown);
    }
    let inst = run_inst(body, block);
    note_back(cx, (body, block), st)?;
    let mut apps = Apps::default();
    let mut ret: Option<Tree> = None;
    // The values that a run of the callee value can run: a value that one of
    // them owns runs in it, not in place of it.
    let own = callee_val.own_fns().count() + usize::from(callee_val.fns.is_empty());
    let mut starts = Vec::new();
    // A value of the interface that only a closure of the component owns:
    // the part `runs` of the closure has each run of it (`FnVal::Capture`),
    // so the call is no other run (hole hunt round 26).
    let closures = callee_val.own_fns().all(|f| matches!(f, FnVal::Closure(_)));
    for fv in &fns {
        if closures && callee_val.inner.contains(fv) && is_iface(fv) {
            continue;
        }
        let start = apps.out.len();
        let asked = apps.reached.len();
        apply_value(
            cx,
            Run0 {
                body,
                block,
                inst,
                st,
                op: None,
                from: None,
                env: &[],
                holds: super::apply::Holds::default(),
            },
            fv,
            (callee, body),
            Given::Args(args),
            Some(ret_ty),
            0,
            &mut apps,
        )?;
        // More than one value can run here: each one runs on some paths
        // only (stage R0zrm P101, a weak update of part `rebinds`).
        if own > 1 {
            if !callee_val.inner.contains(fv) {
                starts.push((start..apps.out.len(), asked..apps.reached.len()));
            }
            for a in apps.out.iter_mut().skip(start) {
                a.alt = true;
                // The body runs a value of the interface on some paths only.
                if let Some(x) = a.run.as_mut() {
                    x.maybe = true;
                }
            }
        }
        if let Some(r) = apps.out.get(start).and_then(|a| a.ret.clone()) {
            ret = Some(match ret {
                Some(t) => Tree::leaf(t.flat().joined(&r.flat())),
                None => r,
            });
        }
    }
    once_of_each(&mut apps, &starts);
    // A linear value that the analysis does not follow (a closure out of a
    // field of a linear value): a run of it consumes it (plan stage F19,
    // corpus 120).
    let unknown = fns
        .iter()
        .any(|fv| !matches!(fv, FnVal::Closure(_) | FnVal::Made(_, _) | FnVal::Item(..)));
    let once = fns.iter().any(|fv| once_value(cx.p, fv)) || (callee_val.linear && unknown);
    let mut ret = ret.unwrap_or_else(|| Tree::leaf(AbsVal::plain()));
    // The value can give back a function value that a clause of a local
    // handler gives it (stage R0h, D3 form F).
    if let Some((f, q)) = cx.hx.given_back.get(&(body, block)).cloned() {
        ret = with_fns(cx, ret, ret_ty, (f, q.into_iter().collect()));
    }
    let mut ret = back_ret(cx, inst, ret, ret_ty);
    ret.top.add_refs(super::clause::captured_call_back(
        cx, body, st, &apps.out, ret_ty,
    )?);
    apps.settle();
    let late = capture_slots(cx, (body, block), st, &fns, &apps.out)?;
    Ok(ValueOut {
        apps: apps.out,
        ret,
        once,
        late,
    })
}

/// [`value_out_ty`] of the value `task` that a spawn or a branch of a `fork`
/// runs (issue #78).
///
/// The closure of the task can give a captured variable a new value and then
/// run another closure that captures the variable: `s.spawn(|| { f = || n +=
/// 1; run() })` with `let run = || f()`. The state `st` has only the value
/// before the task. So the values that the task runs come from the state with
/// the new values too. (A call needs no such state: the nodes of the closure
/// body have the changes of each run.)
///
/// # Errors
///
/// The errors of [`value_out`].
pub fn task_out(
    cx: &mut Cx<'_>,
    at: (BodyId, weft_ir::BlockId),
    st: &State,
    task: &Operand,
    ret_ty: TyId,
) -> Result<ValueOut, AlphaError> {
    let mut out = value_out_ty(cx, at, st, task, &[], ret_ty)?;
    let mut have = st.clone();
    // Each turn adds the values of one more closure: a chain of closures that
    // give each other new values is short.
    for _ in 0..TASK_TURNS {
        let changes = |a: &Applied| !a.rebinds.is_empty() || !a.put_fns.is_empty();
        if out.apps.len() < 2 || !out.apps.iter().any(changes) {
            break;
        }
        let late: Vec<Applied> = out
            .apps
            .iter()
            .cloned()
            .map(|a| Applied { late: true, ..a })
            .collect();
        let mut next = have.clone();
        apply_apps(cx, &mut next, &late, true);
        if next == have {
            break;
        }
        out = value_out_ty(cx, at, &next, task, &[], ret_ty)?;
        have = next;
    }
    Ok(out)
}

/// How many times [`task_out`] takes the new values of captured variables.
const TASK_TURNS: usize = 4;

/// True if a clause of a local handler can run at a call node of the body of
/// closure `c`, or of a body inside it (a handled body, a scope body, a
/// clause, a closure body): R-VCLAUSE of [`capture_slots`].
fn inner_call_clauses(cx: &Cx<'_>, c: weft_ir::ClosureId) -> bool {
    let Some(root) = cx.p.closures.get(c.index()).map(|d| d.body) else {
        return true;
    };
    let inside = |b: BodyId| {
        let mut at = Some(b);
        for _ in 0..64 {
            match at {
                Some(x) if x == root => return true,
                Some(x) => at = cx.p.bodies.get(x.index()).and_then(|bd| bd.parent),
                None => return false,
            }
        }
        true
    };
    cx.p.bodies.iter().enumerate().any(|(i, bd)| {
        let b = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        inside(b)
            && bd.blocks.iter().any(|blk| {
                matches!(blk.term.kind, weft_ir::TermKind::Call { .. })
                    && !crate::factgen::frames::clause_handlers(
                        cx.p,
                        cx.tys,
                        cx.sums,
                        b,
                        &blk.term.kind,
                    )
                    .is_empty()
            })
    })
}

/// True if a value of type `t` holds no reference, by a whitelist (R-VREF
/// of `capture_slots`, plan stage R0z Z9c-B, review round 3). A type is
/// ref-free only if it is one of these:
///
/// - `()`, `bool`, an integer, or the type of an expression that does not
///   return;
/// - a tuple or a fixed array of ref-free types;
/// - a function type whose parameters and result are ref-free;
/// - a struct or an enum whose fields are ref-free (with its type arguments
///   for its type parameters), with no place field;
/// - `Vec`, `Box`, `String` or `Duration` with ref-free type arguments.
///
/// Each other type is not ref-free: a reference, a slice, an iterator, an
/// `rc` handle (`Rc`, `Weak`), a raw pointer, a task handle, a scope, a
/// capability, a continuation, a type parameter, an extern type of another
/// kind, a type that the table does not know, and a type deeper than 16
/// steps. A struct or an enum that contains itself counts as ref-free on
/// the inner step (a reference must be at a finite depth).
pub fn ref_free(tys: &TyTable, t: TyId) -> bool {
    let mut open = BTreeSet::new();
    ref_free_in(tys, t, &[], &mut open, 0)
}

/// [`ref_free`] of `t`, whose type parameters are `env` (the type arguments
/// of the struct or enum around it; empty at the top: a type parameter there
/// is not ref-free). `open` has the structs and enums whose fields the check
/// visits now.
fn ref_free_in(
    tys: &TyTable,
    t: TyId,
    env: &[TyId],
    open: &mut BTreeSet<(weft_ir::AdtId, Vec<TyId>)>,
    depth: u32,
) -> bool {
    use weft_ir::ty::Lang;
    use weft_ir::Ty;
    if depth > 16 {
        return false;
    }
    let go = |x: TyId, open: &mut BTreeSet<(weft_ir::AdtId, Vec<TyId>)>| {
        ref_free_in(tys, x, env, open, depth + 1)
    };
    match tys.try_get(t) {
        Some(Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_)) => true,
        Some(Ty::Tuple(ts)) => ts.clone().into_iter().all(|x| go(x, open)),
        Some(Ty::Array(x, _)) => {
            let x = *x;
            go(x, open)
        }
        Some(Ty::Fn(f)) => f.params.iter().copied().chain([f.ret]).all(|x| go(x, open)),
        Some(Ty::Param(i)) => {
            let Some(&a) = env.get(*i as usize) else {
                return false;
            };
            ref_free_in(tys, a, &[], open, depth + 1)
        }
        Some(Ty::Adt(a, args)) => {
            let (a, args) = (*a, args.clone());
            // The type arguments in the terms of the type around it.
            let mut outer = Vec::new();
            for &x in &args {
                if !go(x, open) {
                    return false;
                }
                outer.push(x);
            }
            let Some(d) = tys.adts().get(a.index()) else {
                return false;
            };
            match d.lang {
                Some(Lang::Vec | Lang::Box | Lang::String | Lang::Duration) => return true,
                Some(_) => return false,
                None => {}
            }
            // The fields see the type arguments: resolve them here.
            let resolved: Vec<TyId> = outer
                .iter()
                .map(|&x| match tys.try_get(x) {
                    Some(Ty::Param(i)) => env.get(*i as usize).copied().unwrap_or(x),
                    _ => x,
                })
                .collect();
            let key = (a, resolved.clone());
            if open.contains(&key) {
                return true;
            }
            let fields: Vec<TyId> = match &d.kind {
                weft_ir::ty::AdtKind::Struct(fs) => {
                    if fs.iter().any(|f| f.place) {
                        return false;
                    }
                    fs.iter().map(|f| f.ty).collect()
                }
                weft_ir::ty::AdtKind::Enum(vs) => {
                    vs.iter().flat_map(|v| v.fields.iter().copied()).collect()
                }
                weft_ir::ty::AdtKind::Extern { .. } => return false,
            };
            open.insert(key.clone());
            let ok = fields
                .into_iter()
                .all(|x| ref_free_in(tys, x, &resolved, open, depth + 1));
            open.remove(&key);
            ok
        }
        _ => false,
    }
}

/// The capture slots of a run node of a function value (plan stage R0z
/// Z9c-B, part 1): the captures of the closure of the callee `fns` that
/// the closure runs as a task (`Applied::callee_capture` of an app with
/// `Applied::task_run`). Each one gets a late slot at the node (four task
/// nodes after the last run of the analysis, [`SlotKey`]), so the task
/// runs inside the call and the code of the caller after the call is not
/// in its window.
///
/// The result is empty (the node keeps the rule of main: the old
/// pipeline checks the program, `VALUE_TASKS`) for each of these:
///
/// - R-VMULTI: more than one value of the callee runs a capture as a task,
///   or such a value is a closure that a callee made (`FnVal::Made`: its
///   body is not in the component).
/// - R-VARG: the node runs a value of an argument (`Applied::callee_param`),
///   or an argument can hold a function value (the call has argument slot
///   nodes, `factgen::frames::value_task_args`). An argument slot and a
///   capture slot of one call are two kinds of `with`, and the summary of
///   the closure has one kind only. With no argument slot nodes and no wait
///   handler (R-VCLAUSE), the late slot comes directly after `Main`.
/// - R-VCLAUSE: a clause of a local handler can run at the node, or at a
///   call node of the body of the closure or of a body inside it
///   ([`inner_call_clauses`]). The clause can run a value of the interface
///   while the task runs, and the window rule of `tasks::clause_with` does
///   not see a clause run at a call node (review rounds 2 and 3 of plan
///   stage R0z Z9c-A; probes `z9cdrev/p/w02_cap_param_local_clause_bad`
///   and, review round 1 of Z9c-B, B2, `r03_inner_handler_helper_bad`).
/// - R-VIFACE (review round 3 of Z9c-B): an app of the node is a value of the
///   interface of the body (`Applied::run`), or a run of a capture reaches
///   one (`Applied::cap_reach`). Only known values get a capture slot. A
///   slot of a value of the interface needs the alias rule (W0312) for the
///   writes of a slot task while a reference into the place is live, an old
///   gap (#78): rounds 1 to 3 found lost faults for a reference parameter, a
///   value of a type parameter, a getter, and an `rc` handle (`r35`, `q19`,
///   `t01`, `t25`). Capture slots of values of the interface are left for a
///   later stage.
/// - R-VSTORE (review round 4 of Z9c-B, B7): a run of the node (the closure,
///   a closure in it, a known capture that it runs) stores a reference or a
///   function value into a place of the caller (`Applied::stores`,
///   `Applied::put_fns`), or gives a capture a whole new value whose type can
///   hold a reference (not [`ref_free`], or with a function type in it: a
///   function value holds references in its captures). The facts apply
///   these at `Ret`, after the late slot nodes, so a reference that the
///   closure stores before its task starts was not live at the task nodes
///   (`w06_assign_captured_ref_bad`: a lost W0301). The root is issue #104:
///   the task nodes of a call must see the stores of the callee that come
///   before the task starts.
/// - R-VREF: an argument of the call does not have a ref-free type
///   ([`ref_free`], a whitelist): a reference that the closure gets can be
///   live in the window of the task (review round 2, B3: `q18`).
/// - R-VMOVE: the capture is a `ByMove` capture. The closure owns the
///   value, so the place of the maker does not hold it after the move, and
///   the task slot would not find the captures of the value (`captures`,
///   `kept`, `mut_through` of the task).
/// - R-VONCE: the closure can run the value more than once (`twice`, or
///   `many` or `seq` with no `foreign`), and a value of the capture is a
///   value that the analysis does not know: a `once` value there does not
///   move in the facts.
///
/// # Errors
///
/// The errors of α.
fn capture_slots(
    cx: &mut Cx<'_>,
    at: (BodyId, weft_ir::BlockId),
    st: &State,
    fns: &BTreeSet<FnVal>,
    apps: &[Applied],
) -> Result<Vec<SlotKey>, AlphaError> {
    if !apps
        .iter()
        .any(|a| a.task_run.is_some() && a.callee_capture.is_some())
    {
        return Ok(Vec::new());
    }
    capture_slot_keys(cx, at, st, fns, apps)
}

/// [`capture_slots`] for a node with an app of a capture task (out of line:
/// most run nodes have none).
#[cold]
#[inline(never)]
fn capture_slot_keys(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    fns: &BTreeSet<FnVal>,
    apps: &[Applied],
) -> Result<Vec<SlotKey>, AlphaError> {
    let none = Vec::new();
    let caps: Vec<&Applied> = apps
        .iter()
        .filter(|a| a.task_run.is_some() && a.callee_capture.is_some())
        .collect();
    // R-VMULTI.
    let task_caps = |c: weft_ir::ClosureId| {
        cx.sums
            .closure(c)
            .is_ok_and(|s| s.runs.iter().any(|r| r.task && r.capture))
    };
    let mut owners = Vec::new();
    for f in fns {
        match f {
            FnVal::Closure(c) if task_caps(*c) => owners.push(*c),
            FnVal::Made(c, _) if task_caps(*c) => return Ok(none),
            _ => {}
        }
    }
    let [closure] = owners.as_slice() else {
        return Ok(none);
    };
    // R-VARG.
    if apps.iter().any(|a| a.callee_param.is_some()) {
        return Ok(none);
    }
    // R-VCLAUSE.
    let term =
        cx.p.bodies
            .get(body.index())
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| &b.term.kind);
    let clauses = term.is_none_or(|t| {
        !crate::factgen::frames::clause_handlers(cx.p, cx.tys, cx.sums, body, t).is_empty()
    });
    if clauses || inner_call_clauses(cx, *closure) {
        return Ok(none);
    }
    // R-VARG: the call has no argument slot nodes, so the late slot comes
    // directly after `Main` (the premise of `weft_verified::window`).
    let arg_slots = term.is_none_or(|t| match t {
        weft_ir::TermKind::Call { args, .. } => {
            !crate::factgen::frames::value_task_args(cx.p, cx.tys, body, args).is_empty()
        }
        _ => true,
    });
    if arg_slots {
        return Ok(none);
    }
    // R-VIFACE: only known values, which reach no value of the interface.
    if apps
        .iter()
        .any(|a| a.run.is_some() || !a.cap_reach.is_empty())
    {
        return Ok(none);
    }
    // R-VSTORE: no run of the node stores a reference or a function value
    // into a place of the caller (#104).
    let holds = |t: TyId| !ref_free(cx.tys, t) || crate::props::ir_has_fns(cx.tys, t);
    let stores = apps.iter().any(|a| {
        !a.stores.is_empty()
            || !a.put_fns.is_empty()
            || a.rebinds.iter().any(|(k, _)| {
                cx.p.bodies
                    .get(k.0.index())
                    .and_then(|b| b.locals.get(k.1.index()))
                    .is_none_or(|d| holds(d.ty))
            })
    });
    if stores {
        return Ok(none);
    }
    // R-VREF: each argument of the call has a ref-free type.
    let ref_args = match term {
        Some(weft_ir::TermKind::Call { args, .. }) => {
            let mut any = false;
            for op in args {
                if let Operand::Copy(q) | Operand::Move(q) = op {
                    let t = place_ty(cx, body, q)?;
                    any |= !ref_free(cx.tys, t);
                }
            }
            any
        }
        _ => true,
    };
    if ref_args {
        return Ok(none);
    }
    let mut keys: BTreeSet<u32> = BTreeSet::new();
    let mut again: BTreeSet<u32> = BTreeSet::new();
    for a in &caps {
        let (Some(k), Some(how)) = (a.callee_capture, a.task_how.as_ref()) else {
            return Ok(none);
        };
        // R-VMAKER, R-VCODE.
        if !a.maker_tasks.is_empty() || a.via_twice || (a.code && how.seq) {
            return Ok(none);
        }
        keys.insert(k);
        // The value runs again at the second start (`twice`), or after
        // itself (`many` of a body that the closure has; the worst way of
        // code of a caller is `many` by its `many` alone, as in
        // `templates::call_tasks`).
        if how.twice || ((how.many || how.seq) && !how.foreign) {
            again.insert(k);
        }
    }
    // R-VMOVE, R-VONCE.
    let Some(decl) = cx.p.closures.get(closure.index()) else {
        return Ok(none);
    };
    let maker = decl.maker;
    for &k in &keys {
        let by_move = decl
            .captures
            .get(k as usize)
            .is_none_or(|cap| cap.mode == weft_ir::CaptureMode::ByMove);
        if by_move {
            return Ok(none);
        }
    }
    for &k in &again {
        let Some(cap) = decl.captures.get(k as usize) else {
            return Ok(none);
        };
        let of = cx.hx.waiting.of_maker(cx.p, maker, st);
        let held = reach_fns(cx, maker, &of, &Operand::Copy(cap.source.clone()))?;
        if held.is_empty() || held.contains(&FnVal::Unknown) {
            return Ok(none);
        }
    }
    Ok(keys
        .into_iter()
        .map(|capture| SlotKey::Capture {
            closure: *closure,
            capture,
        })
        .collect())
}

/// The result `ret` of type `ret_ty` of run node `inst`: if a clause of a
/// local handler can give the callee a reference ([`note_back`]), the result
/// can be that reference (stage R0h, D3 form R). The signature of a function
/// cannot name such a place.
fn back_ret(cx: &Cx<'_>, inst: u32, mut ret: Tree, ret_ty: TyId) -> Tree {
    if ir_props(cx.tys, ret_ty).holds_refs {
        if let Some(back) = cx.hx.back.get(&inst) {
            ret.top.add_refs(back.iter().copied());
        }
    }
    ret
}

/// Notes the places that the clauses of the local handlers of the call of
/// block `block` of body `body` can give back to the callee in a reference
/// result (stage R0h, D3 form R, `clause::back_places`): σ of `Caller` at
/// the run node has them (`Handlers::back`).
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a clause that names a local whose frame
/// the call does not run in, and the errors of α.
fn note_back(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
) -> Result<(), AlphaError> {
    let Some(t) =
        cx.p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| b.term.kind.clone())
    else {
        return Ok(());
    };
    if !matches!(t, TermKind::Call { .. }) || cx.hx.back_busy {
        return Ok(());
    }
    let inst = run_inst(body, block);
    // In a closure, the clauses of the handlers outside it (hole hunt round
    // 40): the maker checks the changes again, but it does not know what a
    // callback of the closure gives back.
    let outer = super::clause::captured_all_back(cx, body, st)?;
    match super::clause::back_places(cx, (body, block), st, &t)? {
        Some(b) if b.places.is_empty() => {
            cx.hx.back.remove(&inst);
            cx.hx.back_sure.insert(inst, outer);
        }
        Some(b) => {
            let mut sure = b.places.clone();
            if !b.gets {
                sure.retain(|q| {
                    cx.facts
                        .places
                        .get(q.index())
                        .is_some_and(|i| b.named.contains(&i.root))
                });
            }
            sure.extend(outer);
            cx.hx.back_sure.insert(inst, sure);
            cx.hx.back.insert(inst, b.places);
        }
        None => return Err(AlphaError::Later(super::clause::GIVES_BACK)),
    }
    Ok(())
}

/// True if code of a caller that runs the function value `fv` can race
/// (`task_unsafe`, stage R0h).
pub fn can_race(cx: &mut Cx<'_>, fv: &FnVal) -> bool {
    task_unsafe(cx, fv)
}

/// True if code of a caller that gets the function value `fv` and keeps it
/// in a place can make the facts miss a run of it (stage R0h).
///
/// `fv` is a closure with a capture whose type holds a reference or a function value
/// (a later run reads through it). The facts of code of a caller have no
/// part for a value that it keeps (R0f, open item 1).
pub fn kept_value_risk(cx: &mut Cx<'_>, fv: &FnVal) -> bool {
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = fv else {
        return false;
    };
    let p = cx.p;
    let Some(decl) = p.closures.get(c.index()) else {
        return true;
    };
    for k in 0..decl.captures.len() {
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        let risk = alpha::capture_ty(p, cx.tys, *c, k)
            .is_none_or(|t| ir_props(cx.tys, t).holds_refs || crate::props::ir_has_fns(cx.tys, t));
        if risk {
            return true;
        }
    }
    false
}

/// True if the callee of call `t` can resume more than once: its summary
/// says so, or it has none.
pub fn callee_multi(cx: &Cx<'_>, t: &TermKind) -> bool {
    match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => cx.sums.get(*f).map_or(true, |s| s.multi),
        _ => true,
    }
}

/// The summaries of the function values `fns` that the clauses of the local
/// handlers of the call of block `block` of body `body` give back to the
/// callee (stage R0h, D3 form F).
///
/// The state `st` is the state before the call. The callee
/// runs them as code of a caller runs a value that it gets: more than once,
/// at `Main` and at `Ret` (`again`), on some paths only, with the places
/// `places` that the call gives. The caller checks that no one of them can
/// race (`clause::call_clauses`).
///
/// # Errors
///
/// The errors of `apply_value`.
pub fn given_back_apps(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    fns: &BTreeSet<FnVal>,
    places: &[PlaceId],
    multi: bool,
) -> Result<Vec<Applied>, AlphaError> {
    let inst = run_inst(body, block);
    let r = Run0 {
        body,
        block,
        inst,
        st,
        op: None,
        from: None,
        env: &[],
        holds: super::apply::Holds::default(),
    };
    let none = Operand::Const(weft_ir::Const::Unit);
    let mut apps = Apps::default();
    for g in fns {
        if matches!(g, FnVal::Unknown) {
            continue;
        }
        let start = apps.out.len();
        apply_value(
            cx,
            r,
            g,
            (&none, body),
            Given::Opaque(places, multi),
            None,
            1,
            &mut apps,
        )?;
        for a in apps.out.iter_mut().skip(start) {
            a.again = true;
            a.seq = true;
            a.seq_loop = true;
            a.kind = super::apply::RunKind::Run;
            if let Some(x) = a.run.as_mut() {
                x.maybe = true;
            }
        }
    }
    apps.settle();
    Ok(apps.out)
}

/// The changes of state `st` after the call `t` of block `block` of body
/// `body` for the function values `fns` that the clauses give back to the
/// callee (stage R0h, D3 form F).
///
/// The summaries `apps` of their runs, and
/// the result of the call can be one of them (`refs` are what their values
/// point into).
///
/// # Errors
///
/// The errors of α.
pub fn apply_given_back(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &mut State,
    apps: &[Applied],
    t: &TermKind,
    (fns, refs): (&BTreeSet<FnVal>, &[PlaceId]),
) -> Result<(), AlphaError> {
    apply_apps(cx, st, apps, true);
    note_multi_apps(cx, (body, block), apps)?;
    if let TermKind::Call { dest, .. } = t {
        let ty = place_ty(cx, body, dest)?;
        let extra = with_fns(
            cx,
            Tree::leaf(AbsVal::none()),
            ty,
            (fns.clone(), refs.iter().copied().collect()),
        );
        if let Some((k, path)) = move_path(cx.p, body, dest)? {
            st.add(k, &path, &extra);
        }
    }
    Ok(())
}

/// The code of the clause of operation `op` of a handler of a caller that a
/// perform of body `body` runs with the arguments `args` in state `st` (stage
/// R0h, reason C2).
///
/// It is the code of a caller that gets the arguments
/// (`apply_value` of [`FnVal::Unknown`] with the types of the operation).
/// It runs each function value of the arguments more than once, as a task in
/// the worst way if the value can race (`task_unsafe`), and its result can
/// be one of them.
///
/// # Errors
///
/// The errors of `apply_value`.
pub fn op_value_out(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    op: &OpTy,
    args: &[Operand],
) -> Result<ValueOut, AlphaError> {
    let inst = run_inst(body, block);
    let mut apps = Apps::default();
    let none = Operand::Const(weft_ir::Const::Unit);
    apply_value(
        cx,
        Run0 {
            body,
            block,
            inst,
            st,
            op: Some(op),
            from: None,
            env: &[],
            holds: super::apply::Holds::default(),
        },
        &FnVal::Unknown,
        (&none, body),
        Given::Args(args),
        Some(op.ret),
        0,
        &mut apps,
    )?;
    apps.settle();
    let ret = apps
        .out
        .first()
        .and_then(|a| a.ret.clone())
        .unwrap_or_else(|| Tree::leaf(AbsVal::plain()));
    Ok(ValueOut {
        apps: apps.out,
        ret,
        once: false,
        late: Vec::new(),
    })
}

/// The types of operation `op` of effect `e` for [`op_value_out`], if an
/// argument of `args` can hold a function value in state `st` of body
/// `body` (stage R0h).
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] for an effect or an operation that the
/// type table does not have, and the errors of α.
pub fn op_fn_args(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    (e, op): (weft_ir::EffectId, weft_ir::OpIdx),
    args: &[Operand],
) -> Result<Option<OpTy>, AlphaError> {
    let mut any = false;
    for a in args {
        let fns = reach_fns(cx, body, st, a)?;
        // A value that the clause can keep and run after a change that the
        // facts would miss stays with the old pipeline ([`kept_value_risk`]);
        // a value that can race is a task in the worst way, which rejects it.
        // A value of the interface (a parameter, its result, a capture) or a
        // value that the analysis does not know is code of a caller of the
        // body: the clause can keep it too, and no summary says what it does
        // when it runs later (stage R0h fix, the review of R0h:
        // `c13_param_fn_vec`).
        for g in &fns {
            let known = matches!(g, FnVal::Closure(_) | FnVal::Made(_, _) | FnVal::Item(..));
            if !known || (!task_unsafe(cx, g) && kept_value_risk(cx, g)) {
                if !weak_row_ops() {
                    return Err(AlphaError::Later(OP_KEPT));
                }
                // The weak form: the summary of the function of the body
                // must apply at no call where a local handler serves the
                // effect (`note_weak_call`).
                let effect = cx
                    .tys
                    .effects()
                    .get(e.index())
                    .map(|d| d.identity.clone())
                    .unwrap_or_default();
                if let Some(k) = weak_owner(cx.p, body) {
                    note_weak(k, &effect);
                }
            }
        }
        any |= !fns.is_empty();
    }
    if !any {
        return Ok(None);
    }
    let decl = cx
        .tys
        .effects()
        .get(e.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no effect {}", e.0)))?;
    let o = decl.ops.get(op.index()).ok_or_else(|| {
        AlphaError::BadPlace(format!("no operation {} of {}", op.0, decl.identity))
    })?;
    Ok(Some(OpTy {
        params: o.params.clone(),
        ret: o.ret,
        multi: o.multi,
        name: format!("the clause of `{}`", o.name),
    }))
}

/// Why a perform of an operation of a handler of a caller with a function
/// value that the clause can keep is not in scope ([`op_fn_args`]).
pub const OP_KEPT: &str = "a function value that an operation gives to a handler (stage F14)";

thread_local! {
    /// The weak form of a perform through the row is on ([`WeakRowOps`]).
    static WEAK_ROW_OPS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// True while a [`WeakRowOps`] is live on this thread.
pub fn weak_row_ops() -> bool {
    WEAK_ROW_OPS.with(std::cell::Cell::get)
}

/// The weak form of a perform through the row is on while a value of this
/// type is live (stage R0k-a).
///
/// A perform with a function value that the clause can keep uses the weak
/// form: the clause is code of a caller that runs the values
/// ([`op_value_out`]), and the program stays in scope. It is sound only for
/// a program in which no
/// call that a local handler serves applies the summary of such a body
/// (`factgen::instantiate::Instantiated::weak_ok`).
#[derive(Debug)]
pub struct WeakRowOps {
    old: bool,
}

impl WeakRowOps {
    /// Turns the weak form on until the value drops.
    pub fn enter() -> Self {
        let old = WEAK_ROW_OPS.with(|c| c.replace(true));
        WEAK_FNS.with(|w| w.borrow_mut().clear());
        Self { old }
    }
}

impl Drop for WeakRowOps {
    fn drop(&mut self) {
        WEAK_ROW_OPS.with(|c| c.set(self.old));
        WEAK_FNS.with(|w| w.borrow_mut().clear());
    }
}

/// A summary that can use the weak form ([`WeakRowOps`]): of a function,
/// or of a closure (stage R0k-a2).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum WeakKey {
    /// The summary of a function item.
    Fn(weft_ir::FnId),
    /// The summary of a closure.
    Closure(weft_ir::ClosureId),
}

thread_local! {
    /// The summaries that use the weak form of a perform, with the
    /// identities of the effects ([`WeakRowOps`]).
    static WEAK_FNS: std::cell::RefCell<BTreeMap<WeakKey, BTreeSet<String>>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// Notes that summary `k` uses the weak form for `effect`.
pub fn note_weak(k: WeakKey, effect: &str) {
    WEAK_FNS.with(|w| {
        w.borrow_mut()
            .entry(k)
            .or_default()
            .insert(effect.to_string());
    });
}

/// The summary that the code of body `b` is part of: the closure of the
/// innermost closure body around `b`, else the function of `b`.
pub fn weak_owner(p: &Program, b: BodyId) -> Option<WeakKey> {
    if let Some((c, _)) = crate::factgen::alpha::unit_closure(p, b).and_then(|cb| p.closure_of(cb))
    {
        return Some(WeakKey::Closure(c));
    }
    fn_of_body(p, b).map(WeakKey::Fn)
}

/// The function whose body is body `b` or a lexical parent of it.
fn fn_of_body(p: &Program, b: BodyId) -> Option<weft_ir::FnId> {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        let body = p.bodies.get(at.index())?;
        match body.kind {
            weft_ir::BodyKind::Fn(f) => return Some(f),
            _ => at = body.parent?,
        }
    }
    None
}

/// The guard of the weak form for the terminators that give a function
/// value to code that is not a call (stage R0k-a2): a task (`spawn`,
/// `fork`), a clause (`perform`, `resume`). A closure or a function item
/// whose summary uses the weak form can run there where a local handler
/// serves the operation, and no call node checks it (`note_weak_call`).
///
/// # Errors
///
/// Returns [`AlphaError::Later`] if such a terminator gives such a value.
fn weak_values_stay(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    t: &TermKind,
) -> Result<(), AlphaError> {
    if !weak_row_ops() || WEAK_FNS.with(|m| m.borrow().is_empty()) {
        return Ok(());
    }
    let ops: Vec<&Operand> = match t {
        TermKind::Spawn { task, .. } => vec![task],
        TermKind::Fork { branches, .. } => branches.iter().collect(),
        TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Resume { arg, .. } => vec![arg],
        _ => return Ok(()),
    };
    for o in ops {
        for g in reach_fns(cx, body, st, o)? {
            let k = match g {
                FnVal::Item(f, _) => WeakKey::Fn(f),
                // A closure whose only runs are copy regions (plan stage
                // R0k-b2, `CopyRegion::sole`): no run applies its summary.
                FnVal::Closure(c) | FnVal::Made(c, _)
                    if cx.p.regions.iter().any(|r| r.sole && r.closure == c) =>
                {
                    continue
                }
                FnVal::Closure(c) | FnVal::Made(c, _) => WeakKey::Closure(c),
                _ => continue,
            };
            if WEAK_FNS.with(|m| m.borrow().get(&k).is_some_and(|x| !x.is_empty())) {
                return Err(AlphaError::Later(OP_KEPT));
            }
        }
    }
    Ok(())
}

/// The guard of the weak form (stage R0k-a; closures from stage R0k-a2).
///
/// It checks the invariant of `factgen::instantiate::Instantiated::weak_ok`
/// at a call in body `body` that runs the summaries `callees` (functions,
/// and closures that the call runs or gives to its callee) with the local
/// handlers of the effects `served`.
///
/// A summary with the weak form does not say what a clause does with a
/// function value that the callee gives to it. So if a local handler serves
/// an effect of the weak form of such a summary, the program keeps the old
/// pipeline. Else the effect passes on to a caller: the summary of the
/// function of `body` gets the weak form for it too.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] if a local handler serves such an effect.
pub fn note_weak_call(
    p: &Program,
    body: BodyId,
    callees: &[WeakKey],
    served: &BTreeSet<String>,
) -> Result<(), AlphaError> {
    if !weak_row_ops() {
        return Ok(());
    }
    let mut pass: BTreeSet<String> = BTreeSet::new();
    for f in callees {
        let w = WEAK_FNS.with(|m| m.borrow().get(f).cloned().unwrap_or_default());
        for e in w {
            if served.contains(&e) {
                return Err(AlphaError::Later(OP_KEPT));
            }
            pass.insert(e);
        }
    }
    if let Some(g) = weak_owner(p, body) {
        for e in &pass {
            note_weak(g, e);
        }
    }
    Ok(())
}

/// True if a call of the function value `fv` moves it: a closure that is
/// `once` (it moves a capture that is not plain data, or it holds a `once`
/// value).
pub fn once_value(p: &Program, fv: &FnVal) -> bool {
    match fv {
        FnVal::Closure(c) | FnVal::Made(c, _) => p.closures.get(c.index()).is_some_and(|d| d.once),
        FnVal::Item(..)
        | FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => false,
    }
}

/// The run node: its body, block, id, and the state before it.
#[derive(Clone, Copy)]
pub(super) struct Run0<'s> {
    /// The body of the node.
    pub(super) body: BodyId,
    /// The block of the node.
    pub(super) block: weft_ir::BlockId,
    /// The id of the node.
    inst: u32,
    /// The state before the node.
    pub(super) st: &'s State,
    /// The operation of a handler of a caller that the node performs, for
    /// the code of the clause ([`op_value_out`], stage R0h).
    pub(super) op: Option<&'s OpTy>,
    /// The run node that keeps the variables of the closure that runs
    /// (`FnVal::Made`), for the closures that it gives back
    /// (`apply::made_site`).
    from: Option<u32>,
    /// The places that the environments of the function values point into,
    /// where the caller of [`gives_back`] knows them: a closure that a callee
    /// made can give back a value behind them ([`made_fns`]).
    env: &'s [PlaceId],
    /// What the value holds from an earlier run, for a run of a result
    /// (`let q = m(s); q()`, hole hunt round 30).
    holds: super::apply::Holds<'s>,
}

/// The parameter types and the result type of an operation of a handler of
/// a caller whose arguments hold function values (stage R0h): the clause is
/// code of a caller that gets the arguments.
#[derive(Clone, Debug)]
pub struct OpTy {
    /// The parameter types of the operation.
    pub params: Vec<TyId>,
    /// The result type of the operation.
    pub ret: TyId,
    /// The operation is `multi`: the clause can resume more than once.
    pub multi: bool,
    /// The name of the operation, for the diagnostics.
    pub name: String,
}

/// The type of each parameter of the function value `callee` of body `body`,
/// as `super::apply::sigma_with` takes them (a value has no type
/// parameters of its own).
pub fn value_params(cx: &mut Cx<'_>, body: BodyId, callee: &Operand) -> Vec<(TyId, TyId)> {
    let (params, _, _) = fn_type(cx, body, callee);
    params.into_iter().map(|t| (t, t)).collect()
}

/// The parameter types, the result type and the row of the function type of
/// operand `callee` of body `body`.
fn fn_type(
    cx: &mut Cx<'_>,
    body: BodyId,
    callee: &Operand,
) -> (Vec<TyId>, Option<TyId>, Option<Vec<weft_ir::EffectId>>) {
    let t = match callee {
        Operand::Copy(q) | Operand::Move(q) => place_ty(cx, body, q).ok(),
        Operand::Const(_) => None,
    };
    match t.and_then(|t| cx.tys.try_get(t)) {
        Some(Ty::Fn(f)) => (f.params.clone(), Some(f.ret), f.row.clone()),
        _ => (Vec::new(), None, None),
    }
}

/// True if type `t` is a reference to a value that holds no reference, no
/// `Rc` handle and no function value.
fn ref_to_plain(tys: &TyTable, t: TyId) -> bool {
    let Some(Ty::Ref(x)) = tys.try_get(t) else {
        return false;
    };
    let props = ir_props(tys, *x);
    !props.holds_refs && !props.nonportable && !props.generic && !crate::props::ir_has_fns(tys, *x)
}

/// σ of a run with `given`: the arguments of the call, or the places that a
/// callee gives to each parameter of the types `params`.
///
/// # Errors
///
/// The errors of σ.
fn given_sigma(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    params: &[(TyId, TyId)],
    given: Given<'_>,
) -> Result<super::apply::Sigma, AlphaError> {
    match given {
        Given::Args(args) => {
            let n = args.len().min(params.len());
            super::apply::sigma_with(
                cx,
                r.body,
                r.st,
                params.get(..n).unwrap_or(&[]),
                args,
                r.inst,
            )
        }
        Given::Opaque(places, _) => {
            Ok(super::apply::opaque_sigma(cx, r.st, params, places, r.inst))
        }
    }
}

/// The function values of the result of a run of summary `sum` with
/// `given` (part `ret`, stage F12): an item and a closure that a callee made
/// as they are, the values of a parameter (of an argument), and the values
/// of a capture (`capture`).
///
/// # Errors
///
/// The errors of α.
fn ret_fns(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    sum: &super::summary::Summary,
    given: Given<'_>,
    capture: &mut CaptureValues<'_>,
) -> Result<(BTreeSet<FnVal>, BTreeSet<PlaceId>), AlphaError> {
    rets_fns(cx, r, &sum.ret.fns, given, capture)
}

/// True if the function values `rets` of a summary, for the arguments
/// `given`, can be more than one value at the same time
/// ([`AbsVal::many`]): the body has more than one there (`many`), or it can
/// have the values of two sources (`[f, g]`), or an argument has more than
/// one (`id(v)`).
fn rets_many(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (rets, many): (&[super::summary::RetFn], bool),
    given: Given<'_>,
) -> Result<bool, AlphaError> {
    if many || rets.len() > 1 {
        return Ok(true);
    }
    let (Given::Args(args), Some(super::summary::RetFn::Param(i))) = (given, rets.first()) else {
        return Ok(false);
    };
    match args.get(*i as usize) {
        Some(a) => Ok(reach_values(cx, r.body, r.st, a, 2)?.iter().any(|v| v.many)),
        None => Ok(false),
    }
}

/// The function values `rets` of a summary in the terms of run node `r`
/// ([`ret_fns`]): the values of the result, or the values that the body
/// puts into a place of the caller (part `put_fns`, stage F13), with the
/// places that their environments point into.
///
/// # Errors
///
/// The errors of α.
fn rets_fns(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    rets: &[super::summary::RetFn],
    given: Given<'_>,
    capture: &mut CaptureValues<'_>,
) -> Result<(BTreeSet<FnVal>, BTreeSet<PlaceId>), AlphaError> {
    use super::summary::RetFn;
    let mut out = BTreeSet::new();
    let mut refs = BTreeSet::new();
    for f in rets {
        match f {
            RetFn::Item(g, t) => {
                out.insert(FnVal::Item(*g, t.clone()));
            }
            RetFn::Made(c) => {
                let site = super::apply::made_site(cx, *c, r.from, r.inst);
                out.insert(FnVal::Made(*c, site));
            }
            RetFn::Param(i) => match given {
                Given::Args(args) => match args.get(*i as usize) {
                    Some(a) => {
                        let reach = reach_fns(cx, r.body, r.st, a)?;
                        for fv in &reach {
                            refs.extend(result_refs(cx, r, fv, (a, r.body), &mut Vec::new())?);
                        }
                        let env: Vec<PlaceId> =
                            reach_refs(cx, r.body, r.st, a)?.into_iter().collect();
                        out.extend(with_results(cx, Run0 { env: &env, ..r }, reach)?);
                        refs.extend(env);
                    }
                    None => {
                        out.insert(FnVal::Unknown);
                    }
                },
                Given::Opaque(..) => {
                    out.insert(FnVal::Unknown);
                }
            },
            // The value of the capture again, and what its runs give back,
            // with the places that their environments point into (hole N1
            // of the second review of the ABC preview: `|| mk()`).
            RetFn::Capture(k) => {
                let (vals, rs) = capture(cx, *k)?;
                let env: Vec<PlaceId> = rs.into_iter().collect();
                out.extend(with_results(cx, Run0 { env: &env, ..r }, vals)?);
                refs.extend(env);
            }
            RetFn::Unknown => {
                out.insert(FnVal::Unknown);
            }
        }
    }
    Ok((out, refs))
}

/// The values that a run node with σ `sigma` puts into places of the caller
/// for the parts `puts` and `put_fns` of summary `sum` (stage F13): the
/// references for each place (they join the part `stores`), and the
/// function values for each place.
///
/// # Errors
///
/// The errors of σ and of α.
fn put_values(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    sum: &super::summary::Summary,
    sigma: &mut super::apply::Sigma,
    given: Given<'_>,
    capture: &mut CaptureValues<'_>,
) -> Result<PutValues, AlphaError> {
    let mut stores = Vec::new();
    let mut fns_out = Vec::new();
    for (into, refs) in &sum.puts {
        // The references flow from the values of the arguments, with the
        // handles on the way (as the part `stores`, `apply::flow_refs`).
        let mut rs = Vec::new();
        for x in refs {
            rs.extend(super::apply::vplaces(cx, sigma, x)?);
        }
        rs.sort();
        rs.dedup();
        if rs.is_empty() {
            continue;
        }
        for q in super::apply::iplaces(cx, sigma, into)? {
            stores.push((q, rs.clone()));
        }
    }
    for (into, rets) in &sum.put_fns {
        let (fns, refs) = rets_fns(cx, r, rets, given, capture)?;
        if fns.is_empty() {
            continue;
        }
        let mut rs: Vec<PlaceId> = refs.into_iter().collect();
        rs.extend(opaque_env(cx, sigma, rets, given));
        rs.sort();
        rs.dedup();
        if let super::summary::IRoot::Result(i, capture) = into.root {
            sigma.result_fns.push(((i, capture), fns, rs));
            continue;
        }
        for q in super::apply::iplaces(cx, sigma, into)? {
            if !rs.is_empty() {
                stores.push((q, rs.clone()));
            }
            fns_out.push((q, fns.clone()));
        }
    }
    Ok((stores, fns_out))
}

/// The places that the environments of the parameters in `rets` can point into
/// at a run with the places of a callee ([`Given::Opaque`]): each place that
/// the callee gives to the run, also a place of its frame. The function values
/// behind a reference parameter point into what the places there hold.
fn opaque_env(
    cx: &Cx<'_>,
    sigma: &super::apply::Sigma,
    rets: &[super::summary::RetFn],
    given: Given<'_>,
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    if matches!(given, Given::Args(_)) {
        return out;
    }
    for f in rets {
        let super::summary::RetFn::Param(i) = f else {
            continue;
        };
        let i = *i as usize;
        let behind = sigma
            .tys
            .get(i)
            .is_some_and(|&t| super::sig::is_ref(cx.tys, t));
        let from = if behind { &sigma.helds } else { &sigma.args };
        out.extend(from.get(i).into_iter().flatten().copied());
    }
    // The value is unknown ([`FnVal::Unknown`]): this says already that its
    // environment can be a place of a caller of the body.
    let root_of = |q: PlaceId| cx.facts.places.get(q.index()).map(|x| x.root);
    if let Some(c) = cx.roots.caller_root().and_then(root_of) {
        out.retain(|&q| root_of(q) != Some(c));
    }
    out
}

/// The values of [`put_values`]: the references, and the function values,
/// that go into each place of the caller.
type PutValues = (
    Vec<(PlaceId, Vec<PlaceId>)>,
    Vec<(PlaceId, BTreeSet<FnVal>)>,
);

/// True if the place `q` can have a function value.
fn holds_fns(cx: &Cx<'_>, st: &State, q: PlaceId) -> bool {
    match cx.roots.path_of(cx.facts, q) {
        Some((k, path)) => !st.value(k, &path).flat().fns.is_empty(),
        None => st.behind_fns().get(&q).is_some_and(|fs| !fs.is_empty()),
    }
}

/// The place `q` can hold more than one function value at the same time
/// ([`AbsVal::many`]).
fn store_many(cx: &Cx<'_>, st: &mut State, q: PlaceId) {
    match cx.roots.path_of(cx.facts, q) {
        Some((k, path)) => st.add(k, &path, &Tree::leaf(AbsVal::several())),
        None => {
            st.store_many_behind(q);
        }
    }
}

/// Each place `q` of `put_fns` gets its function values: a weak update of
/// the move path of a local, or of the heap slot of a place that no local
/// owns (stage F13).
///
/// `sum` is the summary of the callee: a place that has a value already, or
/// that gets the values of two sources, can hold more than one
/// ([`AbsVal::many`]).
///
/// The values of `inner` are only in a closure ([`AbsVal::inner`]). A
/// closure that owns a linear value makes the place linear.
fn apply_put_fns(
    cx: &mut Cx<'_>,
    st: &mut State,
    put_fns: &[(PlaceId, BTreeSet<FnVal>)],
    sum: &super::summary::Summary,
    inner: &BTreeSet<FnVal>,
) {
    let many = sum.put_many || sum.put_fns.iter().any(|(_, rets)| rets.len() > 1);
    for (q, fns) in put_fns {
        if many || holds_fns(cx, st, *q) {
            store_many(cx, st, *q);
        }
        match cx.roots.path_of(cx.facts, *q) {
            Some((k, path)) => {
                let mut v = AbsVal::none();
                v.fns.clone_from(fns);
                v.inner = inner.intersection(fns).cloned().collect();
                v.linear = fns.iter().any(|f| linear_closure(cx, f));
                v.empty = !v.linear;
                st.add(k, &path, &Tree::leaf(v));
            }
            None => {
                st.store_fns_behind(*q, fns.iter().cloned());
            }
        }
    }
}

/// Adds the function values `fns` and the places `refs` of their
/// environments to the top of the result `t` of type `ret_ty`, if the type
/// can hold a function value. A type that mentions a type parameter can
/// hold one too: a caller can give a function type for the parameter
/// (issue #139: `fn pick<T>(f: fn() -> T) -> T { f() }`).
///
/// The result is linear if it owns a closure that owns a linear value
/// (`|| f` with `let f = || t`).
fn with_fns(
    cx: &mut Cx<'_>,
    mut t: Tree,
    ret_ty: TyId,
    (mut fns, refs): (BTreeSet<FnVal>, BTreeSet<PlaceId>),
) -> Tree {
    if crate::props::ir_has_fns(cx.tys, ret_ty) || cx.tys.mentions_param(ret_ty) {
        drop_makers(cx, &mut fns, ret_ty);
        if super::apply::owns_fns(cx.tys, ret_ty) && fns.iter().any(|f| linear_closure(cx, f)) {
            t.set_linear();
        }
        t.top.fns.extend(fns);
        t.top.add_refs(refs);
    }
    t
}

/// True if the function values `fns` hold a closure of the program (a
/// closure of the component, or one that a callee made).
fn has_closure(fns: &BTreeSet<FnVal>) -> bool {
    fns.iter()
        .any(|f| matches!(f, FnVal::Closure(_) | FnVal::Made(_, _)))
}

/// True if the references of a value with the function values `fns` can be
/// the environment of one of them: a closure of the program, or a value that
/// the node does not know (the result of a run of `|| fs` with
/// `fs: Vec<fn()>`). The environment of a value of a caller is the place of
/// the caller.
fn has_env(fns: &BTreeSet<FnVal>) -> bool {
    has_closure(fns) || has_unknown(fns)
}

/// True if the function values `fns` hold a value that the node does not
/// know, or the result of a run of a value of the interface.
fn has_unknown(fns: &BTreeSet<FnVal>) -> bool {
    fns.iter().any(|f| {
        matches!(
            f,
            FnVal::Unknown | FnVal::ParamResult(_) | FnVal::CaptureResult(_)
        )
    })
}

/// The places that the environments of the closures that operand `op`
/// reaches point into.
///
/// Operand `op` is of body `body` in state `st` ([`reach_fns`]): the
/// references of a value of a type with a function part, and the
/// references at each place behind its references that holds a function
/// value (`fn_levels`). A function value that goes through a call (`id(f)`)
/// keeps them (hole H2 of the review of the ABC preview).
///
/// # Errors
///
/// The errors of α.
pub fn reach_refs(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<BTreeSet<PlaceId>, AlphaError> {
    let mut out = BTreeSet::new();
    let ty = match op {
        Operand::Copy(q) | Operand::Move(q) => place_ty(cx, body, q)?,
        Operand::Const(_) => return Ok(out),
    };
    if !crate::props::ir_has_fns(cx.tys, ty) {
        return Ok(out);
    }
    let v = operand(cx, body, st, op)?.flat();
    if !is_ref_ty(cx.tys, ty) {
        out.extend(v.refs.iter().copied());
    }
    // The environments of the values in an `rc` object that the value
    // reaches (stage F13).
    out.extend(rc_stored(cx, st, ty).1);
    let mut level: Vec<PlaceId> = v.refs.into_iter().collect();
    for _ in 0..fn_levels(cx.tys, ty) {
        let mut next = Vec::new();
        for &r in &level {
            let held = held_at(cx.p, st, cx.facts, cx.roots, r, None).unwrap_or_default();
            if has_env(&fns_of_role(cx, st, r)) {
                out.extend(held.iter().copied());
            } else if cx.roots.path_of(cx.facts, r).is_none()
                && has_env(&stored_fns_at(cx.facts, st, r))
            {
                // A closure in a heap slot: the references that its store
                // put there (stage F13).
                out.extend(stored_at(cx.facts, st, r));
            }
            next.extend(held);
        }
        next.sort();
        next.dedup();
        level = next;
    }
    Ok(out)
}

/// The values of the variables whose cell roots are among the places `refs`.
///
/// A closure value points into the cell of each variable that it captures
/// `ByRef`. The result is the places of the values of these variables in
/// state `st`, and the places that the references in their values point
/// into. A closure that a callee made, and code of a caller, change and read a
/// `ByRef` capture through the cell: that is the current value of the
/// variable where they run (`docs/ir.md` 6.3; hole N1 of the second review
/// of the ABC preview).
///
/// # Errors
///
/// The errors of α.
pub fn cell_values<'r>(
    cx: &mut Cx<'_>,
    st: &State,
    refs: impl IntoIterator<Item = &'r PlaceId>,
) -> Result<(Vec<PlaceId>, Vec<PlaceId>), AlphaError> {
    let mut keys = Vec::new();
    for &q in refs {
        let Some(root) = cx.facts.places.get(q.index()).map(|i| i.root) else {
            continue;
        };
        if let Some(Role::Cell(k)) = cx.roots.role(root) {
            keys.push(k);
        }
    }
    keys.sort();
    keys.dedup();
    let mut places = Vec::new();
    let mut held = Vec::new();
    for (b, l) in keys {
        let place = Place {
            local: l,
            proj: Vec::new(),
        };
        places.extend(alpha(cx, b, st, &place)?.places);
        held.extend(place_value(cx, b, st, &place)?.flat().refs);
    }
    places.sort();
    places.dedup();
    held.sort();
    held.dedup();
    Ok((places, held))
}

/// The reason of the fallback for a value that a value of a callee runs as a
/// task (stage R0e fix 2). A parameter of the body (plan stage R0z Z9c-C,
/// part 2), a value that the run node knows, and a value that the callee
/// gives to its closure (plan stage R0z Z9d, part 3) get a nested slot
/// ([`nested_how`], [`nested_slots`]). The reason stays for each form that
/// the nested slots refuse: most often a local of the body or of the callee
/// that can hold a reference or an `rc` handle (R-NREF; for a value that the
/// run node knows, only the forms that the narrow rule of plan stage R0z
/// NREF refuses, [`known_refs`]), a value that runs other values
/// (R-NKNOWN), or a value of the interface with no slot.
pub(crate) const NESTED_TASK_RUN: &str =
    "a function value that a function value of a callee runs as a task, with no nested slot: a local that can hold a reference or an `rc` handle, a value that runs other values, or another refused form (plan stage R0z Z9d)";

/// The reason for a function value that can race and that a task of a callee
/// with no `TaskHow` runs (a task in a clause of the callee), or that code of
/// a caller gets at depth > 0 (stage R0f: else it is a task of the call).
const TASK_RUN: &str =
    "a function value that changes places or holds a nonportable value, and that code of a caller can run on another thread (stage F18)";

/// True if code of a caller that runs the function value `fv` on another
/// thread at the same time can race (ADR 0006: W0401, W0403, W0405 of the
/// old lowering): the value changes or lends a place, or a capture holds a
/// nonportable value or is a reference to a variable. A capture of a
/// capability or a continuation of a local handler is nonportable (W0314,
/// plan stage F16).
fn task_unsafe(cx: &mut Cx<'_>, fv: &FnVal) -> bool {
    let sum = match fv {
        FnVal::Closure(c) | FnVal::Made(c, _) => {
            let p = cx.p;
            let Some(decl) = p.closures.get(c.index()) else {
                return true;
            };
            for (k, cap) in decl.captures.iter().enumerate() {
                if matches!(
                    cap.mode,
                    weft_ir::CaptureMode::ByRef
                        | weft_ir::CaptureMode::Cap
                        | weft_ir::CaptureMode::Kont
                ) {
                    return true;
                }
                let k = u32::try_from(k).unwrap_or(u32::MAX);
                let nonportable = alpha::capture_ty(p, cx.tys, *c, k)
                    .is_none_or(|t| ir_props(cx.tys, t).nonportable);
                if nonportable {
                    return true;
                }
            }
            cx.sums.closure(*c).ok()
        }
        FnVal::Item(f, _) => cx.sums.get(*f).ok(),
        FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => return false,
    };
    // A change of a closure that the callee gives back counts too, as before
    // the part `row_muts`.
    sum.is_none_or(|s| {
        !s.muts.is_empty() || !s.row_muts.is_empty() || !s.lends.is_empty() || !s.puts.is_empty()
    })
}

thread_local! {
    /// The levels of the runs around the run of now that can run more than
    /// once ([`OuterMany`], rule E of plan stage R0z).
    static OUTER_MANY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    /// The parameters of functions whose value a value of a callee runs as
    /// a task more than once (rule E of plan stage R0z): the function and
    /// the index of the parameter.
    static NESTED_ONCE: std::cell::RefCell<BTreeSet<(weft_ir::FnId, u32)>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
}

/// Clears the parameters of rule E of plan stage R0z (`nested_once`). The
/// fixpoint of the summaries calls it at its start.
pub fn clear_nested_once() {
    NESTED_ONCE.with(|n| n.borrow_mut().clear());
}

/// One more level of runs around the run of now that can run more than once
/// while the value is live, if `many` ([`OUTER_MANY`]).
struct OuterMany {
    on: bool,
}

impl OuterMany {
    fn enter(many: bool) -> Self {
        if many {
            OUTER_MANY.with(|c| c.set(c.get().saturating_add(1)));
        }
        Self { on: many }
    }
}

impl Drop for OuterMany {
    fn drop(&mut self) {
        if self.on {
            OUTER_MANY.with(|c| c.set(c.get().saturating_sub(1)));
        }
    }
}

/// The text of W0502 of rule E of plan stage R0z: the text of the old
/// pipeline.
const ONCE_TWICE: &str = "a `once` closure is called twice";

/// The note of W0502 of rule E of plan stage R0z.
const ONCE_NOTE: &str = "the closure moves a captured value, so it can run only once";

/// Notes W0502 at `at`: a `once` closure can run two times.
pub fn note_once_twice(at: weft_ir::Span) {
    super::clause::note_error(
        crate::factgen::checks::error_at(weft_syntax::diag::Code::W0502, at, ONCE_TWICE)
            .note(ONCE_NOTE),
    );
}

/// Rule E of plan stage R0z (Z1), at the pending note of
/// [`NESTED_TASK_RUN`] of run node `r` (a value of a callee runs the values
/// `fns` as a task, and it can run them more than once): W0502 at the node
/// for a `once` value of `fns`. A value of a parameter of the function of
/// the node goes to [`NESTED_ONCE`]: a caller that gives a `once` value
/// there gets W0502 at its call ([`once_to_nested`]).
fn nested_once(cx: &Cx<'_>, r: Run0<'_>, fns: &BTreeSet<FnVal>) {
    let at = node_span(cx, r);
    for f in fns {
        match f {
            FnVal::Closure(_) | FnVal::Made(_, _) if once_value(cx.p, f) => {
                if let Some(at) = at {
                    note_once_twice(at);
                }
            }
            FnVal::Param(i) if alpha::unit_closure(cx.p, r.body).is_none() => {
                if let Some(g) = fn_of_body(cx.p, r.body) {
                    NESTED_ONCE.with(|n| n.borrow_mut().insert((g, *i)));
                }
            }
            _ => {}
        }
    }
}

/// Rule E of plan stage R0z (Z1), at run node `r` of depth 0 that gives the
/// values `fns` to parameter `param` of its callee: W0502 at the node if a
/// value is `once` and the callee is a function of [`NESTED_ONCE`] for that
/// parameter.
fn once_to_nested(cx: &Cx<'_>, r: Run0<'_>, param: u32, fns: &BTreeSet<FnVal>) {
    let callee =
        cx.p.body(r.body)
            .and_then(|b| b.blocks.get(r.block.index()))
            .and_then(|blk| match &blk.term.kind {
                TermKind::Call {
                    callee: weft_ir::Callee::Fn(f, _),
                    ..
                } => Some(*f),
                _ => None,
            });
    let Some(f) = callee else {
        return;
    };
    if !NESTED_ONCE.with(|n| n.borrow().contains(&(f, param))) {
        return;
    }
    if !fns.iter().any(|g| once_value(cx.p, g)) {
        return;
    }
    if let Some(at) = node_span(cx, r) {
        super::clause::note_error(
            crate::factgen::checks::error_at(weft_syntax::diag::Code::W0502, at, ONCE_TWICE)
                .note(ONCE_NOTE),
        );
    }
}

/// Notes that the function of the run has no full facts ([`TASK_RUN`]): the
/// functions that do not reach it keep their facts and proofs, as for
/// [`NESTED_TASK_RUN`].
fn note_task_run() {
    super::clause::note_pending(crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::C,
        reason: TASK_RUN.to_string(),
    });
}

/// The span of run node `r`: the origin of the terminator of its block.
fn node_span(cx: &Cx<'_>, r: Run0<'_>) -> Option<weft_ir::Span> {
    cx.p.body(r.body)
        .and_then(|b| b.blocks.get(r.block.index()))
        .map(|blk| blk.term.origin.span)
}

/// True if the function value `fv` of the body reads a place when it runs:
/// a closure with a capture or with a read in its summary, an item with a
/// read in its summary (stage R0f fix). A value of the interface is the
/// value of a caller: the caller checks it.
fn local_reads(cx: &Cx<'_>, fv: &FnVal) -> bool {
    match fv {
        FnVal::Closure(c) | FnVal::Made(c, _) => {
            cx.p.closures
                .get(c.index())
                .is_none_or(|d| !d.captures.is_empty())
                || cx.sums.closure(*c).is_ok_and(|s| !s.reads.is_empty())
        }
        FnVal::Item(f, _) => cx.sums.get(*f).is_ok_and(|s| !s.reads.is_empty()),
        FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => false,
    }
}

/// The function values of a capture of a closure ([`ret_fns`]).
/// They are the function values and the places that their environments
/// point into.
type CaptureValues<'a> =
    dyn FnMut(&mut Cx<'_>, u32) -> Result<(BTreeSet<FnVal>, BTreeSet<PlaceId>), AlphaError> + 'a;

/// The function values of a run, the operand that holds them and its body.
type RunSource = (BTreeSet<FnVal>, Operand, BodyId);

/// The function values of each run of a summary ([`apply_runs`]).
type RunValues<'a> =
    dyn FnMut(&mut Cx<'_>, &super::summary::Run) -> Result<Option<RunSource>, AlphaError> + 'a;

/// True if argument `k` of closure `c` (its parameter `k + 1`, after the
/// environment) has a function type (stage RCODE-P1).
fn fn_param(cx: &Cx<'_>, c: weft_ir::ClosureId, k: u32) -> bool {
    let Some(d) = cx.p.closures.get(c.index()) else {
        return false;
    };
    let Some(b) = cx.p.bodies.get(d.body.index()) else {
        return false;
    };
    let i = usize::try_from(k).unwrap_or(usize::MAX).saturating_add(1);
    b.params
        .get(i)
        .and_then(|l| b.locals.get(l.index()))
        .is_some_and(|l| matches!(cx.tys.get(l.ty), Ty::Fn(_)))
}

/// True if argument `k` of closure `c` is not a function value, but its type
/// holds function values and no reference: an `Option`, a tuple, a struct or
/// a `Vec` of function values (stage R0zrm P101). An S-direct seed gives such
/// a parameter the function values of the parts of its argument. A
/// reference in the value would point into a `Param` root that the seed
/// does not map, so such a parameter stays code of a caller.
fn fns_param(cx: &Cx<'_>, c: weft_ir::ClosureId, k: u32) -> bool {
    let Some(d) = cx.p.closures.get(c.index()) else {
        return false;
    };
    let Some(b) = cx.p.bodies.get(d.body.index()) else {
        return false;
    };
    let i = usize::try_from(k).unwrap_or(usize::MAX).saturating_add(1);
    b.params
        .get(i)
        .and_then(|l| b.locals.get(l.index()))
        .is_some_and(|l| {
            !matches!(cx.tys.get(l.ty), Ty::Fn(_))
                && crate::props::ir_has_fns(cx.tys, l.ty)
                && !crate::props::ir_has_refs(cx.tys, l.ty)
        })
}

/// The function values of `t` that can be seeds ([`seed_fn`]), part by part:
/// a tree with no places, capabilities or tasks (stage R0zrm P101).
fn seed_tree(cx: &Cx<'_>, t: &Tree) -> Tree {
    let mut top = AbsVal::none();
    top.fns = t
        .top
        .fns
        .iter()
        .filter(|f| seed_fn(cx, f))
        .cloned()
        .collect();
    Tree::with_kids(
        top,
        t.kids.iter().map(|(s, k)| (*s, seed_tree(cx, k))).collect(),
    )
}

/// True if a tree has no function value.
fn fn_free(t: &Tree) -> bool {
    t.top.fns.is_empty() && t.kids.values().all(fn_free)
}

/// Adds the function values `fns` to the seed of argument `k` of closure `c`
/// (`Handlers::param_seeds`, stage RCODE-P1). A value of the interface of
/// this body (`Param`, `ParamResult`, `Capture`) and `Unknown` are not
/// seeds: the closure body has them already as code of a caller.
///
/// A closure that holds a capability or a continuation, or that performs
/// through a captured capability, is not a seed: the closure body that gets
/// it can be outside the handler of the capability (a capability that leaves
/// its handler, stage F17), so its run there would refuse a program that main
/// has in scope. Such a value stays code of a caller there, as on main. A
/// closure that starts a task in a scope that it does not own is not a seed
/// either (the summary part `tasks`).
fn note_param_seed(cx: &mut Cx<'_>, c: weft_ir::ClosureId, k: u32, fns: BTreeSet<FnVal>) {
    let fns: BTreeSet<FnVal> = fns.into_iter().filter(|f| seed_fn(cx, f)).collect();
    if fns.is_empty() {
        return;
    }
    let mut top = AbsVal::none();
    top.fns = fns;
    note_seed_tree(cx, c, k, &Tree::leaf(top));
}

/// Joins the seed `t` into the seed of argument `k` of closure `c`.
fn note_seed_tree(cx: &mut Cx<'_>, c: weft_ir::ClosureId, k: u32, t: &Tree) {
    if fn_free(t) {
        return;
    }
    cx.hx.param_seeds.entry((c, k)).or_default().join(t);
}

/// True if function value `f` can be a parameter seed ([`note_param_seed`]).
fn seed_fn(cx: &Cx<'_>, f: &FnVal) -> bool {
    let holds_cap = |cx: &Cx<'_>, d: weft_ir::ClosureId| {
        let caps = cx.p.closures.get(d.index()).is_none_or(|x| {
            x.captures.iter().any(|y| {
                matches!(
                    y.mode,
                    weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont
                )
            })
        });
        let performs = cx.sums.closure(d).map_or(true, |s| {
            s.performs
                .iter()
                .any(|pf| matches!(pf.cap, super::summary::CapIface::Cap(_)))
        });
        // A value that starts a task in a scope of a maker (review of
        // RCODE-P1, class C): the run node of the parameter does not see a
        // join of that task inside the value, so a seed gives a false W0405
        // that main does not give.
        let tasks = cx.sums.closure(d).map_or(true, |s| !s.tasks.is_empty());
        // A value that performs: its clause can change a capture of the
        // closure that gets the seed while that closure runs (review of
        // RCODE-P1).
        let any_perform = cx.sums.closure(d).map_or(true, |s| !s.performs.is_empty());
        caps || performs || tasks || any_perform
    };
    match f {
        FnVal::Closure(d) | FnVal::Made(d, _) => !holds_cap(cx, *d),
        FnVal::Item(..) => true,
        _ => false,
    }
}

/// True if a `handle` of program `p` that serves `Async` can be in effect
/// while body `at` runs (stage HELD-NESTED, issue #160): then a clause of a
/// user can run where a body performs `Async`.
///
/// A handler is in effect only in the run of its handled body. So the test
/// finds the bodies that can run inside a handled body of `Async`: the
/// bodies inside it, the function bodies that it calls, and (to be safe)
/// each function and closure body where it runs a function value or starts a
/// task, and each clause where it performs. It follows these bodies in the
/// same way. A handler in another function that never runs `at` does not
/// count. An `on abort` function runs with the root handlers only.
///
/// Only a handler whose `handle` is in the function of `at` counts (issue
/// #169). The risk is a clause that gives a new value to a local of that
/// function (a capture of the closure) while the closure runs. A clause names
/// only the locals of the function of its `handle`, so a clause of a caller
/// cannot do this. The facts of the maker do not have the changes of such a
/// clause with or without the seed.
fn async_handled_at(p: &weft_ir::Program, tys: &TyTable, at: BodyId) -> bool {
    let serves = |h: &weft_ir::HandlerDecl| {
        tys.effects()
            .get(h.effect.index())
            .is_none_or(|e| e.identity == "Async" || e.name == "Async")
    };
    let home = fn_root(p, at);
    let mut work: Vec<BodyId> = p
        .handlers
        .iter()
        .filter(|h| serves(h) && fn_root(p, h.site) == home)
        .map(|h| h.handled)
        .collect();
    if work.is_empty() {
        return false;
    }
    let id = |i: usize| BodyId(u32::try_from(i).unwrap_or(u32::MAX));
    // The bodies that a function value or a task can run.
    let values: Vec<BodyId> = p
        .bodies
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            matches!(
                b.kind,
                weft_ir::BodyKind::Fn(_) | weft_ir::BodyKind::Closure(_)
            )
        })
        .map(|(i, _)| id(i))
        .collect();
    let clauses: Vec<BodyId> = p
        .handlers
        .iter()
        .flat_map(|h| h.clauses.iter().map(|&(_, b)| b))
        .collect();
    let mut under: BTreeSet<BodyId> = BTreeSet::new();
    while let Some(b) = work.pop() {
        if !under.insert(b) {
            continue;
        }
        if b == at {
            return true;
        }
        work.extend(crate::factgen::instantiate::inner_bodies(p, b));
        let Some(body) = p.body(b) else {
            continue;
        };
        for blk in &body.blocks {
            match &blk.term.kind {
                TermKind::Call {
                    callee: weft_ir::Callee::Fn(f, _),
                    ..
                } => {
                    if let Some(fb) = p.fns.get(f.index()).and_then(|d| d.body) {
                        work.push(fb);
                    }
                }
                TermKind::Call { .. } | TermKind::Spawn { .. } | TermKind::Fork { .. } => {
                    work.extend(values.iter().copied());
                }
                TermKind::Perform { .. } => work.extend(clauses.iter().copied()),
                _ => {}
            }
        }
    }
    under.contains(&at)
}

/// True if a function with summary `s` keeps no function value that a caller
/// gives it (issue #169): it gives back no function value, puts none behind
/// a reference or into a capture, stores no argument behind a reference,
/// starts no task in a scope of a caller, gives no value to code of a caller
/// (`Run::via`), and runs no code that it does not know. Then a closure
/// that it gets runs only while the call runs.
///
/// If `back` is true, the result of the call stays in the run of the closure
/// that makes the value (issue #173: `let g2 = pass(g); g2()`). Then the
/// function can give the value back: a function value of the result runs
/// only in that run too. A result that the analysis does not know
/// (`RetFn::Unknown`) still keeps it.
fn keeps_nowhere(s: &super::summary::Summary, back: bool) -> bool {
    (s.ret.fns.is_empty() || (back && !s.ret.fns.contains(&super::summary::RetFn::Unknown)))
        && s.put_fns.is_empty()
        && s.stores.is_empty()
        && s.tasks.is_empty()
        && !s.unknown_runs
        && s.runs.iter().all(|r| r.via.is_empty())
}

/// The top body of the lexical chain of body `b`: the body of its function
/// (or test). A closure body, a scope body, a handled body and a clause have
/// the body that makes them as their parent.
fn fn_root(p: &weft_ir::Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..p.bodies.len() {
        match p.body(at).and_then(|x| x.parent) {
            Some(q) => at = q,
            None => break,
        }
    }
    at
}

/// The body whose interface the function values of body `b` name: the closure
/// body or the function body around it.
///
/// A handled body, a clause and a scope body have parameters of their own, but
/// `FnVal::Param(i)` there is parameter `i` of the function (hole hunt round
/// 38: `handle E { fn op(a, b) { k(a) } } in ..` in `fn zap(k, a, b)`).
fn iface_body(p: &weft_ir::Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..p.bodies.len() {
        match p.body(at).and_then(|x| x.parent) {
            Some(q) if p.closure_of(at).is_none() => at = q,
            _ => break,
        }
    }
    at
}

/// S-via (stage RCODE-P1): for each run of `runs` that gives its value to
/// code of the caller (`Run::via`), each closure of that code gets the
/// values of the run as the seed of the argument of the `via` entry.
///
/// # Errors
///
/// The errors of `of`.
fn via_seeds(
    cx: &mut Cx<'_>,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<(), AlphaError> {
    for run in runs.iter().filter(|x| !x.via.is_empty()) {
        let Some((vals, _, _)) = of(cx, run)? else {
            continue;
        };
        for v in &run.via {
            let Some(code) = runs
                .iter()
                .find(|x| (x.param, x.capture, x.result) == v.key())
            else {
                continue;
            };
            let Some((codes, _, _)) = of(cx, code)? else {
                continue;
            };
            for f in &codes {
                if let FnVal::Closure(c) = f {
                    if cx.hx.seed_ok.1.contains(c) && fn_param(cx, *c, v.arg) {
                        note_param_seed(cx, *c, v.arg, vals.clone());
                    }
                }
            }
        }
    }
    Ok(())
}

/// What code of the caller keeps while it runs a value that a callee gives it
/// (`Run::via`), added to the apps of the value.
///
/// The callee does not know what the code keeps: `fn via(h, g) { h(H { g: g
/// }) }` with `via(|y| { let r = &v[0]; let x = y.g; x(); r.n }, || v.push(1))`.
/// The run node knows both values: `Run::kept` and `Run::over` of the code
/// for the argument, with the places of its app, are the places that the
/// value must not change or give back. A closure whose parameter has the
/// value as its seed ([`via_seeds`]) checks the places of its captures itself
/// (W0301).
///
/// # Errors
///
/// The errors of `of` and of σ.
fn via_kept(
    cx: &mut Cx<'_>,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    apps: &mut Apps,
) -> Result<(), AlphaError> {
    use super::summary::{IPlace, IRoot};
    let captured = |x: &IPlace| {
        matches!(
            x.root,
            IRoot::Capture(_)
                | IRoot::CaptureCell(_)
                | IRoot::CaptureHeld(_)
                | IRoot::CaptureDeep(_)
        )
    };
    for run in runs.iter().filter(|x| !x.via.is_empty()) {
        let Some((vals, _, _)) = of(cx, run)? else {
            continue;
        };
        for v in &run.via {
            let Some(code) = runs
                .iter()
                .find(|x| (x.param, x.capture, x.result) == v.key())
            else {
                continue;
            };
            let Some((codes, _, _)) = of(cx, code)? else {
                continue;
            };
            for f in &codes {
                let Some(app) = apps.seen.get(f).and_then(|&k| apps.out.get(k)) else {
                    continue;
                };
                let seeded = matches!(f, FnVal::Closure(c)
                    if cx.hx.seed_ok.1.contains(c) && fn_param(cx, *c, v.arg))
                    && vals.iter().all(|g| seed_fn(cx, g));
                let of_arg = || {
                    app.summary
                        .runs
                        .iter()
                        .filter(|r| (r.param, r.capture, r.result) == (v.arg, false, false))
                };
                let kept: Vec<IPlace> = of_arg()
                    .flat_map(|r| &r.kept)
                    .filter(|x| !(seeded && captured(x)))
                    .cloned()
                    .collect();
                let over: Vec<IPlace> = of_arg()
                    .flat_map(|r| &r.over)
                    .filter(|x| !(seeded && captured(x)))
                    .cloned()
                    .collect();
                if kept.is_empty() && over.is_empty() {
                    continue;
                }
                let sigma = app.sigma.clone();
                let kept = super::apply::kept_places(cx, &sigma, &kept)?;
                let over = over_places(cx, &sigma, &over)?;
                for g in &vals {
                    apps.add_kept(g, &kept);
                    apps.add_over(g, &over);
                }
            }
        }
    }
    Ok(())
}

/// What a value gives back to code of the caller that gets it from a callee
/// (`Run::via`), added to σ of the code (`Sigma::gives`, hole hunt round 38).
///
/// `fn zap(k: fn(fn() -> &Vec<&u64>, &u64), f: fn() -> &Vec<&u64>, a: &u64) {
/// k(f, a) }` with a `k` that does `f().push(a)`: the callee gives `f` to `k`,
/// so the app of `k` does not know the value of its parameter. The run node
/// knows both. The code can store into these places ([`put_gives`]) and give
/// them back to the callee (`back`).
///
/// # Errors
///
/// The errors of `of` and of σ.
fn via_gives(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    apps: &mut Apps,
    back: &mut RetBack,
) -> Result<(), AlphaError> {
    // Each code run, its value, and the values that it gets at an argument.
    let mut links: Vec<(&super::summary::Run, FnVal, u32, FnVal)> = Vec::new();
    // Each value of code, and the values and their references that it gets at
    // an argument.
    let mut stored = Vec::new();
    for run in runs.iter().filter(|x| !x.via.is_empty()) {
        let Some((vals, src, src_body)) = of(cx, run)? else {
            continue;
        };
        let env = reach_refs(cx, src_body, r.st, &src)?;
        for v in &run.via {
            let key = v.key();
            for code in runs
                .iter()
                .filter(|x| (x.param, x.capture, x.result) == key)
            {
                let Some((codes, _, _)) = of(cx, code)? else {
                    continue;
                };
                for f in codes {
                    links.extend(vals.iter().map(|g| (code, f.clone(), v.arg, g.clone())));
                    stored.push((f, v.arg, vals.clone(), env.clone()));
                }
            }
        }
    }
    // The result of one code can be the result of a value that another code
    // gets: one more round for each link is enough.
    for _ in 0..links.len() {
        let mut grew = false;
        for (code, f, arg, g) in &links {
            let mut gives = BTreeSet::new();
            for k in apps.apps_of(g) {
                gives.extend(app_gives(cx, r, apps, k, ((*arg, false), false))?);
            }
            for k in apps.apps_of(f) {
                let Some(a) = apps.out.get_mut(k).filter(|a| a.run.is_none()) else {
                    continue;
                };
                let asks = |x: &super::summary::Run| !x.capture && !x.result && x.param == *arg;
                if !a.summary.runs.iter().any(asks) {
                    continue;
                }
                let new: Vec<Give> = gives
                    .iter()
                    .filter(|g| !a.sigma.gives.contains(g))
                    .copied()
                    .collect();
                if new.is_empty() {
                    continue;
                }
                grew = true;
                // The code changes or reads these places at the run node.
                for x in a.summary.runs.iter().filter(|x| asks(x)) {
                    let at = || new.iter().map(|g| g.place);
                    if x.ret_changed {
                        // A place behind the result only for a change there.
                        let changed = new.iter().filter(|g| !g.held || x.ret_deep);
                        a.sigma.ret_changed.extend(changed.map(|g| g.place));
                    }
                    if x.ret_read {
                        a.sigma.ret_read.extend(at());
                    }
                }
                a.sigma.gives.extend(new);
                gives_into(cx, apps, k, &[])?;
                let from = ((code.param, code.capture), code.ret_local);
                let up = app_gives(cx, r, apps, k, from)?;
                let at: Vec<PlaceId> = up.iter().map(|g| g.place).collect();
                if code.ret_changed {
                    let changed = up.iter().filter(|g| !g.held || code.ret_deep);
                    let changed: Vec<PlaceId> = changed.map(|g| g.place).collect();
                    back.add(&changed, &[], true);
                }
                if code.ret_read {
                    back.add(&at, &[], false);
                }
                if !code.ret_dropped {
                    back.gives.extend(up);
                }
            }
        }
        if !grew {
            break;
        }
    }
    // The code can store the value that it gets (`f().push(g)`).
    for (f, arg, vals, env) in stored {
        let refs: Vec<PlaceId> = env.iter().copied().collect();
        for k in apps.apps_of(&f) {
            if let Some(a) = apps.out.get_mut(k) {
                put_param(cx, a, arg, (&refs, &vals))?;
            }
        }
    }
    // The value can store a function value that the code gives it, and the
    // environment of that one can point into a local of the code (`k(|| x)`).
    for (_, f, arg, g) in &links {
        let mut given: Vec<(u32, Vec<PlaceId>)> = Vec::new();
        for k in apps.apps_of(f) {
            let Some(a) = apps.out.get(k).filter(|a| a.run.is_none()) else {
                continue;
            };
            let of_arg = |x: &&super::summary::Run| !x.capture && !x.result && x.param == *arg;
            for x in a.summary.runs.iter().filter(of_arg) {
                for (j, ps) in (0u32..).zip(x.by_arg.iter().flatten()) {
                    given.push((j, all_iplaces(cx, &a.sigma, ps)?));
                }
            }
        }
        for k in apps.apps_of(g) {
            for (j, refs) in given.iter().filter(|(_, refs)| !refs.is_empty()) {
                let Some(a) = apps.out.get_mut(k) else {
                    continue;
                };
                // A value of the interface: its run gets the places.
                if let Some(x) = a.run.as_mut() {
                    x.places.extend(refs.iter().copied());
                    x.places.sort();
                    x.places.dedup();
                    if let Some(at) = x.by_arg.as_mut().and_then(|b| b.get_mut(*j as usize)) {
                        at.extend(refs.iter().copied());
                        at.sort();
                        at.dedup();
                    }
                }
                put_param(cx, a, *j, (refs, &BTreeSet::new()))?;
            }
        }
    }
    Ok(())
}

/// The runs `runs` with what code of the caller gives from one value to another
/// one (`Run::from`, hole hunt round 38).
///
/// `fn zap(k: fn(fn(&u64), fn() -> &u64), f: fn(&u64), h: fn() -> &u64) { k(f,
/// h) }` with a `k` that does `f(h())`: the callee gives both values to `k`.
/// The run node knows the code, so the runs of `f` get what `h` gives back.
///
/// # Errors
///
/// The errors of `of`.
fn via_from(
    cx: &mut Cx<'_>,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<Vec<super::summary::Run>, AlphaError> {
    let mut out = runs.to_vec();
    // The values that code gets at an argument.
    let given = |code: super::summary::RunKey, arg: u32| {
        let gets = move |x: &&super::summary::Run| {
            let mut via = x.via.iter();
            via.any(|v| v.key() == code && v.arg == arg)
        };
        runs.iter().filter(gets).map(|x| (x.param, x.capture))
    };
    for (run, new) in runs.iter().zip(&mut out) {
        for v in &run.via {
            for code in runs
                .iter()
                .filter(|x| (x.param, x.capture, x.result) == v.key())
            {
                let Some((fns, _, _)) = of(cx, code)? else {
                    continue;
                };
                for sum in fns.iter().filter_map(|f| code_summary(cx, f)) {
                    for x in sum.runs.iter().filter(|x| !x.capture && x.param == v.arg) {
                        let args = x.from.iter().filter(|(_, capture)| !capture);
                        new.from
                            .extend(args.flat_map(|&(arg, _)| given(v.key(), arg)));
                    }
                }
            }
        }
    }
    Ok(out)
}

/// The summary of the body of `f`, if the node knows the body.
fn code_summary<'s>(cx: &'s Cx<'_>, f: &FnVal) -> Option<&'s super::summary::Summary> {
    match f {
        FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
        FnVal::Item(g, _) => cx.sums.get(*g).ok(),
        _ => None,
    }
}

/// The body of the app `a` stores the function value of its parameter `arg`
/// (part `put_fns`): the places there get the values `fns` with the references
/// `refs` of their environments.
///
/// # Errors
///
/// The errors of σ.
fn put_param(
    cx: &mut Cx<'_>,
    a: &mut Applied,
    arg: u32,
    (refs, fns): (&[PlaceId], &BTreeSet<FnVal>),
) -> Result<(), AlphaError> {
    use super::summary::{IRoot, RetFn};
    if a.run.is_some() {
        return Ok(());
    }
    for (into, rets) in &a.summary.put_fns {
        if !rets.contains(&RetFn::Param(arg)) {
            continue;
        }
        let at: Vec<PlaceId> = match into.root {
            IRoot::Result(i, capture) => {
                let at = super::apply::result_targets(cx, &a.sigma, (i, capture));
                at.into_iter().map(|x| x.0).collect()
            }
            _ => super::apply::iplaces(cx, &a.sigma, into)?,
        };
        for q in at {
            // A capture that gets a new value as a whole.
            let path = cx.roots.path_of(cx.facts, q);
            for (key, v) in &mut a.rebinds {
                if path.as_ref().is_some_and(|(k, _)| k == key) {
                    v.top.add_refs(refs.iter().copied());
                    v.top.fns.extend(fns.iter().cloned());
                }
            }
            if !refs.is_empty() {
                a.stores.push((q, refs.to_vec()));
            }
            if !fns.is_empty() {
                a.put_fns.push((q, fns.clone()));
            }
        }
    }
    Ok(())
}

/// The places that the app `k` gives back, and the places behind them, as
/// entries of `Sigma::gives` with the key and `Give::local` of `from`.
///
/// # Errors
///
/// The errors of σ.
fn app_gives(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    apps: &Apps,
    k: usize,
    (from, local): ((u32, bool), bool),
) -> Result<Vec<Give>, AlphaError> {
    let Some(a) = apps.out.get(k) else {
        return Ok(Vec::new());
    };
    let (sum, sg) = (a.summary.clone(), a.sigma.clone());
    let mut at = super::apply::ret_places(cx, &sum, &sg)?;
    at.extend(sg.result);
    let behind = super::apply::held_closure(cx, r.st, &at);
    let mut out = Vec::new();
    for (ps, held) in [(at, false), (behind, true)] {
        out.extend(ps.into_iter().map(|place| Give {
            place,
            ty: sg.ret_ty,
            held,
            local,
            from,
        }));
    }
    Ok(out)
}

/// True if a value that a callee only gives to code of a caller (`run`,
/// `Run::via_only`) can run more than once there (stage R0e fix 3, H19).
///
/// The code is the values of the runs `runs` of the callee that `Run::via`
/// names. If the run node knows each of these values (a closure or an item
/// with a summary, from `of`), the value runs as many times as their
/// summaries run the argument that gets it ([`arg_runs`]), added over the
/// entries of `via`, and the most over the values of one entry; an entry
/// that the callee gives more than once (`Via::again`) counts two runs if the
/// code runs the argument. Else, or after code of a caller that can resume
/// more than once (`Run::after`), the code can run it more than once (the
/// worst way).
///
/// # Errors
///
/// The errors of `of`.
fn via_twice(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<bool, AlphaError> {
    Ok(via_total(cx, run, runs, of)? > 1)
}

/// The number of runs of the value of `run` through the code of a caller
/// that gets it (`Run::via`), as [`via_twice`] counts them: 2 stands for
/// "more than once" (the worst way).
///
/// # Errors
///
/// The errors of `of`.
fn via_total(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<u32, AlphaError> {
    if run.via.is_empty() || !run.after.is_empty() {
        return Ok(2);
    }
    let mut total = 0u32;
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            return Ok(2);
        };
        if !code.after.is_empty() {
            return Ok(2);
        }
        let Some((fns, _, _)) = of(cx, code)? else {
            return Ok(2);
        };
        if fns.is_empty() {
            return Ok(2);
        }
        let mut most = 0u32;
        for f in &fns {
            let sum = match f {
                FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
                FnVal::Item(g, _) => cx.sums.get(*g).ok(),
                FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
                | FnVal::Unknown => None,
            };
            let Some(sum) = sum else {
                return Ok(2);
            };
            most = most.max(arg_runs(sum, v.arg));
        }
        // The callee gives the value there more than once: each run of the
        // code can run it.
        if v.again && most > 0 {
            most = 2;
        }
        total = total.saturating_add(most);
    }
    Ok(total)
}

/// What the code of a caller that gets the value of `run` (`Run::via`) does
/// with the places that a result of the value points into: true if it changes
/// them, and true if it reads them (hole hunt round 38: `fn zap(k: fn(fn() ->
/// &Vec<u64>), f: fn() -> &Vec<u64>) { k(f) }` with a `k` that does
/// `f().clear()`). The last value is true if the change can be behind a
/// reference there (`Run::ret_deep`).
///
/// A value of the interface of the body as the code gives nothing: the run
/// goes up to the callers of the body ([`via_up`]).
///
/// # Errors
///
/// The errors of `of`.
fn via_ret(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<(bool, bool, bool), AlphaError> {
    let (mut changed, mut read, mut deep) = (false, false, false);
    for v in &run.via {
        let key = v.key();
        let code = runs.iter().find(|x| (x.param, x.capture, x.result) == key);
        let Some(code) = code else { continue };
        let Some((fns, _, _)) = of(cx, code)? else {
            continue;
        };
        for f in &fns {
            let sum = code_summary(cx, f);
            let gets = |x: &&super::summary::Run| !x.capture && x.param == v.arg;
            for x in sum.iter().flat_map(|s| s.runs.iter()).filter(gets) {
                changed |= x.ret_changed;
                read |= x.ret_read;
                deep |= x.ret_deep;
            }
        }
    }
    Ok((changed, read, deep))
}

/// True if code of a caller that gets the value of `run` as plain code
/// ([`via_plain`]) runs it on each path: the callee runs that code on each
/// path, and each value of the code runs the argument on each path.
///
/// # Errors
///
/// The errors of `of`.
fn via_sure(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<bool, AlphaError> {
    let sure = |x: &super::summary::Run| !x.maybe && !x.task && !x.via_only;
    for v in &run.via {
        let code = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key() && sure(x) && !x.many);
        let Some(code) = code else { continue };
        let Some((fns, _, _)) = of(cx, code)? else {
            continue;
        };
        let arg = v.arg;
        let runs_it = |cx: &Cx<'_>, f: &FnVal| {
            let sum = match f {
                FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
                FnVal::Item(g, _) => cx.sums.get(*g).ok(),
                _ => None,
            };
            sum.is_some_and(|s| {
                s.runs
                    .iter()
                    .any(|r| !r.capture && !r.result && r.param == arg && sure(r))
            })
        };
        if !fns.is_empty() && fns.iter().all(|f| runs_it(cx, f)) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// True if `f` is a value of the interface of the body: a parameter, a
/// capture or a result of one.
const fn is_iface(f: &FnVal) -> bool {
    matches!(
        f,
        FnVal::Param(_) | FnVal::ParamResult(_) | FnVal::Capture(_) | FnVal::CaptureResult(_)
    )
}

/// The entries of `Run::via` of the body for the values `fns` that a callee
/// only gives to code of a caller (`run`, `Run::via_only`, the worst way: a
/// task), if that code is a value of the interface of the body too (issue
/// #180); else `None`.
///
/// Each value of `fns` must be a value of the interface of the body (a
/// parameter, a capture or a result of one) or a value that the node does
/// not know. No value of the code (`run.via`, from `of`) can be a function
/// that the node knows. Then the body gives the values to that code, as a
/// run node of the body that gives `f` to `h` in `h(|| f(..))`, and the
/// callers of the body check the run.
///
/// `again`: the body can do the run more than once (`Via::again`).
///
/// The result has an entry for each parameter and each capture that the
/// code can be. It has no entry (the worst way: code with no name for the
/// callers) if `run.via` has none (what the value gives back can go to code
/// of a caller, `with_results`), or if the code can be another value.
///
/// # Errors
///
/// The errors of `of`.
fn via_up(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    (fns, again): (&BTreeSet<FnVal>, bool),
) -> Result<Option<Vec<super::summary::Via>>, AlphaError> {
    let known = |f: &FnVal| matches!(f, FnVal::Item(..) | FnVal::Closure(_) | FnVal::Made(_, _));
    if fns.iter().all(|f| matches!(f, FnVal::Unknown))
        || fns.iter().any(known)
        || !run.after.is_empty()
    {
        return Ok(None);
    }
    via_names(cx, run, runs, of, again)
}

/// The entries of `Run::via` of the body for the code of a caller that gets
/// the value of `run` ([`via_up`]), for each value that `run` has. A closure
/// `|| f()` runs in that code, so the code runs `f` too (hole hunt round 83:
/// `ap(g, || f())` with `fn ap(g, x) { g(x) }`).
///
/// # Errors
///
/// The errors of `of`.
fn via_names(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    again: bool,
) -> Result<Option<Vec<super::summary::Via>>, AlphaError> {
    let known = |f: &FnVal| matches!(f, FnVal::Item(..) | FnVal::Closure(_) | FnVal::Made(_, _));
    let mut out = Vec::new();
    let mut named = !run.via.is_empty();
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            return Ok(None);
        };
        let Some((code_fns, _, _)) = of(cx, code)? else {
            return Ok(None);
        };
        if code_fns.is_empty() || code_fns.iter().any(known) {
            return Ok(None);
        }
        for f in &code_fns {
            let (value, capture, result) = match f {
                FnVal::Param(j) => (*j, false, false),
                FnVal::Capture(j) => (*j, true, false),
                FnVal::ParamResult(j) => (*j, false, true),
                FnVal::CaptureResult(j) => (*j, true, true),
                _ => {
                    named = false;
                    continue;
                }
            };
            out.push(super::summary::Via {
                value,
                capture,
                result,
                arg: v.arg,
                again: v.again || again,
            });
        }
    }
    if !named {
        return Ok(Some(Vec::new()));
    }
    out.sort();
    out.dedup();
    Ok(Some(out))
}

/// The places of the tasks of the callee while it runs the code of a caller
/// that gets a value (`run`, `Run::via_only`, a task in the worst way), if the
/// value runs there as plain code (stage R0f); else `None`.
///
/// The value runs as plain code if the run node knows each value of that
/// code (`Run::via`, from `of`), the code is no task of the callee, and no
/// value of it runs the argument that gets the value as a task, gives it
/// back, puts it into a place, starts a task of a scope of its maker or runs
/// the argument while a task of its own runs. Then the value runs where the
/// code runs it, on the task of the call, and the result is the join of
/// `Run::during` of each entry.
///
/// # Errors
///
/// The errors of `of`.
fn via_plain(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<Option<super::summary::Wait>, AlphaError> {
    use super::summary::RetFn;
    if run.via.is_empty() || !run.after.is_empty() {
        return Ok(None);
    }
    let mut during = super::summary::Wait::default();
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            return Ok(None);
        };
        if code.task || !code.after.is_empty() {
            return Ok(None);
        }
        during.writes.extend(code.during.writes.iter().cloned());
        during.reads.extend(code.during.reads.iter().cloned());
        let Some((fns, _, _)) = of(cx, code)? else {
            return Ok(None);
        };
        if fns.is_empty() {
            return Ok(None);
        }
        for f in &fns {
            let sum = match f {
                FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
                FnVal::Item(g, _) => cx.sums.get(*g).ok(),
                FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
                | FnVal::Unknown => None,
            };
            let Some(sum) = sum else {
                return Ok(None);
            };
            let given = |fs: &[RetFn]| fs.contains(&RetFn::Param(v.arg));
            if given(&sum.ret.fns) || sum.put_fns.iter().any(|(_, fs)| given(fs)) {
                return Ok(None);
            }
            // The code starts a task that can run after the call, or runs the
            // argument while a task of it runs (`Run::during` in the terms of
            // that code).
            if !sum.tasks.is_empty()
                || sum.runs.iter().any(|r| {
                    !r.capture
                        && r.param == v.arg
                        && (!r.during.writes.is_empty() || !r.during.reads.is_empty())
                })
            {
                return Ok(None);
            }
            if sum
                .runs
                .iter()
                .any(|r| !r.capture && r.param == v.arg && r.task)
            {
                return Ok(None);
            }
        }
    }
    during.writes.sort();
    during.writes.dedup();
    during.reads.sort();
    during.reads.dedup();
    Ok(Some(during))
}

/// True if the value of `run`, whose tasks only its own code makes
/// (`Run::self_via`), runs as plain code at the run node (issue #165).
///
/// The run node must know each value of `run` (a closure or an item with a
/// summary, from `of`), and no code of a caller can resume more than once
/// before the run (`Run::after`). No value may run a parameter as a task,
/// run it while a task of its own runs, give it back, put it into a place,
/// or start a task. Then no run of the value starts a task: each task of it
/// comes from such a run of a value of it.
///
/// # Errors
///
/// The errors of `of`.
fn self_plain(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    of: &mut RunValues<'_>,
) -> Result<bool, AlphaError> {
    if !run.after.is_empty() {
        return Ok(false);
    }
    let Some((fns, _, _)) = of(cx, run)? else {
        return Ok(false);
    };
    if fns.is_empty() {
        return Ok(false);
    }
    Ok(fns.iter().all(|f| plain_code(cx, f)))
}

/// True if the function value `f` is code that runs its arguments as plain
/// code ([`self_plain`], issue #165): the run node knows its summary (a
/// closure or a function item), and it runs no parameter as a task or while
/// a task of its own runs, gives back or keeps no function value but an
/// item, and starts no task.
pub(super) fn plain_code(cx: &Cx<'_>, f: &FnVal) -> bool {
    use super::summary::RetFn;
    let sum = match f {
        FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
        FnVal::Item(g, _) => cx.sums.get(*g).ok(),
        FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => None,
    };
    let Some(sum) = sum else {
        return false;
    };
    // A function value that the value gives back or keeps can hold a
    // parameter: only a function item cannot.
    let given = |fs: &[RetFn]| fs.iter().any(|x| !matches!(x, RetFn::Item(..)));
    if given(&sum.ret.fns) || sum.put_fns.iter().any(|(_, fs)| given(fs)) {
        return false;
    }
    sum.tasks.is_empty()
        && !sum.runs.iter().any(|r| {
            !r.capture
                && (r.task
                    || !r.how.tasks.is_empty()
                    || !r.during.writes.is_empty()
                    || !r.during.reads.is_empty())
        })
}

/// The effects that a local handler serves around each run of the value of
/// `run`, which the callee only gives to code of a caller (`Run::via_only`)
/// that runs it as plain code (plan stage R0z O97B, part 1).
///
/// For each value `k` of that code (`Run::via`): the effects that the callee
/// serves around its run of `k` (`Run::handled`), and the effects that `k`
/// serves around its run of the argument. Only a function item `k` counts:
/// a closure runs the argument with the handlers where it was made, and
/// code that the node does not know with its own. Else none.
fn via_handled(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<BTreeSet<String>, AlphaError> {
    let mut out: Option<BTreeSet<String>> = None;
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            return Ok(BTreeSet::new());
        };
        let Some((fns, _, _)) = of(cx, code)? else {
            return Ok(BTreeSet::new());
        };
        if fns.is_empty() {
            return Ok(BTreeSet::new());
        }
        let mut inner: Option<BTreeSet<String>> = None;
        for f in &fns {
            let FnVal::Item(g, _) = f else {
                return Ok(BTreeSet::new());
            };
            let Ok(sum) = cx.sums.get(*g) else {
                return Ok(BTreeSet::new());
            };
            let mut mine: Option<BTreeSet<String>> = None;
            for r in sum.runs.iter().filter(|r| !r.capture && r.param == v.arg) {
                let h = if r.task || r.via_only {
                    BTreeSet::new()
                } else {
                    r.handled.clone()
                };
                mine = Some(match mine {
                    Some(m) => m.intersection(&h).cloned().collect(),
                    None => h,
                });
            }
            let mine = mine.unwrap_or_default();
            inner = Some(match inner {
                Some(m) => m.intersection(&mine).cloned().collect(),
                None => mine,
            });
        }
        let mut here = code.handled.clone();
        here.extend(inner.unwrap_or_default());
        out = Some(match out {
            Some(m) => m.intersection(&here).cloned().collect(),
            None => here,
        });
    }
    Ok(out.unwrap_or_default())
}

/// True if a value of the code of a caller that gets the value of `run`
/// (`Run::via`, as [`via_tasks`]) runs the argument as two tasks at one time
/// (`TaskHow::twice`), or if the run node does not know that code (stage
/// R0f).
///
/// # Errors
///
/// The errors of `of`.
fn via_code_twice(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
) -> Result<bool, AlphaError> {
    if run.via.is_empty() {
        return Ok(false);
    }
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            continue;
        };
        if code.how.twice {
            return Ok(true);
        }
        let Some((fns, _, _)) = of(cx, code)? else {
            continue;
        };
        for f in &fns {
            let sum = match f {
                FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
                FnVal::Item(g, _) => cx.sums.get(*g).ok(),
                FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
                | FnVal::Unknown => None,
            };
            if sum.is_some_and(|s| {
                s.runs
                    .iter()
                    .any(|r| !r.capture && r.param == v.arg && r.task && r.how.twice)
            }) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The spawn sites of the tasks of a scope of a maker that run a value that
/// a callee only gives to code of a caller (`run`, `Run::via_only`): the part
/// `TaskHow::tasks` of the run of the argument in the summary of each value
/// of that code that the run node knows (stage R0f). They go into `out`.
///
/// # Errors
///
/// The errors of `of`.
fn via_tasks(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    out: &mut Vec<u32>,
) -> Result<(), AlphaError> {
    for v in &run.via {
        let Some(code) = runs
            .iter()
            .find(|x| (x.param, x.capture, x.result) == v.key())
        else {
            continue;
        };
        let Some((fns, _, _)) = of(cx, code)? else {
            continue;
        };
        for f in &fns {
            let sum = match f {
                FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
                FnVal::Item(g, _) => cx.sums.get(*g).ok(),
                FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
                | FnVal::Unknown => None,
            };
            for r in sum.iter().flat_map(|s| &s.runs) {
                if !r.capture && r.param == v.arg {
                    for &t in &r.how.tasks {
                        if !out.contains(&t) {
                            out.push(t);
                        }
                    }
                }
            }
        }
    }
    out.sort_unstable();
    Ok(())
}

/// The places `over` of σ `sigma` (`Run::over`). A place of a caller can be
/// each place that a local clause gives back (hole hunt round 82).
///
/// # Errors
///
/// The errors of σ.
fn over_places(
    cx: &mut Cx<'_>,
    sigma: &super::apply::Sigma,
    over: &[super::summary::IPlace],
) -> Result<Vec<PlaceId>, AlphaError> {
    let caller = |x: &super::summary::IPlace| x.root == super::summary::IRoot::Caller;
    if !over.iter().any(caller) {
        return all_iplaces(cx, sigma, over);
    }
    let own: Vec<_> = over.iter().filter(|x| !caller(x)).cloned().collect();
    let mut out = all_iplaces(cx, sigma, &own)?;
    out.push(cx.roots.caller(cx.facts));
    out.extend(cx.hx.back_sure.get(&sigma.inst).into_iter().flatten());
    out.sort();
    out.dedup();
    Ok(out)
}

/// How a callee runs the value of `run` at the same time as tasks of a scope
/// of a maker that run it (`Applied::maker_hows`), with the places of σ
/// `sigma` of the callee. The second part has the values of the interface of
/// the body that the values of `TaskHow::with` are.
///
/// # Errors
///
/// The errors of σ and of `of`.
fn maker_how(
    cx: &mut Cx<'_>,
    run: &super::summary::Run,
    runs: &[super::summary::Run],
    of: &mut RunValues<'_>,
    sigma: &super::apply::Sigma,
) -> Result<MakerHow, AlphaError> {
    let mut with = Vec::new();
    for other in runs {
        if other.result || !run.how.with.contains(&(other.param, other.capture)) {
            continue;
        }
        let Some((fns, _, _)) = of(cx, other)? else {
            continue;
        };
        with.extend(fns.iter().filter_map(|f| match f {
            FnVal::Param(i) => Some((*i, false)),
            FnVal::Capture(i) => Some((*i, true)),
            _ => None,
        }));
    }
    let how = TaskOf {
        thread: run.how.thread,
        twice: run.how.twice,
        apart: false,
        many: run.many,
        own_many: false,
        seq: run.task_seq,
        foreign: run.how.foreign,
        clause: run.how.foreign && !run.how.no_body && !run.via_only,
        with: run.how.with.clone(),
        writes: all_iplaces(cx, sigma, &run.how.writes)?,
        reads: all_iplaces(cx, sigma, &run.how.reads)?,
        waits: run.how.waits.clone(),
    };
    Ok((how, with))
}

/// Plan stage R0z R29 (a precise R-AGAIN of [`nested_how`] for two keys):
/// true if each run in `runs` of a key other than the key of run `index`
/// (the task run of the values `fns`) is a plain run that happens one time,
/// in order with the task run, of quiet closures that are not in `fns`.
/// Then the two keys do not make the task run `many`: the closure body of
/// the component checks the order of that plain run and the task, and the
/// plain run starts no task and runs no other value.
///
/// The conditions on each run `x` of another key:
/// - `x` is not a task run, not a run of a result, and not `many`, `seq`,
///   `seq_loop` or `task_seq`; it has no `after`, no `via`, no `args` and
///   no `multi`, and it is not `via_only`. Its `TaskHow` is the default.
/// - The task run has no `after` and no `with` of the parameter of `x`: the
///   plain run does not happen while the task runs (R-NBUSY keeps that form:
///   `fixes/r0znref/n16_struct_fn_call_h_bad`).
/// - Each value of `x` is a closure that is not in `fns`, and its summary
///   has no runs, no tasks, no waits, no `multi`, and performs only `Async`.
///   A run with no value (a run through a capture that holds no function
///   value) is quiet.
///
/// # Errors
///
/// The errors of `of`.
fn r29_alone(
    cx: &mut Cx<'_>,
    runs: &[super::summary::Run],
    index: usize,
    fns: &BTreeSet<FnVal>,
    of: &mut RunValues<'_>,
) -> Result<bool, AlphaError> {
    let Some(me) = runs.get(index) else {
        return Ok(false);
    };
    if !me.after.is_empty() {
        return Ok(false);
    }
    let key = (me.param, me.capture);
    for x in runs {
        if (x.param, x.capture) == key {
            continue;
        }
        let plain = !x.task
            && !x.result
            && !x.many
            && !x.seq
            && !x.seq_loop
            && !x.task_seq
            && x.after.is_empty()
            && x.via.is_empty()
            && !x.via_only
            && x.args.is_empty()
            && !x.multi
            && x.how == super::summary::TaskHow::default()
            && !me.how.with.contains(&(x.param, x.capture));
        if !plain {
            return Ok(false);
        }
        let Some((vals, _, _)) = of(cx, x)? else {
            return Ok(false);
        };
        for v in &vals {
            let FnVal::Closure(c) = v else {
                return Ok(false);
            };
            if fns.contains(v) {
                return Ok(false);
            }
            let quiet = cx.sums.closure(*c).is_ok_and(|s| {
                s.runs.is_empty()
                    && s.tasks.is_empty()
                    && s.waits.is_empty()
                    && !s.multi
                    && s.performs.iter().all(|pf| pf.effect == "Async")
            });
            if !quiet {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The number of runs of parameter `arg` in a run of a body with summary
/// `sum`, up to 2 (two or more): a run that can happen again (`Run::many`,
/// `Run::after`, two tasks at a time, the worst way of code of a caller)
/// counts 2, and so does a value of the parameter that the body gives back or
/// puts into a place (a caller can run it again).
fn arg_runs(sum: &super::summary::Summary, arg: u32) -> u32 {
    use super::summary::RetFn;
    let given = |fs: &[RetFn]| fs.contains(&RetFn::Param(arg));
    if given(&sum.ret.fns) || sum.put_fns.iter().any(|(_, fs)| given(fs)) {
        return 2;
    }
    let mut n = 0u32;
    for r in sum
        .runs
        .iter()
        .filter(|r| !r.capture && !r.result && r.param == arg)
    {
        if r.many || r.how.twice || r.how.foreign || !r.after.is_empty() {
            return 2;
        }
        n = n.saturating_add(1);
    }
    n.min(2)
}

/// The places that σ `sigma` gives to the interface places `ips`, sorted.
///
/// # Errors
///
/// The errors of σ.
fn all_iplaces(
    cx: &mut Cx<'_>,
    sigma: &super::apply::Sigma,
    ips: &[super::summary::IPlace],
) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    for ip in ips {
        out.extend(super::apply::iplaces(cx, sigma, ip)?);
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// The join of the places of each position of two runs (`Run::by_arg`):
/// `None` if one is `None` or the numbers of positions differ.
fn join_by_arg(
    a: Option<Vec<Vec<PlaceId>>>,
    b: Option<&Vec<Vec<PlaceId>>>,
) -> Option<Vec<Vec<PlaceId>>> {
    match (a, b) {
        (Some(mut a), Some(b)) if a.len() == b.len() => {
            for (have, more) in a.iter_mut().zip(b) {
                have.extend(more.iter().copied());
                have.sort();
                have.dedup();
            }
            Some(a)
        }
        _ => None,
    }
}

/// The flags of a run of depth 1 that [`nested_how`] needs.
#[derive(Clone, Copy, Debug)]
struct NestFlags {
    /// The run can happen more than once (`Run::many`, or two values).
    many: bool,
    /// Code of a caller that gets the value can run it more than once.
    twice_via: bool,
    /// The value runs as plain code where code of a caller runs it.
    plain_via: bool,
    /// A task of a scope of a maker runs the value.
    maker: bool,
    /// The task runs while the closure changes places or runs other code
    /// (`TaskHow::writes`, `with`).
    busy: bool,
}

/// True if a parameter of type `t` gives the body no reference (R-NREF of
/// [`nested_how`]): `t` is [`ref_free`], and it has no function type, or it
/// is a function type whose result has no function type. A function value
/// holds references in its captures, so a result of a parameter that is a
/// function value can hold a reference (`mk: fn() -> fn()`;
/// `z9cbrev3/p/t18_maker_of_reader_ok` in the form of part 2 gets the
/// conservative W0301 of the direct form, a false positive).
pub(super) fn plain_param(tys: &TyTable, t: TyId) -> bool {
    if !ref_free(tys, t) {
        return false;
    }
    match tys.try_get(t) {
        Some(Ty::Fn(f)) => !crate::props::ir_has_fns(tys, f.ret),
        _ => !crate::props::ir_has_fns(tys, t),
    }
}

/// The body of the function item that run node `r` calls, if it has one.
fn callee_body(p: &Program, r: Run0<'_>) -> Option<BodyId> {
    let t = &p.body(r.body)?.blocks.get(r.block.index())?.term.kind;
    match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => p.fns.get(f.index())?.body,
        _ => None,
    }
}

/// True if a value of type `t` of a local can give the body no reference
/// (R-NREF of [`nested_how`]): [`plain_param`], a task handle (`Task<T>`) of
/// such a `T`, or a function type whose parameters and result are such types
/// and whose result has no function type (a closure that gives back the task
/// of its scope).
fn plain_local(tys: &TyTable, t: TyId) -> bool {
    if plain_param(tys, t) {
        return true;
    }
    match tys.try_get(t) {
        Some(Ty::Adt(a, args)) => {
            tys.adts()
                .get(a.index())
                .is_some_and(|d| d.lang == Some(weft_ir::ty::Lang::Task))
                && args.iter().all(|&x| plain_param(tys, x))
        }
        Some(Ty::Fn(f)) => {
            !crate::props::ir_has_fns(tys, f.ret)
                && f.params.iter().chain([&f.ret]).all(|&x| {
                    plain_param(tys, x)
                        || matches!(tys.try_get(x), Some(Ty::Adt(a, args))
                            if tys.adts().get(a.index()).is_some_and(|d| d.lang == Some(weft_ir::ty::Lang::Task))
                                && args.iter().all(|&y| plain_param(tys, y)))
                })
        }
        _ => false,
    }
}

/// True if each local of body `root` and of each body inside it has a type
/// that gives the body no reference ([`plain_local`]): R-NREF of
/// [`nested_how`] for the locals (review round 2 of Z9c-C, B1: an `rc` handle
/// that the result of an operation or of a call gives the body). The locals
/// that name a local of another body (the environment of a closure, an upvar
/// local) and the locals of the runtime (a scope, a task result, a
/// capability, a continuation) do not count: the local that they name counts
/// where it is.
fn plain_bodies(p: &Program, tys: &TyTable, root: BodyId) -> bool {
    use crate::factgen::instantiate::inner_bodies;
    let mut bodies = vec![root];
    bodies.extend(inner_bodies(p, root));
    bodies.into_iter().all(|b| {
        p.body(b).is_some_and(|bd| {
            bd.locals.iter().all(|d| {
                matches!(
                    d.kind,
                    weft_ir::LocalKind::Env
                        | weft_ir::LocalKind::Upvar(_)
                        | weft_ir::LocalKind::ScopeCap
                        | weft_ir::LocalKind::TaskResult(_)
                        | weft_ir::LocalKind::Cap(_)
                        | weft_ir::LocalKind::Kont(_)
                ) || plain_local(tys, d.ty)
            })
        })
    })
}

/// True if type `t` can hold no reference, no `rc` handle and no function
/// value: [`ref_free`], with no function type in it (plan stage R0z NREF).
fn data_only(tys: &TyTable, t: TyId) -> bool {
    ref_free(tys, t) && !crate::props::ir_has_fns(tys, t)
}

/// The type of the local that capture `cap` of a closure made in body
/// `maker` copies (the whole local, not the place of the capture).
fn capture_local_ty(p: &Program, maker: BodyId, cap: &weft_ir::Capture) -> Option<TyId> {
    p.body(maker)?
        .locals
        .get(cap.source.local.index())
        .map(|d| d.ty)
}

/// True if each call of body `root` and of each body inside it that can run
/// a function value of its arguments as a task gets no reference and no
/// `rc` handle (R-NKINNER of [`known_refs`], plan stage R0z NREF).
///
/// A call can run an argument as a task if its callee is a function item
/// whose summary has a task entry in its part `runs`
/// (`factgen::frames::task_runs`; a summary that is not there counts), or
/// if its callee is a function value and an argument can hold a function
/// value (`factgen::frames::value_task_args`). An item callee must have a
/// [`ref_free`] type for each operand and for its destination, and plain
/// locals ([`plain_bodies`]). A function-value callee of such a call is
/// always refused (review round 1 of NREF): its body and its captures can
/// hold a loan across its task of the value (`let k = |f: fn()| { let r =
/// &v[0]; scope { s => s.spawn(f); () }; print(r) }; k(h)`), and the value
/// can be a closure that a callee made or a value of a field.
///
/// The facts have no check for a callee that holds a reference from an
/// argument or from its own frame across its task of the value, or that uses
/// an `rc` handle of an argument while the task runs (issue #78; the direct
/// form and the form in a closure that the body calls are holes of main).
/// In the nested form main holds these programs in the fallback.
fn inner_task_calls_plain(cx: &mut Cx<'_>, root: BodyId) -> Result<bool, AlphaError> {
    use crate::factgen::frames::{task_runs, value_task_args};
    use crate::factgen::instantiate::inner_bodies;
    let p = cx.p;
    let mut bodies = vec![root];
    bodies.extend(inner_bodies(p, root));
    for b in bodies {
        let Some(bd) = p.body(b) else {
            return Ok(false);
        };
        for blk in &bd.blocks {
            let TermKind::Call {
                callee, args, dest, ..
            } = &blk.term.kind
            else {
                continue;
            };
            let (tasks, item_body) = match callee {
                weft_ir::Callee::Fn(f, _) => (
                    cx.sums
                        .get(*f)
                        .map_or(true, |s| task_runs(s).next().is_some()),
                    p.fns.get(f.index()).and_then(|d| d.body),
                ),
                weft_ir::Callee::Value(_) => {
                    (!value_task_args(p, cx.tys, b, args).is_empty(), None)
                }
            };
            if !tasks {
                continue;
            }
            if matches!(callee, weft_ir::Callee::Value(_)) {
                return Ok(false);
            }
            for op in args {
                if let Operand::Copy(q) | Operand::Move(q) = op {
                    let t = place_ty(cx, b, q)?;
                    if !ref_free(cx.tys, t) {
                        return Ok(false);
                    }
                }
            }
            let t = place_ty(cx, b, dest)?;
            if !ref_free(cx.tys, t) {
                return Ok(false);
            }
            if item_body.is_some_and(|ib| !plain_bodies(p, cx.tys, ib)) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The narrow form of R-NREF for the locals of the body (plan stage R0z
/// NREF): the body of run node `r` has a local that can hold a reference or
/// an `rc` handle ([`plain_bodies`] is false), and the nested slot can
/// still have full facts. The value `one` is a value that the run node
/// knows, from capture `run.param` of closure `closure`: its apps have the
/// places of the body, at the start node of the slot. A parameter of the
/// body and a value of the callee keep the rule of [`plain_bodies`]: the
/// body does not know their footprint (issue #78).
///
/// `false` (the node keeps [`NESTED_TASK_RUN`], the rule of main) for each
/// of these:
///
/// - R-NKARG: the terminator of the node is not a call, or an operand or
///   the destination of the call does not have a [`ref_free`] type. The
///   alias rule W0312 does not see the changes of a slot task (issue #78).
/// - R-NKMOVE: the capture that holds the value is a `ByMove` capture (as
///   R-VMOVE of [`capture_slots`]).
/// - R-NKUSE: another capture of the closure copies a local whose type can
///   hold a reference, an `rc` handle or a function value ([`data_only`]).
///   The code of the closure is at the `Ret` node of the call, after the
///   late slot nodes. A loan that the closure uses only before its task
///   starts would be used after the changes of the task: a false W0301
///   (`weft-work/nref/review/n_fp1_g_uses_before_ok`).
/// - R-NKVAL: a capture of the value copies a local whose type can hold a
///   reference, an `rc` handle or a function value. So the footprint of the
///   captures of the task is in cells of locals of the body.
/// - R-NKINNER: a call in the body of the closure, in the body of the
///   value, or in a body inside them can run a function value of its
///   arguments as a task, and its callee is a function value, or it gets a
///   reference or an `rc` handle, or its item callee has a local that is not
///   plain ([`inner_task_calls_plain`]).
///
/// [`nested_slots`] has the two rules that need the apps of the node
/// (R-NKIFACE, R-NKSTORE: [`known_refs_apps`]).
///
/// # Errors
///
/// The errors of α.
fn known_refs(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    closure: weft_ir::ClosureId,
    run: &super::summary::Run,
    one: &FnVal,
) -> Result<bool, AlphaError> {
    let p = cx.p;
    if !run.capture {
        return Ok(false);
    }
    // The body of the value, if it has one.
    let value_body = match one {
        FnVal::Closure(c) | FnVal::Made(c, _) => {
            let Some(d) = p.closures.get(c.index()) else {
                return Ok(false);
            };
            // R-NKVAL.
            let plain = d
                .captures
                .iter()
                .all(|cap| capture_local_ty(p, d.maker, cap).is_some_and(|t| data_only(cx.tys, t)));
            if !plain {
                return Ok(false);
            }
            Some(d.body)
        }
        FnVal::Item(f, _) => p.fns.get(f.index()).and_then(|d| d.body),
        FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => return Ok(false),
    };
    // R-NKARG.
    let term = p
        .body(r.body)
        .and_then(|b| b.blocks.get(r.block.index()))
        .map(|b| &b.term.kind);
    let Some(TermKind::Call { args, dest, .. }) = term else {
        return Ok(false);
    };
    for op in args {
        if let Operand::Copy(q) | Operand::Move(q) = op {
            let t = place_ty(cx, r.body, q)?;
            if !ref_free(cx.tys, t) {
                return Ok(false);
            }
        }
    }
    let t = place_ty(cx, r.body, dest)?;
    if !ref_free(cx.tys, t) {
        return Ok(false);
    }
    // R-NKMOVE, R-NKUSE.
    let Some(decl) = p.closures.get(closure.index()) else {
        return Ok(false);
    };
    for (k, cap) in decl.captures.iter().enumerate() {
        if u32::try_from(k).is_ok_and(|k| k == run.param) {
            if cap.mode == weft_ir::CaptureMode::ByMove {
                return Ok(false);
            }
        } else if !capture_local_ty(p, decl.maker, cap).is_some_and(|t| data_only(cx.tys, t)) {
            return Ok(false);
        }
    }
    // R-NKINNER.
    if !inner_task_calls_plain(cx, decl.body)? {
        return Ok(false);
    }
    if let Some(vb) = value_body {
        if !inner_task_calls_plain(cx, vb)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The rules of the narrow form of R-NREF that need the apps `apps` of the
/// run node in body `body` ([`known_refs`], plan stage R0z NREF). `true` if
/// each local of the body is plain (the rule of main: no rule is new for
/// that node). Else `false` for each of these:
///
/// - R-NKIFACE (as R-VIFACE of [`capture_slots`]): an app of the node is a
///   value of the interface of the body (`Applied::run`), or a run of a
///   capture reaches one (`Applied::cap_reach`; it is empty for the apps of
///   depth 1, so `Applied::run` does the work). R-NKUSE and R-NKVAL refuse
///   each such value first: this rule is a guard behind them.
/// - R-NKSTORE (the third rule of R-VSTORE): an app gives a captured local a
///   whole new value whose type can hold a reference, an `rc` handle or a
///   function value (`Applied::rebinds`; the facts apply it at `Ret`, after
///   the late slot nodes, issue #104). R-NSTORE of [`nested_slots`] has the
///   stores and the function values. R-NKUSE refuses each such capture
///   first: this rule is a guard behind it
///   (`tests/gate/probes/fixes/r0znref/n01_store_capture_bad`).
fn known_refs_apps(cx: &Cx<'_>, body: BodyId, apps: &[Applied]) -> bool {
    if plain_bodies(cx.p, cx.tys, body) {
        return true;
    }
    apps.iter().all(|a| {
        a.run.is_none()
            && a.cap_reach.is_empty()
            && a.rebinds.iter().all(|(k, _)| {
                cx.p.bodies
                    .get(k.0.index())
                    .and_then(|b| b.locals.get(k.1.index()))
                    .is_some_and(|d| data_only(cx.tys, d.ty))
            })
    })
}

/// What the capture of the closure of a nested slot copies (R-NONE of
/// [`nested_how`]).
#[derive(Clone, Copy, Debug)]
pub(super) enum FlowSrc {
    /// The local of parameter `i` of the body (part 2 of the design of Z9c).
    Param(u32),
    /// A local of the body that is not a parameter (part 3, a value that the
    /// run node knows). With `Some(c)`, the local gets its value one time,
    /// from the literal of closure `c`, and from no other statement or
    /// terminator (R-NONCE: the move of a `once` value reaches the facts).
    Local(Option<weft_ir::ClosureId>),
}

/// True if the value goes only into the capture `capture` of closure
/// `closure`, and the value of the closure only into one operand (R-NONE of
/// [`nested_how`]; review rounds 1 and 2 of Z9c-C, F1, B2, B3). The closure
/// is made in `body`; the capture copies the local of the value itself (no
/// alias, `src`); that local has one read in `body` (the capture) and no read
/// in a body inside `body` that is not a closure body; and the local that
/// holds the closure has one read (the run node) and no read in such a body.
/// So no copy, no field, no result and no argument holds the value: the run
/// of the slot is its only run. A value at two nodes on exclusive paths gave
/// two runs, and a `once` value then got a false W0502 at the caller (`k05`;
/// through an alias, `r04`), and an alias that the body gives back hid a
/// second run (a lost W0502, `r13`). With no capture (`None`: a value that
/// the callee gives to the closure, part 3), only the local of the closure
/// counts.
pub(super) fn one_flow(
    p: &Program,
    body: BodyId,
    closure: weft_ir::ClosureId,
    capture: Option<(u32, FlowSrc)>,
) -> bool {
    use crate::factgen::instantiate::{body_places, cell_of, inner_bodies, local_reads};
    let (Some(decl), Some(b)) = (p.closures.get(closure.index()), p.body(body)) else {
        return false;
    };
    if decl.maker != body {
        return false;
    }
    let mut locals = Vec::new();
    if let Some((capture, from)) = capture {
        let Some(cap) = decl.captures.get(capture as usize) else {
            return false;
        };
        if !cap.source.proj.is_empty() {
            return false;
        }
        let src = cap.source.local;
        let kind = b.local_kind(src);
        let ok = match from {
            FlowSrc::Param(i) => kind == Some(weft_ir::LocalKind::Param(i)),
            FlowSrc::Local(lit) => {
                matches!(
                    kind,
                    Some(weft_ir::LocalKind::User | weft_ir::LocalKind::Temp(_))
                ) && lit.is_none_or(|c| literal_only(b, src, c))
            }
        };
        if !ok {
            return false;
        }
        locals.push(src);
    }
    // The local that the closure goes into.
    let mut made = Vec::new();
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let weft_ir::StmtKind::Assign(
                q,
                weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _),
            ) = &st.kind
            {
                if *c == closure {
                    made.push(q.clone());
                }
            }
        }
    }
    let [dest] = made.as_slice() else {
        return false;
    };
    if !dest.proj.is_empty() {
        return false;
    }
    locals.push(dest.local);
    let inner: Vec<BodyId> = inner_bodies(p, body)
        .into_iter()
        .filter(|&x| {
            let mut at = Some(x);
            for _ in 0..=p.bodies.len() {
                match at {
                    Some(y) if y == body => return true,
                    Some(y) => match p.body(y) {
                        Some(yb) if matches!(yb.kind, weft_ir::BodyKind::Closure(_)) => {
                            return false
                        }
                        Some(yb) => at = yb.parent,
                        None => return false,
                    },
                    None => return false,
                }
            }
            false
        })
        .collect();
    locals.into_iter().all(|l| {
        local_reads(b, l) == 1
            && inner.iter().all(|&x| {
                p.body(x).is_none_or(|xb| {
                    body_places(xb)
                        .iter()
                        .all(|q| cell_of(p, x, q) != Some((body, l)))
                })
            })
    })
}

/// True if local `l` of body `b` gets a value one time, from the literal of
/// closure `c` into the whole local, and from no other statement or
/// terminator (R-NONCE of [`nested_how`]).
fn literal_only(b: &weft_ir::Body, l: weft_ir::LocalId, c: weft_ir::ClosureId) -> bool {
    let mut lits = 0usize;
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let weft_ir::StmtKind::Assign(q, rv) = &st.kind {
                if q.local != l {
                    continue;
                }
                match rv {
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(x), _)
                        if *x == c && q.is_local() =>
                    {
                        lits += 1;
                    }
                    _ => return false,
                }
            }
        }
        if blk.term.kind.dest().is_some_and(|q| q.local == l) {
            return false;
        }
    }
    lits == 1
}

/// True if the summary of the value `fv` that the run node knows is quiet
/// enough for a nested slot (R-NKNOWN of [`nested_how`], plan stage R0z
/// Z9d): it runs no function value (part `runs`: no value of the interface
/// of the body and no other value goes into the task), starts no task in a
/// scope of a maker (part `tasks`), performs only operations of `Async`,
/// waits at none, resumes at most once, and puts no reference, no function
/// value and no new whole value into a place of the caller (parts `stores`,
/// `puts`, `put_fns`, `rebinds`: the facts apply them at `Ret`, after the
/// late slot nodes, issue #104). A summary that pins its task (`pins`) is
/// not quiet either.
fn quiet_value(cx: &Cx<'_>, fv: &FnVal) -> bool {
    let sum = match fv {
        FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok(),
        FnVal::Item(f, _) => cx.sums.get(*f).ok(),
        _ => None,
    };
    sum.is_some_and(|s| {
        s.runs.is_empty()
            && !s.unknown_runs
            && s.tasks.is_empty()
            && s.performs.iter().all(|pf| pf.effect == "Async")
            && s.waits.is_empty()
            && !s.multi
            && !s.unknown_multi
            && s.stores.is_empty()
            && s.puts.is_empty()
            && s.put_fns.is_empty()
            && s.rebinds.is_empty()
            && !s.pins
    })
}

/// The nested slot of a run of depth 1 at run node `r` (plan stage R0z
/// Z9c-C, part 2, F18): the callee runs a closure of the component as plain
/// code (`nest`), and the closure runs the values `fns` as a task (`run`,
/// in the terms of σ `sigma` of the closure). The task ends before the
/// closure returns, so it gets a slot at the late slot nodes of `r`, and
/// the summary of the body gets the how of the window of the slot. The
/// result is the key and how the slot runs the value: the how of the task
/// in the closure, joined with the places of the tasks of the callee that
/// run while the callee runs the closure (`weft_verified::tasks::compose`,
/// proof P1).
///
/// The value is a parameter of the body (part 2), a value that the run node
/// knows (plan stage R0z Z9d, part 3: a closure, a closure that a callee
/// made, an item), or a value that the callee gives to the closure as a
/// parameter (part 3: `FnVal::Unknown`, code of the callee). The apps of a
/// value that the node knows have places: they go to the slot with its key
/// (not to `Ret`), so the footprint of the task is at the start nodes, and
/// the tasks of the body that are active at the node conflict with it. A
/// value of the callee has the places of the run of the closure (the places
/// that the callee gives to the closure, `Nest::args`): the worst way of
/// code of a caller at the slot. The closure body of the component also has
/// the spawn of a value that the node knows, with its footprint: that view
/// checks the code of the closure, and it gives no run to the summary of the
/// body (the task runs of a closure component do not go into the summary).
/// So the summary has one view of the task: the slot.
///
/// `None` (the rule of main: the node notes [`NESTED_TASK_RUN`]) for each of
/// these:
///
/// - R-OUTER-TASK: the callee runs the value as a task, or only gives it to
///   code of a caller, or the value is not a closure of the component.
/// - R-AGAIN: the callee can run the closure more than once (`many`,
///   `seq`, `after`, two values, a run around it), or the closure can run
///   the value more than once (`many`, `seq`, `after`, `task_seq`,
///   `twice`, code of a caller that runs it again).
/// - R-MAKER: a task of a scope of a maker runs the value
///   (`TaskHow::tasks`), or the closure starts a task in a scope of a maker
///   (part `tasks` of the closure).
/// - R-NITEM: more than one value, a value that is not of a form above (a
///   result of a parameter, a capture), or the body is not the body of a
///   function item (a closure body, a body inside the item).
/// - R-NKNOWN (part 3): a value that the node knows runs a function value
///   (part `runs`: also a value of the interface of the body, whose run
///   would need the R-NONE rule through two closures), starts a task in a
///   scope of a maker, performs an operation of an effect other than
///   `Async`, waits, resumes more than once, pins its task, or puts a
///   reference, a function value or a new whole value into a place of the
///   caller ([`quiet_value`]).
/// - R-NONCE (part 3): a `once` value that the node knows whose move does
///   not reach the facts: the local that the closure captures gets the
///   value from another statement than the literal of the closure (a field,
///   an element of a container, a result), or the value is a closure that a
///   callee made ([`literal_only`]).
/// - R-NUNKNOWN (part 3): a value of the callee that the closure gets as a
///   capture, or whose task runs with no change and no other code of the
///   closure (not `busy`: the path of main, no note).
/// - R-NREF: a parameter of the item can give the body a reference
///   ([`plain_param`]). A reference that the body holds across the node can
///   point into a place that the task changes, and the alias rule W0312
///   does not see the writes of a slot task (issue #78; the direct form
///   `z9cc/p/d02` to `d05` is a hole of main). Also a local of the body, of
///   the callee, or of a body inside them that can hold a reference or an
///   `rc` handle ([`plain_bodies`]: the result of an operation or of a call
///   can give one, review round 2 of Z9c-C, B1), and a callee with a task
///   that writes or reads a mapped place while it runs the closure (the
///   places of `Run::during`). Plan stage R0z NREF: a local of the body
///   (not of the callee) can hold a reference or an `rc` handle if the
///   value is a value that the run node knows from a capture of the closure
///   and the narrow rule of [`known_refs`] holds (R-NKARG, R-NKMOVE,
///   R-NKUSE, R-NKVAL, R-NKINNER; [`known_refs_apps`] in [`nested_slots`]
///   has R-NKIFACE and R-NKSTORE). A parameter of the body and a value of
///   the callee keep the full rule.
/// - R-NONE: the value goes into more than the one capture of the closure, or
///   the closure into more than the one operand of the node ([`one_flow`]).
///   A value that the node knows must come from a local of the body (not a
///   parameter); a value of the callee comes from no capture.
/// - R-NBUSY: the task is on another thread, it is code of a caller
///   (`foreign`, no body), the closure runs another value while the task
///   runs (`TaskHow::with`), the run has places (`Run::args`), or the
///   closure performs an operation of an effect other than `Async` (the
///   scope and the spawn), waits at one, or resumes more than once (parts
///   `performs`, `waits`, `multi`): a clause of a handler of a caller can
///   run while the task runs. `Async` is no wait point of the part
///   `waits` either (`tasks::waits_of`).
fn nested_how(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (run, index): (&super::summary::Run, usize),
    fns: &BTreeSet<FnVal>,
    sigma: &super::apply::Sigma,
    flags: NestFlags,
    nest: Option<&Nest>,
) -> Result<Option<(SlotKey, TaskOf)>, AlphaError> {
    use weft_verified::tasks::{compose, SlotHow};
    // R-OUTER-TASK, R-AGAIN of the callee.
    let Some(nest) = nest else {
        return Ok(None);
    };
    let (Some(closure), true) = (nest.closure, nest.plain_once) else {
        return Ok(None);
    };
    // R-NITEM: one value, in the root body of a function item.
    let [one] = fns.iter().collect::<Vec<_>>()[..] else {
        return Ok(None);
    };
    let item = cx.p.body(r.body).and_then(|b| match b.kind {
        weft_ir::BodyKind::Fn(f) => cx.p.fns.get(f.index()),
        _ => None,
    });
    let Some(item) = item else {
        return Ok(None);
    };
    // R-NREF.
    if !item.params.iter().all(|&t| plain_param(cx.tys, t)) {
        return Ok(None);
    }
    // R-NREF for the locals of the callee, and the tasks of the callee.
    let callee_body = callee_body(cx.p, r);
    if callee_body.is_some_and(|cb| !plain_bodies(cx.p, cx.tys, cb))
        || !nest.during_writes.is_empty()
        || !nest.during_reads.is_empty()
    {
        return Ok(None);
    }
    // R-NREF for the locals of the body: each one is plain (the rule of
    // plan stage R0z Z9c-C), or the value is a value that the run node
    // knows and the narrow rule holds ([`known_refs`], plan stage R0z NREF).
    let narrow = !plain_bodies(cx.p, cx.tys, r.body);
    if narrow && !known_refs(cx, r, closure, run, one)? {
        return Ok(None);
    }
    // R-NONE, and the forms of the value (part 2: a parameter of the body;
    // part 3, plan stage R0z Z9d: a value that the run node knows, or a
    // value that the callee gives to the closure).
    let flow = match one {
        FnVal::Param(i) => {
            run.capture && one_flow(cx.p, r.body, closure, Some((run.param, FlowSrc::Param(*i))))
        }
        FnVal::Closure(_) | FnVal::Made(_, _) | FnVal::Item(..) => {
            // R-NONCE: a `once` value moves where the closure runs only if
            // the local that the closure captures holds its literal.
            let lit = match one {
                FnVal::Closure(c) if once_value(cx.p, one) => Some(Some(*c)),
                _ if once_value(cx.p, one) => None,
                _ => Some(None),
            };
            run.capture
                && quiet_value(cx, one)
                && lit.is_some_and(|lit| {
                    one_flow(
                        cx.p,
                        r.body,
                        closure,
                        Some((run.param, FlowSrc::Local(lit))),
                    )
                })
        }
        // A value of a parameter of the closure: the callee gives it (code of
        // the callee, the worst way with the places of the run of the
        // closure). Only a run that changes places or runs other code while
        // the task runs (`busy`) comes here: else the run takes the path of
        // main (no note).
        FnVal::Unknown => flags.busy && !run.capture && one_flow(cx.p, r.body, closure, None),
        FnVal::ParamResult(_) | FnVal::Capture(_) | FnVal::CaptureResult(_) => false,
    };
    if !flow {
        return Ok(None);
    }
    // R-AGAIN, R-MAKER, R-NBUSY of the closure.
    let h = &run.how;
    let again = flags.many
        || run.seq
        || run.seq_loop
        || run.task_seq
        || !run.after.is_empty()
        || h.twice
        || flags.twice_via;
    let other = h.foreign
        || h.no_body
        || h.thread
        || !h.with.is_empty()
        || !h.tasks.is_empty()
        || flags.maker
        || flags.plain_via
        || run.via_only
        || !run.via.is_empty()
        || run.result
        || !run.args.is_empty();
    if again || other {
        return Ok(None);
    }
    let quiet = cx.sums.closure(closure).is_ok_and(|s| {
        s.tasks.is_empty()
            && s.performs.iter().all(|pf| pf.effect == "Async")
            && s.waits.is_empty()
            && !s.multi
    });
    if !quiet {
        return Ok(None);
    }
    let ids = |v: Vec<PlaceId>| -> Vec<u32> { v.into_iter().map(|q| q.0).collect() };
    // The code of the closure that runs with the task (`TaskHow::writes`,
    // `reads`) goes to the node of that code in the slot. For a value that
    // the run node knows, the closure body of the component checks that code
    // with the task (the spawn there has the footprint of the value), so the
    // slot leaves it out: one view of the code, one diagnostic (question Q6
    // of the design review of Z9c). A parameter of the body or a value of
    // the callee has no footprint in the closure body.
    let known = matches!(one, FnVal::Closure(_) | FnVal::Made(_, _) | FnVal::Item(..));
    let inner = if known {
        SlotHow::default()
    } else {
        SlotHow {
            writes: ids(all_iplaces(cx, sigma, &h.writes)?),
            reads: ids(all_iplaces(cx, sigma, &h.reads)?),
            ..SlotHow::default()
        }
    };
    let outer = SlotHow {
        writes: ids(nest.during_writes.clone()),
        reads: ids(nest.during_reads.clone()),
        ..SlotHow::default()
    };
    let how = compose(&inner, &outer);
    let key = SlotKey::Nested {
        outer: nest.outer,
        closure,
        inner: u32::try_from(index).unwrap_or(u32::MAX),
    };
    // The narrow rule of plan stage R0z NREF gave the slot: the node notes
    // the marker of R-NKALONE. The program is in scope only if it has no
    // other reason, and then the check tests that the old pipeline agrees
    // when the facts find no error (R-NKAGREE, `factgen::Pending::markers_only`).
    if narrow {
        super::clause::note_pending(crate::factgen::Unsupported {
            group: crate::irbuild::scope::Group::C,
            reason: super::clause::NREF_FORM.to_string(),
        });
    }
    Ok(Some((
        key,
        TaskOf {
            thread: how.thread,
            twice: how.twice,
            apart: false,
            many: how.many,
            own_many: how.many && !how.foreign,
            seq: how.seq,
            foreign: how.foreign,
            clause: false,
            with: BTreeSet::new(),
            writes: how.writes.into_iter().map(PlaceId).collect(),
            reads: how.reads.into_iter().map(PlaceId).collect(),
            waits: BTreeSet::new(),
        },
    )))
}

/// Adds to `Applied::during_writes` and `Applied::during_reads` the places of
/// the tasks that an earlier run of the body starts in a scope of the maker
/// (`Run::follows`, `Summary::task_uses`, hole hunt round 26):
/// `let k = || { start(); f() }`. `given` has the apps of each run of `runs`.
///
/// # Errors
///
/// The errors of σ.
fn started_before(
    cx: &mut Cx<'_>,
    runs: &[super::summary::Run],
    given: &[(usize, std::ops::Range<usize>)],
    apps: &mut Apps,
) -> Result<(), AlphaError> {
    if runs.iter().all(|r| r.follows.is_empty()) {
        return Ok(());
    }
    // The places that the tasks of each run change and read.
    let mut uses: BTreeMap<(u32, bool), (Vec<PlaceId>, Vec<PlaceId>)> = BTreeMap::new();
    for (index, span) in given {
        let Some(run) = runs.get(*index) else {
            continue;
        };
        for a in apps.out.get(span.clone()).unwrap_or_default() {
            for (site, w) in &a.summary.task_uses {
                if a.summary.tasks_ended.contains(site) {
                    continue;
                }
                let have = uses.entry((run.param, run.capture)).or_default();
                have.0.extend(all_iplaces(cx, &a.sigma, &w.writes)?);
                have.1.extend(all_iplaces(cx, &a.sigma, &w.reads)?);
            }
        }
    }
    for (index, span) in given {
        let Some(run) = runs.get(*index) else {
            continue;
        };
        for (writes, reads) in run.follows.iter().filter_map(|k| uses.get(k)) {
            for a in apps.out.get_mut(span.clone()).unwrap_or_default() {
                for (have, more) in [(&mut a.during_writes, writes), (&mut a.during_reads, reads)] {
                    have.extend(more.iter().copied());
                    have.sort();
                    have.dedup();
                }
            }
        }
    }
    Ok(())
}

/// True if one run of code of a caller can run the values of `a` and `b`, two
/// other values: the body only gives them to that code (`Run::via_only`). With
/// no `Run::via` the code has no name.
fn by_one_code(a: &super::summary::Run, b: &super::summary::Run) -> bool {
    (a.param, a.capture) != (b.param, b.capture)
        && a.via_only
        && b.via_only
        && (a.via.is_empty()
            || b.via.is_empty()
            || a.via.iter().any(|x| {
                b.via
                    .iter()
                    .any(|y| (x.value, x.capture) == (y.value, y.capture))
            }))
}

/// Sets `Applied::turns`, `Applied::between` and `Applied::behind` of the apps
/// of the runs `runs`
/// of a callee (`Run::turns`, hole hunt round 26). `given` has the apps of each
/// run.
fn note_turns(
    runs: &[super::summary::Run],
    given: &[(usize, std::ops::Range<usize>)],
    apps: &mut Apps,
) {
    /// The index of a value of an interface, true for a capture.
    type Key = (u32, bool);
    if runs
        .iter()
        .all(|r| !r.seq && !r.via_only && r.turns.earlier.is_empty() && r.turns.between.is_empty())
    {
        return;
    }
    // The values of the interface of the body, and the changes, of the apps of
    // each value of the callee.
    let mut values: BTreeMap<Key, (BTreeSet<Key>, BTreeSet<PlaceId>)> = BTreeMap::new();
    for (index, span) in given {
        let Some(run) = runs.get(*index) else {
            continue;
        };
        let have = values.entry((run.param, run.capture)).or_default();
        for a in apps.out.get(span.clone()).unwrap_or_default() {
            if let Some(r) = a.run.as_ref().filter(|r| !r.result) {
                have.0.insert((r.param, r.capture));
            }
            have.1.extend(a.muts.iter().map(|x| x.0));
            have.1.extend(a.lends.iter().copied());
        }
    }
    for (index, span) in given {
        let Some(run) = runs.get(*index) else {
            continue;
        };
        // The values that the callee can run after a run of this one. With more
        // than one value in one parameter, a second run can be of another one.
        let key = (run.param, run.capture);
        // Code of a caller that gets more than one value can run them in each
        // order (hole hunt round 31, review of PR 446).
        let beside: BTreeSet<Key> = runs
            .iter()
            .filter(|r| !r.result && by_one_code(run, r))
            .map(|r| (r.param, r.capture))
            .collect();
        let behind: BTreeSet<PlaceId> = runs
            .iter()
            .filter(|r| !r.result && r.turns.earlier.contains(&key))
            .map(|r| (r.param, r.capture))
            .chain((run.seq && span.len() > 1).then_some(key))
            .chain(beside.iter().copied())
            .filter_map(|k| values.get(&k))
            .flat_map(|v| v.1.iter().copied())
            .collect();
        for a in apps.out.get_mut(span.clone()).unwrap_or_default() {
            // An app of a value that this value runs has the changes of the runs
            // in it (hole hunt round 31, review of PR 446).
            let mut all: BTreeSet<PlaceId> = a.behind.iter().copied().collect();
            all.extend(behind.iter().copied());
            a.behind = all.into_iter().collect();
            for k in run.turns.earlier.iter().chain(&beside) {
                if let Some((keys, _)) = values.get(k) {
                    a.turns.earlier.extend(keys.iter().copied());
                }
            }
            for k in run.turns.between.iter().chain(&beside) {
                if let Some((keys, places)) = values.get(k) {
                    a.turns.between.extend(keys.iter().copied());
                    a.between.extend(places.iter().copied());
                }
            }
            // One parameter or capture can hold more than one value (a struct, a
            // list): the callee can run them by turns.
            let own = a.run.as_ref().map(|r| (r.param, r.capture));
            if let (true, Some(own), Some((keys, _))) =
                (run.seq, own, values.get(&(run.param, run.capture)))
            {
                a.turns
                    .between
                    .extend(keys.iter().copied().filter(|k| *k != own));
            }
            a.between.sort();
            a.between.dedup();
        }
    }
}

/// The apps of the second run of the values `fns` of run `index` of a callee
/// that runs them two times at the same time, with separate places
/// (`TaskHow::apart`, ADR 0029 stage F4).
///
/// The places of the two runs are separate, so the second run gets no
/// places: its apps have only the places that a value reaches through its
/// captures. `None` if the node does not know that the places are separate:
/// two arguments can share memory, the callee can give the value more than
/// its summary names (a type parameter), or code that the node does not know
/// runs.
///
/// # Errors
///
/// The errors of [`apply_value`].
fn apart_apps(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (run, index): (&super::summary::Run, usize),
    (fns, src, src_body): (&BTreeSet<FnVal>, &Operand, BodyId),
    sigma: &super::apply::Sigma,
) -> Result<Option<Vec<Applied>>, AlphaError> {
    use super::summary::IRoot;
    let Some(cross) = &run.how.apart else {
        return Ok(None);
    };
    let args = |i: u32| sigma.args.get(i as usize).map_or(&[][..], Vec::as_slice);
    let apart = |a: &[PlaceId], b: &[PlaceId]| super::apart::separate(cx.facts, cx.roots, a, b);
    // The places that the callee itself uses while the value runs
    // (`TaskHow::writes`, `reads`) are separate from the places that the run
    // gets: the callee compares them if they are of one parameter or of its
    // own locals.
    let own_apart = run.args.iter().all(|a| {
        run.how
            .writes
            .iter()
            .chain(&run.how.reads)
            .all(|h| match (&a.root, &h.root) {
                (IRoot::Frame, _) | (IRoot::Param(_), IRoot::Frame) => true,
                (IRoot::Param(i), IRoot::Param(j)) => i == j || apart(args(*i), args(*j)),
                (IRoot::Param(i), IRoot::Held(j)) => {
                    let held = sigma.helds.get(*j as usize);
                    apart(args(*i), held.map_or(&[][..], Vec::as_slice))
                }
                _ => false,
            })
    });
    let separate = own_apart && cross.iter().all(|&(i, j)| apart(args(i), args(j)));
    if !separate
        || run.capture
        || run.result
        || run.how.foreign
        || !run.from.is_empty()
        || has_unknown(fns)
        || !super::apply::generic_given(cx.tys, sigma, run.param).is_empty()
    {
        return Ok(None);
    }
    let mut out = Vec::new();
    for g in fns {
        let mut apps = Apps {
            run_args: true,
            ..Apps::default()
        };
        let given = Given::Opaque(&[], run.multi);
        apply_value(cx, r, g, (src, src_body), given, None, 1, &mut apps)?;
        out.append(&mut apps.out);
    }
    if out.iter().any(|a| a.code && a.run.is_none()) {
        return Ok(None);
    }
    for a in &mut out {
        a.kind = super::apply::RunKind::Run;
        a.late = true;
        a.sealed = true;
        a.task_run = Some(index);
        a.callee_param = Some(run.param);
        if let Some(x) = a.run.as_mut() {
            x.self_via = false;
        }
    }
    Ok(Some(out))
}

/// Applies the runs `runs` of a summary with σ `sigma` at run node `r`
/// (part `runs`): each function value that the parameter or the capture
/// holds applies its summary with the places of the run (`run.args`). `of`
/// gives the values of a parameter (`false`) or of a capture (`true`).
/// `made`: the summary is of a closure that a callee made, and the value of
/// the closure holds the values of its captures (`made_held`).
///
/// # Errors
///
/// The errors of [`apply_value`].
#[allow(clippy::too_many_arguments)]
fn apply_runs(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    runs: &[super::summary::Run],
    sigma: &super::apply::Sigma,
    of: &mut RunValues<'_>,
    in_value: &dyn Fn(&super::summary::Run) -> bool,
    depth: usize,
    apps: &mut Apps,
) -> Result<RetBack, AlphaError> {
    // The places that the values of runs give back, where the body of
    // `runs` changes the result (`Run::ret_changed`, issue #156), and the
    // parameters of the body whose values the node does not know.
    let mut back = RetBack::default();
    // A body that runs two values can run them in each order: each run can
    // come after the other one. A run of a parameter and a run of its
    // result are one value and the values that it gives back: the body runs
    // the result after the run that gives it.
    let keys: BTreeSet<(u32, bool)> = runs.iter().map(|x| (x.param, x.capture)).collect();
    let two = keys.len() > 1;
    // The values that the runs of each key reach, also through the values
    // that a value runs (`Apps::reached`). The key of a run of a result of
    // a parameter is not the key of the run of the parameter (`Run::after`,
    // gap G3 of stage C1.5).
    //
    // Plan stage R0z Z10: `direct` has the values that the runs of each key
    // ask for at the next depth, and `ranges` the part of `Apps::reached`
    // that the runs of each key added. The walk through `Apps::inner` from
    // the values of `direct` reaches the same values as a walk from that
    // part of `Apps::reached`, and the memo of the walk (`Apps::reach`)
    // gives the result of each level one time.
    let mut direct: BTreeMap<super::summary::RunKey, BTreeSet<FnVal>> = BTreeMap::new();
    let mut ranges: BTreeMap<super::summary::RunKey, Vec<Part>> = BTreeMap::new();
    // The keys whose values the node does not know (gap G5 of stage C1.5):
    // they count as values that can resume more than once.
    let mut open: BTreeSet<super::summary::RunKey> = BTreeSet::new();
    // The values that each run reaches, by the index of the run.
    let mut per_run: Vec<(usize, Part, (BodyId, Operand))> = Vec::new();
    // The apps that each run gives (`Run::follows`).
    let mut given: Vec<(usize, std::ops::Range<usize>)> = Vec::new();
    via_seeds(cx, runs, of)?;
    let runs = &via_from(cx, runs, of)?;
    let mut order = RunOrder::default();
    while let Some(index) = order.next(cx, runs) {
        let Some(run) = runs.get(index) else {
            break;
        };
        let first = apps.reached.len();
        let key = (run.param, run.capture, run.result);
        let Some((mut fns, src, src_body)) = of(cx, run)? else {
            open.insert(key);
            continue;
        };
        // The values of `fns` that a run runs in place of each other: not a
        // value that only another one of them owns.
        let (values, holds_many): (BTreeSet<FnVal>, bool) = if run.result {
            (fns.clone(), false)
        } else {
            let (own, many) = own_fns(cx, src_body, r.st, &src)?;
            // A value of the interface that only a closure of the component
            // owns has its runs in the summary of the closure, as in
            // `value_out_ty` (hole hunt round 26).
            if !run.capture && !own.is_empty() && own.iter().all(|f| matches!(f, FnVal::Closure(_)))
            {
                fns.retain(|f| own.contains(f) || !is_iface(f));
            }
            (fns.intersection(&own).cloned().collect(), many)
        };
        if depth == 0 && !run.capture {
            once_to_nested(cx, r, run.param, &fns);
        }
        // A value that the callee only gives to code of a caller (the worst
        // way: a task, `TaskHow::foreign`), where the run node knows each
        // value of that code and no one of them runs the argument as a task,
        // keeps it, or gives it back: the value runs as plain code, as many
        // times as that code runs it (stage R0f, [`via_plain`]).
        let via_during = if run.task && run.how.foreign && run.via_only {
            via_plain(cx, run, runs, of)?
        } else {
            None
        };
        let plain_via = via_during.is_some();
        let via_ret = via_ret(cx, run, runs, of)?;
        let ret_changed = run.ret_changed || via_ret.0;
        let ret_read = run.ret_read || via_ret.1;
        let ret_deep = run.ret_deep || via_ret.2;
        // The effects that a local handler serves around the run of a value
        // that the callee gives to code of a caller that runs it as plain
        // code (plan stage R0z O97B, part 1).
        let via_served = if plain_via {
            via_handled(cx, run, runs, of)?
        } else {
            BTreeSet::new()
        };
        // The tasks of a scope of a maker that run the value: of the callee,
        // and of each value of the code of a caller that gets it (stage R0f).
        let mut maker_tasks = run.how.tasks.clone();
        if !run.via.is_empty() {
            via_tasks(cx, run, runs, of, &mut maker_tasks)?;
        }
        // Issue #165: a value whose tasks only its own code makes
        // (`Run::self_via`, a recursive callee), where the run node knows
        // each value of it and no one of them runs an argument as a task or
        // keeps it, runs as plain code. Its counts stay.
        let plain_self = run.task && !plain_via && run.self_via && self_plain(cx, run, of)?;
        let task = run.task && !plain_via && !plain_self;
        // A value that the callee only gives to code of a caller: can that
        // code run it more than once (stage R0e fix 3, H19)?
        let twice_via = run.via_only && via_twice(cx, run, runs, of)?;
        // A value that runs as plain code by issue #165 runs again if the
        // body runs it again on one path by its own run nodes, or if a value
        // of its code runs the argument that gets it (ONCE-a): the worst way
        // of the code made `many`, and the node knows the code.
        let twice_self = plain_self
            && (run.direct_seq || (!run.via.is_empty() && via_total(cx, run, runs, of)? > 0));
        let run_many = if plain_via {
            twice_via
        } else if plain_self {
            twice_self
        } else {
            run.many
        };
        // A run on more than one exclusive path of the callee runs the value
        // at most one time on each path (`Run::seq`, plan stage R0z Z9a).
        let run_seq = if plain_via {
            twice_via
        } else if plain_self {
            twice_self
        } else {
            run.seq
        };
        let run_seq_loop = if plain_via {
            twice_via
        } else if plain_self {
            twice_self
        } else {
            run.seq_loop
        };
        let many = run_many || two;
        // A function value that a value of the callee runs as a task (a
        // closure with a scope that spawns a value of its maker, and a callee
        // or `sim.run` runs the closure): the run node has no task nodes for
        // it, and a plain run of it loses the second run of a `once` value
        // (W0502). The old pipeline checks the program (stage R0e fix 2).
        // A run as a task of a value of a parameter of the value (`Unknown`
        // here, from `Given::Opaque`) is no new run: the callee gives that
        // value to code of a caller, so its own run of the value is the
        // worst way, a task at the task nodes of the call (stage R0f).
        //
        // A run whose task runs while the value changes or runs other code
        // (`TaskHow::writes`, `with`) stays with the old pipeline: the worst
        // way of the callee has no changes of that code (B1 of the review of
        // R0f).
        let busy = !run.how.writes.is_empty() || !run.how.with.is_empty();
        // Plan stage R0z Z9c-C, part 2: a nested slot at the run node for a
        // parameter of the body that a closure of a callee runs as a task
        // ([`nested_how`]).
        let mut nested_now = None;
        if task && depth == 1 {
            // Plan stage R0z R29: the runs of the other keys are plain runs
            // of quiet closures, in order with the task run (`r29_alone`).
            // Then the two keys do not make the run of the value `many`.
            let alone = two && !run_many && r29_alone(cx, runs, index, &fns, of)?;
            let flags = NestFlags {
                many: if alone { false } else { many },
                twice_via,
                plain_via,
                maker: !maker_tasks.is_empty(),
                busy,
            };
            if let Some(how) =
                nested_how(cx, r, (run, index), &fns, sigma, flags, apps.nest.as_ref())?
            {
                apps.nested.push(how.clone());
                nested_now = Some(how);
            }
        }
        // Issue #180: a value of a parameter that the callee only gives to
        // code of a caller, where that code is a parameter of the body too
        // (`fn z(f, h) { y(f, h) }` with `fn y(f, h) { h(|| f(..)) }`): the
        // body knows neither value. It gives `f` to `h` as a run of its own
        // (`Run::via` names `h`), as for `h(|| f(..))` in the body, and its
        // callers check the run with the values that they know. The node
        // makes no task for it.
        //
        // The same for a closure that the body runs, also through a callee
        // or as a task (`let c = || h(f); c()`, hole hunt round 26): the
        // closure gives a capture to code of a caller, and both are values
        // of the body.
        //
        // The same for a value that a closure of the callee runs, where the
        // callee gives the closure to that code (`k(|| f())`, hole hunt round
        // 38): the facts of the callee have a task for the closure, so the
        // run is not the worst way (`TaskHow::foreign`), but it has names.
        let code = run.how.foreign || !run.via.is_empty();
        let up = if task && code && run.via_only {
            // The node runs again in a loop, or a run around this one happens
            // more than once: the code gets the value again.
            let again = cx.cycles.has(r.body, r.block) || OUTER_MANY.with(std::cell::Cell::get) > 0;
            via_up(cx, run, runs, of, (&fns, again))?
        } else {
            None
        };
        // A value that the callee also runs itself (`k(f); f()`, hole hunt round
        // 38): the code of the caller keeps its names for the callers.
        let up_too = if task && !run.via_only && !run.via.is_empty() {
            via_up(cx, run, runs, of, (&fns, true))?.unwrap_or_default()
        } else if task && up.is_none() && !run.via.is_empty() {
            // The values that a closure of the body runs in that code.
            via_names(cx, run, runs, of, true)?.unwrap_or_default()
        } else {
            Vec::new()
        };
        // Plan stage R0j: the run stays a plain run of the node, and the
        // program is in scope only if the `ir` pipeline rejects it
        // (`Scope::pending`, the rule of stage R0g).
        if task
            && depth > 0
            && nested_now.is_none()
            && (up.is_none() || (busy && fns.contains(&FnVal::Unknown)))
            && fns.iter().any(|f| !matches!(f, FnVal::Unknown) || busy)
        {
            // Each value of this run runs more than once only if the run
            // does (`run_many`), or a run around it does: two runs of two
            // values (`two`) run each value once.
            if run_many || OUTER_MANY.with(std::cell::Cell::get) > 0 {
                nested_once(cx, r, &fns);
            }
            // Plan stage R0z C10: the run of the self form notes the marker
            // of R-SELF-ALONE in place of the reason of main, and its
            // parameter is re-entrant (`super::reentry`).
            match apps.self_code.as_ref() {
                Some(code) if super::reentry::self_run(Some(code), depth, run, &fns) => {
                    super::reentry::note_skip(code);
                }
                _ => super::clause::note_pending(crate::factgen::Unsupported {
                    group: crate::irbuild::scope::Group::C,
                    reason: NESTED_TASK_RUN.to_string(),
                }),
            }
        }
        if fns.is_empty() {
            open.insert(key);
        }
        let mut places = Vec::new();
        for a in &run.args {
            places.extend(super::apply::iplaces(cx, sigma, a)?);
        }
        // Code of a caller that gets a value of a type parameter (an argument,
        // or the result of a run) can run it if it is a function (`via_only`).
        // That code gives it places of its own, not places of the callee.
        let takes = !run.via_only
            || (!run.result
                && (run.capture
                    || sigma
                        .declared
                        .get(run.param as usize)
                        .is_none_or(|&t| crate::props::ir_has_fns(cx.tys, t))));
        if takes && !run.capture {
            places.extend(super::apply::generic_given(cx.tys, sigma, run.param));
        }
        // What the values of other runs give back, if the body gives it to
        // this run (`f(h())`).
        places.sort();
        let results: Vec<PlaceId> = order
            .given(index)
            .filter(|_| takes)
            .filter(|q| places.binary_search(q).is_err())
            .collect();
        places.extend(results.iter().copied());
        // A value that the callee gives to the closure of a nested slot
        // (plan stage R0z Z9d, part 3): code of the callee, with the places
        // of the run of the closure.
        if nested_now.is_some() && fns.contains(&FnVal::Unknown) {
            if let Some(n) = &apps.nest {
                places.extend(n.args.iter().copied());
            }
        }
        places.sort();
        places.dedup();
        // The other arguments of the call: the callee can keep references
        // into them across the run (`Sigma::others`).
        let mut others = Vec::new();
        // The places behind another function value that gives the callee no
        // reference (`fn co(f: fn(), h: fn())`): only that value uses them. A
        // change of such a place is an error only if it makes a reference of
        // that value invalid (`Sigma::kept`, hole hunt round 61).
        let mut behind_fns = Vec::new();
        for (i, a) in sigma.args.iter().enumerate() {
            if !run.capture && i == run.param as usize {
                continue;
            }
            let quiet = sigma
                .declared
                .get(i)
                .is_some_and(|&t| gives_no_refs(cx.tys, t));
            if quiet {
                behind_fns.extend(sigma.values.get(i).into_iter().flatten().copied());
                behind_fns.extend(sigma.helds.get(i).into_iter().flatten().copied());
                behind_fns.extend(sigma.deps.get(i).into_iter().flatten().copied());
                continue;
            }
            let given = if a.is_empty() {
                sigma.values.get(i).map_or(&[][..], Vec::as_slice)
            } else {
                a.as_slice()
            };
            others.extend(given.iter().copied());
            others.extend(sigma.helds.get(i).into_iter().flatten().copied());
            // A new value of a handle on the way to the argument can free
            // the object that the argument points into (ADR 0003).
            others.extend(sigma.deps.get(i).into_iter().flatten().copied());
        }
        // A result holds what the body gave to the run that gave it: the body
        // knows that (`let q = m(s); q()`), so a change of such a place
        // through the result is no change of another argument.
        let mut known = Vec::new();
        if run.result {
            for x in runs
                .iter()
                .filter(|x| (x.param, x.capture) == (run.param, run.capture))
            {
                let held = x.held_by_arg.iter().flatten().flatten();
                for a in x.args.iter().chain(held) {
                    known.extend(super::apply::iplaces(cx, sigma, a)?);
                }
            }
            others.retain(|q| {
                !known
                    .iter()
                    .any(|k| super::apply::at_or_below(cx.facts, *q, *k))
            });
        }
        others.sort();
        others.dedup();
        // The places that a reference of the callee keeps across the run
        // (`Run::kept`, stage ALIASRUN): the value must not change them so
        // that the reference becomes invalid (W0312).
        let mut kept = super::apply::kept_places(cx, sigma, &run.kept)?;
        kept.extend(behind_fns);
        kept.sort();
        kept.dedup();
        // The places that are gone at the run (`Run::lost`).
        let lost = all_iplaces(cx, sigma, &run.lost)?;
        // The places of each position of the run, at the caller.
        let by_arg: Option<Vec<Vec<PlaceId>>> = match &run.by_arg {
            Some(ps) => Some(
                ps.iter()
                    .map(|p| all_iplaces(cx, sigma, p))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            None => None,
        };
        let twins = super::apply::twins(cx, sigma, run)?;
        // The places behind each position of the run, at the caller (issue
        // #157): `Held(i)` of the value.
        let held_by: Option<Vec<Vec<PlaceId>>> = match &run.held_by_arg {
            Some(ps) => Some(
                ps.iter()
                    .map(|p| all_iplaces(cx, sigma, p))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            None => None,
        };
        // The places of the tasks of the callee that run while it runs the
        // value (`Run::during`, stage R0e fix, OR7).
        // A value that runs as plain code where code of a caller runs it runs
        // while the tasks of the callee run that code (`Run::during` of it).
        let during = via_during.as_ref().unwrap_or(&run.during);
        let during_writes = all_iplaces(cx, sigma, &during.writes)?;
        let during_reads = all_iplaces(cx, sigma, &during.reads)?;
        // The places that the callee accesses after the run (`Run::rest`).
        let rest_writes = all_iplaces(cx, sigma, &run.rest.writes)?;
        let rest_reads = all_iplaces(cx, sigma, &run.rest.reads)?;
        let given_writes = all_iplaces(cx, sigma, &run.given.writes)?;
        let given_reads = all_iplaces(cx, sigma, &run.given.reads)?;
        let over = over_places(cx, sigma, &run.over)?;
        let later = all_iplaces(cx, sigma, &run.later)?;
        // A value that the callee only gives to code of a caller that the
        // run node knows runs as that code runs it: two tasks at one time if
        // a value of the code runs the argument so (stage R0f).
        let code_twice = run.via_only && run.how.foreign && via_code_twice(cx, run, runs, of)?;
        // The callee runs the value more than once on one path by its own
        // run nodes, or runs it and gives it to code of a caller that runs it
        // too (ONCE-a of the R0z hole report: `fn y(f: fn(fn())) { f(|| f(..)) }`).
        // A function with no body has the worst way, which its `many` says.
        let own_many = !run.via_only
            && !run.how.no_body
            && (run.direct_seq || (!run.via.is_empty() && via_total(cx, run, runs, of)? > 0));
        // Two runs at the same time that get separate places (ADR 0029,
        // stage F4): the places of a second run with no argument.
        let caps_only = if task
            && depth == 0
            && up.is_none()
            && !code_twice
            && !plain_via
            && results.is_empty()
        {
            apart_apps(cx, r, (run, index), (&fns, &src, src_body), sigma)?
        } else {
            None
        };
        // A value that the node does not know stays a task of the node.
        let open_task = |g: &FnVal| up.is_none() || matches!(g, FnVal::Unknown);
        let task_how = if task && depth == 0 && fns.iter().any(open_task) {
            Some(TaskOf {
                thread: run.how.thread,
                twice: run.how.twice || code_twice,
                apart: caps_only.is_some(),
                many: run.many,
                own_many,
                seq: run.task_seq,
                foreign: run.how.foreign,
                clause: run.how.foreign && !run.how.no_body && !run.via_only,
                with: run.how.with.clone(),
                writes: all_iplaces(cx, sigma, &run.how.writes)?,
                reads: all_iplaces(cx, sigma, &run.how.reads)?,
                waits: run.how.waits.clone(),
            })
        } else {
            None
        };
        if let Some(more) = caps_only {
            apps.caps_only.extend(more);
        }
        let maker_how = if maker_tasks.is_empty() {
            None
        } else {
            Some(maker_how(cx, run, runs, of, sigma)?)
        };
        let env: Vec<PlaceId> = sigma
            .cap_helds
            .iter()
            .chain(&sigma.cap_deeps)
            .flatten()
            .chain(&sigma.env)
            .copied()
            .collect();
        // A run in a task, or while a task runs, has a lane of its own. The
        // runs inside a value stay in the lane of the value.
        let outer_lane = apps.lane;
        if outer_lane.is_none() && (task || !during_writes.is_empty() || !during_reads.is_empty()) {
            apps.lane = Some(index);
        }
        let mut starts = Vec::new();
        for g in &fns {
            // A run of a result: a closure that it runs holds what the earlier
            // runs of the value gave back (hole hunt round 30).
            let holds = if matches!(
                g,
                FnVal::Made(..) | FnVal::ParamResult(_) | FnVal::CaptureResult(_)
            ) {
                let mut more = order.holds(index);
                let refs = operand(cx, src_body, r.st, &src)?.flat().refs;
                more.0.extend(apps.also_holds(g, &refs));
                apps.holds_of(cx.facts, g, &more)
            } else {
                HoldsKey::default()
            };
            let r = Run0 {
                holds: super::apply::Holds {
                    refs: &holds.0,
                    deep: &holds.1,
                },
                ..r
            };
            // A foreign function, or code of a caller that gets the value
            // (`Run::via_only`), that runs a value on another thread: the
            // value applies at the task nodes of the call, in the worst way
            // (`TaskHow::foreign`, stage R0f), also a value that changes
            // places or holds a nonportable value. A task of the callee that
            // its facts do not describe (a task in a clause) gets a note for
            // such a value: the worst way of code of a caller does not have
            // the places of the other tasks of the callee.
            if task && run.how.foreign && !run.how.no_body && !run.via_only && task_unsafe(cx, g) {
                note_task_run();
            }
            let ways = apps.ways.len();
            let start = apps.out.len();
            let fresh = !apps.modes.contains_key(&(
                g.clone(),
                Some(places.clone()),
                apps.lane,
                holds.clone(),
            ));
            let asked = apps.reached.len();
            let outer = OuterMany::enter(run_many);
            // The entry of the callee for the nested slots of depth 1 (plan
            // stage R0z Z9c-C, part 2).
            let saved = apps.nest.take();
            if depth == 0 && apps.nest_ok {
                apps.nest = Some(Nest {
                    outer: u32::try_from(index).unwrap_or(u32::MAX),
                    closure: match g {
                        FnVal::Closure(c) => Some(*c),
                        _ => None,
                    },
                    plain_once: !task
                        && !run.via_only
                        && !run.capture
                        && !many
                        && !run.seq
                        && !run.seq_loop
                        && run.after.is_empty()
                        && OUTER_MANY.with(std::cell::Cell::get) == 0,
                    during_writes: during_writes.clone(),
                    during_reads: during_reads.clone(),
                    args: places.clone(),
                });
            }
            // The values that the application of `g` asks for at the next
            // depth (plan stage R0z Z10).
            if apps.kids.len() <= depth + 2 {
                apps.kids.resize(depth + 3, None);
            }
            let outer_kids = apps
                .kids
                .get_mut(depth + 2)
                .and_then(|k| k.replace(BTreeSet::new()));
            apps.run_args = true;
            let applied = apply_value(
                cx,
                r,
                g,
                (&src, src_body),
                Given::Opaque(&places, run.multi),
                None,
                depth + 1,
                apps,
            );
            let got = apps
                .kids
                .get_mut(depth + 2)
                .and_then(|k| std::mem::replace(k, outer_kids))
                .unwrap_or_default();
            apps.nest = saved;
            drop(outer);
            applied?;
            if fresh && values.contains(g) {
                starts.push((start..apps.out.len(), asked..apps.reached.len()));
            }
            // The positions of the run go to the app of `g` itself (stage
            // ALIASRUN). An app that is not fresh is the app of an earlier
            // run with the same places: it gets the join of both.
            let own = if fresh && apps.out.len() > start {
                apps.at_places
                    .insert((g.clone(), places.clone(), apps.lane, holds.clone()), start);
                Some((start, true))
            } else {
                apps.at_places
                    .get(&(g.clone(), places.clone(), apps.lane, holds.clone()))
                    .map(|&k| (k, false))
            };
            given.push((index, start..apps.out.len()));
            if let Some((k, false)) = own {
                given.push((index, k..k.saturating_add(1)));
            }
            if let Some(a) = own.and_then(|(k, _)| apps.out.get_mut(k)) {
                let first = own.is_some_and(|(_, f)| f);
                if first {
                    a.sigma.results.clone_from(&results);
                } else {
                    a.sigma.results.retain(|q| results.contains(q));
                }
                a.sigma.twins.extend(twins.iter().copied());
                let slot = match a.run.as_mut() {
                    Some(x) => &mut x.by_arg,
                    None => &mut a.sigma.by_arg,
                };
                *slot = if first {
                    by_arg.clone()
                } else {
                    join_by_arg(slot.take(), by_arg.as_ref())
                };
            }
            // The places behind each position of the run (issue #157): the
            // value gets them as `Held(i)`. A value that is code of a caller
            // passes them up to its own run.
            if let (Some(k), Some(hb)) = (own.map(|(k, _)| k), held_by.as_ref()) {
                if let Some(a) = apps.out.get_mut(k) {
                    if let Some(x) = a.run.as_mut() {
                        // The first run sets the positions; each other run
                        // adds its places.
                        let mut have = x
                            .held_by_arg
                            .take()
                            .filter(|_| x.held_seen)
                            .unwrap_or_default();
                        if have.len() < hb.len() {
                            have.resize(hb.len(), Vec::new());
                        }
                        for (h, more) in have.iter_mut().zip(hb) {
                            h.extend(more.iter().copied());
                            h.sort();
                            h.dedup();
                        }
                        x.held_by_arg = Some(have);
                        x.held_seen = true;
                    }
                    // The value itself gets them too, also code of a caller:
                    // a callee frame does not name what a closure of the
                    // callee put into it (hole hunt round 29).
                    let mut grew = false;
                    for (i, more) in hb.iter().enumerate() {
                        if let Some(h) = a.sigma.helds.get_mut(i) {
                            for &q in more {
                                if !h.contains(&q) {
                                    h.push(q);
                                    grew = true;
                                }
                            }
                        }
                    }
                    if grew {
                        let (sum, sg) = (a.summary.clone(), a.sigma.clone());
                        let muts = super::apply::muts(cx, &sum, &sg)?;
                        if let Some(a) = apps.out.get_mut(k) {
                            a.muts = muts;
                        }
                    }
                }
            }
            // A closure that discards the result of `g` (`|| { f(); }`).
            if let Some((k, first)) = own {
                if let Some(x) = apps.out.get_mut(k).and_then(|a| a.run.as_mut()) {
                    x.ret_dropped = run.ret_dropped && (first || x.ret_dropped);
                }
            }
            // What `g` gives back to the callee (`Sigma::gives`).
            let gives = own.filter(|_| !run.ret_dropped);
            if let Some(a) = gives.and_then(|(k, _)| apps.out.get(k)) {
                let (sum, sg) = (a.summary.clone(), a.sigma.clone());
                let mut at = super::apply::ret_places(cx, &sum, &sg)?;
                at.extend(sg.result);
                // A value that the node does not know: a callee made it and
                // gives it to code of the caller (`k(|| c, a)`, hole hunt
                // round 38). It gives back what its environment points into:
                // the places at the position of the parameter.
                if matches!(g, FnVal::Unknown) && !run.capture {
                    at.extend(super::apply::given_at(sigma, run.param));
                }
                let behind = super::apply::held_closure(cx, r.st, &at);
                order.gives(run, at.iter().chain(&behind).copied());
                // A closure that `g` gives back can hold an argument that is
                // a local of the body: only the places behind it have names
                // here (`let s = [u]; call(m(&s))`).
                if !sum.ret.fns.is_empty() {
                    let mut deep: Vec<PlaceId> = sg.helds.iter().flatten().copied().collect();
                    deep.extend(super::apply::held_closure(cx, r.st, &deep));
                    order.keeps(cx.facts, run, (&at, &deep));
                }
                for (at, held) in [(at, false), (behind, true)] {
                    back.gives.extend(at.into_iter().map(|place| Give {
                        place,
                        ty: sg.ret_ty,
                        held,
                        local: run.ret_local,
                        from: (run.param, run.capture),
                    }));
                }
            }
            // The callee changes a place that a result of the run points
            // into (issue #156): the places that `g` gives back. A value
            // that is code of a caller passes the change up to its own run.
            if ret_changed || ret_read {
                if let Some(k) = own.map(|(k, _)| k) {
                    let up = apps.out.get_mut(k).and_then(|a| a.run.as_mut());
                    if let Some(x) = up {
                        x.ret_changed |= ret_changed;
                        x.ret_read |= ret_read;
                        x.ret_deep |= ret_deep;
                    } else if let Some(a) = apps.out.get(k) {
                        let (sum, sg) = (a.summary.clone(), a.sigma.clone());
                        let mut at = super::apply::ret_places(cx, &sum, &sg)?;
                        // The body can read each place behind the result, and
                        // change it if a change is behind a reference there
                        // (hole hunt round 30: `let q = m(); q[0].clear()`).
                        let behind = super::apply::held_closure(cx, r.st, &at);
                        // A value that the node does not know (a value that
                        // code of a callee gives): it can give back what the
                        // run node gives at the position of the parameter
                        // (`Sigma::ret_pos`), or for a capture each place
                        // that σ of the body of `runs` has.
                        let mut pos = Vec::new();
                        if matches!(g, FnVal::Unknown) {
                            if run.capture {
                                at.extend(sigma.args.iter().flatten().copied());
                                at.extend(sigma.others.iter().copied());
                                at.extend(sigma.captures.iter().flatten().copied());
                            } else {
                                pos.push(run.param);
                            }
                        }
                        if ret_changed {
                            back.add(&at, &pos, true);
                        }
                        if ret_deep {
                            back.add(&behind, &[], true);
                        }
                        if ret_read {
                            back.add(&at, &pos, false);
                            back.add(&behind, &[], false);
                        }
                    }
                }
            }
            if fresh {
                // A deeper value is a value of one of the values that `g`
                // asks for (plan stage R0z Z10).
                let have = apps.inner.get(g);
                if got.iter().any(|v| !have.is_some_and(|h| h.contains(v))) || have.is_none() {
                    apps.touch(g);
                    apps.inner.entry(g.clone()).or_default().extend(got);
                }
            }
            for w in apps.ways.iter_mut().skip(ways) {
                if task || (run.via_only && !plain_via) || nested_now.is_some() {
                    w.sealed = true;
                }
                if !w.sealed {
                    let more = if run.via_only {
                        &via_served
                    } else {
                        &run.handled
                    };
                    w.handled.extend(more.iter().cloned());
                }
            }
            // The run has more than one value: each one runs on some paths
            // only (stage R0zrm P101).
            let alt = values.len() > 1;
            for (k, a) in apps.out.iter_mut().enumerate().skip(start) {
                a.kind = super::apply::RunKind::Run;
                a.late = true;
                a.alt |= alt;
                // A value of the interface that is one of several values does
                // not run on each path (`let q = if b { g } else { h }; q()`).
                if let (true, Some(x)) = (alt, a.run.as_mut()) {
                    x.maybe = true;
                }
                // The effects that the callee serves around the run (plan
                // stage R0z O97B, part 1). A value that runs as a task, that
                // the callee gives to code of a caller, or that runs in a
                // nested slot, runs with other handlers.
                if task || (run.via_only && !plain_via) || nested_now.is_some() {
                    a.sealed = true;
                }
                if !a.sealed {
                    let more = if run.via_only {
                        &via_served
                    } else {
                        &run.handled
                    };
                    a.handled.extend(more.iter().cloned());
                    if let Some(x) = a.run.as_mut() {
                        x.handled.extend(more.iter().cloned());
                    }
                }
                a.then |= run.then;
                a.before |= run.before;
                a.rest_caught |= run.rest_caught;
                a.given_race |= run.given_race;
                a.via_twice |= twice_via;
                a.add_maker(&maker_tasks, maker_how.as_ref());
                for (have, more) in [
                    (&mut a.during_writes, &during_writes),
                    (&mut a.during_reads, &during_reads),
                    (&mut a.rest_writes, &rest_writes),
                    (&mut a.rest_reads, &rest_reads),
                    (&mut a.given_writes, &given_writes),
                    (&mut a.given_reads, &given_reads),
                    (&mut a.later, &later),
                ] {
                    have.extend(more.iter().copied());
                    have.sort();
                    have.dedup();
                }
                // The nested slot of the run (plan stage R0z Z9c-C, part 2).
                if let Some((key, how)) = &nested_now {
                    a.nested = Some(*key);
                    a.task_how = Some(how.clone());
                }
                // The callee runs the value as a task: the run node applies
                // it at its task nodes (plan stage F19).
                // A task of the callee that only code of the value itself
                // makes (`Run::self_via`) is such a task of the value of `g`
                // too, but only at the first app of `g`: a value that `g`
                // runs in turn runs in that task as plain code of `g`
                // (issue #165).
                if task {
                    let own = k == start
                        && run.self_via
                        && matches!(
                            g,
                            FnVal::Param(_)
                                | FnVal::ParamResult(_)
                                | FnVal::Capture(_)
                                | FnVal::CaptureResult(_)
                        );
                    if let Some(x) = a.run.as_mut() {
                        x.self_via &= own;
                    }
                }
                if let Some(x) = a.run.as_mut() {
                    x.via.extend(up_too.iter().cloned());
                }
                if task && depth == 0 && open_task(g) {
                    a.task_run = Some(index);
                    a.task_how.clone_from(&task_how);
                } else if task {
                    if let Some(x) = a.run.as_mut() {
                        x.task = true;
                        // Issue #180: the run of the body gives the value
                        // to its own code of a caller.
                        // The tasks of the callee that run while that code
                        // runs the value go up too (`Run::during`).
                        if let Some(via) = &up {
                            x.via_only = true;
                            x.via.clone_from(via);
                            x.maybe = true;
                            for (have, more) in [
                                (&mut x.during.0, &during_writes),
                                (&mut x.during.1, &during_reads),
                            ] {
                                have.extend(more.iter().copied());
                                have.sort();
                                have.dedup();
                            }
                        }
                    }
                }
                if !run.capture {
                    a.callee_param = Some(run.param);
                } else if depth == 0 {
                    // The key of a capture slot of the node (plan stage R0z
                    // Z9c-B, part 1).
                    a.callee_capture = Some(run.param);
                }
                a.sigma.others.clone_from(&others);
                a.sigma.known.extend(known.iter().copied());
                // Each run that the value does happens while the callee
                // keeps these places (stage ALIASRUN): the runs of the
                // values inside it too, and a run that the body passes on
                // to its own caller (`RunOf::kept`).
                // Code of a caller (an app with a run of the body) runs
                // in the worst way here: its caller checks the value that
                // it gives with the places of the run.
                for &q in &kept {
                    if let Some(x) = a.run.as_mut() {
                        if !x.kept.contains(&q) {
                            x.kept.push(q);
                        }
                    } else if !a.sigma.kept.contains(&q) {
                        a.sigma.kept.push(q);
                    }
                }
                for &q in &lost {
                    let have = match a.run.as_mut() {
                        Some(x) => &mut x.lost,
                        None => &mut a.sigma.lost,
                    };
                    if !have.contains(&q) {
                        have.push(q);
                    }
                }
                // A value that the closure runs through a capture changes
                // the places of the environment through the environment.
                if run.capture {
                    a.sigma.env.extend(env.iter().copied());
                    a.sigma.nested = true;
                }
                // A run that the callee does on some paths only: each run
                // that it gives is on some paths only too (hole H5b of the
                // second review of the ABC preview: `outer(f) { maybe(f) }`).
                if run.maybe {
                    if let Some(x) = a.run.as_mut() {
                        x.maybe = true;
                    }
                }
                // The callee can abort before it runs the value.
                if run.late {
                    if let Some(x) = a.run.as_mut() {
                        x.late = true;
                    }
                }
                if run.caught {
                    if let Some(x) = a.run.as_mut() {
                        x.caught = true;
                    }
                }
            }
            // The value of a closure that a callee made holds the values of its
            // captures (`made_held`), and does not tell which one is where.
            let held = values
                .iter()
                .any(|v| v != g && matches!(v, FnVal::Made(_, _)));
            let made = matches!(g, FnVal::Made(_, _));
            let unclear = held || (values.len() > 1 && (run.result || in_value(run)));
            if fresh && (held || !values.contains(g)) {
                let inner = apps.reached.get(asked..).unwrap_or_default().to_vec();
                apps.owned.extend(inner);
                apps.owned.insert(g.clone());
            } else if !fresh && made && values.contains(g) {
                // Two closures of one maker are one value here (`wrap(f)` and
                // `wrap(h)`): only the values that this one holds run again.
                for v in values.iter().filter(|v| !matches!(v, FnVal::Made(_, _))) {
                    apps.give_again(v, None);
                }
            } else if !fresh && values.contains(g) && !unclear {
                apps.give_again(g, up.as_deref());
            }
            // A value that the node applied before: its apps and the apps of
            // the values that it runs get the places after this run too.
            if !fresh {
                apps.add_rest(g, (&rest_writes, &rest_reads, &later), run.rest_caught);
                apps.add_maker(g, &maker_tasks, maker_how.as_ref());
                apps.add_given(g, (&given_writes, &given_reads), run.given_race);
            }
            if !fresh {
                apps.add_lost(g, &lost);
                // The references that the callee keeps across this run count
                // too (hole hunt round 30).
                apps.add_kept(g, &kept);
            }
            apps.add_over(g, &over);
            if !over.is_empty() && gets_apart(cx, (runs, sigma), (run.param, run.capture)) {
                if let Some(a) = apps.seen.get(g).and_then(|&k| apps.out.get_mut(k)) {
                    a.over_apart = true;
                }
            }
            // One run takes one closure out of a value that holds several
            // (`sure(&[f, g])`): the other ones stay in it with no run. A
            // function value itself is one of them only (`call(q)`).
            let several = (alt || holds_many) && !run.capture && {
                match &src {
                    Operand::Const(_) => false,
                    Operand::Copy(q) | Operand::Move(q) => {
                        let t = place_ty(cx, src_body, q)?;
                        super::apply::several_fns(cx.tys, t)
                    }
                }
            };
            let unsure = several
                || if plain_via {
                    !via_sure(cx, run, runs, of)?
                } else {
                    run.maybe || run.via_only || task
                };
            if fresh {
                for a in apps.out.iter_mut().skip(start) {
                    a.unsure |= unsure;
                }
            } else if !unsure {
                if let Some(a) = apps.seen.get(g).and_then(|&k| apps.out.get_mut(k)) {
                    a.unsure = false;
                }
            }
            // A capture that holds a `once` value moves at the run of the
            // closure (`Applied::once`); a value of a parameter moves here.
            // A closure that a callee made holds the values of its captures
            // in its own value (`src`, the operand of the run node): a
            // capture that it runs more than once runs a `once` value of it
            // again, so the run moves the value of the closure and the run
            // again uses it (W0502; `fn wrap(f: fn()) -> fn() { || { f();
            // f() } }`, `let g = wrap(|| eat(b)); g()`). The value does not
            // tell which capture holds which value (`made_held`): two
            // captures that run one time each are not a second run (the old
            // pipeline does not count them either). A value that an earlier
            // run of the node applied (a capture of another made closure that
            // runs it one time) gets the move too: this run is a second run
            // of it (`wrap(wrap1(|| eat(b)))`, follow-up F19.2).
            let moves = !run.capture || (in_value(run) && run_many);
            if moves && once_value(cx.p, g) {
                let at = if fresh {
                    Some(start)
                } else if in_value(run) {
                    apps.seen.get(g).copied()
                } else {
                    None
                };
                let arg = (src_body, src.clone());
                if let Some(a) = at.and_then(|k| apps.out.get_mut(k)) {
                    if !a.once_args.contains(&arg) {
                        a.once_args.push(arg);
                    }
                }
            }
            if many {
                match (fresh, apps.seen.get(g)) {
                    // A run of the value and of each value that it runs
                    // happens again. With two values and one run of each
                    // (`!run.many`), it happens one time, in either order.
                    // An app that is already `again` runs two times inside
                    // the value (`both(|| { h(); h() }, g)`): it keeps its
                    // flags (class H-ORD of the final check of group C).
                    (true, _) => {
                        for a in apps.out.iter_mut().skip(start) {
                            if !a.again {
                                a.again = true;
                                a.seq = run_seq;
                                a.seq_loop = run_seq_loop;
                                a.order = !run_many;
                            }
                        }
                    }
                    // The same value runs a second time.
                    (false, Some(&k)) => {
                        if let Some(a) = apps.out.get_mut(k) {
                            a.again = true;
                            a.seq = true;
                            a.seq_loop = true;
                            a.order = false;
                        }
                    }
                    _ => {}
                }
            }
        }
        apps.lane = outer_lane;
        once_of_each(apps, &starts);
        direct.entry(key).or_default().extend(fns.iter().cloned());
        ranges
            .entry(key)
            .or_default()
            .push((first, apps.reached.len()));
        per_run.push((index, (first, apps.reached.len()), (src_body, src.clone())));
    }
    started_before(cx, runs, &given, apps)?;
    note_turns(runs, &given, apps);
    // A run after a run of a value that can resume more than once (code of
    // a caller in the body between them, `Run::after`) happens again: each
    // value that it reaches runs again, not in one order only (hole C1-H1
    // of stage C1.1: `run_both(|| { pick() }, || commit(t))`).
    // A value can resume more than once: its summary is `multi`, or it
    // performs a `multi` operation through a captured capability (the
    // clause of the handler runs at the node, `clause_multi`).
    let multi_effect = |e: &str| {
        cx.tys
            .effects()
            .iter()
            .any(|d| d.identity == e && d.ops.iter().any(|o| o.multi))
    };
    // A value can resume more than once if its own app can, or the app of
    // a value that its application reached (`Apps::inner`), or if it has
    // no app (gap G5 of stage C1.5).
    let app_multi = |apps: &Apps, v: &FnVal| {
        apps.seen
            .get(v)
            .and_then(|&k| apps.out.get(k))
            .is_none_or(|a| {
                a.summary.multi
                    || a.summary.unknown_multi
                    || a.summary.performs.iter().any(|pf| {
                        matches!(pf.cap, super::summary::CapIface::Cap(_))
                            && multi_effect(&pf.effect)
                    })
            })
    };
    // A value of the interface of this body (a parameter, a capture, a
    // result of a parameter) is code of a caller here: the caller of this
    // body decides if it can resume more than once. A run after it gets its
    // key in `after` (below), not `again` (stage C1.5, exception E3).
    let iface = |v: &FnVal| match v {
        FnVal::Param(i) => Some((*i, false, false)),
        FnVal::ParamResult(i) => Some((*i, false, true)),
        FnVal::Capture(k) => Some((*k, true, false)),
        FnVal::CaptureResult(k) => Some((*k, true, true)),
        _ => None,
    };
    // The walk from each value of each key (`Apps::reach`, with the memo of
    // plan stage R0z Z10): the keys of the interface of this body that the
    // values of the key reach, also through the values that they run, and
    // if one of those values can resume more than once.
    let mut multi_keys: BTreeSet<super::summary::RunKey> = open.clone();
    let mut lifted: BTreeMap<super::summary::RunKey, BTreeSet<super::summary::RunKey>> =
        BTreeMap::new();
    for (k, vals) in &direct {
        let mut keys = BTreeSet::new();
        for v in vals {
            let r = apps.reach(v, &iface, &app_multi);
            if r.multi {
                multi_keys.insert(*k);
            }
            keys.extend(r.keys);
        }
        lifted.insert(*k, keys);
    }
    // The values that the runs of a key added to `Apps::reached`, at each
    // depth.
    let added = |apps: &Apps, spans: &[Part]| -> BTreeSet<FnVal> {
        spans
            .iter()
            .flat_map(|&(a, b)| apps.reached.get(a..b).unwrap_or_default().iter().cloned())
            .collect()
    };
    // The parameters of the callee whose runs reach each value of the
    // interface of this body (`Applied::reach`, plan stage R0z Z9c-A, C1).
    if depth == 0 {
        for (&(j, capture, result), keys) in &lifted {
            if result {
                continue;
            }
            for &(i, c, res) in keys {
                if res {
                    continue;
                }
                for a in &mut apps.out {
                    let hit = a
                        .run
                        .as_ref()
                        .is_some_and(|x| (x.param, x.capture, x.result) == (i, c, false));
                    // A capture of the closure of the node: the key of a
                    // capture slot (plan stage R0z Z9c-B, part 1).
                    let have = if capture {
                        &mut a.cap_reach
                    } else {
                        &mut a.reach
                    };
                    if hit && !have.contains(&j) {
                        have.push(j);
                    }
                }
            }
        }
    }
    for (index, span, arg) in &per_run {
        let Some(run) = runs.get(*index) else {
            continue;
        };
        let now = run.after.iter().any(|k| multi_keys.contains(k));
        let later: BTreeSet<super::summary::RunKey> = run
            .after
            .iter()
            .filter_map(|k| lifted.get(k))
            .flatten()
            .copied()
            .collect();
        if !now && later.is_empty() {
            continue;
        }
        let got: Vec<FnVal> = apps
            .reached
            .get(span.0..span.1)
            .unwrap_or_default()
            .to_vec();
        for v in &got {
            // A run of a value of the interface after a value of the
            // interface: the caller decides (its part `after`).
            if !now && iface(v).is_some() {
                if let Some(x) = apps
                    .seen
                    .get(v)
                    .and_then(|&k| apps.out.get_mut(k))
                    .and_then(|a| a.run.as_mut())
                {
                    x.after.extend(later.iter().copied());
                }
                continue;
            }
            // A closure that a callee made holds the values of its captures
            // in its own value: a capture that runs again runs a `once`
            // value of it again, so the run moves the value of the closure
            // (as for `run.many` above; hole C1-H2 of follow-up C1.2).
            let once = in_value(run) && once_value(cx.p, v);
            if let Some(a) = apps.seen.get(v).and_then(|&k| apps.out.get_mut(k)) {
                a.again = true;
                a.seq = true;
                a.seq_loop = true;
                a.order = false;
                if once && !a.once_args.contains(arg) {
                    a.once_args.push(arg.clone());
                }
            }
        }
    }
    // A value that the runs of two keys reach runs two times
    // (`both(h, || h())`, `both(|| h(), || h())`): its app happens again,
    // not in one order only. An item has no `once` part to lose.
    if two {
        let mut keys_of: BTreeMap<FnVal, usize> = BTreeMap::new();
        for spans in ranges.values() {
            for v in added(apps, spans) {
                *keys_of.entry(v).or_default() += 1;
            }
        }
        // A value of the interface that two keys reach through values that the
        // node applied before (hole hunt round 30: `zc(both(|| h(), || h()))`,
        // where `zc` gets the values of the closure too).
        for a in &apps.out {
            let Some(key) = a.run.as_ref().map(|x| (x.param, x.capture, x.result)) else {
                continue;
            };
            let n = lifted.values().filter(|ks| ks.contains(&key)).count();
            if let Some(v) = (n > 1).then(|| iface_value(key)) {
                keys_of.insert(v, n);
            }
        }
        for (v, n) in keys_of {
            if n < 2 || matches!(v, FnVal::Item(..)) {
                continue;
            }
            if let Some(a) = apps.seen.get(&v).and_then(|&k| apps.out.get_mut(k)) {
                a.again = true;
                a.seq = true;
                a.seq_loop = true;
                a.order = false;
            }
        }
    }
    via_kept(cx, runs, of, apps)?;
    via_gives(cx, r, runs, of, apps, &mut back)?;
    back.direct = direct;
    back.ranges = ranges;
    Ok(back)
}

/// The places that code of a caller can read and that body `body` can
/// name: the wildcard place of the interface root of each parameter (what
/// the parameter points into, and what the references behind it point
/// into), and the wildcard place of each `rc` group that a parameter type
/// reaches. A function value of a caller can point into each of them (the
/// four summary-oracle rows of stage F12-fix3, and FO-A3b of the review of
/// stage F13: `let g = h.f; g()` reads `Hook.data[]`). A handled body, a scope
/// body or a closure gets no places of the bodies that make it: a task of the
/// body would conflict with them where the value reads none of them. The
/// callers check these reads (`Run::during`, `Run::rest`).
///
/// # Errors
///
/// The errors of α.
fn caller_reads(cx: &mut Cx<'_>, body: BodyId) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    super::unknown::own_param_places(cx, body, &mut out)?;
    let tys: Vec<TyId> =
        cx.p.bodies
            .get(body.index())
            .map(|b| {
                b.params
                    .iter()
                    .filter_map(|l| b.locals.get(l.index()).map(|d| d.ty))
                    .collect()
            })
            .unwrap_or_default();
    for t in tys {
        for inner in rc_inners(cx.tys, t) {
            let g = cx.roots.group(cx.tys, cx.facts, inner);
            out.push(cx.facts.wildcard(g));
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// The apps that the runs of one key of a callee reach (`ran_by`).
#[derive(Clone, Debug, Default)]
pub struct Ran {
    /// The apps of the values that the callee runs itself.
    pub direct: BTreeSet<usize>,
    /// These apps and the apps of each value that the values run.
    pub all: BTreeSet<usize>,
}

/// The apps that the runs of each key of a callee reach (hole hunt round 30).
///
/// A value applies one time at a node, so its app names only the first key
/// that reached it (`Applied::callee_param`): `again(h, || h())` runs `h`
/// through both parameters.
fn ran_by(apps: &Apps, back: &RetBack) -> BTreeMap<(u32, bool), Ran> {
    let mut out: BTreeMap<(u32, bool), Ran> = BTreeMap::new();
    for (&(j, capture, _), fns) in &back.direct {
        let ran = out.entry((j, capture)).or_default();
        // A body that runs what a value gives back holds the results of these
        // runs too (hole hunt round 31).
        ran.direct
            .extend(fns.iter().filter_map(|v| apps.seen.get(v)));
    }
    for (&(j, capture, _), spans) in &back.ranges {
        let ran = out.entry((j, capture)).or_default();
        for &(a, b) in spans {
            ran.all.extend(apps.runs_of(&(0..0), &(a..b)));
        }
    }
    out
}

/// The apps that the runs of the keys `want` reach.
pub fn reached_by(
    ran: &BTreeMap<(u32, bool), Ran>,
    want: &dyn Fn((u32, bool)) -> bool,
) -> BTreeSet<usize> {
    ran.iter()
        .filter(|(k, _)| want(**k))
        .flat_map(|(_, r)| r.all.iter().copied())
        .collect()
}

/// The part `held` of app `first`, a closure whose runs gave `back` (hole
/// hunt round 30): `fn mk(f: fn() -> T, g: fn()) -> fn() { || { let r = f();
/// g(); u(r) } }`.
///
/// The maker of the closure is another function, so its body does not check
/// the values that the captures get. For each entry of the part
/// `held_results` of the closure: what the value of `from` gives back, and
/// what the values of `across` change. With `made` false, the body that makes
/// the closure checks an entry with captures only.
///
/// # Errors
///
/// The errors of σ.
fn held_of(
    cx: &mut Cx<'_>,
    apps: &Apps,
    (first, made): (usize, bool),
    back: &RetBack,
) -> Result<Vec<HeldRun>, AlphaError> {
    let mut out: Vec<HeldRun> = Vec::new();
    let Some(own) = apps.out.get(first) else {
        return Ok(out);
    };
    let ran = ran_by(apps, back);
    // One entry for each type of the result: the types do not matter here.
    // `across` has the keys of the closure here.
    let mut entries: BTreeMap<(u32, bool), HeldRun> = BTreeMap::new();
    for h in &own.summary.held_results {
        let mut all = h
            .across
            .iter()
            .chain(&h.threads.reads)
            .chain(&h.threads.with);
        if !made && h.from.1 && all.all(|k| k.1) {
            continue;
        }
        let e = entries.entry(h.from).or_default();
        e.across.extend(h.across.iter().copied());
        e.other |= h.other;
        e.threads.join(&h.threads);
    }
    for (from, entry) in entries {
        let (across, mut other) = (entry.across, entry.other);
        let mut crosses = reached_by(&ran, &|k| across.contains(&k));
        // A value that performs: a clause of a handler can change the place.
        other |= crosses
            .iter()
            .filter_map(|&k| apps.out.get(k))
            .any(|a| !a.summary.performs.is_empty());
        if other {
            crosses.extend(reached_by(&ran, &|k| k != from));
        }
        let callee = (&own.summary, &own.sigma);
        let (read, known, threads) =
            thread_uses(cx, callee, (&apps.out, &ran), from, &entry.threads)?;
        let mut run = HeldRun {
            other,
            read,
            known,
            threads,
            ..HeldRun::default()
        };
        for a in crosses.iter().filter_map(|&k| apps.out.get(k)) {
            if let Some(x) = &a.run {
                run.across.insert((x.param, x.capture));
            }
            run.changed.extend(a.muts.iter().map(|m| m.0));
            if a.code {
                run.changed.extend(a.lends.iter().copied());
            }
        }
        for &k in ran.get(&from).into_iter().flat_map(|r| &r.direct) {
            let Some(a) = apps.out.get(k) else { continue };
            if let Some(x) = &a.run {
                run.ups.insert((x.param, x.capture));
            } else {
                let (sum, sigma) = (a.summary.clone(), a.sigma.clone());
                run.given
                    .extend(super::apply::ret_places(cx, &sum, &sigma)?);
            }
        }
        for ps in [&mut run.given, &mut run.changed] {
            ps.sort();
            ps.dedup();
        }
        if !run.ups.is_empty() || !run.given.is_empty() {
            out.push(run);
        }
    }
    Ok(out)
}

/// Gives the app `first` the places of `back` (the result of
/// [`apply_runs`]): the places that the values of its runs give back, where
/// its body reads or changes the result (issue #156), and where its body
/// gives the result back or puts it into a place of the run node.
fn ret_changed_into(
    cx: &mut Cx<'_>,
    apps: &mut Apps,
    first: usize,
    back: Result<RetBack, AlphaError>,
    whole: &[(u32, Key)],
) -> Result<(), AlphaError> {
    let back = back?;
    let made = apps.out.get(first).is_some_and(|a| a.made);
    let held = held_of(cx, apps, (first, made), &back)?;
    if let Some(a) = apps.out.get_mut(first) {
        a.held = held;
        back.into_sigma(&mut a.sigma);
    }
    gives_into(cx, apps, first, whole)
}

/// Adds what the runs of the app `k` give back (`Sigma::gives`) to its result
/// and to the places where its body stores it.
///
/// # Errors
///
/// The errors of σ.
fn gives_into(
    cx: &mut Cx<'_>,
    apps: &mut Apps,
    k: usize,
    whole: &[(u32, Key)],
) -> Result<(), AlphaError> {
    if let Some(a) = apps.out.get_mut(k) {
        if let Some(ret) = a.ret.as_mut() {
            super::apply::add_gives(cx, &a.summary, &a.sigma, ret);
        }
        if a.sigma.gives.is_empty() {
            return Ok(());
        }
        let stores = super::apply::stores(cx, &a.summary, &a.sigma, &a.muts)?;
        a.stores.extend(stores);
        let more = put_gives(cx, &a.summary, &a.sigma, whole)?;
        for (key, refs) in more.rebinds {
            for (k, v) in &mut a.rebinds {
                if *k == key {
                    v.top.add_refs(refs.iter().copied());
                }
            }
        }
        a.stores.extend(more.stores);
        a.put_fns.extend(more.put_fns);
    }
    Ok(())
}

/// The results of the values that a callee runs, where it puts them into
/// places of the run node ([`put_gives`]).
#[derive(Default)]
struct PutGives {
    /// The whole locals that get them as a new value.
    rebinds: Vec<(Key, Vec<PlaceId>)>,
    /// The other places that get them, and the places of the results that get
    /// a reference (`apply::result_puts`).
    stores: Vec<(PlaceId, Vec<PlaceId>)>,
    /// The places of the results that get function values
    /// (`Sigma::result_fns`).
    put_fns: Vec<(PlaceId, BTreeSet<FnVal>)>,
}

/// The results of the values that the callee runs (`Sigma::gives`) at the
/// places where the callee puts a place of a caller (part `puts`):
/// `|| { y = f() }` puts what `f` gives back into `y`. `whole` has the
/// captures that get a new value as a whole.
///
/// # Errors
///
/// The errors of σ.
fn put_gives(
    cx: &mut Cx<'_>,
    sum: &super::summary::Summary,
    sigma: &super::apply::Sigma,
    whole: &[(u32, Key)],
) -> Result<PutGives, AlphaError> {
    use super::summary::IRoot;
    let mut out = PutGives::default();
    if sigma.gives.is_empty() {
        return Ok(out);
    }
    out.stores = super::apply::result_puts(cx, sum, sigma)?;
    for (key, fns, refs) in &sigma.result_fns {
        for (q, _) in super::apply::result_targets(cx, sigma, *key) {
            if !refs.is_empty() {
                out.stores.push((q, refs.clone()));
            }
            out.put_fns.push((q, fns.clone()));
        }
    }
    let more = super::apply::with_gives(cx, sigma, None, false);
    for (into, refs) in &sum.puts {
        if !super::apply::from_caller(refs) {
            continue;
        }
        let key = match into.root {
            IRoot::Capture(k) if into.steps.is_empty() => {
                whole.iter().find(|(j, _)| *j == k).map(|(_, key)| *key)
            }
            _ => None,
        };
        if let Some(key) = key {
            out.rebinds.push((key, more.clone()));
            continue;
        }
        for q in super::apply::iplaces(cx, sigma, into)? {
            out.stores.push((q, more.clone()));
        }
    }
    Ok(out)
}

/// The order in which [`apply_runs`] applies the runs of a body.
///
/// The body can give a run the result of another run (`Run::from`), so the run
/// that gives the result comes first. If two runs give their results to each
/// other, or a run gets its own result (`f(f(a))`), a run applies again when
/// the places that it gets grow. The node has a finite number of places, so
/// this ends.
#[derive(Default)]
struct RunOrder {
    /// The places that the last application of each run got from other runs,
    /// by the index of the run, and for a run of a result the places that the
    /// value holds.
    done: BTreeMap<usize, FromRuns>,
    /// The places that the runs of each parameter (or capture) give back.
    gives: BTreeMap<(u32, bool), BTreeSet<PlaceId>>,
    /// What a closure that the runs of each parameter (or capture) give back
    /// can hold: the places of its references, and the places behind them.
    keeps: BTreeMap<(u32, bool), [BTreeSet<PlaceId>; 2]>,
}

/// Adds each place of `more` to `have` that is not below a place of `have`.
///
/// A closure that holds a reference into a place can reach the places below
/// it. A closure that runs what it gives back gets `a`, then `a[]`, then
/// `a[][]`, with no end: `a` stands for all of them.
fn add_above(facts: &FnFacts, have: &mut BTreeSet<PlaceId>, more: &[PlaceId]) {
    for &p in more {
        if !have.iter().any(|&q| super::apply::at_or_below(facts, p, q)) {
            have.insert(p);
        }
    }
}

/// What a run gets from other runs ([`RunOrder::from`]).
#[derive(Default)]
struct FromRuns {
    /// The places that the body gives to the run.
    given: BTreeSet<PlaceId>,
    /// `RunOrder::keeps` of the key, for a run of a result.
    keeps: [BTreeSet<PlaceId>; 2],
}

impl FromRuns {
    /// True if `had` has each place of `self`.
    fn within(&self, had: &Self) -> bool {
        let mut parts = self.keeps.iter().zip(&had.keeps);
        self.given.is_subset(&had.given) && parts.all(|(a, b)| a.is_subset(b))
    }
}

impl RunOrder {
    /// The index of the next run of `runs`, `None` if each run is done.
    fn next(&mut self, cx: &mut Cx<'_>, runs: &[super::summary::Run]) -> Option<usize> {
        let ready = |done: &BTreeMap<usize, _>, run: &super::summary::Run| {
            runs.iter().enumerate().all(|(k, x)| {
                let key = (x.param, x.capture);
                let same = key == (run.param, run.capture);
                let gives = run.from.contains(&key) && !same;
                // A run of a result comes after the runs that give it.
                done.contains_key(&k) || !(gives || same && run.result && !x.result)
            })
        };
        let left = |done: &BTreeMap<usize, _>, k: usize| !done.contains_key(&k);
        let mut all = runs.iter().enumerate();
        let first = all
            .clone()
            .find(|&(k, x)| left(&self.done, k) && ready(&self.done, x))
            .or_else(|| all.find(|&(k, _)| left(&self.done, k)));
        if let Some((k, run)) = first {
            let got = self.from(cx, run);
            self.done.insert(k, got);
            return Some(k);
        }
        for (k, run) in runs.iter().enumerate() {
            let got = self.from(cx, run);
            if self.done.get(&k).is_some_and(|had| !got.within(had)) {
                self.done.insert(k, got);
                return Some(k);
            }
        }
        None
    }

    /// The places that run `run` gets from the runs that are done.
    ///
    /// The body can give a part of a result (`f(&h().x)`), so they are the
    /// wildcard places. A run of a result also has what the runs of the value
    /// gave back, as it is.
    fn from(&self, cx: &mut Cx<'_>, run: &super::summary::Run) -> FromRuns {
        let given = run
            .from
            .iter()
            .filter_map(|key| self.gives.get(key))
            .flatten()
            .map(|&q| cx.facts.wildcard(q))
            .collect();
        let keeps = self.keeps.get(&(run.param, run.capture));
        FromRuns {
            given,
            keeps: keeps.filter(|_| run.result).cloned().unwrap_or_default(),
        }
    }

    /// The places of [`RunOrder::from`] for the run at `index`, which
    /// [`RunOrder::next`] gave.
    fn given(&self, index: usize) -> impl Iterator<Item = PlaceId> + '_ {
        self.done
            .get(&index)
            .into_iter()
            .flat_map(|x| &x.given)
            .copied()
    }

    /// What the values of the run at `index` hold from the runs that gave
    /// them.
    fn holds(&self, index: usize) -> HoldsKey {
        let part = |k: usize| {
            let of = self.done.get(&index).and_then(|x| x.keeps.get(k));
            of.into_iter().flatten().copied().collect()
        };
        (part(0), part(1))
    }

    /// Notes that a closure that `run` gives back can hold references to the
    /// places `refs`, and that the places `deep` are behind them.
    ///
    /// A run of a result gets these places, and what it gives back holds them
    /// too: a reference of a deeper closure can point into each of them. It
    /// adds only places that are not below one of them ([`add_above`]).
    fn keeps(
        &mut self,
        facts: &FnFacts,
        run: &super::summary::Run,
        (refs, deep): (&[PlaceId], &[PlaceId]),
    ) {
        let [r, d] = self.keeps.entry((run.param, run.capture)).or_default();
        if run.result {
            r.extend(d.iter().copied());
            add_above(facts, r, refs);
            add_above(facts, d, deep);
        } else {
            r.extend(refs);
            d.extend(deep);
        }
    }

    /// Notes that `run` gives back the places `at`.
    fn gives(&mut self, run: &super::summary::Run, at: impl Iterator<Item = PlaceId>) {
        self.gives
            .entry((run.param, run.capture))
            .or_default()
            .extend(at);
    }
}

/// A result that a closure holds across the values that it runs, in the terms
/// of the run node (`held_of`, hole hunt round 30).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HeldRun {
    /// The places that the result points into, for the values that the node
    /// knows.
    pub given: Vec<PlaceId>,
    /// The values of the interface of the body that give the result: the
    /// caller of the body checks them.
    pub ups: BTreeSet<(u32, bool)>,
    /// The places that the values change that run while the closure holds the
    /// result.
    pub changed: Vec<PlaceId>,
    /// The values of the interface of the body that run then.
    pub across: BTreeSet<(u32, bool)>,
    /// Other code of a caller runs then (`HeldResult::other`).
    pub other: bool,
    /// The places that code of another thread uses while the closure changes
    /// the result (`HeldResult::threads`).
    pub read: Vec<PlaceId>,
    /// A value that the node knows uses such a place.
    pub known: bool,
    /// The values of the interface of the body in this part.
    pub threads: super::summary::Threads,
}

/// What other threads use while a callee changes the result of value `from`
/// (`HeldResult::threads`, the part `threads`).
///
/// It gives the places of the values that the node knows (`true` if there is
/// one), and the values of the interface of the body, which the caller of the
/// body checks.
///
/// `callee` is the summary of the callee and its σ, `apps` and `ran` are the
/// values that it runs.
///
/// # Errors
///
/// The errors of σ.
pub fn thread_uses(
    cx: &mut Cx<'_>,
    callee: (&super::summary::Summary, &super::apply::Sigma),
    (apps, ran): (&[Applied], &BTreeMap<(u32, bool), Ran>),
    from: (u32, bool),
    threads: &super::summary::Threads,
) -> Result<(Vec<PlaceId>, bool, super::summary::Threads), AlphaError> {
    let mut places = Vec::new();
    let mut known = false;
    let mut ups = super::summary::Threads::default();
    for k in reached_by(ran, &|k| threads.reads.contains(&k)) {
        let Some(a) = apps.get(k) else { continue };
        if let Some(x) = &a.run {
            ups.reads.insert((x.param, x.capture));
        }
        // The run of the value that gives the result gets its own part.
        let apart = threads.reads.contains(&from)
            && ran.get(&from).is_some_and(|r| r.all.contains(&k))
            && threads.reads.len() == 1
            && gets_apart(cx, (&callee.0.runs, callee.1), from);
        let (sum, sigma) = (a.summary.clone(), own_sigma(a, apart));
        let at = places.len();
        for q in &sum.reads {
            places.extend(super::apply::iplaces(cx, &sigma, q)?);
        }
        places.extend(sigma.ret_read.iter().copied());
        known |= a.run.is_none() && places.len() > at;
        if a.code {
            places.extend(a.lends.iter().copied());
        }
    }
    let twice = threads.twice.then_some((from, true));
    for (key, twice) in threads.with.iter().map(|&k| (k, false)).chain(twice) {
        let apart = twice && gets_apart(cx, (&callee.0.runs, callee.1), key);
        for &k in ran.get(&key).into_iter().flat_map(|r| &r.direct) {
            let Some(a) = apps.get(k) else { continue };
            if let Some(x) = &a.run {
                if twice {
                    ups.twice = true;
                } else {
                    ups.with.insert((x.param, x.capture));
                }
                continue;
            }
            places.extend(own_result(cx, a, apart)?);
            known = true;
        }
    }
    places.sort();
    places.dedup();
    Ok((places, known, ups))
}

/// The places that the value of `app` gives back. With `apart`, not its parts of
/// what it gets: each run gives back its own part then.
///
/// # Errors
///
/// The errors of σ.
pub fn own_result(cx: &mut Cx<'_>, app: &Applied, apart: bool) -> Result<Vec<PlaceId>, AlphaError> {
    let (sum, sigma) = (app.summary.clone(), own_sigma(app, apart));
    super::apply::ret_places(cx, &sum, &sigma)
}

/// The σ of `app`, with no places of its arguments if `apart` ([`own_result`]).
fn own_sigma(app: &Applied, apart: bool) -> super::apply::Sigma {
    let mut sigma = app.sigma.clone();
    if apart {
        for ps in sigma.args.iter_mut().chain(&mut sigma.helds) {
            ps.clear();
        }
    }
    sigma
}

/// True if two runs of value `key` at the same time get separate places from the
/// callee (`TaskHow::apart`), for the places of the run node.
fn gets_apart(
    cx: &Cx<'_>,
    (runs, sigma): (&[super::summary::Run], &super::apply::Sigma),
    key: (u32, bool),
) -> bool {
    let args = |i: u32| sigma.args.get(i as usize).map_or(&[][..], Vec::as_slice);
    let mut runs = runs
        .iter()
        .filter(|r| (r.param, r.capture) == key)
        .peekable();
    runs.peek().is_some()
        && runs.all(|r| {
            r.from.is_empty()
                && r.how.apart.as_ref().is_some_and(|cross| {
                    cross
                        .iter()
                        .all(|&(i, j)| super::apart::separate(cx.facts, cx.roots, args(i), args(j)))
                })
        })
}

/// The function value of the interface with key `key`.
const fn iface_value((i, capture, result): super::summary::RunKey) -> FnVal {
    match (capture, result) {
        (false, false) => FnVal::Param(i),
        (false, true) => FnVal::ParamResult(i),
        (true, false) => FnVal::Capture(i),
        (true, true) => FnVal::CaptureResult(i),
    }
}

/// The result of [`apply_runs`] (issue #156): the places that the values of
/// its runs give back where the body reads or changes the result, and the
/// parameters of the body whose values the node does not know there.
#[derive(Default)]
struct RetBack {
    /// The places that the body changes.
    changed: Vec<PlaceId>,
    /// The parameters whose given places the body changes.
    changed_pos: Vec<u32>,
    /// The places that the body reads.
    read: Vec<PlaceId>,
    /// The parameters whose given places the body reads.
    read_pos: Vec<u32>,
    /// The places that the values of the runs give back (`Sigma::gives`).
    gives: BTreeSet<Give>,
    /// The values that the runs of each key ask for.
    direct: BTreeMap<super::summary::RunKey, BTreeSet<FnVal>>,
    /// The parts of `Apps::reached` that the runs of each key added.
    ranges: BTreeMap<super::summary::RunKey, Vec<Part>>,
}

impl RetBack {
    /// Adds the places `at` and the parameters `pos`: changed if `changed`,
    /// else read.
    fn add(&mut self, at: &[PlaceId], pos: &[u32], changed: bool) {
        let (p, j) = if changed {
            (&mut self.changed, &mut self.changed_pos)
        } else {
            (&mut self.read, &mut self.read_pos)
        };
        p.extend(at.iter().copied());
        j.extend(pos.iter().copied());
    }

    /// Joins the places into σ `s`.
    fn into_sigma(self, s: &mut super::apply::Sigma) {
        s.gives = self.gives.into_iter().collect();
        for (have, more) in [
            (&mut s.ret_changed, self.changed),
            (&mut s.ret_read, self.read),
        ] {
            have.extend(more);
            have.sort();
            have.dedup();
        }
        for (have, more) in [
            (&mut s.ret_changed_pos, self.changed_pos),
            (&mut s.ret_read_pos, self.read_pos),
        ] {
            have.extend(more);
            have.sort_unstable();
            have.dedup();
        }
    }
}

/// Applies the function value `fv` at the run node `r`: its summary, and the
/// summary of each value that it runs, at depth `depth`. `callee` is the
/// operand of the value; `ret_ty` is the type of the result of a value of
/// the callee itself (`None` for a run that a summary gives). The summaries
/// go to `apps`, the value itself first. A value applies one time at a run
/// node.
#[allow(clippy::too_many_arguments)]
fn apply_value(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    fv: &FnVal,
    (callee, cb): (&Operand, BodyId),
    given: Given<'_>,
    ret_ty: Option<TyId>,
    depth: usize,
    apps: &mut Apps,
) -> Result<(), AlphaError> {
    let at = apps.out.len();
    let ways = apps.ways.len();
    let out = apply_value_at(cx, r, fv, (callee, cb), given, ret_ty, depth, apps);
    // The node applied the value before: the first new way is the value itself.
    let own = usize::from(apps.out.len() == at);
    // A closure of the component runs its values with the handlers of the
    // body that made it (plan stage R0z O97B, part 1): a local handler there
    // serves an effect of a value that the closure runs.
    if let FnVal::Closure(c) = fv {
        let env =
            cx.p.closures
                .get(c.index())
                .and_then(|d| cx.p.body(d.maker))
                .map(|b| b.cap_env);
        if let Some(env) = env {
            let served = crate::factgen::frames::served_in(cx.p, cx.tys, env);
            if !served.is_empty() {
                for a in apps.out.iter_mut().skip(at + 1) {
                    if !lexical_app(a) {
                        continue;
                    }
                    a.handled.extend(served.iter().cloned());
                    if let Some(x) = a.run.as_mut() {
                        x.handled.extend(served.iter().cloned());
                    }
                }
                for w in apps.ways.iter_mut().skip(ways + own) {
                    if !w.sealed {
                        w.handled.extend(served.iter().cloned());
                    }
                }
            }
        }
    }
    // A value that is not a function item runs its values with other
    // handlers than the frames of the run node: a closure with the handlers
    // where it was made, and code of a caller with its own. Code of a caller
    // keeps its own app open: it is a value of the interface, and its caller
    // applies the run again.
    if !matches!(fv, FnVal::Item(..)) {
        let code = matches!(
            fv,
            FnVal::Param(_) | FnVal::ParamResult(_) | FnVal::Capture(_) | FnVal::CaptureResult(_)
        );
        for (i, a) in apps.out.iter_mut().enumerate().skip(at) {
            if !(code && i == at) {
                a.sealed = true;
            }
        }
        let own = if code { own } else { 0 };
        for w in apps.ways.iter_mut().skip(ways + own) {
            w.sealed = true;
        }
    }
    out
}

/// The type of the last result of a value of type `t`: `&u64` for `fn() -> fn()
/// -> &u64`, also in a tuple.
fn last_result(tys: &TyTable, t: TyId) -> TyId {
    match tys.try_get(t) {
        Some(Ty::Fn(f)) => last_result(tys, f.ret),
        Some(Ty::Tuple(ts)) => ts
            .iter()
            .find(|&&x| crate::props::ir_has_fns(tys, x))
            .map_or(t, |&x| last_result(tys, x)),
        _ => t,
    }
}

/// The key of the [`Role::Gret`] root of a result of type `t` of a run of
/// value `fv` (plan stage R0z GENERIC, gret): the parameter (or the capture,
/// with `true`), if `t` holds a reference (also next to a function value, hole
/// hunt round 31), or names a type parameter and holds no function value.
/// `None` for a function type, and for another value or type. A result of a
/// result has the root too (round 31: `let q = m(); q().clear()`).
pub(crate) fn gret_key(tys: &TyTable, fv: &FnVal, t: TyId) -> Option<(u32, bool)> {
    let refs = ir_props(tys, t).holds_refs;
    // A closure can hold a reference in its environment (hole hunt round 87).
    let generic = tys.mentions_param(t) || crate::props::ir_has_fns(tys, t);
    if !(refs || generic) {
        return None;
    }
    match fv {
        FnVal::Param(i) | FnVal::ParamResult(i) => Some((*i, false)),
        FnVal::Capture(i) | FnVal::CaptureResult(i) => Some((*i, true)),
        _ => None,
    }
}

/// True if a run of parameter `i` (with `capture`: of capture `i`) of body
/// `body` can give a reference back. A parameter of a clause has the same key
/// as a parameter of the function around it: this is false if only the clause
/// has such a parameter.
pub(crate) fn gives_refs(
    p: &Program,
    tys: &TyTable,
    body: BodyId,
    (i, capture): (u32, bool),
) -> bool {
    let fv = if capture {
        FnVal::Capture(i)
    } else {
        FnVal::Param(i)
    };
    interface_ty(p, body, &fv).is_some_and(|t| {
        [false, true].iter().any(|&nested| {
            results_in(tys, t, nested)
                .iter()
                .any(|&r| gret_key(tys, &fv, r).is_some())
        })
    })
}

/// The type of the parameter or of the capture of body `body` that `fv` names.
fn interface_ty(p: &Program, body: BodyId, fv: &FnVal) -> Option<TyId> {
    let body = iface_body(p, body);
    let closure = p.closure_of(body);
    match fv {
        FnVal::Param(i) | FnVal::ParamResult(i) => {
            let b = p.body(body)?;
            // Parameter 0 of a closure body is the environment.
            let i = *i as usize + usize::from(closure.is_some());
            b.local(*b.params.get(i)?).map(|d| d.ty)
        }
        FnVal::Capture(k) | FnVal::CaptureResult(k) => {
            let (_, d) = closure?;
            capture_local_ty(p, d.maker, d.captures.get(*k as usize)?)
        }
        _ => None,
    }
}

/// The types of the results of the function values in a value of type `t`,
/// each type one time. With `nested`: the results of the runs of these
/// results.
fn results_in(tys: &TyTable, t: TyId, nested: bool) -> Vec<TyId> {
    /// The most types that the walk looks at.
    const TYPES: usize = 256;
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut work = vec![(t, nested)];
    while let Some((x, nested)) = work.pop() {
        if seen.len() > TYPES || !crate::props::ir_has_fns(tys, x) || !seen.insert((x, nested)) {
            continue;
        }
        if let Some(Ty::Fn(f)) = tys.try_get(x) {
            if nested {
                work.push((f.ret, false));
                work.push((f.ret, true));
            } else {
                out.push(f.ret);
            }
        } else {
            work.extend(parts_of(tys, x).into_iter().map(|y| (y, nested)));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The types of the parts of a value of type `t`: of its fields, elements and
/// type arguments, and the type behind a reference.
pub(super) fn parts_of(tys: &TyTable, t: TyId) -> Vec<TyId> {
    use weft_ir::ty::AdtKind;
    match tys.try_get(t) {
        Some(Ty::Tuple(ts)) => ts.clone(),
        Some(Ty::Array(y, _) | Ty::Slice(y) | Ty::Ref(y)) => vec![*y],
        Some(Ty::Adt(a, args)) => {
            let mut out = args.clone();
            match tys.adts().get(a.index()).map(|d| &d.kind) {
                Some(AdtKind::Struct(fs)) => out.extend(fs.iter().map(|f| f.ty)),
                Some(AdtKind::Enum(vs)) => {
                    out.extend(vs.iter().flat_map(|v| v.fields.iter().copied()));
                }
                Some(AdtKind::Extern { .. }) | None => {}
            }
            out
        }
        _ => Vec::new(),
    }
}

/// True if the call of block `block` of body `body` discards its result (an
/// expression statement).
fn discards(p: &weft_ir::Program, body: BodyId, block: weft_ir::BlockId) -> bool {
    let Some(b) = p.body(body) else {
        return false;
    };
    let Some(TermKind::Call { dest, .. }) = b.blocks.get(block.index()).map(|x| &x.term.kind)
    else {
        return false;
    };
    dest.proj.is_empty()
        && b.local(dest.local)
            .is_some_and(|d| d.kind == weft_ir::LocalKind::Temp(weft_ir::TempKind::Discarded))
}

/// The place of a result of type `t` of a run of value `fv` with key `g`, in
/// the facts of body `body` ([`Role::Gret`]).
fn result_place(cx: &mut Cx<'_>, body: BodyId, fv: &FnVal, g: (u32, bool), t: TyId) -> PlaceId {
    let name = match fv {
        FnVal::Param(i) | FnVal::ParamResult(i) => {
            format!("a result of `{}`", param_name(cx.p, body, *i))
        }
        _ => "a result of a capture".to_string(),
    };
    let generic = !ir_props(cx.tys, t).holds_refs;
    let root = cx.roots.gret(cx.facts, g, &name, (generic, t));
    cx.facts.wildcard(root)
}

/// [`apply_value`] with no seal of the apps (plan stage R0z O97B).
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn apply_value_at(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    fv: &FnVal,
    (callee, cb): (&Operand, BodyId),
    given: Given<'_>,
    ret_ty: Option<TyId>,
    depth: usize,
    apps: &mut Apps,
) -> Result<(), AlphaError> {
    use super::summary::{IPlace, IRoot};
    if depth > RUN_DEPTH {
        return Err(AlphaError::Later(
            "a chain of function values that run each other deeper than 1024 (stage F12; the limit of the resources of plan stage R0z Z10)",
        ));
    }
    let run_args = std::mem::take(&mut apps.run_args);
    apps.deep |= depth > SHALLOW_DEPTH;
    if apps.deep && apps.reached.len() > DEEP_ASKS {
        return Err(AlphaError::Later(
            "a chain of function values deeper than 64 whose run node applies more than 4096 values (the limit of the resources of plan stage R0z Z10)",
        ));
    }
    apps.reached.push(fv.clone());
    if let Some(Some(kids)) = apps.kids.get_mut(depth) {
        kids.insert(fv.clone());
    }
    let at = apps.out.len();
    match apps
        .modes
        .entry((fv.clone(), given.places(), apps.lane, r.holds.key()))
    {
        std::collections::btree_map::Entry::Occupied(e) => {
            let k = *e.get();
            apps.again(fv, k);
            return Ok(());
        }
        std::collections::btree_map::Entry::Vacant(e) => {
            e.insert(at);
        }
    }
    apps.note_app(fv, at);
    let p = cx.p;
    let (body, st) = (r.body, r.st);
    // The places that the value holds from an earlier run. The values that it
    // runs do not get them.
    let holds = r.holds;
    let r = Run0 {
        holds: super::apply::Holds::default(),
        ..r
    };
    match fv {
        FnVal::Unknown
        | FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_) => {
            // The clause of an operation of a handler of a caller (stage
            // R0h): code of a caller with the types of the operation, no row
            // (its effects go to the handlers of the clause) and no
            // environment.
            let op = match (r.op, given, depth) {
                (Some(o), Given::Args(_), 0) if matches!(fv, FnVal::Unknown) => Some(o),
                _ => None,
            };
            let (params, fn_ret, row) = match op {
                Some(o) => (o.params.clone(), Some(o.ret), None),
                None => fn_type(cx, cb, callee),
            };
            let held_params = params.len().max(1);
            let fn_ret = ret_ty.or(fn_ret).unwrap_or_else(|| cx.tys.unit());
            let pairs: Vec<(TyId, TyId)> = params.iter().map(|&t| (t, t)).collect();
            let (summary, mut sigma) = match given {
                Given::Args(_) => {
                    let mut summary =
                        super::unknown::code_of_caller(cx.tys, &params, fn_ret, row.as_deref());
                    // A clause resumes more than once only for a `multi`
                    // operation.
                    if let Some(o) = op {
                        summary.multi = o.multi;
                        summary.unknown_multi = o.multi;
                    }
                    (summary, given_sigma(cx, r, &pairs, given)?)
                }
                Given::Opaque(_, multi) => {
                    // The parameters of the value are not known: one
                    // parameter stands for each place that the run gets.
                    // Stage HELD-NESTED: for the places of the arguments of
                    // a run of a summary (`Apps::run_args`), the parameter
                    // is a reference to a value that holds references. So
                    // the code gets the places that the references at the
                    // given places point into too (`Held`, σ `helds` of
                    // `apply::opaque_sigma`), as a run with the arguments
                    // does (`f(r)` with `r: &Vec<&Vec<u64>>`). Other places
                    // (what the arguments of code of a caller reach) can be
                    // places of the environment of a closure, whose
                    // pointees the code cannot reach as data.
                    let any = cx.tys.unit();
                    // A value whose parameters are all references to plain
                    // data gets no such places: nothing behind them points
                    // anywhere.
                    let plain =
                        !params.is_empty() && params.iter().all(|&t| ref_to_plain(cx.tys, t));
                    let t = if run_args && !plain {
                        let inner = cx.tys.intern(Ty::Ref(any));
                        cx.tys.intern(Ty::Ref(inner))
                    } else {
                        cx.tys.intern(Ty::Ref(any))
                    };
                    let mut summary =
                        super::unknown::code_of_caller(cx.tys, &[t], fn_ret, row.as_deref());
                    summary.multi = multi;
                    summary.unknown_multi = multi;
                    (summary, given_sigma(cx, r, &[(t, t)], given)?)
                }
            };
            // The environment of the value: what its references point into.
            let env: Vec<PlaceId> = match given {
                Given::Args(_) if op.is_some() => Vec::new(),
                // A value of a caller next to a closure in one value (a slot
                // that holds the value of the caller and a closure that the
                // body stored there): the references of the value are the
                // environment of the closure, which its own run applies. The
                // value of the caller has the places of a caller (false
                // positive FP-S2 of the review of stage F13: `let o = s.o`).
                Given::Args(_)
                    if !matches!(fv, FnVal::Unknown)
                        && operand(cx, cb, st, callee)?
                            .flat()
                            .fns
                            .iter()
                            .any(|f| matches!(f, FnVal::Closure(_) | FnVal::Made(_, _))) =>
                {
                    Vec::new()
                }
                Given::Args(_) => {
                    let v = operand(cx, cb, st, callee)?.flat();
                    // The cell of a variable that a closure captures `ByRef`
                    // stands for the value of the variable too.
                    let (cells, held) = cell_values(cx, st, &v.refs)?;
                    // A result of a value of the caller can be a closure that
                    // holds the arguments of its run, and it can change each
                    // place behind them (hole hunt round 30: `let q = v(&s);
                    // q()` with `s: Vec<&Vec<u64>>`).
                    let behind = if matches!(fv, FnVal::ParamResult(_) | FnVal::CaptureResult(_)) {
                        let refs: Vec<PlaceId> = v.refs.iter().copied().collect();
                        super::apply::held_closure(cx, st, &refs)
                    } else {
                        Vec::new()
                    };
                    v.refs
                        .iter()
                        .chain(&behind)
                        .chain(&cells)
                        .chain(&held)
                        .map(|&q| cx.facts.wildcard(q))
                        .collect()
                }
                // The same for a run that a callee does (hole hunt round 61:
                // `let f = m(&v); one(f)`).
                Given::Opaque(..)
                    if matches!(fv, FnVal::ParamResult(_) | FnVal::CaptureResult(_)) =>
                {
                    let mut refs = operand(cx, cb, st, callee)?.flat().refs;
                    refs.extend(holds.refs);
                    let (cells, held) = cell_values(cx, st, &refs)?;
                    let refs: Vec<PlaceId> = refs.into_iter().collect();
                    let behind = super::apply::held_closure(cx, st, &refs);
                    (refs.iter().chain(&behind).chain(&cells).chain(&held))
                        .map(|&q| cx.facts.wildcard(q))
                        .collect()
                }
                Given::Opaque(..) => Vec::new(),
            };
            sigma.ret_ty = ret_ty;
            // A callee runs the value and can give the result back
            // (`call0(f)`). A value of a type parameter has no other place
            // there.
            if ret_ty.is_none() {
                // `callee` has the type of the first value for a run of a
                // result (`fn up(m: fn() -> fn() -> &Vec<u64>) { g(m) }`, where
                // `g` runs `m()()`).
                let of_result = matches!(fv, FnVal::ParamResult(_) | FnVal::CaptureResult(_));
                let t = if of_result {
                    last_result(cx.tys, fn_ret)
                } else {
                    fn_ret
                };
                // The callee can also run a function value inside a list or a
                // struct of the interface (`fn up(c: &Vec<fn() -> &Vec<u64>>)
                // { g(c) }`), or inside a closure of this body that captures
                // it. The type of `callee` does not have the result then.
                let mut ts = vec![t];
                if let Some(whole) = interface_ty(cx.p, r.body, fv) {
                    ts.extend(results_in(cx.tys, whole, of_result));
                }
                for t in ts {
                    if let Some(g) = gret_key(cx.tys, fv, t) {
                        sigma.result = Some(result_place(cx, r.body, fv, g, t));
                    }
                }
            }
            let mut ret = match ret_ty {
                Some(t) => {
                    let mut v = super::apply::ret_value(cx, &summary, &sigma, t)?;
                    let refs = ir_props(cx.tys, t).holds_refs;
                    if refs || crate::props::ir_has_fns(cx.tys, t) {
                        v.top.add_refs(env.iter().copied());
                    }
                    // A result that holds a reference, or whose type names a
                    // type parameter (plan stage R0z GENERIC, gret): a type
                    // argument can make it a reference into a place of the
                    // caller. It also points into a root of its own for the
                    // value, which no node changes (`Role::Gret`). The
                    // fact generator finds where the body holds it across
                    // code of a caller (`factgen::gret`).
                    if let (Some(g), true) = (gret_key(cx.tys, fv, t), depth == 0) {
                        v.top.add_refs([result_place(cx, r.body, fv, g, t)]);
                    }
                    Some(v)
                }
                None => None,
            };
            let ret_dropped = depth == 0 && discards(cx.p, r.body, r.block);
            let ret_rooted =
                depth == 0 && ret_ty.is_some_and(|t| gret_key(cx.tys, fv, t).is_some());
            let run = match (fv, given) {
                (
                    FnVal::Param(i)
                    | FnVal::ParamResult(i)
                    | FnVal::Capture(i)
                    | FnVal::CaptureResult(i),
                    Given::Args(args),
                ) => Some(RunOf {
                    param: *i,
                    capture: matches!(fv, FnVal::Capture(_) | FnVal::CaptureResult(_)),
                    result: matches!(fv, FnVal::ParamResult(_) | FnVal::CaptureResult(_)),
                    places: given_places(cx, body, st, args)?,
                    deep: {
                        let at = given_places(cx, body, st, args)?;
                        super::apply::held_closure(cx, st, &at)
                    },
                    by_arg: Some(
                        args.iter()
                            .map(|a| given_places(cx, body, st, std::slice::from_ref(a)))
                            .collect::<Result<Vec<_>, _>>()?,
                    ),
                    held_by_arg: Some({
                        let mut out = Vec::new();
                        for a in args {
                            let at = given_places(cx, body, st, std::slice::from_ref(a))?;
                            out.push(super::apply::held_closure(cx, st, &at));
                        }
                        out
                    }),
                    held_seen: false,
                    during: (Vec::new(), Vec::new()),
                    multi: summary.multi,
                    task: false,
                    block: r.block,
                    seq: false,
                    seq_loop: false,
                    in_task: false,
                    maybe: false,
                    late: false,
                    caught: false,
                    body: r.body,
                    after: BTreeSet::new(),
                    via_only: false,
                    via: Vec::new(),
                    self_via: true,
                    handled: BTreeSet::new(),
                    kept: Vec::new(),
                    lost: Vec::new(),
                    nodes: Vec::new(),
                    task_id: None,
                    maker: false,
                    ret_changed: false,
                    ret_deep: false,
                    ret_read: false,
                    ret_dropped,
                    ret_rooted,
                }),
                (
                    FnVal::Param(i)
                    | FnVal::ParamResult(i)
                    | FnVal::Capture(i)
                    | FnVal::CaptureResult(i),
                    Given::Opaque(ps, _),
                ) => Some(RunOf {
                    param: *i,
                    capture: matches!(fv, FnVal::Capture(_) | FnVal::CaptureResult(_)),
                    result: matches!(fv, FnVal::ParamResult(_) | FnVal::CaptureResult(_)),
                    places: ps.to_vec(),
                    by_arg: None,
                    // Code of a caller can put a reference that it gets into a
                    // new value and give that to the function value (hole hunt
                    // round 30: `fn slot(u, f) { let s = [u]; f(&s) }`).
                    held_by_arg: (!run_args).then(|| vec![ps.to_vec(); held_params]),
                    held_seen: false,
                    during: (Vec::new(), Vec::new()),
                    deep: super::apply::held_closure(cx, st, ps),
                    multi: summary.multi,
                    task: false,
                    block: r.block,
                    seq: false,
                    seq_loop: false,
                    in_task: false,
                    maybe: false,
                    late: false,
                    caught: false,
                    body: r.body,
                    after: BTreeSet::new(),
                    via_only: false,
                    via: Vec::new(),
                    self_via: true,
                    handled: BTreeSet::new(),
                    kept: Vec::new(),
                    lost: Vec::new(),
                    nodes: Vec::new(),
                    task_id: None,
                    maker: false,
                    ret_changed: false,
                    ret_deep: false,
                    ret_read: false,
                    ret_dropped,
                    ret_rooted,
                }),
                _ => None,
            };
            // The code can run each function value that the arguments
            // reach, more than once, and give the result one of them.
            let mut reach = BTreeSet::new();
            let mut reach_at = BTreeSet::new();
            if let Given::Args(args) = given {
                for a in args {
                    reach.extend(reach_fns(cx, body, st, a)?);
                    reach_at.extend(reach_refs(cx, body, st, a)?);
                }
            }
            if let (Some(t), Some(rt)) = (ret.take(), ret_ty) {
                let mut fs = reach.clone();
                // The result of a run of a value of the interface: a value
                // that the run of the value of the caller gives (part
                // `runs`: the caller applies the results too, part `ret`
                // gives them back). The caller knows these values, so the
                // result is not `Unknown` (second review of the ABC
                // preview: `Unknown` there made code of a caller change the
                // environment of each closure that the result reaches).
                // A run of a value of a parameter gives a result of it
                // (`FnVal::ParamResult`): a run of the result is not a run of
                // the parameter again.
                // A run of a value of a capture gives a result of it
                // (`FnVal::CaptureResult`, issue #147).
                fs.insert(match fv {
                    FnVal::Param(i) | FnVal::ParamResult(i) => FnVal::ParamResult(*i),
                    FnVal::Capture(k) | FnVal::CaptureResult(k) => FnVal::CaptureResult(*k),
                    other => other.clone(),
                });
                ret = Some(with_fns(cx, t, rt, (fs, reach_at)));
            }
            let name = match callee {
                _ if op.is_some() => op.map(|o| o.name.clone()).unwrap_or_default(),
                Operand::Copy(q) | Operand::Move(q) => p
                    .bodies
                    .get(cb.index())
                    .and_then(|b| b.locals.get(q.local.index()))
                    .and_then(|d| d.name.clone())
                    .unwrap_or_else(|| "the function value".to_string()),
                Operand::Const(_) => "the function value".to_string(),
            };
            let multi = summary.multi;
            let me = apps.out.len();
            apps.out.push(Applied {
                kind: super::apply::RunKind::Unknown,
                name,
                sigma,
                summary,
                ret,
                muts: Vec::new(),
                stores: Vec::new(),
                rebinds: Vec::new(),
                late_parts: BTreeSet::new(),
                uses: Vec::new(),
                once: Vec::new(),
                once_args: Vec::new(),
                again: false,
                seq: false,
                seq_loop: false,
                order: false,
                late: false,
                then: false,
                before: false,
                run,
                code: true,
                lends: env,
                put_fns: Vec::new(),
                reads: caller_reads(cx, body)?,
                deep: Vec::new(),
                task_run: None,
                callee_param: None,
                closure: None,
                during_writes: Vec::new(),
                during_reads: Vec::new(),
                turns: super::summary::Turns::default(),
                between: Vec::new(),
                behind: Vec::new(),
                rest_writes: Vec::new(),
                rest_reads: Vec::new(),
                rest_caught: false,
                given_writes: Vec::new(),
                given_reads: Vec::new(),
                given_race: false,
                to_code: false,
                over: Vec::new(),
                over_apart: false,
                held: Vec::new(),
                later: Vec::new(),
                via_twice: false,
                maker_tasks: Vec::new(),
                maker_hows: Vec::new(),
                reach: Vec::new(),
                callee_capture: None,
                cap_reach: Vec::new(),
                nested: None,
                task_how: None,
                handled: BTreeSet::new(),
                // An unknown value can be a closure: it performs with the
                // handlers where it was made (plan stage R0z O97B).
                sealed: matches!(fv, FnVal::Unknown),
                made: false,
                alt: false,
                open_row: row.is_none(),
                unsure: false,
                once_unsure: Vec::new(),
                once_refs: Vec::new(),
                once_refs_unsure: false,
                once_twice: Vec::new(),
                stand_in: matches!(fv, FnVal::Unknown)
                    && matches!(given, Given::Opaque(..))
                    && depth > 1,
                ops: None,
            });
            let places = match given {
                Given::Args(args) => {
                    let mut ps = given_places(cx, body, st, args)?;
                    let c = cx.roots.caller(cx.facts);
                    ps.push(cx.facts.wildcard(c));
                    ps
                }
                Given::Opaque(ps, _) => ps.to_vec(),
            };
            // Code of a caller can run each value on another thread, two
            // times at once, at the same time as the others (ADR 0006). A
            // value that can race (`task_unsafe`) makes each value of the
            // arguments a task of the call: the call of a function value
            // applies them at its task nodes, in the worst way, one task for
            // each argument (stage R0f, `factgen::templates::value_slots`).
            // Else they run as plain code more than once.
            // A value of this body that reads a place runs as a task too
            // when the code gets places: the code can change them while the
            // task reads them (stage R0f fix, B1 of the review of R0f).
            // The places that the code gets in the arguments with no
            // function value: a place that only the environment of a value
            // reaches is no place that the code can change by itself.
            let mut data_places: Vec<PlaceId> = Vec::new();
            if let Given::Args(args) = given {
                let mut data = Vec::new();
                for a in args {
                    if reach_fns(cx, body, st, a)?.is_empty() {
                        data.push(a.clone());
                    }
                }
                data_places = given_places(cx, body, st, &data)?;
                data_places.sort();
                data_places.dedup();
            }
            let gets_places = !data_places.is_empty();
            // The values that each argument holds, and what their runs give
            // back (`with_results`): the code can run each one, so each one
            // is a value of the argument (its operand, its task, `via`). A
            // closure that a callee made, also one that a run of such a
            // value gives back, has the environment of the argument.
            let mut arg_all: Vec<BTreeSet<FnVal>> = Vec::new();
            if let Given::Args(args) = given {
                for a in args {
                    let own = reach_fns(cx, body, st, a)?;
                    let a_env: Vec<PlaceId> = reach_refs(cx, body, st, a)?.into_iter().collect();
                    arg_all.push(with_results(cx, Run0 { env: &a_env, ..r }, own)?);
                }
            }
            let mut as_tasks = false;
            for g in reach.iter().chain(arg_all.iter().flatten()) {
                if matches!(g, FnVal::Unknown) {
                    continue;
                }
                if task_unsafe(cx, g) || (gets_places && local_reads(cx, g)) {
                    as_tasks = true;
                }
            }
            if as_tasks && depth > 0 {
                note_task_run();
                as_tasks = false;
            }
            // The argument of each value, and the places of the arguments.
            let mut arg_of: BTreeMap<FnVal, u32> = BTreeMap::new();
            let mut fn_args: BTreeSet<u32> = BTreeSet::new();
            let mut all_places: Vec<PlaceId> = Vec::new();
            if let (true, Given::Args(args)) = (as_tasks, given) {
                for (k, all) in arg_all.iter().enumerate().take(args.len()) {
                    let k = u32::try_from(k).unwrap_or(u32::MAX);
                    for f in all {
                        fn_args.insert(k);
                        arg_of.entry(f.clone()).or_insert(k);
                    }
                }
                all_places.clone_from(&data_places);
            }
            // The code of a clause has no operand of its own: a value runs
            // with the operand of the argument that gives it (stage R0h).
            // A closure that a callee made (`FnVal::Made`) holds its
            // environment in its value: it runs with the operand of the
            // argument that holds it, not with the operand of the code. Two
            // arguments that hold one such value can have two environments,
            // which one operand does not give.
            // The code can run what each value gives back too (issue #144):
            // a run of a parameter of the summary runs the value only.
            let mut env: BTreeSet<PlaceId> = BTreeSet::new();
            if let Given::Args(args) = given {
                for a in args {
                    env.extend(reach_refs(cx, body, st, a)?);
                }
            }
            let env: Vec<PlaceId> = env.into_iter().collect();
            // The operand of each value (`arg_all`).
            let mut src_of: BTreeMap<FnVal, Operand> = BTreeMap::new();
            if let Given::Args(args) = given {
                let mut made_args: BTreeMap<FnVal, usize> = BTreeMap::new();
                for (a, all) in args.iter().zip(&arg_all) {
                    let own = reach_fns(cx, body, st, a)?;
                    for f in all {
                        if matches!(f, FnVal::Made(..)) {
                            *made_args.entry(f.clone()).or_default() += 1;
                        } else if op.is_none() || !own.contains(f) {
                            continue;
                        }
                        src_of.entry(f.clone()).or_insert_with(|| a.clone());
                    }
                }
                if made_args.values().any(|&n| n > 1) {
                    return Err(AlphaError::Later(
                        "two arguments of code of a caller hold one closure that a callee made: one operand does not give the two environments (corpus 471)",
                    ));
                }
            }
            let reach_runs = with_results(cx, Run0 { env: &env, ..r }, reach.clone())?;
            for g in &reach_runs {
                if matches!(g, FnVal::Unknown) {
                    continue;
                }
                let start = apps.out.len();
                let src = src_of.get(g).unwrap_or(callee);
                // Plan stage R0z C10: the closure that the code of a
                // parameter gets can have the self form.
                let saved = apps.self_code.take();
                apps.self_code =
                    super::reentry::self_code(cx, r, fv, g, (callee, cb), given, depth);
                let asked = apps.reached.len();
                let applied = apply_value(
                    cx,
                    r,
                    g,
                    (src, cb),
                    Given::Opaque(&places, multi),
                    None,
                    depth + 1,
                    apps,
                );
                apps.self_code = saved;
                applied?;
                // The code can read and change what the value gives back, as
                // it reads and lends the places that it gets (issue #156).
                if let Some(a) = apps.out.get(start).filter(|a| a.run.is_none()) {
                    let (sum, sg) = (a.summary.clone(), a.sigma.clone());
                    let at = super::apply::ret_places(cx, &sum, &sg)?;
                    if let Some(u) = apps.out.get_mut(me) {
                        u.sigma.ret_lent.extend(at);
                        u.sigma.ret_lent.sort();
                        u.sigma.ret_lent.dedup();
                    }
                }
                // The code that gets the value (stage R0e fix 3, H19): a value
                // of the interface, and the arguments that give the value. A
                // caller that knows the code counts its runs of them.
                let mut via = Vec::new();
                let code = match fv {
                    FnVal::Param(i) => Some((*i, false, false)),
                    FnVal::Capture(i) => Some((*i, true, false)),
                    FnVal::ParamResult(i) => Some((*i, false, true)),
                    FnVal::CaptureResult(i) => Some((*i, true, true)),
                    _ => None,
                };
                // Only a value that the argument holds itself: a value that a
                // run of it gives back (`arg_all`) has no `via`, so a caller
                // that knows the code keeps the worst way for its runs.
                if let (Some((value, capture, result)), Given::Args(args)) = (code, given) {
                    for (k, a) in args.iter().enumerate() {
                        if reach_fns(cx, body, st, a)?.contains(g) {
                            via.push(super::summary::Via {
                                value,
                                capture,
                                result,
                                arg: u32::try_from(k).unwrap_or(u32::MAX),
                                again: cx.cycles.has(body, r.block),
                            });
                        }
                    }
                }
                // The node applied a value before, for another argument (`k(||
                // f(), f)`, hole hunt round 38): it has no new app, and its app
                // gets the names of this argument too.
                let all = apps.runs_of(&(start..start), &(asked..apps.reached.len()));
                for k in all.into_iter().filter(|&k| k < start) {
                    if let Some(x) = apps.out.get_mut(k).and_then(|a| a.run.as_mut()) {
                        for v in &via {
                            let same =
                                |h: &&mut super::summary::Via| (h.key(), h.arg) == (v.key(), v.arg);
                            match x.via.iter_mut().find(same) {
                                Some(h) => h.again = true,
                                None => x.via.push(super::summary::Via {
                                    again: true,
                                    ..v.clone()
                                }),
                            }
                        }
                        x.via.sort();
                    }
                }
                let worst = arg_of.get(g).map(|&k| {
                    (
                        k,
                        TaskOf {
                            thread: true,
                            twice: true,
                            apart: false,
                            many: true,
                            own_many: false,
                            seq: true,
                            foreign: true,
                            clause: false,
                            with: fn_args
                                .iter()
                                .filter(|&&j| j != k)
                                .map(|&j| (j, false))
                                .collect(),
                            writes: all_places.clone(),
                            reads: all_places.clone(),
                            waits: BTreeSet::new(),
                        },
                    )
                });
                for (k, a) in apps.out.iter_mut().enumerate().skip(start) {
                    if let Some((arg, how)) = &worst {
                        a.task_run = Some(usize::MAX);
                        a.callee_param = Some(*arg);
                        a.task_how = Some(how.clone());
                    }
                    a.to_code = true;
                    a.again = true;
                    a.seq = true;
                    a.seq_loop = true;
                    a.kind = super::apply::RunKind::Run;
                    // Code of a caller can drop the value with no run.
                    if let Some(r) = a.run.as_mut() {
                        // The code is the value itself (issue #165): each
                        // `via` entry names the value of the run.
                        r.self_via &= !via.is_empty()
                            && via.iter().all(|v| v.key() == (r.param, r.capture, false));
                        r.task = true;
                        r.maybe = true;
                        r.late = true;
                        r.via_only = true;
                        // A value that the given value runs in turn can
                        // run more than once in each run of it: `via` with
                        // `again` (each run of the code that runs the given
                        // value counts two runs), so a caller that knows the
                        // code still counts no run where the code runs no
                        // argument (ONCE-a).
                        if k == start {
                            r.via.clone_from(&via);
                        } else {
                            r.via = via
                                .iter()
                                .map(|v| super::summary::Via {
                                    again: true,
                                    ..v.clone()
                                })
                                .collect();
                        }
                    }
                }
            }
            // The code can run a `once` value of an argument more than once:
            // the run moves the argument, and the run again uses it (W0502).
            if let Given::Args(args) = given {
                for a in args {
                    let once = reach_fns(cx, body, st, a)?
                        .into_iter()
                        .find(|g| once_value(p, g));
                    let at = once.and_then(|g| apps.seen.get(&g).copied());
                    if let Some(app) = at.and_then(|k| apps.out.get_mut(k)) {
                        app.once_args.push((body, a.clone()));
                    }
                }
            }
            Ok(())
        }
        FnVal::Item(f, targs) => {
            let r = Run0 { from: None, ..r };
            let summary = cx.sums.get(*f).map_err(AlphaError::Later)?.clone();
            let decl = p
                .fns
                .get(f.index())
                .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))?;
            // An intrinsic as a value (RT17) applies its summary: it runs
            // its block once (`super::sig::intrinsic`, plan stage F19).
            let pairs: Vec<(TyId, TyId)> = decl
                .params
                .iter()
                .map(|&t| (t, crate::irbuild::subst(cx.tys, t, targs)))
                .collect();
            let mut sigma = given_sigma(cx, r, &pairs, given)?;
            sigma.cyclic = cx.cycles.has(body, r.block);
            if summary.ret_in_frame() {
                let frame = cx.roots.frame(cx.facts, r.inst, &decl.name);
                sigma.frame = Some(frame);
                frame_held(cx, frame, &summary, &sigma)?;
            }
            sigma.ret_ty = ret_ty;
            let ret = match ret_ty {
                Some(t) => {
                    let v = super::apply::ret_value(cx, &summary, &sigma, t)?;
                    let fs = ret_fns(cx, r, &summary, given, &mut |_, _| {
                        Ok((BTreeSet::from([FnVal::Unknown]), BTreeSet::new()))
                    })?;
                    let mut v = with_fns(cx, v, t, fs);
                    v.top.many |= rets_many(cx, r, (&summary.ret.fns, summary.ret.many), given)?;
                    Some(v)
                }
                None => None,
            };
            let muts = super::apply::muts(cx, &summary, &sigma)?;
            let mut stores = super::apply::stores(cx, &summary, &sigma, &muts)?;
            let (put_refs, put_fns) =
                put_values(cx, r, &summary, &mut sigma, given, &mut |_, _| {
                    Ok((BTreeSet::from([FnVal::Unknown]), BTreeSet::new()))
                })?;
            stores.extend(put_refs);
            let name = decl
                .name
                .rsplit('.')
                .next()
                .unwrap_or(&decl.name)
                .to_string();
            let runs = summary.runs.clone();
            apps.out.push(Applied {
                kind: super::apply::RunKind::Item,
                name,
                sigma: sigma.clone(),
                summary,
                ret,
                muts,
                stores,
                rebinds: Vec::new(),
                late_parts: BTreeSet::new(),
                uses: Vec::new(),
                once: Vec::new(),
                once_args: Vec::new(),
                again: false,
                seq: false,
                seq_loop: false,
                order: false,
                late: false,
                then: false,
                before: false,
                run: None,
                code: false,
                lends: Vec::new(),
                put_fns,
                reads: Vec::new(),
                deep: Vec::new(),
                task_run: None,
                callee_param: None,
                closure: None,
                during_writes: Vec::new(),
                during_reads: Vec::new(),
                turns: super::summary::Turns::default(),
                between: Vec::new(),
                behind: Vec::new(),
                rest_writes: Vec::new(),
                rest_reads: Vec::new(),
                rest_caught: false,
                given_writes: Vec::new(),
                given_reads: Vec::new(),
                given_race: false,
                to_code: false,
                over: Vec::new(),
                over_apart: false,
                held: Vec::new(),
                later: Vec::new(),
                via_twice: false,
                maker_tasks: Vec::new(),
                maker_hows: Vec::new(),
                reach: Vec::new(),
                callee_capture: None,
                cap_reach: Vec::new(),
                nested: None,
                task_how: None,
                handled: BTreeSet::new(),
                sealed: false,
                made: false,
                alt: false,
                open_row: false,
                stand_in: false,
                unsure: false,
                once_unsure: Vec::new(),
                once_refs: Vec::new(),
                once_refs_unsure: false,
                once_twice: Vec::new(),
                ops: crate::factgen::frames::item_row_ops(cx.p, cx.tys, *f),
            });
            let first = apps.out.len() - 1;
            let back = apply_runs(
                cx,
                r,
                &runs,
                &sigma,
                &mut |cx, run| param_fns(cx, r, run, given),
                &|_| false,
                depth,
                apps,
            );
            ret_changed_into(cx, apps, first, back, &[])
        }
        FnVal::Closure(c) | FnVal::Made(c, _) => {
            let from = match fv {
                FnVal::Made(_, site) => *site,
                _ => None,
            };
            let r = Run0 { from, ..r };
            let made = matches!(fv, FnVal::Made(_, _));
            let summary = cx.sums.closure(*c).map_err(AlphaError::Later)?.clone();
            let ret_fns_out = summary.ret.fns.clone();
            let put_fns_out = summary.put_fns.clone();
            let decl = p
                .closures
                .get(c.index())
                .ok_or_else(|| AlphaError::BadPlace(format!("no closure c{}", c.0)))?;
            // S-direct (stage RCODE-P1): the closure gets the function
            // values of its arguments at this run node.
            // The closure performs nothing, also through a callee: a clause of
            // the maker could change a capture while it runs (review of
            // RCODE-P1).
            // Stage HELD-NESTED: a closure with a scope inside performs
            // `Async` (its spawns and the wait of the scope). If no
            // `handle` of the program serves `Async`, the runtime handles
            // these operations, and no clause runs while the closure runs.
            // The tasks of the closure must end in its run (no part
            // `tasks`).
            let quiet = summary.performs.is_empty()
                || (summary.tasks.is_empty()
                    && summary.performs.iter().all(|pf| pf.effect == "Async")
                    && !async_handled_at(cx.p, cx.tys, body));
            // Issue #169: each function item that gets a closure that the
            // body makes keeps the value nowhere, so the closure runs only
            // in the run of this closure.
            let kept = cx.hx.seed_given.get(c).is_some_and(|g| {
                g.iter()
                    .any(|&(f, _, back)| cx.sums.get(f).map_or(true, |s| !keeps_nowhere(s, back)))
            });
            // The parameters whose seed has each function value of the
            // argument of this node (stage ALIASRUN). The facts of the body
            // run these values at the run nodes of the parameter, as they run
            // the value of a capture. So the check of the body finds a write
            // of such a value that makes a reference into a capture invalid
            // (W0301), and the node does not also give that place of
            // `Run::kept` (W0312). A reference into a parameter stays: only
            // the caller sees an alias of two parameters.
            let mut seeded: BTreeSet<u32> = BTreeSet::new();
            if let (false, Given::Args(args), true) =
                (made, given, quiet && !kept && cx.hx.seed_ok.0.contains(c))
            {
                for (k, a) in args.iter().enumerate() {
                    let k = u32::try_from(k).unwrap_or(u32::MAX);
                    if fn_param(cx, *c, k) {
                        let fns = operand(cx, body, st, a)?.flat().fns;
                        if !fns.is_empty() && fns.iter().all(|f| seed_fn(cx, f)) {
                            seeded.insert(k);
                        }
                        note_param_seed(cx, *c, k, fns);
                    } else if fns_param(cx, *c, k) {
                        // The function values of each part of the
                        // argument (stage R0zrm P101).
                        let arg = operand(cx, body, st, a)?;
                        let fns = arg.flat().fns;
                        if !fns.is_empty() && fns.iter().all(|f| seed_fn(cx, f)) {
                            seeded.insert(k);
                        }
                        let t = seed_tree(cx, &arg);
                        note_seed_tree(cx, *c, k, &t);
                    }
                }
            }
            let mut sigma = if let FnVal::Made(_, site) = fv {
                super::apply::made_sigma(
                    cx,
                    body,
                    st,
                    *c,
                    (callee, cb),
                    given,
                    (r.inst, super::apply::VarState::Run(*site), holds),
                )?
            } else {
                super::apply::closure_sigma(cx, body, st, *c, (callee, cb), given, r.inst)?
            };
            sigma.cyclic = cx.cycles.has(body, r.block);
            // A clause that the node runs can get a reference into a local
            // of the closure (a perform through a captured capability, plan
            // stage F16, `clause::given`).
            let gives = summary.gives_frame
                && summary
                    .performs
                    .iter()
                    .any(|pf| matches!(pf.cap, super::summary::CapIface::Cap(_)));
            if summary.ret_in_frame() || gives {
                sigma.frame = Some(cx.roots.frame(cx.facts, r.inst, "the closure"));
            }
            sigma.ret_ty = ret_ty;
            let ret = match ret_ty {
                Some(t) => {
                    let v = super::apply::ret_value(cx, &summary, &sigma, t)?;
                    let callee_v = operand(cx, cb, st, callee)?.flat();
                    let mut callee_refs = callee_v.refs.clone();
                    callee_refs.extend(reach_refs(cx, cb, st, callee)?);
                    let mut fs = ret_fns(cx, r, &summary, given, &mut |cx, k| {
                        let env = capture_env(&sigma, k);
                        let r = Run0 { env: &env, ..r };
                        let fns = capture_fns(cx, r, *c, k, made, &callee_v.fns)?;
                        let refs = capture_refs(cx, r, *c, k, made, &callee_refs)?;
                        Ok((fns, refs))
                    })?;
                    // A closure that only the environment of the callee holds
                    // does not run here: it gives back no linear closure.
                    if fs.0.iter().any(|f| linear_closure(cx, f))
                        && !can_be_literal(cx, cb, callee, *c)
                    {
                        fs.0.retain(|f| !linear_closure(cx, f));
                    }
                    let mut v = with_fns(cx, v, t, fs);
                    v.top.many |= rets_many(cx, r, (&summary.ret.fns, summary.ret.many), given)?
                        || (callee_v.many
                            && summary
                                .ret
                                .fns
                                .iter()
                                .any(|f| matches!(f, super::summary::RetFn::Capture(_))));
                    // A capture gives back the value of its variable.
                    for f in &summary.ret.fns {
                        if let (super::summary::RetFn::Capture(k), false) = (f, made) {
                            if let Some(cap) = decl.captures.get(*k as usize) {
                                let of = cx.hx.waiting.of_maker(cx.p, decl.maker, st);
                                let x = place_value(cx, decl.maker, &of, &cap.source)?;
                                let x = x.flat();
                                v.top.many |= x.many;
                                if summary.ret.fns.len() == 1 {
                                    v.top.inner = x.inner;
                                }
                            }
                        }
                    }
                    Some(v)
                }
                None => None,
            };
            let muts = super::apply::muts(cx, &summary, &sigma)?;
            let generic: Vec<PlaceId> = muts
                .iter()
                .map(|(q, _)| *q)
                .filter(|&q| generic_place(cx, q))
                .collect();
            let results = if generic.is_empty() {
                Vec::new()
            } else {
                results_in_reach(cx, st, &sigma)?
            };
            // The new value of each capture that the body rebinds on each
            // path: a whole local of the maker gets it (a strong update).
            let mut rebinds = Vec::new();
            let mut late_parts: BTreeSet<Key> = BTreeSet::new();
            let mut whole: Vec<(u32, Key)> = Vec::new();
            for &k in summary.rebinds.iter().filter(|_| !made) {
                let Some(cap) = decl.captures.get(k as usize) else {
                    continue;
                };
                if !cap.source.proj.is_empty()
                    || alpha::env_capture(p, decl.maker, &cap.source).is_some()
                {
                    continue;
                }
                let key = key(p, decl.maker, cap.source.local)?;
                let ty = p
                    .bodies
                    .get(key.0.index())
                    .and_then(|b| b.locals.get(key.1.index()))
                    .map(|d| d.ty);
                let mut v = AbsVal::of_type(ty.is_some_and(|t| ir_props(cx.tys, t).linear));
                let root = IPlace::root(IRoot::Capture(k));
                if ty.is_some_and(|t| crate::props::ir_has_fns(cx.tys, t)) {
                    // The values that the body puts into the capture (part
                    // `put_fns`), else a value that the analysis does not know
                    // (follow-up F13.2: `let set = || { g = grow }; set();
                    // g(w)` runs `grow`, not code of a caller).
                    let put = summary
                        .put_fns
                        .iter()
                        .find(|(into, _)| *into == root)
                        .map(|(_, rets)| rets.clone());
                    match put {
                        Some(rets) => {
                            let callee_v = operand(cx, cb, st, callee)?.flat();
                            let mut callee_refs = callee_v.refs.clone();
                            callee_refs.extend(reach_refs(cx, cb, st, callee)?);
                            let (mut fns, refs) = rets_fns(cx, r, &rets, given, &mut |cx, j| {
                                let env = capture_env(&sigma, j);
                                let r = Run0 { env: &env, ..r };
                                let fns = capture_fns(cx, r, *c, j, made, &callee_v.fns)?;
                                let refs = capture_refs(cx, r, *c, j, made, &callee_refs)?;
                                Ok((fns, refs))
                            })?;
                            if let Some(t) = ty {
                                drop_makers(cx, &mut fns, t);
                            }
                            v.fns.extend(fns);
                            // The environments of the closures there
                            // (`|| { g = f }` with a closure `f`).
                            v.add_refs(refs);
                            v.add_refs(opaque_env(cx, &sigma, &rets, given));
                            if v.fns.is_empty() {
                                v.fns.insert(FnVal::Unknown);
                            }
                        }
                        None => {
                            v.fns.insert(FnVal::Unknown);
                        }
                    }
                }
                for (into, refs) in &summary.puts {
                    if *into == root {
                        for r in refs {
                            v.add_refs(super::apply::iplaces(cx, &sigma, r)?);
                        }
                    }
                }
                // A closure that the body puts there and that moves a value
                // that can be linear into its environment is a linear value
                // (`let set = || { g = || commit(t) }; set()`).
                if v.fns.iter().any(|f| linear_closure(cx, f)) {
                    v.linear = true;
                    v.empty = false;
                }
                if ty.is_some_and(|t| cx.tys.mentions_param(t)) {
                    v.add_refs(results.iter().copied());
                }
                whole.push((k, key));
                rebinds.push((key, Tree::leaf(v)));
                if summary.late_parts.contains(&k) {
                    late_parts.insert(key);
                }
            }
            // The other values that the body puts into a place of the caller
            // (a weak update).
            let mut stores: Vec<(PlaceId, Vec<PlaceId>)> = Vec::new();
            if !results.is_empty() {
                stores.extend(generic.iter().map(|&q| (q, results.clone())));
            }
            for (into, refs) in &summary.puts {
                if let IRoot::Capture(k) = into.root {
                    if into.steps.is_empty() && whole.iter().any(|(j, _)| *j == k) {
                        continue;
                    }
                }
                let mut rs = Vec::new();
                for r in refs {
                    rs.extend(super::apply::iplaces(cx, &sigma, r)?);
                }
                rs.sort();
                rs.dedup();
                if rs.is_empty() {
                    continue;
                }
                for q in super::apply::iplaces(cx, &sigma, into)? {
                    stores.push((q, rs.clone()));
                }
            }
            // A closure that a closure made and gave back can capture a
            // variable of this body through its makers: the run uses the
            // value that the variable has now (hole hunt round 69).
            let uses: Vec<(u32, BodyId, Place)> = summary
                .uses
                .iter()
                .filter_map(|&k| decl.captures.get(k as usize).map(|c| (k, c)))
                .filter(|(_, cap)| {
                    matches!(
                        cap.mode,
                        weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef
                    )
                })
                .filter_map(|(k, cap)| {
                    let (at, src) = if made {
                        super::apply::shared_source(cx, *c, k as usize, body)?
                    } else {
                        (decl.maker, cap.source.clone())
                    };
                    Some((k, at, src))
                })
                .collect();
            // The function values that the body puts into places of the
            // caller (stage F13): a capture gives the values of its source.
            let mut put_fns = Vec::new();
            if !summary.put_fns.is_empty() {
                let callee_v = operand(cx, cb, st, callee)?.flat();
                let mut callee_refs = callee_v.refs.clone();
                callee_refs.extend(reach_refs(cx, cb, st, callee)?);
                for (into, rets) in &summary.put_fns {
                    let (fns, refs) = rets_fns(cx, r, rets, given, &mut |cx, k| {
                        let env = capture_env(&sigma, k);
                        let r = Run0 { env: &env, ..r };
                        let fns = capture_fns(cx, r, *c, k, made, &callee_v.fns)?;
                        let refs = capture_refs(cx, r, *c, k, made, &callee_refs)?;
                        Ok((fns, refs))
                    })?;
                    if fns.is_empty() {
                        continue;
                    }
                    // The places that the environments of the values point
                    // into (`hold(|h| l.push(h))`, where `hold` gives a
                    // closure over its own local).
                    let mut rs: Vec<PlaceId> = refs.into_iter().collect();
                    rs.extend(opaque_env(cx, &sigma, rets, given));
                    rs.sort();
                    rs.dedup();
                    if let IRoot::Result(i, capture) = into.root {
                        sigma.result_fns.push(((i, capture), fns, rs));
                        continue;
                    }
                    for q in super::apply::iplaces(cx, &sigma, into)? {
                        if !rs.is_empty() {
                            stores.push((q, rs.clone()));
                        }
                        put_fns.push((q, fns.clone()));
                    }
                }
            }
            let mut runs = summary.runs.clone();
            let callee_fns = operand(cx, cb, st, callee)?.flat().fns;
            for run in &mut runs {
                // The body of a closure that a callee made does not know the
                // values of its captures, and no body knows a value of a
                // caller: the node gives each place.
                let known = !run.result
                    && !made
                    && if run.capture {
                        let env = capture_env(&sigma, run.param);
                        let r = Run0 { env: &env, ..r };
                        capture_fns(cx, r, *c, run.param, made, &callee_fns)?
                            .iter()
                            .all(|f| matches!(f, FnVal::Item(..) | FnVal::Closure(_)))
                    } else {
                        seeded.contains(&run.param)
                    };
                if known {
                    let own = |x: &super::summary::IPlace| {
                        !matches!(
                            x.root,
                            super::summary::IRoot::Capture(_)
                                | super::summary::IRoot::CaptureCell(_)
                                | super::summary::IRoot::CaptureHeld(_)
                                | super::summary::IRoot::CaptureDeep(_)
                        )
                    };
                    run.kept.retain(own);
                    // The result of a capture too: the body knows where it
                    // points (hole hunt round 31).
                    if run.capture {
                        run.over.retain(own);
                    }
                }
            }
            let deep = capture_chains(cx, decl, &sigma);
            let first = apps.out.len();
            apps.out.push(Applied {
                kind: super::apply::RunKind::Closure,
                name: "the closure".to_string(),
                sigma: sigma.clone(),
                summary,
                ret,
                muts,
                stores,
                rebinds,
                late_parts,
                uses,
                once: Vec::new(),
                once_args: Vec::new(),
                again: false,
                seq: false,
                seq_loop: false,
                order: false,
                late: false,
                then: false,
                before: false,
                run: None,
                code: false,
                lends: Vec::new(),
                put_fns,
                reads: Vec::new(),
                deep,
                task_run: None,
                callee_param: None,
                closure: Some(*c),
                during_writes: Vec::new(),
                during_reads: Vec::new(),
                turns: super::summary::Turns::default(),
                between: Vec::new(),
                behind: Vec::new(),
                rest_writes: Vec::new(),
                rest_reads: Vec::new(),
                rest_caught: false,
                given_writes: Vec::new(),
                given_reads: Vec::new(),
                given_race: false,
                to_code: false,
                over: Vec::new(),
                over_apart: false,
                held: Vec::new(),
                later: Vec::new(),
                via_twice: false,
                maker_tasks: Vec::new(),
                maker_hows: Vec::new(),
                reach: Vec::new(),
                callee_capture: None,
                cap_reach: Vec::new(),
                nested: None,
                task_how: None,
                handled: BTreeSet::new(),
                sealed: false,
                made,
                alt: false,
                open_row: false,
                stand_in: false,
                unsure: false,
                once_unsure: Vec::new(),
                once_refs: Vec::new(),
                once_refs_unsure: false,
                once_twice: Vec::new(),
                ops: None,
            });
            // A closure that a callee made holds the values that it runs in
            // its own value: a run of a capture runs each value of the callee
            // with the places of the run (follow-up F13.2: they are known
            // values of the body, not code of a caller). A capture that runs
            // more than once makes each run happen again.
            if made {
                if runs.iter().any(|x| x.capture && x.many) {
                    for a in &mut apps.out {
                        a.again = true;
                        a.seq = true;
                        a.seq_loop = true;
                    }
                }
                let held = operand(cx, cb, st, callee)?.flat().fns;
                let back = apply_runs(
                    cx,
                    r,
                    &runs,
                    &sigma,
                    &mut |cx, run| {
                        if run.capture {
                            let at = capture_env(&sigma, run.param);
                            let fns = made_fns(cx, r, (*c, run.param), &held, &at)?;
                            Ok(Some((fns, callee.clone(), cb)))
                        } else {
                            param_fns(cx, r, run, given)
                        }
                    },
                    &|run| run.capture,
                    depth,
                    apps,
                );
                ret_changed_into(cx, apps, first, back, &whole)?;
                return once_moves(
                    cx,
                    r,
                    (*c, true),
                    &runs,
                    (ret_ty, &ret_fns_out, &put_fns_out),
                    (apps, first),
                );
            }
            let maker = decl.maker;
            // The `ByMove` captures: the value of the closure holds their
            // values, as for a closure that a callee made (hole C1-H4).
            let by_move: BTreeSet<u32> = decl
                .captures
                .iter()
                .enumerate()
                .filter(|(_, cap)| cap.mode == weft_ir::CaptureMode::ByMove)
                .map(|(k, _)| u32::try_from(k).unwrap_or(u32::MAX))
                .collect();
            let back = apply_runs(
                cx,
                r,
                &runs,
                &sigma,
                &mut |cx, run| {
                    if !run.capture {
                        return param_fns(cx, r, run, given);
                    }
                    let Some(cap) = decl.captures.get(run.param as usize) else {
                        return Ok(None);
                    };
                    if cap.mode == weft_ir::CaptureMode::ByMove {
                        // The closure owns the value: the value of the
                        // closure holds it.
                        // A run of a result of the capture runs what the
                        // values give back; a run of the capture runs the
                        // values only (issue #147).
                        let mut fns = operand(cx, cb, st, callee)?.flat().fns;
                        fns.remove(&FnVal::Closure(*c));
                        let at = capture_env(&sigma, run.param);
                        fns.extend(behind_moved(cx, r, (*c, run.param), &at));
                        let mut fns = if run.result {
                            let env: Vec<PlaceId> =
                                reach_refs(cx, cb, st, callee)?.into_iter().collect();
                            results_of(cx, Run0 { env: &env, ..r }, &fns)?
                        } else {
                            fns
                        };
                        fns.remove(&FnVal::Closure(*c));
                        return Ok(Some((fns, callee.clone(), cb)));
                    }
                    // The values of the capture for a run of the capture, and
                    // the values that their runs give back for a run of a
                    // result of it (`FnVal::CaptureResult`, issue #147; hole
                    // N1 of the second review of the ABC preview:
                    // `|| run(mk())`).
                    let src = Operand::Copy(cap.source.clone());
                    let of = cx.hx.waiting.of_maker(cx.p, maker, st);
                    let fns = reach_fns(cx, maker, &of, &src)?;
                    let fns = if run.result {
                        let env: Vec<PlaceId> =
                            reach_refs(cx, maker, &of, &src)?.into_iter().collect();
                        results_of(cx, Run0 { env: &env, ..r }, &fns)?
                    } else {
                        fns
                    };
                    Ok(Some((fns, src, maker)))
                },
                &|run| run.capture && by_move.contains(&run.param),
                depth,
                apps,
            );
            ret_changed_into(cx, apps, first, back, &whole)?;
            once_moves(
                cx,
                r,
                (*c, false),
                &runs,
                (ret_ty, &ret_fns_out, &put_fns_out),
                (apps, first),
            )?;
            Ok(())
        }
    }
}

/// The type of the result of a run, and the function values of the result and
/// of the changes of the run ([`once_moves`]).
type RunResults<'a> = (
    Option<TyId>,
    &'a [super::summary::RetFn],
    &'a [(super::summary::IPlace, Vec<super::summary::RetFn>)],
);

/// Notes the `once` closures that a run of closure `c` takes out of its
/// captures: [`Applied::once`] and [`Applied::once_refs`] of the value
/// `first` of `apps`.
///
/// `runs` are the runs of its summary, and `back` has the type and the
/// function values of its result and of its changes. `made`: the closure
/// comes from a callee or from another closure.
///
/// # Errors
///
/// The errors of α.
fn once_moves(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (c, made): (weft_ir::ClosureId, bool),
    runs: &[super::summary::Run],
    (ret_ty, ret_fns, put_fns): RunResults<'_>,
    (apps, first): (&mut Apps, usize),
) -> Result<(), AlphaError> {
    use super::{apply, summary};
    let (p, st) = (cx.p, r.st);
    let Some(decl) = p.closures.get(c.index()) else {
        return Ok(());
    };
    let maker = decl.maker;
    // The captures whose function values the closure copies out of the
    // variable: into its result, or into a place of the caller.
    let owned = ret_ty.is_none_or(|t| apply::owns_fns(cx.tys, t));
    let has_fn = ret_ty.is_some_and(|t| apply::has_fn(cx.tys, t));
    let copied = |f: &summary::RetFn| match f {
        summary::RetFn::Capture(k) => Some(*k),
        _ => None,
    };
    let copies: BTreeSet<u32> = ret_fns
        .iter()
        .filter(|_| owned)
        .chain(put_fns.iter().flat_map(|(_, fs)| fs))
        .filter_map(copied)
        .collect();
    // A `once` value that the closure runs through a capture moves.
    for (k, cap) in decl.captures.iter().enumerate() {
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        // The closure can also copy the value out of the variable, into
        // its result or into a place of the caller (`|| fs[0]`).
        let out = cap.mode != weft_ir::CaptureMode::ByMove && copies.contains(&k);
        if !out && !runs.iter().any(|x| x.capture && x.param == k) {
            continue;
        }
        // A closure of a closure has a capture of the outer closure as
        // its source. The value is in the variable of this body
        // (`let q = || || first(&fs); q()()`, hole hunt round 25).
        let (maker, source) = made
            .then(|| {
                let k = k as usize;
                apply::frame_capture_source(p, c, k, r.body)
                    .or_else(|| apply::maker_capture_source(p, c, k, r.body))
            })
            .flatten()
            .unwrap_or_else(|| (maker, cap.source.clone()));
        let v = place_value(cx, maker, st, &source)?.flat();
        if v.fns.iter().any(|g| once_value(p, g)) {
            // The variable can hold several function values.
            let several = (v.many || v.own_fns().count() > 1) && {
                let t = place_ty(cx, maker, &source)?;
                apply::several_fns(cx.tys, t)
            };
            if let Some(a) = apps.out.get_mut(first) {
                // The value goes into the result for sure only if the
                // result is the value.
                let whole =
                    has_fn && ret_fns.len() == 1 && ret_fns.first().and_then(copied) == Some(k);
                let sure = runs
                    .iter()
                    .any(|x| x.capture && x.param == k && !x.maybe && !x.task && !x.via_only);
                let twice = runs
                    .iter()
                    .any(|x| x.capture && x.param == k && x.many && x.seq);
                // One run takes one closure out of a variable that
                // holds several. Two runs can take the same one: the
                // body does not say which one a run takes.
                let all = whole && ret_ty.is_some_and(|t| apply::several_fns(cx.tys, t));
                if (!sure && !whole) || (several && !twice && !all) {
                    a.once_unsure.push((maker, source.clone()));
                }
                a.once.push((maker, source.clone()));
                // The closure runs the value two times (`|| { f();
                // f() }`): the second run uses the moved value.
                if twice {
                    a.once_twice.push((maker, source.clone()));
                }
            }
        }
        // A `once` closure behind a reference of the capture. The
        // value of a `ByMove` capture is not in the state of the
        // maker now: σ of the run has its places.
        let at = |x: &[Vec<PlaceId>]| x.get(k as usize).cloned().unwrap_or_default();
        let behind: BTreeSet<PlaceId> = apps
            .out
            .get(first)
            .into_iter()
            .flat_map(|a| [at(&a.sigma.cap_helds), at(&a.sigma.cap_deeps)])
            .flatten()
            .collect();
        let behind: Vec<PlaceId> = behind
            .into_iter()
            .filter(|&q| fns_at(cx, st, q).iter().any(|g| once_value(p, g)))
            .collect();
        if !behind.is_empty() {
            let sure = runs
                .iter()
                .any(|x| x.capture && x.param == k && !x.maybe && !x.task && !x.via_only);
            if let Some(a) = apps.out.get_mut(first) {
                a.once_refs.extend(behind);
                a.once_refs_unsure |= !sure;
            }
        }
    }
    Ok(())
}

/// True if `fns` has closure `c` as a closure that a callee made.
pub(crate) fn has_made(fns: &BTreeSet<FnVal>, c: weft_ir::ClosureId) -> bool {
    fns.iter()
        .any(|f| matches!(f, FnVal::Made(x, _) if *x == c))
}

/// The function values that capture `k` of closure `c` holds, for a closure
/// that a callee made and gave back as the value `held` (follow-up F13.2).
///
/// The value of a made closure holds the values of its `Kept` captures
/// (`summarize::fn_parts_of` puts them into the part `ret` of the maker): each
/// value of `held` but the closure itself. The values of another capture are
/// not in the value: code of a caller ([`FnVal::Unknown`]) stands for them.
/// A closure that is not in `held` is the result of a run of a value of
/// `held` (`with_results`): the values that it holds are not known there.
pub(crate) fn made_held(
    p: &Program,
    c: weft_ir::ClosureId,
    k: u32,
    held: &BTreeSet<FnVal>,
) -> BTreeSet<FnVal> {
    if !has_made(held, c) {
        return BTreeSet::from([FnVal::Unknown]);
    }
    let mut out: BTreeSet<FnVal> = held
        .iter()
        .filter(|f| !matches!(f, FnVal::Made(x, _) if *x == c))
        .cloned()
        .collect();
    let kept = p
        .closures
        .get(c.index())
        .and_then(|d| d.captures.get(k as usize))
        .is_some_and(|cap| cap.mode == weft_ir::CaptureMode::Kept);
    if !kept || out.is_empty() {
        out.insert(FnVal::Unknown);
    }
    out
}

/// The places that capture `k` of the closure of σ `s` names or points into.
fn capture_env(s: &super::apply::Sigma, k: u32) -> Vec<PlaceId> {
    [&s.captures, &s.cap_helds, &s.cap_deeps]
        .into_iter()
        .filter_map(|x| x.get(k as usize))
        .flatten()
        .copied()
        .collect()
}

/// The function values that capture `k` of closure `c` reaches at run node
/// `r`, for a closure that a callee made and gave back as the value `held`.
///
/// The value of the closure holds the function values of a capture that is a
/// function value ([`made_held`]). A capture can be a value that holds one
/// too (`let h = H { f: || log(1) }; let q = || || call_h(&h)`): the closure
/// value has only the reference to it. The variable of the capture gives the
/// values if it is a variable of this body, else the places `at` that the
/// capture names or points into (hole hunt round 25).
///
/// # Errors
///
/// The errors of α.
fn made_fns(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (c, k): (weft_ir::ClosureId, u32),
    held: &BTreeSet<FnVal>,
    at: &[PlaceId],
) -> Result<BTreeSet<FnVal>, AlphaError> {
    let mut out = made_held(cx.p, c, k, held);
    // Another value that the callee can be is in `held` too (`if c { mf(&h) }
    // else { g }`): the values are those of the capture only if the capture
    // is a function value.
    let is_fn = cx.p.closures.get(c.index()).is_some_and(|d| {
        d.captures.get(k as usize).is_some_and(|cap| {
            capture_local_ty(cx.p, d.maker, cap)
                .is_some_and(|t| matches!(cx.tys.try_get(t), Some(Ty::Fn(_))))
        })
    });
    if let Some((sb, src)) = super::apply::shared_source(cx, c, k as usize, r.body) {
        let ty = place_ty(cx, sb, &src)?;
        let st = cx.hx.waiting.of_maker(cx.p, sb, r.st).into_owned();
        // A variable of a function type runs the value that it has now, not
        // the value that it had when the closure was made (`k = f2` after
        // `let g = zz()`, hole hunt round 69).
        let fns = if matches!(cx.tys.try_get(ty), Some(Ty::Fn(_))) {
            place_value(cx, sb, &st, &src)?.flat().fns
        } else {
            reach_fns(cx, sb, &st, &Operand::Copy(src))?
        };
        return Ok(if fns.is_empty() { out } else { fns });
    }
    if is_fn && !out.contains(&FnVal::Unknown) {
        return Ok(out);
    }
    for &q in at {
        let mut fns = fns_at(cx, r.st, q);
        // The place can be the variable of the closure itself: a function
        // value in its own environment is not a value of the capture
        // (`made_held` takes it out too).
        if is_fn {
            fns.retain(|f| !matches!(f, FnVal::Made(x, _) if *x == c));
        }
        out.extend(fns);
    }
    Ok(out)
}

/// The function values that a callee runs through argument `a` of run node
/// `r` ([`reach_fns`]). The references of a value of a function type are its
/// environment: the callee runs the value, and not a function value in a
/// place of the environment (`hold(|h| l.push(h))` does not run what the list
/// `l` holds). The runs of the value itself are the part `runs` of its
/// summary.
///
/// # Errors
///
/// The errors of α.
fn run_fns(cx: &mut Cx<'_>, r: Run0<'_>, a: &Operand) -> Result<BTreeSet<FnVal>, AlphaError> {
    if let Operand::Copy(q) | Operand::Move(q) = a {
        let t = place_ty(cx, r.body, q)?;
        if matches!(cx.tys.try_get(t), Some(Ty::Fn(_))) {
            let v = operand(cx, r.body, r.st, a)?.flat();
            if !v.fns.is_empty() {
                return Ok(v.fns);
            }
        }
    }
    reach_fns(cx, r.body, r.st, a)
}

/// The function values of parameter `run.param` of a run with `given`, and
/// the operand that holds them: the values that the argument reaches.
///
/// # Errors
///
/// The errors of α.
fn param_fns(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    run: &super::summary::Run,
    given: Given<'_>,
) -> Result<Option<RunSource>, AlphaError> {
    match given {
        Given::Args(args) => {
            let Some(a) = args.get(run.param as usize) else {
                return Ok(None);
            };
            // A run with `result` false runs the values only: a body that
            // runs what a value gives back has a run with `result` true for
            // it (`FnVal::ParamResult`), and so does a function with no
            // body (`sig::foreign_fn_parts`) and code of a caller
            // (`apply_value_at`). Issue #144: `pick2(mk)` does not run
            // what `mk` gives back.
            let fns = if run.result {
                let reach = reach_fns(cx, r.body, r.st, a)?;
                let env: Vec<PlaceId> = reach_refs(cx, r.body, r.st, a)?.into_iter().collect();
                results_of(cx, Run0 { env: &env, ..r }, &reach)?
            } else {
                run_fns(cx, r, a)?
            };
            Ok(Some((fns, a.clone(), r.body)))
        }
        Given::Opaque(..) => Ok(Some((
            BTreeSet::from([FnVal::Unknown]),
            Operand::Const(Const::Unit),
            r.body,
        ))),
    }
}

/// The function values `fns` and the function values that their runs give
/// back (part `ret`): a callee that runs a value of a parameter can run its
/// result too (`ap(|| || ..)`). A closure of the body that gives back a
/// capture gives the values of the capture at run node `r` (a chain of
/// closures that give back closures). Each value counts one time; a chain
/// longer than [`RESULT_DEPTH`] stays with the old pipeline. A value that
/// gives back the value of a parameter is code of a caller here.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a longer chain.
fn with_results(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    mut fns: BTreeSet<FnVal>,
) -> Result<BTreeSet<FnVal>, AlphaError> {
    // The values that the operand holds: a closure that a callee made holds
    // the values of its captures there (`made_held`).
    let held = fns.clone();
    let mut level = fns.clone();
    for _ in 0..RESULT_DEPTH {
        let mut next = gives_back(cx, r, &level, &held)?;
        next.retain(|f| !fns.contains(f));
        if next.is_empty() {
            return Ok(fns);
        }
        fns.extend(next.iter().cloned());
        level = next;
    }
    Err(AlphaError::Later(
        "a chain of function values that give back function values (stage F13)",
    ))
}

/// True if capture `k` of closure `c` is a `ByMove` capture.
fn by_move(p: &Program, c: weft_ir::ClosureId, k: u32) -> bool {
    p.closures
        .get(c.index())
        .and_then(|d| d.captures.get(k as usize))
        .is_some_and(|cap| cap.mode == weft_ir::CaptureMode::ByMove)
}

/// The captures that a result of closure value `f` points into, if a value
/// of its result type can reach a function value. The part `ret.fns` has the
/// values in the result, not the ones behind a reference in it. A callee
/// can run those too (round 35 of the hole hunt: `m()[0]()` with
/// `m = || &l` runs a closure that the list `l` holds).
fn behind_result(cx: &Cx<'_>, f: &FnVal, ret: &super::summary::Ret) -> Vec<super::summary::RetFn> {
    use super::summary::{IRoot, RetFn};
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
        return Vec::new();
    };
    let ty = (cx.p.closures.get(c.index()))
        .and_then(|d| cx.p.body(d.body))
        .and_then(|b| b.local(b.ret))
        .map(|d| d.ty);
    if !ty.is_none_or(|t| runs_give_refs_to_fns(cx.tys, t, true) || cx.tys.mentions_param(t)) {
        return Vec::new();
    }
    let mut out: Vec<RetFn> = (ret.places.iter())
        .chain(ret.parts.iter().flat_map(|(_, ps, _)| ps))
        .chain(&ret.flows)
        .filter_map(|q| match q.root {
            IRoot::Capture(k) | IRoot::CaptureHeld(k) | IRoot::CaptureDeep(k) => {
                Some(RetFn::Capture(k))
            }
            _ => None,
        })
        .filter(|rf| !ret.fns.contains(rf))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// True if `t` is a function type whose values give no reference and no
/// function value to the code that runs them: no parameter and no result can
/// hold one, and it states no effect (the callee can handle it and get a
/// reference in an operation).
fn gives_no_refs(tys: &TyTable, t: TyId) -> bool {
    let Some(Ty::Fn(f)) = tys.try_get(t) else {
        return false;
    };
    let plain = |t: TyId| {
        !ir_props(tys, t).holds_refs && !crate::props::ir_has_fns(tys, t) && !tys.mentions_param(t)
    };
    plain(f.ret) && f.params.iter().all(|&x| plain(x)) && f.row.as_ref().is_none_or(Vec::is_empty)
}

/// The values that one run of each value of `level` gives back (part
/// `ret`), at run node `r`. `held` is the set of values that the operand
/// holds: a closure that a callee made holds the values of its captures
/// there.
///
/// # Errors
///
/// The errors of α.
fn gives_back(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    level: &BTreeSet<FnVal>,
    held: &BTreeSet<FnVal>,
) -> Result<BTreeSet<FnVal>, AlphaError> {
    use super::summary::RetFn;
    let mut next = BTreeSet::new();
    for f in level {
        let sum = match f {
            FnVal::Closure(c) | FnVal::Made(c, _) => cx.sums.closure(*c).ok().cloned(),
            FnVal::Item(g, _) => cx.sums.get(*g).ok().cloned(),
            // A value of the interface gives back a result of it, if its
            // type can (issue #144): the caller applies what its own value
            // gives back.
            FnVal::Param(i) | FnVal::ParamResult(i) => {
                if param_gives_fns(cx, r.body, *i) {
                    next.insert(FnVal::ParamResult(*i));
                }
                None
            }
            // A value of a capture gives back a result of it, if its type
            // can (issue #147).
            FnVal::Capture(k) | FnVal::CaptureResult(k) => {
                if capture_gives_fns(cx, r.body, *k) {
                    next.insert(FnVal::CaptureResult(*k));
                }
                None
            }
            FnVal::Unknown => None,
        };
        let Some(sum) = sum else {
            continue;
        };
        let mut ret_fns = sum.ret.fns.clone();
        ret_fns.extend(behind_result(cx, f, &sum.ret));
        for rf in &ret_fns {
            match (rf, f) {
                (RetFn::Item(g, t), _) => {
                    next.insert(FnVal::Item(*g, t.clone()));
                }
                (RetFn::Made(c), _) => {
                    let from = match f {
                        FnVal::Made(_, s) => *s,
                        _ => None,
                    };
                    let site = super::apply::made_site(cx, *c, from, r.inst);
                    next.insert(FnVal::Made(*c, site));
                }
                // A `ByMove` capture: the value of the closure holds its
                // values, as for a closure that a callee made (`apply_value`).
                (RetFn::Capture(k), FnVal::Closure(c)) if by_move(cx.p, *c, *k) => {
                    next.extend(held.iter().filter(|v| **v != FnVal::Closure(*c)).cloned());
                    next.extend(behind_moved(cx, r, (*c, *k), r.env));
                }
                (RetFn::Capture(k), FnVal::Closure(c)) => {
                    next.extend(capture_fns(cx, r, *c, *k, false, &BTreeSet::new())?);
                }
                // A closure that a callee made gives back a capture: the
                // values that the operand holds (gap G3 of stage C1.5:
                // `run2(mk(m, g))` with `fn run2(w) { let k = w(); k() }`).
                (RetFn::Capture(k), FnVal::Made(c, _)) => {
                    next.extend(made_fns(cx, r, (*c, *k), held, r.env)?);
                }
                _ => {
                    next.insert(FnVal::Unknown);
                }
            }
        }
    }
    Ok(next)
}

/// The values that runs of the function values `fns` give back, not the
/// values themselves (a run of `FnVal::ParamResult` in a callee): what a
/// closure or an item gives back (part `ret`, [`with_results`]); a run of a
/// value of a parameter of this body gives a result of it again; a value
/// that the analysis does not know gives a value that it does not know.
///
/// # Errors
///
/// The errors of [`with_results`].
fn results_of(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    fns: &BTreeSet<FnVal>,
) -> Result<BTreeSet<FnVal>, AlphaError> {
    let mut out = BTreeSet::new();
    let mut known = BTreeSet::new();
    for f in fns {
        match f {
            FnVal::Param(i) | FnVal::ParamResult(i) => {
                out.insert(FnVal::ParamResult(*i));
            }
            FnVal::Capture(k) | FnVal::CaptureResult(k) => {
                out.insert(FnVal::CaptureResult(*k));
            }
            FnVal::Unknown => {
                out.insert(f.clone());
            }
            FnVal::Item(..) | FnVal::Closure(_) | FnVal::Made(_, _) => {
                known.insert(f.clone());
            }
        }
    }
    // The values that a run of a known value gives back, and their results.
    // A value that the operand holds too is a result here (gap G3 of stage
    // C1.5: `|| { pick(); g }` gives back `g`, which it captures).
    // A closure that moved a value in gives back a value that the operand holds:
    // this can be a value of the interface (hole hunt round 38: `|| p` with a
    // parameter `p: Vec<fn()>`).
    let first = gives_back(cx, r, &known, fns)?;
    out.extend(with_results(cx, r, first)?);
    Ok(out)
}

/// True if a run of the value of parameter `i` of body `body` can give back
/// a function value: the result type of its function type has a function
/// part or names a type parameter (issue #144). A parameter of another
/// type (a type parameter) can.
fn param_gives_fns(cx: &Cx<'_>, body: BodyId, i: u32) -> bool {
    let body = iface_body(cx.p, body);
    let closure = cx.p.closure_of(body).is_some();
    let k = if closure { i as usize + 1 } else { i as usize };
    let ty =
        cx.p.bodies
            .get(body.index())
            .and_then(|b| b.params.get(k).and_then(|&l| b.local(l)))
            .map(|d| d.ty);
    match ty.and_then(|t| cx.tys.try_get(t)) {
        Some(Ty::Fn(f)) => crate::props::ir_has_fns(cx.tys, f.ret) || cx.tys.mentions_param(f.ret),
        _ => true,
    }
}

/// True if a run of the value of capture `k` of closure body `body` can give
/// back a function value ([`param_gives_fns`], issue #147).
fn capture_gives_fns(cx: &Cx<'_>, body: BodyId, k: u32) -> bool {
    let body = iface_body(cx.p, body);
    let ty = cx.p.closure_of(body).and_then(|(_, d)| {
        let cap = d.captures.get(k as usize)?;
        if cap.source.proj.is_empty() {
            capture_local_ty(cx.p, d.maker, cap)
        } else {
            None
        }
    });
    match ty.and_then(|t| cx.tys.try_get(t)) {
        Some(Ty::Fn(f)) => crate::props::ir_has_fns(cx.tys, f.ret) || cx.tys.mentions_param(f.ret),
        _ => true,
    }
}

/// The most levels of [`with_results`].
const RESULT_DEPTH: usize = 16;

/// The function values behind the references in the value of the `ByMove`
/// capture `k` of closure `c` at run node `r`: the values at the places `at`
/// that the capture names or points into ([`capture_env`]).
///
/// The value of the closure has the function values that the capture owns,
/// but only references to the others (`let l = [&fs]; let f = || run_first(l)`,
/// hole hunt round 69).
fn behind_moved(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    (c, k): (weft_ir::ClosureId, u32),
    at: &[PlaceId],
) -> BTreeSet<FnVal> {
    let behind = crate::factgen::alpha::capture_ty(cx.p, cx.tys, c, k)
        .is_some_and(|t| cx.tys.mentions_param(t) || fn_depth(cx.tys, t) > 0);
    if !behind {
        return BTreeSet::new();
    }
    at.iter().flat_map(|&q| fns_at(cx, r.st, q)).collect()
}

/// The function values of capture `k` of closure `c` at run node `r`: the
/// values that its source in the maker reaches; for a closure that a callee
/// made, the values that the value of the callee holds (`callee`,
/// [`made_held`]).
///
/// # Errors
///
/// The errors of α.
fn capture_fns(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    c: weft_ir::ClosureId,
    k: u32,
    made: bool,
    callee: &BTreeSet<FnVal>,
) -> Result<BTreeSet<FnVal>, AlphaError> {
    // A closure that a callee made holds the values of its `Kept` captures
    // in its own value (`made_held`); the values of another capture are
    // code of a caller (stage C1.5: the result `k` of `let k = w()` for
    // `w = mk(m, g)` is `g`, not only code of a caller).
    if made {
        return made_fns(cx, r, (c, k), callee, r.env);
    }
    let p = cx.p;
    let Some(decl) = p.closures.get(c.index()) else {
        return Ok(BTreeSet::from([FnVal::Unknown]));
    };
    match decl.captures.get(k as usize) {
        Some(cap) if cap.mode != weft_ir::CaptureMode::ByMove => {
            let of = cx.hx.waiting.of_maker(cx.p, decl.maker, r.st);
            reach_fns(cx, decl.maker, &of, &Operand::Copy(cap.source.clone()))
        }
        // The closure owns the value of a `ByMove` capture: the value of the
        // closure holds the values of it (a `once` closure `f` stays `once`
        // in the result of `|| f`).
        _ => {
            let mut out = callee.clone();
            out.remove(&FnVal::Closure(c));
            out.extend(behind_moved(cx, r, (c, k), r.env));
            // A linear closure that is only in another capture is not in
            // this one (`|| { commit(f()); h }` gives back `h`, not `f`).
            if out.iter().any(|f| linear_closure(cx, f)) {
                let mut held = BTreeSet::new();
                let known = decl.captures.get(k as usize).is_some_and(|cap| {
                    literals_in(cx, decl.maker, &cap.source, true, &mut held, 0)
                });
                if known {
                    out.retain(|f| {
                        matches!(f, FnVal::Closure(x) if held.contains(x)) || !linear_closure(cx, f)
                    });
                }
            }
            if out.is_empty() {
                out.insert(FnVal::Unknown);
            }
            Ok(out)
        }
    }
}

/// True if operand `callee` of body `b` can be the closure literal `c`. The
/// function values of a closure value hold the closures in its environment
/// too, and a call does not run those.
fn can_be_literal(cx: &mut Cx<'_>, b: BodyId, callee: &Operand, c: weft_ir::ClosureId) -> bool {
    let (Operand::Copy(q) | Operand::Move(q)) = callee else {
        return true;
    };
    let mut held = BTreeSet::new();
    !literals_in(cx, b, q, false, &mut held, 0) || held.contains(&c)
}

/// Puts into `out` the closure literals that place `q` of body `b` can be:
/// each write of the local is a closure literal, a function item or the
/// value of such a local. With `deep`, the literals that the `ByMove`
/// captures of these literals own are there too. Returns false if the place
/// can be (or own) another function value.
///
/// Only a linear closure uses the answer. It has one value and goes into
/// one capture, so a later run of the code cannot put it into another one.
fn literals_in(
    cx: &mut Cx<'_>,
    b: BodyId,
    q: &weft_ir::Place,
    deep: bool,
    out: &mut BTreeSet<weft_ir::ClosureId>,
    depth: usize,
) -> bool {
    /// The most copies and captures that the walk follows.
    const DEPTH: usize = 16;
    let p = cx.p;
    let owned = p.body(b).and_then(|x| x.local(q.local)).is_some_and(|d| {
        matches!(
            d.kind,
            weft_ir::LocalKind::User | weft_ir::LocalKind::Temp(_)
        )
    });
    if depth > DEPTH || !q.proj.is_empty() || !owned {
        return false;
    }
    let Some(writes) = crate::factgen::frames::local_writes(p, (b, q.local), true) else {
        return false;
    };
    writes.iter().all(|w| match w {
        Rvalue::Use(Operand::Const(_)) => true,
        Rvalue::Use(Operand::Copy(x) | Operand::Move(x)) => {
            literals_in(cx, b, x, deep, out, depth + 1)
        }
        Rvalue::Aggregate(AggKind::Closure(x), _) => {
            let Some(decl) = p.closures.get(x.index()).filter(|d| d.maker == b) else {
                return false;
            };
            if !out.insert(*x) || !deep {
                return true;
            }
            decl.captures.iter().enumerate().all(|(k, cap)| {
                if cap.mode != weft_ir::CaptureMode::ByMove {
                    return true;
                }
                let k = u32::try_from(k).unwrap_or(u32::MAX);
                let plain = crate::factgen::alpha::capture_ty(p, cx.tys, *x, k).is_some_and(|t| {
                    !crate::props::ir_has_fns(cx.tys, t) && !cx.tys.mentions_param(t)
                });
                plain || literals_in(cx, b, &cap.source, deep, out, depth + 1)
            })
        }
        _ => false,
    })
}

/// The places that the environments of the function values of capture `k`
/// of closure `c` at run node `r` point into ([`capture_fns`]): what the
/// source of a `Kept` or `ByRef` capture in the maker reaches
/// ([`reach_refs`]); for a `ByMove` capture and for a closure that a callee
/// made, the places of the closure value itself (`callee`): it holds the
/// value of the capture.
///
/// # Errors
///
/// The errors of α.
fn capture_refs(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    c: weft_ir::ClosureId,
    k: u32,
    made: bool,
    callee: &BTreeSet<PlaceId>,
) -> Result<BTreeSet<PlaceId>, AlphaError> {
    let p = cx.p;
    let cap = p
        .closures
        .get(c.index())
        .and_then(|d| d.captures.get(k as usize).map(|cap| (d.maker, cap)));
    match cap {
        Some((maker, cap)) if !made && cap.mode != weft_ir::CaptureMode::ByMove => {
            let src = Operand::Copy(cap.source.clone());
            let of = cx.hx.waiting.of_maker(cx.p, maker, r.st);
            let mut out = reach_refs(cx, maker, &of, &src)?;
            for fv in reach_fns(cx, maker, &of, &src)? {
                out.extend(result_refs(cx, r, &fv, (&src, maker), &mut Vec::new())?);
            }
            Ok(out)
        }
        _ => Ok(callee.clone()),
    }
}

/// The places that the result of a run of the function value `fv` with no
/// arguments points into, if its result can be a closure that its body
/// makes (part `ret`): the environment of that closure (for example a
/// reference that the maker takes before it makes the closure). A value
/// that gives back a capture gives what a run of the capture gives back
/// too. `callee` is the operand that holds `fv` and its body. `seen` has the
/// values that the walk had before: a value counts one time (else a chain
/// of captures with two values each takes a power of its length).
///
/// A closure that a maker gives back holds these places where a closure
/// or a callee gives back the result of a run of the maker (`|| mk()`,
/// `give(mk)`): hole of class N1 of the third review of the ABC preview
/// (`n1c/c05`, the made closure reads a reference that the maker took).
///
/// # Errors
///
/// The errors of σ and of α.
fn result_refs(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    fv: &FnVal,
    (callee, cb): (&Operand, BodyId),
    seen: &mut Vec<(FnVal, Operand, BodyId)>,
) -> Result<BTreeSet<PlaceId>, AlphaError> {
    use super::summary::RetFn;
    let mut out = BTreeSet::new();
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = fv else {
        return Ok(out);
    };
    let me = (fv.clone(), callee.clone(), cb);
    if seen.contains(&me) {
        return Ok(out);
    }
    seen.push(me);
    let Ok(summary) = cx.sums.closure(*c).cloned() else {
        return Ok(out);
    };
    if summary.ret.fns.is_empty() {
        return Ok(out);
    }
    let p = cx.p;
    let Some(decl) = p.closures.get(c.index()) else {
        return Ok(out);
    };
    let Some(cb_decl) = p.bodies.get(decl.body.index()) else {
        return Ok(out);
    };
    // A run with arguments is code of a caller in the body that runs it:
    // its result points into its wildcard places there.
    if cb_decl.params.len() > 1 {
        return Ok(out);
    }
    let Some(ret_ty) = cb_decl.locals.first().map(|d| d.ty) else {
        return Ok(out);
    };
    let sigma = if let FnVal::Made(_, site) = fv {
        super::apply::made_sigma(
            cx,
            r.body,
            r.st,
            *c,
            (callee, cb),
            Given::Args(&[]),
            (
                r.inst,
                super::apply::VarState::Run(*site),
                super::apply::Holds::default(),
            ),
        )?
    } else {
        super::apply::closure_sigma(cx, r.body, r.st, *c, (callee, cb), Given::Args(&[]), r.inst)?
    };
    let v = super::apply::ret_value(cx, &summary, &sigma, ret_ty)?;
    v.places(&mut out);
    if matches!(fv, FnVal::Made(_, _)) {
        return Ok(out);
    }
    for rf in &summary.ret.fns {
        let RetFn::Capture(k) = rf else { continue };
        let Some(cap) = decl.captures.get(*k as usize) else {
            continue;
        };
        if cap.mode == weft_ir::CaptureMode::ByMove {
            continue;
        }
        let src = Operand::Copy(cap.source.clone());
        let of = cx.hx.waiting.of_maker(cx.p, decl.maker, r.st);
        for g in reach_fns(cx, decl.maker, &of, &src)? {
            out.extend(result_refs(cx, r, &g, (&src, decl.maker), seen)?);
        }
    }
    Ok(out)
}

/// True if `place` of body `body` holds a `once` value.
///
/// A `once` value is a closure that moves a capture: the mode of its local
/// (`docs/ir.md` 5.22). A call of such a value moves it, also through a copy
/// of the local (B12-fn-once).
pub fn once_source(p: &Program, body: BodyId, place: &Place) -> bool {
    if !place.proj.is_empty() {
        return false;
    }
    let Ok(k) = key(p, body, place.local) else {
        return false;
    };
    p.bodies
        .get(k.0.index())
        .and_then(|b| b.locals.get(k.1.index()))
        .is_some_and(|d| d.props.once && d.kind != weft_ir::LocalKind::Env)
}

/// `Call` of a function value (stage F11): the summaries of the values that
/// the callee can be ([`value_out`]). The values that go into places of the
/// caller join there (a weak update); each captured variable that a closure
/// rebinds gets its new value; the moved arguments leave no value; the
/// result binds to `dest`.
///
/// # Errors
///
/// The errors of [`value_out`] and of α.
#[allow(clippy::too_many_arguments)]
fn call_value(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: weft_ir::BlockId,
    st: &mut State,
    callee: &Operand,
    args: &[Operand],
    dest: &Place,
) -> Result<(), AlphaError> {
    let fns = args_linear(cx, body, st, args)?;
    let before = st.clone();
    note_run_values(cx, (body, block), st, callee)?;
    let out = value_out(cx, body, block, st, callee, args, dest)?;
    // The capture slots of the node (plan stage R0z Z9c-B, part 1): the
    // fact generator makes their task nodes after the last run of the
    // analysis.
    note_late_slots(cx, (body, block), &out.late);
    apply_apps(cx, st, &out.apps, fns);
    note_multi_apps(cx, (body, block), &out.apps)?;
    let changed = app_changes(cx, &out.apps);
    store_fns(cx, body, (&before, st), args, &AbsVal::none(), &changed)?;
    bind_result(cx, body, st, args, dest, out.ret)
}

/// Notes the late slots `late` of the run node of block `block` of body
/// `body` (`Handlers::late_slots`, a union over the runs of the analysis;
/// plan stage R0z Z9c-B, S1).
fn note_late_slots(cx: &mut Cx<'_>, (body, block): (BodyId, weft_ir::BlockId), late: &[SlotKey]) {
    if late.is_empty() {
        return;
    }
    let keys = cx.hx.late_slots.entry((body, block)).or_default();
    for k in late {
        if !keys.contains(k) {
            keys.push(*k);
        }
    }
    keys.sort();
}

/// True if an argument of `args` can hold a linear value in state `st`.
///
/// # Errors
///
/// The errors of α.
fn args_linear(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    args: &[Operand],
) -> Result<bool, AlphaError> {
    for op in args {
        if operand(cx, body, st, op)?.flat().linear {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The function values that a run of argument `i` of `args` can give back,
/// as a value: a generic callee can put them into a place of the caller
/// (`fn put<T>(v: &Vec<T>, f: fn() -> T) { v.push(f()) }`).
///
/// `params` has the declared types of the parameters. The part `put_fns` of
/// the summary of the callee names the values of a parameter with no type
/// parameter in its type, so the result is empty for one. The argument itself
/// need not be linear when the result is: it can read the maker from a
/// variable (`|| h()`).
///
/// # Errors
///
/// The errors of `results_of`.
pub fn arg_results(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    params: &[TyId],
    args: &[Operand],
    i: usize,
) -> Result<AbsVal, AlphaError> {
    let mut v = AbsVal::none();
    let (Some(op), Some(&t)) = (args.get(i), params.get(i)) else {
        return Ok(v);
    };
    let has_fns = cx.tys.mentions_fn(t) || crate::props::ir_has_fns(cx.tys, t);
    if !has_fns || !cx.tys.mentions_param(t) {
        return Ok(v);
    }
    let own = reach_fns(cx, body, st, op)?;
    if own.is_empty() {
        return Ok(v);
    }
    let r = Run0 {
        body,
        block,
        inst: run_inst(body, block),
        st,
        op: None,
        from: None,
        env: &[],
        holds: super::apply::Holds::default(),
    };
    let param = super::summary::RetFn::Param(u32::try_from(i).unwrap_or(u32::MAX));
    let (_, refs) = rets_fns(cx, r, &[param], Given::Args(args), &mut |_, _| {
        Ok((BTreeSet::from([FnVal::Unknown]), BTreeSet::new()))
    })?;
    let env: Vec<PlaceId> = reach_refs(cx, body, st, op)?.into_iter().collect();
    v.fns = results_of(cx, Run0 { env: &env, ..r }, &own)?;
    if !v.fns.is_empty() {
        v.refs = refs;
        v.cells.clear();
    }
    v.linear = v.fns.iter().any(|f| linear_closure(cx, f));
    v.empty = !v.linear;
    Ok(v)
}

/// The move paths of the places `changed` that can get a linear value.
///
/// A run node changes the places `changed`. The type of the local of such
/// a move path can hold a linear value. The callee can put a linear value into such a place and keep the
/// old value (`Vec.push`), so the local can hold a linear value after the
/// node, also if it held none before (an empty `Vec`).
pub fn can_get_linear(cx: &Cx<'_>, changed: &[PlaceId]) -> Vec<(Key, Vec<PathStep>)> {
    can_get_linear_with(cx, changed, true)
}

/// [`can_get_linear`] with the flag `fns`.
///
/// A local whose type has a function part, and cannot hold a linear value
/// by its type, counts only with `fns` (a linear closure can go there:
/// review of the ABC preview, false positive FP1).
pub fn can_get_linear_with(
    cx: &Cx<'_>,
    changed: &[PlaceId],
    fns: bool,
) -> Vec<(Key, Vec<PathStep>)> {
    let mut out: Vec<(Key, Vec<PathStep>)> = Vec::new();
    for &q in changed {
        let Some((k, path)) = cx.roots.path_of(cx.facts, q) else {
            continue;
        };
        // A local whose type has a function part can get a linear closure
        // (stage F11): the closure is linear by its value, not by its type.
        let linear =
            cx.p.bodies
                .get(k.0.index())
                .and_then(|b| b.locals.get(k.1.index()))
                .is_some_and(|d| {
                    crate::props::ir_maybe_linear(cx.tys, d.ty)
                        || (fns && crate::props::ir_has_fns(cx.tys, d.ty))
                });
        if linear && !out.contains(&(k, path.clone())) {
            out.push((k, path));
        }
    }
    out
}

/// `Perform` through the capability of a caller: an operation of a caller
/// (`super::unknown`). The moved arguments leave no value; the result binds
/// to `dest`.
///
/// # Errors
///
/// The errors of [`super::unknown::op_of_caller`] and of α.
#[allow(clippy::too_many_arguments)]
fn perform_row(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &mut State,
    (cap, e, op): (Option<&Place>, weft_ir::EffectId, weft_ir::OpIdx),
    args: &[Operand],
    dest: &Place,
) -> Result<(), AlphaError> {
    let out = super::unknown::op_of_caller(cx, body, st, (cap, e, op), args)?;
    // The clause runs the function values of the arguments as code of a
    // caller (stage R0h, C2): their summaries apply as at a call of a
    // function value.
    let code = match op_fn_args(cx, body, st, (e, op), args)? {
        Some(ty) => Some((
            args_linear(cx, body, st, args)?,
            op_value_out(cx, (body, block), st, &ty, args)?,
        )),
        None => None,
    };
    let lent: Vec<PlaceId> = out.args.iter().flatten().copied().collect();
    for (k, path) in can_get_linear(cx, &lent) {
        st.add(k, &path, &Tree::leaf(AbsVal::of_type(true)));
    }
    let mut ret = out.ret;
    if let Some((fns, v)) = code {
        let before = st.clone();
        apply_apps(cx, st, &v.apps, fns);
        note_multi_apps(cx, (body, block), &v.apps)?;
        let changed = app_changes(cx, &v.apps);
        store_fns(cx, body, (&before, st), args, &AbsVal::none(), &changed)?;
        ret = Tree::leaf(ret.flat().joined(&v.ret.flat()));
    }
    bind_result(cx, body, st, args, dest, ret)
}

/// The result `ret` of a run node as a value of the type of `dest`.
///
/// A type that holds no reference and no function value gets none. The
/// values of a run can be more than one function value, and their results
/// join (`with_results` keeps the maker too), so the `()` result of `g()`
/// could point into the environment of a closure that a maker gives back
/// (the W0204 class of the third review of the ABC preview).
///
/// # Errors
///
/// The errors of α.
pub fn typed_result(
    cx: &mut Cx<'_>,
    body: BodyId,
    dest: &Place,
    mut ret: Tree,
) -> Result<Tree, AlphaError> {
    let t = place_ty(cx, body, dest)?;
    let pr = ir_props(cx.tys, t);
    // A function value holds its environment, so a type with a function
    // part keeps its references.
    if !pr.generic && !pr.holds_refs && !pr.callable && !crate::props::ir_has_fns(cx.tys, t) {
        ret.map_refs(&mut |r| {
            let had = !r.is_empty();
            r.clear();
            had
        });
        no_fns(&mut ret);
    }
    Ok(ret)
}

/// Removes the function values of each part of `t`.
fn no_fns(t: &mut Tree) {
    t.top.fns.clear();
    for k in t.kids.values_mut() {
        no_fns(k);
    }
}

/// The result `ret` of a run node with the arguments `args` binds to
/// `dest`: the moved arguments leave no value, then a move path gets the
/// value (a strong update), and another place joins it (a weak update).
///
/// # Errors
///
/// The errors of α.
pub(crate) fn bind_result(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    args: &[Operand],
    dest: &Place,
    ret: Tree,
) -> Result<(), AlphaError> {
    let ret = typed_result(cx, body, dest, ret)?;
    let target = match move_path(cx.p, body, dest)? {
        Some(d) => Some(d),
        None => kept_whole(cx, body, st, dest)?.map(|k| (k, Vec::new())),
    };
    let a = if target.is_some() {
        None
    } else {
        Some(alpha(cx, body, st, dest)?)
    };
    moves(cx.p, body, st, args)?;
    if let Some((k, path)) = target {
        st.write(k, &path, ret);
        return Ok(());
    }
    let flat = Tree::leaf(ret.flat());
    let targets: BTreeSet<(Key, Vec<PathStep>)> = a
        .iter()
        .flat_map(|a| a.places.iter())
        .filter_map(|&q| cx.roots.path_of(cx.facts, q))
        .collect();
    for (k, path) in targets {
        let had = !st.value(k, &path).flat().fns.is_empty();
        st.add(k, &path, &flat);
        if had && !flat.top.fns.is_empty() {
            st.add(k, &path, &Tree::leaf(AbsVal::several()));
        }
    }
    if let Some(a) = &a {
        let refs: Vec<PlaceId> = flat.top.refs.iter().copied().collect();
        store_heap(cx.facts, cx.roots, st, &a.places, &refs, &flat.top.fns);
    }
    Ok(())
}

#[cfg(test)]
mod z10_memo {
    //! The memo of the walk of plan stage R0z Z10 ([`Apps::reach`]) gives
    //! the result of a walk with no memo, also after a change of `inner` or
    //! `seen` ([`Apps::touch`]).
    use super::{Apps, FnVal, Reach};
    use std::collections::BTreeSet;
    use weft_ir::ClosureId;

    fn v(i: u32) -> FnVal {
        match i % 5 {
            4 => FnVal::Capture(i),
            3 => FnVal::Param(i),
            _ => FnVal::Closure(ClosureId(i)),
        }
    }

    fn iface(x: &FnVal) -> Option<(u32, bool, bool)> {
        match x {
            FnVal::Capture(k) => Some((*k, true, false)),
            _ => None,
        }
    }

    /// A value "can resume more than once" if it has no app in `seen`. Else
    /// a closure can if its id is odd (a stand-in for its summary, which is
    /// the same for each app), and another value can if the index of its
    /// app is odd (a stand-in for a summary of the app).
    fn multi(a: &Apps, x: &FnVal) -> bool {
        a.seen.get(x).is_none_or(|&k| match x {
            FnVal::Closure(c) => c.0 % 2 == 1,
            _ => k % 2 == 1,
        })
    }

    /// The walk with no memo.
    fn plain(a: &Apps, from: &FnVal) -> Reach {
        let mut out = Reach::default();
        let mut seen: BTreeSet<FnVal> = BTreeSet::new();
        let mut work = vec![from.clone()];
        while let Some(x) = work.pop() {
            if !seen.insert(x.clone()) {
                continue;
            }
            match iface(&x) {
                Some(k) => {
                    out.keys.insert(k);
                }
                None => out.multi |= multi(a, &x),
            }
            work.extend(a.inner.get(&x).into_iter().flatten().cloned());
        }
        out
    }

    /// A small generator of numbers (no crate for random numbers here).
    struct Lcg(u64);
    impl Lcg {
        fn next(&mut self, n: u32) -> u32 {
            self.0 = self
                .0
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((self.0 >> 33) % u64::from(n)).unwrap_or(0)
        }
    }

    #[test]
    fn the_memo_gives_the_result_of_a_plain_walk() {
        for seed in 0..200 {
            let mut g = Lcg(seed);
            let mut a = Apps::default();
            for _ in 0..60 {
                let x = v(g.next(12));
                match g.next(3) {
                    // A new value of `x` (an application of `x`).
                    0 => {
                        let y = v(g.next(12));
                        let have = a.inner.get(&x);
                        if have.is_none_or(|h| !h.contains(&y)) {
                            a.touch(&x);
                            a.inner.entry(x.clone()).or_default().insert(y);
                        }
                    }
                    // A new app of `x`.
                    1 => {
                        let at = g.next(4) as usize;
                        a.note_app(&x, at);
                    }
                    // A walk.
                    _ => {
                        let want = plain(&a, &x);
                        let got = a.reach(&x, &iface, &multi);
                        assert_eq!(
                            (got.keys, got.multi),
                            (want.keys, want.multi),
                            "seed {seed}"
                        );
                    }
                }
            }
        }
    }

    /// A chain: each walk takes one step for its own value, as the walk of
    /// the value below is in the memo.
    #[test]
    fn a_chain_walks_each_level_one_time() {
        let mut a = Apps::default();
        for i in 1..500 {
            a.inner
                .entry(FnVal::Closure(ClosureId(i)))
                .or_default()
                .insert(FnVal::Closure(ClosureId(i - 1)));
            a.seen.insert(FnVal::Closure(ClosureId(i)), 0);
            let r = a.reach(&FnVal::Closure(ClosureId(i)), &iface, &multi);
            assert!(r.multi, "value 0 has no app");
            assert_eq!(a.memo.len(), usize::try_from(i).unwrap_or(0));
        }
    }
}

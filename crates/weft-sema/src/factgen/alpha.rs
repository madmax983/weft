//! Roots and α: from an IR place to fact places (`docs/ir.md` 6.3).
//!
//! [`Roots`] gives each local of a component its root: the value of a local
//! (also a temporary and a by-value parameter) is a `Local` root, and an upvar
//! local has the root of its site local. The `rc` group of a type is a `Group`
//! root.
//!
//! [`alpha`] walks the projections of a place:
//!
//! | Projection | Fact step |
//! | --- | --- |
//! | `Field(f)` | a field step (stable) |
//! | `Variant(v)` | a variant step (unstable); the payload of a variant with one field is the variant step itself |
//! | `Index(_)`, `Elems` | the element step, with the stability of the type (`Vec`: unstable, array and slice: stable); `FnFacts::child` joins the step of a slice with the element step or the split step before it |
//! | `Split(s, side)` | the split step of split `s`, with the stability of the element step before it |
//! | `Deref(Box)` | the deref step, with the stability of the type |
//! | `Deref(Rc)` | the group root of the inner type; the handle place `h.*` joins |
//!
//! Each `Deref` adds the place before it to the pointer places
//! ([`Alpha::ptrs`]): an access reads them. `Deref(Ref)` needs the abstract
//! value of the reference: [`alpha_with`] asks a function for the places that
//! the reference at a fact place points into (the analysis reads its state,
//! `crate::analysis`), and [`alpha`] with no state returns
//! [`AlphaError::NeedsValue`].
//!
//! A field `env.k` of the environment of a closure body names a capture
//! (`docs/ir.md` 6.3, stage F11). A `ByRef` capture is a reference in the
//! environment and a `ByMove` capture a value of the environment: both are
//! places of the environment root `env`. A `Kept` capture is the cell of the
//! variable of the maker. In the summary of the closure ([`Roots::capture`])
//! it is the `Arg` root of the capture; in the facts that the checker reads
//! (an instantiated closure, [`Roots::instantiate`]) it is the place of the
//! variable in the maker. What a `ByRef` capture points into, and what the
//! references in a capture point into, come from the state (`Role::Capture`,
//! `Role::CaptureHeld`).
//!
//! The roots of the interface of a function body are `Param` roots: the
//! pointee of a reference parameter, or the pointees of the references in a
//! by-value parameter ([`Roots::param`]), and the pointees of the references
//! behind a parameter ([`Roots::held`], `*p`). [`Roots::role`] gives back
//! what a root is, so a fact place maps back to a move path
//! ([`Roots::path_of`]).

use std::collections::{BTreeSet, HashMap, HashSet};

use weft_facts::{FnFacts, PlaceId, RootId, RootKind, Step, StepKind};
use weft_ir::ty::{AdtKind, ExternDeref, Lang};
use weft_ir::{
    AdtId, BodyId, CaptureMode, ClosureId, DerefKind, LocalDecl, LocalId, LocalKind, Place,
    Program, Proj, Side, TempKind, Ty, TyId, TyTable,
};

use crate::analysis::domain::{Key, PathStep};
use crate::irbuild::subst;

/// The step from the root of a result ([`Role::Gret`]) to all that the
/// references in it reach ([`Roots::gret_behind`]).
const BEHIND: Step = Step {
    kind: StepKind::Deref,
    unstable: true,
};

/// True if place `q`, which is below the root of a result ([`Role::Gret`]), is
/// behind a reference in the result ([`Roots::gret_behind`]).
pub fn is_behind(facts: &FnFacts, q: PlaceId) -> bool {
    facts.place(q).steps.first() == Some(&BEHIND)
}

/// The key of a group root: the definition of an `rc` type, or another type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum GroupKey {
    /// A definition.
    Adt(AdtId),
    /// Another type.
    Ty(TyId),
}

/// What a root of a component is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Role {
    /// The value of a local (its key).
    Local(Key),
    /// The pointee of parameter `i` of a body: what a reference parameter
    /// points into, or what the references in a by-value parameter point
    /// into.
    Param(BodyId, u32),
    /// What the references behind parameter `i` of a body point into (`*p`).
    Held(BodyId, u32),
    /// The `rc` group of a type.
    Group,
    /// The callee frame of the run node with this id: the locals of the
    /// callee that its result points into.
    Frame(u32),
    /// A variable that a closure captures and that a closure changes, for
    /// the closures that the run node with this id gives back: the frame of
    /// the variable is gone, and each copy of the closures shares it.
    State(u32),
    /// A place of a caller that the body cannot name (`docs/ir.md` 6.3):
    /// code of a caller can give a reference into it.
    Caller,
    /// In the summary of a closure body: the value of capture `k` (what a
    /// `ByRef` capture points into, or the cell of a `Kept` capture).
    Capture(BodyId, u32),
    /// In the summary of a closure body: what the references in the value of
    /// capture `k` point into.
    CaptureHeld(BodyId, u32),
    /// In the summary of a closure body: what the references behind the
    /// references of capture `k` point into (each deeper level).
    CaptureDeep(BodyId, u32),
    /// The cell of a local that a closure captures `ByRef` (`docs/ir.md`
    /// 6.3): only the end of the local ends it, not a move.
    Cell(Key),
    /// In a generic body: what the result of a run of a value of the
    /// interface can point into, if the result type names a type parameter
    /// (plan stage R0z GENERIC, gret). The key is the parameter (or the
    /// capture, with `true`). No node changes it: the body gives no error
    /// for it. The fact generator finds where the body holds the result
    /// across code of a caller (part `held_results`), and a caller checks it
    /// with its type arguments.
    Gret(u32, bool),
}

/// The key of the group root of the `rc` type `inner` (the target of an
/// `Rc`): its definition, or the type.
fn group_key(tys: &TyTable, inner: TyId) -> GroupKey {
    match tys.try_get(inner) {
        Some(Ty::Adt(a, _)) => GroupKey::Adt(*a),
        _ => GroupKey::Ty(inner),
    }
}

/// The roots of one component, made when α first needs them.
#[derive(Clone, Debug, Default)]
pub struct Roots {
    /// The root place of the value of each local, by the body and the local
    /// that owns it (not an upvar local).
    locals: HashMap<(BodyId, LocalId), PlaceId>,
    /// The group root of each `rc` type.
    groups: HashMap<GroupKey, PlaceId>,
    /// The `Param` roots of the parameters of a body.
    params: HashMap<(BodyId, u32), PlaceId>,
    /// The `Held` roots of the parameters of a body.
    helds: HashMap<(BodyId, u32), PlaceId>,
    /// What each root is.
    roles: HashMap<RootId, Role>,
    /// The handle places `h.*` that α made.
    handles: HashSet<PlaceId>,
    /// The group root of the `rc` type of each handle place `h.*` that α
    /// made (the W0204 store check, stage F13).
    handle_groups: HashMap<PlaceId, PlaceId>,
    /// The callee frame root of each run node.
    frames: HashMap<u32, PlaceId>,
    /// The roots of the variables of made closures ([`Role::State`]).
    states: HashMap<(u32, crate::analysis::summary::VarKey), PlaceId>,
    /// The variable of each root of [`Self::states`].
    state_vars: HashMap<RootId, crate::analysis::summary::VarKey>,
    /// For each callee frame root: what the references in the frame can
    /// point into (`Summary::frame_held`, issue #171).
    frame_helds: HashMap<PlaceId, BTreeSet<PlaceId>>,
    /// The root of the places of a caller, if α made it.
    caller: Option<PlaceId>,
    /// The root of what the result of a run of each value of the interface
    /// points into, for a result type that names a type parameter
    /// ([`Role::Gret`]).
    gret: HashMap<(u32, bool), (PlaceId, bool, BTreeSet<weft_ir::TyId>)>,
    /// The definition of each group root of a definition.
    group_adts: HashMap<RootId, AdtId>,
    /// For each group root of a struct and each field of the struct: the
    /// fields that a reference in the field can point into
    /// ([`Roots::group_targets`]). A field with no entry can point anywhere
    /// in the group.
    group_fields: HashMap<(RootId, u32), Vec<(u32, String)>>,
    /// The stated place of each place field of a struct (`cur: &u8 in
    /// self.buf[]`), in terms of the struct (`self`).
    fields: HashMap<(AdtId, u32), crate::program::SigPlace>,
    /// The number of the cycle of inline parts of each definition that is on
    /// one ([`crate::props::TypeProps::cycle`]).
    cycles: HashMap<AdtId, u32>,
    /// The `Capture` root of each capture of a closure body.
    captures: HashMap<(BodyId, u32), PlaceId>,
    /// The `CaptureHeld` root of each capture of a closure body.
    capture_helds: HashMap<(BodyId, u32), PlaceId>,
    /// The captures of `capture_helds` whose type can hold a reference only
    /// through a type parameter ([`Roots::note_generic_held`]).
    generic_helds: std::collections::HashSet<(BodyId, u32)>,
    /// The `CaptureDeep` root of each capture of a closure body.
    capture_deeps: HashMap<(BodyId, u32), PlaceId>,
    /// The cell root of each local that a closure captures `ByRef`.
    cells: HashMap<Key, PlaceId>,
    /// The closure bodies whose `Kept` captures are the places of the maker
    /// (the instantiated facts, [`Roots::instantiate`]).
    instantiated: HashSet<BodyId>,
    /// The closure bodies whose parameter roots are `Arg` roots
    /// ([`Roots::closure_params`]).
    arg_params: HashSet<BodyId>,
    /// The key of the `rc` type of the target of each local root whose
    /// local is an `Rc` handle (`Rc<T>`): the key of `T`.
    local_handles: HashMap<PlaceId, GroupKey>,
}

/// The fact places of an IR place.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Alpha {
    /// The places that the IR place can be.
    pub places: Vec<PlaceId>,
    /// The pointer places on the path: for each `Deref`, the place before it.
    /// An access of the place reads them.
    pub ptrs: Vec<PlaceId>,
    /// The handle places `h.*` of each `Rc` handle on the path: a reference
    /// made through the handle depends on it (ADR 0003).
    pub handles: Vec<PlaceId>,
}

/// Why α has no result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlphaError {
    /// A dereference of a reference: the places come from the abstract value
    /// of the reference (stage F3).
    NeedsValue {
        /// The local whose place has the reference.
        local: LocalId,
    },
    /// A place that a later stage handles.
    Later(&'static str),
    /// The place does not fit its type, or names no local: a bug of the
    /// builder.
    BadPlace(String),
}

/// The local that owns the value of local `l` of body `body`: the site local
/// of an upvar local, through each upvar local on the way.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local or a parent does not exist.
pub fn owner_local(p: &Program, body: BodyId, l: LocalId) -> Result<(BodyId, LocalId), AlphaError> {
    let (mut body, mut l) = (body, l);
    // A parent has a lower id, so the walk ends.
    for _ in 0..=p.bodies.len() {
        let b = p
            .bodies
            .get(body.index())
            .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", body.0)))?;
        let d = b
            .locals
            .get(l.index())
            .ok_or_else(|| AlphaError::BadPlace(format!("no local _{} in b{}", l.0, body.0)))?;
        match d.kind {
            LocalKind::Upvar(site) => {
                body = b.parent.ok_or_else(|| {
                    AlphaError::BadPlace(format!("an upvar local of b{} with no parent", body.0))
                })?;
                l = site;
            }
            // The environment local of a copy region (plan stage R0k-b2) is a
            // view of the closure value of the region: the value owns the
            // cells of the captures.
            LocalKind::CopyEnv(_) => {
                l = p
                    .copy_env_value(body, l)
                    .filter(|v| v.is_local())
                    .map(|v| v.local)
                    .ok_or_else(|| {
                        AlphaError::BadPlace(format!(
                            "an environment local of b{} with no copy region",
                            body.0
                        ))
                    })?;
            }
            _ => return Ok((body, l)),
        }
    }
    Err(AlphaError::BadPlace(
        "an upvar chain with a cycle".to_string(),
    ))
}

/// The body whose frame body `b` runs in (stage R0d).
///
/// It is `b` for a function, a test or a closure body; for a handled body,
/// a clause or a scope body, the body of that kind that its parents reach
/// first. A handled body or a clause in a closure body has the closure body
/// as its root: it names the environment of the closure through upvar
/// locals.
pub fn unit_root(p: &Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        let Some(x) = p.bodies.get(at.index()) else {
            return at;
        };
        match (x.kind, x.parent) {
            (
                weft_ir::BodyKind::Handled(_)
                | weft_ir::BodyKind::Clause(..)
                | weft_ir::BodyKind::Scope(_),
                Some(up),
            ) => at = up,
            _ => return at,
        }
    }
    at
}

/// The closure body that body `b` is, or that it is inside through
/// handled bodies, clauses and scope bodies ([`unit_root`]).
pub fn unit_closure(p: &Program, b: BodyId) -> Option<BodyId> {
    let r = unit_root(p, b);
    p.closure_of(r).map(|_| r)
}

/// The text of a local in the facts: its name, or what it is.
pub fn local_text(tys: &TyTable, d: &LocalDecl) -> String {
    if let Some(n) = &d.name {
        return n.clone();
    }
    match d.kind {
        LocalKind::Return => "the result".to_string(),
        LocalKind::Param(i) => format!("parameter {i}"),
        LocalKind::Env | LocalKind::CopyEnv(_) => "env".to_string(),
        LocalKind::User => "a local".to_string(),
        LocalKind::Temp(k) => format!("{} temporary", temp_text(k)),
        LocalKind::Iterator => "the iterator".to_string(),
        LocalKind::Cap(e) => {
            let name = tys
                .effects()
                .get(e.index())
                .map_or_else(String::new, |d| d.name.clone());
            format!("capability of handle {name}")
        }
        LocalKind::Kont(_) => "resume".to_string(),
        LocalKind::ScopeCap => "the scope capability".to_string(),
        LocalKind::TaskResult(_) => "a task result".to_string(),
        LocalKind::Upvar(_) => "an upvar".to_string(),
    }
}

/// The text of the kind of a temporary.
const fn temp_text(k: TempKind) -> &'static str {
    match k {
        TempKind::Operand => "operand",
        TempKind::Callee => "callee",
        TempKind::Receiver => "receiver",
        TempKind::Scrutinee => "scrutinee",
        TempKind::Borrowed => "borrowed",
        TempKind::Promoted => "promoted",
        TempKind::Discarded => "discarded",
        TempKind::Value => "value",
    }
}

impl Roots {
    /// The root place of the value of local `l` of body `body`. An upvar local
    /// has the root of its site local.
    ///
    /// # Errors
    ///
    /// Returns [`AlphaError::BadPlace`] if the local does not exist.
    pub fn local(
        &mut self,
        p: &Program,
        tys: &TyTable,
        facts: &mut FnFacts,
        body: BodyId,
        l: LocalId,
    ) -> Result<PlaceId, AlphaError> {
        let key = owner_local(p, body, l)?;
        if let Some(&r) = self.locals.get(&key) {
            return Ok(r);
        }
        let d = p
            .bodies
            .get(key.0.index())
            .and_then(|b| b.locals.get(key.1.index()))
            .ok_or_else(|| AlphaError::BadPlace("no local".to_string()))?;
        // The environment of a closure body is the closure value of the run
        // node: an `Arg` root with no owner (`docs/ir.md` 6.3).
        let kind = if d.kind == LocalKind::Env {
            RootKind::Arg
        } else {
            RootKind::Local
        };
        let r = facts.add_root(local_text(tys, d), kind);
        self.locals.insert(key, r);
        self.roles.insert(facts.place(r).root, Role::Local(key));
        if let Some((Lang::Rc, [inner, ..])) = tys.lang(d.ty) {
            self.local_handles.insert(r, group_key(tys, *inner));
        }
        Ok(r)
    }

    /// Each local root whose local is an `Rc` handle, with the group root
    /// of its `rc` type, if α made that group root. A handle local can have
    /// no handle place `h.*` ([`Roots::handle_groups`]): no place of the
    /// facts goes through it.
    pub fn local_handles(&self) -> impl Iterator<Item = (PlaceId, PlaceId)> + '_ {
        self.local_handles
            .iter()
            .filter_map(|(h, k)| self.groups.get(k).map(|g| (*h, *g)))
    }

    /// The `Param` root of parameter `i` of body `body`, with the text
    /// `name`: the pointee of a reference parameter, or the pointees of the
    /// references in a by-value parameter.
    pub fn param(&mut self, facts: &mut FnFacts, body: BodyId, i: u32, name: &str) -> PlaceId {
        if let Some(&r) = self.params.get(&(body, i)) {
            return r;
        }
        let r = facts.add_root(name, self.param_kind(body));
        self.params.insert((body, i), r);
        self.roles.insert(facts.place(r).root, Role::Param(body, i));
        r
    }

    /// The `Param` root of parameter `i` of body `body`, if α made it.
    pub fn param_of(&self, body: BodyId, i: u32) -> Option<PlaceId> {
        self.params.get(&(body, i)).copied()
    }

    /// The type of the value that root `r` is: of its local, or of its
    /// parameter. `None` for another root.
    pub fn root_ty(&self, p: &Program, r: RootId) -> Option<weft_ir::TyId> {
        let (body, l) = match self.roles.get(&r)? {
            Role::Local(key) | Role::Cell(key) => *key,
            Role::Param(b, i) => (*b, *p.bodies.get(b.index())?.params.get(*i as usize)?),
            _ => return None,
        };
        Some(p.bodies.get(body.index())?.locals.get(l.index())?.ty)
    }

    /// The types that a value at root `r` can have. `None` if the root or
    /// a type on the way does not tell (a type parameter, a function value,
    /// an `Rc`).
    fn root_types(&self, p: &Program, tys: &mut TyTable, r: RootId) -> Option<Vec<TyId>> {
        // The types behind each reference in a value of type `t`, at each
        // depth.
        fn behind(tys: &TyTable, t: TyId) -> Option<Vec<TyId>> {
            let mut out = Vec::new();
            let mut known = true;
            known &= walk_types(tys, t, &mut |x| match tys.try_get(x) {
                Some(Ty::Ref(y)) => out.push(*y),
                Some(Ty::Fn(_) | Ty::Cont(..) | Ty::Cap(_) | Ty::Scope | Ty::Iter(_)) | None => {
                    known = false;
                }
                Some(Ty::Adt(..)) if matches!(tys.lang(x), Some((Lang::Rc | Lang::Weak, _))) => {
                    known = false;
                }
                _ => {}
            });
            known.then_some(out)
        }
        // The types that a value of type `t` points to: one type for a
        // reference, whatever its referent holds.
        let first = |tys: &TyTable, t: TyId| match tys.try_get(t) {
            Some(Ty::Ref(x)) => Some(vec![*x]),
            _ => behind(tys, t),
        };
        let local = |(b, l): Key| Some(p.bodies.get(b.index())?.locals.get(l.index())?.ty);
        let capture = |tys: &mut TyTable, b: BodyId, k: u32| {
            let (c, _) = p.closure_of(b)?;
            capture_ty(p, tys, c, k)
        };
        match *self.roles.get(&r)? {
            Role::Local(k) | Role::Cell(k) => Some(vec![local(k)?]),
            Role::Param(b, i) => {
                let l = *p.bodies.get(b.index())?.params.get(i as usize)?;
                first(tys, local((b, l))?)
            }
            Role::Held(b, i) => {
                let l = *p.bodies.get(b.index())?.params.get(i as usize)?;
                behind(tys, local((b, l))?)
            }
            Role::Capture(b, k) => {
                let t = capture(tys, b, k)?;
                let mut out = first(tys, t)?;
                out.push(t);
                Some(out)
            }
            Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k) => {
                let t = capture(tys, b, k)?;
                behind(tys, t)
            }
            Role::State(_) => match *self.state_vars.get(&r)? {
                (b, l, None) => Some(vec![local((b, l))?]),
                (b, _, Some(k)) => {
                    let t = capture(tys, b, k)?;
                    let mut out = first(tys, t)?;
                    out.push(t);
                    Some(out)
                }
            },
            _ => None,
        }
    }

    /// False if no value at place `q` has a part `step`: the types on the
    /// way are known, and none of them has the part.
    ///
    /// The environment of a closure has one set of places for all captures.
    /// So a path of one capture goes below a place of another one too
    /// (`x.l` with `x: &u64`), and in a loop such paths do not end (hole
    /// hunt round 41).
    pub fn fits(
        &self,
        p: &Program,
        tys: &mut TyTable,
        facts: &FnFacts,
        q: PlaceId,
        step: Step,
    ) -> bool {
        // A handle place names the use of the handle: the object is in the
        // group of its type, not below the handle.
        if self.handles.contains(&q) {
            return false;
        }
        self.types_at(p, tys, facts, q, Some(step))
            .is_none_or(|at| !at.is_empty())
    }

    /// The types that the value at place `q`, or at the step `step` below it,
    /// can have. `None` if the types on the way do not tell.
    fn types_at(
        &self,
        p: &Program,
        tys: &mut TyTable,
        facts: &FnFacts,
        q: PlaceId,
        step: Option<Step>,
    ) -> Option<Vec<At>> {
        let info = facts.place(q);
        let types = self.root_types(p, tys, info.root)?;
        let mut at: Vec<At> = types.into_iter().map(At::Ty).collect();
        for s in info.steps.iter().copied().chain(step) {
            at = steps_from(tys, &at, s)?;
        }
        Some(at)
    }

    /// True if a read of place `q` can give a copy of a reference: a type
    /// that the value there can have holds one, or the types do not tell.
    pub fn gives_refs(&self, p: &Program, tys: &mut TyTable, facts: &FnFacts, q: PlaceId) -> bool {
        let Some(at) = self.types_at(p, tys, facts, q, None) else {
            return true;
        };
        at.iter().any(|a| match *a {
            At::Ty(t) => crate::props::ir_props(tys, t).holds_refs,
            At::Variant(..) => true,
        })
    }

    /// The `Held` root of parameter `i` of body `body`, if α made it.
    pub fn held_of(&self, body: BodyId, i: u32) -> Option<PlaceId> {
        self.helds.get(&(body, i)).copied()
    }

    /// The `Held` root of parameter `i` of body `body` (the text `*name`):
    /// what the references behind the parameter point into. A caller puts
    /// in the places that the references in its argument point into.
    pub fn held(&mut self, facts: &mut FnFacts, body: BodyId, i: u32, name: &str) -> PlaceId {
        if let Some(&r) = self.helds.get(&(body, i)) {
            return r;
        }
        let r = facts.add_root(format!("*{name}"), self.param_kind(body));
        self.helds.insert((body, i), r);
        self.roles.insert(facts.place(r).root, Role::Held(body, i));
        r
    }

    /// The parameters of closure body `body` get `Arg` roots from now on: a
    /// change of what a parameter of a closure points into is a change of
    /// the places of a caller of the closure, not of a parameter of the
    /// function (`param_rooted`, W0703 asks for no row there).
    pub fn closure_params(&mut self, body: BodyId) {
        self.arg_params.insert(body);
    }

    /// The kind of the `Param` and `Held` roots of the parameters of body
    /// `body`.
    fn param_kind(&self, body: BodyId) -> RootKind {
        if self.arg_params.contains(&body) {
            RootKind::Arg
        } else {
            RootKind::Param
        }
    }

    /// Gives the table the stated place of each place field of the structs
    /// of the program `prog` of the analysis.
    pub fn set_field_places(&mut self, prog: &crate::Program) {
        for i in 0..prog.adts.len() {
            if let Some(c) = prog.props().cycle(crate::types::AdtId(i)) {
                self.cycles
                    .insert(AdtId(u32::try_from(i).unwrap_or(u32::MAX)), c);
            }
        }
        for (i, d) in prog.adts.iter().enumerate() {
            let crate::program::AdtKind::Struct(fs) = &d.kind else {
                continue;
            };
            let a = AdtId(u32::try_from(i).unwrap_or(u32::MAX));
            for (j, f) in fs.iter().enumerate() {
                if let Some(sp) = &f.place {
                    self.fields
                        .insert((a, u32::try_from(j).unwrap_or(u32::MAX)), sp.clone());
                }
            }
        }
    }

    /// True if a struct of the program has a place field.
    pub fn has_place_fields(&self) -> bool {
        !self.fields.is_empty()
    }

    /// The stated place of field `f` of struct `a`, if it is a place field.
    pub fn field_place(&self, a: AdtId, f: u32) -> Option<&crate::program::SigPlace> {
        self.fields.get(&(a, f))
    }

    /// What root `r` is, if this table made it.
    pub fn role(&self, r: RootId) -> Option<Role> {
        self.roles.get(&r).copied()
    }

    /// The roots of the values of the locals, with their keys.
    pub fn local_roots(&self) -> impl Iterator<Item = (Key, PlaceId)> + '_ {
        self.locals.iter().map(|(k, p)| (*k, *p))
    }

    /// The group root of each `rc` type that α made.
    pub fn rc_groups(&self) -> impl Iterator<Item = PlaceId> + '_ {
        self.groups.values().copied()
    }

    /// Each handle place `h.*` that α made with the group root of its `rc`
    /// type.
    pub fn handle_groups(&self) -> impl Iterator<Item = (PlaceId, PlaceId)> + '_ {
        self.handle_groups.iter().map(|(h, g)| (*h, *g))
    }

    /// True if `p` is a handle place `h.*` that α made.
    pub fn is_handle(&self, p: PlaceId) -> bool {
        self.handles.contains(&p)
    }

    /// The group root of the `rc` type of handle place `p`, if α made it.
    pub fn handle_group(&self, p: PlaceId) -> Option<PlaceId> {
        self.handle_groups.get(&p).copied()
    }

    /// The handle place `h.*` of the `Rc` handle at place `h`: a reference
    /// into the group through the handle depends on it (ADR 0003).
    ///
    /// A handle place is its own handle place.
    pub fn handle_place(&mut self, facts: &mut FnFacts, h: PlaceId) -> PlaceId {
        if self.handles.contains(&h) {
            return h;
        }
        let step = Step {
            kind: StepKind::Deref,
            unstable: true,
        };
        let hp = facts.child(h, step, ".*");
        self.handles.insert(hp);
        hp
    }

    /// The move path of fact place `p`, if its root is the value of a local:
    /// the local and the longest prefix of field and variant steps. A step
    /// of another kind (an element, a dereference, a wildcard) ends the
    /// path, so the path names the place or a place above it.
    pub fn path_of(&self, facts: &FnFacts, p: PlaceId) -> Option<(Key, Vec<PathStep>)> {
        let info = facts.places.get(p.index())?;
        let Some(Role::Local(key)) = self.role(info.root) else {
            return None;
        };
        let mut path = Vec::new();
        for s in &info.steps {
            match s.kind {
                StepKind::Field { id } if !weft_facts::is_wild_step(s) => {
                    path.push(PathStep::Field(id));
                }
                StepKind::Variant { id } => path.push(PathStep::Variant(id)),
                _ => break,
            }
        }
        Some((key, path))
    }

    /// The callee frame root of the run node `inst` (`docs/ir.md` 6.3): a
    /// local of the callee `callee` that the result points into.
    pub fn frame(&mut self, facts: &mut FnFacts, inst: u32, callee: &str) -> PlaceId {
        if let Some(&r) = self.frames.get(&inst) {
            return r;
        }
        let r = facts.add_root(format!("a local of {callee}"), RootKind::Local);
        self.frames.insert(inst, r);
        self.roles.insert(facts.place(r).root, Role::Frame(inst));
        r
    }

    /// The callee frame roots that this table made, with their run nodes.
    pub fn frame_roots(&self) -> impl Iterator<Item = (u32, PlaceId)> + '_ {
        self.frames.iter().map(|(i, p)| (*i, *p))
    }

    /// The root of the variable `var` (its name is `name`) that the closures
    /// that run node `inst` gives back share ([`Role::State`]).
    pub(crate) fn state(
        &mut self,
        facts: &mut FnFacts,
        inst: u32,
        var: crate::analysis::summary::VarKey,
        name: &str,
    ) -> PlaceId {
        if let Some(&r) = self.states.get(&(inst, var)) {
            return r;
        }
        let r = facts.add_root(
            format!("the variable `{name}` of a closure"),
            RootKind::Local,
        );
        self.states.insert((inst, var), r);
        self.state_vars.insert(facts.place(r).root, var);
        self.roles.insert(facts.place(r).root, Role::State(inst));
        r
    }

    /// Notes that the references in the callee frame root `frame` can point
    /// into the places `held` (`Summary::frame_held`, issue #171).
    pub fn add_frame_held(&mut self, frame: PlaceId, held: impl IntoIterator<Item = PlaceId>) {
        self.frame_helds.entry(frame).or_default().extend(held);
    }

    /// What the references in the callee frame root `frame` can point into,
    /// as far as the summaries of the callee tell ([`Self::add_frame_held`]).
    pub fn frame_held(&self, frame: PlaceId) -> Vec<PlaceId> {
        self.frame_helds
            .get(&frame)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default()
    }

    /// The group root of the `rc` objects of definition `a` (a signature
    /// place `Group`).
    pub fn group_of_adt(&mut self, tys: &TyTable, facts: &mut FnFacts, a: AdtId) -> PlaceId {
        let key = GroupKey::Adt(a);
        if let Some(&r) = self.groups.get(&key) {
            return r;
        }
        let name = tys
            .adts()
            .get(a.index())
            .map_or_else(|| format!("group {}", a.0), |d| d.name.clone());
        let r = facts.add_root(name, RootKind::Group);
        self.groups.insert(key, r);
        self.roles.insert(facts.place(r).root, Role::Group);
        self.group_adts.insert(facts.place(r).root, a);
        self.narrow_group(tys, facts.place(r).root, a);
        r
    }

    /// The definition of the group root `r`, if it is the group of a
    /// definition.
    pub fn group_adt(&self, r: RootId) -> Option<AdtId> {
        self.group_adts.get(&r).copied()
    }

    /// The root of the places of a caller that the body cannot name
    /// (`docs/ir.md` 6.3, kind `Arg`, shown as "a place of a caller"). Code
    /// of a caller (an operation of a handler of a caller) can give a
    /// reference into it and can change it.
    pub fn caller(&mut self, facts: &mut FnFacts) -> PlaceId {
        if let Some(r) = self.caller {
            return r;
        }
        let r = facts.add_root("a place of a caller", RootKind::Arg);
        self.caller = Some(r);
        self.roles.insert(facts.place(r).root, Role::Caller);
        r
    }

    /// The root of what the result of a run of value `key` of the interface
    /// points into ([`Role::Gret`]), with the text `name`, for a result of
    /// type `ty`. `generic` is true if the result type names a type
    /// parameter and holds no reference: then the body facts have no other
    /// place for it. A key that gets both kinds of results is `generic`.
    pub fn gret(
        &mut self,
        facts: &mut FnFacts,
        key: (u32, bool),
        name: &str,
        (generic, ty): (bool, weft_ir::TyId),
    ) -> PlaceId {
        if let Some(x) = self.gret.get_mut(&key) {
            x.1 |= generic;
            x.2.insert(ty);
            return x.0;
        }
        let r = facts.add_root(name, RootKind::Arg);
        self.gret.insert(key, (r, generic, BTreeSet::from([ty])));
        self.roles
            .insert(facts.place(r).root, Role::Gret(key.0, key.1));
        r
    }

    /// The place of all that the references in a result of root `root`
    /// ([`Roots::gret`]) reach: a place below the root.
    ///
    /// The body changes this place only through a reference that it reads out of
    /// the result (`m()[0].clear()`). A change of the result itself
    /// (`m().clear()`) is at the wildcard place of the root.
    pub fn gret_behind(&self, facts: &mut FnFacts, root: RootId) -> Option<PlaceId> {
        let top = self.gret.values().map(|x| x.0);
        let top = top.into_iter().find(|&r| facts.place(r).root == root)?;
        let behind = facts.child(top, BEHIND, "*");
        Some(facts.wildcard(behind))
    }

    /// The root of the places of a caller, if α made it.
    pub const fn caller_root(&self) -> Option<PlaceId> {
        self.caller
    }

    /// The roots of [`Roots::gret`], with their keys, if they are `generic`,
    /// and the types of the results.
    pub fn grets(
        &self,
    ) -> impl Iterator<Item = ((u32, bool), PlaceId, bool, &BTreeSet<weft_ir::TyId>)> + '_ {
        self.gret.iter().map(|(k, (p, g, t))| (*k, *p, *g, t))
    }

    /// The `Capture` root of capture `k` of closure body `body`, with the
    /// text `name`: in the summary of the closure, the value of the capture.
    pub fn capture(&mut self, facts: &mut FnFacts, body: BodyId, k: u32, name: &str) -> PlaceId {
        if let Some(&r) = self.captures.get(&(body, k)) {
            return r;
        }
        let r = facts.add_root(name, RootKind::Arg);
        self.captures.insert((body, k), r);
        self.roles
            .insert(facts.place(r).root, Role::Capture(body, k));
        r
    }

    /// The `Capture` root of capture `k` of closure body `body`, if this
    /// table made it ([`Roots::capture`]).
    pub fn capture_of(&self, body: BodyId, k: u32) -> Option<PlaceId> {
        self.captures.get(&(body, k)).copied()
    }

    /// The `CaptureHeld` root of capture `k` of closure body `body`, if the
    /// table made it.
    #[must_use]
    pub fn capture_held_at(&self, body: BodyId, k: u32) -> Option<PlaceId> {
        self.capture_helds.get(&(body, k)).copied()
    }

    /// The `CaptureDeep` root of capture `k` of closure body `body`, if the
    /// table made it.
    #[must_use]
    pub fn capture_deep_at(&self, body: BodyId, k: u32) -> Option<PlaceId> {
        self.capture_deeps.get(&(body, k)).copied()
    }

    /// The capture of closure body `body` whose value has fact place `q`, and
    /// true if `q` is the whole value: a part of the environment, or a place
    /// of the variable of a `ByRef` capture.
    #[must_use]
    pub fn env_part(&self, facts: &FnFacts, body: BodyId, q: PlaceId) -> Option<(u32, bool)> {
        let info = facts.places.get(q.index())?;
        let up = info.parent;
        match self.role(info.root)? {
            Role::Capture(b, k) if b == body => Some((k, up.is_none())),
            Role::Local((b, l)) if b == body && l == LocalId(1) => match info.steps.first()?.kind {
                weft_facts::StepKind::Field { id } => Some((id, info.steps.len() == 1)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Notes that capture `k` of closure body `body` can hold a reference
    /// or a function value only through a type parameter.
    pub fn note_generic_held(&mut self, body: BodyId, k: u32) {
        self.generic_helds.insert((body, k));
    }

    /// True for a capture of [`Roots::note_generic_held`].
    #[must_use]
    pub fn is_generic_held(&self, body: BodyId, k: u32) -> bool {
        self.generic_helds.contains(&(body, k))
    }

    /// The `CaptureHeld` root of capture `k` of closure body `body` (the
    /// text `*name`): what the references in the value of the capture point
    /// into.
    pub fn capture_held(
        &mut self,
        facts: &mut FnFacts,
        body: BodyId,
        k: u32,
        name: &str,
    ) -> PlaceId {
        if let Some(&r) = self.capture_helds.get(&(body, k)) {
            return r;
        }
        let r = facts.add_root(format!("*{name}"), RootKind::Arg);
        self.capture_helds.insert((body, k), r);
        self.roles
            .insert(facts.place(r).root, Role::CaptureHeld(body, k));
        r
    }

    /// The cell root of the local with key `key` (the text `x (cell)`): a
    /// closure that captures the local `ByRef` points into it.
    ///
    /// # Errors
    ///
    /// Returns [`AlphaError::BadPlace`] if the local does not exist.
    pub fn cell(
        &mut self,
        p: &Program,
        tys: &TyTable,
        facts: &mut FnFacts,
        key: Key,
    ) -> Result<PlaceId, AlphaError> {
        if let Some(&r) = self.cells.get(&key) {
            return Ok(r);
        }
        let d = p
            .bodies
            .get(key.0.index())
            .and_then(|b| b.locals.get(key.1.index()))
            .ok_or_else(|| AlphaError::BadPlace("no local".to_string()))?;
        let r = facts.add_root(format!("{} (cell)", local_text(tys, d)), RootKind::Local);
        self.cells.insert(key, r);
        self.roles.insert(facts.place(r).root, Role::Cell(key));
        Ok(r)
    }

    /// The `CaptureHeld` root of capture `k` of closure body `body`, with
    /// the name of the variable of the capture ([`capture_name`]).
    pub fn capture_held_of(
        &mut self,
        p: &Program,
        facts: &mut FnFacts,
        body: BodyId,
        k: u32,
    ) -> PlaceId {
        let name = p
            .closure_of(body)
            .map_or_else(|| format!("capture {k}"), |(c, _)| capture_name(p, c, k));
        self.capture_held(facts, body, k, &name)
    }

    /// The `CaptureDeep` root of capture `k` of closure body `body` (the
    /// text `**name`): what the references behind the references of the
    /// capture point into.
    pub fn capture_deep_of(
        &mut self,
        p: &Program,
        facts: &mut FnFacts,
        body: BodyId,
        k: u32,
    ) -> PlaceId {
        if let Some(&r) = self.capture_deeps.get(&(body, k)) {
            return r;
        }
        let name = p
            .closure_of(body)
            .map_or_else(|| format!("capture {k}"), |(c, _)| capture_name(p, c, k));
        let r = facts.add_root(format!("**{name}"), RootKind::Arg);
        self.capture_deeps.insert((body, k), r);
        self.roles
            .insert(facts.place(r).root, Role::CaptureDeep(body, k));
        r
    }

    /// The cell roots that this table made, with the keys of their locals.
    pub fn cell_roots(&self) -> impl Iterator<Item = (Key, PlaceId)> + '_ {
        self.cells.iter().map(|(k, p)| (*k, *p))
    }

    /// The `Kept` captures of closure body `body` are the places of the
    /// variables of the maker from now on: the facts that the checker reads
    /// (`docs/ir.md` 6.5, the instantiation of a closure component).
    pub fn instantiate(&mut self, body: BodyId) {
        self.instantiated.insert(body);
    }

    /// True if closure body `body` is instantiated ([`Roots::instantiate`]).
    pub fn is_instantiated(&self, body: BodyId) -> bool {
        self.instantiated.contains(&body)
    }

    /// The group root of the `rc` type `inner` (the target of an `Rc`).
    pub fn group(&mut self, tys: &TyTable, facts: &mut FnFacts, inner: TyId) -> PlaceId {
        let key = group_key(tys, inner);
        if let Some(&r) = self.groups.get(&key) {
            return r;
        }
        let name = match key {
            GroupKey::Adt(a) => tys
                .adts()
                .get(a.index())
                .map_or_else(|| tys.show(inner), |d| d.name.clone()),
            GroupKey::Ty(_) => tys.show(inner),
        };
        let r = facts.add_root(name, RootKind::Group);
        self.groups.insert(key, r);
        self.roles.insert(facts.place(r).root, Role::Group);
        if let GroupKey::Adt(a) = key {
            self.group_adts.insert(facts.place(r).root, a);
            self.narrow_group(tys, facts.place(r).root, a);
        }
        r
    }

    /// Records for each field of struct `a` (the group root `root`) the
    /// fields that a reference in it can point into: a field whose values
    /// can have a type that a reference in the first field points to. A
    /// generic struct, or a field whose types are not known, gets no entry
    /// (each place of the group).
    fn narrow_group(&mut self, tys: &TyTable, root: RootId, a: AdtId) {
        let Some(AdtKind::Struct(fs)) = tys.adts().get(a.index()).map(|d| &d.kind) else {
            return;
        };
        if fs.iter().any(|f| tys.mentions_param(f.ty)) {
            return;
        }
        let inside: Vec<Option<HashSet<TyId>>> =
            fs.iter().map(|f| inside_types(tys, f.ty)).collect();
        for (i, f) in fs.iter().enumerate() {
            let Some(targets) = ref_targets(tys, f.ty) else {
                continue;
            };
            let mut into = Vec::new();
            for (j, g) in fs.iter().enumerate() {
                let hit = inside
                    .get(j)
                    .and_then(Option::as_ref)
                    .is_none_or(|ts| ts.iter().any(|t| targets.contains(t)));
                if hit {
                    into.push((u32::try_from(j).unwrap_or(u32::MAX), g.name.clone()));
                }
            }
            self.group_fields
                .insert((root, u32::try_from(i).unwrap_or(u32::MAX)), into);
        }
    }

    /// The places that a reference in place `at` of the group root `top`
    /// can point into (`transfer::held_at` of a `Group` root): the wildcard
    /// place of each field of the group that its type can point into (a
    /// `&u64` in `Cache.refs` points into `Cache.data..`, not into
    /// `Cache.refs`: false positive FP-AB-RC of the review of stage F13), or
    /// the wildcard place of the group.
    pub fn group_targets(&self, facts: &mut FnFacts, top: PlaceId, at: PlaceId) -> Vec<PlaceId> {
        let first = facts
            .places
            .get(at.index())
            .and_then(|i| i.steps.first().copied());
        let root = facts.place(top).root;
        let fields = match first {
            Some(
                st @ Step {
                    kind: StepKind::Field { id },
                    ..
                },
            ) if !weft_facts::is_wild_step(&st) => self.group_fields.get(&(root, id)).cloned(),
            _ => None,
        };
        match fields {
            Some(fs) => fs
                .into_iter()
                .map(|(id, name)| {
                    let step = Step {
                        kind: StepKind::Field { id },
                        unstable: false,
                    };
                    let f = facts.child(top, step, &format!(".{name}"));
                    facts.wildcard(f)
                })
                .collect(),
            None => vec![facts.wildcard(top)],
        }
    }
}

/// The type of a place on the way of α: a type, or the payload of a variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum At {
    /// A value of this type.
    Ty(TyId),
    /// The payload of variant `v` of the enum type `t`.
    Variant(TyId, u32),
}

/// The step and the text of one projection, and the type after it.
enum Next {
    /// A new step.
    Step(Step, String, At),
    /// No step: the place stays, the type changes.
    Same(At),
}

/// The capture that `place` of body `body` names: the closure, the index
/// `k` and the mode of the capture, if the place is `env.k` (or a place
/// below it) of the environment local of a closure body.
///
/// The place can also be in a handled body, a clause or a scope body inside
/// the closure body: an upvar local of the environment local (stage R0d).
/// [`unit_root`] of such a body is the closure body.
pub fn env_capture(
    p: &Program,
    body: BodyId,
    place: &Place,
) -> Option<(ClosureId, u32, CaptureMode)> {
    let (ob, local) = if p.closure_of(body).is_some() {
        (body, place.local)
    } else {
        let b = p.body(body)?;
        if !matches!(b.local_kind(place.local)?, LocalKind::Upvar(_)) {
            return None;
        }
        owner_local(p, body, place.local).ok()?
    };
    let (c, decl) = p.closure_of(ob)?;
    let b = p.body(ob)?;
    if b.params.first() != Some(&local) || b.local_kind(local)? != LocalKind::Env {
        return None;
    }
    let Some(Proj::Field(f)) = place.proj.first() else {
        return None;
    };
    let cap = decl.captures.get(f.index())?;
    Some((c, f.0, cap.mode))
}

/// The capture of the environment local of a copy region that a place names.
///
/// It is the closure and the index `k` (plan stage R0k-b2), if `place` of
/// body `body` is `e.k` (or a place below it) of a local of kind
/// [`LocalKind::CopyEnv`].
pub fn copy_env_capture(p: &Program, body: BodyId, place: &Place) -> Option<(ClosureId, u32)> {
    let LocalKind::CopyEnv(c) = p.body(body)?.local_kind(place.local)? else {
        return None;
    };
    let Some(Proj::Field(f)) = place.proj.first() else {
        return None;
    };
    p.closures.get(c.index())?.captures.get(f.index())?;
    Some((c, f.0))
}

/// The source of a place `place` of body `body` through the captures of
/// closure bodies.
///
/// It is the body and the place of the variable whose cell a `Kept`
/// capture keeps, or that a `ByRef` capture points to (`(*env.j)`). A
/// capture of a capture goes on to the maker of the maker. A place that is
/// no such capture is its own source. An index step below
/// the capture stops the walk (an index local is a local of `body`).
pub fn capture_source(p: &Program, body: BodyId, place: &Place) -> (BodyId, Place) {
    let (mut b, mut q) = (body, place.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..p.bodies.len() {
        let skip = match env_capture(p, b, &q) {
            Some((_, _, CaptureMode::Kept)) => 1,
            Some((_, _, CaptureMode::ByRef))
                if q.proj.get(1) == Some(&Proj::Deref(DerefKind::Ref)) =>
            {
                2
            }
            _ => break,
        };
        let Some((c, k, _)) = env_capture(p, b, &q) else {
            break;
        };
        let Some((maker, mut src)) = p.closures.get(c.index()).and_then(|d| {
            d.captures
                .get(k as usize)
                .map(|x| (d.maker, x.source.clone()))
        }) else {
            break;
        };
        if q.proj
            .iter()
            .skip(skip)
            .any(|x| matches!(x, Proj::Index(_)))
        {
            break;
        }
        src.proj.extend(q.proj.iter().skip(skip).cloned());
        b = maker;
        q = src;
    }
    (b, q)
}

/// The type of field `k` of the environment of closure `c`.
///
/// It is the type of the source of the capture in the maker, or a reference
/// to it for a `ByRef` capture. A maker has a lower id than its closures, so
/// the walk ends.
pub fn capture_ty(p: &Program, tys: &mut TyTable, c: ClosureId, k: u32) -> Option<TyId> {
    let decl = p.closures.get(c.index())?;
    let cap = decl.captures.get(k as usize)?;
    if decl.maker.index() >= decl.body.index() {
        return None;
    }
    let src = place_ty(p, tys, decl.maker, &cap.source)?;
    Some(match cap.mode {
        CaptureMode::ByRef => tys.intern(Ty::Ref(src)),
        _ => src,
    })
}

/// The name of capture `k` of closure `c`: the name of the variable that
/// it captures, through the captures of the makers.
pub fn capture_name(p: &Program, c: ClosureId, k: u32) -> String {
    let mut at = (c, k);
    for _ in 0..=p.closures.len() {
        let Some(decl) = p.closures.get(at.0.index()) else {
            break;
        };
        let Some(cap) = decl.captures.get(at.1 as usize) else {
            break;
        };
        if let Some((oc, ok, _)) = env_capture(p, decl.maker, &cap.source) {
            at = (oc, ok);
            continue;
        }
        return owner_local(p, decl.maker, cap.source.local)
            .ok()
            .and_then(|(b, l)| {
                p.bodies
                    .get(b.index())
                    .and_then(|x| x.locals.get(l.index()))
            })
            .and_then(|d| d.name.clone())
            .unwrap_or_else(|| format!("capture {k}"));
    }
    format!("capture {k}")
}

/// The type at the base of `place` of body `body`, and the number of
/// projections that the base covers: a field of the environment of a
/// closure body is the capture itself ([`env_capture`]).
fn base_at(p: &Program, tys: &mut TyTable, body: BodyId, place: &Place) -> Option<(At, usize)> {
    if let Some((c, k, _)) = env_capture(p, body, place) {
        return Some((At::Ty(capture_ty(p, tys, c, k)?), 1));
    }
    if let Some((c, k)) = copy_env_capture(p, body, place) {
        return Some((At::Ty(capture_ty(p, tys, c, k)?), 1));
    }
    Some((At::Ty(local_ty(p, body, place.local).ok()?), 0))
}

/// The type of a local of body `body`.
fn local_ty(p: &Program, body: BodyId, l: LocalId) -> Result<TyId, AlphaError> {
    p.bodies
        .get(body.index())
        .and_then(|b| b.locals.get(l.index()))
        .map(|d| d.ty)
        .ok_or_else(|| AlphaError::BadPlace(format!("no local _{} in b{}", l.0, body.0)))
}

/// Whether the element step of a buffer type `t` is unstable, and the element
/// type. An error for a type with no elements.
fn elem(tys: &TyTable, t: TyId) -> Result<(bool, TyId), AlphaError> {
    let bad = || AlphaError::BadPlace(format!("`{}` has no elements", tys.show(t)));
    match tys.try_get(t).ok_or_else(bad)? {
        // The parent of an element of a slice can name the elements: then
        // `child` adds no step.
        Ty::Array(x, _) | Ty::Slice(x) => Ok((false, *x)),
        Ty::Adt(a, args) => match tys.adts().get(a.index()).map(|d| &d.kind) {
            Some(AdtKind::Extern {
                elem_unstable: Some(u),
                ..
            }) => Ok((*u, args.first().copied().ok_or_else(bad)?)),
            _ => Err(bad()),
        },
        _ => Err(bad()),
    }
}

/// The step of projection `pr` on a place of type `at`.
fn next(tys: &mut TyTable, at: At, pr: &Proj, last: Option<Step>) -> Result<Next, AlphaError> {
    let bad = |what: &str| AlphaError::BadPlace(format!("{what} does not fit the type"));
    let field = |id: u32| Step {
        kind: StepKind::Field { id },
        unstable: false,
    };
    match (at, pr) {
        (At::Variant(t, v), Proj::Field(f)) => {
            let (args, fields) = match tys.try_get(t) {
                Some(Ty::Adt(a, args)) => match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Enum(vs)) => (
                        args.clone(),
                        vs.get(v as usize)
                            .map(|x| x.fields.clone())
                            .unwrap_or_default(),
                    ),
                    _ => return Err(bad("a payload field")),
                },
                _ => return Err(bad("a payload field")),
            };
            let fty = *fields
                .get(f.index())
                .ok_or_else(|| bad("a payload field"))?;
            let fty = subst(tys, fty, &args);
            // The variant step names the payload of a variant with one field.
            if fields.len() == 1 {
                Ok(Next::Same(At::Ty(fty)))
            } else {
                Ok(Next::Step(field(f.0), format!(".{}", f.0), At::Ty(fty)))
            }
        }
        (At::Variant(..), _) => Err(bad("a projection of a payload")),
        (At::Ty(t), Proj::Field(f)) => match tys.try_get(t).cloned() {
            Some(Ty::Tuple(ts)) => {
                let x = *ts.get(f.index()).ok_or_else(|| bad("a tuple part"))?;
                Ok(Next::Step(field(f.0), format!(".{}", f.0), At::Ty(x)))
            }
            Some(Ty::Adt(a, args)) => {
                let fd = match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Struct(fs)) => fs.get(f.index()).cloned(),
                    _ => None,
                };
                let fd = fd.ok_or_else(|| bad("a field"))?;
                let x = subst(tys, fd.ty, &args);
                Ok(Next::Step(field(f.0), format!(".{}", fd.name), At::Ty(x)))
            }
            _ => Err(bad("a field")),
        },
        (At::Ty(t), Proj::Variant(v)) => {
            let name = match tys.try_get(t) {
                Some(Ty::Adt(a, _)) => match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Enum(vs)) => vs.get(v.index()).map(|x| x.name.clone()),
                    _ => None,
                },
                _ => None,
            };
            let name = name.ok_or_else(|| bad("a variant"))?;
            let step = Step {
                kind: StepKind::Variant { id: v.0 },
                unstable: true,
            };
            Ok(Next::Step(step, format!(".{name}"), At::Variant(t, v.0)))
        }
        (At::Ty(t), Proj::Index(_)) => {
            let (unstable, x) = elem(tys, t)?;
            let step = Step {
                kind: StepKind::Elem,
                unstable,
            };
            Ok(Next::Step(step, "[]".to_string(), At::Ty(x)))
        }
        (At::Ty(t), Proj::Elems) => {
            let (unstable, x) = elem(tys, t)?;
            let slice = tys.intern(Ty::Slice(x));
            let step = Step {
                kind: StepKind::Elem,
                unstable,
            };
            Ok(Next::Step(step, "[]".to_string(), At::Ty(slice)))
        }
        (At::Ty(t), Proj::Split(s, side)) => {
            if !matches!(tys.try_get(t), Some(Ty::Slice(_))) {
                return Err(bad("a split"));
            }
            let hi = *side == Side::Right;
            // A side of a split moves with the elements that it names.
            let unstable = last.is_some_and(|l| l.kind == StepKind::Elem && l.unstable);
            let step = Step {
                kind: StepKind::Seg { split: s.0, hi },
                unstable,
            };
            let text = if hi { "[k..]" } else { "[..k]" };
            Ok(Next::Step(step, text.to_string(), At::Ty(t)))
        }
        (At::Ty(t), Proj::Deref(DerefKind::Box)) => {
            let (lang, deref, inner) = match tys.try_get(t) {
                Some(Ty::Adt(a, args)) => {
                    let d = tys.adts().get(a.index());
                    let deref = match d.map(|d| &d.kind) {
                        Some(AdtKind::Extern { deref, .. }) => *deref,
                        _ => None,
                    };
                    (d.and_then(|d| d.lang), deref, args.first().copied())
                }
                _ => (None, None, None),
            };
            let inner = inner.ok_or_else(|| bad("a dereference"))?;
            let unstable = match (lang, deref) {
                (_, Some(ExternDeref::Stable)) => false,
                (Some(Lang::Box), _) | (_, Some(ExternDeref::Unstable)) => true,
                _ => return Err(bad("a dereference")),
            };
            let step = Step {
                kind: StepKind::Deref,
                unstable,
            };
            Ok(Next::Step(step, String::new(), At::Ty(inner)))
        }
        (At::Ty(_), Proj::Deref(DerefKind::Rc | DerefKind::Ref)) => {
            Err(AlphaError::BadPlace("a dereference outside α".to_string()))
        }
    }
}

/// The types after step `step` from a place that has one of the types `at`.
/// Empty if no type has the step. `None` if the types do not tell.
fn steps_from(tys: &mut TyTable, at: &[At], step: Step) -> Option<Vec<At>> {
    if weft_facts::is_wild_step(&step) {
        return None;
    }
    let mut out = Vec::new();
    for &a in at {
        if let At::Ty(t) = a {
            match tys.try_get(t)? {
                Ty::Param(_)
                | Ty::Fn(_)
                | Ty::Scope
                | Ty::Cap(_)
                | Ty::Cont(..)
                | Ty::Iter(_)
                | Ty::Never => return None,
                _ => {}
            }
        }
        let pr = match step.kind {
            StepKind::Field { id } => Proj::Field(weft_ir::FieldIdx(id)),
            StepKind::Variant { id } => Proj::Variant(weft_ir::VariantIdx(id)),
            // A handle place `h.*` has the step `Deref` too.
            StepKind::Deref | StepKind::Seg { .. } => return None,
            // An element step can name the elements as a slice too.
            StepKind::Elem => Proj::Elems,
        };
        let Ok(Next::Step(_, _, next_at)) = next(tys, a, &pr, None) else {
            continue;
        };
        match (step.kind, next_at) {
            (StepKind::Elem, At::Ty(slice)) => {
                out.push(next_at);
                if let Some(Ty::Slice(x)) = tys.try_get(slice) {
                    out.push(At::Ty(*x));
                }
            }
            // The step of a variant with one field names the field.
            (StepKind::Variant { .. }, At::Variant(..)) => {
                match next(tys, next_at, &Proj::Field(weft_ir::FieldIdx(0)), None) {
                    Ok(Next::Same(field)) => out.push(field),
                    _ => out.push(next_at),
                }
            }
            _ => out.push(next_at),
        }
    }
    Some(out)
}

/// A place field of a struct (`cur: &u8 in self.buf[]`): the definition and
/// the index of the field.
pub type PlaceField = (AdtId, u32);

/// A place field of a value, and its place.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FieldSlot {
    /// The place of the field.
    pub at: PlaceId,
    /// The places that a reference in the field can point into.
    pub refs: Vec<PlaceId>,
    /// The field. `None` for a place that holds more than one field.
    pub field: Option<PlaceField>,
}

impl FieldSlot {
    /// The fields somewhere at wildcard place `w`: they point into `w`.
    fn all(w: PlaceId) -> Self {
        Self {
            at: w,
            refs: vec![w],
            field: None,
        }
    }
}

/// The place fields that parameter `i` of body `body` can reach through the
/// references of its type, if the parameter has a `Param` root.
///
/// The type gives the places: a field, a payload, an element or the target
/// of a `Box`. A reference below the pointee of the parameter goes to the
/// `Held` root of the parameter, which has one place for all pointees: there,
/// the slot is that whole place.
pub fn param_fields(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    i: u32,
) -> Vec<FieldSlot> {
    if roots.fields.is_empty() {
        return Vec::new();
    }
    let Some(d) = p.bodies.get(body.index()).and_then(|b| {
        b.params
            .get(i as usize)
            .and_then(|l| b.locals.get(l.index()))
    }) else {
        return Vec::new();
    };
    let Some(&root) = roots.params.get(&(body, i)) else {
        return Vec::new();
    };
    let (ty, name) = (d.ty, d.name.clone());
    let targets = match tys.try_get(ty) {
        Some(&Ty::Ref(t)) => vec![t],
        _ => pointees(tys, ty),
    };
    let mut out = Vec::new();
    let mut held = false;
    for t in targets {
        let mut seen = Vec::new();
        held |= fields_at(tys, facts, roots, root, At::Ty(t), &mut seen, &mut out);
    }
    if held {
        let name = name.unwrap_or_else(|| format!("parameter {i}"));
        let h = roots.held(facts, body, i, &name);
        let w = facts.wildcard(h);
        out.push(FieldSlot::all(w));
    }
    out.sort();
    out.dedup();
    out
}

/// The place fields of the struct elements of local `l` of body `body`: each
/// place that has an element step.
pub fn element_fields(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    l: LocalId,
) -> Vec<FieldSlot> {
    let Some(t) = p
        .bodies
        .get(body.index())
        .and_then(|b| b.locals.get(l.index()))
        .map(|d| d.ty)
    else {
        return Vec::new();
    };
    if matches!(tys.try_get(t), Some(Ty::Ref(_)))
        || !loose_fields(tys, roots, t).iter().any(|(_, loose)| *loose)
    {
        return Vec::new();
    }
    let Ok(root) = roots.local(p, tys, facts, body, l) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    fields_at(
        tys,
        facts,
        roots,
        root,
        At::Ty(t),
        &mut Vec::new(),
        &mut out,
    );
    out.retain(|s| {
        facts
            .place(s.at)
            .steps
            .iter()
            .any(|x| x.kind == StepKind::Elem || weft_facts::is_wild_step(x))
    });
    out
}

/// The place fields of the objects of `Rc` type `inner`, in its group.
pub fn group_fields(
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    inner: TyId,
) -> Vec<FieldSlot> {
    let root = roots.group(tys, facts, inner);
    let mut out = Vec::new();
    fields_at(
        tys,
        facts,
        roots,
        root,
        At::Ty(inner),
        &mut Vec::new(),
        &mut out,
    );
    out
}

/// The places in the objects of `Rc` type `inner` that hold references with
/// no stated place (hole hunt round 19).
///
/// Each field of a struct with such a reference, or the whole object of
/// another type. The caller of a body can
/// put references there, and each points into its group
/// ([`Roots::group_targets`]).
pub fn group_refs(
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    inner: TyId,
) -> Vec<FieldSlot> {
    if !holds_loose_ref(tys, roots, inner) || !can_point_inside(tys, inner) {
        return Vec::new();
    }
    let top = roots.group(tys, facts, inner);
    let fields = match tys.try_get(inner) {
        Some(Ty::Adt(a, _)) => {
            let a = *a;
            let is_struct = tys
                .adts()
                .get(a.index())
                .is_some_and(|d| matches!(d.kind, AdtKind::Struct(_)));
            is_struct.then_some(a)
        }
        _ => None,
    };
    let mut at = Vec::new();
    if let Some(a) = fields {
        for pr in parts_of_ty(tys, At::Ty(inner)) {
            let Proj::Field(f) = pr else { continue };
            let Ok(Next::Step(step, text, At::Ty(t))) = next(tys, At::Ty(inner), &pr, None) else {
                continue;
            };
            if roots.field_place(a, f.0).is_none() && holds_loose_ref(tys, roots, t) {
                at.push(facts.child(top, step, &text));
            }
        }
    } else {
        at.push(top);
    }
    at.into_iter()
        .map(|q| FieldSlot {
            at: q,
            refs: roots.group_targets(facts, top, q),
            field: None,
        })
        .collect()
}

/// The places behind the reference parameter `i` of body `body` that hold
/// references with no stated place (hole hunt round 19).
///
/// Each field of a
/// struct with such a reference, also in a field that is a struct, or the
/// whole value of another type. The caller can put a reference there that
/// points into the same value.
pub fn param_refs(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &Roots,
    body: BodyId,
    i: u32,
) -> Vec<PlaceId> {
    let ty = p.bodies.get(body.index()).and_then(|b| {
        let l = b.params.get(i as usize)?;
        Some(b.locals.get(l.index())?.ty)
    });
    let (Some(ty), Some(&root)) = (ty, roots.params.get(&(body, i))) else {
        return Vec::new();
    };
    match tys.try_get(ty) {
        Some(&Ty::Ref(inner)) => loose_places(tys, facts, roots, (root, inner)),
        _ => Vec::new(),
    }
}

/// The places as [`param_refs`], behind each captured reference of closure
/// body `body`.
pub fn capture_refs(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
) -> Vec<PlaceId> {
    let Some((_, decl)) = p.closure_of(body) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (k, cap) in decl.captures.iter().enumerate() {
        let ty = place_ty(p, tys, decl.maker, &cap.source);
        let Some(&Ty::Ref(inner)) = ty.and_then(|t| tys.try_get(t)) else {
            continue;
        };
        if holds_loose_ref(tys, roots, inner) {
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            let root = roots.capture_held_of(p, facts, body, k);
            out.extend(loose_places(tys, facts, roots, (root, inner)));
        }
    }
    out
}

/// The places in the value of type `inner` at `top` that hold references with
/// no stated place ([`param_refs`]).
fn loose_places(
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &Roots,
    (top, inner): (PlaceId, TyId),
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    let mut todo = vec![(top, inner, Vec::new())];
    while let Some((at, t, mut seen)) = todo.pop() {
        if !holds_loose_ref(tys, roots, t) {
            continue;
        }
        let fields = match tys.try_get(t) {
            Some(Ty::Adt(a, _)) if !seen.contains(a) => {
                let a = *a;
                let kind = tys.adts().get(a.index()).map(|d| &d.kind);
                matches!(kind, Some(AdtKind::Struct(_))).then_some(a)
            }
            _ => None,
        };
        let Some(a) = fields else {
            out.push(at);
            continue;
        };
        seen.push(a);
        for pr in parts_of_ty(tys, At::Ty(t)) {
            let Proj::Field(f) = pr else { continue };
            if roots.field_place(a, f.0).is_some() {
                continue;
            }
            if let Ok(Next::Step(step, text, At::Ty(x))) = next(tys, At::Ty(t), &pr, None) {
                if holds_loose_ref(tys, roots, x) {
                    todo.push((facts.child(at, step, &text), x, seen.clone()));
                }
            }
        }
    }
    out
}

/// True if a value of type `t` owns a reference that is not in a place
/// field.
fn holds_loose_ref(tys: &mut TyTable, roots: &Roots, t: TyId) -> bool {
    let mut todo = Reach::new(t);
    while let Some((at, way, ())) = todo.pop() {
        if let At::Ty(t) = at {
            if matches!(tys.try_get(t), Some(Ty::Ref(_))) {
                return true;
            }
        }
        let adt = match at {
            At::Ty(t) => match tys.try_get(t) {
                Some(Ty::Adt(a, _)) => Some(*a),
                _ => None,
            },
            At::Variant(..) => None,
        };
        for pr in parts_of_ty(tys, at) {
            if let (Some(a), Proj::Field(f)) = (adt, &pr) {
                if roots.field_place(a, f.0).is_some() {
                    continue;
                }
            }
            if let Ok(Next::Step(_, _, to) | Next::Same(to)) = next(tys, at, &pr, None) {
                todo.push(tys, to, &way, ());
            }
        }
    }
    false
}

/// True if a reference in a value of type `t` can point into the same value:
/// the value has a part of the type behind the reference. A type parameter
/// can be each type, and a slice is a part of a list or of an array. So
/// `(&Vec<u64>, &u64)` is false: the references point to places of a caller,
/// and the caller checks them (W0312).
fn can_point_inside(tys: &mut TyTable, t: TyId) -> bool {
    let mut own: BTreeSet<TyId> = BTreeSet::new();
    let mut behind: BTreeSet<TyId> = BTreeSet::new();
    let mut todo = Reach::new(t);
    while let Some((at, way, ())) = todo.pop() {
        if let At::Ty(x) = at {
            own.insert(x);
            if let Some(&Ty::Ref(to)) = tys.try_get(x) {
                behind.insert(to);
                continue;
            }
        }
        for pr in parts_of_ty(tys, at) {
            if let Ok(Next::Step(_, _, to) | Next::Same(to)) = next(tys, at, &pr, None) {
                todo.push(tys, to, &way, ());
            }
        }
    }
    let open = |x: &TyId| matches!(tys.try_get(*x), None | Some(Ty::Param(_)));
    own.iter().any(open)
        || behind.iter().any(|x| {
            own.contains(x) || open(x) || matches!(tys.try_get(*x), Some(Ty::Slice(_) | Ty::Fn(_)))
        })
}

/// The types `T` of the `Rc<T>` handles that type `t` can reach, also behind
/// a reference or another handle.
pub fn rc_targets(tys: &mut TyTable, t: TyId) -> Vec<TyId> {
    let mut out = Vec::new();
    let mut todo = Reach::new(t);
    while let Some((at, way, ())) = todo.pop() {
        if let At::Ty(t) = at {
            if let Some(&Ty::Ref(x)) = tys.try_get(t) {
                todo.push(tys, At::Ty(x), &way, ());
                continue;
            }
            if let Some(x) = rc_target(tys, t) {
                out.push(x);
                todo.push(tys, At::Ty(x), &way, ());
                continue;
            }
        }
        todo.push_parts(tys, at, &way, |_| ());
    }
    out
}

/// The target of the handle type `t` (`Rc<T>`, `Weak<T>`).
fn rc_target(tys: &TyTable, t: TyId) -> Option<TyId> {
    match tys.lang(t) {
        Some((Lang::Rc | Lang::Weak, [x, ..])) => Some(*x),
        _ => None,
    }
}

/// The parts of a type that a search did not visit yet. A part comes with the
/// definitions on the way to it, and with what the search knows about the way.
struct Reach<T> {
    /// The parts that the search saw.
    seen: HashSet<(At, T)>,
    /// The parts that it did not visit.
    todo: Vec<(At, Vec<AdtId>, T)>,
    /// A type that grows at each depth (`Nest<T>` with a `Nest<Box<T>>`
    /// inside) stopped the search.
    grows: bool,
}

/// How many times a definition can be on the way to a part ([`Reach`]).
const MAX_NEST: usize = 8;

impl<T: Copy + Eq + std::hash::Hash + Default> Reach<T> {
    /// The search from type `t`.
    fn new(t: TyId) -> Self {
        Self {
            seen: HashSet::from([(At::Ty(t), T::default())]),
            todo: vec![(At::Ty(t), Vec::new(), T::default())],
            grows: false,
        }
    }

    /// The next part.
    fn pop(&mut self) -> Option<(At, Vec<AdtId>, T)> {
        self.todo.pop()
    }

    /// Adds part `at` of the last part on the way `way`.
    fn push(&mut self, tys: &TyTable, at: At, way: &[AdtId], x: T) {
        let mut way = way.to_vec();
        if let At::Ty(t) = at {
            if let Some(Ty::Adt(a, _)) = tys.try_get(t) {
                if way.iter().filter(|b| *b == a).count() >= MAX_NEST {
                    self.grows = true;
                    return;
                }
                way.push(*a);
            }
        }
        if self.seen.insert((at, x)) {
            self.todo.push((at, way, x));
        }
    }

    /// Adds each part of `at`. `x` gives what the search knows at the part
    /// from its projection.
    fn push_parts(&mut self, tys: &mut TyTable, at: At, way: &[AdtId], x: impl Fn(&Proj) -> T) {
        for pr in parts_of_ty(tys, at) {
            if let Ok(Next::Step(_, _, to) | Next::Same(to)) = next(tys, at, &pr, None) {
                self.push(tys, to, way, x(&pr));
            }
        }
    }
}

/// The place fields that a value of type `t` owns. The flag is true if the
/// field is in an element of a list or in an `Rc` object: no variable of a
/// local follows it there.
///
/// For a type that grows at each depth, the result has each place field of
/// the program.
pub fn loose_fields(tys: &mut TyTable, roots: &Roots, t: TyId) -> BTreeSet<(PlaceField, bool)> {
    let mut out = BTreeSet::new();
    if roots.fields.is_empty() {
        return out;
    }
    let mut todo = Reach::new(t);
    while let Some((at, way, loose)) = todo.pop() {
        if let At::Ty(t) = at {
            if let Some(x) = rc_target(tys, t) {
                todo.push(tys, At::Ty(x), &way, true);
            }
            if let Some(Ty::Adt(a, _)) = tys.try_get(t) {
                let own = roots.fields.keys().filter(|(b, _)| b == a);
                out.extend(own.map(|f| (*f, loose)));
            }
        }
        todo.push_parts(tys, at, &way, |pr| loose || matches!(pr, Proj::Index(_)));
    }
    if todo.grows && !out.is_empty() {
        out.extend(roots.fields.keys().map(|f| (*f, true)));
    }
    out
}

/// The projections of a type that [`next`] can follow to a part of it.
fn parts_of_ty(tys: &TyTable, at: At) -> Vec<Proj> {
    let count = |n: usize| 0..u32::try_from(n).unwrap_or(u32::MAX);
    let fields = |n: usize| {
        count(n)
            .map(|j| Proj::Field(weft_ir::FieldIdx(j)))
            .collect::<Vec<Proj>>()
    };
    let (t, variant) = match at {
        At::Ty(t) => (t, None),
        At::Variant(t, v) => (t, Some(v)),
    };
    match tys.try_get(t) {
        Some(Ty::Tuple(ts)) => fields(ts.len()),
        Some(Ty::Array(..) | Ty::Slice(_)) => vec![Proj::Index(LocalId(0))],
        Some(Ty::Adt(a, _)) => {
            let Some(d) = tys.adts().get(a.index()) else {
                return Vec::new();
            };
            match (&d.kind, variant) {
                (AdtKind::Struct(fs), _) => fields(fs.len()),
                (AdtKind::Enum(vs), Some(v)) => {
                    fields(vs.get(v as usize).map_or(0, |x| x.fields.len()))
                }
                (AdtKind::Enum(vs), None) => count(vs.len())
                    .map(|v| Proj::Variant(weft_ir::VariantIdx(v)))
                    .collect(),
                (AdtKind::Extern { elem_unstable, .. }, _) => {
                    if d.lang == Some(Lang::Box) {
                        vec![Proj::Deref(DerefKind::Box)]
                    } else if elem_unstable.is_some() {
                        vec![Proj::Index(LocalId(0))]
                    } else {
                        Vec::new()
                    }
                }
            }
        }
        _ => Vec::new(),
    }
}

/// The targets of the references in type `t`, not below another reference.
fn pointees(tys: &mut TyTable, t: TyId) -> Vec<TyId> {
    let mut out = Vec::new();
    let mut todo = Reach::new(t);
    while let Some((at, way, ())) = todo.pop() {
        if let At::Ty(t) = at {
            if let Some(&Ty::Ref(x)) = tys.try_get(t) {
                out.push(x);
                continue;
            }
        }
        todo.push_parts(tys, at, &way, |_| ());
    }
    out
}

/// Adds the place fields of the value of type `at` at place `q` to `out`.
/// True if a reference below `q` that is not a place field can reach another
/// place field. The walk stops at the second definition of a cycle on the way
/// (`seen`), as the builder does for the fields with no value
/// (`Lower::unset_fields`): that place stands for each place field below it.
fn fields_at(
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &Roots,
    q: PlaceId,
    at: At,
    seen: &mut Vec<u32>,
    out: &mut Vec<FieldSlot>,
) -> bool {
    if let At::Ty(t) = at {
        if !reaches_field(tys, roots, t) {
            return false;
        }
        if matches!(tys.try_get(t), Some(Ty::Ref(_))) {
            return true;
        }
        if let Some(Ty::Adt(a, _)) = tys.try_get(t) {
            if let Some(&c) = roots.cycles.get(a) {
                if seen.contains(&c) {
                    let w = facts.wildcard(q);
                    out.push(FieldSlot::all(w));
                    return false;
                }
                seen.push(c);
            }
        }
    }
    let depth = seen.len();
    let mut held = false;
    for pr in parts_of_ty(tys, at) {
        let stated = match (at, &pr) {
            (At::Ty(t), Proj::Field(f)) => match tys.try_get(t) {
                Some(Ty::Adt(a, _)) => roots.field_place(*a, f.0).cloned(),
                _ => None,
            },
            _ => None,
        };
        let last = facts.place(q).steps.last().copied();
        let Ok(step) = next(tys, at, &pr, last) else {
            continue;
        };
        let (x, after) = match step {
            Next::Step(s, text, after) => (facts.child(q, s, &text), after),
            Next::Same(after) => (q, after),
        };
        if let Some(sp) = stated {
            let refs = crate::analysis::transfer::field_places(facts, q, &sp);
            let field = match (at, &pr) {
                (At::Ty(t), Proj::Field(f)) => match tys.try_get(t) {
                    Some(Ty::Adt(a, _)) => Some((*a, f.0)),
                    _ => None,
                },
                _ => None,
            };
            out.push(FieldSlot {
                at: x,
                refs: refs.unwrap_or_else(|| vec![facts.wildcard(q)]),
                field,
            });
        } else {
            held |= fields_at(tys, facts, roots, x, after, seen, out);
            seen.truncate(depth);
        }
    }
    held
}

/// True if a value of type `t` has a place field, in the value or behind a
/// reference.
fn reaches_field(tys: &mut TyTable, roots: &Roots, t: TyId) -> bool {
    let mut todo = Reach::new(t);
    while let Some((at, way, ())) = todo.pop() {
        if let At::Ty(t) = at {
            match tys.try_get(t) {
                Some(&Ty::Ref(x)) => {
                    todo.push(tys, At::Ty(x), &way, ());
                    continue;
                }
                Some(Ty::Adt(a, _)) if roots.fields.keys().any(|(b, _)| b == a) => return true,
                _ => {}
            }
        }
        todo.push_parts(tys, at, &way, |_| ());
    }
    false
}

/// α of `place` of body `body` (`docs/ir.md` 6.3), with no state.
///
/// The result is the fact places that the place can be, with its pointer
/// places and its handle places. The roots go to `roots` and the places to
/// `facts`. `tys` gets the instances of generic
/// field types and the slice types of `Elems`.
///
/// # Errors
///
/// Returns [`AlphaError::NeedsValue`] for a `Deref(Ref)` (the analysis gives
/// the value, [`alpha_with`]), [`AlphaError::Later`] for a capability or a
/// continuation in an environment and for a view of an environment in a
/// nested body (stage F14), and [`AlphaError::BadPlace`] for a place that
/// does not fit its type.
pub fn alpha(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    place: &Place,
) -> Result<Alpha, AlphaError> {
    let local = place.local;
    alpha_with(p, tys, facts, roots, body, place, &mut |_, _, _, _| {
        Err(AlphaError::NeedsValue { local })
    })
}

/// The function that gives the places that the reference at a fact place
/// points into ([`alpha_with`]).
///
/// The last argument is the struct and the field that the place names, if
/// its last step is a field of a struct.
pub type Pointees<'a> = dyn FnMut(
        &mut FnFacts,
        &mut Roots,
        PlaceId,
        Option<(AdtId, u32)>,
    ) -> Result<Vec<PlaceId>, AlphaError>
    + 'a;

/// α of `place` of body `body`, with `pointees` for each `Deref(Ref)`: it
/// gives the places that the reference at a fact place points into.
///
/// # Errors
///
/// The errors of `pointees`, [`AlphaError::Later`] for a capability or a
/// continuation in an environment and for a view of an environment in a
/// nested body (stage F14), and [`AlphaError::BadPlace`] for a place that
/// does not fit its type.
pub fn alpha_with(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    place: &Place,
    pointees: &mut Pointees<'_>,
) -> Result<Alpha, AlphaError> {
    let (mut out, mut at, skip) = if let Some((c, k, mode)) = env_capture(p, body, place) {
        // The closure body of the environment (a nested body names it
        // through an upvar local, stage R0d).
        let cb = p.closures.get(c.index()).map_or(body, |d| d.body);
        // A capture whose source the fact generator cannot type is a
        // place of a nested body of a later stage (an environment view
        // in a handled body or a scope body).
        let t = capture_ty(p, tys, c, k).ok_or(AlphaError::Later(
            "a capture of a place of a handler or a scope body (stage F14)",
        ))?;
        let name = capture_name(p, c, k);
        let out = match mode {
            // A reference or a value in the environment: a place of the
            // environment root. A captured capability is a value of the
            // environment too: a closure that the body makes captures it
            // again (stage R0d). Its handler comes from the captures of the
            // makers (`clause::capture_handler`), not from this place.
            // A captured continuation too (stage R0g; the facts do not
            // model its `resume`, `clause::KONT_CAPTURED`).
            CaptureMode::ByRef | CaptureMode::ByMove | CaptureMode::Cap | CaptureMode::Kont => {
                let env = roots.local(p, tys, facts, body, place.local)?;
                let step = Step {
                    kind: StepKind::Field { id: k },
                    unstable: false,
                };
                Alpha {
                    places: vec![facts.child(env, step, &format!(".{name}"))],
                    ..Alpha::default()
                }
            }
            // The cell of the variable: the place of the maker in the
            // instantiated facts, else the `Capture` root.
            CaptureMode::Kept if roots.is_instantiated(cb) => {
                let decl = p
                    .closures
                    .get(c.index())
                    .ok_or_else(|| AlphaError::BadPlace("no closure".to_string()))?;
                let source = decl
                    .captures
                    .get(k as usize)
                    .map(|x| x.source.clone())
                    .ok_or_else(|| AlphaError::BadPlace("no capture".to_string()))?;
                alpha_with(p, tys, facts, roots, decl.maker, &source, pointees)?
            }
            CaptureMode::Kept => Alpha {
                places: vec![roots.capture(facts, cb, k, &name)],
                ..Alpha::default()
            },
        };
        (out, At::Ty(t), 1)
    } else if let Some((c, k)) = copy_env_capture(p, body, place) {
        // A capture through the environment local of a copy region (plan
        // stage R0k-b2): a cell that the closure value of the region holds.
        // As at a run of a closure that a callee made (`apply::made_sigma`),
        // the capture is the place of the closure value. The copy only reads
        // a whole capture (`instantiate`), so no projection comes after it.
        if place.proj.len() != 1 {
            return Err(AlphaError::Later(
                "a place below a capture of the environment of a copy region (stage R0k-b2)",
            ));
        }
        let t = capture_ty(p, tys, c, k).ok_or(AlphaError::Later(
            "a capture of the environment of a copy region with no type (stage R0k-b2)",
        ))?;
        let root = roots.local(p, tys, facts, body, place.local)?;
        let mut out = Alpha {
            places: vec![root],
            ..Alpha::default()
        };
        // A `Kept` capture whose variable is a variable of the frame of the
        // region (through scope bodies, handled bodies and clauses) is that
        // variable too, as in `apply::made_sigma`: the closure value shares
        // its cell, so a read of the capture is a read of the variable. The
        // value can be each closure of the region (plan stage R0z Z3).
        let mut cs = p.copy_env_closures(body, place.local);
        if cs.is_empty() {
            cs.push(c);
        }
        for ci in cs {
            if let Some((sb, src)) =
                crate::analysis::apply::frame_capture_source(p, ci, k as usize, body)
            {
                let a = alpha_with(p, tys, facts, roots, sb, &src, pointees)?;
                out.places.extend(a.places);
                out.ptrs.extend(a.ptrs);
                out.handles.extend(a.handles);
            }
        }
        out.places.sort();
        out.places.dedup();
        (out, At::Ty(t), 1)
    } else {
        // An upvar local that views the environment of a closure
        // (`docs/ir.md` 5.1.7) names a capture in a handled body or a
        // scope body: groups D and E.
        let (ob, ol) = owner_local(p, body, place.local)?;
        if (ob, ol) != (body, place.local)
            && p.body(ob).and_then(|b| b.local_kind(ol)) == Some(LocalKind::Env)
        {
            return Err(AlphaError::Later(
                "a view of the environment of a closure in a nested body (stage F14)",
            ));
        }
        let root = roots.local(p, tys, facts, body, place.local)?;
        let out = Alpha {
            places: vec![root],
            ..Alpha::default()
        };
        (out, At::Ty(local_ty(p, body, place.local)?), 0)
    };
    let mut last: Option<Step> = None;
    // The struct and the field of the last projection, if it is a field of
    // a struct.
    let mut field: Option<(AdtId, u32)> = None;
    for pr in place.proj.iter().skip(skip) {
        let named = match (at, pr) {
            (At::Ty(t), Proj::Field(f)) => match tys.try_get(t) {
                Some(Ty::Adt(a, _)) => Some((*a, f.0)),
                _ => None,
            },
            _ => None,
        };
        match pr {
            Proj::Deref(DerefKind::Ref) => {
                let At::Ty(t) = at else {
                    return Err(AlphaError::BadPlace(
                        "a dereference of a payload".to_string(),
                    ));
                };
                let inner = match tys.try_get(t) {
                    Some(Ty::Ref(x)) => *x,
                    _ => {
                        return Err(AlphaError::BadPlace(format!(
                            "`{}` is not a reference",
                            tys.show(t)
                        )))
                    }
                };
                let mut to = Vec::new();
                for &r in &out.places {
                    out.ptrs.push(r);
                    to.extend(pointees(facts, roots, r, field)?);
                }
                // A reference in an `rc` object: the value of the handle
                // knows more places (as `transfer::handles_held`).
                for h in &out.handles {
                    let holder = facts.places.get(h.index()).and_then(|i| i.parent);
                    if let Some(r) = holder {
                        to.extend(pointees(facts, roots, r, None)?);
                    }
                }
                to.sort();
                to.dedup();
                out.places = to;
                at = At::Ty(inner);
                last = None;
            }
            Proj::Deref(DerefKind::Rc) => {
                let At::Ty(t) = at else {
                    return Err(AlphaError::BadPlace(
                        "a dereference of a payload".to_string(),
                    ));
                };
                let inner = match tys.try_get(t) {
                    Some(Ty::Adt(_, args)) => args.first().copied(),
                    _ => None,
                };
                let inner = inner.ok_or_else(|| {
                    AlphaError::BadPlace(format!("`{}` is not an `Rc`", tys.show(t)))
                })?;
                let handle = Step {
                    kind: StepKind::Deref,
                    unstable: true,
                };
                let group = roots.group(tys, facts, inner);
                for &h in &out.places {
                    out.ptrs.push(h);
                    let hp = facts.child(h, handle, ".*");
                    roots.handles.insert(hp);
                    roots.handle_groups.insert(hp, group);
                    out.handles.push(hp);
                }
                out.places = vec![group];
                at = At::Ty(inner);
                last = None;
            }
            _ => {
                if matches!(pr, Proj::Deref(_)) {
                    out.ptrs.extend(out.places.iter().copied());
                }
                match next(tys, at, pr, last)? {
                    Next::Step(step, text, after) => {
                        out.places = out
                            .places
                            .iter()
                            .map(|&q| facts.child(q, step, &text))
                            .collect();
                        last = Some(step);
                        at = after;
                    }
                    Next::Same(after) => at = after,
                }
            }
        }
        field = named;
    }
    out.places.sort();
    out.places.dedup();
    out.ptrs.sort();
    out.ptrs.dedup();
    out.handles.sort();
    out.handles.dedup();
    Ok(out)
}

/// The text of a move path `place` of body `body`: the text of the fact place
/// that α gives, with no place made. A step that α cannot give ends the text.
pub fn path_text(p: &Program, tys: &mut TyTable, body: BodyId, place: &Place) -> String {
    let base = owner_local(p, body, place.local)
        .ok()
        .and_then(|(b, l)| {
            p.bodies
                .get(b.index())
                .and_then(|x| x.locals.get(l.index()))
        })
        .map_or_else(|| format!("_{}", place.local.0), |d| local_text(tys, d));
    let (base, (mut at, skip)) = match env_capture(p, body, place) {
        Some((c, k, _)) => {
            let name = capture_name(p, c, k);
            match base_at(p, tys, body, place) {
                Some(x) => (name, x),
                None => return name,
            }
        }
        None => match base_at(p, tys, body, place) {
            Some(x) => (base, x),
            None => return base,
        },
    };
    let mut text = base;
    let mut last = None;
    for pr in place.proj.iter().skip(skip) {
        match next(tys, at, pr, last) {
            Ok(Next::Step(step, s, after)) => {
                text.push_str(&s);
                last = Some(step);
                at = after;
            }
            Ok(Next::Same(after)) => at = after,
            Err(_) => break,
        }
    }
    text
}

/// The type of a move path `place` of body `body` (a place with no
/// `Deref`), or `None` if it does not fit its type.
pub fn path_ty(p: &Program, tys: &mut TyTable, body: BodyId, place: &Place) -> Option<TyId> {
    let (mut at, skip) = base_at(p, tys, body, place)?;
    let mut last = None;
    for pr in place.proj.iter().skip(skip) {
        match next(tys, at, pr, last).ok()? {
            Next::Step(step, _, after) => {
                last = Some(step);
                at = after;
            }
            Next::Same(after) => at = after,
        }
    }
    match at {
        At::Ty(t) => Some(t),
        At::Variant(..) => None,
    }
}

/// The type of `place` of body `body`: a place with any projection, also
/// through a reference, a `Box` or an `Rc`. `None` if it does not fit its
/// type, or if it names a payload with no type of its own.
pub fn place_ty(p: &Program, tys: &mut TyTable, body: BodyId, place: &Place) -> Option<TyId> {
    let (mut at, skip) = base_at(p, tys, body, place)?;
    let mut last = None;
    for pr in place.proj.iter().skip(skip) {
        match (at, pr) {
            (At::Ty(t), Proj::Deref(DerefKind::Ref)) => match tys.try_get(t)? {
                Ty::Ref(x) => {
                    at = At::Ty(*x);
                    last = None;
                }
                _ => return None,
            },
            (At::Ty(t), Proj::Deref(DerefKind::Rc)) => match tys.try_get(t)? {
                Ty::Adt(_, args) => {
                    at = At::Ty(*args.first()?);
                    last = None;
                }
                _ => return None,
            },
            _ => match next(tys, at, pr, last).ok()? {
                Next::Step(step, _, after) => {
                    last = Some(step);
                    at = after;
                }
                Next::Same(after) => at = after,
            },
        }
    }
    match at {
        At::Ty(t) => Some(t),
        At::Variant(..) => None,
    }
}

/// The types that the references in a value of type `t` can point to:
/// through each reference in it, its fields, elements and payloads (not
/// through an `Rc` handle: the object is in another group). `None` if a type
/// parameter is in it.
fn ref_targets(tys: &TyTable, t: TyId) -> Option<HashSet<TyId>> {
    let mut out = HashSet::new();
    let ok = walk_types(tys, t, &mut |x| {
        if let Some(Ty::Ref(y)) = tys.try_get(x) {
            out.insert(*y);
        }
    });
    ok.then_some(out)
}

/// The types of the values inside a value of type `t`: `t`, its fields,
/// elements and payloads, not through a reference or an `Rc` handle. `None`
/// if a type parameter is in it.
fn inside_types(tys: &TyTable, t: TyId) -> Option<HashSet<TyId>> {
    let mut out = HashSet::new();
    let mut ok = true;
    let mut work = vec![t];
    while let Some(x) = work.pop() {
        if !out.insert(x) || out.len() > 256 {
            continue;
        }
        match tys.try_get(x) {
            Some(Ty::Param(_)) => ok = false,
            Some(Ty::Tuple(ts)) => work.extend(ts.iter().copied()),
            Some(Ty::Array(y, _) | Ty::Slice(y)) => work.push(*y),
            Some(Ty::Adt(a, args)) => {
                if matches!(
                    tys.lang(x),
                    Some((weft_ir::ty::Lang::Rc | weft_ir::ty::Lang::Weak, _))
                ) {
                    continue;
                }
                match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Struct(fs)) if args.is_empty() => {
                        work.extend(fs.iter().map(|f| f.ty));
                    }
                    Some(AdtKind::Enum(vs)) if args.is_empty() => {
                        work.extend(vs.iter().flat_map(|v| v.fields.iter().copied()));
                    }
                    Some(AdtKind::Extern { .. }) => work.extend(args.iter().copied()),
                    // A generic struct or enum: its arguments can be inside
                    // (the field types name the parameters).
                    Some(AdtKind::Struct(_) | AdtKind::Enum(_)) => {
                        work.extend(args.iter().copied());
                        ok = false;
                    }
                    None => ok = false,
                }
            }
            _ => {}
        }
    }
    ok.then_some(out)
}

/// Calls `f` with each type reachable from `t` through fields, elements,
/// payloads and references (not through an `Rc` handle). False if a type
/// parameter or a generic struct or enum is on the way.
fn walk_types(tys: &TyTable, t: TyId, f: &mut dyn FnMut(TyId)) -> bool {
    let mut seen = HashSet::new();
    let mut work = vec![t];
    let mut ok = true;
    while let Some(x) = work.pop() {
        if !seen.insert(x) || seen.len() > 256 {
            continue;
        }
        f(x);
        match tys.try_get(x) {
            Some(Ty::Param(_)) => ok = false,
            Some(Ty::Tuple(ts)) => work.extend(ts.iter().copied()),
            Some(Ty::Array(y, _) | Ty::Slice(y) | Ty::Ref(y)) => work.push(*y),
            Some(Ty::Adt(a, args)) => {
                if matches!(
                    tys.lang(x),
                    Some((weft_ir::ty::Lang::Rc | weft_ir::ty::Lang::Weak, _))
                ) {
                    continue;
                }
                match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Struct(fs)) if args.is_empty() => {
                        work.extend(fs.iter().map(|g| g.ty));
                    }
                    Some(AdtKind::Enum(vs)) if args.is_empty() => {
                        work.extend(vs.iter().flat_map(|v| v.fields.iter().copied()));
                    }
                    Some(AdtKind::Extern { .. }) => work.extend(args.iter().copied()),
                    _ => ok = false,
                }
            }
            _ => {}
        }
    }
    ok
}

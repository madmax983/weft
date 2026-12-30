//! The relations with no node (`docs/ir.md` 6.3): they come from the
//! declarations, not from a template.
//!
//! - [`params`]: the places of the interface of a function body (the
//!   `Param` roots of its parameters, and the `in` places), and the value of
//!   each parameter at the entry.
//! - [`signature`]: `has_signature`, `declared_mut`, `declared_effect` and
//!   `shared_root` from the stated signature, as the old lowering
//!   gave them (plan stage R3 removed it).
//! - [`ret_places`]: the stated returned places (`ref_in` of `Return`).
//! - [`tasks`]: `task` and `fork_task`, one task for each spawn site and each
//!   branch of a `fork`.
//! - [`effect_names`]: `std_effect` for each standard effect that the facts
//!   name, and the names that the diagnostics show for the user effects.
//! - [`place_names`]: the texts of places with a private part (ADR 0027).
//!
//! `library()`, `started()` and `no_runtime()` come from the unit and the
//! driver: the fact generator takes them from the declaration of the body
//! (`crate::BodyDecl`, `super::seed`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use weft_facts::{FnFacts, PlaceId, RootKind, Step, StepKind, TaskId, TaskKind};
use weft_ir::{BodyId, LocalId, Program, SpawnId, TermKind, Ty, TyTable};

use super::alpha::{AlphaError, Role, Roots};
use crate::analysis::{AbsVal, State, Tree};
use crate::effects;
use crate::program::{FnSig, SigPlace, SigRoot, SigStep};
use crate::props::ir_props;

/// The places of the interface of a function body.
#[derive(Clone, Debug, Default)]
pub struct Params {
    /// The places of each parameter, by index: what a reference parameter
    /// points into (its `Param` root, or its `in` place), or the root of a
    /// by-value parameter and the `Param` root of its references.
    pub bases: Vec<Vec<PlaceId>>,
    /// The value of each parameter local at the entry.
    pub entry: Vec<(LocalId, Tree)>,
}

/// The span of the facts for an IR span.
const fn span(s: weft_ir::Span) -> weft_facts::Span {
    weft_facts::Span { lo: s.lo, hi: s.hi }
}

/// True if a value of type `t` is a reference.
fn is_ref(tys: &TyTable, t: weft_ir::TyId) -> bool {
    matches!(tys.try_get(t), Some(Ty::Ref(_)))
}

/// The places of the parameters of function body `body` with signature
/// `sig`, and their values at the entry.
///
/// `plain` are the parameters whose callers give no linear function value
/// in a part (`crate::irbuild::Built::plain_params`).
///
/// A reference parameter points into its `Param` root (with the text of the
/// parameter), or into the places of its `in` place. A by-value parameter
/// that can hold references points into a `Param` root of its own. Each
/// value has the linear part of its type and the `@ uniq` mode of its
/// declaration.
///
/// # Errors
///
/// The errors of α for the root of a by-value parameter.
pub fn params(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    sig: &FnSig,
    plain: &[(BodyId, u32)],
) -> Result<Params, AlphaError> {
    let Some(b) = p.bodies.get(body.index()) else {
        return Err(AlphaError::BadPlace(format!("no body b{}", body.0)));
    };
    let mut out = Params::default();
    for (i, &l) in b.params.iter().enumerate() {
        let i32 = u32::try_from(i).unwrap_or(u32::MAX);
        let d = b
            .locals
            .get(l.index())
            .ok_or_else(|| AlphaError::BadPlace(format!("no parameter {i}")))?;
        let name = d.name.clone().unwrap_or_else(|| format!("parameter {i}"));
        let stated_in = sig.params.get(i).is_some_and(|ps| ps.place.is_some());
        let base = if is_ref(tys, d.ty) {
            if stated_in {
                Vec::new()
            } else {
                vec![roots.param(facts, body, i32, &name)]
            }
        } else {
            let r = roots.local(p, tys, facts, body, l)?;
            let fnv = matches!(tys.try_get(d.ty), Some(Ty::Fn(_)));
            if !fnv && ir_props(tys, d.ty).holds_refs {
                vec![r, roots.param(facts, body, i32, &name)]
            } else {
                vec![r]
            }
        };
        out.bases.push(base);
    }
    // The root parameter of an `in` place first: it can come later in the
    // list, and it can have an `in` place itself.
    for i in crate::program::in_place_order(&sig.params).0 {
        if let Some(pl) = sig.params.get(i).and_then(|ps| ps.place.as_ref()) {
            let b = subst(p, tys, facts, roots, pl, &out.bases);
            if let Some(slot) = out.bases.get_mut(i) {
                *slot = b;
            }
        }
    }
    for (i, &l) in b.params.iter().enumerate() {
        let Some(d) = b.locals.get(l.index()) else {
            continue;
        };
        let base = out.bases.get(i).cloned().unwrap_or_default();
        let refs = if is_ref(tys, d.ty) {
            base
        } else {
            base.get(1).copied().into_iter().collect()
        };
        let mut v = AbsVal::of_type(d.props.linear || crate::props::ir_props(tys, d.ty).linear);
        v.refs = refs.into_iter().collect();
        v.uniq = d.props.uniq;
        // A function value of a caller (stage F12): a call of it is code of
        // a caller, and the summary runs it (part `runs`). A value of a type
        // parameter can be one too (V075, plan stage F20).
        let i32 = u32::try_from(i).unwrap_or(u32::MAX);
        if !is_ref(tys, d.ty) && (crate::props::ir_has_fns(tys, d.ty) || tys.mentions_param(d.ty)) {
            v.fns.insert(crate::analysis::FnVal::Param(i32));
        }
        // A parameter whose callers give no linear function value in it
        // (`plain`): each part has the linear flag of its
        // type, and only a part that can hold a function value holds the
        // function value of the caller.
        let tree = if plain.binary_search(&(body, i32)).is_ok() {
            let mut budget = PLAIN_PARTS;
            plain_tree(tys, d.ty, &v, 0, &mut budget)
        } else {
            Tree::leaf(v)
        };
        out.entry.push((l, tree));
    }
    Ok(out)
}

/// The most parts of the value of one parameter ([`plain_tree`]).
const PLAIN_PARTS: usize = 256;

/// The value of a parameter of type `t` whose callers give no linear
/// function value in it ([`params`]): a tuple and a struct have a part for
/// each field, an enum a part for each variant, and each part has the
/// linear flag of its type. `v` is the value of the whole parameter: the
/// references and the `@ uniq` mode go to the top, and its function values
/// to each part that can hold a function value. The top of a value of a
/// linear struct keeps the linear flag of the struct.
///
/// `budget` is the number of parts that the tree can still get. A part of
/// a type with more parts than that is one leaf with the linear flag of
/// its type: a type with many fields at each level gives a tree of a size
/// that grows as a power of the depth.
fn plain_tree(
    tys: &TyTable,
    t: weft_ir::TyId,
    v: &AbsVal,
    depth: usize,
    budget: &mut usize,
) -> Tree {
    use crate::analysis::PathStep;
    let leaf = |t: weft_ir::TyId| {
        let linear = ir_props(tys, t).linear || crate::props::ir_maybe_linear(tys, t);
        let mut x = AbsVal::of_type(linear);
        x.uniq = v.uniq;
        if crate::props::ir_has_fns(tys, t) || tys.mentions_param(t) {
            x.fns.clone_from(&v.fns);
        }
        Tree::leaf(x)
    };
    // The types of the fields of each part of `t`, by its step.
    let parts: Option<Vec<(Option<u32>, Vec<weft_ir::TyId>)>> = match tys.try_get(t) {
        _ if depth > 8 || *budget == 0 => None,
        Some(Ty::Tuple(ts)) => Some(vec![(None, ts.clone())]),
        Some(Ty::Adt(a, args)) => tys.adts().get(a.index()).and_then(|d| {
            let field = |ft: weft_ir::TyId| match tys.try_get(ft) {
                Some(Ty::Param(j)) => args.get(*j as usize).copied(),
                _ if !tys.mentions_param(ft) => Some(ft),
                _ => None,
            };
            match &d.kind {
                weft_ir::ty::AdtKind::Struct(fs) => fs
                    .iter()
                    .map(|f| field(f.ty))
                    .collect::<Option<Vec<_>>>()
                    .map(|x| vec![(None, x)]),
                weft_ir::ty::AdtKind::Enum(vs) => vs
                    .iter()
                    .enumerate()
                    .map(|(k, x)| {
                        let fs = x
                            .fields
                            .iter()
                            .map(|&f| field(f))
                            .collect::<Option<Vec<_>>>()?;
                        Some((Some(u32::try_from(k).unwrap_or(u32::MAX)), fs))
                    })
                    .collect(),
                weft_ir::ty::AdtKind::Extern { .. } => None,
            }
        }),
        _ => None,
    };
    let count: usize = parts
        .iter()
        .flatten()
        .map(|(_, fs)| fs.len().saturating_add(1))
        .sum();
    let Some(parts) = parts.filter(|_| count <= *budget) else {
        // The whole parameter as one value, as for a parameter that is not
        // plain: it keeps its references.
        return if depth == 0 {
            Tree::leaf(v.clone())
        } else {
            leaf(t)
        };
    };
    *budget -= count;
    // A value of a linear struct is linear itself, also if no part of it is
    // linear (`analysis::transfer::aggregate` gives it the same flag).
    let declared = match tys.try_get(t) {
        Some(Ty::Adt(a, _)) => tys.adts().get(a.index()).is_some_and(|d| d.linear),
        _ => false,
    };
    let mut top = AbsVal::of_type(declared);
    top.refs.clone_from(&v.refs);
    top.uniq = v.uniq;
    let mut out = Tree::leaf(top);
    if declared {
        out.mark_own_linear();
    }
    let mut fields = |fs: &[weft_ir::TyId]| {
        let mut node = Tree::leaf(AbsVal {
            uniq: v.uniq,
            ..AbsVal::of_type(false)
        });
        for (j, &ft) in fs.iter().enumerate() {
            let step = PathStep::Field(u32::try_from(j).unwrap_or(u32::MAX));
            node.kids
                .insert(step, plain_tree(tys, ft, v, depth + 1, budget));
        }
        node
    };
    for (variant, fs) in parts {
        match variant {
            None => {
                let node = fields(&fs);
                out.kids = node.kids;
            }
            Some(k) => {
                out.kids.insert(PathStep::Variant(k), fields(&fs));
            }
        }
    }
    out
}

/// The places of the parameters of closure body `body` after the
/// environment, and their values at the entry.
///
/// A reference parameter points
/// into its `Param` root, a by-value parameter that can hold references into
/// a `Param` root of its own, as for a function with no stated place.
///
/// # Errors
///
/// The errors of α for the root of a by-value parameter.
pub fn closure_params(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
) -> Result<Params, AlphaError> {
    arg_params(p, tys, facts, roots, body, 1)
}

/// The parameters of clause body `body` (plan stage F14).
///
/// They are as the parameters of a closure body ([`closure_params`]):
/// `Param` roots of the `Arg` kind, with the index of the argument of the
/// operation. A perform maps them onto the places of its arguments
/// (`super::handlers::project`).
///
/// # Errors
///
/// The errors of α for the root of a by-value parameter.
pub fn clause_params(
    p: &Program,
    tys: &mut TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
) -> Result<Params, AlphaError> {
    arg_params(p, tys, facts, roots, body, 0)
}

/// The parameters of body `body` from index `skip` on, with `Param` roots of
/// the `Arg` kind ([`closure_params`], [`clause_params`]).
fn arg_params(
    p: &Program,
    tys: &TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    skip: usize,
) -> Result<Params, AlphaError> {
    let Some(b) = p.bodies.get(body.index()) else {
        return Err(AlphaError::BadPlace(format!("no body b{}", body.0)));
    };
    roots.closure_params(body);
    let mut out = Params::default();
    for (i, &l) in b.params.iter().enumerate().skip(skip) {
        let i32 = u32::try_from(i).unwrap_or(u32::MAX);
        let d = b
            .locals
            .get(l.index())
            .ok_or_else(|| AlphaError::BadPlace(format!("no parameter {i}")))?;
        let name = d.name.clone().unwrap_or_else(|| format!("parameter {i}"));
        let (base, refs) = if is_ref(tys, d.ty) {
            let r = roots.param(facts, body, i32, &name);
            (vec![r], vec![r])
        } else {
            let r = roots.local(p, tys, facts, body, l)?;
            let fnv = matches!(tys.try_get(d.ty), Some(Ty::Fn(_)));
            let pr = ir_props(tys, d.ty);
            if !fnv && (pr.holds_refs || pr.generic) {
                let q = roots.param(facts, body, i32, &name);
                (vec![r, q], vec![q])
            } else {
                (vec![r], Vec::new())
            }
        };
        out.bases.push(base);
        let mut v = AbsVal::of_type(d.props.linear || crate::props::ir_props(tys, d.ty).linear);
        v.refs = refs.into_iter().collect();
        v.uniq = d.props.uniq;
        if !is_ref(tys, d.ty) && (crate::props::ir_has_fns(tys, d.ty) || tys.mentions_param(d.ty)) {
            v.fns.insert(crate::analysis::FnVal::Param(
                i32.saturating_sub(u32::try_from(skip).unwrap_or(0)),
            ));
        }
        out.entry.push((l, Tree::leaf(v)));
    }
    Ok(out)
}

/// The state at the entry of a body whose parameters have the values
/// `entry`.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a local does not exist.
pub fn entry_state(
    p: &Program,
    body: BodyId,
    entry: &[(LocalId, Tree)],
) -> Result<State, AlphaError> {
    let mut st = State::new();
    for (l, v) in entry {
        let k = crate::analysis::transfer::key(p, body, *l)?;
        st.write(k, &[], v.clone());
    }
    Ok(st)
}

/// The places that the references at or below each place of `ps` point
/// into: the pointees behind a parameter (its `Held` root), or the places of
/// the value of a by-value parameter at the entry.
fn held_refs(
    p: &Program,
    facts: &mut FnFacts,
    roots: &mut Roots,
    bases: &[Vec<PlaceId>],
    ps: &[PlaceId],
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for &q in ps {
        let Some(root) = facts.places.get(q.index()).map(|i| i.root) else {
            continue;
        };
        match roots.role(root) {
            Some(Role::Param(b, i) | Role::Held(b, i)) => {
                let name = crate::analysis::transfer::param_name(p, b, i);
                let h = roots.held(facts, b, i, &name);
                out.push(facts.wildcard(h));
            }
            Some(Role::Local((b, l))) => {
                // The references of a by-value parameter: its `Param` root.
                let i = p
                    .bodies
                    .get(b.index())
                    .and_then(|x| x.params.iter().position(|&pl| pl == l));
                if let Some(base) = i.and_then(|i| bases.get(i)) {
                    out.extend(base.iter().skip(1).copied());
                }
            }
            Some(Role::Capture(b, k)) => out.push(roots.capture_held_of(p, facts, b, k)),
            Some(Role::CaptureHeld(b, k) | Role::CaptureDeep(b, k)) => {
                let h = roots.capture_deep_of(p, facts, b, k);
                out.push(facts.wildcard(h));
            }
            Some(
                Role::Group
                | Role::Frame(_)
                | Role::State(_)
                | Role::Caller
                | Role::Cell(_)
                | Role::Gret(..),
            )
            | None => {}
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The places of the signature place `sp`, with the places `bases` of the
/// parameters.
pub fn subst(
    p: &Program,
    tys: &TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    sp: &SigPlace,
    bases: &[Vec<PlaceId>],
) -> Vec<PlaceId> {
    let start = match &sp.root {
        SigRoot::Param(i) => bases.get(*i).cloned().unwrap_or_default(),
        SigRoot::Group(a) => {
            let a = weft_ir::AdtId(u32::try_from(a.index()).unwrap_or(u32::MAX));
            vec![roots.group_of_adt(tys, facts, a)]
        }
    };
    let mut out = Vec::new();
    for base in start {
        let mut ps = vec![base];
        for st in &sp.steps {
            let mut next = Vec::new();
            for q in ps {
                match st {
                    SigStep::Step(s, text) => next.push(facts.child(q, *s, text)),
                    SigStep::Wild => next.push(facts.wildcard(q)),
                    SigStep::Held => next.extend(held_refs(p, facts, roots, bases, &[q])),
                    SigStep::Seg {
                        label,
                        hi,
                        unstable,
                    } => {
                        let text = if *hi { "[k..]" } else { "[..k]" };
                        let step = Step {
                            kind: StepKind::Seg {
                                split: u32::try_from(*label).unwrap_or(u32::MAX),
                                hi: *hi,
                            },
                            unstable: *unstable,
                        };
                        next.push(facts.child(q, step, text));
                    }
                }
            }
            ps = next;
        }
        out.extend(ps);
    }
    out.sort();
    out.dedup();
    out
}

/// The relations of the stated signature `sig` of a function body.
///
/// They are `shared_root` for each `@ shared` parameter, and, if the source
/// states the effects, `has_signature`, `declared_mut` (the `mut` places in
/// the places of the parameters) and `declared_effect` (the stated effects,
/// closed under implication).
pub fn signature(
    p: &Program,
    tys: &TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    sig: &FnSig,
    bases: &[Vec<PlaceId>],
) {
    for (i, ps) in sig.params.iter().enumerate() {
        if ps.shared {
            facts
                .shared_root
                .extend(bases.get(i).into_iter().flatten().copied());
        }
    }
    if sig.declared {
        facts.has_signature = true;
        for m in &sig.effects.muts {
            let ps = subst(p, tys, facts, roots, m, bases);
            facts.declared_mut.extend(ps);
        }
        facts.declared_effect = effects::close(&sig.effects.named).into_iter().collect();
    }
}

/// The places that the signature `sig` states for the returned references,
/// with the places `bases` of the parameters (a by-value parameter: its
/// root), or `None` if it states none.
pub fn ret_places(
    p: &Program,
    tys: &TyTable,
    facts: &mut FnFacts,
    roots: &mut Roots,
    body: BodyId,
    sig: &FnSig,
    bases: &[Vec<PlaceId>],
) -> Option<Vec<PlaceId>> {
    if sig.ret_places.is_empty() {
        return None;
    }
    let b = p.bodies.get(body.index())?;
    let bases: Vec<Vec<PlaceId>> = bases
        .iter()
        .enumerate()
        .map(|(i, base)| {
            let by_ref = b
                .params
                .get(i)
                .and_then(|l| b.locals.get(l.index()))
                .is_some_and(|d| is_ref(tys, d.ty));
            if by_ref {
                base.clone()
            } else {
                base.iter().take(1).copied().collect()
            }
        })
        .collect();
    let mut out = Vec::new();
    for rp in &sig.ret_places {
        out.extend(subst(p, tys, facts, roots, &rp.place, &bases));
    }
    out.sort();
    out.dedup();
    Some(out)
}

/// The tasks of the bodies `comp` of a component (`task(T)`, `fork_task(T)`).
///
/// There is one task for each spawn site of a `spawn` and for each branch of
/// a `fork`, in the order of the sites (the order of the source). Returns the
/// task of each site.
pub fn tasks(p: &Program, comp: &[BodyId], facts: &mut FnFacts) -> BTreeMap<SpawnId, TaskId> {
    tasks_where(p, comp, facts, |_| true, &[])
}

/// [`tasks`] for the sites that `keep` accepts, and for the sites `more`.
///
/// The summary of a closure body has a task for each task that starts and ends
/// in a run of the closure (stage R0e). `more` has the spawns in other bodies
/// that start a task in a scope of the closure body.
pub fn tasks_where(
    p: &Program,
    comp: &[BodyId],
    facts: &mut FnFacts,
    keep: impl Fn(SpawnId) -> bool,
    more: &[SpawnId],
) -> BTreeMap<SpawnId, TaskId> {
    let mut sites: BTreeSet<SpawnId> = more.iter().copied().collect();
    for &bid in comp {
        let Some(b) = p.bodies.get(bid.index()) else {
            continue;
        };
        for blk in &b.blocks {
            match &blk.term.kind {
                TermKind::Spawn { site, .. } => {
                    sites.insert(*site);
                }
                TermKind::Fork { sites: fs, .. } => sites.extend(fs.iter().copied()),
                _ => {}
            }
        }
    }
    // The order of the source (the start of the task expression), as the old
    // lowering: a spawn inside the task of another spawn has a lower site id
    // (the builder makes the task closure first), but it comes later in the
    // source (stage R0e).
    let mut order: Vec<SpawnId> = sites.into_iter().filter(|&s| keep(s)).collect();
    order.sort_by_key(|s| {
        (
            p.spawns
                .get(s.index())
                .map_or(u32::MAX, |d| d.origin.span.lo),
            *s,
        )
    });
    let mut out = BTreeMap::new();
    for s in order {
        let Some(d) = p.spawns.get(s.index()) else {
            continue;
        };
        let kind = if d.fork {
            TaskKind::Fork
        } else {
            TaskKind::Spawn
        };
        out.insert(s, facts.add_task(kind, span(d.origin.span)));
    }
    out
}

/// The names of the effects that the facts name.
///
/// `std_effect(E)` for each standard effect, and the name that the body in
/// module `module` can write for each user effect (`FnFacts::effect_names`,
/// `FnFacts::hidden_effects`).
///
/// The facts name the effects that escape, the stated effects, the effects
/// that a clause performs, the handled effects and the effects of function
/// arguments (as the old lowering, `name_effects`). The names come from the
/// facts of the IR, not from the facts of the old lowering (plan stage
/// R0i). A user effect that the module cannot write but can see is a
/// hidden effect: a diagnostic shows its identity and tells why.
pub fn effect_names(prog: &crate::Program, module: crate::ModId, facts: &mut FnFacts) {
    let named: BTreeSet<&str> = facts
        .escapes_at
        .iter()
        .map(|(_, e)| e.as_str())
        .chain(facts.declared_effect.iter().map(String::as_str))
        .chain(facts.clause_performs.iter().map(|(_, e)| e.as_str()))
        .chain(facts.handlers.iter().map(|h| h.rec.effect.as_str()))
        .chain(facts.fn_arg_effect.iter().map(|(_, _, e)| e.as_str()))
        .chain(facts.param_effect.iter().map(|(_, _, e)| e.as_str()))
        .chain(facts.fn_flow_effect.iter().map(|(_, _, e)| e.as_str()))
        .chain(facts.flow_effect.iter().map(|(_, _, e)| e.as_str()))
        .collect();
    let std: Vec<String> = named
        .iter()
        .filter(|e| effects::is_std(e))
        .map(|e| (*e).to_string())
        .collect();
    let mut names = Vec::new();
    let mut hidden = Vec::new();
    for id in named.into_iter().filter(|e| !effects::is_std(e)) {
        match effects::written(prog, module, id) {
            Some(w) => names.push((id.to_string(), w)),
            None if effects::seen(prog, module, id) => hidden.push(id.to_string()),
            None => {}
        }
    }
    facts.std_effects = std;
    facts.effect_names = names;
    facts.hidden_effects = hidden;
}

/// The texts of the places with a part that the code cannot name (ADR 0027).
///
/// `FnFacts::shown_places` is for the module of the body, and
/// `FnFacts::row_places` for the row of its signature.
///
/// The type of a root comes from its local, its parameter or its `rc` type. A
/// root of another kind, such as a place of a caller, keeps the display.
pub fn place_names(
    prog: &crate::Program,
    decl: &crate::BodyDecl,
    p: &Program,
    tys: &TyTable,
    roots: &Roots,
    facts: &mut FnFacts,
) {
    use crate::program::public_steps;
    let row = decl
        .func
        .and_then(|f| prog.fns.get(f.index()))
        .filter(|f| f.is_pub)
        .map_or(Some(decl.module), |_| prog.audience(decl.module));
    let mut shown = Vec::new();
    let mut in_row = Vec::new();
    for (i, info) in facts.places.iter().enumerate() {
        // Only a field or a variant can be private.
        if !info
            .steps
            .iter()
            .any(|s| matches!(s.kind, StepKind::Field { .. } | StepKind::Variant { .. }))
        {
            continue;
        }
        let Some(ty) = roots
            .root_ty(p, info.root)
            .map(|t| ast_ty(tys, t))
            .or_else(|| {
                let a = crate::AdtId(roots.group_adt(info.root)?.index());
                let n = prog.adts.get(a.index())?.generics.len();
                Some(crate::types::Ty::Adt(a, vec![crate::types::Ty::Error; n]))
            })
        else {
            continue;
        };
        let id = PlaceId(u32::try_from(i).unwrap_or(u32::MAX));
        let root = &facts.roots[info.root.index()].name;
        let steps: Vec<Step> = info
            .steps
            .iter()
            .take_while(|s| !weft_facts::is_wild_step(s))
            .copied()
            .collect();
        let wild = if steps.len() < info.steps.len() {
            ".."
        } else {
            ""
        };
        if let Some(t) = public_steps(prog, Some(decl.module), &ty, &steps) {
            let mut text = format!("{root}{}", t.text);
            if let Some(h) = &t.hidden {
                let _ = write!(text, ".<{}>", h.replace('`', ""));
            }
            text.push_str(wild);
            if t.hidden.is_some() || t.renamed {
                shown.push((id, text));
            }
        }
        if let Some(t) = public_steps(prog, row, &ty, &steps) {
            if t.hidden.is_some() || t.renamed {
                let wild = if t.hidden.is_none() { wild } else { "" };
                in_row.push((id, format!("{root}{}{wild}", t.text)));
            }
        }
    }
    facts.shown_places = shown;
    facts.row_places = in_row;
}

/// The type `t` of the IR as sema writes it, as far as a place can go into it:
/// references are the type that they point to.
fn ast_ty(tys: &TyTable, t: weft_ir::TyId) -> crate::types::Ty {
    use crate::types::Ty as S;
    match tys.try_get(t) {
        Some(Ty::Ref(x)) => ast_ty(tys, *x),
        Some(Ty::Tuple(ts)) => S::Tuple(ts.iter().map(|t| ast_ty(tys, *t)).collect()),
        Some(Ty::Array(x, n)) => S::Array(Box::new(ast_ty(tys, *x)), *n),
        Some(Ty::Slice(x)) => S::Slice(Box::new(ast_ty(tys, *x))),
        Some(Ty::Adt(a, ts)) => S::Adt(
            crate::AdtId(a.index()),
            ts.iter().map(|t| ast_ty(tys, *t)).collect(),
        ),
        _ => S::Error,
    }
}

/// True if root `r` of `facts` is the value of a local.
pub fn is_local_root(facts: &FnFacts, p: PlaceId) -> bool {
    facts
        .places
        .get(p.index())
        .and_then(|i| facts.roots.get(i.root.index()))
        .is_some_and(|r| r.kind == RootKind::Local)
}

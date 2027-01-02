//! The variables of a component (`docs/ir.md` 6.3).
//!
//! - `S(l)`: the owner variable of each local with storage of each body of
//!   the component (also a temporary, a by-value parameter, `_0`, a
//!   capability, a continuation, a scope capability and a task result). An
//!   upvar local uses the variable of its site local, and the environment of a
//!   closure body has no variable (it is an interface root).
//! - `H(l.q)`: each move path that the body assigns on its own and whose type
//!   can hold a reference, a function value, a capability or a task. Each
//!   value of the part gets a variable of its own (`super::holders`); this
//!   variable is the first.
//! - `U(l.q)`: each place field path that can have no value (an `Uninit` of a
//!   projected place).
//! - `C(x)`: the cell of each local that a closure captures `ByRef`.
//! - `E(c, k)`: each `ByMove` capture `k` of a closure body: the value in the
//!   environment. It binds at the entry of the closure body, and a move of
//!   the capture moves it (stage F11). The environment local has no `S`
//!   variable: its captures are apart.
//! - `D(n)`: the drop pair of each `Drop` statement: the old value of the
//!   place behind a pointer. It binds at the `Drop` and ends at the `Assign`
//!   after it (W0601 for a linear old value).
//! - `W(b, v)`: the variant test of base place `b` for variant `v`, for each
//!   `Discriminant(b)` of the body and each variant `v` that a place of the
//!   body reads through `(b as v)`. It binds at each test, points into the
//!   variant place, and each access through the step uses it (`docs/ir.md`
//!   6.3): a new value of `b` between the test and a late read (a receiver
//!   place, 5.19) makes the read W0301.
//! - `N(t, b, v)`: the variant `v` of base `b` that the target of an
//!   assignment names, for an assignment whose value starts with temporary
//!   `t` (5.6, 5.7). It binds at `Live(t)` and the write of the target uses
//!   it: a value that gives `b` a new value is W0301.
//!
//! The flags come from the properties of the local ([`weft_ir::Props`]; for a
//! local of a function type the builder joins the modes of the closures that
//! the old analysis gives it). `immovable` is off for an `in_place` local
//! (`docs/ir.md` 5.36). `once_var` also holds for a task handle, a task
//! result, a scope capability and a `once` continuation. `uniq` is the `@ uniq`
//! property of the local; the analysis (stage F3) makes it "each value is
//! `@ uniq`".

use std::collections::{HashMap, HashSet};

use weft_facts::{FnFacts, Span, VarFlags, VarId, VarInfo, VarKind};
use weft_ir::ty::{AdtKind, Lang, TyProp};
use weft_ir::{
    BlockId, BodyId, BodyKind, CaptureMode, IterSource, LocalDecl, LocalId, LocalKind, Operand,
    Place, Program, Proj, Rvalue, StmtKind, TempKind, TermKind, Ty, TyId, TyTable,
};

use super::alpha::{local_text, owner_local, path_text, path_ty, place_ty};
use crate::analysis::transfer::rvalue_operands;
use crate::props::ir_props;

/// The key of a variable.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VarKey {
    /// `S(l)`: the owner of the value of local `l` of a body.
    S(BodyId, LocalId),
    /// `H(l.q)`: a part of a local that the body assigns on its own.
    H(BodyId, Place),
    /// `U(l.q)`: a place field path that can have no value.
    U(BodyId, Place),
    /// `C(x)`: the cell of a local that a closure captures by reference.
    C(BodyId, LocalId),
    /// `E(c, k)`: the value of `ByMove` capture `k` in the environment of
    /// closure body `c`.
    E(BodyId, u32),
    /// `D(n)`: the drop pair of the `Drop` statement `at` of a block.
    D(BodyId, BlockId, u32),
    /// `W(b, v)`: the test of variant `v` of the value at base place `b`.
    W(BodyId, Place, u32),
    /// `N(t, b, v)`: variant `v` of base place `b` in the target of an
    /// assignment whose value starts with the temporary `t`.
    N(BodyId, LocalId, Place, u32),
}

impl VarKey {
    /// The body of the variable.
    #[must_use]
    pub const fn body(&self) -> BodyId {
        match self {
            Self::S(b, _)
            | Self::H(b, _)
            | Self::U(b, _)
            | Self::C(b, _)
            | Self::E(b, _)
            | Self::D(b, ..)
            | Self::W(b, ..)
            | Self::N(b, ..) => *b,
        }
    }

    /// The local of the variable, if it has the value or a part of the value
    /// of one local.
    #[must_use]
    pub const fn local(&self) -> Option<(BodyId, LocalId)> {
        match self {
            Self::H(b, q) | Self::U(b, q) | Self::W(b, q, _) => Some((*b, q.local)),
            Self::S(b, l) | Self::C(b, l) | Self::N(b, l, ..) => Some((*b, *l)),
            Self::E(..) | Self::D(..) => None,
        }
    }
}

/// The temporaries of the borrows of the `ByRef` captures of the closure
/// aggregates of the bodies `comp`: each operand `move t` of a `ByRef`
/// capture.
fn capture_refs(p: &Program, comp: &[BodyId]) -> HashSet<(BodyId, LocalId)> {
    let mut out = HashSet::new();
    for &bid in comp {
        let Some(b) = p.bodies.get(bid.index()) else {
            continue;
        };
        for blk in &b.blocks {
            for s in &blk.stmts {
                let StmtKind::Assign(_, Rvalue::Aggregate(weft_ir::AggKind::Closure(c), ops)) =
                    &s.kind
                else {
                    continue;
                };
                let Some(decl) = p.closures.get(c.index()) else {
                    continue;
                };
                for (cap, op) in decl.captures.iter().zip(ops) {
                    if let (CaptureMode::ByRef, Operand::Move(t)) = (cap.mode, op) {
                        if t.proj.is_empty() {
                            out.insert((bid, t.local));
                        }
                    }
                }
            }
        }
    }
    out
}

/// The variant steps of `place`: for each `Variant(v)` step, its base place
/// (the projections before it) and `v`.
pub fn variant_steps(place: &Place) -> Vec<(Place, u32)> {
    place
        .proj
        .iter()
        .enumerate()
        .filter_map(|(j, pr)| match pr {
            Proj::Variant(v) => Some((
                Place {
                    local: place.local,
                    proj: place
                        .proj
                        .get(..j)
                        .map(<[Proj]>::to_vec)
                        .unwrap_or_default(),
                },
                v.0,
            )),
            _ => None,
        })
        .collect()
}

/// The place `base` with the step `Variant(v)` after it.
pub fn variant_place(base: &Place, v: u32) -> Place {
    let mut proj = base.proj.clone();
    proj.push(Proj::Variant(weft_ir::VariantIdx(v)));
    Place {
        local: base.local,
        proj,
    }
}

/// The place of operand `o`, if it has one.
const fn op(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Copy(q) | Operand::Move(q) => Some(q),
        Operand::Const(_) => None,
    }
}

/// The places that the statements and the terminators of a body access
/// (not the places that `Uninit` and `UnwindValue` name: they read no
/// value).
fn accessed(b: &weft_ir::Body) -> Vec<&Place> {
    let mut out: Vec<&Place> = Vec::new();
    for blk in &b.blocks {
        for s in &blk.stmts {
            match &s.kind {
                StmtKind::Assign(dest, rv) => {
                    out.push(dest);
                    out.extend(rvalue_operands(rv).into_iter().filter_map(op));
                    match rv {
                        Rvalue::Ref(q)
                        | Rvalue::Len(q)
                        | Rvalue::Discriminant(q)
                        | Rvalue::ClosureIs(q, _)
                        | Rvalue::Iter(IterSource::Elems(q)) => out.push(q),
                        _ => {}
                    }
                }
                StmtKind::Drop(q) | StmtKind::Consume(q) | StmtKind::Mention(q) => out.push(q),
                StmtKind::Bounds(q, i) => {
                    out.push(q);
                    out.extend(op(i));
                }
                StmtKind::Print(ops) => out.extend(ops.iter().filter_map(op)),
                _ => {}
            }
        }
        let t = &blk.term.kind;
        match t {
            TermKind::Switch { on, .. } => out.extend(op(on)),
            TermKind::Call { callee, args, .. } => {
                if let weft_ir::Callee::Value(c) = callee {
                    out.extend(op(c));
                }
                out.extend(args.iter().filter_map(op));
            }
            TermKind::Perform { args, .. } => out.extend(args.iter().filter_map(op)),
            TermKind::Resume { kont, arg, .. } => {
                out.push(kont);
                out.extend(op(arg));
            }
            TermKind::ScopeWait { scope, .. } => out.push(scope),
            TermKind::Spawn { scope, task, .. } => {
                out.extend(op(scope));
                out.extend(op(task));
            }
            TermKind::Join { task, .. } | TermKind::Detach { task, .. } => out.extend(op(task)),
            TermKind::Fork { branches, .. } => out.extend(branches.iter().filter_map(op)),
            TermKind::Assert { cond, .. } => out.extend(op(cond)),
            TermKind::IterNext { iter, .. } => out.push(iter),
            _ => {}
        }
        out.extend(term_dest(t));
    }
    out
}

/// A variable of a part: its kind, the projections of the part, and the
/// variable.
pub type PartVar = (PartKind, Vec<Proj>, VarId);

/// An `N` variable of a value temporary: the base place, the variant and the
/// variable.
pub type NamedVar = (Place, u32, VarId);

/// The kind of a variable of a part ([`Vars::parts_of`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PartKind {
    /// `H(l.q)`: the references of a part.
    H,
    /// `U(l.q)`: a place field path that can have no value.
    U,
}

/// The variables of one component.
#[derive(Clone, Debug, Default)]
pub struct Vars {
    /// The variable of each key.
    ids: HashMap<VarKey, VarId>,
    /// The keys, in the order of the variables.
    order: Vec<VarKey>,
    /// The `H` and `U` variables of each local, with their projections.
    parts: HashMap<(BodyId, LocalId), Vec<PartVar>>,
    /// The locals whose value a construction builds in place: an `in_place`
    /// local, a temporary that gets an aggregate (`into` writes it into its
    /// destination, `docs/ir.md` 5.36), and a temporary that gets the result
    /// of a call (5.17).
    in_place: HashSet<(BodyId, LocalId)>,
    /// The `W` variables of each tested base place: the variant and the
    /// variable.
    tested: HashMap<(BodyId, Place), Vec<(u32, VarId)>>,
    /// The `N` variables of each value temporary: the base, the variant and
    /// the variable.
    named: HashMap<(BodyId, LocalId), Vec<NamedVar>>,
    /// The temporaries of the borrows of `ByRef` captures
    /// ([`Vars::is_capture_ref`]).
    capture_refs: HashSet<(BodyId, LocalId)>,
    /// The owner locals whose `S` variable has versions (`docs/ir.md` 9.6,
    /// track P stage P1): each value of the local gets a variable of its
    /// own (`super::holders`).
    versioned: Vec<(BodyId, LocalId)>,
    /// The locals of [`Vars::versioned`] that are lists (`Vec`): a store
    /// into one is a weak definition that can have a version of its own
    /// (`super::holders`).
    lists: HashSet<(BodyId, LocalId)>,
}

/// The flag `linear` of a value of type `t`, and the type parameters that make it linear in
/// a generic body (`crate::props::GenericBody`).
///
/// `strict` is the flag outside a generic body: such a value has no type parameter here.
pub fn generic_linear(tys: &TyTable, t: TyId, strict: bool) -> (bool, Vec<u32>) {
    if strict || !crate::props::params_linear() {
        return (strict, Vec::new());
    }
    let ps: Vec<u32> = crate::props::ir_linear_params(tys, t).into_iter().collect();
    (!ps.is_empty(), ps)
}

/// The type parameters of the parts of a value of type `t` that is linear by
/// its type (`Generic::parts`).
///
/// Empty outside a generic body, and if `t` is not linear by its type (then
/// [`generic_linear`] gives them).
pub fn generic_parts(tys: &TyTable, t: TyId) -> Vec<u32> {
    if !crate::props::params_linear() || !crate::props::ir_strict_linear(tys, t) {
        return Vec::new();
    }
    crate::props::ir_part_linear_params(tys, t)
        .into_iter()
        .collect()
}

/// The type parameters that give a linear value of type `t` its `on abort`
/// in a generic body (`Generic::on_abort`): empty outside a generic body.
pub fn generic_abort(tys: &TyTable, t: TyId) -> Vec<u32> {
    if !crate::props::params_linear() {
        return Vec::new();
    }
    crate::props::ir_on_abort_params(tys, t)
        .into_iter()
        .collect()
}

/// The type parameters that make a value of type `t` nonportable in a
/// generic body (`Generic::nonportable`): empty outside a generic body, and
/// for a value that is nonportable with no type parameter.
pub fn generic_nonportable(tys: &TyTable, t: TyId) -> Vec<u32> {
    if !crate::props::params_linear() {
        return Vec::new();
    }
    crate::props::ir_nonportable_params(tys, t)
        .into_iter()
        .collect()
}

/// The type parameters that make a value of type `t` `!Move` in a generic
/// body (`Generic::immovable`): empty outside a generic body, and for a value
/// that is `!Move` with no type parameter.
pub fn generic_immovable(tys: &TyTable, t: TyId) -> Vec<u32> {
    if !crate::props::params_linear() {
        return Vec::new();
    }
    crate::props::ir_immovable_params(tys, t)
        .into_iter()
        .collect()
}

/// The span of the facts for an IR span.
const fn span(s: weft_ir::Span) -> Span {
    Span { lo: s.lo, hi: s.hi }
}

/// True if a value of type `t` is a task handle.
fn is_task(tys: &TyTable, t: TyId) -> bool {
    matches!(tys.lang(t), Some((Lang::Task, _)))
}

/// True if a spawn of body `b` gives its handle to local `l`.
fn spawn_dest(p: &Program, b: &weft_ir::Body, l: LocalId) -> bool {
    b.blocks.iter().any(|blk| match &blk.term.kind {
        TermKind::Spawn { dest: Some(d), .. } => d.local == l && d.proj.is_empty(),
        // A call of a closure of the body whose value is the handle of a
        // spawn on a scope of its maker (plan stage F19): the scope keeps
        // that task too.
        TermKind::Call {
            callee: weft_ir::Callee::Value(Operand::Copy(f) | Operand::Move(f)),
            dest,
            ..
        } if dest.local == l && dest.proj.is_empty() => closures_of(b, f.local)
            .into_iter()
            .filter_map(|c| p.closures.get(c.index()).and_then(|d| p.body(d.body)))
            .any(|cb| spawn_dest(p, cb, cb.ret)),
        // A scope whose value is such a handle.
        TermKind::Scope { scope, dest, .. } if dest.local == l && dest.proj.is_empty() => p
            .scopes
            .get(scope.index())
            .and_then(|d| p.body(d.body))
            .is_some_and(|sb| spawn_dest(p, sb, sb.ret)),
        _ => false,
    })
}

/// The closures that body `b` makes into local `l` (or into a temporary
/// that copies into it).
fn closures_of(b: &weft_ir::Body, l: LocalId) -> Vec<weft_ir::ClosureId> {
    let mut srcs = vec![l];
    let mut out = Vec::new();
    for _ in 0..4 {
        for s in b.blocks.iter().flat_map(|blk| &blk.stmts) {
            let StmtKind::Assign(q, rv) = &s.kind else {
                continue;
            };
            if !q.proj.is_empty() || !srcs.contains(&q.local) {
                continue;
            }
            match rv {
                Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _) => out.push(*c),
                Rvalue::Use(Operand::Copy(x) | Operand::Move(x))
                    if x.proj.is_empty() && !srcs.contains(&x.local) =>
                {
                    srcs.push(x.local);
                }
                _ => {}
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The name of the variable of `_0` of a body of kind `kind`: the
/// diagnostics name the frame by it (`docs/ir.md` 6.9). `None` for another
/// local.
fn result_text(kind: &BodyKind, d: &LocalDecl) -> Option<String> {
    if d.kind != LocalKind::Return {
        return None;
    }
    let text = match kind {
        BodyKind::Fn(_) | BodyKind::Test(_) => "the result",
        BodyKind::Closure(_) => "the closure result",
        BodyKind::Handled(_) => "handled body value",
        BodyKind::Scope(_) => "scope body value",
        BodyKind::Clause(..) => "clause value",
    };
    Some(text.to_string())
}

/// The kind of the variable of a local.
fn var_kind(tys: &TyTable, d: &LocalDecl) -> VarKind {
    match d.kind {
        LocalKind::Return => VarKind::Result,
        LocalKind::Param(_) => VarKind::Param,
        LocalKind::Temp(TempKind::Value) => VarKind::BlockValue,
        LocalKind::Temp(_) => VarKind::Temp,
        LocalKind::Iterator => VarKind::Iterator,
        LocalKind::Kont(_) => VarKind::Continuation,
        LocalKind::TaskResult(_) => VarKind::Task,
        _ if is_task(tys, d.ty) => VarKind::Task,
        _ => VarKind::Local,
    }
}

/// True if a value of type `t` can hold a reference, a function value, a
/// capability or a task (through fields too).
fn holds_values(tys: &TyTable, t: TyId, depth: usize) -> bool {
    let Some(ty) = tys.try_get(t) else {
        return false;
    };
    if depth > 32 {
        return true;
    }
    let deep = |x: TyId| holds_values(tys, x, depth + 1);
    match ty {
        // A type parameter can be any of them.
        Ty::Ref(_)
        | Ty::Slice(_)
        | Ty::Fn(_)
        | Ty::Cap(_)
        | Ty::Cont(..)
        | Ty::Scope
        | Ty::Param(_) => true,
        Ty::Adt(a, args) => tys.adts().get(a.index()).is_some_and(|d| {
            if matches!(d.lang, Some(Lang::Task | Lang::Scope)) {
                return true;
            }
            let carried = [TyProp::Refs, TyProp::Fns].iter().any(|p| {
                let row = d.row(*p);
                row.always
                    || row
                        .params
                        .iter()
                        .any(|&j| args.get(j as usize).is_some_and(|&x| deep(x)))
            });
            // A task in a field: the property rows do not say it.
            let task_field = match &d.kind {
                AdtKind::Struct(fs) => fs.iter().any(|f| is_task(tys, f.ty)),
                AdtKind::Enum(vs) => vs.iter().flat_map(|v| &v.fields).any(|&x| is_task(tys, x)),
                AdtKind::Extern { .. } => false,
            };
            carried || task_field || args.iter().any(|&x| deep(x))
        }),
        Ty::Tuple(ts) => ts.iter().any(|&x| deep(x)),
        Ty::Array(x, _) | Ty::Iter(x) => deep(*x),
        Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_) => false,
    }
}

/// True if `place` is a move path below its local: a projection with no
/// `Deref`, no index and no split (a part that the local owns).
fn is_part(place: &Place) -> bool {
    !place.proj.is_empty()
        && place
            .proj
            .iter()
            .all(|p| matches!(p, Proj::Field(_) | Proj::Variant(_)))
}

/// The locals of the bodies `comp` whose value a construction builds in
/// place: each `in_place` local, each temporary that gets an aggregate, and
/// each temporary that gets the result of a call.
fn built_in_place(p: &Program, comp: &[BodyId]) -> HashSet<(BodyId, LocalId)> {
    let mut out = HashSet::new();
    for &bid in comp {
        let Some(b) = p.bodies.get(bid.index()) else {
            continue;
        };
        for (i, d) in b.locals.iter().enumerate() {
            if d.in_place {
                out.insert((bid, LocalId(u32::try_from(i).unwrap_or(u32::MAX))));
            }
        }
        let temp = |dest: &Place| {
            dest.proj.is_empty()
                && b.locals
                    .get(dest.local.index())
                    .is_some_and(|d| matches!(d.kind, LocalKind::Temp(_)))
        };
        for blk in &b.blocks {
            for s in &blk.stmts {
                if let StmtKind::Assign(dest, weft_ir::Rvalue::Aggregate(..)) = &s.kind {
                    if temp(dest) {
                        out.insert((bid, dest.local));
                    }
                }
            }
            // A call writes its result into its destination, with the place
            // fields that have no value (`docs/ir.md` 5.17).
            if let TermKind::Call { dest, .. } = &blk.term.kind {
                if temp(dest) {
                    out.insert((bid, dest.local));
                }
            }
        }
    }
    out
}

/// The locals of the bodies `comp` that a call takes as a whole: `move l`
/// as an argument. The callee can move the value (`Vec.push` moves it when
/// its buffer grows), unless the builder builds it in place (`in_place`).
fn call_args(p: &Program, comp: &[BodyId]) -> HashSet<(BodyId, LocalId)> {
    let mut out = HashSet::new();
    for &bid in comp {
        let Some(b) = p.bodies.get(bid.index()) else {
            continue;
        };
        for blk in &b.blocks {
            if let TermKind::Call { args, .. } = &blk.term.kind {
                for a in args {
                    if let weft_ir::Operand::Move(q) = a {
                        if q.proj.is_empty() {
                            out.insert((bid, q.local));
                        }
                    }
                }
            }
        }
    }
    out
}

/// The place that a terminator writes, if it writes one.
const fn term_dest(t: &TermKind) -> Option<&Place> {
    match t {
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
    }
}

impl Vars {
    /// Makes the variables of the bodies `comp` of a component in `facts`, in
    /// this order: `S` of each local of each body, then `H`, `U` and `C`.
    pub fn build(p: &Program, tys: &mut TyTable, facts: &mut FnFacts, comp: &[BodyId]) -> Self {
        let mut v = Self {
            in_place: built_in_place(p, comp),
            ..Self::default()
        };
        let to_callee = call_args(p, comp);
        for &bid in comp {
            let Some(b) = p.bodies.get(bid.index()) else {
                continue;
            };
            for (li, d) in b.locals.iter().enumerate() {
                if matches!(
                    d.kind,
                    LocalKind::Upvar(_) | LocalKind::Env | LocalKind::CopyEnv(_)
                ) {
                    continue;
                }
                let l = LocalId(u32::try_from(li).unwrap_or(u32::MAX));
                let task = is_task(tys, d.ty);
                // The scope capability and the `TaskResult` local of a spawn
                // statement are not once values (plan stage F19): the IR
                // engine runs each copy of a scope body that a `multi`
                // resume copies, with its children, as the old lowering
                // (I3-8 stays open; `docs/ir.md` 5.29).
                let once = d.kind != LocalKind::ScopeCap
                    && (d.props.once || task || matches!(d.kind, LocalKind::Kont(false)));
                // The handle of a spawn in a discarded temporary (the tail
                // of a block statement): the scope keeps the task, as for a
                // spawn statement, and the end of the temporary drops only
                // the result (plan stage F18, as the old lowering). A bound
                // handle that moves there is dropped (W0601).
                let spawned = task && spawn_dest(p, b, l);
                let found = match (spawned, d.kind) {
                    (true, LocalKind::Temp(TempKind::Discarded)) => {
                        // A result that is a handle again (a task whose value
                        // is the handle of a spawn on the scope) drops only
                        // its own result (plan stage F19).
                        let mut ret = d.ty;
                        while let Some((Lang::Task, args)) = tys.lang(ret) {
                            match args.first() {
                                Some(&t) => ret = t,
                                None => break,
                            }
                        }
                        let pr = ir_props(tys, ret);
                        let strict = crate::props::ir_strict_linear(tys, ret);
                        (generic_linear(tys, ret, strict), pr.on_abort, ret)
                    }
                    _ => (
                        generic_linear(tys, d.ty, d.props.linear),
                        d.props.on_abort,
                        d.ty,
                    ),
                };
                let (linear, on_abort, own) = found;
                let parts = if linear.0 {
                    generic_parts(tys, own)
                } else {
                    Vec::new()
                };
                let (linear, generic) = linear;
                // An operand temporary that a call takes is an argument, as
                // the old lowering names it.
                let argument = d.name.is_none()
                    && d.kind == LocalKind::Temp(TempKind::Operand)
                    && to_callee.contains(&(bid, l));
                let name = match result_text(&b.kind, d) {
                    Some(t) => t,
                    None if argument => "argument".to_string(),
                    None => local_text(tys, d),
                };
                // A value built in place does not move, unless a call that
                // does not build it in place takes it (W0604).
                let moves = !d.in_place
                    && (!v.in_place.contains(&(bid, l)) || to_callee.contains(&(bid, l)));
                let info = VarInfo {
                    name,
                    kind: var_kind(tys, d),
                    span: span(d.origin.span),
                    ty: tys.show(d.ty),
                    flags: VarFlags {
                        linear,
                        has_on_abort: linear && on_abort,
                        once,
                        immovable: d.props.immovable && moves,
                        nonportable: d.props.nonportable,
                        uniq: d.props.uniq,
                    },
                    callable: d.props.callable,
                    generic: weft_facts::Generic {
                        on_abort: if linear && on_abort && generic.is_empty() {
                            generic_abort(tys, d.ty)
                        } else {
                            Vec::new()
                        },
                        nonportable: generic_nonportable(tys, d.ty),
                        // The result of a body: only the facts of a linear
                        // value give it a move.
                        immovable: if moves && d.kind != LocalKind::Return {
                            generic_immovable(tys, d.ty)
                        } else {
                            Vec::new()
                        },
                        linear: generic,
                        parts,
                    },
                };
                let plain_ref = matches!(tys.try_get(d.ty), Some(Ty::Ref(_)));
                // A list gets versions too: a store into it is a weak
                // definition with a version of its own (`Holders::split_weak`).
                // Only a list whose elements can hold a reference or a
                // function value: the versions of other lists change no
                // verdict, and they make the facts of many lists slow.
                let list = matches!(tys.lang(d.ty), Some((Lang::Vec, [e]))
                    if ir_props(tys, *e).holds_refs || crate::props::ir_has_fns(tys, *e));
                if (plain_ref || list)
                    && d.kind == LocalKind::User
                    && !linear
                    && !once
                    && !d.props.uniq
                    && !d.props.immovable
                {
                    v.versioned.push((bid, l));
                    if list {
                        v.lists.insert((bid, l));
                    }
                }
                v.add(facts, VarKey::S(bid, l), info);
            }
        }
        for &bid in comp {
            v.parts(p, tys, facts, bid);
        }
        v.relocated(p, tys, facts, comp);
        v.cells(p, tys, facts, comp);
        // Versions only for a local that no other body of the program
        // names (through an upvar local) and that no closure captures: the
        // edges of the facts then show each value of it.
        let mut shared: HashSet<(BodyId, LocalId)> = HashSet::new();
        for (bi, b) in p.bodies.iter().enumerate() {
            let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
            for (i, d) in b.locals.iter().enumerate() {
                if matches!(d.kind, LocalKind::Upvar(_)) {
                    let l = LocalId(u32::try_from(i).unwrap_or(u32::MAX));
                    if let Ok(k) = owner_local(p, bid, l) {
                        shared.insert(k);
                    }
                }
            }
        }
        // A local that a closure captures, in any mode: the closure body
        // reads and writes it through the environment.
        for c in &p.closures {
            for cap in &c.captures {
                if let Ok(k) = owner_local(p, c.maker, cap.source.local) {
                    shared.insert(k);
                }
            }
        }
        let ids = &v.ids;
        v.versioned
            .retain(|&(b, l)| !shared.contains(&(b, l)) && !ids.contains_key(&VarKey::C(b, l)));
        v.env_values(p, tys, facts, comp);
        v.capture_refs = capture_refs(p, comp);
        for &bid in comp {
            v.drop_pairs(p, tys, facts, bid);
        }
        for &bid in comp {
            v.variant_tests(p, tys, facts, bid);
        }
        v
    }

    /// Adds the `W` and `N` variables of body `bid`.
    fn variant_tests(&mut self, p: &Program, tys: &mut TyTable, facts: &mut FnFacts, bid: BodyId) {
        let Some(b) = p.bodies.get(bid.index()) else {
            return;
        };
        // The first test of each base place.
        let mut tests: HashMap<&Place, weft_ir::Span> = HashMap::new();
        for blk in &b.blocks {
            for s in &blk.stmts {
                if let StmtKind::Assign(_, Rvalue::Discriminant(q)) = &s.kind {
                    tests.entry(q).or_insert(s.origin.span);
                }
            }
        }
        let mut new: Vec<(VarKey, VarInfo)> = Vec::new();
        // The keys of `new` (stage C1.4: a search of `new` for each key was
        // quadratic in a `match` with many arms).
        let mut seen: HashSet<VarKey> = HashSet::new();
        for q in accessed(b) {
            for (base, v) in variant_steps(q) {
                let Some(&sp) = tests.get(&base) else {
                    continue;
                };
                let key = VarKey::W(bid, base.clone(), v);
                if self.ids.contains_key(&key) || !seen.insert(key.clone()) {
                    continue;
                }
                let ty = place_ty(p, tys, bid, &base).map_or_else(String::new, |t| tys.show(t));
                let mut info = Self::plain(
                    format!("variant test of `{}`", path_text(p, tys, bid, &base)),
                    span(sp),
                    ty,
                );
                info.kind = VarKind::Temp;
                new.push((key, info));
            }
        }
        // The target of an assignment: `p = move t`, and `t2 := Op(copy p,
        // move t)` of a compound assignment.
        let temp = |l: &LocalId| {
            b.locals
                .get(l.index())
                .is_some_and(|d| matches!(d.kind, LocalKind::Temp(_)))
        };
        for blk in &b.blocks {
            for s in &blk.stmts {
                let (StmtKind::Assign(target, Rvalue::Use(Operand::Move(t)))
                | StmtKind::Assign(
                    _,
                    Rvalue::Binary(_, _, Operand::Copy(target), Operand::Move(t)),
                )) = &s.kind
                else {
                    continue;
                };
                if !t.proj.is_empty() || !temp(&t.local) {
                    continue;
                }
                for (base, v) in variant_steps(target) {
                    let key = VarKey::N(bid, t.local, base.clone(), v);
                    if self.ids.contains_key(&key) || !seen.insert(key.clone()) {
                        continue;
                    }
                    let named = variant_place(&base, v);
                    let ty = place_ty(p, tys, bid, &base).map_or_else(String::new, |t| tys.show(t));
                    let mut info = Self::plain(
                        format!("assigned place `{}`", path_text(p, tys, bid, &named)),
                        span(s.origin.span),
                        ty,
                    );
                    info.kind = VarKind::Temp;
                    new.push((key, info));
                }
            }
        }
        for (key, info) in new {
            self.add(facts, key, info);
        }
    }

    /// The `W` variable of each variant step of `place` of body `body`
    /// that has one.
    pub fn tests_of(&self, body: BodyId, place: &Place) -> Vec<VarId> {
        variant_steps(place)
            .into_iter()
            .filter_map(|(base, v)| self.get(&VarKey::W(body, base, v)))
            .collect()
    }

    /// The `N` variables of body `body` for the assignment whose value
    /// starts with temporary `t`: the base, the variant and the variable.
    pub fn named_by(&self, body: BodyId, t: LocalId) -> &[NamedVar] {
        self.named.get(&(body, t)).map_or(&[], Vec::as_slice)
    }

    /// The `W` variables of body `body` that the test of base place `base`
    /// binds: the variant and the variable.
    pub fn tested_at(&self, body: BodyId, base: &Place) -> &[(u32, VarId)] {
        self.tested
            .get(&(body, base.clone()))
            .map_or(&[], Vec::as_slice)
    }

    /// The `N` variable of each variant step of `target` for the assignment
    /// whose value starts with temporary `t`.
    pub fn named_of(&self, body: BodyId, t: LocalId, target: &Place) -> Vec<VarId> {
        variant_steps(target)
            .into_iter()
            .filter_map(|(base, v)| self.get(&VarKey::N(body, t, base, v)))
            .collect()
    }

    /// True if a construction builds the value of local `l` of body `body`
    /// in place: a move of the whole local into its destination does not
    /// move the value, and the place fields of the value go with it.
    pub fn built_in_place(&self, body: BodyId, l: LocalId) -> bool {
        self.in_place.contains(&(body, l))
    }

    /// Adds the `U` variables of the place fields that a move of a value
    /// built in place gives its destination: `d = Wrap { move t, .. }` with
    /// `U(t.1)` gives `U(d.0.1)`. A chain of such moves gives a variable at
    /// each step.
    fn relocated(&mut self, p: &Program, tys: &mut TyTable, facts: &mut FnFacts, comp: &[BodyId]) {
        // Each round adds the variables of one more step of a chain.
        for _ in 0..=comp.len().saturating_add(16) {
            let mut new: Vec<(VarKey, VarInfo)> = Vec::new();
            for &bid in comp {
                let Some(b) = p.bodies.get(bid.index()) else {
                    continue;
                };
                for blk in &b.blocks {
                    for s in &blk.stmts {
                        let StmtKind::Assign(dest, rv) = &s.kind else {
                            continue;
                        };
                        if !is_part(dest) && !dest.proj.is_empty() {
                            continue;
                        }
                        let Ok((db, dl)) = owner_local(p, bid, dest.local) else {
                            continue;
                        };
                        for (steps, t) in crate::analysis::transfer::moved_wholes(rv) {
                            let Ok((tb, tl)) = owner_local(p, bid, t) else {
                                continue;
                            };
                            if !self.in_place.contains(&(tb, tl)) {
                                continue;
                            }
                            for (kind, r, _) in self.parts_of(tb, tl) {
                                if *kind != PartKind::U {
                                    continue;
                                }
                                let mut proj = dest.proj.clone();
                                proj.extend(steps.iter().map(|s| match s {
                                    crate::analysis::PathStep::Field(i) => {
                                        Proj::Field(weft_ir::FieldIdx(*i))
                                    }
                                    crate::analysis::PathStep::Variant(v) => {
                                        Proj::Variant(weft_ir::VariantIdx(*v))
                                    }
                                }));
                                proj.extend(r.iter().cloned());
                                let place = Place { local: dl, proj };
                                let key = VarKey::U(db, place.clone());
                                if self.ids.contains_key(&key) {
                                    continue;
                                }
                                let ty = path_ty(p, tys, db, &place)
                                    .map_or_else(String::new, |t| tys.show(t));
                                let info = Self::plain(
                                    path_text(p, tys, db, &place),
                                    span(s.origin.span),
                                    ty,
                                );
                                new.push((key, info));
                            }
                        }
                    }
                }
            }
            if new.is_empty() {
                return;
            }
            for (k, info) in new {
                self.add(facts, k, info);
            }
        }
    }

    /// Adds the drop pair variable of each `Drop` statement of body `bid`,
    /// and of each `detach` (the result of the task). It has the flags of
    /// the type of the place: the old value can be linear.
    fn drop_pairs(&mut self, p: &Program, tys: &mut TyTable, facts: &mut FnFacts, bid: BodyId) {
        let Some(b) = p.bodies.get(bid.index()) else {
            return;
        };
        for (bi, blk) in b.blocks.iter().enumerate() {
            for (si, s) in blk.stmts.iter().enumerate() {
                let StmtKind::Drop(place) = &s.kind else {
                    continue;
                };
                let block = BlockId(u32::try_from(bi).unwrap_or(u32::MAX));
                let at = u32::try_from(si).unwrap_or(u32::MAX);
                let ty = place_ty(p, tys, bid, place);
                let props = ty.map(|t| ir_props(tys, t)).unwrap_or_default();
                let mut info = Self::plain(
                    format!("the old value of `{}`", path_text(p, tys, bid, place)),
                    span(s.origin.span),
                    ty.map_or_else(String::new, |t| tys.show(t)),
                );
                info.kind = VarKind::Temp;
                let (linear, generic) = ty.map_or((false, Vec::new()), |t| {
                    generic_linear(tys, t, crate::props::ir_strict_linear(tys, t))
                });
                info.flags.linear = linear;
                info.flags.has_on_abort = linear && props.on_abort;
                info.flags.once = linear && generic.is_empty();
                info.generic.linear = generic;
                info.generic.parts = ty.map_or_else(Vec::new, |t| generic_parts(tys, t));
                self.add(facts, VarKey::D(bid, block, at), info);
            }
            // `detach` drops the result of the task (ADR 0007, plan stage
            // F18): a drop pair at the terminator.
            if let TermKind::Detach {
                task: Operand::Copy(q) | Operand::Move(q),
                ..
            } = &blk.term.kind
            {
                let block = BlockId(u32::try_from(bi).unwrap_or(u32::MAX));
                let ret = place_ty(p, tys, bid, q).and_then(|t| match tys.try_get(t) {
                    Some(Ty::Adt(_, args)) => args.first().copied(),
                    _ => None,
                });
                let props = ret.map(|t| ir_props(tys, t)).unwrap_or_default();
                let mut info = Self::plain(
                    "detach".to_string(),
                    span(blk.term.origin.span),
                    ret.map_or_else(String::new, |t| tys.show(t)),
                );
                info.kind = VarKind::Dropped;
                let (linear, generic) = ret.map_or((false, Vec::new()), |t| {
                    generic_linear(tys, t, crate::props::ir_strict_linear(tys, t))
                });
                info.flags.linear = linear;
                info.flags.has_on_abort = linear && props.on_abort;
                info.flags.once = linear && generic.is_empty();
                info.generic.linear = generic;
                info.generic.parts = ret.map_or_else(Vec::new, |t| generic_parts(tys, t));
                self.add(facts, VarKey::D(bid, block, super::nodes::TERM), info);
            }
            // A spawn statement that does not name its scope has no
            // `TaskResult` local: the scope keeps the result, and it goes
            // away at the end of the scope (stage R0e). A drop pair at the
            // terminator, as for `detach`.
            if let TermKind::Spawn {
                site,
                task,
                dest: None,
                ..
            } = &blk.term.kind
            {
                let unnamed = p
                    .spawns
                    .get(site.index())
                    .is_some_and(|d| !d.fork && d.scope.is_none());
                let ret = match task {
                    Operand::Copy(q) | Operand::Move(q) => {
                        place_ty(p, tys, bid, q).and_then(|t| match tys.try_get(t) {
                            Some(Ty::Fn(f)) => Some(f.ret),
                            _ => None,
                        })
                    }
                    Operand::Const(weft_ir::Const::Fn(f, _)) => p.fns.get(f.index()).map(|d| d.ret),
                    Operand::Const(_) => None,
                };
                if let (true, Some(t)) = (unnamed, ret) {
                    let block = BlockId(u32::try_from(bi).unwrap_or(u32::MAX));
                    let mut info =
                        Self::plain("spawn".to_string(), span(blk.term.origin.span), tys.show(t));
                    info.kind = VarKind::Dropped;
                    let (linear, generic) =
                        generic_linear(tys, t, crate::props::ir_strict_linear(tys, t));
                    info.flags.linear = linear;
                    // The pair ends at the node after the spawn: an abort or
                    // a `multi` node later is no error of the pair.
                    info.flags.has_on_abort = linear;
                    info.generic.linear = generic;
                    info.generic.parts = generic_parts(tys, t);
                    self.add(facts, VarKey::D(bid, block, super::nodes::TERM), info);
                }
            }
        }
    }

    /// The `H` and `U` variables of local `l` of body `body` (the owner
    /// local, not an upvar), with the projections of their parts.
    pub fn parts_of(&self, body: BodyId, l: LocalId) -> &[PartVar] {
        self.parts.get(&(body, l)).map_or(&[], Vec::as_slice)
    }

    /// The `H` variable of each part of the component: the key of its
    /// owner local, its move path and its variable.
    pub fn holder_parts(
        &self,
    ) -> Vec<(crate::analysis::Key, Vec<crate::analysis::PathStep>, VarId)> {
        let mut out = Vec::new();
        for key in &self.order {
            let VarKey::H(b, pl) = key else {
                continue;
            };
            let Some(v) = self.ids.get(key) else {
                continue;
            };
            let steps: Option<Vec<crate::analysis::PathStep>> = pl
                .proj
                .iter()
                .map(|pr| match pr {
                    Proj::Field(f) => Some(crate::analysis::PathStep::Field(f.0)),
                    Proj::Variant(x) => Some(crate::analysis::PathStep::Variant(x.0)),
                    _ => None,
                })
                .collect();
            if let Some(steps) = steps {
                out.push(((*b, pl.local), steps, *v));
            }
        }
        for &(b, l) in &self.versioned {
            if let Some(v) = self.ids.get(&VarKey::S(b, l)) {
                out.push(((b, l), Vec::new(), *v));
            }
        }
        out
    }

    /// The variables of the whole locals of [`Vars::holder_parts`] that are
    /// lists.
    pub fn list_vars(&self) -> Vec<VarId> {
        self.versioned
            .iter()
            .filter(|k| self.lists.contains(k))
            .filter_map(|&(b, l)| self.ids.get(&VarKey::S(b, l)).copied())
            .collect()
    }

    /// Adds the variable `info` with the key `key`, if the key has none.
    fn add(&mut self, facts: &mut FnFacts, key: VarKey, info: VarInfo) {
        if self.ids.contains_key(&key) {
            return;
        }
        let id = facts.add_var(info);
        match &key {
            VarKey::H(b, pl) => self.parts.entry((*b, pl.local)).or_default().push((
                PartKind::H,
                pl.proj.clone(),
                id,
            )),
            VarKey::U(b, pl) => self.parts.entry((*b, pl.local)).or_default().push((
                PartKind::U,
                pl.proj.clone(),
                id,
            )),
            VarKey::W(b, base, v) => self
                .tested
                .entry((*b, base.clone()))
                .or_default()
                .push((*v, id)),
            VarKey::N(b, t, base, v) => {
                self.named
                    .entry((*b, *t))
                    .or_default()
                    .push((base.clone(), *v, id));
            }
            _ => {}
        }
        self.ids.insert(key.clone(), id);
        self.order.push(key);
    }

    /// A variable with no flags, for a part or a cell.
    const fn plain(name: String, sp: Span, ty: String) -> VarInfo {
        VarInfo {
            name,
            kind: VarKind::Local,
            span: sp,
            ty,
            flags: VarFlags {
                linear: false,
                has_on_abort: false,
                once: false,
                immovable: false,
                nonportable: false,
                uniq: false,
            },
            callable: false,
            generic: weft_facts::Generic::NONE,
        }
    }

    /// Adds the `H` and `U` variables of body `bid`.
    fn parts(&mut self, p: &Program, tys: &mut TyTable, facts: &mut FnFacts, bid: BodyId) {
        let Some(b) = p.bodies.get(bid.index()) else {
            return;
        };
        let mut writes: Vec<(&Place, weft_ir::Span)> = Vec::new();
        let mut unset: Vec<(&Place, weft_ir::Span)> = Vec::new();
        for blk in &b.blocks {
            for s in &blk.stmts {
                match &s.kind {
                    StmtKind::Assign(place, _) => writes.push((place, s.origin.span)),
                    StmtKind::Uninit(place) if !place.proj.is_empty() => {
                        unset.push((place, s.origin.span));
                    }
                    _ => {}
                }
            }
            if let Some(dest) = term_dest(&blk.term.kind) {
                writes.push((dest, blk.term.origin.span));
            }
        }
        for (place, sp) in writes {
            if !is_part(place) {
                continue;
            }
            let Some(t) = path_ty(p, tys, bid, place) else {
                continue;
            };
            if !holds_values(tys, t, 0) {
                continue;
            }
            let Ok((ob, ol)) = owner_local(p, bid, place.local) else {
                continue;
            };
            let key = VarKey::H(
                ob,
                Place {
                    local: ol,
                    proj: place.proj.clone(),
                },
            );
            if self.ids.contains_key(&key) {
                continue;
            }
            // Each value of the part gets a variable of its own: this one is
            // the first (`super::holders`). The name is that of the part
            // holders of the old lowering.
            let mut info = Self::plain(
                format!("value in `{}`", path_text(p, tys, bid, place)),
                span(sp),
                tys.show(t),
            );
            info.kind = VarKind::Temp;
            self.add(facts, key, info);
        }
        for (place, sp) in unset {
            let Ok((ob, ol)) = owner_local(p, bid, place.local) else {
                continue;
            };
            let key = VarKey::U(
                ob,
                Place {
                    local: ol,
                    proj: place.proj.clone(),
                },
            );
            if self.ids.contains_key(&key) {
                continue;
            }
            let ty = path_ty(p, tys, bid, place).map_or_else(String::new, |t| tys.show(t));
            let info = Self::plain(path_text(p, tys, bid, place), span(sp), ty);
            self.add(facts, key, info);
        }
    }

    /// Adds the `C` variable of each local of the component that a closure
    /// of the component captures `ByRef`.
    fn cells(&mut self, p: &Program, tys: &TyTable, facts: &mut FnFacts, comp: &[BodyId]) {
        for c in &p.closures {
            if !comp.contains(&c.maker) {
                continue;
            }
            for cap in &c.captures {
                if cap.mode != CaptureMode::ByRef || !cap.source.proj.is_empty() {
                    continue;
                }
                let Ok((ob, ol)) = owner_local(p, c.maker, cap.source.local) else {
                    continue;
                };
                let Some(d) = p
                    .bodies
                    .get(ob.index())
                    .and_then(|b| b.locals.get(ol.index()))
                else {
                    continue;
                };
                if d.kind == LocalKind::Env {
                    continue;
                }
                let mut info = Self::plain(
                    format!("{} (cell)", local_text(tys, d)),
                    span(d.origin.span),
                    tys.show(d.ty),
                );
                info.kind = var_kind(tys, d);
                self.add(facts, VarKey::C(ob, ol), info);
            }
        }
    }

    /// True if local `l` of body `body` is the temporary of the borrow of a
    /// `ByRef` capture: the operand `move t` of a closure aggregate, with
    /// `t := &x` (`docs/ir.md` 5.22).
    pub fn is_capture_ref(&self, body: BodyId, l: LocalId) -> bool {
        self.capture_refs.contains(&(body, l))
    }

    /// Adds the `E` variable of each `ByMove` capture of each closure body
    /// of the component: the flags come from the type of the capture.
    fn env_values(&mut self, p: &Program, tys: &mut TyTable, facts: &mut FnFacts, comp: &[BodyId]) {
        for &bid in comp {
            let Some((c, decl)) = p.closure_of(bid) else {
                continue;
            };
            let origin = p
                .bodies
                .get(bid.index())
                .map_or_else(weft_ir::Span::default, |b| b.origin.span);
            for (k, cap) in decl.captures.iter().enumerate() {
                if cap.mode != CaptureMode::ByMove {
                    continue;
                }
                let k = u32::try_from(k).unwrap_or(u32::MAX);
                let Some(t) = super::alpha::capture_ty(p, tys, c, k) else {
                    continue;
                };
                let props = ir_props(tys, t);
                let mut info = Self::plain(
                    super::alpha::capture_name(p, c, k),
                    span(origin),
                    tys.show(t),
                );
                let (linear, generic) =
                    generic_linear(tys, t, crate::props::ir_strict_linear(tys, t));
                info.flags.linear = linear;
                info.flags.has_on_abort = linear && props.on_abort;
                info.flags.once = props.once || is_task(tys, t);
                if linear && props.on_abort && generic.is_empty() {
                    info.generic.on_abort = generic_abort(tys, t);
                }
                info.generic.nonportable = generic_nonportable(tys, t);
                info.generic.immovable = generic_immovable(tys, t);
                info.generic.linear = generic;
                info.generic.parts = generic_parts(tys, t);
                info.flags.nonportable = props.nonportable;
                // A move of the capture in the body moves the value again.
                info.flags.immovable = props.immovable;
                self.add(facts, VarKey::E(bid, k), info);
            }
        }
    }

    /// The variable of `key`, if it has one.
    pub fn get(&self, key: &VarKey) -> Option<VarId> {
        self.ids.get(key).copied()
    }

    /// The keys, in the order of the variables.
    pub fn keys(&self) -> impl Iterator<Item = &VarKey> {
        self.order.iter()
    }

    /// The number of variables.
    pub fn len(&self) -> usize {
        self.order.len()
    }

    /// True if the component has no variable.
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }
}

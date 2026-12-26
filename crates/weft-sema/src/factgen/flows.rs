//! W0705 at the receiving positions of function values (ADR 0014).
//!
//! The row of a function type is a promise about the row performs of the
//! function value: what the value asks of the handlers where it runs. A
//! receiving position is a function type with a row at any depth of a
//! declared type that gets a value: a parameter of a callee, the result of a
//! function, a field of a struct, a payload of a variant, a place that a write
//! reaches through a declared parameter, an argument of an operation and a
//! resume value. A position of a type parameter of the declaration is no
//! promise: the type that the call infers for it is not checked.
//!
//! The performs of a value at a position come from the abstract state:
//!
//! - an item: the row performs of its summary;
//! - a closure (also one that a callee made): the row performs of its
//!   summary. A perform through a captured capability does not count
//!   (W0313 checks that the handler is still there), and a run of a capture
//!   binds where the closure is made;
//! - a value of a parameter: the declared row of the parameter at the path
//!   of the value. A position with no row gets a row bound (part
//!   `row_bounds` of the summary), and each caller checks its argument
//!   against the bound. The path comes from the copies of the body
//!   ([`chase`]). With no path, the value counts the rows of each position
//!   of the parameter, and the bound covers each position (`BoundStep::Any`);
//! - a value that the analysis does not know: the declared row of the field
//!   that it comes from, if the copies of the body show one. Else it counts
//!   each effect of the program.
//!
//! The IR type of a local is not a promise: a join of values takes the row
//! of its first value.

use std::cell::RefCell;
use std::collections::BTreeSet;

use weft_facts::{NodeId, Span};
use weft_ir::{
    AggKind, BodyId, LocalId, Operand, Place, Proj, Rvalue, StmtKind, TermKind, Ty, TyId,
};

use super::alpha::AlphaError;
use super::templates::{Em, R};
use crate::analysis::summary::{BoundStep, CapIface, RowBounds};
use crate::analysis::{AbsVal, FnVal, PathStep, State, Tree};

thread_local! {
    /// The row bounds that the emit of a function collects: its entry body
    /// and the bounds. `None` outside such an emit (a closure summary).
    static BOUNDS: RefCell<Option<(BodyId, RowBounds)>> = const { RefCell::new(None) };
}

/// The collection that [`begin`] replaces: [`finish`] gives it back.
pub struct Saved(Option<(BodyId, RowBounds)>);

/// Starts to collect the row bounds of the parameters of the function whose
/// entry body is `entry`.
pub fn begin(entry: BodyId) -> Saved {
    Saved(BOUNDS.with(|b| b.borrow_mut().replace((entry, RowBounds::new()))))
}

/// Stops the collection, gives the row bounds, and puts back the collection
/// that [`begin`] replaced.
pub fn finish(saved: Saved) -> RowBounds {
    BOUNDS
        .with(|b| std::mem::replace(&mut *b.borrow_mut(), saved.0))
        .map(|(_, r)| r)
        .unwrap_or_default()
}

/// The entry body of the function whose bounds the emit collects.
fn entry_body() -> Option<BodyId> {
    BOUNDS.with(|b| b.borrow().as_ref().map(|(e, _)| *e))
}

/// Adds the bound `allowed` at parameter `i` and path `path` of the
/// function whose entry body is `entry`.
fn note_bound(entry: BodyId, i: u32, path: Vec<BoundStep>, allowed: &BTreeSet<String>) {
    let allowed = crate::effects::close(allowed);
    BOUNDS.with(|b| {
        if let Some((e, r)) = b.borrow_mut().as_mut() {
            if *e == entry {
                let mut one = RowBounds::new();
                one.insert((i, path), allowed);
                crate::analysis::summary::join_bounds(r, &one);
            }
        }
    });
}

/// A receiving position that got a value with an effect outside its row.
#[derive(Clone, Debug, Default)]
struct Found {
    /// The path from the operand to the position.
    path: Vec<BoundStep>,
    /// The effects of the row (not closed).
    allowed: BTreeSet<String>,
    /// The effects that the values perform through their rows.
    performed: BTreeSet<String>,
    /// A value that the checker does not know counts each effect.
    unknown: bool,
}

/// Where a value comes from: an operand, or the operands of an aggregate.
#[derive(Clone, Copy)]
pub enum Source<'s> {
    /// An operand.
    Op(&'s Operand),
    /// An rvalue (an aggregate or a reference).
    Rv(&'s Rvalue),
    /// The value of local `l` of the body.
    Local(LocalId),
}

/// The identities of the effects of row `row`.
fn idents(em: &Em<'_>, row: &[weft_ir::EffectId]) -> BTreeSet<String> {
    row.iter()
        .filter_map(|e| em.tys.effects().get(e.index()).map(|d| d.identity.clone()))
        .collect()
}

/// Each effect of the program: the count of a value that the checker does
/// not know.
fn all_effects(em: &Em<'_>) -> BTreeSet<String> {
    em.tys
        .effects()
        .iter()
        .map(|d| d.identity.clone())
        .collect()
}

/// The row performs of a summary.
fn row_performs(s: &crate::analysis::Summary) -> BTreeSet<String> {
    s.performs
        .iter()
        .filter(|p| p.cap == CapIface::Row)
        .map(|p| p.effect.clone())
        .collect()
}

/// The type `t` with the type arguments `args` of its definition.
fn subst(em: &mut Em<'_>, t: TyId, args: &[TyId]) -> TyId {
    crate::irbuild::subst(em.tys, t, args)
}

/// One step of a declared type: the type at step `s` of type `d`, or `None`
/// for a step that the type does not have.
fn step_ty(em: &mut Em<'_>, d: TyId, s: &[BoundStep]) -> Option<(TyId, usize)> {
    use weft_ir::ty::{AdtKind, Lang};
    let first = *s.first()?;
    let ty = em.tys.try_get(d).cloned()?;
    match (first, ty) {
        (BoundStep::Field(k), Ty::Tuple(ds)) => ds.get(k as usize).map(|&t| (t, 1)),
        (BoundStep::Elem, Ty::Array(e, _) | Ty::Slice(e)) | (BoundStep::Deref, Ty::Ref(e)) => {
            Some((e, 1))
        }
        (step, Ty::Adt(a, args)) => {
            let kind = em
                .tys
                .adts()
                .get(a.index())
                .map(|x| (x.kind.clone(), x.lang));
            match (step, kind) {
                (BoundStep::Elem, Some((_, Some(Lang::Vec))))
                | (BoundStep::Deref, Some((_, Some(Lang::Box | Lang::Rc | Lang::Weak)))) => {
                    args.first().map(|&t| (t, 1))
                }
                (BoundStep::Field(k), Some((AdtKind::Struct(fs), _))) => {
                    let f = fs.get(k as usize)?.ty;
                    Some((subst(em, f, &args), 1))
                }
                (BoundStep::Variant(v), Some((AdtKind::Enum(vs), _))) => {
                    let BoundStep::Field(k) = *s.get(1)? else {
                        return None;
                    };
                    let f = *vs.get(v as usize)?.fields.get(k as usize)?;
                    Some((subst(em, f, &args), 2))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// What a declared type has at a path.
enum At {
    /// A function type, with its row (`None`: no row).
    Fn(Option<BTreeSet<String>>),
    /// A type parameter, a path that the type does not have, or another type.
    Other,
}

/// The declared type `d` at path `path`.
fn decl_at(em: &mut Em<'_>, d: TyId, path: &[BoundStep]) -> At {
    let mut t = d;
    let mut rest = path;
    for _ in 0..64 {
        if rest.is_empty() {
            return match em.tys.try_get(t).cloned() {
                Some(Ty::Fn(f)) => At::Fn(f.row.as_deref().map(|r| idents(em, r))),
                _ => At::Other,
            };
        }
        if matches!(rest.first(), Some(BoundStep::Any)) {
            return At::Other;
        }
        match step_ty(em, t, rest) {
            Some((next, n)) => {
                t = next;
                rest = rest.get(n..).unwrap_or_default();
            }
            None => return At::Other,
        }
    }
    At::Other
}

/// The rows of each function position of declared type `d`, and true if a
/// position has no row (a type parameter counts as one with no row).
fn rows_in(em: &mut Em<'_>, d: TyId) -> (BTreeSet<String>, bool) {
    use weft_ir::ty::AdtKind;
    let mut rows = BTreeSet::new();
    let mut open = false;
    let mut seen = BTreeSet::new();
    let mut work = vec![d];
    while let Some(t) = work.pop() {
        if !seen.insert(t) || seen.len() > 512 {
            continue;
        }
        match em.tys.try_get(t).cloned() {
            Some(Ty::Fn(f)) => match &f.row {
                Some(r) => rows.extend(idents(em, r)),
                None => open = true,
            },
            Some(Ty::Param(_)) => open = true,
            Some(Ty::Tuple(ts)) => work.extend(ts),
            Some(Ty::Array(e, _) | Ty::Slice(e) | Ty::Ref(e)) => work.push(e),
            Some(Ty::Adt(a, args)) => {
                let kind = em.tys.adts().get(a.index()).map(|x| x.kind.clone());
                match kind {
                    Some(AdtKind::Struct(fs)) => {
                        for f in fs {
                            work.push(subst(em, f.ty, &args));
                        }
                    }
                    Some(AdtKind::Enum(vs)) => {
                        for v in vs {
                            for f in v.fields {
                                work.push(subst(em, f, &args));
                            }
                        }
                    }
                    Some(AdtKind::Extern { .. }) | None => work.extend(args),
                }
            }
            _ => {}
        }
    }
    (rows, open)
}

/// The steps of the projections `proj`, or `None` for a split.
fn proj_steps(proj: &[Proj]) -> Option<Vec<BoundStep>> {
    proj.iter()
        .map(|p| match p {
            Proj::Field(f) => Some(BoundStep::Field(f.0)),
            Proj::Variant(v) => Some(BoundStep::Variant(v.0)),
            Proj::Deref(_) => Some(BoundStep::Deref),
            Proj::Index(_) | Proj::Elems => Some(BoundStep::Elem),
            Proj::Split(..) => None,
        })
        .collect()
}

/// The cell of local `l` of body `b`: an upvar local names the cell of a
/// local of the parent body.
fn cell(p: &weft_ir::Program, b: BodyId, l: LocalId) -> (BodyId, LocalId) {
    let (mut b, mut l) = (b, l);
    for _ in 0..64 {
        let Some(body) = p.body(b) else { break };
        let Some(weft_ir::LocalKind::Upvar(pl)) = body.local(l).map(|d| d.kind) else {
            break;
        };
        let Some(parent) = body.parent else { break };
        b = parent;
        l = pl;
    }
    (b, l)
}

/// The bodies that can name the cells of the locals of body `b`: `b` and the
/// bodies inside it that have upvar locals (handled bodies, clauses, scope
/// bodies), through such bodies only.
fn cell_bodies(p: &weft_ir::Program, b: BodyId) -> Vec<BodyId> {
    let mut out = vec![b];
    let mut i = 0;
    while let Some(&x) = out.get(i) {
        i += 1;
        for (j, body) in p.bodies.iter().enumerate() {
            let id = BodyId(u32::try_from(j).unwrap_or(u32::MAX));
            if body.parent == Some(x) && body.kind.has_upvars() && !out.contains(&id) {
                out.push(id);
            }
        }
    }
    out
}

/// The sources that [`chase`] finds for a value.
#[derive(Clone, Debug, Default)]
struct Chased {
    /// The parameters of the entry body and the path in each one.
    params: BTreeSet<(u32, Vec<BoundStep>)>,
    /// The rows of the declared fields that a value is read from.
    fields: BTreeSet<String>,
    /// A copy leads to a place that the copies do not explain.
    lost: bool,
}

/// The path search of [`chase`].
struct Chase<'c> {
    /// The program.
    p: &'c weft_ir::Program,
    /// The entry body of the function.
    entry: Option<BodyId>,
    /// The places seen.
    seen: BTreeSet<((BodyId, LocalId), Vec<BoundStep>)>,
    /// The result.
    out: Chased,
}

/// The writes of a cell: each assignment in the bodies that name it, each
/// borrow, and each terminator that gives it a value.
#[derive(Default)]
struct Writes<'w> {
    /// `(projection steps, rvalue)` of each assignment.
    assigns: Vec<(Vec<BoundStep>, &'w Rvalue)>,
    /// The cell has a write that the search does not follow (a call result,
    /// a borrow, a `Kept` capture).
    other: bool,
}

/// The writes of cell `c` (see [`Writes`]).
fn writes_of(p: &weft_ir::Program, c: (BodyId, LocalId)) -> Writes<'_> {
    let mut w = Writes::default();
    for b in cell_bodies(p, c.0) {
        let Some(body) = p.body(b) else { continue };
        let is = |l: LocalId| cell(p, b, l) == c;
        for blk in &body.blocks {
            for s in &blk.stmts {
                let StmtKind::Assign(dest, rv) = &s.kind else {
                    continue;
                };
                if let Rvalue::Ref(q) = rv {
                    if is(q.local) {
                        w.other = true;
                    }
                }
                if let Rvalue::Aggregate(AggKind::Closure(cl), ops) = rv {
                    let caps = p.closures.get(cl.index()).map(|d| d.captures.as_slice());
                    for (k, op) in ops.iter().enumerate() {
                        let kept = caps
                            .and_then(|cs| cs.get(k))
                            .is_some_and(|x| x.mode == weft_ir::CaptureMode::Kept);
                        if let (true, Operand::Copy(q) | Operand::Move(q)) = (kept, op) {
                            if is(q.local) {
                                w.other = true;
                            }
                        }
                    }
                }
                if is(dest.local) {
                    match proj_steps(&dest.proj) {
                        Some(st) => w.assigns.push((st, rv)),
                        None => w.other = true,
                    }
                }
            }
            let dest = match &blk.term.kind {
                TermKind::Call { dest, .. }
                | TermKind::Perform { dest, .. }
                | TermKind::Resume { dest, .. }
                | TermKind::IterNext { dest, .. }
                | TermKind::Join { dest, .. }
                | TermKind::Handle { dest, .. }
                | TermKind::Scope { dest, .. } => Some(dest),
                _ => None,
            };
            if dest.is_some_and(|d| is(d.local)) {
                w.other = true;
            }
        }
    }
    w
}

/// True if `a` and `b` name parts that can overlap: one is a prefix of the
/// other, or they differ only at a step that is not a field or a variant.
fn overlaps(a: &[BoundStep], b: &[BoundStep]) -> bool {
    for (x, y) in a.iter().zip(b) {
        if x == y {
            continue;
        }
        let disjoint = matches!(
            (x, y),
            (BoundStep::Field(_), BoundStep::Field(_))
                | (BoundStep::Variant(_), BoundStep::Variant(_))
        );
        return !disjoint;
    }
    true
}

impl Chase<'_> {
    /// Follows the value at path `steps` of the cell of local `l` of body
    /// `b`.
    fn place(&mut self, em: &mut Em<'_>, b: BodyId, l: LocalId, steps: Vec<BoundStep>, depth: u32) {
        let c = cell(self.p, b, l);
        if depth > 16 || self.out.lost {
            self.out.lost = true;
            return;
        }
        if !self.seen.insert((c, steps.clone())) {
            return;
        }
        // A read of a declared field with a row: each write of the field
        // was a receiving position.
        if let Some(row) = field_row(em, c, &steps) {
            self.out.fields.extend(row);
            return;
        }
        let body = self.p.body(c.0);
        let kind = body.and_then(|x| x.local(c.1)).map(|d| d.kind);
        let w = writes_of(self.p, c);
        if let Some(weft_ir::LocalKind::Param(i)) = kind {
            let fn_param = Some(c.0) == self.entry
                && body.is_some_and(|x| matches!(x.kind, weft_ir::BodyKind::Fn(_)));
            if fn_param && w.assigns.is_empty() && !w.other {
                if steps.contains(&BoundStep::Deref) && deref_writes(em, c.0) {
                    self.out.lost = true;
                    return;
                }
                self.out.params.insert((i, steps));
            } else {
                self.out.lost = true;
            }
            return;
        }
        if w.other {
            self.out.lost = true;
            return;
        }
        for (dest, rv) in w.assigns {
            if !overlaps(&dest, &steps) {
                continue;
            }
            if dest.len() > steps.len() {
                self.out.lost = true;
                return;
            }
            let rest = steps.get(dest.len()..).unwrap_or_default().to_vec();
            self.rvalue(em, c.0, rv, rest, depth + 1);
        }
    }

    /// Follows the value at path `steps` of rvalue `rv` of body `b`.
    fn rvalue(
        &mut self,
        em: &mut Em<'_>,
        b: BodyId,
        rv: &Rvalue,
        steps: Vec<BoundStep>,
        depth: u32,
    ) {
        match rv {
            Rvalue::Use(op) => self.operand(em, b, op, steps, depth),
            Rvalue::Ref(q) => match steps.split_first() {
                Some((BoundStep::Deref, rest)) => {
                    let mut s = proj_steps(&q.proj).unwrap_or_else(|| {
                        self.out.lost = true;
                        Vec::new()
                    });
                    s.extend_from_slice(rest);
                    self.place(em, b, q.local, s, depth);
                }
                _ => self.out.lost = true,
            },
            Rvalue::Aggregate(kind, ops) => {
                let pick = match (kind, steps.as_slice()) {
                    (AggKind::Tuple | AggKind::Struct(_), [BoundStep::Field(k), rest @ ..]) => {
                        Some((ops.get(*k as usize), rest.to_vec()))
                    }
                    (
                        AggKind::Variant(_, v),
                        [BoundStep::Variant(w), BoundStep::Field(k), rest @ ..],
                    ) => {
                        if v.0 != *w {
                            return;
                        }
                        Some((ops.get(*k as usize), rest.to_vec()))
                    }
                    (AggKind::Array | AggKind::Vec, [BoundStep::Elem, rest @ ..]) => {
                        for op in ops {
                            self.operand(em, b, op, rest.to_vec(), depth + 1);
                        }
                        return;
                    }
                    (AggKind::Closure(_), _) => return,
                    _ => None,
                };
                match pick {
                    Some((Some(op), rest)) => self.operand(em, b, op, rest, depth + 1),
                    _ => self.out.lost = true,
                }
            }
            // The other rvalues hold no function value.
            _ => {}
        }
    }

    /// Follows the value at path `steps` of operand `op` of body `b`.
    fn operand(
        &mut self,
        em: &mut Em<'_>,
        b: BodyId,
        op: &Operand,
        steps: Vec<BoundStep>,
        depth: u32,
    ) {
        match op {
            Operand::Copy(q) | Operand::Move(q) => {
                let Some(mut s) = proj_steps(&q.proj) else {
                    self.out.lost = true;
                    return;
                };
                s.extend(steps);
                self.place(em, b, q.local, s, depth);
            }
            Operand::Const(_) => {}
        }
    }
}

/// True if a body that names the cells of body `b` writes a value that can
/// hold a function value through a reference, or calls code that can store
/// one behind a reference that it gets.
fn deref_writes(em: &mut Em<'_>, b: BodyId) -> bool {
    let p = em.p;
    for x in cell_bodies(p, b) {
        let Some(body) = p.body(x) else { continue };
        for blk in &body.blocks {
            for s in &blk.stmts {
                if let StmtKind::Assign(dest, _) = &s.kind {
                    if dest.has_deref() {
                        let t = super::alpha::place_ty(p, em.tys, x, dest);
                        if t.is_none_or(|t| {
                            crate::props::ir_has_fns(em.tys, t) || em.tys.mentions_param(t)
                        }) {
                            return true;
                        }
                    }
                }
            }
            if let TermKind::Call { callee, .. } = &blk.term.kind {
                let stores = match callee {
                    weft_ir::Callee::Fn(f, _) => em
                        .sums
                        .get(*f)
                        .map_or(true, |s| !s.put_fns.is_empty() || s.unknown_runs),
                    weft_ir::Callee::Value(_) => true,
                };
                if stores {
                    return true;
                }
            }
        }
    }
    false
}

/// The row of a declared field that the value at path `steps` of cell `c`
/// is in: the type of the local goes to a struct (or a payload), and the
/// declared type of its field (with no type parameter on the way) goes to a
/// function type with a row at the rest of the path.
fn field_row(
    em: &mut Em<'_>,
    c: (BodyId, LocalId),
    steps: &[BoundStep],
) -> Option<BTreeSet<String>> {
    use weft_ir::ty::AdtKind;
    let mut t = em.p.body(c.0)?.local(c.1)?.ty;
    let mut i = 0;
    while i < steps.len() {
        let ty = em.tys.try_get(t).cloned()?;
        if let Ty::Adt(a, _) = &ty {
            let kind = em.tys.adts().get(a.index()).map(|x| x.kind.clone());
            let field = match (kind, steps.get(i), steps.get(i + 1)) {
                (Some(AdtKind::Struct(fs)), Some(BoundStep::Field(k)), _) => {
                    fs.get(*k as usize).map(|f| (f.ty, 1))
                }
                (
                    Some(AdtKind::Enum(vs)),
                    Some(BoundStep::Variant(v)),
                    Some(BoundStep::Field(k)),
                ) => vs
                    .get(*v as usize)
                    .and_then(|x| x.fields.get(*k as usize))
                    .map(|&f| (f, 2)),
                _ => None,
            };
            if let Some((f, n)) = field {
                // The declared type of the field, with no type argument.
                if em.tys.mentions_param(f) {
                    return None;
                }
                let rest = steps.get(i + n..).unwrap_or_default();
                return match decl_at(em, f, rest) {
                    At::Fn(Some(r)) => Some(r),
                    _ => None,
                };
            }
        }
        let (next, n) = step_ty(em, t, steps.get(i..).unwrap_or_default())?;
        t = next;
        i += n;
    }
    None
}

/// The sources of the value at path `steps` of `src` in the body of the
/// emit (see [`Chased`]).
fn chase(em: &mut Em<'_>, src: Source<'_>, steps: &[BoundStep]) -> Chased {
    let mut c = Chase {
        p: em.p,
        entry: entry_body(),
        seen: BTreeSet::new(),
        out: Chased::default(),
    };
    let b = em.body;
    match src {
        Source::Op(op) => c.operand(em, b, op, steps.to_vec(), 0),
        Source::Rv(rv) => c.rvalue(em, b, rv, steps.to_vec(), 0),
        Source::Local(l) => c.place(em, b, l, steps.to_vec(), 0),
    }
    c.out
}

/// True if body `b` is the entry body of the function of the emit, or a body
/// inside it through handled bodies and scope bodies only: there a
/// `FnVal::Param` is a parameter of the function.
fn in_entry(em: &Em<'_>, b: BodyId) -> bool {
    let Some(entry) = entry_body() else {
        return false;
    };
    let mut x = b;
    for _ in 0..64 {
        if x == entry {
            return true;
        }
        let Some(body) = em.p.body(x) else {
            return false;
        };
        if !matches!(
            body.kind,
            weft_ir::BodyKind::Handled(_) | weft_ir::BodyKind::Scope(_)
        ) {
            return false;
        }
        let Some(parent) = body.parent else {
            return false;
        };
        x = parent;
    }
    false
}

/// The declared type of parameter `i` of the function of the emit.
fn param_decl(em: &Em<'_>, i: u32) -> Option<TyId> {
    let entry = entry_body()?;
    let weft_ir::BodyKind::Fn(f) = em.p.body(entry)?.kind else {
        return None;
    };
    em.p.fns.get(f.index())?.params.get(i as usize).copied()
}

/// The effects that the function values `fns` perform through their rows at
/// path `path` of `src`, for a position with the row `allowed`: true if a
/// value that the checker does not know counts each effect.
fn performed(
    em: &mut Em<'_>,
    fns: &BTreeSet<FnVal>,
    src: Option<Source<'_>>,
    path: &[BoundStep],
    allowed: &BTreeSet<String>,
) -> (BTreeSet<String>, bool) {
    let mut out = BTreeSet::new();
    let mut unknown = false;
    let mut chased: Option<Chased> = None;
    for fv in fns {
        match fv {
            FnVal::Item(g, _) => match em.sums.get(*g) {
                Ok(s) => out.extend(row_performs(s)),
                Err(_) => unknown = true,
            },
            FnVal::Closure(c) | FnVal::Made(c, _) => match em.sums.closure(*c) {
                Ok(s) => out.extend(row_performs(s)),
                Err(_) => unknown = true,
            },
            // A value of a capture is in the summary of a closure only: the
            // facts of the maker check the value that the capture holds.
            FnVal::Capture(_) | FnVal::CaptureResult(_) => {}
            FnVal::Param(i) => {
                if chased.is_none() {
                    chased = Some(src.map_or_else(
                        || Chased {
                            lost: true,
                            ..Chased::default()
                        },
                        |s| chase(em, s, path),
                    ));
                }
                let ch = chased.clone().unwrap_or_default();
                let entry = entry_body();
                let own = em.body;
                let paths: Vec<Vec<BoundStep>> = ch
                    .params
                    .iter()
                    .filter(|(j, _)| j == i)
                    .map(|(_, s)| s.clone())
                    .collect();
                let decl = param_decl(em, *i);
                match (decl, entry) {
                    // A read of a declared field with a row: that row (each
                    // write of the field was a receiving position).
                    (Some(d), Some(e))
                        if !ch.lost && (!paths.is_empty() || !ch.fields.is_empty()) =>
                    {
                        out.extend(ch.fields.iter().cloned());
                        for s in paths {
                            match decl_at(em, d, &s) {
                                At::Fn(Some(r)) => out.extend(r),
                                At::Fn(None) => note_bound(e, *i, s, allowed),
                                At::Other => {
                                    let (rows, open) = rows_in(em, d);
                                    out.extend(rows);
                                    if open {
                                        note_bound(e, *i, vec![BoundStep::Any], allowed);
                                    }
                                }
                            }
                        }
                    }
                    (Some(d), Some(e)) if in_entry(em, own) => {
                        let (rows, open) = rows_in(em, d);
                        out.extend(rows);
                        if open {
                            note_bound(e, *i, vec![BoundStep::Any], allowed);
                        }
                    }
                    _ => unknown = true,
                }
            }
            FnVal::ParamResult(i) => {
                let r = param_decl(em, *i).and_then(|d| match em.tys.try_get(d).cloned() {
                    Some(Ty::Fn(f)) => Some(f.ret),
                    _ => None,
                });
                match r {
                    Some(t) if in_entry(em, em.body) => {
                        let (rows, open) = rows_in(em, t);
                        out.extend(rows);
                        unknown |= open;
                    }
                    _ => unknown = true,
                }
            }
            FnVal::Unknown => {
                if chased.is_none() {
                    chased = Some(src.map_or_else(
                        || Chased {
                            lost: true,
                            ..Chased::default()
                        },
                        |s| chase(em, s, path),
                    ));
                }
                let ch = chased.clone().unwrap_or_default();
                if ch.lost || !ch.params.is_empty() || ch.fields.is_empty() {
                    unknown = true;
                } else {
                    out.extend(ch.fields);
                }
            }
        }
    }
    if unknown {
        out.extend(all_effects(em));
    }
    (out, unknown)
}

/// The value tree that a reference into fact place `r` points to.
fn referent(em: &mut Em<'_>, st: &State, r: weft_facts::PlaceId) -> Tree {
    let info = em.facts.places.get(r.index()).map(|i| i.root);
    let local =
        info.is_some_and(|root| matches!(em.roots.role(root), Some(super::alpha::Role::Local(_))));
    if local {
        if let Some((k, path)) = em.roots.path_of(em.facts, r) {
            return st.value(k, &path);
        }
    }
    let fns = crate::analysis::transfer::fns_at(&em.cx(), st, r);
    let mut v = AbsVal::plain();
    v.fns = fns;
    Tree::leaf(v)
}

/// The walk of a declared type and a value tree.
struct Walk<'w> {
    /// The state at the node.
    st: &'w State,
    /// The source of the value.
    src: Option<Source<'w>>,
    /// The positions with an effect outside the row.
    found: Vec<Found>,
    /// The (type, value) pairs of leaves seen: a recursive type ends.
    seen: BTreeSet<(TyId, Vec<FnVal>, Vec<weft_facts::PlaceId>)>,
}

impl Walk<'_> {
    /// Walks type `t` and value `x` at the path `path` with `steps` added.
    #[allow(clippy::too_many_arguments)]
    fn sub(
        &mut self,
        em: &mut Em<'_>,
        t: TyId,
        x: &Tree,
        path: &mut Vec<BoundStep>,
        steps: &[BoundStep],
        depth: u32,
    ) {
        let n = path.len();
        path.extend_from_slice(steps);
        self.go(em, t, x, path, depth + 1);
        path.truncate(n);
    }

    /// Walks declared type `d` and value `v` at path `path`.
    fn go(&mut self, em: &mut Em<'_>, d: TyId, v: &Tree, path: &mut Vec<BoundStep>, depth: u32) {
        use weft_ir::ty::{AdtKind, Lang};
        if depth > 64 {
            return;
        }
        if v.kids.is_empty() {
            let key = (
                d,
                v.top.fns.iter().cloned().collect(),
                v.top.refs.iter().copied().collect(),
            );
            if !self.seen.insert(key) {
                return;
            }
        }
        let Some(ty) = em.tys.try_get(d).cloned() else {
            return;
        };
        match ty {
            Ty::Fn(f) => {
                let Some(row) = f.row else { return };
                let allowed = idents(em, &row);
                let fns = v.flat().fns;
                if fns.is_empty() {
                    return;
                }
                let (performed, unknown) = performed(em, &fns, self.src, path, &allowed);
                let closed = crate::effects::close(&allowed);
                if performed.iter().any(|e| !closed.contains(e)) {
                    self.found.push(Found {
                        path: path.clone(),
                        allowed,
                        performed,
                        unknown,
                    });
                }
            }
            Ty::Tuple(ds) => {
                for (k, t) in ds.into_iter().enumerate() {
                    let k = u32::try_from(k).unwrap_or(u32::MAX);
                    let x = v.get(&[PathStep::Field(k)]);
                    self.sub(em, t, &x, path, &[BoundStep::Field(k)], depth);
                }
            }
            Ty::Array(e, _) | Ty::Slice(e) => {
                self.sub(
                    em,
                    e,
                    &Tree::leaf(v.flat()),
                    path,
                    &[BoundStep::Elem],
                    depth,
                );
            }
            Ty::Ref(e) => {
                for r in v.flat().refs {
                    let x = referent(em, self.st, r);
                    self.sub(em, e, &x, path, &[BoundStep::Deref], depth);
                }
            }
            Ty::Adt(a, args) => {
                let decl = em
                    .tys
                    .adts()
                    .get(a.index())
                    .map(|x| (x.kind.clone(), x.lang));
                match decl {
                    Some((_, Some(Lang::Vec))) => {
                        if let Some(&t) = args.first() {
                            self.sub(
                                em,
                                t,
                                &Tree::leaf(v.flat()),
                                path,
                                &[BoundStep::Elem],
                                depth,
                            );
                        }
                    }
                    Some((_, Some(Lang::Box | Lang::Rc | Lang::Weak))) => {
                        if let Some(&t) = args.first() {
                            let mut x = v.flat();
                            for r in x.refs.clone() {
                                x.join(&referent(em, self.st, r).flat());
                            }
                            self.sub(em, t, &Tree::leaf(x), path, &[BoundStep::Deref], depth);
                        }
                    }
                    Some((AdtKind::Struct(fs), _)) => {
                        for (k, f) in fs.into_iter().enumerate() {
                            let k = u32::try_from(k).unwrap_or(u32::MAX);
                            let t = subst(em, f.ty, &args);
                            let x = v.get(&[PathStep::Field(k)]);
                            self.sub(em, t, &x, path, &[BoundStep::Field(k)], depth);
                        }
                    }
                    Some((AdtKind::Enum(vs), _)) => {
                        for (j, var) in vs.into_iter().enumerate() {
                            let j = u32::try_from(j).unwrap_or(u32::MAX);
                            for (k, f) in var.fields.into_iter().enumerate() {
                                let k = u32::try_from(k).unwrap_or(u32::MAX);
                                let t = subst(em, f, &args);
                                let x = v.get(&[PathStep::Variant(j), PathStep::Field(k)]);
                                self.sub(
                                    em,
                                    t,
                                    &x,
                                    path,
                                    &[BoundStep::Variant(j), BoundStep::Field(k)],
                                    depth,
                                );
                            }
                        }
                    }
                    // An extern type with type arguments: each value that it
                    // holds can be at each position of the arguments.
                    Some((AdtKind::Extern { .. }, _)) | None => {
                        for t in args {
                            self.sub(em, t, &Tree::leaf(v.flat()), path, &[BoundStep::Any], depth);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// The positions of declared type `d` that get value `v` (from `src`) with an
/// effect outside their row.
fn walk(em: &mut Em<'_>, st: &State, d: TyId, v: &Tree, src: Option<Source<'_>>) -> Vec<Found> {
    let mut w = Walk {
        st,
        src,
        found: Vec::new(),
        seen: BTreeSet::new(),
    };
    w.go(em, d, v, &mut Vec::new(), 0);
    w.found
}

/// The value at path `path` of value `v`: the values of the parts, the
/// elements and the targets of the references on the way. A step
/// [`BoundStep::Any`] takes the whole value below it.
fn value_at(em: &mut Em<'_>, st: &State, v: &Tree, path: &[BoundStep]) -> Tree {
    let mut node = v.clone();
    let mut i = 0;
    while let Some(s) = path.get(i) {
        match s {
            BoundStep::Field(k) => node = node.get(&[PathStep::Field(*k)]),
            BoundStep::Variant(j) => match path.get(i + 1) {
                Some(BoundStep::Field(k)) => {
                    node = node.get(&[PathStep::Variant(*j), PathStep::Field(*k)]);
                    i += 1;
                }
                _ => node = Tree::leaf(node.flat()),
            },
            BoundStep::Elem => node = Tree::leaf(node.flat()),
            BoundStep::Deref => {
                // A `Box` or an `rc` handle can hold its function values in
                // its own value (as [`Walk::go`] reads them; plan stage R0z
                // O97B: `a2_rc_param_norow_into_rowed_bad`).
                let flat = node.flat();
                let mut x = AbsVal::none();
                x.fns.clone_from(&flat.fns);
                for r in flat.refs {
                    x.join(&referent(em, st, r).flat());
                }
                node = Tree::leaf(x);
            }
            BoundStep::Any => {
                let mut x = node.flat();
                for r in x.refs.clone() {
                    x.join(&referent(em, st, r).flat());
                }
                return Tree::leaf(x);
            }
        }
        i += 1;
    }
    node
}

/// Writes the facts of the positions `found` of one flow at node `n`: the
/// rows of [`weft_facts::FnFacts::fn_flow_effect`] and `flow_effect`, and a
/// [`weft_facts::FlowSite`] each.
fn emit(em: &mut Em<'_>, n: NodeId, found: Vec<Found>, span: Span, what: &str) {
    for f in found {
        let index = u32::try_from(em.facts.flow_sites.iter().filter(|s| s.node == n).count())
            .unwrap_or(u32::MAX);
        let allowed = crate::effects::close(&f.allowed);
        em.facts
            .flow_effect
            .extend(allowed.into_iter().map(|e| (n, index, e)));
        em.facts
            .fn_flow_effect
            .extend(f.performed.into_iter().map(|e| (n, index, e)));
        let what = if f.path.is_empty() {
            what.to_string()
        } else {
            format!("{what} (at `{}`)", show_path(&f.path))
        };
        em.facts.flow_sites.push(weft_facts::FlowSite {
            node: n,
            index,
            span,
            what,
            unknown: f.unknown,
        });
    }
}

/// The text of a path: `.0`, `.f`, `[]`, `*`.
fn show_path(path: &[BoundStep]) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for s in path {
        let _ = match s {
            BoundStep::Field(k) => write!(out, ".{k}"),
            BoundStep::Variant(v) => write!(out, ".<variant {v}>"),
            BoundStep::Deref => write!(out, "*"),
            BoundStep::Elem => write!(out, "[]"),
            BoundStep::Any => write!(out, ".."),
        };
    }
    out
}

/// The value of `src` in state `st`.
fn value_of(em: &mut Em<'_>, st: &State, src: Source<'_>) -> Result<Tree, AlphaError> {
    let body = em.body;
    match src {
        Source::Op(op) => crate::analysis::transfer::operand(&mut em.cx(), body, st, op),
        Source::Rv(rv) => crate::analysis::transfer::rvalue(&mut em.cx(), body, st, rv),
        Source::Local(l) => {
            let k = em.key(l)?;
            Ok(st.value(k, &[]))
        }
    }
}

/// A flow of `src` into declared type `decl` at node `n` (a result, a
/// field, a payload, a write, an operation argument, a resume value).
///
/// # Errors
///
/// The errors of α.
pub fn flow(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    decl: TyId,
    src: Source<'_>,
    span: Span,
    what: &str,
) -> R {
    if !crate::props::ir_has_fns(em.tys, decl) {
        return Ok(());
    }
    let v = value_of(em, st, src)?;
    let found = walk(em, st, decl, &v, Some(src));
    emit(em, n, found, span, what);
    Ok(())
}

/// The arguments `args` of a call at node `n`: each declared parameter type
/// `params` (with the type parameters of the callee), and each row bound
/// `bounds` of the callee. A function type at the top of a parameter keeps
/// the relations of `arg_effect_outside` (`fn_arg_effect`, `param_effect`).
///
/// # Errors
///
/// The errors of α.
#[allow(clippy::too_many_arguments)]
pub fn call_args(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    params: &[TyId],
    names: &[String],
    callee: &str,
    bounds: Option<&RowBounds>,
    args: &[Operand],
    spans: &[Span],
) -> R {
    for (i, op) in args.iter().enumerate() {
        let i32 = u32::try_from(i).unwrap_or(u32::MAX);
        let span = spans
            .get(i)
            .copied()
            .unwrap_or_else(|| em.facts.node(n).span);
        let what = match names.get(i).filter(|x| !x.is_empty()) {
            Some(x) if !callee.is_empty() => format!("the parameter `{x}` of `{callee}`"),
            _ => format!("parameter {i} of the function value"),
        };
        let mut found = Vec::new();
        if let Some(&d) = params.get(i) {
            if crate::props::ir_has_fns(em.tys, d) {
                let v = value_of(em, st, Source::Op(op))?;
                found = walk(em, st, d, &v, Some(Source::Op(op)));
            }
        }
        let (top, deep): (Vec<Found>, Vec<Found>) =
            found.into_iter().partition(|f| f.path.is_empty());
        for f in top {
            let allowed = crate::effects::close(&f.allowed);
            em.facts
                .param_effect
                .extend(allowed.into_iter().map(|e| (n, i32, e)));
            em.facts
                .fn_arg_effect
                .extend(f.performed.into_iter().map(|e| (n, i32, e)));
            em.facts.arg_sites.push(weft_facts::ArgSite {
                node: n,
                index: i32,
                span,
                callee: String::new(),
                param: String::new(),
                needs: String::new(),
                via: None,
            });
        }
        emit(em, n, deep, span, &format!("the type of {what}"));
        // The row bounds of the callee at argument `i`.
        let Some(bs) = bounds else { continue };
        let mut fb = Vec::new();
        for ((j, path), allowed) in bs {
            if *j != i32 {
                continue;
            }
            let v = value_of(em, st, Source::Op(op))?;
            let x = value_at(em, st, &v, path);
            let fns = x.flat().fns;
            if fns.is_empty() {
                continue;
            }
            let src_path: Vec<BoundStep> = path
                .iter()
                .take_while(|s| **s != BoundStep::Any)
                .copied()
                .collect();
            let lost = src_path.len() != path.len();
            let src = (!lost).then_some(Source::Op(op));
            let (performed, unknown) = if lost {
                // A path that the callee does not know: each value of the
                // argument below it, with the whole parameter of the caller.
                performed(em, &fns, None, &src_path, allowed)
            } else {
                performed(em, &fns, src, &src_path, allowed)
            };
            let closed = crate::effects::close(allowed);
            if performed.iter().any(|e| !closed.contains(e)) {
                fb.push(Found {
                    path: path.clone(),
                    allowed: allowed.clone(),
                    performed,
                    unknown,
                });
            }
        }
        let bwhat = format!("the row bound of {what} (its body gives it to a type with a row)");
        emit(em, n, fb, span, &bwhat);
    }
    Ok(())
}

/// The declared type of the place that `place` of the body writes, and the
/// text of what gets the value: a place below a parameter of the function,
/// or below a field of a struct or a payload of a variant (with no type
/// parameter on the way). `None` for another place.
pub fn written_decl(em: &mut Em<'_>, place: &Place) -> Option<(TyId, String)> {
    use weft_ir::ty::AdtKind;
    if place.proj.is_empty() {
        return None;
    }
    // A place whose type holds no function value gets none.
    let ty = super::alpha::place_ty(em.p, em.tys, em.body, place)?;
    if !crate::props::ir_has_fns(em.tys, ty) {
        return None;
    }
    let steps = proj_steps(&place.proj)?;
    // A write through a copy of a parameter of the function (`let q = fs;
    // q[0] = work`): the declared type of the parameter.
    let mut start: Option<(TyId, usize, String)> = None;
    if steps.first() == Some(&BoundStep::Deref) {
        let ch = chase(em, Source::Local(place.local), &[]);
        if !ch.lost && ch.params.len() == 1 && ch.fields.is_empty() {
            if let Some((i, s)) = ch.params.iter().next().cloned() {
                if s.is_empty() {
                    if let Some(d) = param_decl(em, i) {
                        let name = crate::analysis::transfer::param_name(em.p, em.body, i);
                        start = Some((d, 0, format!("the type of the parameter `{name}`")));
                    }
                }
            }
        }
    }
    let mut declared = start.is_some();
    let (mut t, mut i, mut what) = match start {
        Some(x) => x,
        None => (em.p.body(em.body)?.local(place.local)?.ty, 0, String::new()),
    };
    while i < steps.len() {
        let ty = em.tys.try_get(t).cloned()?;
        if let Ty::Adt(a, args) = &ty {
            let decl = em.tys.adts().get(a.index()).cloned()?;
            let field = match (&decl.kind, steps.get(i), steps.get(i + 1)) {
                (AdtKind::Struct(fs), Some(BoundStep::Field(k)), _) => {
                    fs.get(*k as usize).map(|f| {
                        (
                            f.ty,
                            1,
                            format!("the type of the field `{}` of `{}`", f.name, decl.name),
                        )
                    })
                }
                (AdtKind::Enum(vs), Some(BoundStep::Variant(v)), Some(BoundStep::Field(k))) => vs
                    .get(*v as usize)
                    .and_then(|x| x.fields.get(*k as usize).map(|f| (x, *f)))
                    .map(|(x, f)| {
                        (
                            f,
                            2,
                            format!("the type of the payload of `{}.{}`", decl.name, x.name),
                        )
                    }),
                _ => None,
            };
            if let Some((f, n, w)) = field {
                // A declared type: the field type with the arguments of a
                // declared type, else the field type itself (a type
                // parameter there is no promise).
                t = if declared { subst(em, f, args) } else { f };
                i += n;
                declared = true;
                what = w;
                continue;
            }
        }
        let (next, n) = step_ty(em, t, steps.get(i..).unwrap_or_default())?;
        t = next;
        i += n;
    }
    declared.then_some((t, what))
}

/// The flows of an `Assign` at node `n`: each field of a struct literal and
/// each payload field of a variant (their declared types, with the type
/// parameters of the definition), and a write into a place with a declared
/// type ([`written_decl`]).
///
/// # Errors
///
/// The errors of α.
pub fn assign(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, rv: &Rvalue) -> R {
    use weft_ir::ty::AdtKind;
    let at = em.facts.node(n).span;
    if let Rvalue::Aggregate(kind @ (AggKind::Struct(t) | AggKind::Variant(t, _)), ops) = rv {
        let decl = match em.tys.try_get(*t) {
            Some(Ty::Adt(a, _)) => em.tys.adts().get(a.index()).cloned(),
            _ => None,
        };
        let fields: Vec<(TyId, String)> = match (decl, kind) {
            (Some(d), AggKind::Struct(_)) => match &d.kind {
                AdtKind::Struct(fs) => fs
                    .iter()
                    .map(|f| {
                        (
                            f.ty,
                            format!("the type of the field `{}` of `{}`", f.name, d.name),
                        )
                    })
                    .collect(),
                _ => Vec::new(),
            },
            (Some(d), AggKind::Variant(_, v)) => match &d.kind {
                AdtKind::Enum(vs) => vs
                    .get(v.0 as usize)
                    .map(|x| {
                        x.fields
                            .iter()
                            .map(|&f| {
                                (
                                    f,
                                    format!("the type of the payload of `{}.{}`", d.name, x.name),
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        for (op, (t, what)) in ops.iter().zip(fields) {
            let span = super::templates::operand_span(em, op, at);
            flow(em, n, st, t, Source::Op(op), span, &what)?;
        }
    }
    if let Some((d, what)) = written_decl(em, place) {
        flow(em, n, st, d, Source::Rv(rv), at, &what)?;
    }
    Ok(())
}

/// The arguments of perform `t` at node `n`: the declared parameter types
/// of the operation.
///
/// # Errors
///
/// The errors of α.
pub fn perform(em: &mut Em<'_>, n: NodeId, st: &State, t: &TermKind) -> R {
    let TermKind::Perform { cap, op, args, .. } = t else {
        return Ok(());
    };
    let e = match cap {
        weft_ir::CapOperand::Row(e) => *e,
        weft_ir::CapOperand::Local(q) => {
            let ty = super::alpha::place_ty(em.p, em.tys, em.body, q);
            match ty.and_then(|t| em.tys.try_get(t).cloned()) {
                Some(Ty::Cap(e)) => e,
                _ => return Ok(()),
            }
        }
    };
    let Some(d) = em
        .tys
        .effects()
        .get(e.index())
        .and_then(|x| x.ops.get(op.0 as usize))
    else {
        return Ok(());
    };
    let (params, name) = (d.params.clone(), d.name.clone());
    let at = em.facts.node(n).span;
    for (i, (a, t)) in args.iter().zip(params).enumerate() {
        if !crate::props::ir_has_fns(em.tys, t) {
            continue;
        }
        let span = super::templates::operand_span(em, a, at);
        let v = value_of(em, st, Source::Op(a))?;
        let mut found = walk(em, st, t, &v, Some(Source::Op(a)));
        // A function type at the top of an argument that the run of the
        // clause of a caller checks already (`call_args`, W0705 of
        // `arg_effect_outside`) gives one error.
        let i = u32::try_from(i).unwrap_or(u32::MAX);
        if em
            .facts
            .arg_sites
            .iter()
            .any(|x| x.node == n && x.index == i)
        {
            found.retain(|f| !f.path.is_empty());
        }
        emit(
            em,
            n,
            found,
            span,
            &format!("the type of the argument of `{name}`"),
        );
    }
    Ok(())
}

/// The value of a `resume` at node `n` in a clause of handler `h` for
/// operation `op`: the declared result type of the operation.
///
/// # Errors
///
/// The errors of α.
pub fn resume(em: &mut Em<'_>, n: NodeId, st: &State, cb: BodyId, arg: &Operand) -> R {
    let Some(weft_ir::BodyKind::Clause(h, op)) = em.p.body(cb).map(|b| b.kind) else {
        return Ok(());
    };
    let Some(e) = em.p.handlers.get(h.index()).map(|x| x.effect) else {
        return Ok(());
    };
    let Some(d) = em
        .tys
        .effects()
        .get(e.index())
        .and_then(|x| x.ops.get(op.0 as usize))
    else {
        return Ok(());
    };
    let (t, name) = (d.ret, d.name.clone());
    let at = em.facts.node(n).span;
    let span = super::templates::operand_span(em, arg, at);
    flow(
        em,
        n,
        st,
        t,
        Source::Op(arg),
        span,
        &format!("the type of the resume value of `{name}`"),
    )
}

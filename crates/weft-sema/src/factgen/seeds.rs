//! The closures that get parameter seeds (stage RCODE-P1, issue #101).
//!
//! The instantiated facts of a closure body check the body with the values
//! of its maker. A parameter of function type has no value of the maker: it
//! is code of a caller there, and its run node has no accesses of the value
//! that a run site gives. The seeds give the parameter those values
//! (`analysis::clause::Handlers::param_seeds`).
//!
//! A seed is exact only where the closure runs at one place. So a closure
//! gets seeds only in one of two forms:
//!
//! - S-direct: the closure value is in one local of the body of the
//!   function (or of a body that splices into it, or of a closure body of the
//!   component: stage HELD-NESTED), and the only use of that local is the
//!   callee of one call in that body. The closure body is plain: it has no
//!   body inside it but scope bodies, makes no closure and performs nothing
//!   (only `Async` if no `handle` serves `Async`: stage HELD-NESTED). No
//!   capture comes from a local that gets more than one value. Then the
//!   closure runs only there. Its facts start from the state before that call
//!   (or from the states of a maker closure), not from the join of the states
//!   of the maker.
//! - S-via: the only use of the local of the closure is one argument of one
//!   call, and the callee gives it the values of its `Run::via` entries. The
//!   closure has no captures, or it is plain (as S-direct) and no capture
//!   comes from a local that gets more than one value (#78 item 2). Its facts
//!   start from the join of the states of the maker, as with no seed.
//!
//! Each other closure keeps the facts of main.

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{
    AggKind, BlockId, BodyId, BodyKind, Callee, ClosureId, FnId, LocalId, LocalKind, Operand,
    Program, Rvalue, StmtKind, TermKind,
};

/// The closures of a component that get parameter seeds.
#[derive(Clone, Debug, Default)]
pub struct Sites {
    /// S-direct: the closure, and the body and the block of its one call.
    pub direct: BTreeMap<ClosureId, (BodyId, BlockId)>,
    /// For an S-direct closure: the calls of function items that get a
    /// closure that its body makes, as the function and the index of the
    /// argument (issue #169), and true if the result of the call stays in
    /// the run too (issue #173: `let g2 = pass(g); g2()`). The seed holds
    /// only if each such function keeps the value nowhere, or only in its
    /// result when that result stays (`analysis::transfer`,
    /// `keeps_nowhere`).
    pub given: BTreeMap<ClosureId, Vec<(FnId, u32, bool)>>,
    /// S-via: the closures whose one use is one argument of one call.
    pub via: BTreeSet<ClosureId>,
    /// S-multi: the closures with more than one use, each one the callee of
    /// a call or one argument of a call. Each run site and each `via` entry
    /// gives a seed, and the facts start from the join of the states of the
    /// maker (as S-via).
    pub multi: BTreeSet<ClosureId>,
}

impl Sites {
    /// The closures that can get a seed.
    pub fn all(&self) -> BTreeSet<ClosureId> {
        self.direct
            .keys()
            .copied()
            .chain(self.via.iter().copied())
            .chain(self.multi.iter().copied())
            .collect()
    }
}

/// The closures of the bodies `comp` that get parameter seeds. `entry` is
/// the body of the function: an S-direct closure has its maker there (or in
/// a body that splices into it).
///
/// `tys` is the type table, and `generic` is true for a generic component:
/// see `rebound_capture`.
pub fn sites(
    p: &Program,
    tys: &weft_ir::TyTable,
    generic: bool,
    comp: &[BodyId],
    entry: BodyId,
) -> Sites {
    let mut out = Sites::default();
    if NO_PARAM_SEED.with(std::cell::Cell::get) {
        return out;
    }
    let upvars = upvars(p);
    for &cb in comp {
        let Some((c, d)) = p.closure_of(cb) else {
            continue;
        };
        let Some(l) = literal_local(p, d.maker, c) else {
            continue;
        };
        if region_names(p, d.maker, l) {
            continue;
        }
        // A use through an upvar local of a body inside the maker (#78 item
        // 2: `scope { s => c(f) }`) is a use of another body: the closure
        // is S-multi, with the join of the states of the maker.
        let Some(uses) = all_uses(p, &upvars, d.maker, l) else {
            continue;
        };
        let inner = uses.iter().any(|&(bid, _, _)| bid != d.maker);
        let via_ok = |p: &Program| {
            d.captures.is_empty()
                || (plain_strict(p, cb) && !rebound_capture(p, d, &|t| plain_data(tys, generic, t)))
        };
        let (&[(_, block, how)], false) = (uses.as_slice(), inner) else {
            // S-multi: the closure runs at more than one place (#78 item 2,
            // `let c = |x| ..; mid(c, f); c(g)`). The seed of a parameter is
            // the join of the values of each site, and the facts start from
            // the join of the states of the maker, so each run of the closure
            // is one of the runs that the facts see.
            // A closure with two parameters that can hold function values
            // gets no S-multi seed: the join of the values of each site
            // pairs values that no one site gives together (review of #78
            // item 2: `c(|| w.push(1), || k.push(1)); c(|| k.push(2), ||
            // w.push(2))` is clean). The site copies of issue #175 put the
            // code of the closure at each run in the maker
            // ([`site_closures`]). With one use left (a run in a scope body),
            // the join is the values of that one site.
            if via_ok(p) && (fn_params(p, tys, cb) <= 1 || uses.len() == 1) {
                out.multi.insert(c);
            }
            continue;
        };
        match how {
            Use::Callee
                if maker_ok(p, comp, entry, d.maker) && !rebound_capture(p, d, &|_| false) =>
            {
                if let Some(given) = plain(p, cb) {
                    out.direct.insert(c, (d.maker, block));
                    if !given.is_empty() {
                        out.given.insert(c, given);
                    }
                }
            }
            // A closure with captures gets an S-via seed too if it is plain
            // and no capture gets a new value (#78 item 2, `fo12`): its
            // facts start from the join of the states of the maker, as with
            // no seed, so a capture has each value of its source. A local of
            // plain data (no reference and no function value in its type)
            // that gets a new value keeps its places, so it does not count.
            Use::Arg if via_ok(p) => {
                out.via.insert(c);
            }
            _ => {}
        }
    }
    out
}

/// The closures that get a copy of their body at each run in their maker
/// (issue #175, `instantiate::instantiate_sites`).
///
/// Such a closure has two or more parameters that can hold function values,
/// more than one use, and at least one use that is the callee of a call in
/// the maker.
///
/// Such a closure gets no S-multi seed: the join of the values of each site
/// pairs values that no one site gives together. With no seed, a run of a
/// parameter is code of a caller, and the facts of the closure body miss
/// the accesses of the values that the sites give. A copy of the body at a
/// run gives the parameters the values of that run only. A use that gets no
/// copy (one argument of a call) keeps the facts of main, or gets an S-via
/// seed if it is the last use.
pub fn site_closures(p: &Program, tys: &weft_ir::TyTable) -> BTreeSet<ClosureId> {
    let mut out = BTreeSet::new();
    if NO_PARAM_SEED.with(std::cell::Cell::get) {
        return out;
    }
    let upvars = upvars(p);
    for (ci, d) in p.closures.iter().enumerate() {
        let Ok(c) = u32::try_from(ci).map(ClosureId) else {
            continue;
        };
        if d.once || fn_params(p, tys, d.body) < 2 {
            continue;
        }
        let Some(l) = literal_local(p, d.maker, c) else {
            continue;
        };
        if region_names(p, d.maker, l) {
            continue;
        }
        let Some(uses) = all_uses(p, &upvars, d.maker, l) else {
            continue;
        };
        if uses.len() > 1
            && uses
                .iter()
                .any(|&(bid, _, how)| bid == d.maker && how == Use::Callee)
        {
            out.insert(c);
        }
    }
    out
}

/// The program `p` with a new closure for each argument use of a closure
/// that would get no seed (issue #184), or `None` if no closure has one.
///
/// Such a closure has two or more parameters that can hold function values,
/// more than one use, and an argument use (`mid(c, f); mid(c, g)`). The
/// S-multi seed would join the values that the uses give, and pair values
/// that no one use gives; so it gets no seed, and the facts of its body miss
/// the accesses of the values that the callees give it. Here each argument
/// use but one (each one if a use is a run: the site copies of issue #175
/// take the runs) gets a new closure with the same body and the same
/// captures, made again at the use. Then each closure has one use and gets
/// an S-via seed with the values of that one call.
///
/// The closure must be plain, have no body inside its body, and have only
/// `ByRef` and `Cap` captures, each one made from a local of the maker
/// (`&x` or a copy). The new literal makes the same references again. The
/// use still reads the old value first (a copy into a callee temporary that
/// nothing uses), so a change of a captured place before the use is still a
/// use of a stale reference.
pub fn split_arg_uses(p: &Program, tys: &weft_ir::TyTable) -> Option<Program> {
    if NO_PARAM_SEED.with(std::cell::Cell::get) {
        return None;
    }
    let upvars = upvars(p);
    let mut out = p.clone();
    let mut changed = false;
    for (ci, d) in p.closures.iter().enumerate() {
        let Ok(c) = u32::try_from(ci).map(ClosureId) else {
            continue;
        };
        if d.once
            || fn_params(p, tys, d.body) < 2
            || !plain_strict(p, d.body)
            || p.bodies.iter().any(|b| b.parent == Some(d.body))
            || d.captures.iter().any(|x| {
                !matches!(
                    x.mode,
                    weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Cap
                )
            })
        {
            continue;
        }
        let Some(l) = literal_local(p, d.maker, c) else {
            continue;
        };
        let Some(uses) = all_uses(p, &upvars, d.maker, l) else {
            continue;
        };
        if uses.iter().any(|&(bid, _, _)| bid != d.maker) {
            continue;
        }
        let runs = uses.iter().filter(|u| u.2 == Use::Callee).count();
        let Some(plan) = split_plan(p, d.maker, l) else {
            continue;
        };
        let SplitPlan { ops, mut args } = plan;
        if args.is_empty() || args.len() + runs < 2 {
            continue;
        }
        if runs == 0 {
            args.remove(0);
        }
        for &arg in args.iter().rev() {
            split_one(&mut out, d, &ops, arg)?;
            changed = true;
        }
    }
    changed.then_some(out)
}

/// What [`split_arg_uses`] needs for one closure: how the literal makes
/// each capture operand, and the argument copies of the local.
struct SplitPlan {
    /// For each operand of the literal: the operand, and the temporary and
    /// the value that make it (`_4 = &_1`), if a temporary holds it.
    ops: Vec<(Operand, Option<(LocalId, Rvalue)>)>,
    /// Each copy of the local, or of a user local that is a copy of it
    /// (`let d = c`, issue #205), into an operand temporary (`_9 = copy
    /// _3`): the block, the statement index, the temporary, and the local
    /// that the copy reads.
    args: Vec<(BlockId, usize, LocalId, LocalId)>,
}

/// The [`SplitPlan`] of the closure in local `l` of maker `m`, or `None`
/// if an operand of the literal is of another form.
fn split_plan(p: &Program, m: BodyId, l: LocalId) -> Option<SplitPlan> {
    let b = p.body(m)?;
    let mut lit: Option<Vec<Operand>> = None;
    let mut args = Vec::new();
    // The closure local and its user-local copies ([`uses_from`]).
    let mut srcs = vec![l];
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o))) = &st.kind
            {
                if o.local == l
                    && o.is_local()
                    && q.is_local()
                    && b.locals
                        .get(q.local.index())
                        .is_some_and(|d| d.kind == LocalKind::User)
                {
                    srcs.push(q.local);
                }
            }
        }
    }
    for (bi, blk) in b.blocks.iter().enumerate() {
        for (si, st) in blk.stmts.iter().enumerate() {
            match &st.kind {
                StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(_), ops))
                    if q.local == l && q.is_local() =>
                {
                    lit = Some(ops.clone());
                }
                StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o)))
                    if srcs.contains(&o.local) && o.is_local() && q.is_local() =>
                {
                    let operand = b
                        .locals
                        .get(q.local.index())
                        .is_some_and(|d| d.kind == LocalKind::Temp(weft_ir::TempKind::Operand));
                    if operand {
                        args.push((BlockId(u32::try_from(bi).ok()?), si, q.local, o.local));
                    }
                }
                _ => {}
            }
        }
    }
    let mut ops = Vec::new();
    for o in lit? {
        let q = o.place()?.clone();
        let temp = b
            .locals
            .get(q.local.index())
            .is_some_and(|d| matches!(d.kind, LocalKind::Temp(_)));
        if !temp || !q.is_local() {
            // A copy of a place of the maker: the new literal copies it again.
            if matches!(o, Operand::Move(_)) {
                return None;
            }
            ops.push((o, None));
            continue;
        }
        // The one write of the temporary: a reference or a copy.
        let mut rv = None;
        for blk in &b.blocks {
            for st in &blk.stmts {
                if let StmtKind::Assign(x, v) = &st.kind {
                    if x.local == q.local {
                        if rv.is_some() {
                            return None;
                        }
                        rv = Some(v.clone());
                    }
                }
            }
        }
        let rv = rv?;
        if !matches!(rv, Rvalue::Ref(_) | Rvalue::Use(Operand::Copy(_))) {
            return None;
        }
        ops.push((o, Some((q.local, rv))));
    }
    Some(SplitPlan { ops, args })
}

/// Gives the argument copy `(blk, at, t, l)` of local `l` a new closure: a
/// copy of the closure with declaration `d` and of its body, made again with
/// the operands `ops` of the literal ([`SplitPlan`]).
fn split_one(
    out: &mut Program,
    d: &weft_ir::ClosureDecl,
    ops: &[(Operand, Option<(LocalId, Rvalue)>)],
    (blk, at, t, l): (BlockId, usize, LocalId, LocalId),
) -> Option<()> {
    let nc = ClosureId(u32::try_from(out.closures.len()).ok()?);
    let nb = BodyId(u32::try_from(out.bodies.len()).ok()?);
    let mut body = out.body(d.body)?.clone();
    body.kind = BodyKind::Closure(nc);
    out.bodies.push(body);
    let mut nd = d.clone();
    nd.body = nb;
    out.closures.push(nd);
    let m = out.bodies.get_mut(d.maker.index())?;
    let origin = m.blocks.get(blk.index())?.stmts.get(at)?.origin;
    let mut new_local = |from: LocalId, kind: Option<LocalKind>| -> Option<LocalId> {
        let mut decl = m.locals.get(from.index())?.clone();
        if let Some(k) = kind {
            decl.kind = k;
            decl.name = None;
        }
        let id = LocalId(u32::try_from(m.locals.len()).ok()?);
        m.locals.push(decl);
        Some(id)
    };
    let stmt = |kind: StmtKind| weft_ir::Stmt { kind, origin };
    // The use reads the old value first.
    let u = new_local(l, Some(LocalKind::Temp(weft_ir::TempKind::Callee)))?;
    let mut seq = vec![
        stmt(StmtKind::Live(u)),
        stmt(StmtKind::Assign(
            weft_ir::Place::local(u),
            Rvalue::Use(Operand::Copy(weft_ir::Place::local(l))),
        )),
        stmt(StmtKind::Dead(u)),
    ];
    let mut operands = Vec::new();
    let mut temps = Vec::new();
    for (o, made) in ops {
        match made {
            Some((k, rv)) => {
                let nk = new_local(*k, None)?;
                seq.push(stmt(StmtKind::Live(nk)));
                seq.push(stmt(StmtKind::Assign(
                    weft_ir::Place::local(nk),
                    rv.clone(),
                )));
                operands.push(Operand::Move(weft_ir::Place::local(nk)));
                temps.push(nk);
            }
            None => operands.push(o.clone()),
        }
    }
    seq.push(stmt(StmtKind::Assign(
        weft_ir::Place::local(t),
        Rvalue::Aggregate(AggKind::Closure(nc), operands),
    )));
    seq.extend(temps.into_iter().map(|k| stmt(StmtKind::Dead(k))));
    let stmts = &mut m.blocks.get_mut(blk.index())?.stmts;
    if at >= stmts.len() {
        return None;
    }
    stmts.splice(at..=at, seq);
    Some(())
}

/// True if body `m` can be the maker of an S-direct closure: it splices
/// into the body `entry` of the function, or into a closure body of the
/// component `comp` (stage HELD-NESTED: a closure that a closure makes and
/// runs one time, as `let g = || { let k = |f| ..; k(h) }`). The facts of
/// the maker closure apply the closure at its one call, so they give the
/// seed before the facts of the closure (R-SEED-ORDER checks it).
fn maker_ok(p: &Program, comp: &[BodyId], entry: BodyId, m: BodyId) -> bool {
    let root = super::handlers::splice_root(p, m);
    root == entry || (comp.contains(&root) && p.closure_of(root).is_some())
}

/// True if closure `c` gets an S-via seed where it is made (stage RCODE-P3).
///
/// It has no captures, the program has one literal of it, into a local that
/// is written one time, and the one use of that local is one argument of one
/// call ([`sites`]).
pub fn via_closure(p: &Program, c: ClosureId) -> bool {
    let Some(d) = p.closures.get(c.index()) else {
        return false;
    };
    if !d.captures.is_empty() {
        return false;
    }
    let Some(l) = literal_local(p, d.maker, c) else {
        return false;
    };
    if upvar_names(p, d.maker, l) || region_names(p, d.maker, l) {
        return false;
    }
    matches!(one_use(p, d.maker, l), Some((_, Use::Arg)))
}

/// True if closure body `cb` has no body inside it but scope bodies and
/// closure bodies (no handled body or clause), and it and these bodies
/// perform nothing themselves. Each closure that one of them makes stays in
/// the run of `cb` ([`stays`]).
///
/// A scope body runs in the run of the closure, and each task of its scope
/// ends there (stage HELD-NESTED). Its state is the state of the closure body
/// at the `scope`, so it gets the seeds too: the task of a parameter
/// (`s.spawn(f)`) then has the accesses of the value that the call gives.
///
/// A closure that the body makes from a parameter (`let g = || f()`, issue
/// #160) runs the value of the parameter too. If it only runs in the run of
/// `cb` (a call of it, or a task of a scope of `cb`), its facts start from
/// the seeded state of its maker.
///
/// The facts of an S-direct closure start from the state before its one
/// call. That state does not have the values that a clause of the maker
/// gives to a capture while the closure runs (a perform), or the values that
/// a capture has when a closure that the body makes runs after the call
/// (review of RCODE-P1). So only such a plain body is S-direct. The
/// analysis also needs a summary with no performs (a perform of a callee).
fn plain(p: &Program, cb: BodyId) -> Option<Vec<(FnId, u32, bool)>> {
    let inner = super::instantiate::inner_bodies(p, cb);
    if !inner.iter().all(|&b| {
        p.body(b)
            .is_some_and(|x| matches!(x.kind, BodyKind::Scope(_) | BodyKind::Closure(_)))
    }) {
        return None;
    }
    let mut given = Vec::new();
    for b in std::iter::once(cb).chain(inner) {
        if !plain_code(p, b, &mut given) {
            return None;
        }
    }
    Some(given)
}

/// [`plain`] with no closure body inside: only scope bodies. The S-via and
/// S-multi seeds and the dispatch copies use this form (as before issue
/// #160): their facts do not check where a made closure runs.
fn plain_strict(p: &Program, cb: BodyId) -> bool {
    super::instantiate::inner_bodies(p, cb).iter().all(|&b| {
        p.body(b)
            .is_some_and(|x| matches!(x.kind, BodyKind::Scope(_)))
    }) && plain(p, cb).is_some()
}

/// True if body `b` performs nothing itself, and each closure that it makes
/// stays in the run of the body ([`stays`]). `given` gets the calls of
/// function items that get such a closure.
fn plain_code(p: &Program, b: BodyId, given: &mut Vec<(FnId, u32, bool)>) -> bool {
    let Some(body) = p.body(b) else {
        return false;
    };
    body.blocks.iter().all(|blk| {
        !matches!(blk.term.kind, TermKind::Perform { .. })
            && blk.stmts.iter().all(|st| match &st.kind {
                StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(_), _)) => {
                    q.is_local() && stays(p, b, q.local, 0, false, given)
                }
                _ => true,
            })
    })
}

/// True if the closure value in local `l` of body `b` runs only in the run
/// of `b` (issue #160): each write of the local is a closure literal or a
/// copy (issue #173: a second value stays where the local stays), no other
/// body names the local, and each use of it is the callee of a call, or the
/// task of a spawn on the scope of `b` itself (a scope body: its tasks end
/// before `b` ends) that keeps no handle, or one argument of a call of a
/// function item (issue #169: `given` gets the function and the index of
/// the argument, and the analysis checks that the function keeps the value
/// nowhere). A copy of the local into a temporary or a user local counts as
/// its uses (issue #173: `let g2 = g`). If the local of the result of such
/// an item call stays too (`by_call`: that call is a write of it), the item
/// may give the value back (issue #173: `let g2 = pass(g); g2()`). Each
/// other use (a move into a place, an argument of a function value, a
/// capture, a result) can keep the value past the run, so it does not stay.
fn stays(
    p: &Program,
    b: BodyId,
    l: LocalId,
    depth: usize,
    by_call: bool,
    given: &mut Vec<(FnId, u32, bool)>,
) -> bool {
    let Some(body) = p.body(b) else {
        return false;
    };
    if depth > 4
        || !body
            .locals
            .get(l.index())
            .is_some_and(|d| matches!(d.kind, LocalKind::User | LocalKind::Temp(_)))
        || upvar_names(p, b, l)
        || region_names(p, b, l)
    {
        return false;
    }
    let mut writes = 0usize;
    for blk in &body.blocks {
        for st in &blk.stmts {
            match &st.kind {
                StmtKind::Live(_) | StmtKind::Dead(_) => {}
                StmtKind::Drop(q) if q.local == l && q.is_local() => {}
                StmtKind::Assign(q, rv) if q.local == l => {
                    // Issue #173: a local can get more than one value
                    // (`g2 = || f()` after `let g2 = g`). Each value stays
                    // where the local stays.
                    let first = matches!(
                        rv,
                        Rvalue::Aggregate(AggKind::Closure(_), _) | Rvalue::Use(_)
                    );
                    if !first || !q.is_local() {
                        return false;
                    }
                    writes += 1;
                }
                StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o)))
                    if o.local == l
                        && o.is_local()
                        && q.is_local()
                        && q.local != l
                        && body.locals.get(q.local.index()).is_some_and(|d| {
                            matches!(d.kind, LocalKind::User | LocalKind::Temp(_))
                        }) =>
                {
                    if !stays(p, b, q.local, depth + 1, false, given) {
                        return false;
                    }
                }
                _ => {
                    let mut ps = Vec::new();
                    super::instantiate::stmt_places_of(st, &mut ps);
                    if ps.iter().any(|q| q.local == l) {
                        return false;
                    }
                }
            }
        }
        let t = &blk.term.kind;
        let names = |o: &Operand| o.place().is_some_and(|q| q.local == l);
        if let Some(q) = t.dest().filter(|q| q.local == l) {
            // Issue #173: the local of the result of the item call that got
            // the closure (`let g2 = pass(g)`). This call is its one write.
            let ok = by_call
                && q.is_local()
                && matches!(t, TermKind::Call { callee: Callee::Fn(..), args, .. }
                    if !args.iter().any(names));
            if !ok {
                return false;
            }
            writes += 1;
            continue;
        }
        if let TermKind::ScopeWait { orphans, .. } = t {
            if orphans.contains(&l) {
                return false;
            }
        }
        let mut ps = Vec::new();
        super::instantiate::term_places_of(t, &mut ps);
        if !ps.iter().any(|q| q.local == l) {
            continue;
        }
        let whole = |o: &Operand| o.place().is_some_and(|q| q.local == l && q.is_local());
        let ok = match t {
            TermKind::Call {
                callee: Callee::Fn(f, _),
                args,
                ..
            } => {
                let at: Vec<usize> = (0..args.len())
                    .filter(|&i| args.get(i).is_some_and(names))
                    .collect();
                match at.as_slice() {
                    [i] if args.get(*i).is_some_and(whole) => {
                        // Issue #173: the item can give the closure back
                        // (`fn pass(g: fn()) -> fn() { g }`). If the local of
                        // the result stays in the run too, the item may keep
                        // the closure in its result.
                        let mut inner = Vec::new();
                        let back = blk.term.kind.dest().is_some_and(|q| {
                            q.is_local()
                                && q.local != l
                                && stays(p, b, q.local, depth + 1, true, &mut inner)
                        });
                        if back {
                            given.append(&mut inner);
                        }
                        given.push((*f, u32::try_from(*i).unwrap_or(u32::MAX), back));
                        true
                    }
                    _ => false,
                }
            }
            TermKind::Call { callee, args, .. } => {
                matches!(callee, Callee::Value(o) if whole(o)) && !args.iter().any(names)
            }
            TermKind::Spawn {
                scope,
                task,
                dest: None,
                ..
            } => {
                whole(task)
                    && matches!(body.kind, BodyKind::Scope(_))
                    && scope
                        .place()
                        .is_some_and(|q| q.is_local() && body.params.first() == Some(&q.local))
            }
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    writes >= 1
}

/// True if a capture of closure `d` comes from a local of the maker that
/// gets more than one value, or that another body can name (an upvar local).
///
/// The facts of a reference have one set of places for the whole function
/// (`points_into`), so a reference that gets a new value keeps the places of
/// its old value. With a seed, the run of the parameter in the closure body
/// then changes a place that the capture had only before, and the body gets
/// a false W0301 that main does not give (review of RCODE-P1, class B:
/// `review-p1/fp/d01` to `d06`). Such a closure gets no S-direct seed.
///
/// A capture whose local has a type for which `data` is true does not count
/// for a new value (the S-via seed of #78 item 2: [`plain_data`]).
fn rebound_capture(
    p: &Program,
    d: &weft_ir::ClosureDecl,
    data: &dyn Fn(weft_ir::TyId) -> bool,
) -> bool {
    let Some(b) = p.body(d.maker) else {
        return true;
    };
    d.captures.iter().any(|cap| {
        let l = cap.source.local;
        let Some(kind) = b.locals.get(l.index()).map(|x| x.kind) else {
            return true;
        };
        // A local of plain data keeps its places when it gets a new value,
        // also through an upvar local of a scope body (#78 item 2: a maker
        // that is a scope body).
        if b.locals.get(l.index()).is_some_and(|x| data(x.ty)) {
            return false;
        }
        if matches!(kind, LocalKind::Upvar(_)) || upvar_names(p, d.maker, l) {
            return true;
        }
        let stmt_writes = b
            .blocks
            .iter()
            .flat_map(|blk| blk.stmts.iter())
            .filter(|st| matches!(&st.kind, StmtKind::Assign(q, _) if q.local == l))
            .count();
        let term_writes = b
            .blocks
            .iter()
            .filter(|blk| blk.term.kind.dest().is_some_and(|q| q.local == l))
            .count();
        stmt_writes + term_writes > 1
    })
}

/// True if type `t` is plain data: it has no reference and no function value
/// in it, and the component is not generic (a type parameter can hold a
/// reference). A local of such a type that gets a new value keeps its places,
/// so the reason of [`rebound_capture`] does not hold for it.
fn plain_data(tys: &weft_ir::TyTable, generic: bool, t: weft_ir::TyId) -> bool {
    !generic && !crate::props::ir_has_refs(tys, t) && !crate::props::ir_has_fns(tys, t)
}

/// The local of body `m` that the one literal of closure `c` makes, if the
/// program has one literal of `c` and it is in `m`, into a whole user or
/// temporary local that no other statement or terminator writes.
fn literal_local(p: &Program, m: BodyId, c: ClosureId) -> Option<LocalId> {
    let mut found = None;
    for (bi, b) in p.bodies.iter().enumerate() {
        for blk in &b.blocks {
            for st in &blk.stmts {
                if let StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(x), _)) = &st.kind {
                    if *x != c {
                        continue;
                    }
                    if found.is_some() || bi != m.index() || !q.is_local() {
                        return None;
                    }
                    found = Some(q.local);
                }
            }
        }
    }
    let l = found?;
    let b = p.body(m)?;
    let kind = b.locals.get(l.index())?.kind;
    if !matches!(kind, LocalKind::User | LocalKind::Temp(_)) {
        return None;
    }
    // No other write of the local.
    let mut writes = 0usize;
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let StmtKind::Assign(q, _) = &st.kind {
                if q.local == l {
                    writes += 1;
                }
            }
        }
        if blk.term.kind.dest().is_some_and(|q| q.local == l) {
            return None;
        }
    }
    (writes == 1).then_some(l)
}

/// True if a body of the program has an upvar local of local `l` of body
/// `m` (a scope body, a handled body or a clause can name it). The test
/// follows the chain of upvar locals to the local that owns the cell
/// (`alpha::owner_local`), so an upvar of a local of another body with the
/// same index does not count (stage HELD-NESTED). An upvar whose owner the
/// walk cannot find counts.
fn upvar_names(p: &Program, m: BodyId, l: LocalId) -> bool {
    p.bodies.iter().enumerate().any(|(bi, b)| {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        b.locals.iter().enumerate().any(|(i, d)| {
            matches!(d.kind, LocalKind::Upvar(_))
                && super::alpha::owner_local(p, bid, LocalId(u32::try_from(i).unwrap_or(u32::MAX)))
                    .map_or(true, |o| o == (m, l))
        })
    })
}

/// True if a copy region or a dispatch of the program names local `l` of
/// body `m` (a view with copies).
fn region_names(p: &Program, m: BodyId, l: LocalId) -> bool {
    p.regions
        .iter()
        .any(|r| r.body == m && (r.value.local == l || r.slot == Some(l)))
        || p.dispatches
            .iter()
            .any(|d| d.body == m && d.value.local == l)
}

/// How the one use of the local is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    /// The callee of a call.
    Callee,
    /// One argument of a call.
    Arg,
}

/// The one use of local `l` in body `m`, if it is the callee of one call or
/// one argument of one call, and no other statement or terminator names it
/// (except its literal, `Live`, `Dead` and `Drop`).
///
/// The use can also be one copy of the local into a callee temporary that is
/// written one time (`_6 = copy _4; call (copy _6)(..)`): then the use is the
/// use of that temporary. A copy into an operand temporary is the same, if
/// the use of the temporary is one argument of a call (#78 item 2).
fn one_use(p: &Program, m: BodyId, l: LocalId) -> Option<(BlockId, Use)> {
    one_use_at(p, m, l, 0)
}

/// [`one_use`] at depth `depth` of the copies.
fn one_use_at(p: &Program, m: BodyId, l: LocalId, depth: usize) -> Option<(BlockId, Use)> {
    match uses_at(p, m, l, depth)?.as_slice() {
        [one] => Some(*one),
        _ => None,
    }
}

/// Each use of local `l` in body `m`, if each one is the callee of a call or
/// one argument of a call, and no other statement or terminator names it
/// (except its literal, `Live`, `Dead` and `Drop`); at depth `depth` of the
/// copies. A use can also be a copy into a callee or operand temporary that
/// is written one time and used one time (an operand temporary as one
/// argument). `None` if a use is of another kind, or the local has no use.
fn uses_at(p: &Program, m: BodyId, l: LocalId, depth: usize) -> Option<Vec<(BlockId, Use)>> {
    let found = uses_in(p, m, l, depth)?;
    (!found.is_empty()).then_some(found)
}

/// Each use of local `l` of body `m` in the program, with its body: the uses
/// in `m` ([`uses_at`]), and the uses of each upvar local whose owner is `l`
/// (a scope body, a handled body or a clause inside `m` that names it).
/// `None` if a use is of another kind, or the local has no use.
///
/// A run site in a clause body gives no seed (the analysis of the clause
/// does not record it), so the seed is the join of the other sites. The
/// parameter keeps its interface value too, so such a run stays code of a
/// caller there, as on main.
fn all_uses(
    p: &Program,
    upvars: &Upvars,
    m: BodyId,
    l: LocalId,
) -> Option<Vec<(BodyId, BlockId, Use)>> {
    let mut out: Vec<(BodyId, BlockId, Use)> = uses_in(p, m, l, 0)?
        .into_iter()
        .map(|(blk, u)| (m, blk, u))
        .collect();
    let upvars = upvars.as_ref()?;
    for &(bid, loc) in upvars.get(&(m, l)).into_iter().flatten() {
        out.extend(
            uses_in(p, bid, loc, 0)?
                .into_iter()
                .map(|(blk, u)| (bid, blk, u)),
        );
    }
    (!out.is_empty()).then_some(out)
}

/// The upvar locals of the program by their owner local
/// (`alpha::owner_local`). `None` if the walk cannot find the owner of an
/// upvar local: such a local can name any local.
type Upvars = Option<BTreeMap<(BodyId, LocalId), Vec<(BodyId, LocalId)>>>;

/// The upvar locals of program `p` by their owner local ([`Upvars`]).
fn upvars(p: &Program) -> Upvars {
    let mut out: BTreeMap<(BodyId, LocalId), Vec<(BodyId, LocalId)>> = BTreeMap::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).ok()?);
        for (i, d) in b.locals.iter().enumerate() {
            if !matches!(d.kind, LocalKind::Upvar(_)) {
                continue;
            }
            let loc = LocalId(u32::try_from(i).ok()?);
            let owner = super::alpha::owner_local(p, bid, loc).ok()?;
            out.entry(owner).or_default().push((bid, loc));
        }
    }
    Some(out)
}

/// The number of parameters of closure body `cb` whose type can hold a
/// function value.
fn fn_params(p: &Program, tys: &weft_ir::TyTable, cb: BodyId) -> usize {
    let Some(b) = p.body(cb) else {
        return usize::MAX;
    };
    b.params
        .iter()
        .skip(1)
        .filter(|l| {
            b.locals
                .get(l.index())
                .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty))
        })
        .count()
}

/// [`uses_at`], and `Some` with no use if the local has none.
fn uses_in(p: &Program, m: BodyId, l: LocalId, depth: usize) -> Option<Vec<(BlockId, Use)>> {
    uses_from(p, m, l, depth, false)
}

/// [`uses_in`]. If `alias` is true, local `l` is a user local whose one
/// write is a copy of the closure local (`let d = c`, issue #205): that write
/// is not a use, and the uses of `l` are uses of the closure.
fn uses_from(
    p: &Program,
    m: BodyId,
    l: LocalId,
    depth: usize,
    alias: bool,
) -> Option<Vec<(BlockId, Use)>> {
    let b = p.body(m)?;
    let mut found: Vec<(BlockId, Use)> = Vec::new();
    let mut copies: Vec<LocalId> = Vec::new();
    let mut aliases: Vec<LocalId> = Vec::new();
    for (bi, blk) in b.blocks.iter().enumerate() {
        for st in &blk.stmts {
            match &st.kind {
                StmtKind::Live(_) | StmtKind::Dead(_) => {}
                StmtKind::Drop(q) if q.local == l && q.is_local() => {}
                StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(_), _))
                    if q.local == l && depth == 0 => {}
                // The one write of the callee temporary (the copy).
                StmtKind::Assign(q, Rvalue::Use(_))
                    if q.local == l && q.is_local() && (depth > 0 || alias) => {}
                // The site copy of a call names the callee temporary and does
                // not read it (issue #175).
                StmtKind::Mention(q) if q.local == l && q.is_local() && depth > 0 => {}
                StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o)))
                    if o.local == l
                        && o.is_local()
                        && q.is_local()
                        && q.local != l
                        && depth == 0
                        && b.locals.get(q.local.index()).is_some_and(|d| {
                            matches!(
                                d.kind,
                                LocalKind::Temp(
                                    weft_ir::TempKind::Callee | weft_ir::TempKind::Operand
                                )
                            )
                        }) =>
                {
                    copies.push(q.local);
                }
                // A copy into a user local (`let d = c`, issue #205): the
                // uses of that local are uses of the closure.
                StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o)))
                    if o.local == l
                        && o.is_local()
                        && q.is_local()
                        && q.local != l
                        && depth == 0
                        && b.locals
                            .get(q.local.index())
                            .is_some_and(|d| d.kind == LocalKind::User) =>
                {
                    aliases.push(q.local);
                }
                _ => {
                    let mut ps = Vec::new();
                    super::instantiate::stmt_places_of(st, &mut ps);
                    if ps.iter().any(|q| q.local == l) {
                        return None;
                    }
                }
            }
        }
        let t = &blk.term.kind;
        if let TermKind::ScopeWait { orphans, .. } = t {
            if orphans.contains(&l) {
                return None;
            }
        }
        let mut ps = Vec::new();
        super::instantiate::term_places_of(t, &mut ps);
        if !ps.iter().any(|q| q.local == l) {
            continue;
        }
        let whole = |o: &Operand| o.place().is_some_and(|q| q.local == l && q.is_local());
        let names = |o: &Operand| o.place().is_some_and(|q| q.local == l);
        let TermKind::Call { callee, args, .. } = t else {
            return None;
        };
        if t.dest().is_some_and(|q| q.local == l) {
            return None;
        }
        let in_callee = matches!(callee, Callee::Value(o) if names(o));
        let callee_whole = matches!(callee, Callee::Value(o) if whole(o));
        let arg_count = args.iter().filter(|o| names(o)).count();
        let arg_whole = args.iter().filter(|o| whole(o)).count();
        let how = match (in_callee, arg_count) {
            (true, 0) if callee_whole => Use::Callee,
            (false, 1) if arg_whole == 1 => Use::Arg,
            _ => return None,
        };
        found.push((BlockId(u32::try_from(bi).unwrap_or(u32::MAX)), how));
    }
    for a in aliases {
        if !one_write(b, a) || upvar_names(p, m, a) || region_names(p, m, a) {
            return None;
        }
        found.extend(uses_from(p, m, a, 0, true)?);
    }
    for t in copies {
        // The temporary has one write: the copy.
        let writes = b
            .blocks
            .iter()
            .flat_map(|blk| blk.stmts.iter())
            .filter(|st| matches!(&st.kind, StmtKind::Assign(q, _) if q.local == t))
            .count();
        let term_writes = b
            .blocks
            .iter()
            .any(|blk| blk.term.kind.dest().is_some_and(|q| q.local == t));
        if writes != 1 || term_writes || upvar_names(p, m, t) || region_names(p, m, t) {
            return None;
        }
        // A copy into an operand temporary is one argument of a call
        // (`let c = |x| ..; mid(c, || ..)`, #78 item 2); a copy into a
        // callee temporary is the callee.
        let operand = b
            .locals
            .get(t.index())
            .is_some_and(|d| d.kind == LocalKind::Temp(weft_ir::TempKind::Operand));
        // A callee temporary with no use: the site copies of issue #175
        // put the code of the closure at its call, and no code runs the
        // copy.
        let one = match uses_in(p, m, t, depth + 1)?.as_slice() {
            [] if !operand => continue,
            [one] => *one,
            _ => return None,
        };
        if operand && one.1 != Use::Arg {
            return None;
        }
        found.push(one);
    }
    Some(found)
}

/// True if local `l` of body `b` has one write, by a statement.
fn one_write(b: &weft_ir::Body, l: LocalId) -> bool {
    let writes = b
        .blocks
        .iter()
        .flat_map(|blk| blk.stmts.iter())
        .filter(|st| matches!(&st.kind, StmtKind::Assign(q, _) if q.local == l))
        .count();
    writes == 1
        && !b
            .blocks
            .iter()
            .any(|blk| blk.term.kind.dest().is_some_and(|q| q.local == l))
}

thread_local! {
    /// The mutation [`NoParamSeed`] is on.
    static NO_PARAM_SEED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A mutation for the tests of the fact oracle (stage RCODE-P1).
///
/// While the value lives, [`sites`] gives no closure. The instantiated facts
/// of a closure body then have no parameter seeds, as on main before P1, and
/// the check A3 of the fact oracle must fail at the run node of a parameter
/// whose value makes an access.
#[derive(Debug)]
pub struct NoParamSeed {
    old: bool,
}

impl NoParamSeed {
    /// Turns the mutation on until the value drops.
    #[must_use]
    pub fn enter() -> Self {
        Self {
            old: NO_PARAM_SEED.with(|c| c.replace(true)),
        }
    }
}

impl Drop for NoParamSeed {
    fn drop(&mut self) {
        NO_PARAM_SEED.with(|c| c.set(self.old));
    }
}

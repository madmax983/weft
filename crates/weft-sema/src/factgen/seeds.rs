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
//! - S-via: the closure has no captures, and the only use of its local is one
//!   argument of one call. Then the values of the maker do not go into its
//!   body, and the callee gives it the values of its `Run::via` entries.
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
    /// argument (issue #169). The seed holds only if each such function
    /// keeps the value nowhere (`analysis::transfer`, `keeps_nowhere`).
    pub given: BTreeMap<ClosureId, Vec<(FnId, u32)>>,
    /// S-via: the closures with no captures whose one use is one argument of
    /// one call.
    pub via: BTreeSet<ClosureId>,
}

impl Sites {
    /// The closures that can get a seed.
    pub fn all(&self) -> BTreeSet<ClosureId> {
        self.direct
            .keys()
            .copied()
            .chain(self.via.iter().copied())
            .collect()
    }
}

/// The closures of the bodies `comp` that get parameter seeds. `entry` is
/// the body of the function: an S-direct closure has its maker there (or in
/// a body that splices into it).
pub fn sites(p: &Program, comp: &[BodyId], entry: BodyId) -> Sites {
    let mut out = Sites::default();
    if NO_PARAM_SEED.with(std::cell::Cell::get) {
        return out;
    }
    for &cb in comp {
        let Some((c, d)) = p.closure_of(cb) else {
            continue;
        };
        let Some(l) = literal_local(p, d.maker, c) else {
            continue;
        };
        if upvar_names(p, d.maker, l) || region_names(p, d.maker, l) {
            continue;
        }
        let Some((block, how)) = one_use(p, d.maker, l) else {
            continue;
        };
        match how {
            Use::Callee if maker_ok(p, comp, entry, d.maker) && !rebound_capture(p, d) => {
                if let Some(given) = plain(p, cb) {
                    out.direct.insert(c, (d.maker, block));
                    if !given.is_empty() {
                        out.given.insert(c, given);
                    }
                }
            }
            Use::Arg if d.captures.is_empty() => {
                out.via.insert(c);
            }
            _ => {}
        }
    }
    out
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
fn plain(p: &Program, cb: BodyId) -> Option<Vec<(FnId, u32)>> {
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

/// True if body `b` performs nothing itself, and each closure that it makes
/// stays in the run of the body ([`stays`]). `given` gets the calls of
/// function items that get such a closure.
fn plain_code(p: &Program, b: BodyId, given: &mut Vec<(FnId, u32)>) -> bool {
    let Some(body) = p.body(b) else {
        return false;
    };
    body.blocks.iter().all(|blk| {
        !matches!(blk.term.kind, TermKind::Perform { .. })
            && blk.stmts.iter().all(|st| match &st.kind {
                StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(_), _)) => {
                    q.is_local() && stays(p, b, q.local, 0, given)
                }
                _ => true,
            })
    })
}

/// True if the closure value in local `l` of body `b` runs only in the run
/// of `b` (issue #160): the literal is the one write of the local, no other
/// body names the local, and each use of it is the callee of a call, or the
/// task of a spawn on the scope of `b` itself (a scope body: its tasks end
/// before `b` ends) that keeps no handle, or one argument of a call of a
/// function item (issue #169: `given` gets the function and the index of
/// the argument, and the analysis checks that the function keeps the value
/// nowhere). A copy of the local into a temporary that is written one time
/// counts as its uses. Each other use (a move into a place, an argument of a
/// function value, a capture, a result) can keep the value past the run, so
/// it does not stay.
fn stays(p: &Program, b: BodyId, l: LocalId, depth: usize, given: &mut Vec<(FnId, u32)>) -> bool {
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
                    let first = match rv {
                        Rvalue::Aggregate(AggKind::Closure(_), _) => depth == 0,
                        Rvalue::Use(_) => depth > 0,
                        _ => false,
                    };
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
                        && body
                            .locals
                            .get(q.local.index())
                            .is_some_and(|d| matches!(d.kind, LocalKind::Temp(_))) =>
                {
                    if !stays(p, b, q.local, depth + 1, given) {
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
        if t.dest().is_some_and(|q| q.local == l) {
            return false;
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
        let names = |o: &Operand| o.place().is_some_and(|q| q.local == l);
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
                        given.push((*f, u32::try_from(*i).unwrap_or(u32::MAX)));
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
    writes == 1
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
fn rebound_capture(p: &Program, d: &weft_ir::ClosureDecl) -> bool {
    let Some(b) = p.body(d.maker) else {
        return true;
    };
    d.captures.iter().any(|cap| {
        let l = cap.source.local;
        let Some(kind) = b.locals.get(l.index()).map(|x| x.kind) else {
            return true;
        };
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
/// use of that temporary.
fn one_use(p: &Program, m: BodyId, l: LocalId) -> Option<(BlockId, Use)> {
    one_use_at(p, m, l, 0)
}

/// [`one_use`] at depth `depth` of the copies.
fn one_use_at(p: &Program, m: BodyId, l: LocalId, depth: usize) -> Option<(BlockId, Use)> {
    let b = p.body(m)?;
    let mut found: Option<(BlockId, Use)> = None;
    let mut copy: Option<LocalId> = None;
    for (bi, blk) in b.blocks.iter().enumerate() {
        for st in &blk.stmts {
            match &st.kind {
                StmtKind::Live(_) | StmtKind::Dead(_) => {}
                StmtKind::Drop(q) if q.local == l && q.is_local() => {}
                StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(_), _))
                    if q.local == l && depth == 0 => {}
                // The one write of the callee temporary (the copy).
                StmtKind::Assign(q, Rvalue::Use(_))
                    if q.local == l && q.is_local() && depth > 0 => {}
                StmtKind::Assign(q, Rvalue::Use(Operand::Copy(o) | Operand::Move(o)))
                    if o.local == l
                        && o.is_local()
                        && q.is_local()
                        && q.local != l
                        && depth == 0
                        && b.locals.get(q.local.index()).is_some_and(|d| {
                            d.kind == LocalKind::Temp(weft_ir::TempKind::Callee)
                        }) =>
                {
                    if copy.is_some() {
                        return None;
                    }
                    copy = Some(q.local);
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
        if found.is_some() {
            return None;
        }
        found = Some((BlockId(u32::try_from(bi).unwrap_or(u32::MAX)), how));
    }
    match (found, copy) {
        (Some(_), Some(_)) => None,
        (None, Some(t)) => {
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
            one_use_at(p, m, t, depth + 1)
        }
        (f, None) => f,
    }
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

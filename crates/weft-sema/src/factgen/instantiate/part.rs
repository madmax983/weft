//! The value set of a part of a local (plan stage R0z Z6 Part C,
//! `docs/ir.md` 6.1).
//!
//! A run `c = copy l.path; c()` reads its closure out of a field of a local
//! `l`. A write through a reference `(*r).path = v`, where the one value of
//! `r` is `&l`, can give that field a closure too (the copy of a callee as
//! `put_fns(b: &Bx, f)` has this form at its call). The walk of plan stage
//! R0z Z6 (`Inst::walk_set`) refuses such a local: it has a borrow, and the
//! field has more than one value.
//!
//! [`Inst::part_set`] gives the value set of the part cell `(l, path)`: each
//! closure that a write of `l`, of `l.path`, or of `(*r).path` can put there.
//! The set does not use the order of the writes, and it claims no kill. The
//! run then gets the dispatch of Z6. The analysis checks the set again at
//! the first test of the dispatch, and an arm that the analysis finds dead
//! is not full facts (`factgen::DISPATCH_MISS`).
//!
//! The step is on only in the view of [`super::instantiate_part`]. The fact
//! generator takes that view only for a program whose facts with the copies
//! of [`super::instantiate`] are not full, and only if the facts of the view
//! are full (`factgen::part_or`).

use std::collections::BTreeSet;

use weft_ir::{
    AggKind, BlockId, Body, BodyId, Callee, CapArgs, CapOperand, ClosureId, DerefKind, LocalId,
    LocalKind, Operand, Place, Program, Proj, Rvalue, Stmt, StmtKind, TermKind,
};

use super::{
    agg_operand, body_writes_but, cell_of, inner_bodies, ret_closure, risky_op, stmt_places,
    term_moves, term_places, Inst, Leaf, Link, Source, Walk,
};

/// The refusal `why` of a part cell or of its dispatch (plan stage R0z Z6
/// Part C): `None`. With `WEFT_INST_DEBUG` set, the name goes to the error
/// output, so that a probe can show which rule refuses it.
pub(super) fn refuse<T>(why: &str) -> Option<T> {
    if std::env::var_os("WEFT_INST_DEBUG").is_some() {
        eprintln!("part view: refusal {why}");
    }
    None
}

/// How a place of the local of a part cell meets the path of the cell.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Meet {
    /// The place is the cell.
    Same,
    /// The place and the cell are two fields of one aggregate: a write of the
    /// place does not change the cell.
    Apart,
    /// Each other form: a part around the cell, a variant, a pointer, an
    /// element.
    Other,
}

/// How the steps `q` of a place of the local meet the path `path` of a part
/// cell.
fn meet(q: &[Proj], path: &[Proj]) -> Meet {
    for (a, b) in q.iter().zip(path) {
        match (a, b) {
            (Proj::Field(x), Proj::Field(y)) if x == y => {}
            (Proj::Field(_), Proj::Field(_)) => return Meet::Apart,
            _ => return Meet::Other,
        }
    }
    if q.len() == path.len() {
        Meet::Same
    } else {
        Meet::Other
    }
}

/// True if the rvalue `rv` of a statement of the owner of a part cell only
/// reads the local `lo` of the cell: it names no reference local of `refs`,
/// it does not move or borrow `lo` (or a part of it), it makes no iterator
/// over it, and it is not a closure that captures it.
fn reads_only(rv: &Rvalue, lo: LocalId, refs: &BTreeSet<LocalId>) -> bool {
    let named = |q: &Place| q.local == lo || refs.contains(&q.local);
    let op_ok = |o: &Operand| match o {
        Operand::Move(q) => !named(q),
        Operand::Copy(q) => !refs.contains(&q.local),
        Operand::Const(_) => true,
    };
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => op_ok(o),
        Rvalue::Binary(_, _, a, c) | Rvalue::Iter(weft_ir::IterSource::Range(a, c)) => {
            op_ok(a) && op_ok(c)
        }
        Rvalue::Aggregate(AggKind::Closure(_), ops) => {
            !ops.iter().any(|o| o.place().is_some_and(named))
        }
        Rvalue::Aggregate(_, ops) | Rvalue::Concat(ops) => ops.iter().all(op_ok),
        Rvalue::Ref(q) | Rvalue::Iter(weft_ir::IterSource::Elems(q)) => !named(q),
        Rvalue::Len(q) | Rvalue::Discriminant(q) | Rvalue::ClosureIs(q, _) => {
            !refs.contains(&q.local)
        }
    }
}

/// The reference locals of the part cell of local `lo` of body `ob`
/// (R-PC-REF): each local that gets `&lo` (the whole local), and each local
/// that gets a whole `move` or `copy` of such a local. Each one is a variable
/// or a temporary with exactly one whole write (that statement), and no
/// `drop`, `uninit` or `consume`. `None` if a reference local breaks a rule.
fn ref_locals(ob: &Body, lo: LocalId) -> Option<BTreeSet<LocalId>> {
    let whole = Place::local(lo);
    let mut refs: BTreeSet<LocalId> = BTreeSet::new();
    loop {
        let mut grew = false;
        for st in ob.blocks.iter().flat_map(|blk| &blk.stmts) {
            let StmtKind::Assign(q, rv) = &st.kind else {
                continue;
            };
            if !q.is_local() || refs.contains(&q.local) {
                continue;
            }
            let from = match rv {
                Rvalue::Ref(r) => *r == whole,
                Rvalue::Use(Operand::Move(s) | Operand::Copy(s)) => {
                    s.is_local() && refs.contains(&s.local)
                }
                _ => false,
            };
            if !from {
                continue;
            }
            if !matches!(
                ob.local_kind(q.local),
                Some(LocalKind::User | LocalKind::Temp(_))
            ) {
                return None;
            }
            refs.insert(q.local);
            grew = true;
        }
        if !grew {
            break;
        }
    }
    for &r in &refs {
        let mut writes = 0usize;
        for st in ob.blocks.iter().flat_map(|blk| &blk.stmts) {
            match &st.kind {
                StmtKind::Assign(q, _) if *q == Place::local(r) => writes += 1,
                StmtKind::Drop(q) | StmtKind::Uninit(q) | StmtKind::Consume(q) if q.local == r => {
                    return None;
                }
                _ => {}
            }
        }
        if writes != 1 {
            return None;
        }
    }
    Some(refs)
}

impl Inst<'_> {
    /// True if `rv` reads a part cell (plan stage R0z Z6 Part C): the step
    /// is on, and `rv` is `copy l.path` with a path of fields.
    pub(super) fn part_read(&self, rv: &Rvalue) -> bool {
        self.part
            && matches!(rv, Rvalue::Use(Operand::Copy(t))
                if !t.proj.is_empty() && t.proj.iter().all(|x| matches!(x, Proj::Field(_))))
    }

    /// The leaves of the value set of the part cell that statement `st` of
    /// body `x` reads into a cell of the walk (`dest = copy l.path`, plan
    /// stage R0z Z6 Part C): each closure that the part `l.path` can hold.
    /// `None` if a rule refuses the cell; then the walk refuses its run.
    ///
    /// The rules (each one keeps the fallback of the program):
    ///
    /// - R-PC-PATH: the read is a `copy`, the path has only fields, and the
    ///   value is a function value.
    /// - R-PC-OWNER: `l`, through upvar locals, is a variable or a temporary
    ///   of a body `o` (the owner). A parameter has a value of a caller.
    /// - R-PC-WHOLE: a whole write of the local in `o` is an aggregate (a
    ///   struct or a tuple) whose operand at the path has an exact way to a
    ///   closure that the program makes, or the result of a call of a
    ///   function item that gives back one closure at the path
    ///   ([`ret_closure`]: a call leaf).
    /// - R-PC-PART: a write `l.q = v` in `o` with `q` the path is a leaf; with
    ///   `q` another field it is no write of the cell; each other `q` refuses.
    /// - R-PC-REF: a borrow of the whole local gives a reference local
    ///   ([`ref_locals`]). A reference local is used only as `Live`, `Dead`, a
    ///   whole `move` or `copy` into the next reference local, and the base
    ///   of the target of a write `(*r).q = v` (with the rule of R-PC-PART
    ///   for `q`). No terminator and no body inside `o` names it. A borrow of
    ///   another field of the local is no use; each other borrow refuses.
    /// - R-PC-NESTED: no body inside `o` writes, moves or borrows the local.
    /// - R-PC-KEPT: no closure captures the local or a part of it.
    /// - R-PC-MOVE: no statement or terminator of `o` moves the local, ends
    ///   its value, or makes an iterator over it. A terminator names it only
    ///   as a copy operand of a call, a `switch` or an `assert`.
    /// - R-PC-TRIGGER: one leaf at least is a write through a reference.
    ///   Without it the refusals of plan stage R0z Z6 stay (a field with two
    ///   aggregate values, a direct second write).
    ///
    /// The value of each leaf has the bodies and the steps of the cell: the
    /// local, its upvar locals, each reference local ([`Link::Ref`]) and the
    /// terminator of each call leaf ([`Link::Other`]).
    pub(super) fn part_set(&self, x: BodyId, st: &Stmt, depth: usize) -> Option<Vec<Leaf>> {
        if depth > 4 {
            return refuse("R-PC-DEPTH");
        }
        let StmtKind::Assign(dest, rv) = &st.kind else {
            return refuse("R-PC-PATH");
        };
        let Rvalue::Use(Operand::Copy(t)) = rv else {
            return refuse("R-PC-PATH");
        };
        // The value is a function value: the type of the cell that gets it.
        let dest_ty = self.p.body(x)?.local(dest.local)?.ty;
        let is_fn = matches!(self.tys.try_get(dest_ty), Some(weft_ir::Ty::Fn(_)));
        if !self.part_read(rv) || !dest.is_local() || !is_fn {
            return refuse("R-PC-PATH");
        }
        let path = t.proj.as_slice();
        // The owner of the local, through upvar locals.
        let (mut o, mut lo) = (x, t.local);
        let mut bodies = vec![x];
        let mut chain = vec![Link::Local(x, t.local)];
        for _ in 0..32 {
            let body = self.p.body(o)?;
            match body.local_kind(lo)? {
                LocalKind::Upvar(s) if body.kind.has_upvars() => {
                    o = body.parent?;
                    lo = s;
                    bodies.push(o);
                    chain.push(Link::Local(o, lo));
                }
                LocalKind::User | LocalKind::Temp(_) => break,
                _ => return refuse("R-PC-OWNER"),
            }
        }
        let ob = self.p.body(o)?;
        if !matches!(
            ob.local_kind(lo),
            Some(LocalKind::User | LocalKind::Temp(_))
        ) {
            return refuse("R-PC-OWNER");
        }
        let Some(refs) = ref_locals(ob, lo) else {
            return refuse("R-PC-REF");
        };
        let mut leaves: Vec<Leaf> = Vec::new();
        let mut calls: Vec<(BlockId, weft_ir::FnId, ClosureId)> = Vec::new();
        let mut by_ref = false;
        for (bi, blk) in ob.blocks.iter().enumerate() {
            let id = BlockId(u32::try_from(bi).ok()?);
            for (si, s) in blk.stmts.iter().enumerate() {
                match part_stmt(lo, path, &refs, s) {
                    Err(why) => return refuse(why),
                    Ok(PartStmt::Quiet) => {}
                    Ok(PartStmt::Leaf(op, through)) => {
                        let Some(leaf) = self.part_leaf(o, id, si, op) else {
                            return refuse("R-PC-WHOLE (a value with no exact way)");
                        };
                        leaves.push(leaf);
                        by_ref |= through;
                    }
                }
            }
            let term = &blk.term.kind;
            let mut ps = Vec::new();
            term_places(term, &mut ps);
            if ps.iter().any(|q| refs.contains(&q.local)) {
                return refuse("R-PC-REF (a terminator)");
            }
            if let Some(d) = term.dest().filter(|d| d.local == lo) {
                // The result of a call of a function item, whole: a call leaf.
                let TermKind::Call {
                    callee: Callee::Fn(f, ts),
                    caps: CapArgs::Lexical(_),
                    args,
                    ..
                } = term
                else {
                    return refuse("R-PC-WHOLE (a terminator)");
                };
                let names = args
                    .iter()
                    .any(|a| a.place().is_some_and(|q| q.local == lo));
                if !d.proj.is_empty() || !ts.is_empty() || names || self.needs.recursive(*f) {
                    return refuse("R-PC-WHOLE (a call)");
                }
                let Some(c) = ret_closure(&self.p, *f, path) else {
                    return refuse("R-PC-WHOLE (a call)");
                };
                calls.push((id, *f, c));
                continue;
            }
            if ps.iter().any(|q| q.local == lo) {
                let reads = matches!(
                    term,
                    TermKind::Call { .. } | TermKind::Switch { .. } | TermKind::Assert { .. }
                );
                if !reads || term_moves(term, lo) {
                    return refuse("R-PC-MOVE (a terminator)");
                }
            }
        }
        // The bodies inside the owner: no write, move or borrow of the local,
        // and no name of a reference local.
        for y in inner_bodies(&self.p, o) {
            let yb = self.p.body(y)?;
            let names_ref = yb
                .locals
                .iter()
                .any(|d| matches!(d.kind, LocalKind::Upvar(s) if yb.parent == Some(o) && refs.contains(&s)));
            if names_ref
                || body_writes_but(yb, y, &self.run_moves)
                    .iter()
                    .any(|q| cell_of(&self.p, y, q) == Some((o, lo)))
            {
                return refuse("R-PC-NESTED");
            }
        }
        // No closure captures the local, a part of it, or a reference local.
        let captured = self.p.closures.iter().any(|d| {
            d.captures.iter().any(|c| {
                cell_of(&self.p, d.maker, &c.source) == Some((o, lo))
                    || (d.maker == o && refs.contains(&c.source.local))
            })
        });
        if captured {
            return refuse("R-PC-KEPT");
        }
        if !by_ref {
            return refuse("R-PC-TRIGGER");
        }
        chain.extend(refs.iter().map(|&r| Link::Ref(o, r)));
        chain.extend(calls.iter().map(|&(k, _, _)| Link::Other(o, k)));
        for leaf in &mut leaves {
            for &y in &bodies {
                if !leaf.walk.bodies.contains(&y) {
                    leaf.walk.bodies.push(y);
                }
            }
            leaf.walk.chain.extend(chain.iter().copied());
        }
        for (k, f, c) in calls {
            leaves.push(Leaf {
                walk: Walk {
                    source: Source::Call {
                        body: o,
                        blk: k,
                        callee: f,
                        closure: c,
                    },
                    bodies: bodies.clone(),
                    jumped: false,
                    chain: chain.clone(),
                    slot: None,
                },
                write: (o, k, usize::MAX),
            });
        }
        Some(leaves)
    }

    /// The leaf of a write of a part cell at statement `si` of block `blk`
    /// of the owner `o` with the value `op`: a whole `move` or `copy` of a
    /// local with an exact way to a closure that the program makes.
    fn part_leaf(&self, o: BodyId, blk: BlockId, si: usize, op: &Operand) -> Option<Leaf> {
        let (s, except) = match op {
            Operand::Move(s) => (s, Some((blk, si))),
            Operand::Copy(s) => (s, None),
            Operand::Const(_) => return None,
        };
        if !s.is_local() {
            return None;
        }
        let walk = self.walk_from(o, s.local, except)?;
        matches!(walk.source, Source::Made { .. }).then_some(Leaf {
            walk,
            write: (o, blk, si),
        })
    }

    /// True if closure `c` can be the plain arm of a call leaf (R-PC-CALLARM,
    /// plan stage R0z Z6 Part C): it has no capture, it is not `once`, and
    /// its code (its body and the bodies inside it) uses no handler: no
    /// perform, no `resume`, no handler, no task or scope terminator, no call
    /// of a function value, and no call of a function item that can perform.
    ///
    /// One closure id can come from two calls of its maker under two handler
    /// environments (the form `h1` of the review of Z6). A closure with no
    /// capture that uses no handler runs the same under each one, and it
    /// changes no place of the site.
    pub(super) fn call_arm_ok(&self, c: ClosureId) -> bool {
        let Some(d) = self.p.closures.get(c.index()) else {
            return false;
        };
        if d.once || !d.captures.is_empty() {
            return false;
        }
        std::iter::once(d.body)
            .chain(inner_bodies(&self.p, d.body))
            .all(|y| {
                self.p.body(y).is_some_and(|yb| {
                    yb.blocks.iter().all(|blk| match &blk.term.kind {
                        TermKind::Call {
                            callee: Callee::Fn(g, _),
                            ..
                        } => {
                            let empty = |m: &std::collections::BTreeMap<_, BTreeSet<_>>| {
                                m.get(g).is_none_or(BTreeSet::is_empty)
                            };
                            !self.needs.unknown.contains(g)
                                && empty(&self.needs.row)
                                && empty(&self.needs.any)
                        }
                        TermKind::Goto(_)
                        | TermKind::Switch { .. }
                        | TermKind::Assert { .. }
                        | TermKind::IterNext { .. }
                        | TermKind::Return
                        | TermKind::UnwindExit
                        | TermKind::Unreachable => true,
                        _ => false,
                    })
                })
            })
    }

    /// True if the closures `cs` can be a plain arm of the group of the
    /// leaves `ls` (R-PC-PLAIN, plan stage R0z Z6 Part C). If a leaf comes
    /// from a part cell, each closure has no capture, or its origin closure
    /// ([`Inst::origin`]) is made in the function of the owner of the cell.
    ///
    /// The old pipeline joins the values of a field for a closure that the
    /// function of the owner makes, so a plain arm of such a closure gives
    /// the result of the old pipeline. A closure of a callee with a capture
    /// can change a place of the site where the old pipeline sees nothing
    /// (the review of the stage, `fp1`).
    pub(super) fn part_plain_ok(&self, ls: &[Leaf], cs: &[ClosureId]) -> bool {
        let Some(o) = ls
            .iter()
            .flat_map(|x| x.walk.chain.iter())
            .find_map(|y| match y {
                Link::Ref(b, _) => Some(*b),
                _ => None,
            })
        else {
            return true;
        };
        let own = super::fn_of(&self.p, o);
        cs.iter().all(|&c| {
            self.p.closures.get(c.index()).is_some_and(|d| {
                let o0 = self.origin.get(&c).copied().unwrap_or(c);
                d.captures.is_empty()
                    || (own.is_some()
                        && self
                            .orig
                            .closures
                            .get(o0.index())
                            .and_then(|od| super::fn_of(self.orig, od.maker))
                            == own)
            })
        })
    }

    /// True if the code of closure `c` (its body and the bodies inside it)
    /// gives a function value or a reference to an operation through a
    /// captured capability (R-PC-NEED, the test of `Inst::weak_arg`): its run
    /// has no full facts without a copy of its body.
    pub(super) fn gives_through_cap(&self, c: ClosureId) -> bool {
        let Some(d) = self.p.closures.get(c.index()) else {
            return false;
        };
        std::iter::once(d.body)
            .chain(inner_bodies(&self.p, d.body))
            .filter_map(|y| self.p.body(y))
            .any(|yb| {
                yb.blocks.iter().any(|blk| match &blk.term.kind {
                    TermKind::Perform {
                        cap: CapOperand::Local(q),
                        op,
                        ..
                    } => weft_ir::print::cap_effect(&self.p, &self.tys, yb, q)
                        .is_some_and(|e| risky_op(&self.tys, e, *op).0),
                    _ => false,
                })
            })
    }
}

/// What statement `s` of the owner of the part cell `(lo, path)` does to
/// the cell (`Inst::part_set`), or the name of the rule that refuses it.
fn part_stmt<'s>(
    lo: LocalId,
    path: &[Proj],
    refs: &BTreeSet<LocalId>,
    s: &'s Stmt,
) -> Result<PartStmt<'s>, &'static str> {
    let quiet = |ok: bool, why: &'static str| if ok { Ok(PartStmt::Quiet) } else { Err(why) };
    let (q, rv) = match &s.kind {
        StmtKind::Live(_) | StmtKind::Dead(_) => return Ok(PartStmt::Quiet),
        StmtKind::Assign(q, rv) => (q, rv),
        other => {
            // No other statement names a reference local, ends the value
            // of the local or moves it.
            let mut ps = Vec::new();
            stmt_places(s, &mut ps);
            let ends = matches!(other,
                StmtKind::Drop(q) | StmtKind::Uninit(q) | StmtKind::Consume(q) if q.local == lo);
            let moves = match other {
                StmtKind::Print(ops) => ops
                    .iter()
                    .any(|x| matches!(x, Operand::Move(q) if q.local == lo)),
                StmtKind::Bounds(_, x) => matches!(x, Operand::Move(q) if q.local == lo),
                _ => false,
            };
            if ps.iter().any(|q| refs.contains(&q.local)) {
                return Err("R-PC-REF (a statement)");
            }
            return quiet(!ends && !moves, "R-PC-MOVE");
        }
    };
    // The value of a write of the cell: a whole operand.
    let leaf = |through: bool| match rv {
        Rvalue::Use(op) => Ok(PartStmt::Leaf(op, through)),
        _ => Err("R-PC-PART (a value that is not an operand)"),
    };
    if q.local == lo {
        if q.proj.is_empty() {
            // A whole write: an aggregate whose operand at the path is the
            // value, and that names the cell in no operand.
            let Rvalue::Aggregate(kind @ (AggKind::Struct(_) | AggKind::Tuple), ops) = rv else {
                return Err("R-PC-WHOLE");
            };
            let names = ops.iter().any(|x| {
                x.place()
                    .is_some_and(|p| p.local == lo || refs.contains(&p.local))
            });
            let Some((op, rest)) = agg_operand(kind, ops, path) else {
                return Err("R-PC-WHOLE");
            };
            return if !names && rest.is_empty() {
                Ok(PartStmt::Leaf(op, false))
            } else {
                Err("R-PC-WHOLE")
            };
        }
        return match meet(&q.proj, path) {
            Meet::Same => leaf(false),
            Meet::Apart => quiet(reads_only(rv, lo, refs), "R-PC-MOVE"),
            Meet::Other => Err("R-PC-PART"),
        };
    }
    if refs.contains(&q.local) {
        // The one whole write of a reference local ([`ref_locals`]).
        if q.proj.is_empty() {
            return Ok(PartStmt::Quiet);
        }
        let [Proj::Deref(DerefKind::Ref), rest @ ..] = q.proj.as_slice() else {
            return Err("R-PC-REF");
        };
        return match meet(rest, path) {
            Meet::Same => leaf(true),
            Meet::Apart => quiet(reads_only(rv, lo, refs), "R-PC-MOVE"),
            Meet::Other => Err("R-PC-PART"),
        };
    }
    // A borrow of another field of the local is no use of the cell.
    if let Rvalue::Ref(r) = rv {
        if r.local == lo {
            return quiet(meet(&r.proj, path) == Meet::Apart, "R-PC-REF");
        }
    }
    quiet(reads_only(rv, lo, refs), "R-PC-MOVE")
}

/// What a statement of the owner does to a part cell (`Inst::part_stmt`).
enum PartStmt<'s> {
    /// The statement does not change the cell.
    Quiet,
    /// The statement writes the cell with the operand; the flag is true for
    /// a write through a reference.
    Leaf(&'s Operand, bool),
}

/// The reference names of the ways `chain` of a closure value
/// ([`Link::Ref`]) for `sole_runs`: the reference locals, and each upvar
/// local that names one of them.
pub(super) struct RefNames {
    /// The reference locals of the chain.
    direct: BTreeSet<(BodyId, LocalId)>,
    /// The reference locals and each upvar local that names one.
    all: BTreeSet<(BodyId, LocalId)>,
}

impl RefNames {
    /// The reference names of `chain` in program `p`.
    pub(super) fn of(p: &Program, chain: &BTreeSet<Link>) -> Self {
        let direct: BTreeSet<(BodyId, LocalId)> = chain
            .iter()
            .filter_map(|x| match x {
                Link::Ref(b, l) => Some((*b, *l)),
                _ => None,
            })
            .collect();
        let mut all = direct.clone();
        while !direct.is_empty() {
            let mut grew = false;
            for (bi, b) in p.bodies.iter().enumerate() {
                let id = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
                let Some(parent) = b.parent else { continue };
                for (li, d) in b.locals.iter().enumerate() {
                    if let LocalKind::Upvar(s) = d.kind {
                        let me = (id, LocalId(u32::try_from(li).unwrap_or(u32::MAX)));
                        if all.contains(&(parent, s)) && all.insert(me) {
                            grew = true;
                        }
                    }
                }
            }
            if !grew {
                break;
            }
        }
        Self { direct, all }
    }

    /// True if a place of `ps` of body `id` names a reference name.
    fn names(&self, id: BodyId, ps: &[Place]) -> bool {
        !self.all.is_empty() && ps.iter().any(|q| self.all.contains(&(id, q.local)))
    }

    /// The rule of `sole_runs` for statement `st` of body `id` if it names a
    /// reference name (plan stage R0z Z6 Part C): `Some(true)` if the
    /// statement is a step of the way, `Some(false)` if it is another use (the
    /// closure is not `sole`), `None` if it names no reference name.
    ///
    /// The steps: `Live(t)`, `Dead(t)`; `t = &l` with `l` a whole local of
    /// the way (`locals`); `t = move t2` or `t = copy t2` with `t2` a
    /// reference local; `(*t).fields = v` with `v` a constant, a whole local
    /// of the way, or a place that names no name of the way (`named`) and no
    /// reference name. Each form holds for each name of the statement: a
    /// statement with a reference name in another position is a use. So a
    /// reference local points only at a whole local of the way, and a write
    /// through it puts a value of the way into a local of the way.
    pub(super) fn stmt(
        &self,
        locals: &BTreeSet<(BodyId, LocalId)>,
        id: BodyId,
        st: &Stmt,
        named: &mut dyn FnMut(BodyId, &Place) -> bool,
    ) -> Option<bool> {
        let mut ps = Vec::new();
        stmt_places(st, &mut ps);
        if !self.names(id, &ps) {
            return None;
        }
        let direct = |l: LocalId| self.direct.contains(&(id, l));
        let way = |q: &Place| q.is_local() && locals.contains(&(id, q.local));
        Some(match &st.kind {
            StmtKind::Live(l) | StmtKind::Dead(l) => direct(*l),
            StmtKind::Assign(q, Rvalue::Ref(r)) => q.is_local() && direct(q.local) && way(r),
            StmtKind::Assign(q, Rvalue::Use(Operand::Move(s) | Operand::Copy(s)))
                if q.is_local() =>
            {
                direct(q.local) && s.is_local() && direct(s.local)
            }
            StmtKind::Assign(q, Rvalue::Use(o)) => {
                let through = direct(q.local)
                    && matches!(q.proj.as_slice(),
                        [Proj::Deref(DerefKind::Ref), rest @ ..]
                            if !rest.is_empty()
                                && rest.iter().all(|x| matches!(x, Proj::Field(_))));
                through
                    && match o {
                        Operand::Const(_) => true,
                        Operand::Move(v) | Operand::Copy(v) => {
                            way(v) || (!self.all.contains(&(id, v.local)) && !named(id, v))
                        }
                    }
            }
            _ => false,
        })
    }

    /// The rule of `sole_runs` for the terminator `t` of block `k` of body
    /// `id` (plan stage R0z Z6 Part C): `Some(false)` if it names a reference
    /// name (a use); `Some(true)` if `chain` has [`Link::Other`] for it and
    /// it is a call of a function item that writes a whole local of the way
    /// and names no other name of the way (a write, not a read); else `None`.
    pub(super) fn term(
        &self,
        chain: &BTreeSet<Link>,
        locals: &BTreeSet<(BodyId, LocalId)>,
        (id, k): (BodyId, BlockId),
        t: &TermKind,
        named: &mut dyn FnMut(BodyId, &Place) -> bool,
    ) -> Option<bool> {
        let mut ps = Vec::new();
        term_places(t, &mut ps);
        if self.names(id, &ps) {
            return Some(false);
        }
        if !chain.contains(&Link::Other(id, k)) {
            return None;
        }
        let TermKind::Call {
            callee: Callee::Fn(..),
            args,
            ..
        } = t
        else {
            return None;
        };
        let dest = t.dest()?;
        let whole = dest.is_local() && locals.contains(&(id, dest.local));
        let reads = args.iter().any(|a| a.place().is_some_and(|q| named(id, q)));
        (whole && !reads).then_some(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use weft_ir::{FieldIdx, Origin};

    const B: BodyId = BodyId(0);
    /// The local of the way.
    const L: LocalId = LocalId(1);
    /// A reference local of the way.
    const T: LocalId = LocalId(2);
    /// A local that is not of the way.
    const X: LocalId = LocalId(3);
    /// Another local, not of the way.
    const O: LocalId = LocalId(4);

    fn stmt(kind: StmtKind) -> Stmt {
        Stmt {
            kind,
            origin: Origin::default(),
        }
    }

    fn through(t: LocalId, rest: &[Proj]) -> Place {
        let mut proj = vec![Proj::Deref(DerefKind::Ref)];
        proj.extend_from_slice(rest);
        Place { local: t, proj }
    }

    /// The result of the rule of `sole_runs` for statement `st`, with the
    /// way {L} and the reference local T. A place names the way if its local
    /// is L.
    fn rule(st: &StmtKind) -> Option<bool> {
        let chain: BTreeSet<Link> = [Link::Local(B, L), Link::Ref(B, T)].into_iter().collect();
        let refs = RefNames::of(&Program::default(), &chain);
        let locals: BTreeSet<(BodyId, LocalId)> = std::iter::once((B, L)).collect();
        let mut named = |_: BodyId, q: &Place| q.local == L;
        refs.stmt(&locals, B, &stmt(st.clone()), &mut named)
    }

    /// The steps of a reference name: a borrow of the whole local of the
    /// way, a copy into the next reference local, and a write through it of
    /// a value of the way or of a value that names no name of the way.
    #[test]
    fn the_steps_of_a_reference_name_are_sole() {
        let f0 = Proj::Field(FieldIdx(0));
        assert_eq!(rule(&StmtKind::Live(T)), Some(true));
        assert_eq!(rule(&StmtKind::Dead(T)), Some(true));
        let borrow = StmtKind::Assign(Place::local(T), Rvalue::Ref(Place::local(L)));
        assert_eq!(rule(&borrow), Some(true));
        let put = StmtKind::Assign(
            through(T, std::slice::from_ref(&f0)),
            Rvalue::Use(Operand::Move(Place::local(L))),
        );
        assert_eq!(rule(&put), Some(true));
        let other = StmtKind::Assign(
            through(T, std::slice::from_ref(&f0)),
            Rvalue::Use(Operand::Move(Place::local(X))),
        );
        assert_eq!(rule(&other), Some(true));
        // A statement that names no reference name: the rules of main.
        let plain = StmtKind::Assign(Place::local(X), Rvalue::Use(Operand::Copy(Place::local(O))));
        assert_eq!(rule(&plain), None);
    }

    /// Each other use of a reference name makes the closure not `sole`: a
    /// borrow of another local or of a part, a read through the reference,
    /// a write of an element through it, a write of the whole target, a copy
    /// into a local that is not a reference local, a reborrow, a drop.
    #[test]
    fn each_other_use_of_a_reference_name_is_not_sole() {
        let f0 = Proj::Field(FieldIdx(0));
        let uses = [
            StmtKind::Assign(Place::local(T), Rvalue::Ref(Place::local(O))),
            StmtKind::Assign(
                Place::local(T),
                Rvalue::Ref(Place {
                    local: L,
                    proj: vec![f0.clone()],
                }),
            ),
            StmtKind::Assign(
                Place::local(X),
                Rvalue::Use(Operand::Copy(through(T, std::slice::from_ref(&f0)))),
            ),
            StmtKind::Assign(
                through(T, &[f0.clone(), Proj::Index(X)]),
                Rvalue::Use(Operand::Move(Place::local(X))),
            ),
            StmtKind::Assign(through(T, &[]), Rvalue::Use(Operand::Move(Place::local(X)))),
            StmtKind::Assign(
                through(T, std::slice::from_ref(&f0)),
                Rvalue::Use(Operand::Copy(through(T, std::slice::from_ref(&f0)))),
            ),
            StmtKind::Assign(Place::local(X), Rvalue::Use(Operand::Copy(Place::local(T)))),
            StmtKind::Assign(Place::local(X), Rvalue::Ref(through(T, &[]))),
            StmtKind::Drop(Place::local(T)),
            StmtKind::Mention(Place::local(T)),
        ];
        for st in &uses {
            assert_eq!(rule(st), Some(false), "{st:?}");
        }
    }

    /// A terminator that names a reference name is a use. A call of a
    /// function item at a [`Link::Other`] block is a step only if it writes
    /// a whole local of the way and names no other name of the way.
    #[test]
    fn a_terminator_is_a_step_only_as_the_call_of_a_call_leaf() {
        let chain: BTreeSet<Link> = [
            Link::Local(B, L),
            Link::Ref(B, T),
            Link::Other(B, BlockId(0)),
        ]
        .into_iter()
        .collect();
        let refs = RefNames::of(&Program::default(), &chain);
        let locals: BTreeSet<(BodyId, LocalId)> = std::iter::once((B, L)).collect();
        let mut named = |_: BodyId, q: &Place| q.local == L;
        let call = |dest: LocalId, args: Vec<Operand>| TermKind::Call {
            callee: Callee::Fn(weft_ir::FnId(0), Vec::new()),
            caps: CapArgs::Lexical(weft_ir::CapEnvId(0)),
            args,
            dest: Place::local(dest),
            next: Some(BlockId(1)),
            unwind: None,
        };
        let at = |k: u32| (B, BlockId(k));
        assert_eq!(
            refs.term(&chain, &locals, at(0), &call(L, Vec::new()), &mut named),
            Some(true)
        );
        assert_eq!(
            refs.term(&chain, &locals, at(1), &call(L, Vec::new()), &mut named),
            None
        );
        let reads = vec![Operand::Copy(Place::local(L))];
        assert_eq!(
            refs.term(&chain, &locals, at(0), &call(L, reads), &mut named),
            None
        );
        let gives = vec![Operand::Copy(Place::local(T))];
        assert_eq!(
            refs.term(&chain, &locals, at(5), &call(X, gives), &mut named),
            Some(false)
        );
    }

    /// The steps of a place meet the path of a part cell.
    #[test]
    fn a_place_meets_the_path_of_a_part_cell() {
        let f = |i: u32| Proj::Field(FieldIdx(i));
        assert_eq!(meet(&[f(0)], &[f(0)]), Meet::Same);
        assert_eq!(meet(&[f(1)], &[f(0)]), Meet::Apart);
        assert_eq!(meet(&[], &[f(0)]), Meet::Other);
        assert_eq!(meet(&[f(0), f(1)], &[f(0)]), Meet::Other);
        assert_eq!(meet(&[Proj::Deref(DerefKind::Ref)], &[f(0)]), Meet::Other);
    }
}

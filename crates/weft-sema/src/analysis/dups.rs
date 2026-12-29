//! The part [`Summary::dups`](super::summary::Summary::dups): the parameters whose
//! function value a body can use more than one time.
//!
//! A function value is plain data for a copy (`let b = a`), but the copies of a `once`
//! closure share one environment, and only one of them can run. A body that gives two
//! copies out (`(f, f)`), or that runs the value and gives it out (`f(); f`), makes two
//! uses of the argument.

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{
    AggKind, BlockId, BodyId, Callee, CaptureMode, IterSource, LocalId, LocalKind, Operand, Place,
    Program, Proj, Rvalue, StmtKind, TermKind, Ty, TyId, TyTable,
};

use super::apply::{fn_leaves, made_capture_source};
use super::summarize::{field_path, FnParts};
use super::summary::{IPlace, IRoot, RetFn};
use super::{FnVal, State};

/// The part `Summary::dups` of body `body`.
///
/// The uses of the value of each parameter are its runs, the parts of the result that
/// can hold it and the heap slots that get it. Two parts that can hold it are two uses
/// only if the body reads the value two times (`reads_twice`): `if k { (f, g) } else {
/// (g, f) }` gives each one out one time. A callee with the part gives it too.
pub fn dups_of(ir: &Program, tys: &TyTable, fv: &FnParts<'_>, body: BodyId) -> BTreeSet<u32> {
    let mut out = fv.dup_args.clone();
    let Some((ret, ty)) = ir
        .body(body)
        .and_then(|b| b.local(b.ret).map(|d| (b.ret, d.ty)))
    else {
        return out;
    };
    let can = crate::props::ir_has_fns(tys, ty) || tys.mentions_param(ty);
    let parts = if can {
        fn_leaves(&mut tys.clone(), ty)
    } else {
        Vec::new()
    };
    let mut held: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
    for st in fv.returns {
        // The uses in the result and in the heap at this `Return`.
        let mut here: BTreeMap<u32, (usize, usize)> = BTreeMap::new();
        for (p, one) in &parts {
            let v = st.value((body, ret), p).flat();
            let n = if *one || !v.many { 1 } else { 2 };
            // A closure can hold the value in two of its captures (hole hunt
            // round 30: `both(h, h)`, where `both` gives back `|| { f(); g()
            // }`): one result can be two uses.
            let holds = v
                .fns
                .iter()
                .any(|f| matches!(f, FnVal::Closure(_) | FnVal::Made(_, _)));
            for i in params_in(ir, st, fv.made, body, &v.fns) {
                let two = holds && copied_twice(ir, tys, body, i);
                here.entry(i).or_default().0 += if two { 2 } else { n };
            }
        }
        for (q, fns) in st.behind_fns() {
            let n = if st.behind_many().contains(q) { 2 } else { 1 };
            for i in params_in(ir, st, fv.made, body, fns) {
                here.entry(i).or_default().1 += n;
            }
        }
        for (i, (r, s)) in here {
            let h = held.entry(i).or_default();
            *h = (h.0.max(r), h.1.max(s));
        }
    }
    for (i, (results, stores)) in held {
        let mut runs = fv
            .runs
            .iter()
            .map(|(r, _)| r)
            .filter(|r| r.param == i && !r.capture && !r.result);
        let two = results + stores > 1
            || (stores > 0 && runs.clone().next().is_some())
            || runs.any(|r| r.body != body || sets_result_after(ir, body, r.block));
        if two && reads_twice(ir, tys, body, i) {
            out.insert(i);
        }
    }
    out
}

/// The reference parameters whose own values the body copies and stores again
/// (`fn f(w: &Vec<fn()>) / mut(w) { w.push(w[0]) }`).
///
/// This is the second part of [`dups_of`], with the part `put_fns` of the body. A store
/// of another value there (`w.push(g)`) is no copy.
pub fn own_dups<'a>(
    ir: &Program,
    tys: &TyTable,
    body: BodyId,
    put_fns: impl IntoIterator<Item = (&'a IPlace, bool)>,
) -> BTreeSet<u32> {
    put_fns
        .into_iter()
        .filter_map(|(into, own)| match into.root {
            IRoot::Param(i) | IRoot::Held(i) if own && copies_out(ir, tys, body, i) => Some(i),
            _ => None,
        })
        .collect()
}

/// True if `fns`, which a body stores at `into`, has the values of the same argument.
pub fn stores_own<'a>(into: &IPlace, fns: impl IntoIterator<Item = &'a RetFn>) -> bool {
    match into.root {
        IRoot::Param(i) | IRoot::Held(i) => fns.into_iter().any(|f| *f == RetFn::Param(i)),
        _ => false,
    }
}

/// The local of parameter `i` of body `body`.
fn param_local(ir: &Program, body: BodyId, i: u32) -> Option<LocalId> {
    (0..)
        .zip(&ir.body(body)?.locals)
        .find(|(_, d)| matches!(d.kind, LocalKind::Param(k) if k == i))
        .map(|(l, _)| LocalId(l))
}

/// True if body `body` can copy a value out of the places behind parameter `i`.
fn copies_out(ir: &Program, tys: &TyTable, body: BodyId, i: u32) -> bool {
    param_local(ir, body, i).is_none_or(|l| {
        Reads::new(ir, tys, body, BTreeSet::from([l]))
            .reads(&mut BTreeSet::new())
            .is_none_or(|r| r.values().flatten().any(|q| q.local == l))
    })
}

/// The parameters of body `body` whose function value is in `fns`, or in a
/// capture of a closure of `fns` at state `st` (`Kept`, or `ByMove`: the
/// value where the closure is made).
fn params_in(
    ir: &Program,
    st: &State,
    made: Option<&State>,
    body: BodyId,
    fns: &BTreeSet<super::FnVal>,
) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    let mut seen = BTreeSet::new();
    let mut work: Vec<FnVal> = fns.iter().cloned().collect();
    while let Some(f) = work.pop() {
        if !seen.insert(f.clone()) {
            continue;
        }
        let c = match f {
            FnVal::Param(i) => {
                out.insert(i);
                continue;
            }
            FnVal::Closure(c) | FnVal::Made(c, _) => c,
            _ => continue,
        };
        let Some(decl) = ir.closures.get(c.index()) else {
            continue;
        };
        for (ki, cap) in decl.captures.iter().enumerate() {
            let src = match cap.mode {
                CaptureMode::Kept => made_capture_source(ir, c, ki, body)
                    .map(|q| (body, q.local, field_path(&q.proj))),
                CaptureMode::ByMove => {
                    Some((decl.maker, cap.source.local, field_path(&cap.source.proj)))
                }
                _ => None,
            };
            let Some((mb, l, path)) = src else { continue };
            let Ok(k) = crate::factgen::alpha::owner_local(ir, mb, l) else {
                continue;
            };
            work.extend(st.value(k, &path).flat().fns);
            if let Some(m) = made {
                work.extend(m.value(k, &path).flat().fns);
            }
        }
    }
    out
}

/// True if a path of body `body` from the end of block `from` sets the
/// result from another place.
fn sets_result_after(ir: &Program, body: BodyId, from: BlockId) -> bool {
    let Some(b) = ir.body(body) else {
        return true;
    };
    let mut seen = BTreeSet::new();
    let next = |k: BlockId| {
        b.blocks
            .get(k.index())
            .map(|x| x.term.kind.successors())
            .unwrap_or_default()
    };
    let mut work = next(from);
    while let Some(k) = work.pop() {
        if !seen.insert(k) {
            continue;
        }
        let Some(x) = b.blocks.get(k.index()) else {
            continue;
        };
        let copies = |v: &Rvalue| match v {
            Rvalue::Use(o) => !matches!(o, Operand::Const(_)),
            Rvalue::Aggregate(_, ops) => ops.iter().any(|o| !matches!(o, Operand::Const(_))),
            _ => false,
        };
        let set = x
            .stmts
            .iter()
            .any(|s| matches!(&s.kind, StmtKind::Assign(q, v) if q.local == b.ret && copies(v)));
        if set || x.term.kind.dest().is_some_and(|q| q.local == b.ret) {
            return true;
        }
        work.extend(next(k));
    }
    false
}

/// True if body `body` can read one value of parameter `i` two times on one path:
/// after the first read the place still has the value, and a second read follows. So
/// `[a, b]` gives each parameter out one time, and `[a, b, a]` gives `a` out two times.
///
/// The walk has no states. It is a may answer: it follows each local that can get the
/// value, and it is true where it does not see the reads (a clause, a value that a
/// `perform` gives away, a reference with no known place).
fn reads_twice(ir: &Program, tys: &TyTable, body: BodyId, i: u32) -> bool {
    param_local(ir, body, i)
        .is_none_or(|l| Reads::new(ir, tys, body, BTreeSet::from([l])).twice(&mut BTreeSet::new()))
}

/// As [`reads_twice`], but a closure that runs one capture two times (`|| { h(); h()
/// }`) reads the value one time: the node that runs the closure gives the error.
fn copied_twice(ir: &Program, tys: &TyTable, body: BodyId, i: u32) -> bool {
    param_local(ir, body, i).is_none_or(|l| {
        let mut r = Reads::new(ir, tys, body, BTreeSet::from([l]));
        r.outside = true;
        r.twice(&mut BTreeSet::new())
    })
}

/// The reads of one value in a body ([`reads_twice`]).
struct Reads<'a> {
    ir: &'a Program,
    tys: &'a TyTable,
    body: BodyId,
    /// The locals that can hold the value, or a reference to it.
    held: BTreeSet<LocalId>,
    /// The places that a reference of the body points to.
    refs: BTreeMap<LocalId, Vec<Place>>,
    /// Two reads in one closure body count as one ([`copied_twice`]).
    outside: bool,
}

/// One statement or terminator, by its place in the body. The terminator comes after
/// the last statement.
type At = (usize, usize);

impl<'a> Reads<'a> {
    fn new(ir: &'a Program, tys: &'a TyTable, body: BodyId, held: BTreeSet<LocalId>) -> Self {
        let mut r = Self {
            ir,
            tys,
            body,
            held,
            refs: BTreeMap::new(),
            outside: false,
        };
        let Some(b) = ir.body(body) else { return r };
        for x in &b.blocks {
            for s in &x.stmts {
                match &s.kind {
                    StmtKind::Assign(p, Rvalue::Ref(q)) => {
                        r.refs.entry(p.local).or_default().push(q.clone());
                    }
                    // A copy of a reference points to the same place.
                    StmtKind::Assign(p, Rvalue::Use(Operand::Copy(q) | Operand::Move(q)))
                        if r.is_ref(q) =>
                    {
                        r.refs.entry(p.local).or_default().push(q.clone());
                    }
                    _ => {}
                }
            }
        }
        loop {
            let before = r.held.len();
            for x in &b.blocks {
                for s in &x.stmts {
                    if let StmtKind::Assign(p, v) = &s.kind {
                        let from = match v {
                            Rvalue::Ref(q) | Rvalue::Iter(IterSource::Elems(q)) => {
                                r.held.contains(&q.local)
                            }
                            _ => ops_of(v).iter().any(|o| r.holds(o)),
                        };
                        if from {
                            r.hold(p.local);
                        }
                    }
                }
                r.flow(&x.term.kind);
            }
            if r.held.len() == before {
                return r;
            }
        }
    }

    /// True if `q` is a local with a reference type.
    fn is_ref(&self, q: &Place) -> bool {
        let ty = self
            .ir
            .body(self.body)
            .and_then(|b| b.local(q.local))
            .map(|d| d.ty);
        q.proj.is_empty() && ty.is_some_and(|t| matches!(self.tys.try_get(t), Some(Ty::Ref(..))))
    }

    /// The places that the reference in local `l` points to, also through copies of
    /// references. A reference that it copies is in the list too.
    fn behind(&self, l: LocalId) -> Vec<Place> {
        let mut seen = BTreeSet::from([l]);
        let mut out: Vec<Place> = Vec::new();
        let mut work = vec![l];
        while let Some(l) = work.pop() {
            for q in self.refs.get(&l).into_iter().flatten() {
                out.push(q.clone());
                if (self.is_ref(q) || q.proj.iter().any(|p| matches!(p, Proj::Deref(_))))
                    && seen.insert(q.local)
                {
                    work.push(q.local);
                }
            }
        }
        out
    }

    fn holds(&self, o: &Operand) -> bool {
        place_of(o).is_some_and(|q| self.held.contains(&q.local))
    }

    /// Local `l` can hold the value, if its type has function values.
    fn hold(&mut self, l: LocalId) {
        let ty = self
            .ir
            .body(self.body)
            .and_then(|b| b.local(l).map(|d| d.ty));
        if ty.is_none_or(|t| self.can_hold(t)) {
            self.held.insert(l);
        }
    }

    fn can_hold(&self, t: TyId) -> bool {
        crate::props::ir_has_fns(self.tys, t) || self.tys.mentions_param(t)
    }

    /// A call gives each value of an argument to its result, and to the places behind
    /// its reference arguments.
    fn flow(&mut self, t: &TermKind) {
        if let TermKind::IterNext { iter, dest, .. } = t {
            if self.held.contains(&iter.local) {
                self.hold(dest.local);
            }
            return;
        }
        for n in self.nested(t) {
            let up: Vec<LocalId> = n.held.iter().filter_map(|&l| n.upvar(l)).collect();
            self.held.extend(up);
            let ret = self.ir.body(n.body).map(|b| b.ret);
            if let (Some(d), true) = (t.dest(), ret.is_some_and(|l| n.held.contains(&l))) {
                self.hold(d.local);
            }
        }
        let args = term_ops(t);
        if !args.iter().any(|o| self.holds(o)) {
            return;
        }
        if let Some(d) = t.dest() {
            self.hold(d.local);
        }
        let behind: Vec<LocalId> = args
            .iter()
            .filter_map(|o| place_of(o))
            .flat_map(|q| self.behind(q.local))
            .map(|q| q.local)
            .collect();
        for l in behind {
            self.hold(l);
        }
    }

    /// The bodies that terminator `t` runs in the frame of this body: a scope body or
    /// a handled body. They have the locals of this body as upvar locals.
    fn nested(&self, t: &TermKind) -> Vec<Self> {
        let body = match t {
            TermKind::Scope { scope, .. } => self.ir.scopes.get(scope.index()).map(|d| d.body),
            TermKind::Handle { handler, .. } => {
                self.ir.handlers.get(handler.index()).map(|d| d.handled)
            }
            _ => None,
        };
        let new = |n| {
            let mut r = Reads::new(self.ir, self.tys, n, self.upvars_of(n));
            r.outside = self.outside;
            r
        };
        body.map(new).into_iter().collect()
    }

    /// The upvar locals of the nested body `n` whose cell is a local of `held`.
    fn upvars_of(&self, n: BodyId) -> BTreeSet<LocalId> {
        let locals = self.ir.body(n).map(|b| b.locals.as_slice());
        (0..)
            .zip(locals.unwrap_or_default())
            .filter(|(_, d)| matches!(d.kind, LocalKind::Upvar(p) if self.held.contains(&p)))
            .map(|(l, _)| LocalId(l))
            .collect()
    }

    /// The local of the parent body whose cell is the upvar local `l`.
    fn upvar(&self, l: LocalId) -> Option<LocalId> {
        match self.ir.body(self.body)?.local(l)?.kind {
            LocalKind::Upvar(p) => Some(p),
            _ => None,
        }
    }

    /// True if two reads of one place of `held` can be on one path. `seen` has the
    /// closure bodies that the walk is in.
    fn twice(&self, seen: &mut BTreeSet<BodyId>) -> bool {
        let Some(reads) = self.reads(seen) else {
            return true;
        };
        reads.iter().any(|(at, ps)| {
            ps.iter().enumerate().any(|(k, p)| {
                ps[k + 1..].iter().any(|q| overlap(p, q)) || self.again(&reads, *at, p)
            })
        })
    }

    /// The reads of the places of `held`. `None` if a nested body or a closure body
    /// reads one two times, or if the walk does not see the reads.
    fn reads(&self, seen: &mut BTreeSet<BodyId>) -> Option<BTreeMap<At, Vec<Place>>> {
        let b = self.ir.body(self.body)?;
        let mut reads: BTreeMap<At, Vec<Place>> = BTreeMap::new();
        for (bi, x) in b.blocks.iter().enumerate() {
            for (si, s) in x.stmts.iter().enumerate() {
                let StmtKind::Assign(_, v) = &s.kind else {
                    continue;
                };
                match v {
                    Rvalue::Iter(IterSource::Elems(q)) if self.held.contains(&q.local) => {
                        reads.entry((bi, si)).or_default().push(q.clone());
                    }
                    Rvalue::Aggregate(AggKind::Closure(c), ops)
                        if ops.iter().any(|o| self.holds(o)) =>
                    {
                        // The closure can read behind a reference that it captures.
                        for k in self.closure_reads(*c, seen)? {
                            let q = ops.get(k).and_then(place_of);
                            let q = q.filter(|q| self.is_ref(q) && self.held.contains(&q.local));
                            if let Some(q) = q {
                                let here = reads.entry((bi, si)).or_default();
                                here.push(q.clone());
                                here.extend(self.behind(q.local));
                            }
                        }
                    }
                    _ => {}
                }
                for o in ops_of(v) {
                    if !self.read(&mut reads, (bi, si), o) {
                        return None;
                    }
                }
            }
            let t = &x.term.kind;
            let at = (bi, x.stmts.len());
            let clause = |h: &weft_ir::HandlerId| {
                self.ir.handlers.get(h.index()).is_none_or(|d| {
                    d.clauses
                        .iter()
                        .any(|&(_, c)| !self.upvars_of(c).is_empty())
                })
            };
            match t {
                TermKind::Handle { handler, .. } if clause(handler) => return None,
                TermKind::Resume { .. } => return None,
                TermKind::Perform { args, .. } if args.iter().any(|o| self.holds(o)) => {
                    return None;
                }
                _ => {}
            }
            for n in self.nested(t) {
                if n.twice(seen) {
                    return None;
                }
                for q in n.reads(seen)?.into_values().flatten() {
                    if let Some(local) = n.upvar(q.local) {
                        let proj = q.proj;
                        reads.entry(at).or_default().push(Place { local, proj });
                    }
                }
            }
            for o in term_ops(t) {
                if !self.read(&mut reads, at, o) {
                    return None;
                }
            }
            self.reads_behind(&mut reads, at, t);
        }
        Some(reads)
    }

    /// Adds the read of operand `o`. False if the walk does not know the place.
    fn read(&self, reads: &mut BTreeMap<At, Vec<Place>>, at: At, o: &Operand) -> bool {
        let Some(q) = place_of(o) else { return true };
        if !self.held.contains(&q.local) {
            return true;
        }
        let here = reads.entry(at).or_default();
        // A copy of a reference is no read of the value.
        if self.is_ref(q) {
            return true;
        }
        if let Some(k) = q.proj.iter().position(|p| matches!(p, Proj::Deref(_))) {
            for mut p in self.behind(q.local) {
                p.proj.extend(q.proj[k + 1..].iter().cloned());
                here.push(p);
            }
            let known = self.refs.contains_key(&q.local)
                || self
                    .ir
                    .body(self.body)
                    .and_then(|b| b.local(q.local))
                    .is_some_and(|d| matches!(d.kind, LocalKind::Param(_) | LocalKind::Env));
            if !known {
                return false;
            }
        }
        here.push(q.clone());
        true
    }

    /// A callee with a body can copy a value out of a reference argument, if it has a
    /// place for it: its result, or another argument.
    fn reads_behind(&self, reads: &mut BTreeMap<At, Vec<Place>>, at: At, t: &TermKind) {
        let TermKind::Call {
            callee, args, dest, ..
        } = t
        else {
            return;
        };
        let no_body = |d: &weft_ir::FnDecl| d.body.is_none();
        if matches!(callee, Callee::Fn(f, _) if self.ir.fns.get(f.index()).is_some_and(no_body)) {
            return;
        }
        let ty = |l: LocalId| {
            let b = self.ir.body(self.body);
            b.and_then(|b| b.local(l)).map(|d| d.ty)
        };
        let result = ty(dest.local).is_none_or(|t| self.can_hold(t));
        // An argument that the callee can give the value to: another reference to
        // function values, or a function with parameters.
        let takes = |q: &Place| {
            ty(q.local).is_none_or(|t| match self.tys.try_get(t) {
                Some(Ty::Ref(..)) => self.can_hold(t),
                Some(Ty::Fn(f)) => !f.params.is_empty(),
                _ => false,
            })
        };
        let held: Vec<&Place> = args.iter().filter_map(place_of).collect();
        for (k, q) in held.iter().enumerate() {
            let other = held.iter().enumerate().any(|(j, p)| j != k && takes(p));
            if !self.held.contains(&q.local) || !(result || other) {
                continue;
            }
            let here = reads.entry(at).or_default();
            if self.is_ref(q) {
                here.push((*q).clone());
            }
            here.extend(self.behind(q.local));
        }
    }

    /// The captures of closure `c` that its body reads through a reference. `None` if
    /// the body can read a capture two times.
    fn closure_reads(
        &self,
        c: weft_ir::ClosureId,
        seen: &mut BTreeSet<BodyId>,
    ) -> Option<BTreeSet<usize>> {
        let body = self.ir.closures.get(c.index())?.body;
        if !seen.insert(body) {
            return Some(BTreeSet::new());
        }
        let env = (0..)
            .zip(&self.ir.body(body)?.locals)
            .find(|(_, d)| matches!(d.kind, LocalKind::Env))
            .map(|(l, _)| LocalId(l))?;
        let inner = Reads::new(self.ir, self.tys, body, BTreeSet::from([env]));
        if !self.outside && inner.twice(seen) {
            return None;
        }
        let reads = inner.reads(seen)?;
        let field = |q: &Place| match q.proj.as_slice() {
            [Proj::Field(k), Proj::Deref(_), ..] if q.local == env => Some(k.index()),
            _ => None,
        };
        Some(reads.values().flatten().filter_map(field).collect())
    }

    /// True if a path from `at` reads place `p` again before its local gets a new value.
    fn again(&self, reads: &BTreeMap<At, Vec<Place>>, at: At, p: &Place) -> bool {
        let Some(b) = self.ir.body(self.body) else {
            return true;
        };
        let mut seen: BTreeSet<usize> = BTreeSet::new();
        let mut work = vec![(at, true)];
        while let Some(((bi, from), first)) = work.pop() {
            let Some(x) = b.blocks.get(bi) else { continue };
            let mut gone = false;
            for si in from..=x.stmts.len() {
                let start = first && si == from;
                if !start
                    && reads
                        .get(&(bi, si))
                        .is_some_and(|ps| ps.iter().any(|q| overlap(p, q)))
                {
                    return true;
                }
                let ends = x.stmts.get(si).map_or_else(
                    || {
                        x.term
                            .kind
                            .dest()
                            .is_some_and(|q| q.local == p.local && q.proj.is_empty())
                    },
                    |s| match &s.kind {
                        StmtKind::Live(l) | StmtKind::Dead(l) => *l == p.local,
                        StmtKind::Assign(q, _) => q.local == p.local && q.proj.is_empty(),
                        _ => false,
                    },
                );
                if ends {
                    gone = true;
                    break;
                }
            }
            if !gone {
                for k in x.term.kind.normal_successors() {
                    if seen.insert(k.index()) {
                        work.push(((k.index(), 0), false));
                    }
                }
            }
        }
        false
    }
}

const fn place_of(o: &Operand) -> Option<&Place> {
    match o {
        Operand::Copy(q) | Operand::Move(q) => Some(q),
        Operand::Const(_) => None,
    }
}

/// The operands that give their value to the value of `v`.
fn ops_of(v: &Rvalue) -> Vec<&Operand> {
    match v {
        Rvalue::Use(o) => vec![o],
        Rvalue::Aggregate(_, ops) => ops.iter().collect(),
        _ => Vec::new(),
    }
}

/// The operands of a terminator that can hold a function value.
fn term_ops(t: &TermKind) -> Vec<&Operand> {
    match t {
        TermKind::Call { callee, args, .. } => {
            let f = match callee {
                Callee::Value(o) => Some(o),
                Callee::Fn(..) => None,
            };
            f.into_iter().chain(args).collect()
        }
        TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Spawn { task, .. } => vec![task],
        TermKind::Fork { branches, .. } => branches.iter().collect(),
        _ => Vec::new(),
    }
}

/// True if the places can have a common part.
fn overlap(p: &Place, q: &Place) -> bool {
    p.local == q.local
        && !p.proj.iter().zip(&q.proj).any(|(a, b)| match (a, b) {
            (Proj::Field(a), Proj::Field(b)) => a != b,
            (Proj::Variant(a), Proj::Variant(b)) => a != b,
            _ => false,
        })
}

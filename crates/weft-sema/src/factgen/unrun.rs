//! The closures whose value no code can run (stage F17, program 533).
//!
//! A closure body that performs through a captured capability runs the
//! clause of a local handler. The region of the continuation of the clause
//! starts at each node of the handled body that runs the closure
//! (`handlers::Region::starts`). If no node of the handled body runs the
//! closure, the region has no start, and the program is pending
//! (`handlers::REST_NOT_FOUND`). A closure that no code can run has no such
//! run, so its perform needs no region.
//!
//! The test reads the IR only. It follows the value of the closure from
//! each statement that makes it through the cells that can hold it (the
//! ways). A use of a way that is not a step to another way can give the
//! value to code that runs it, so the test fails. The steps are:
//!
//! - a copy or a move of the whole value, or an aggregate with the value in
//!   it (a struct, a tuple, an array, a `Vec`, a variant), into a local: the local is a way;
//! - a closure that captures a way: the test must hold for that closure too
//!   (only its body can read its environment);
//! - the return of a body whose result local is a way: the destination of
//!   each terminator of the program that can hold a function value is a
//!   way (the test does not know which body a terminator runs).
//!
//! A `Live`, `Dead`, `Mention`, `Drop`, `Consume`, `Uninit` or cleanup
//! statement of a way, a write of a whole way, and a test of the variant or
//! of the code of a way do not run the value. Each other use does not pass:
//! an argument, the callee of a call, a reference, a `resume`, a `perform`.

use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap};

use weft_ir::{
    AggKind, BlockId, BodyId, ClosureId, LocalId, LocalKind, Operand, Place, Program, Rvalue,
    StmtKind, TyTable,
};

/// The answers of [`Unrun::closure`], by closure.
pub struct Unrun<'a> {
    p: &'a Program,
    tys: &'a TyTable,
    memo: RefCell<HashMap<ClosureId, bool>>,
}

impl<'a> Unrun<'a> {
    /// The test for program `p` with types `tys`.
    pub fn new(p: &'a Program, tys: &'a TyTable) -> Self {
        Unrun {
            p,
            tys,
            memo: RefCell::new(HashMap::new()),
        }
    }

    /// True if body `b` is the body of a closure that no code can run, or a
    /// body inside one (through the parent chain).
    pub fn inside(&self, b: BodyId) -> bool {
        let mut at = Some(b);
        for _ in 0..=self.p.bodies.len() {
            let Some(x) = at else { return false };
            let Some(body) = self.p.body(x) else {
                return false;
            };
            if let weft_ir::BodyKind::Closure(c) = body.kind {
                if self.closure(c) {
                    return true;
                }
            }
            at = body.parent;
        }
        false
    }

    /// True if no code can run the value of closure `c` (the module doc).
    pub fn closure(&self, c: ClosureId) -> bool {
        if let Some(&x) = self.memo.borrow().get(&c) {
            return x;
        }
        let mut busy = BTreeSet::new();
        let mut cycle = false;
        let x = self.closure_with(c, &mut busy, &mut cycle);
        self.memo.borrow_mut().insert(c, x);
        x
    }

    /// [`Self::closure`]; `busy` has the closures whose test runs now. A
    /// closure of `busy` fails the test (a cycle of captures), and `cycle`
    /// becomes true.
    ///
    /// The memo keeps each result that does not depend on such a cycle: a
    /// pass (a cycle only gives a fail, so a pass never depends on one), and
    /// a fail with no cycle below it. A fail that a cycle gives depends on
    /// the closures that are on the stack now, so it does not go into the
    /// memo. So a chain of closures that each capture the two closures before
    /// them takes linear work, not exponential work.
    fn closure_with(&self, c: ClosureId, busy: &mut BTreeSet<ClosureId>, cycle: &mut bool) -> bool {
        if let Some(&x) = self.memo.borrow().get(&c) {
            return x;
        }
        if !busy.insert(c) {
            *cycle = true;
            return false;
        }
        let mut below = false;
        let x = self.ways(c).is_some_and(|inner| {
            inner
                .into_iter()
                .all(|k| self.closure_with(k, busy, &mut below))
        });
        busy.remove(&c);
        if x || !below {
            self.memo.borrow_mut().insert(c, x);
        }
        *cycle |= below;
        x
    }

    /// The closures that capture a way of the value of closure `c`, if each
    /// other use of each way is a step. `None` if a use can give the value to
    /// code, or if no statement makes `c` into a whole local.
    fn ways(&self, c: ClosureId) -> Option<BTreeSet<ClosureId>> {
        let p = self.p;
        let mut names: BTreeSet<(BodyId, LocalId)> = BTreeSet::new();
        for (b, st) in stmts(p) {
            if let StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(k), _)) = &st.kind {
                if *k == c {
                    if !q.is_local() {
                        return None;
                    }
                    names.insert(self.cell(b, q.local)?);
                }
            }
        }
        if names.is_empty() {
            return None;
        }
        let mut inner: BTreeSet<ClosureId> = BTreeSet::new();
        // The bodies whose result can be the value.
        let mut returns: BTreeSet<BodyId> = BTreeSet::new();
        loop {
            let before = names.len();
            for (b, st) in stmts(p) {
                let named = |q: &Place| self.cell(b, q.local).is_none_or(|x| names.contains(&x));
                match &st.kind {
                    StmtKind::Live(_)
                    | StmtKind::Dead(_)
                    | StmtKind::Mention(_)
                    | StmtKind::Drop(_)
                    | StmtKind::Consume(_)
                    | StmtKind::Uninit(_)
                    | StmtKind::UnwindValue(..)
                    | StmtKind::UnwindKont(_) => {}
                    StmtKind::Assign(q, rv) => {
                        let mut read = Vec::new();
                        rvalue_places(rv, &mut read);
                        if !read.iter().any(&named) {
                            continue;
                        }
                        match rv {
                            Rvalue::Discriminant(_) | Rvalue::ClosureIs(..) => {}
                            Rvalue::Aggregate(AggKind::Closure(k), _) => {
                                inner.insert(*k);
                            }
                            Rvalue::Use(Operand::Copy(_) | Operand::Move(_))
                            | Rvalue::Aggregate(
                                AggKind::Struct(_)
                                | AggKind::Tuple
                                | AggKind::Array
                                | AggKind::Vec
                                | AggKind::Variant(..),
                                _,
                            ) => {
                                // A write through a reference puts the value
                                // into a cell that the test does not know.
                                if q.proj.iter().any(|s| matches!(s, weft_ir::Proj::Deref(_))) {
                                    return None;
                                }
                                let x = self.cell(b, q.local)?;
                                names.insert(x);
                            }
                            _ => return None,
                        }
                    }
                    _ => {
                        let mut ps = Vec::new();
                        crate::factgen::instantiate::stmt_places_of(st, &mut ps);
                        if ps.iter().any(&named) {
                            return None;
                        }
                    }
                }
            }
            for (bi, body) in p.bodies.iter().enumerate() {
                let b = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
                let named = |q: &Place| self.cell(b, q.local).is_none_or(|x| names.contains(&x));
                for blk in &body.blocks {
                    let t = &blk.term.kind;
                    if matches!(t, weft_ir::TermKind::Return)
                        && self.cell(b, LocalId(0)).is_some_and(|x| names.contains(&x))
                    {
                        returns.insert(b);
                    }
                    let mut ps = Vec::new();
                    crate::factgen::instantiate::term_places_of(t, &mut ps);
                    // The destination is a write: the first place.
                    let reads = if t.dest().is_some() {
                        ps.get(1..).unwrap_or_default()
                    } else {
                        &ps[..]
                    };
                    if reads.iter().any(&named) {
                        return None;
                    }
                }
            }
            for &r in &returns {
                for (b, blk) in self.result_sites(r) {
                    let Some(d) = self
                        .p
                        .body(b)
                        .and_then(|x| x.blocks.get(blk.index()))
                        .and_then(|x| x.term.kind.dest())
                    else {
                        continue;
                    };
                    if d.proj.iter().any(|s| matches!(s, weft_ir::Proj::Deref(_))) {
                        return None;
                    }
                    if self.can_hold_fns(b, d.local) {
                        names.insert(self.cell(b, d.local)?);
                    }
                }
            }
            if names.len() == before {
                break;
            }
        }
        Some(inner)
    }

    /// The terminators whose destination can get the result of body `r`.
    ///
    /// For a closure body whose value only goes to locals and to the callee
    /// of calls ([`Self::callee_sites`]): those calls. For the body of a
    /// function item that is not a value: the calls of the item. Else each
    /// terminator of the program with a destination.
    fn result_sites(&self, r: BodyId) -> Vec<(BodyId, BlockId)> {
        let p = self.p;
        let sites = match p.body(r).map(|x| x.kind) {
            Some(weft_ir::BodyKind::Closure(c)) => self.callee_sites(c),
            Some(weft_ir::BodyKind::Fn(f)) => self.item_sites(f),
            _ => None,
        };
        sites.unwrap_or_else(|| {
            terms(p)
                .filter(|(_, _, t)| t.dest().is_some())
                .map(|(b, k, _)| (b, k))
                .collect()
        })
    }

    /// The calls whose callee is the value of closure `c`, if each other use
    /// of the value is a `Live`, `Dead`, `Mention`, `Drop` or cleanup
    /// statement, or a copy or a move of the whole value into a whole local.
    /// `None` if a use can give the value to other code.
    fn callee_sites(&self, c: ClosureId) -> Option<Vec<(BodyId, BlockId)>> {
        let p = self.p;
        let mut names: BTreeSet<(BodyId, LocalId)> = BTreeSet::new();
        for (b, st) in stmts(p) {
            if let StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(k), _)) = &st.kind {
                if *k == c {
                    if !q.is_local() {
                        return None;
                    }
                    names.insert(self.cell(b, q.local)?);
                }
            }
        }
        loop {
            let before = names.len();
            for (b, st) in stmts(p) {
                let named = |q: &Place| self.cell(b, q.local).is_none_or(|x| names.contains(&x));
                match &st.kind {
                    StmtKind::Live(_)
                    | StmtKind::Dead(_)
                    | StmtKind::Mention(_)
                    | StmtKind::Drop(_)
                    | StmtKind::Consume(_)
                    | StmtKind::Uninit(_)
                    | StmtKind::UnwindValue(..)
                    | StmtKind::UnwindKont(_) => {}
                    StmtKind::Assign(q, rv) => {
                        let mut read = Vec::new();
                        rvalue_places(rv, &mut read);
                        if !read.iter().any(&named) {
                            continue;
                        }
                        let Rvalue::Use(Operand::Copy(x) | Operand::Move(x)) = rv else {
                            return None;
                        };
                        if !x.is_local() || !q.is_local() {
                            return None;
                        }
                        names.insert(self.cell(b, q.local)?);
                    }
                    _ => {
                        let mut ps = Vec::new();
                        crate::factgen::instantiate::stmt_places_of(st, &mut ps);
                        if ps.iter().any(&named) {
                            return None;
                        }
                    }
                }
            }
            if names.len() == before {
                break;
            }
        }
        let mut out = Vec::new();
        for (b, k, t) in terms(p) {
            let named = |q: &Place| self.cell(b, q.local).is_none_or(|x| names.contains(&x));
            if matches!(t, weft_ir::TermKind::Return)
                && self.cell(b, LocalId(0)).is_some_and(|x| names.contains(&x))
            {
                return None;
            }
            let mut ps = Vec::new();
            crate::factgen::instantiate::term_places_of(t, &mut ps);
            let reads = if t.dest().is_some() {
                ps.get(1..).unwrap_or_default()
            } else {
                &ps[..]
            };
            if !reads.iter().any(&named) {
                continue;
            }
            // Only the callee of a call of a function value, as a whole.
            let weft_ir::TermKind::Call {
                callee: weft_ir::Callee::Value(Operand::Copy(x) | Operand::Move(x)),
                args,
                ..
            } = t
            else {
                return None;
            };
            if !x.is_local() || !named(x) {
                return None;
            }
            let mut ops = Vec::new();
            for o in args {
                if let Operand::Copy(q) | Operand::Move(q) = o {
                    ops.push(q.clone());
                }
            }
            if ops.iter().any(&named) {
                return None;
            }
            out.push((b, k));
        }
        Some(out)
    }

    /// The calls of function item `f`, if no code uses `f` as a value.
    fn item_sites(&self, f: weft_ir::FnId) -> Option<Vec<(BodyId, BlockId)>> {
        let p = self.p;
        let is_f = |o: &Operand| matches!(o, Operand::Const(weft_ir::Const::Fn(g, _)) if *g == f);
        if p.bodies.iter().any(|b| {
            crate::factgen::instantiate::body_operands_of(b)
                .into_iter()
                .any(is_f)
        }) {
            return None;
        }
        let mut out = Vec::new();
        for (b, k, t) in terms(p) {
            if let weft_ir::TermKind::Call {
                callee: weft_ir::Callee::Fn(g, _),
                ..
            } = t
            {
                if *g == f {
                    out.push((b, k));
                }
            }
        }
        Some(out)
    }

    /// The cell of local `l` of body `b`: each upvar local goes to the local
    /// of the parent. `None` if the chain is broken.
    fn cell(&self, b: BodyId, l: LocalId) -> Option<(BodyId, LocalId)> {
        let (mut body, mut local) = (b, l);
        for _ in 0..=self.p.bodies.len() {
            match self.p.body(body)?.local_kind(local)? {
                LocalKind::Upvar(t) => {
                    body = self.p.body(body)?.parent?;
                    local = t;
                }
                _ => return Some((body, local)),
            }
        }
        None
    }

    /// True if local `l` of body `b` can hold a function value: its type
    /// holds one or names a type parameter. True if the type is not known.
    fn can_hold_fns(&self, b: BodyId, l: LocalId) -> bool {
        self.p
            .body(b)
            .and_then(|x| x.locals.get(l.index()))
            .is_none_or(|d| {
                d.props.callable
                    || d.props.generic
                    || self.tys.mentions_param(d.ty)
                    || crate::props::ir_has_fns(self.tys, d.ty)
            })
    }
}

/// Each statement of program `p`, with its body.
fn stmts(p: &Program) -> impl Iterator<Item = (BodyId, &weft_ir::Stmt)> + '_ {
    p.bodies.iter().enumerate().flat_map(|(bi, b)| {
        let id = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        b.blocks
            .iter()
            .flat_map(|blk| blk.stmts.iter())
            .map(move |st| (id, st))
    })
}

/// Each terminator of program `p`, with its body and its block.
fn terms(p: &Program) -> impl Iterator<Item = (BodyId, BlockId, &weft_ir::TermKind)> + '_ {
    p.bodies.iter().enumerate().flat_map(|(bi, b)| {
        let id = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        b.blocks.iter().enumerate().map(move |(ki, blk)| {
            (
                id,
                BlockId(u32::try_from(ki).unwrap_or(u32::MAX)),
                &blk.term.kind,
            )
        })
    })
}

/// Adds each place that rvalue `rv` reads to `out`.
fn rvalue_places(rv: &Rvalue, out: &mut Vec<Place>) {
    let op = |o: &Operand, out: &mut Vec<Place>| {
        if let Operand::Copy(q) | Operand::Move(q) = o {
            out.push(q.clone());
        }
    };
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => op(o, out),
        Rvalue::Binary(_, _, a, c) | Rvalue::Iter(weft_ir::IterSource::Range(a, c)) => {
            op(a, out);
            op(c, out);
        }
        Rvalue::Aggregate(_, os) | Rvalue::Concat(os) => {
            for o in os {
                op(o, out);
            }
        }
        Rvalue::Ref(q)
        | Rvalue::Len(q)
        | Rvalue::Discriminant(q)
        | Rvalue::ClosureIs(q, _)
        | Rvalue::Iter(weft_ir::IterSource::Elems(q)) => out.push(q.clone()),
    }
}

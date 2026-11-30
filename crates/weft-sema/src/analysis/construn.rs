//! The handled effects of the runs of a parameter for constant arguments
//! (plan stage R0z O97B, the class r09 of the review).
//!
//! A recursive function can run a function value only after a local handler
//! is around each run, but only for some values of its other arguments:
//!
//! ```text
//! fn quiet(f: fn(), n: u64) {
//!     if n > 0 { handle Log { .. } in { quiet(f, n - 1) } } else { f() }
//! }
//! ```
//!
//! The summary of `quiet` is for each value of `n`: the run of `f` in the
//! `else` arm has no local handler around it (`Run::handled` is empty). For
//! the call `quiet(report, 2)`, the base run is reached only through two
//! recursive calls, each in the handled body. [`const_run_handled`] follows
//! the blocks of the function with the constant arguments of the call, and
//! gives the effects that a local handler serves around each run of the
//! parameter that it can reach.
//!
//! The walk is small and stops (gives `None`) on each construct that it
//! does not model: a loop, a recursion with the same arguments, a value of
//! the parameter that goes to other code, a reference to a local that it
//! follows, a closure, clause or other body that names the parameter.

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{
    BinOp, BlockId, BodyId, BodyKind, Callee, CapArgs, Const, FnId, LocalId, LocalKind, Operand,
    Place, Program, Rvalue, StmtKind, TermKind, TyTable,
};

/// The most steps (blocks) of one walk.
const FUEL: usize = 4096;

/// The most nested recursive calls of one walk.
const DEPTH: usize = 64;

/// A value that the walk knows: an integer or a boolean (`0` or `1`), or
/// the function value of the parameter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Val {
    /// An integer or a boolean.
    Int(i128),
    /// The value of the followed parameter.
    Param,
}

/// The values of the locals, by the owner local (`alpha::owner_local`).
type Env = BTreeMap<(BodyId, LocalId), Val>;

/// The effects that a local handler serves around each run of parameter
/// `param` of function item `f`, for a call with arguments `args` (`None`:
/// the walk does not know the value).
///
/// The result is a must set (the intersection over each run that the walk
/// reaches). `None` if the walk does not know, or reaches no run.
pub fn const_run_handled(
    p: &Program,
    tys: &TyTable,
    f: FnId,
    param: u32,
    args: &[Option<i128>],
) -> Option<BTreeSet<String>> {
    let root = p.fns.get(f.index())?.body?;
    let scan = scan(p, root)?;
    let mut w = Walk {
        p,
        tys,
        f,
        root,
        param,
        scan,
        fuel: FUEL,
        stack: Vec::new(),
        out: None,
    };
    w.call(args.to_vec(), &BTreeSet::new())?;
    w.out
}

/// The locals that a body which the walk does not follow can see or change.
#[derive(Default)]
struct Scan {
    /// The owner locals that a body in the function other than its own
    /// body and its handled bodies names (a clause, a scope body): such a
    /// body can run the value of the local where the walk does not look.
    shared: BTreeSet<(BodyId, LocalId)>,
    /// The owner locals that a body other than their owner body writes (a
    /// clause, a handled body, a scope body, through an upvar), or that a
    /// body takes a reference to: the walk does not know when they change.
    unstable: BTreeSet<(BodyId, LocalId)>,
}

/// The [`Scan`] of the bodies in function body `root`. `None` if a closure
/// is made in the function (it can capture a local and change it).
fn scan(p: &Program, root: BodyId) -> Option<Scan> {
    if p.closures
        .iter()
        .any(|c| super::clause::inside(p, c.maker, root))
    {
        return None;
    }
    let mut out = Scan::default();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).ok()?);
        if !super::clause::inside(p, bid, root) {
            continue;
        }
        let owner = |l: LocalId| crate::factgen::alpha::owner_local(p, bid, l).ok();
        if bid != root && !matches!(b.kind, BodyKind::Handled(_)) {
            for li in 0..b.locals.len() {
                out.shared.insert(owner(LocalId(u32::try_from(li).ok()?))?);
            }
        }
        let write = |pl: &Place, out: &mut Scan| -> Option<()> {
            let k = owner(pl.local)?;
            if k.0 != bid {
                out.unstable.insert(k);
            }
            Some(())
        };
        for blk in &b.blocks {
            for st in &blk.stmts {
                match &st.kind {
                    StmtKind::Assign(pl, rv) => {
                        write(pl, &mut out)?;
                        if let Rvalue::Ref(r) = rv {
                            out.unstable.insert(owner(r.local)?);
                        }
                    }
                    StmtKind::Drop(pl) | StmtKind::Uninit(pl) => write(pl, &mut out)?,
                    _ => {}
                }
            }
            if let Some(d) = blk.term.kind.dest() {
                write(d, &mut out)?;
            }
        }
    }
    Some(out)
}

/// The state of one walk.
struct Walk<'a> {
    p: &'a Program,
    tys: &'a TyTable,
    f: FnId,
    root: BodyId,
    param: u32,
    scan: Scan,
    fuel: usize,
    /// The arguments of each recursive call on the path.
    stack: Vec<Vec<Option<i128>>>,
    /// The intersection of the handled sets of the runs.
    out: Option<BTreeSet<String>>,
}

impl Walk<'_> {
    /// Walks one call of `f` with arguments `args`, with the effects
    /// `above` served by the local handlers of the frames of `f` above it.
    fn call(&mut self, args: Vec<Option<i128>>, above: &BTreeSet<String>) -> Option<()> {
        if self.stack.len() >= DEPTH || self.stack.contains(&args) {
            return None;
        }
        let rb = self.p.body(self.root)?;
        let mut env = Env::new();
        for (li, l) in rb.locals.iter().enumerate() {
            let LocalKind::Param(j) = l.kind else {
                continue;
            };
            let id = (self.root, LocalId(u32::try_from(li).ok()?));
            if j == self.param {
                self.set(&mut env, id, Val::Param)?;
            } else if let Some(v) = args.get(j as usize).copied().flatten() {
                self.set(&mut env, id, Val::Int(v))?;
            }
        }
        self.stack.push(args);
        let mut path = Vec::new();
        self.block(self.root, BlockId(0), env, above, &mut path)?;
        self.stack.pop();
        Some(())
    }

    /// Sets the value of owner local `k`. `None` if the value of the
    /// parameter goes to a local that a body which the walk does not follow
    /// names. An integer of an unstable local is not kept.
    fn set(&self, env: &mut Env, k: (BodyId, LocalId), v: Val) -> Option<()> {
        match v {
            Val::Param if self.scan.shared.contains(&k) => return None,
            Val::Int(_) if self.scan.unstable.contains(&k) => {
                env.remove(&k);
                return Some(());
            }
            _ => {}
        }
        env.insert(k, v);
        Some(())
    }

    /// The owner local of `l` of body `b`.
    fn owner(&self, b: BodyId, l: LocalId) -> Option<(BodyId, LocalId)> {
        crate::factgen::alpha::owner_local(self.p, b, l).ok()
    }

    /// The value of operand `o` of body `b`.
    fn val(&self, b: BodyId, o: &Operand, env: &Env) -> Option<Val> {
        match o {
            Operand::Const(Const::Int(v, _)) => Some(Val::Int(*v)),
            Operand::Const(Const::Bool(x)) => Some(Val::Int(i128::from(*x))),
            Operand::Copy(pl) | Operand::Move(pl) if pl.proj.is_empty() => {
                env.get(&self.owner(b, pl.local)?).copied()
            }
            Operand::Const(_) | Operand::Copy(_) | Operand::Move(_) => None,
        }
    }

    /// True if operand `o` of body `b` names the parameter (also below a
    /// projection).
    fn is_param(&self, b: BodyId, o: &Operand, env: &Env) -> bool {
        match o {
            Operand::Copy(pl) | Operand::Move(pl) => self
                .owner(b, pl.local)
                .is_some_and(|k| env.get(&k) == Some(&Val::Param)),
            Operand::Const(_) => false,
        }
    }

    /// The place `pl` of body `b` gets a value the walk does not know.
    /// `None` if it is the parameter.
    fn forget(&self, b: BodyId, pl: &Place, env: &mut Env) -> Option<()> {
        let k = self.owner(b, pl.local)?;
        if env.get(&k) == Some(&Val::Param) {
            return None;
        }
        env.remove(&k);
        Some(())
    }

    /// Walks the blocks from block `at` of body `b`.
    fn block(
        &mut self,
        b: BodyId,
        at: BlockId,
        mut env: Env,
        above: &BTreeSet<String>,
        path: &mut Vec<(BodyId, BlockId)>,
    ) -> Option<()> {
        // A loop: the walk does not know how many times it runs.
        if path.contains(&(b, at)) {
            return None;
        }
        self.fuel = self.fuel.checked_sub(1)?;
        let p = self.p;
        let blk = p.body(b)?.blocks.get(at.index())?;
        for st in &blk.stmts {
            self.stmt(b, &st.kind, &mut env)?;
        }
        path.push((b, at));
        let r = self.term(b, &blk.term.kind, env, above, path);
        path.pop();
        r
    }

    /// Applies statement `k` of body `b` to `env`.
    fn stmt(&self, b: BodyId, k: &StmtKind, env: &mut Env) -> Option<()> {
        match k {
            StmtKind::Assign(pl, rv) => {
                if let Rvalue::Ref(r) = rv {
                    // A reference to a local that the walk follows: a write
                    // through it is not seen.
                    if env.contains_key(&self.owner(b, r.local)?) {
                        return None;
                    }
                }
                if let Rvalue::Use(o) = rv {
                    if self.is_param(b, o, env) {
                        if !pl.proj.is_empty() {
                            return None;
                        }
                        let k = self.owner(b, pl.local)?;
                        return self.set(env, k, Val::Param);
                    }
                }
                let mut named = false;
                crate::irbuild::closure::each_operand_rv(rv, &mut |o| {
                    named |= self.is_param(b, o, env);
                });
                if named {
                    return None;
                }
                let v = self.rvalue(b, rv, env);
                if pl.proj.is_empty() {
                    let k = self.owner(b, pl.local)?;
                    if env.get(&k) == Some(&Val::Param) {
                        return None;
                    }
                    if let Some(v) = v {
                        self.set(env, k, Val::Int(v))
                    } else {
                        env.remove(&k);
                        Some(())
                    }
                } else {
                    self.forget(b, pl, env)
                }
            }
            StmtKind::Drop(pl) | StmtKind::Uninit(pl) => self.forget(b, pl, env),
            StmtKind::Print(ops) => {
                if ops.iter().any(|o| self.is_param(b, o, env)) {
                    return None;
                }
                Some(())
            }
            StmtKind::Bounds(_, o) => {
                if self.is_param(b, o, env) {
                    return None;
                }
                Some(())
            }
            _ => Some(()),
        }
    }

    /// The integer value of right side `rv`, if the walk knows it.
    fn rvalue(&self, b: BodyId, rv: &Rvalue, env: &Env) -> Option<i128> {
        let int = |o: &Operand| match self.val(b, o, env) {
            Some(Val::Int(v)) => Some(v),
            _ => None,
        };
        match rv {
            Rvalue::Use(o) => int(o),
            Rvalue::Binary(op, ty, x, y) => {
                let (x, y) = (int(x)?, int(y)?);
                let v = match op {
                    BinOp::Add => x.checked_add(y)?,
                    BinOp::Sub => x.checked_sub(y)?,
                    BinOp::Mul => x.checked_mul(y)?,
                    BinOp::Eq => i128::from(x == y),
                    BinOp::Ne => i128::from(x != y),
                    BinOp::Lt => i128::from(x < y),
                    BinOp::Le => i128::from(x <= y),
                    BinOp::Gt => i128::from(x > y),
                    BinOp::Ge => i128::from(x >= y),
                    BinOp::Div | BinOp::Rem => return None,
                };
                // A result out of the range of its type is a fault at run
                // time: the walk does not follow it.
                if let Some(t) = ty {
                    let (lo, hi) = t.range();
                    if v < lo || v > hi {
                        return None;
                    }
                }
                Some(v)
            }
            _ => None,
        }
    }

    /// Walks terminator `k` of body `b`.
    fn term(
        &mut self,
        b: BodyId,
        k: &TermKind,
        mut env: Env,
        above: &BTreeSet<String>,
        path: &mut Vec<(BodyId, BlockId)>,
    ) -> Option<()> {
        match k {
            TermKind::Goto(t) => self.block(b, *t, env, above, path),
            TermKind::Switch {
                on,
                arms,
                otherwise,
            } => {
                if self.is_param(b, on, &env) {
                    return None;
                }
                if let Some(Val::Int(v)) = self.val(b, on, &env) {
                    let t = arms
                        .iter()
                        .find(|(x, _)| i128::try_from(*x).ok() == Some(v))
                        .map_or(*otherwise, |(_, t)| *t);
                    return self.block(b, t, env, above, path);
                }
                for t in k.normal_successors() {
                    self.block(b, t, env.clone(), above, path)?;
                }
                Some(())
            }
            TermKind::Return | TermKind::UnwindExit | TermKind::Unreachable => Some(()),
            TermKind::Call {
                callee,
                args,
                caps,
                dest,
                next,
                ..
            } => {
                let served = |s: &Self| -> Option<BTreeSet<String>> {
                    let CapArgs::Lexical(e) = caps else {
                        return None;
                    };
                    let mut x = crate::factgen::frames::served_in(s.p, s.tys, *e);
                    x.extend(above.iter().cloned());
                    Some(x)
                };
                let named: Vec<usize> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, o)| self.is_param(b, o, &env))
                    .map(|(i, _)| i)
                    .collect();
                match callee {
                    Callee::Value(o) if self.is_param(b, o, &env) => {
                        if !named.is_empty() {
                            return None;
                        }
                        let s = served(self)?;
                        self.out = Some(match self.out.take() {
                            None => s,
                            Some(acc) => acc.intersection(&s).cloned().collect(),
                        });
                    }
                    Callee::Fn(g, _) if *g == self.f && named == [self.param as usize] => {
                        let s = served(self)?;
                        let vals: Vec<Option<i128>> = args
                            .iter()
                            .map(|o| match self.val(b, o, &env) {
                                Some(Val::Int(v)) => Some(v),
                                _ => None,
                            })
                            .collect();
                        self.call(vals, &s)?;
                    }
                    Callee::Value(_) | Callee::Fn(..) => {
                        if !named.is_empty() {
                            return None;
                        }
                    }
                }
                self.forget(b, dest, &mut env)?;
                match next {
                    Some(t) => self.block(b, *t, env, above, path),
                    None => Some(()),
                }
            }
            TermKind::Handle {
                handler,
                dest,
                next,
                ..
            } => {
                let h = self.p.handlers.get(handler.index())?;
                // A `multi` clause can resume the handled body more than once:
                // the second run sees the writes of the first.
                if h.multi {
                    return None;
                }
                let handled = h.handled;
                // A clause can run at each perform of the handled body: the
                // locals that it writes have values the walk does not know.
                for c in &h.clauses {
                    self.forget_writes(c.1, &mut env)?;
                }
                // The handled body runs with the same locals (its upvars).
                let mut inner = Vec::new();
                self.block(handled, BlockId(0), env.clone(), above, &mut inner)?;
                // The locals that the handled body writes have values the
                // walk does not know after it.
                self.forget_writes(handled, &mut env)?;
                self.forget(b, dest, &mut env)?;
                self.block(b, *next, env, above, path)
            }
            _ => {
                let mut named = false;
                crate::irbuild::closure::each_operand_term(k, &mut |o| {
                    named |= self.is_param(b, o, &env);
                });
                if named {
                    return None;
                }
                if let Some(d) = k.dest() {
                    self.forget(b, d, &mut env)?;
                }
                for t in k.normal_successors() {
                    self.block(b, t, env.clone(), above, path)?;
                }
                Some(())
            }
        }
    }

    /// Forgets each local that a statement or terminator of body `body` (or
    /// of a body in it) writes.
    fn forget_writes(&self, body: BodyId, env: &mut Env) -> Option<()> {
        for (bi, x) in self.p.bodies.iter().enumerate() {
            let bid = BodyId(u32::try_from(bi).ok()?);
            if !super::clause::inside(self.p, bid, body) {
                continue;
            }
            for blk in &x.blocks {
                for st in &blk.stmts {
                    if let StmtKind::Assign(pl, _) | StmtKind::Drop(pl) | StmtKind::Uninit(pl) =
                        &st.kind
                    {
                        self.forget(bid, pl, env)?;
                    }
                }
                if let Some(d) = blk.term.kind.dest() {
                    self.forget(bid, d, env)?;
                }
            }
        }
        Some(())
    }
}

//! The effect rows of the functions that do not state them (plan stage R3).
//!
//! A function with no stated row gets two parts of a row from its body:
//!
//! - `named`: the effects that the body performs and that no `handle` of the
//!   body around the perform takes. A perform, a call of a function item (the
//!   `named` part of the item), a call of a value whose type states a row, a
//!   task (`spawn`, `join` and `scope` perform `Async`, `fork` performs
//!   `Par`), and the item that a callee runs (an argument at a passthrough
//!   parameter of the callee) count. A closure keeps the handlers of the
//!   place where it is made, so the effects of each closure that the body
//!   makes count, also if the body does not call it. `sim.run` handles each
//!   standard effect of its block.
//! - `passthrough`: the function parameters that the body can run: it calls
//!   them, gives them to a callee that runs them, or runs a local value or a
//!   closure that can hold or call them. A closure that the body only
//!   returns or stores does not count.
//!
//! The row is a type: it comes from the THIR tables (names, calls,
//! `handle`s), not from the flow of the values. Where the tables do not show
//! which value a local holds, the rule is wide: a call of a local with no
//! row counts each function item and each function parameter that the body
//! uses as a value. The rows only grow, so the fixpoint over the functions
//! ends. The `ir` pipeline infers the rest of each summary itself
//! (`crate::analysis`). The row of a function item used as a value is the
//! closed `named` part (`body::expr`).

use std::collections::BTreeSet;

use weft_syntax::ast::{Block, Expr, ExprKind, Stmt, StmtKind};

use crate::ids::FnId;
use crate::program::{FnSig, Program};
use crate::thir::{Binder, Callee, Res, Tables};
use crate::types::Ty;

/// Infers the rows of the functions `fns` that state no row, into `sigs`.
///
/// A first lowering of each function gives its THIR tables, with no row for
/// a function item that states none (`body::Lower::with_open_item_rows`).
/// The rows come from the tables ([`infer`]). `library(f)` is true if `f` is
/// in a library.
pub fn infer_program(
    prog: &Program,
    sigs: &mut [FnSig],
    fns: &[FnId],
    library: &dyn Fn(FnId) -> bool,
) {
    let mut tys = crate::types::ir_ty_table(prog).unwrap_or_else(|_| weft_ir::TyTable::new());
    let first: Vec<Tables> = fns
        .iter()
        .map(|&f| {
            let l = crate::body::Lower::new(
                prog,
                sigs,
                prog.fns[f].module,
                &prog.fns[f].path,
                library(f),
            )
            .with_open_item_rows()
            .lower_fn(f);
            crate::thir::record::build(prog, &mut tys, *l.thir, &l.facts.vars)
        })
        .collect();
    let tables: Vec<&Tables> = first.iter().collect();
    infer(prog, sigs, fns, &tables, &tys);
}

/// Infers the rows of the functions `fns` that state no row. `tables[i]`
/// are the THIR tables of the body of `fns[i]`, and `tys` their types.
pub fn infer(
    prog: &Program,
    sigs: &mut [FnSig],
    fns: &[FnId],
    tables: &[&Tables],
    tys: &weft_ir::TyTable,
) {
    // A fixpoint: each row only grows, and its sets are finite (the effects
    // of the program and the parameters of the function), so the loop ends.
    loop {
        let mut grew = false;
        for (&f, t) in fns.iter().zip(tables) {
            if sigs[f.index()].declared {
                continue;
            }
            let Some(body) = prog.fns[f].decl.body.as_ref() else {
                continue;
            };
            let mut w = Walk {
                prog,
                sigs,
                f,
                t,
                tys,
                handled: Vec::new(),
                named: BTreeSet::new(),
                pass: BTreeSet::new(),
                items: Vec::new(),
                runs_local: false,
                depth: 0,
                params_used: BTreeSet::new(),
                closure_pass: BTreeSet::new(),
                closure_runs: false,
            };
            w.block(body);
            if w.runs_local {
                for (g, handled) in std::mem::take(&mut w.items) {
                    let named = &w.sigs[g.index()].effects.named;
                    w.named
                        .extend(named.iter().filter(|n| !handled.contains(n)).cloned());
                }
                let used = std::mem::take(&mut w.params_used);
                w.pass.extend(used);
                w.closure_runs = true;
            }
            if w.closure_runs {
                let more = std::mem::take(&mut w.closure_pass);
                w.pass.extend(more);
            }
            let (named, pass) = (w.named, w.pass);
            let sig = &mut sigs[f.index()];
            let before = (sig.effects.named.len(), sig.effects.passthrough.len());
            sig.effects.named.extend(named);
            sig.effects.passthrough.extend(pass);
            grew |= (sig.effects.named.len(), sig.effects.passthrough.len()) != before;
        }
        if !grew {
            return;
        }
    }
}

/// A walk of one body.
struct Walk<'a> {
    prog: &'a Program,
    sigs: &'a [FnSig],
    f: FnId,
    t: &'a Tables,
    tys: &'a weft_ir::TyTable,
    /// The identities of the effects that a `handle` around takes.
    handled: Vec<String>,
    named: BTreeSet<String>,
    pass: BTreeSet<usize>,
    /// The function items that the body uses as values, each with the
    /// effects that a `handle` around the use takes.
    items: Vec<(FnId, Vec<String>)>,
    /// The body calls a local with no row that is not a parameter.
    runs_local: bool,
    /// The number of closures around the walk.
    depth: usize,
    /// The function parameters that the body itself uses as values.
    params_used: BTreeSet<usize>,
    /// The function parameters that a closure of the body calls.
    closure_pass: BTreeSet<usize>,
    /// The body can run a closure that it makes.
    closure_runs: bool,
}

impl Walk<'_> {
    fn add(&mut self, e: &str) {
        if !self.handled.iter().any(|h| h == e) {
            self.named.insert(e.to_string());
        }
    }

    fn block(&mut self, b: &Block) {
        for s in &b.stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { init, .. } => {
                if let Some(e) = init {
                    self.expr(e);
                }
            }
            StmtKind::Expr(e) | StmtKind::Assert(e) | StmtKind::Return(Some(e)) => self.expr(e),
            StmtKind::Assign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            StmtKind::While { cond, body } => {
                self.expr(cond);
                self.block(body);
            }
            StmtKind::For { iter, body, .. } => {
                self.expr(iter);
                self.block(body);
            }
            StmtKind::Loop(b) => self.block(b),
            StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue => {}
        }
    }

    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Lit(_) => {}
            ExprKind::Name(_) => match self.t.res.get(&e.id) {
                Some(Res::Fn { item, .. }) => {
                    self.items.push((*item, self.handled.clone()));
                }
                Some(Res::Local(b)) => {
                    if let Some(j) = self.fn_param(*b) {
                        if self.depth == 0 {
                            self.params_used.insert(j);
                        }
                    }
                }
                _ => {}
            },
            ExprKind::Field { base, .. } => self.expr(base),
            ExprKind::Index { base, index } => {
                self.expr(base);
                if let Some(i) = index {
                    self.expr(i);
                }
            }
            ExprKind::Call {
                callee,
                args,
                trailing,
            } => {
                if !matches!(callee.kind, ExprKind::Name(_)) {
                    self.expr(callee);
                }
                if self.is_sim_run(e) {
                    self.sim_run(args, trailing.as_deref());
                    return;
                }
                let mut given: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
                given.extend(trailing.as_deref());
                for a in &given {
                    self.expr(a);
                }
                self.call(e, &given);
            }
            ExprKind::MethodCall {
                receiver,
                args,
                trailing,
                ..
            } => {
                if self.is_sim_run(e) {
                    self.sim_run(args, trailing.as_deref());
                    return;
                }
                self.expr(receiver);
                let mut given: Vec<&Expr> = args.iter().map(|a| &a.value).collect();
                given.extend(trailing.as_deref());
                for a in &given {
                    self.expr(a);
                }
                self.call(e, &given);
            }
            ExprKind::Unary { expr, .. } => self.expr(expr),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            ExprKind::Range { lo, hi } => {
                self.expr(lo);
                self.expr(hi);
            }
            ExprKind::Tuple(xs) | ExprKind::Array(xs) => {
                for x in xs {
                    self.expr(x);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, x) in fields {
                    self.expr(x);
                }
            }
            ExprKind::Closure { body, .. } => {
                self.depth += 1;
                self.expr(body);
                self.depth -= 1;
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Scope { body, .. } => {
                self.add("Async");
                self.block(body);
            }
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond);
                self.block(then);
                if let Some(x) = else_ {
                    self.expr(x);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for a in arms {
                    self.expr(&a.body);
                }
            }
            ExprKind::Handle { clauses, body, .. } => {
                for c in clauses {
                    self.block(&c.body);
                }
                let id = self.t.handle.get(&e.id).map(|h| h.identity.clone());
                if let Some(id) = &id {
                    self.handled.push(id.clone());
                }
                self.expr(body);
                if id.is_some() {
                    self.handled.pop();
                }
            }
        }
    }

    /// `sim.run(args) { block }`: the simulation runs the block once, and
    /// it handles every standard effect of the block.
    fn sim_run(&mut self, args: &[weft_syntax::ast::Arg], trailing: Option<&Expr>) {
        for a in args {
            self.expr(&a.value);
        }
        let n = self.handled.len();
        self.handled
            .extend(crate::effects::STD_EFFECTS.iter().map(|x| (*x).to_string()));
        match trailing.map(|t| &t.kind) {
            Some(ExprKind::Closure { body, .. }) => self.expr(body),
            Some(_) => {
                if let Some(t) = trailing {
                    self.expr(t);
                }
            }
            None => {}
        }
        self.handled.truncate(n);
    }

    /// True if call `e` is `sim.run`.
    fn is_sim_run(&self, e: &Expr) -> bool {
        let Some(Callee::Item { item, .. }) = self.t.call.get(&e.id).map(|c| &c.callee) else {
            return false;
        };
        let def = &self.prog.fns[*item];
        def.is_std && def.path == "run" && self.prog.mods[def.module].name == "sim"
    }

    /// The effects of call `e` with the arguments `given` (the trailing block
    /// last).
    fn call(&mut self, e: &Expr, given: &[&Expr]) {
        let Some(info) = self.t.call.get(&e.id) else {
            return;
        };
        match &info.callee {
            Callee::Op { effect, .. } => {
                if let Some(d) = self.tys.effects().get(effect.index()) {
                    let id = d.identity.clone();
                    self.add(&id);
                }
            }
            Callee::Item { item, .. } => {
                let sig = &self.sigs[item.index()];
                for n in sig.effects.named.clone() {
                    self.add(&n);
                }
                let skip = usize::from(info.recv.is_some());
                for p in sig.effects.passthrough.clone() {
                    if p < skip {
                        continue;
                    }
                    let arg = info
                        .args
                        .get(p - skip)
                        .copied()
                        .flatten()
                        .and_then(|k| given.get(k as usize));
                    if let Some(a) = arg {
                        self.value(a);
                    }
                }
            }
            Callee::Value(b) => {
                let param = self.fn_param(*b).is_some();
                self.binding_called(*b);
                // A function parameter can run what the call gives it.
                if param {
                    for a in given {
                        self.value(a);
                    }
                }
            }
            Callee::Builtin(b) => {
                match b {
                    crate::thir::Builtin::Spawn | crate::thir::Builtin::Join => self.add("Async"),
                    crate::thir::Builtin::Fork => self.add("Par"),
                    crate::thir::Builtin::Print | crate::thir::Builtin::Detach => {}
                }
                if matches!(b, crate::thir::Builtin::Spawn | crate::thir::Builtin::Fork) {
                    for a in given {
                        self.value(a);
                    }
                }
            }
            Callee::Resume(_) | Callee::Struct { .. } | Callee::Variant { .. } => {}
        }
    }

    /// The effects of a call of the value in binding `b`.
    fn binding_called(&mut self, b: crate::thir::BindingId) {
        let Some(bind) = self.t.binding_of(b) else {
            return;
        };
        let Some(weft_ir::Ty::Fn(fty)) = self.tys.try_get(bind.ty) else {
            return;
        };
        if let Some(row) = &fty.row {
            for e in row {
                if let Some(d) = self.tys.effects().get(e.index()) {
                    let id = d.identity.clone();
                    self.add(&id);
                }
            }
        }
        match (self.fn_param(b), &fty.row) {
            (Some(j), _) => {
                if self.depth == 0 {
                    self.pass.insert(j);
                } else {
                    self.closure_pass.insert(j);
                }
            }
            (None, None) => {
                if self.depth == 0 {
                    self.runs_local = true;
                }
            }
            (None, Some(_)) => {}
        }
    }

    /// The index of the function parameter that binding `b` is, if its type
    /// is a function type.
    fn fn_param(&self, b: crate::thir::BindingId) -> Option<usize> {
        let bind = self.t.binding_of(b)?;
        let Binder::Param(j) = bind.binder else {
            return None;
        };
        let j = j as usize;
        self.sigs[self.f.index()]
            .params
            .get(j)
            .is_some_and(|p| matches!(&p.ty, Ty::Fn(_)))
            .then_some(j)
    }

    /// The effects of the value of argument `a` that a callee runs.
    fn value(&mut self, a: &Expr) {
        if let ExprKind::Closure { .. } = &a.kind {
            self.closure_runs = true;
            return;
        }
        let ExprKind::Name(_) = &a.kind else {
            return;
        };
        match self.t.res.get(&a.id) {
            Some(Res::Fn { item, .. }) => {
                for n in self.sigs[item.index()].effects.named.clone() {
                    self.add(&n);
                }
            }
            Some(Res::Local(b)) => {
                if let Some(j) = self.fn_param(*b) {
                    if self.depth == 0 {
                        self.pass.insert(j);
                    }
                } else if self.depth == 0 {
                    let no_row = self.t.binding_of(*b).is_some_and(|x| {
                        matches!(self.tys.try_get(x.ty), Some(weft_ir::Ty::Fn(f)) if f.row.is_none())
                    });
                    if no_row {
                        self.runs_local = true;
                    }
                }
            }
            _ => {}
        }
    }
}

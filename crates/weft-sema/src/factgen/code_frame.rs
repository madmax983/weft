//! The frame of a task that runs code of a caller (stage RCODE-P3, issue
//! #101, census rows 93 and 94).
//!
//! A function item `F(g, f, ..)` spawns the task `|| g(f)`. The task runs
//! the code `g` of a caller, and `g` gets the value `f`. Two refusals of
//! `templates::two_runs` keep such a spawn in the fallback:
//!
//! - R-CODE: the run node of the parameter in the body of the code has no
//!   accesses of the value. Since RCODE-P1, an S-via seed gives the body of
//!   the code these accesses, if the code is a closure with no captures.
//! - R-ORDER: the task runs two keys (`g` and `f`), so the app of `g` is
//!   `again` with `order`. The app of code of a caller has no accesses in
//!   `F`: the caller checks the code at its call.
//!
//! [`clear`] is true only for a frame where both refusals guard nothing:
//! each run of `F` gives `g` a closure with an S-via seed that only runs its
//! parameter (C1, C2), and the frame of the spawn has no other task, closure
//! or call (S5 of the design review). Each other spawn keeps both refusals.

use weft_ir::{
    AggKind, BodyId, BodyKind, Callee, ClosureId, Const, LocalId, LocalKind, Operand, Program,
    Rvalue, StmtKind, TermKind, Ty, TyId, TyTable,
};

/// True if the spawn in body `body` with the task operand `task` has the
/// frame of this module: R-CODE and R-ORDER guard nothing for the apps of
/// code of a caller of its task.
pub fn clear(p: &Program, tys: &TyTable, body: BodyId, task: &Operand) -> bool {
    clear_of(p, tys, body, task).is_some()
}

/// [`clear`], with `None` for each failed condition.
fn clear_of(p: &Program, tys: &TyTable, body: BodyId, task: &Operand) -> Option<()> {
    // The function item F, its root body, and no copy of it.
    let root = super::handlers::splice_root(p, body);
    let BodyKind::Fn(fid) = p.body(root)?.kind else {
        return None;
    };
    let decl = p.fns.get(fid.index())?;
    if decl.generics != 0 || decl.body != Some(root) {
        return None;
    }
    let copies = p
        .bodies
        .iter()
        .filter(|b| b.kind == BodyKind::Fn(fid))
        .count();
    if copies != 1 {
        return None;
    }
    // The task operand: a temporary that the one literal of c0 writes.
    let Operand::Move(t) = task else {
        return None;
    };
    if !t.is_local() {
        return None;
    }
    let tb = p.body(body)?;
    if !matches!(tb.locals.get(t.local.index())?.kind, LocalKind::Temp(_)) {
        return None;
    }
    let mut c0 = None;
    let mut writes = 0usize;
    for blk in &tb.blocks {
        for st in &blk.stmts {
            if let StmtKind::Assign(q, rv) = &st.kind {
                if q.local == t.local {
                    writes += 1;
                    if let (true, Rvalue::Aggregate(AggKind::Closure(c), _)) = (q.is_local(), rv) {
                        c0 = Some(*c);
                    }
                }
            }
        }
        if blk.term.kind.dest().is_some_and(|q| q.local == t.local) {
            return None;
        }
    }
    let c0 = c0?;
    if writes != 1 {
        return None;
    }
    let d0 = p.closures.get(c0.index())?;
    if d0.maker != body {
        return None;
    }
    // S5 (a): the bodies of F are its root, its scope bodies and the body of
    // c0. The body of c0 has no body inside it.
    let inner = super::instantiate::inner_bodies(p, root);
    for &b in &inner {
        let k = p.body(b)?.kind;
        if b != d0.body && !matches!(k, BodyKind::Scope(_)) {
            return None;
        }
    }
    if !inner.contains(&d0.body) {
        return None;
    }
    let mut frame: Vec<BodyId> = vec![root];
    frame.extend(inner.iter().copied());
    // The parameters of F that can hold a function: exactly `pg` and `pf`.
    let rb = p.body(root)?;
    let fn_params: Vec<(usize, LocalId)> = rb
        .params
        .iter()
        .enumerate()
        .filter(|(_, l)| {
            rb.locals
                .get(l.index())
                .is_none_or(|x| crate::props::ir_has_fns(tys, x.ty))
        })
        .map(|(i, l)| (i, *l))
        .collect();
    let [(ia, la), (ib, lb)] = fn_params.as_slice() else {
        return None;
    };
    // S5 (c): the one call of c0 is `env.kg(env.kf)`.
    let (kg, kf) = code_call(p, d0.body)?;
    let src = |k: u32| -> Option<LocalId> {
        let cap = d0.captures.get(usize::try_from(k).ok()?)?;
        if !cap.source.is_local() {
            return None;
        }
        param_of(p, body, root, cap.source.local)
    };
    let (sg, sf) = (src(kg)?, src(kf)?);
    let (pg, pf) = if (sg, sf) == (*la, *lb) {
        (*ia, *ib)
    } else if (sg, sf) == (*lb, *la) {
        (*ib, *ia)
    } else {
        return None;
    };
    // The types: `pf: fn()` and `pg: fn(fn())`.
    let ty_of = |l: LocalId| rb.locals.get(l.index()).map(|x| x.ty);
    let pf_ty = ty_of(*rb.params.get(pf)?)?;
    let pg_ty = ty_of(*rb.params.get(pg)?)?;
    if !unit_fn(tys, pf_ty, &[]) || !unit_fn(tys, pg_ty, &[pf_ty]) {
        return None;
    }
    // S5 (b), (c): one spawn in the frame and no other task, call, perform
    // or handler; (d): the parameters of function type only go into c0.
    let fnl: Vec<LocalId> = vec![*la, *lb];
    for &b in &frame {
        let bd = p.body(b)?;
        for blk in &bd.blocks {
            let ok = match &blk.term.kind {
                TermKind::Goto(_)
                | TermKind::Switch { .. }
                | TermKind::Return
                | TermKind::UnwindExit
                | TermKind::Unreachable
                | TermKind::Scope { .. }
                | TermKind::ScopeWait { .. } => true,
                TermKind::Spawn { task: o, .. } => b == body && o == task,
                TermKind::Call { .. } => b == d0.body,
                _ => false,
            };
            if !ok {
                return None;
            }
            if b == d0.body {
                continue;
            }
            for st in &blk.stmts {
                if matches!(st.kind, StmtKind::Live(_) | StmtKind::Dead(_)) {
                    continue;
                }
                // The cleanup chain finishes a parameter that can hold a
                // function value on an abort (`docs/ir.md` 5.1.6): the value
                // goes nowhere, as at its `Dead`.
                if let StmtKind::UnwindValue(q, weft_ir::UnwindAction::Drop) = &st.kind {
                    if blk.cleanup && q.is_local() {
                        continue;
                    }
                }
                if let StmtKind::Assign(_, Rvalue::Aggregate(AggKind::Closure(c), _)) = &st.kind {
                    if *c == c0 {
                        continue;
                    }
                    return None;
                }
                let mut ps = Vec::new();
                super::instantiate::stmt_places_of(st, &mut ps);
                if ps.iter().any(|q| names_fn_param(p, b, root, q.local, &fnl)) {
                    return None;
                }
            }
            let mut ps = Vec::new();
            super::instantiate::term_places_of(&blk.term.kind, &mut ps);
            let spawn = matches!(blk.term.kind, TermKind::Spawn { .. });
            if !spawn && ps.iter().any(|q| names_fn_param(p, b, root, q.local, &fnl)) {
                return None;
            }
        }
    }
    // The spawn is the only spawn of F.
    let spawns = frame
        .iter()
        .filter_map(|&b| p.body(b))
        .flat_map(|bd| bd.blocks.iter())
        .filter(|blk| matches!(blk.term.kind, TermKind::Spawn { .. }))
        .count();
    if spawns != 1 {
        return None;
    }
    // C1, C2: each mention of F is the callee of a call, and the code there
    // is a closure with an S-via seed that only runs its parameter.
    let mut calls = 0usize;
    for (bi, bd) in p.bodies.iter().enumerate() {
        let here = BodyId(u32::try_from(bi).ok()?);
        for blk in &bd.blocks {
            for st in &blk.stmts {
                let named = match &st.kind {
                    StmtKind::Assign(_, rv) => rv_names_fn(rv, fid),
                    StmtKind::Print(ops) => ops
                        .iter()
                        .any(|o| matches!(o, Operand::Const(Const::Fn(x, _)) if *x == fid)),
                    _ => false,
                };
                if named {
                    return None;
                }
            }
            let mut named = false;
            each_operand_term(&blk.term.kind, &mut |o| {
                if matches!(o, Operand::Const(Const::Fn(x, _)) if *x == fid) {
                    named = true;
                }
            });
            if named {
                return None;
            }
            let TermKind::Call {
                callee: Callee::Fn(x, _),
                args,
                ..
            } = &blk.term.kind
            else {
                continue;
            };
            if *x != fid {
                continue;
            }
            calls += 1;
            let c = literal_arg(p, here, args.get(pg)?)?;
            if !transparent_code(p, tys, c, pf_ty) {
                return None;
            }
        }
    }
    (calls > 0).then_some(())
}

/// The capture indexes `(kg, kf)` if the one call of closure body `cb` is
/// `call (copy env.kg)(copy env.kf)` and the body has no other call.
fn code_call(p: &Program, cb: BodyId) -> Option<(u32, u32)> {
    let b = p.body(cb)?;
    let env = *b.params.first()?;
    let field = |o: &Operand| -> Option<u32> {
        let Operand::Copy(q) = o else {
            return None;
        };
        if q.local != env {
            return None;
        }
        match q.proj.as_slice() {
            [weft_ir::Proj::Field(k)] => Some(k.0),
            _ => None,
        }
    };
    let mut found = None;
    for blk in &b.blocks {
        for st in &blk.stmts {
            if !matches!(st.kind, StmtKind::Live(_) | StmtKind::Dead(_)) {
                return None;
            }
        }
        match &blk.term.kind {
            TermKind::Call {
                callee: Callee::Value(o),
                args,
                ..
            } => {
                let [a] = args.as_slice() else {
                    return None;
                };
                if found.is_some() {
                    return None;
                }
                let (g, f) = (field(o)?, field(a)?);
                if g == f {
                    return None;
                }
                found = Some((g, f));
            }
            TermKind::Goto(_) | TermKind::Return | TermKind::UnwindExit => {}
            _ => return None,
        }
    }
    found
}

/// The parameter local of root body `root` that local `l` of body `b` is,
/// through the upvar locals of the scope bodies on the way.
fn param_of(p: &Program, b: BodyId, root: BodyId, l: LocalId) -> Option<LocalId> {
    let (mut at, mut local) = (b, l);
    for _ in 0..=p.bodies.len() {
        let bd = p.body(at)?;
        if at == root {
            return bd.params.contains(&local).then_some(local);
        }
        let LocalKind::Upvar(up) = bd.locals.get(local.index())?.kind else {
            return None;
        };
        at = bd.parent?;
        local = up;
    }
    None
}

/// True if local `l` of body `b` is one of the parameters `fnl` of root body
/// `root`, or an upvar local of one.
fn names_fn_param(p: &Program, b: BodyId, root: BodyId, l: LocalId, fnl: &[LocalId]) -> bool {
    param_of(p, b, root, l).is_some_and(|x| fnl.contains(&x))
}

/// True if type `t` is `fn(params..)` with the result `()`.
fn unit_fn(tys: &TyTable, t: TyId, params: &[TyId]) -> bool {
    let Ty::Fn(f) = tys.get(t) else {
        return false;
    };
    f.params.as_slice() == params && matches!(tys.get(f.ret), Ty::Unit)
}

/// The closure of argument `a` of a call in body `b`: `move t`, where `t` is
/// a temporary whose one write is the literal of the closure.
fn literal_arg(p: &Program, b: BodyId, a: &Operand) -> Option<ClosureId> {
    let Operand::Move(t) = a else {
        return None;
    };
    if !t.is_local() {
        return None;
    }
    let bd = p.body(b)?;
    if !matches!(bd.locals.get(t.local.index())?.kind, LocalKind::Temp(_)) {
        return None;
    }
    let mut found = None;
    for blk in &bd.blocks {
        for st in &blk.stmts {
            if let StmtKind::Assign(q, rv) = &st.kind {
                if q.local != t.local {
                    continue;
                }
                let Rvalue::Aggregate(AggKind::Closure(c), ops) = rv else {
                    return None;
                };
                if found.is_some() || !ops.is_empty() || !q.is_local() {
                    return None;
                }
                found = Some(*c);
            }
        }
        if blk.term.kind.dest().is_some_and(|q| q.local == t.local) {
            return None;
        }
    }
    found
}

/// True if closure `c` is code that only runs its parameter: it has an S-via
/// seed (no captures, one use as one argument), one parameter of type
/// `pf_ty`, no body inside it, plain data locals, and no terminator but
/// branches and calls of its parameter with no arguments.
fn transparent_code(p: &Program, tys: &TyTable, c: ClosureId, pf_ty: TyId) -> bool {
    let Some(d) = p.closures.get(c.index()) else {
        return false;
    };
    if !super::seeds::via_closure(p, c) || !super::instantiate::inner_bodies(p, d.body).is_empty() {
        return false;
    }
    let Some(b) = p.body(d.body) else {
        return false;
    };
    let [_, x] = b.params.as_slice() else {
        return false;
    };
    if b.locals.get(x.index()).map(|l| l.ty) != Some(pf_ty) {
        return false;
    }
    // Each other local is plain data: no reference, no function value.
    let plain = b.locals.iter().enumerate().all(|(i, l)| {
        let id = LocalId(u32::try_from(i).unwrap_or(u32::MAX));
        id == *x
            || b.params.first() == Some(&id)
            || (!crate::props::ir_has_fns(tys, l.ty) && !has_ref(tys, l.ty))
    });
    if !plain {
        return false;
    }
    b.blocks.iter().all(|blk| {
        let stmts_ok = blk.stmts.iter().all(|st| {
            !matches!(
                &st.kind,
                StmtKind::Assign(
                    _,
                    Rvalue::Ref(_) | Rvalue::Aggregate(AggKind::Closure(_), _)
                )
            )
        });
        let term_ok = match &blk.term.kind {
            TermKind::Goto(_)
            | TermKind::Switch { .. }
            | TermKind::Return
            | TermKind::UnwindExit
            | TermKind::Unreachable => true,
            TermKind::Call {
                callee: Callee::Value(Operand::Copy(q)),
                args,
                ..
            } => q.local == *x && q.is_local() && args.is_empty(),
            _ => false,
        };
        stmts_ok && term_ok
    })
}

/// True if type `t` has a reference in it.
fn has_ref(tys: &TyTable, t: TyId) -> bool {
    crate::props::ir_has_refs(tys, t)
}

/// True if right side `rv` names function item `f` as a value.
fn rv_names_fn(rv: &Rvalue, f: weft_ir::FnId) -> bool {
    let mut named = false;
    let mut see = |o: &Operand| {
        if matches!(o, Operand::Const(Const::Fn(x, _)) if *x == f) {
            named = true;
        }
    };
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => see(o),
        Rvalue::Binary(_, _, a, b) | Rvalue::Iter(weft_ir::IterSource::Range(a, b)) => {
            see(a);
            see(b);
        }
        Rvalue::Aggregate(_, ops) | Rvalue::Concat(ops) => ops.iter().for_each(see),
        Rvalue::Ref(_)
        | Rvalue::Len(_)
        | Rvalue::Discriminant(_)
        | Rvalue::ClosureIs(..)
        | Rvalue::Iter(_) => {}
    }
    named
}

/// Calls `f` on each operand of terminator `k`.
fn each_operand_term(k: &TermKind, f: &mut impl FnMut(&Operand)) {
    match k {
        TermKind::Switch { on, .. } => f(on),
        TermKind::Call { callee, args, .. } => {
            if let Callee::Value(o) = callee {
                f(o);
            }
            args.iter().for_each(f);
        }
        TermKind::Perform { args, .. } => args.iter().for_each(f),
        TermKind::Resume { arg, .. } => f(arg),
        TermKind::Spawn { scope, task, .. } => {
            f(scope);
            f(task);
        }
        TermKind::Join { task, .. } | TermKind::Detach { task, .. } => f(task),
        TermKind::Fork { branches, .. } => branches.iter().for_each(f),
        TermKind::Assert { cond, .. } => f(cond),
        TermKind::Goto(_)
        | TermKind::Return
        | TermKind::UnwindExit
        | TermKind::Unreachable
        | TermKind::Handle { .. }
        | TermKind::Scope { .. }
        | TermKind::ScopeWait { .. }
        | TermKind::IterNext { .. } => {}
    }
}

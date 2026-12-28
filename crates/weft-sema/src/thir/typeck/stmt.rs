//! Statements, blocks, loops, assignments and the patterns of `let` and `for`.
//!
//! The order of the work follows the statements of the old lowering.

use weft_syntax::ast::{
    self, AssignOp, BinOp, Block, ExprKind, Pattern, PatternKind, Span, Stmt, StmtKind,
};
use weft_syntax::diag::Code;

use super::{Jump, LoopFrame, Oper, Place, Tc, Val};
use crate::program::{elem_step, AdtKind};
use crate::thir::{Binder, DerefKind};
use crate::types::Ty;

impl Tc<'_> {
    /// Checks a block in a frame of its own.
    pub(super) fn block(&mut self, b: &Block) -> Val {
        self.push_frame();
        let v = self.block_inner(b);
        self.pop_frame();
        v
    }

    /// Checks the statements of a block. The last expression statement is
    /// the value of the block.
    pub(super) fn block_inner(&mut self, b: &Block) -> Val {
        let mut last = Val::default();
        let n = b.stmts.len();
        for (i, s) in b.stmts.iter().enumerate() {
            let is_last = i + 1 == n;
            match &s.kind {
                StmtKind::Expr(e) if is_last => last = self.expr(e),
                _ => {
                    self.stmt(s);
                    if is_last {
                        last = Val::default();
                        if !self.live {
                            last.ty = Ty::Never;
                        }
                    }
                }
            }
        }
        last
    }

    /// The expected type of a step of a parallel chain (`chain::expand`): the
    /// parameters have the types of the hidden locals with the arguments.
    fn chain_step(&mut self, pat: &ast::Pattern) -> Option<Ty> {
        let ast::PatternKind::Bind(id) = &pat.kind else {
            return None;
        };
        let params = crate::chain::args_of_step(&id.name)?
            .iter()
            .map(|a| Some(self.locals[self.lookup_local(a)?].ty.clone()))
            .collect::<Option<Vec<Ty>>>()?;
        let f = crate::types::FnTy {
            params,
            ret: self.inf.fresh(),
            effects: None,
            summary: None,
            item: None,
        };
        Some(Ty::Fn(std::sync::Arc::new(f)))
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Let { pat, ty, init } => {
                let expected = ty.as_ref().map(|t| {
                    let t = self.local_ty(t);
                    self.open_fns(&t)
                });
                let v = match init {
                    Some(e) => {
                        let step = self.chain_step(pat);
                        let v = self.expr_with(e, step.as_ref());
                        if let Some(t) = &expected {
                            self.unify(t, &v.ty, e.span);
                        }
                        v
                    }
                    None => Val::of(expected.unwrap_or_else(|| self.inf.fresh())),
                };
                self.check_binders(pat);
                self.live = true;
                self.bind_pattern(pat, &v);
            }
            StmtKind::Expr(e) => {
                let _ = self.expr(e);
            }
            StmtKind::Assign { target, op, value } => self.assign(target, *op, value),
            StmtKind::Return(e) => {
                let v = e.as_ref().map_or_else(Val::default, |e| self.expr(e));
                if self.live {
                    match self.jumps.last().cloned() {
                        Some(Jump::Closure { .. }) => self.closure_return(&v, s.span),
                        Some(Jump::Function) => self.finish_return(&v, s.span),
                        // W0315 is a diagnostic of the facts.
                        Some(Jump::Fence) | None => {}
                    }
                }
                self.live = false;
            }
            StmtKind::Break | StmtKind::Continue => {
                let Some(lf) = self.loops.last().copied() else {
                    self.err(Code::W0111, "`break` or `continue` outside a loop", s.span);
                    return;
                };
                let fence = self.jumps[lf.jumps.min(self.jumps.len())..]
                    .iter()
                    .any(|j| matches!(j, Jump::Fence));
                if !fence && self.live && matches!(s.kind, StmtKind::Break) {
                    if let Some(top) = self.loops.last_mut() {
                        top.left = true;
                    }
                }
                self.live = false;
            }
            StmtKind::While { cond, body } => {
                self.live = true;
                self.lower_loop(&mut |me: &mut Self| {
                    let c = me.expr(cond);
                    me.unify(&Ty::Bool, &c.ty, cond.span);
                    me.live = true;
                    let _ = me.loop_body(body);
                });
                self.live = true;
            }
            StmtKind::Loop(body) => {
                self.live = true;
                let mut left = false;
                self.lower_loop(&mut |me: &mut Self| {
                    left = me.loop_body(body);
                });
                self.live = left;
            }
            StmtKind::For { pat, iter, body } => self.for_loop(pat, iter, body),
            StmtKind::Assert(e) => {
                let v = self.expr(e);
                self.rec_peel(e.id, &v.ty);
                let t = self.deref_ty(&v.ty);
                self.unify(&Ty::Bool, &t, e.span);
                self.live = true;
            }
        }
    }

    /// Checks a loop body. Returns true if a reachable `break` leaves the
    /// loop.
    fn loop_body(&mut self, body: &Block) -> bool {
        self.loops.push(LoopFrame {
            jumps: self.jumps.len(),
            left: false,
        });
        let _ = self.block(body);
        self.loops.pop().is_some_and(|f| f.left)
    }

    fn for_loop(&mut self, pat: &Pattern, iter: &ast::Expr, body: &Block) {
        self.push_frame();
        let elem = match &iter.kind {
            ExprKind::Range { lo, hi } => {
                let a = self.expr(lo);
                let b = self.expr(hi);
                self.unify(&a.ty, &b.ty, iter.span);
                Val::of(a.ty)
            }
            ExprKind::Index { base, index: None } => {
                let (v, hidden) = self.elem_iter(base, iter.span);
                self.rec_elems(iter, &v.ty);
                if hidden {
                    self.hidden_iterator(&v.ty);
                }
                v
            }
            _ => {
                let (v, hidden) = self.elem_iter(iter, iter.span);
                if hidden {
                    self.hidden_iterator(&v.ty);
                }
                v
            }
        };
        self.live = true;
        self.lower_loop(&mut |me: &mut Self| {
            me.check_binders(pat);
            me.live = true;
            me.bind_pattern(pat, &elem);
            let _ = me.loop_body(body);
        });
        self.live = true;
        self.pop_frame();
    }

    /// The old lowering adds a hidden local for the iterator of a `for` over
    /// elements with places: it takes a variable.
    fn hidden_iterator(&mut self, ty: &Ty) {
        let l = self.new_local("{iterator}", ty.clone());
        let v = Val::of(ty.clone());
        self.assign_local(l, &v);
    }

    /// Returns the element value of `for e in x[]`, and true if the elements
    /// have places (the old lowering then makes a hidden iterator).
    fn elem_iter(&mut self, base: &ast::Expr, span: Span) -> (Val, bool) {
        let lv = self.place_or_temp(base);
        self.rec_adjust(base.id, self.ref_depth(&lv.ty));
        let t = self.deref_ty(&lv.ty);
        if let Some((_, elem)) = elem_step(self.prog, &self.inf.deep(&t)) {
            // Copy elements bind by value; other elements bind by reference.
            let v = if self.is_scalar(&elem) {
                Val::of(elem)
            } else {
                Val::of(Ty::Ref(Box::new(elem)))
            };
            (v, true)
        } else {
            // An error has its diagnostic already.
            if !matches!(t, Ty::Error) {
                let shown = self.show(&t);
                self.err(Code::W0102, format!("cannot iterate over `{shown}`"), span);
            }
            (Val::error(), false)
        }
    }

    /// Records the type of `x[]` in `for e in x[]`: a slice of the elements.
    fn rec_elems(&mut self, iter: &ast::Expr, elem: &Ty) {
        let t = match self.inf.peek(elem) {
            Ty::Ref(inner) => *inner,
            t => t,
        };
        self.rec.expr_ty(iter.id, &Ty::Slice(Box::new(t)));
    }

    fn assign(&mut self, target: &ast::Expr, op: AssignOp, value: &ast::Expr) {
        if self.assign_name(target, op, value) {
            return;
        }
        let v = self.expr(value);
        let Some(lv) = self.place_expr(target) else {
            self.err(
                Code::W0112,
                "the left side of an assignment must be a place",
                target.span,
            );
            return;
        };
        self.rec_store(target, op, &lv.ty, value, &v.ty);
        if op == AssignOp::Assign {
            // `check_self_ref` looks at the place of a field again.
            self.field_again(target);
            self.unify(&lv.ty, &v.ty, value.span);
        } else {
            if matches!(self.inf.shallow(&lv.ty), Ty::Ref(_)) {
                // `assigned_places` looks at the place of a field again.
                self.field_again(target);
            }
            self.arith(Oper::assign(op), &lv.ty, &v.ty, value.span);
        }
        if op == AssignOp::Assign && lv.through_ref {
            self.field_again(target);
        }
        self.live = true;
    }

    /// `x = v` on a local rebinds it. `c += v` on a local that is not a
    /// reference updates it. Returns false for another target.
    fn assign_name(&mut self, target: &ast::Expr, op: AssignOp, value: &ast::Expr) -> bool {
        let ExprKind::Name(id) = &target.kind else {
            return false;
        };
        let local = self.lookup_local(&id.name).filter(|&l| {
            op == AssignOp::Assign || !matches!(self.inf.shallow(&self.locals[l].ty), Ty::Ref(_))
        });
        let Some(l) = local else {
            return false;
        };
        let v = self.expr(value);
        let lt = self.locals[l].ty.clone();
        self.rec_local(target, l, false);
        self.rec_store(target, op, &lt, value, &v.ty);
        let info = self.fn_info(&v);
        if op == AssignOp::Assign {
            self.unify(&lt, &v.ty, value.span);
        } else {
            self.arith(Oper::assign(op), &lt, &v.ty, value.span);
        }
        self.live = true;
        self.assign_known(l, &v, info);
        true
    }

    /// Records the dereferences of an assignment `target op value`.
    fn rec_store(&mut self, target: &ast::Expr, op: AssignOp, lt: &Ty, value: &ast::Expr, vt: &Ty) {
        if op == AssignOp::Assign {
            self.rec_adjust(target.id, 0);
            return;
        }
        self.rec_adjust(target.id, self.ref_depth(lt));
        self.rec_peel(value.id, vt);
        let t = self.deref_ty(lt);
        self.rec.int_op(value.id, &t);
    }

    /// Unifies the operand types of the arithmetic operator `op`, and checks
    /// that `op` takes them.
    pub(super) fn arith(&mut self, op: Oper, a: &Ty, b: &Ty, span: Span) {
        let a = self.deref_ty(a);
        let b = self.deref_ty(b);
        self.unify(&a, &b, span);
        self.operands(op, &a, span);
    }

    /// Checks that operator `op` takes operands of type `t`. An operand of a
    /// closure can have a type that the body gives only later: the end of the
    /// body checks it ([`Tc::check_late_ops`]).
    pub(super) fn operands(&mut self, op: Oper, t: &Ty, span: Span) {
        let t = self.deref_ty(t);
        if matches!(t, Ty::Var(_)) {
            self.late_ops.push((op, t, span));
        } else {
            self.check_operands(op, &t, span);
        }
    }

    /// Reports W0102 if operator `op` does not take operands of type `t`. The
    /// types are those that the interpreter has a result for: integers for
    /// each operator, a `Duration` for `+`, `-` and an order, and a `String`
    /// for `+` and an order.
    pub(super) fn check_operands(&mut self, op: Oper, t: &Ty, span: Span) {
        let (duration, string) = match *t {
            Ty::Int(_) | Ty::IntVar(_) | Ty::Error | Ty::Var(_) => return,
            Ty::Never if op.is_order() => return,
            Ty::Adt(x, _) => (Some(x) == self.b.duration, Some(x) == self.b.string),
            _ => (false, false),
        };
        let fits = match op {
            Oper::Bin(BinOp::Add) => duration || string,
            Oper::Bin(BinOp::Sub) => duration,
            _ => op.is_order() && (duration || string),
        };
        if fits {
            return;
        }
        let shown = self.show(t);
        let msg = if op.is_order() {
            format!(
                "`{}` needs integers, `Duration`s or `String`s, found `{shown}`",
                op.text()
            )
        } else if duration || string {
            format!("`{}` cannot apply to `{shown}`", op.text())
        } else {
            format!("arithmetic needs integers, found `{shown}`")
        };
        self.err(Code::W0102, msg, span);
    }

    // -----------------------------------------------------------------------
    // Patterns
    // -----------------------------------------------------------------------

    /// Binds the pattern of a `let` or a `for` to value `v`.
    fn bind_pattern(&mut self, pat: &Pattern, v: &Val) {
        let v = &Val {
            ty: self.open_fns(&v.ty),
            ..v.clone()
        };
        self.rec.pat_ty(pat.id, &v.ty);
        match &pat.kind {
            PatternKind::Bind(id) => {
                let l = self.new_local(&id.name, v.ty.clone());
                self.rec_bind(Binder::Pat(pat.id), l);
                self.assign_local(l, v);
            }
            PatternKind::Wild(_) | PatternKind::Lit(..) => {}
            PatternKind::Tuple(ps, span) => {
                let t = self.inf.shallow(&v.ty);
                let through = usize::from(matches!(t, Ty::Ref(_)));
                self.rec.pat_adjust(
                    pat.id,
                    std::iter::repeat_n(DerefKind::Ref, through).collect(),
                );
                let tys: Vec<Ty> = match t {
                    Ty::Tuple(ts) if ts.len() == ps.len() => ts,
                    Ty::Ref(inner) => match self.inf.shallow(&inner) {
                        Ty::Tuple(ts) if ts.len() == ps.len() => {
                            ts.into_iter().map(|t| Ty::Ref(Box::new(t))).collect()
                        }
                        _ => {
                            self.err(Code::W0102, "this value is not a tuple of that size", *span);
                            return;
                        }
                    },
                    Ty::Var(_) => {
                        let ts: Vec<Ty> = ps.iter().map(|_| self.inf.fresh()).collect();
                        self.unify(&v.ty, &Ty::Tuple(ts.clone()), *span);
                        ts
                    }
                    _ => {
                        self.err(Code::W0102, "this value is not a tuple of that size", *span);
                        return;
                    }
                };
                for (i, p) in ps.iter().enumerate() {
                    let part = v
                        .parts
                        .as_ref()
                        .and_then(|parts| parts.get(i).cloned())
                        .unwrap_or_default();
                    let part = Val {
                        ty: tys[i].clone(),
                        ..part
                    };
                    self.bind_pattern(p, &part);
                }
            }
            PatternKind::Variant { path, fields, span } => {
                // `let S(a, b) = s` destructures a struct.
                let Some((adt, open)) = self.adt_by_path(path) else {
                    self.err(Code::W0113, "a variant pattern needs `match`", *span);
                    return;
                };
                let prog = self.prog;
                let AdtKind::Struct(defs) = &prog.adts[adt].kind else {
                    self.err(Code::W0113, "a variant pattern needs `match`", *span);
                    return;
                };
                let _ = open && self.check_parts(adt, "take apart", *span);
                let args = self.fresh_args(adt);
                self.unify(&Ty::Adt(adt, args.clone()), &v.ty, *span);
                if defs.len() != fields.len() {
                    self.err(
                        Code::W0103,
                        format!("`{}` has {} fields", prog.adts[adt].name, defs.len()),
                        *span,
                    );
                    return;
                }
                for (p, d) in fields.iter().zip(defs) {
                    let ft = crate::types::subst(&d.ty, &args);
                    self.bind_pattern(p, &Val::of(ft));
                }
            }
        }
    }

    /// Reports W0107 for a name that pattern `pat` binds twice.
    pub(super) fn check_binders(&mut self, pat: &Pattern) {
        fn walk<'a>(p: &'a Pattern, out: &mut Vec<&'a ast::Ident>) {
            match &p.kind {
                PatternKind::Bind(id) => out.push(id),
                PatternKind::Tuple(ps, _) => ps.iter().for_each(|q| walk(q, out)),
                PatternKind::Variant { fields, .. } => fields.iter().for_each(|q| walk(q, out)),
                PatternKind::Wild(_) | PatternKind::Lit(..) => {}
            }
        }
        let mut names = Vec::new();
        walk(pat, &mut names);
        for (i, id) in names.iter().enumerate() {
            if names[..i].iter().any(|o| o.name == id.name) {
                self.err(
                    Code::W0107,
                    format!("`{}` is bound twice in this pattern", id.name),
                    id.span,
                );
            }
        }
    }

    /// Resolves a type written in the body, such as the type of a `let` or
    /// of a closure parameter.
    pub(super) fn local_ty(&mut self, t: &ast::TypeExpr) -> Ty {
        let sigs = self.sigs;
        let gens: &[String] = self.self_fn.map_or(&[], |f| &sigs[f].generics);
        crate::program::TyResolver {
            prog: self.prog,
            diags: &mut self.diags,
        }
        .resolve(t, self.module, gens, None)
    }

    /// Returns the place of an expression, or a temporary for a value.
    pub(super) fn place_or_temp(&mut self, e: &ast::Expr) -> Place {
        if let Some(lv) = self.place_expr(e) {
            return lv;
        }
        let v = self.expr(e);
        if let Ty::Ref(inner) = self.inf.shallow(&v.ty) {
            self.rec.base_deref = Some(e.id);
            return Place {
                ty: *inner,
                through_ref: true,
            };
        }
        Place {
            ty: v.ty,
            through_ref: false,
        }
    }
}

//! Expressions, places, patterns of `match`, closures, handlers and scopes.

use std::collections::BTreeSet;
use std::sync::Arc;

use weft_syntax::ast::{
    self, BinOp, Expr, ExprKind, Lit, Pattern, PatternKind, Span, StrPart, UnOp,
};
use weft_syntax::diag::Code;
use weft_verified::eff_embed::OpMode;

use super::{expr_tail, idx, Cont, Jump, Lite, Oper, PathRef, Place, Tc, Val};
use crate::effects;
use crate::program::{elem_step, field_step, AdtKind, Deref, EffectDef, EffectId, FnId, ItemRef};
use crate::thir::record::RawRes;
use crate::thir::{Binder, DerefKind, FieldIdx};
use crate::types::{FnTy, IntTy, Ty};
use weft_facts::StepKind;

impl Tc<'_> {
    /// Checks an expression and returns its value.
    pub(super) fn expr(&mut self, e: &Expr) -> Val {
        self.rec.open.push(e.id);
        let v = match &e.kind {
            ExprKind::Lit(l) => {
                self.lit_span = e.span;
                self.lit(l)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } if neg_literal(expr) => {
                // `-128` is one literal: its value is negative.
                let v = self.expr(expr);
                self.rec_peel(expr.id, &v.ty);
                if let Some(last) = self.int_lits.last_mut() {
                    last.1 = !last.1;
                    last.3 = e.span;
                }
                let t = self.deref_ty(&v.ty);
                self.arith(Oper::Neg, &t, &t, expr.span);
                Val::of(t)
            }
            ExprKind::Name(id) => self.name(id, e),
            ExprKind::Field { base, name } => self.field_value(e, base, name),
            ExprKind::Index { .. } => self.place_value(e),
            ExprKind::Call {
                callee,
                args,
                trailing,
            } => self.call(callee, args, trailing.as_deref(), e.span),
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                trailing,
            } => self.method_call(receiver, method, args, trailing.as_deref(), e.span),
            ExprKind::Unary {
                op: UnOp::Ref,
                expr,
            } => self.borrow(expr),
            ExprKind::Unary { op, expr } => {
                let v = self.expr(expr);
                self.rec_peel(expr.id, &v.ty);
                let t = self.deref_ty(&v.ty);
                if *op == UnOp::Not {
                    self.unify(&Ty::Bool, &t, expr.span);
                } else {
                    self.arith(Oper::Neg, &t, &t, expr.span);
                }
                Val::of(t)
            }
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, e.span),
            ExprKind::Range { .. } => {
                self.err(Code::W0114, "a range is only valid in `for`", e.span);
                Val::error()
            }
            ExprKind::Tuple(es) => {
                let mut parts: Vec<Val> = Vec::new();
                for x in es {
                    parts.push(self.expr(x));
                }
                // A part that can hold a function value gets a type
                // variable, as the element of a `Vec` does.
                let mut tys = Vec::new();
                for p in &parts {
                    if self.has_fn(&p.ty) {
                        let tv = self.inf.fresh();
                        let _ = self.inf.unify(&tv, &p.ty);
                        tys.push(tv);
                    } else {
                        tys.push(p.ty.clone());
                    }
                }
                Val {
                    ty: Ty::Tuple(tys),
                    parts: Some(parts),
                    ..Val::default()
                }
            }
            ExprKind::Array(es) => {
                let t = self.inf.fresh();
                self.elements(es, &t);
                Val::of(self.b.vec.map_or(Ty::Error, |v| Ty::Adt(v, vec![t])))
            }
            ExprKind::StructLit { path, fields } => self.struct_lit(path, fields, e.span),
            ExprKind::Closure { params, body } => self.closure(e, params, body, None),
            ExprKind::Block(b) => self.block(b),
            ExprKind::If { cond, then, else_ } => {
                self.if_expr(cond, then, else_.as_deref(), e.span)
            }
            ExprKind::Match { scrutinee, arms } => self.match_expr(scrutinee, arms, e.span),
            ExprKind::Handle {
                effect,
                clauses,
                body,
            } => self.handle(effect, clauses, body),
            ExprKind::Scope { binder, body } => self.scope(binder, body),
        };
        self.rec_leave(e, &v);
        v
    }

    /// Ends the visit of expression `e` with value `v`.
    fn rec_leave(&mut self, e: &Expr, v: &Val) {
        self.rec.open.pop();
        self.rec.end_call(e.id);
        self.rec.expr_ty(e.id, &v.ty);
        let arith = match &e.kind {
            ExprKind::Binary { op, .. } => matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
            ),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } => !neg_literal(expr),
            _ => false,
        };
        if arith {
            self.rec.int_op(e.id, &v.ty);
        }
    }

    /// Checks an expression with an expected type. Array literals and
    /// closures use it.
    pub(super) fn expr_with(&mut self, e: &Expr, expected: Option<&Ty>) -> Val {
        match (&e.kind, expected.map(|t| self.inf.shallow(t))) {
            (ExprKind::Array(es), Some(Ty::Array(elem, n))) => {
                self.rec.open.push(e.id);
                self.elements(es, &elem);
                if u64::try_from(es.len()).ok() != Some(n) {
                    self.err(
                        Code::W0102,
                        format!("expected an array of {n} elements, found {}", es.len()),
                        e.span,
                    );
                }
                let v = Val::of(Ty::Array(elem, n));
                self.rec_leave(e, &v);
                v
            }
            (ExprKind::Closure { params, body }, Some(Ty::Fn(f))) => {
                self.closure(e, params, body, Some(&f))
            }
            _ => self.expr(e),
        }
    }

    /// Checks the elements of an array literal with element type `elem`.
    fn elements(&mut self, es: &[Expr], elem: &Ty) {
        for x in es {
            let v = self.expr(x);
            self.unify(elem, &v.ty, x.span);
        }
    }

    /// A field expression `base.name`: a duration literal, a path member or a
    /// place.
    fn field_value(&mut self, e: &Expr, base: &Expr, name: &ast::Ident) -> Val {
        if let ExprKind::Lit(l) = &base.kind {
            // `2.s` and `500.ms` are durations. A literal has no other field.
            if matches!(l, Lit::Int(_)) && matches!(name.name.as_str(), "s" | "ms") {
                return Val::of(
                    self.b
                        .duration
                        .map_or(Ty::Error, |d| Ty::Adt(d, Vec::new())),
                );
            }
            self.lit_span = base.span;
            let _ = self.lit(l);
            self.err(
                Code::W0104,
                format!("a literal has no field `{}`", name.name),
                name.span,
            );
            return Val::error();
        }
        if let Some(v) = self.path_member(e, base, name) {
            return v;
        }
        self.place_value(e)
    }

    /// `Enum.Variant` and `module.function` used as values. `e` is the
    /// expression `base.name`.
    fn path_member(&mut self, e: &Expr, base: &Expr, name: &ast::Ident) -> Option<Val> {
        let pr = self.path_ref(base)?;
        let open = self.rec_path(base);
        match pr {
            PathRef::Adt(a) => {
                if let AdtKind::Enum(vs) = &self.prog.adts[a].kind {
                    if let Some(vi) = self.prog.variant_index(a, &name.name) {
                        if vs[vi].fields.is_empty() {
                            self.rec.res(e.id, RawRes::Variant(a, vi));
                            let args = self.fresh_args(a);
                            return Some(Val::of(Ty::Adt(a, args)));
                        }
                    }
                }
                let n = self.prog.adts[a].name.clone();
                self.err(
                    Code::W0104,
                    format!("`{n}` has no unit variant `{}`", name.name),
                    name.span,
                );
                Some(Val::error())
            }
            PathRef::Mod(m) => {
                if let Some(ItemRef::Fn(f)) = self.prog.lookup_in(m, &name.name) {
                    let _ = open && self.check_visible(ItemRef::Fn(f), &name.name, name.span);
                    Some(self.item_value(f, e.id))
                } else {
                    self.err(
                        Code::W0104,
                        format!("no item `{}` in this module", name.name),
                        name.span,
                    );
                    Some(Val::error())
                }
            }
            PathRef::Effect(_) => {
                self.err(
                    Code::W0105,
                    "an effect is not a value; call one of its operations",
                    name.span,
                );
                Some(Val::error())
            }
        }
    }

    /// New type variables for the type parameters of definition `a`.
    pub(super) fn fresh_args(&mut self, a: crate::types::AdtId) -> Vec<Ty> {
        let n = self.prog.adts[a].generics.len();
        (0..n).map(|_| self.inf.fresh()).collect()
    }

    pub(super) fn lit(&mut self, l: &Lit) -> Val {
        let ty = match l {
            Lit::Int(n) => {
                let t = self.inf.fresh_int();
                self.int_lits.push((*n, false, t.clone(), self.lit_span));
                t
            }
            Lit::Bool(_) => Ty::Bool,
            Lit::Unit => Ty::Unit,
            Lit::Str(parts) => {
                for p in parts {
                    if let StrPart::Interp(e) = p {
                        let _ = self.expr(e);
                    }
                }
                self.b.string.map_or(Ty::Error, |s| Ty::Adt(s, Vec::new()))
            }
        };
        Val::of(ty)
    }

    fn name(&mut self, id: &ast::Ident, e: &Expr) -> Val {
        if let Some(l) = self.lookup_local(&id.name) {
            if let Some(mode) = self.locals[l].cont.as_ref().map(|k| k.mode) {
                self.cont_use(mode, e.span);
            }
            self.rec_local(e, l, false);
            let loc = &self.locals[l];
            return Val {
                ty: loc.ty.clone(),
                summary: loc.summary,
                fn_param: loc.fn_param,
                item: None,
                parts: None,
            };
        }
        if let Some(ItemRef::Fn(f)) = self.prog.lookup(self.module, &id.name) {
            self.item_value(f, e.id)
        } else {
            if let Some(v) = self.unit_variant(id, e.id) {
                return v;
            }
            self.err(Code::W0101, format!("unknown name `{}`", id.name), e.span);
            Val::error()
        }
    }

    /// A function item used as a value, at expression `e`.
    fn item_value(&mut self, f: FnId, e: ast::ExprId) -> Val {
        let sig = &self.sigs[f];
        let n = sig.generics.len();
        let targs: Vec<Ty> = (0..n).map(|_| self.inf.fresh()).collect();
        self.rec.res(e, RawRes::Fn(f, targs.clone()));
        let sig = &self.sigs[f];
        let ty = Ty::Fn(Arc::new(FnTy {
            params: sig
                .params
                .iter()
                .map(|p| crate::types::subst(&p.ty, &targs))
                .collect(),
            ret: crate::types::subst(&sig.ret, &targs),
            effects: (sig.declared || !self.open_item_rows)
                .then(|| effects::close(&sig.effects.named).into_iter().collect()),
            summary: None,
            item: Some(f),
        }));
        Val {
            ty,
            item: Some(f),
            ..Val::default()
        }
    }

    /// Returns true for the test harness `sim.run` of the prelude.
    pub(super) fn is_sim_run(&self, f: FnId) -> bool {
        let def = &self.prog.fns[f];
        def.is_std && def.path == "run" && self.prog.mods[def.module].name == "sim"
    }

    fn unit_variant(&mut self, id: &ast::Ident, e: ast::ExprId) -> Option<Val> {
        let name = &id.name;
        let (adt, vi) = self.prog.variant_named(self.module, name)?;
        let AdtKind::Enum(vs) = &self.prog.adts[adt].kind else {
            return None;
        };
        if !vs[vi].fields.is_empty() {
            return None;
        }
        self.check_enum(adt, name, id.span);
        self.rec.res(e, RawRes::Variant(adt, vi));
        let args = self.fresh_args(adt);
        Some(Val::of(Ty::Adt(adt, args)))
    }

    /// Resolves a path that names a module, a type or an effect.
    pub(super) fn path_ref(&self, e: &Expr) -> Option<PathRef> {
        match &e.kind {
            ExprKind::Name(id) => {
                if self.lookup_local(&id.name).is_some() {
                    return None;
                }
                match self.prog.lookup(self.module, &id.name) {
                    Some(ItemRef::Mod(m)) => Some(PathRef::Mod(m)),
                    Some(ItemRef::Adt(a)) => Some(PathRef::Adt(a)),
                    Some(ItemRef::Effect(x)) => Some(PathRef::Effect(x)),
                    _ => {
                        let names = effects::canonical(self.prog, self.module, &id.name)?;
                        if names.len() != 1 {
                            return None;
                        }
                        effects::by_identity(self.prog, &names[0]).map(PathRef::Effect)
                    }
                }
            }
            ExprKind::Field { base, name } => match self.path_ref(base)? {
                PathRef::Mod(m) => match self.prog.lookup_in(m, &name.name)? {
                    ItemRef::Mod(s) => Some(PathRef::Mod(s)),
                    ItemRef::Adt(a) => Some(PathRef::Adt(a)),
                    ItemRef::Effect(x) => Some(PathRef::Effect(x)),
                    ItemRef::Fn(_) => None,
                },
                _ => None,
            },
            _ => None,
        }
    }

    /// Records what each name of path `e` means. Reports W0122 at the first name
    /// whose item is private, and returns false if there is one.
    pub(super) fn rec_path(&mut self, e: &Expr) -> bool {
        let Some(pr) = self.path_ref(e) else {
            return true;
        };
        let r = match pr {
            PathRef::Mod(m) => RawRes::Mod(m),
            PathRef::Adt(a) => RawRes::Adt(a),
            PathRef::Effect(x) => {
                self.rec.effect(e.id, x);
                RawRes::Effect(x)
            }
        };
        self.rec.res(e.id, r);
        // The first name of a path is an item of this module, of a module
        // around it or of the prelude, or a dependency: it is never private.
        let ExprKind::Field { base, name } = &e.kind else {
            return true;
        };
        let item = match pr {
            PathRef::Mod(m) => ItemRef::Mod(m),
            PathRef::Adt(a) => ItemRef::Adt(a),
            PathRef::Effect(x) => ItemRef::Effect(x),
        };
        self.rec_path(base) && self.check_visible(item, &name.name, name.span)
    }

    // -----------------------------------------------------------------------
    // Places
    // -----------------------------------------------------------------------

    /// Returns the place that an expression names, if it names one.
    pub(super) fn place_expr(&mut self, e: &Expr) -> Option<Place> {
        match &e.kind {
            ExprKind::Name(id) => {
                let l = self.lookup_local(&id.name)?;
                match self.inf.shallow(&self.locals[l].ty) {
                    Ty::Ref(inner) => {
                        self.rec_local(e, l, true);
                        Some(Place {
                            ty: *inner,
                            through_ref: true,
                        })
                    }
                    t => {
                        self.rec_local(e, l, false);
                        Some(Place {
                            ty: t,
                            through_ref: false,
                        })
                    }
                }
            }
            ExprKind::Field { base, name } => {
                if self.path_ref(base).is_some() {
                    return None;
                }
                if matches!(base.kind, ExprKind::Lit(_)) {
                    return None;
                }
                let lv = self.place_or_temp(base);
                Some(self.field_of(lv, name, e, base))
            }
            ExprKind::Index { base, index } => {
                let lv = self.place_or_temp(base);
                self.rec_adjust(base.id, self.ref_depth(&lv.ty));
                let lv = match self.inf.shallow(&lv.ty) {
                    Ty::Ref(inner) => Place {
                        ty: *inner,
                        through_ref: true,
                    },
                    _ => lv,
                };
                if let Some(ix) = index {
                    let v = self.expr(ix);
                    self.rec_peel(ix.id, &v.ty);
                    let t = self.deref_ty(&v.ty);
                    self.unify(&Ty::Int(IntTy::Usize), &t, ix.span);
                }
                let t = self.deref_ty(&lv.ty);
                let rt = self.inf.shallow(&t);
                if let Some((_, elem)) = elem_step(self.prog, &rt) {
                    self.rec.expr_ty(e.id, &elem);
                    Some(Place { ty: elem, ..lv })
                } else {
                    let shown = self.show(&rt);
                    self.err(Code::W0104, format!("`{shown}` has no elements"), e.span);
                    self.rec.expr_ty(e.id, &Ty::Error);
                    Some(Place {
                        ty: Ty::Error,
                        ..lv
                    })
                }
            }
            _ => None,
        }
    }

    /// The place of field expression `e`, `base.name`, where `lv` is the
    /// place of `base`.
    fn field_of(&mut self, lv: Place, name: &ast::Ident, e: &Expr, base: &Expr) -> Place {
        let mut derefs: Vec<DerefKind> = self.rec.take_base(base.id).into_iter().collect();
        let mut lv = lv;
        // Follow references, `Rc` groups and `Box`es.
        loop {
            match self.inf.shallow(&lv.ty) {
                Ty::Ref(inner) => {
                    derefs.push(DerefKind::Ref);
                    lv.through_ref = true;
                    lv.ty = *inner;
                }
                Ty::Adt(a, args)
                    if matches!(
                        self.prog.adts[a].kind,
                        AdtKind::Extern {
                            deref: Some(Deref::Group),
                            ..
                        }
                    ) =>
                {
                    derefs.push(DerefKind::Rc);
                    lv = Place {
                        ty: args.first().cloned().unwrap_or(Ty::Error),
                        through_ref: true,
                    };
                }
                _ => break,
            }
        }
        let t = self.inf.deep(&lv.ty);
        if let Some((steps, next, _)) = field_step(self.prog, &t, &name.name) {
            if let Some(d) = self
                .prog
                .private_member(self.module, &t, &name.name, name.span)
            {
                self.diags.push(d);
            }
            // The field type keeps the type variables of the struct type.
            let next = match field_step(self.prog, &self.inf.shallow(&lv.ty), &name.name) {
                Some((s, n, _)) if s.len() == steps.len() => n,
                _ => next,
            };
            for (_, text) in &steps {
                if text == "*" {
                    derefs.push(DerefKind::Box);
                }
            }
            self.rec.adjust(base.id, derefs);
            match steps.last().map(|(s, _)| s.kind) {
                Some(StepKind::Field { id }) => {
                    self.rec.field(e.id, FieldIdx::Field(id));
                }
                Some(StepKind::Variant { id }) => {
                    self.rec.field(e.id, FieldIdx::Variant(id));
                    let has = match payload_fields(self.prog, &t, &name.name) {
                        Some(0) => Some("no field".to_string()),
                        Some(n) if n > 1 => Some(format!("{n} fields")),
                        _ => None,
                    };
                    if let Some(has) = has {
                        self.err(
                            Code::W0121,
                            format!(
                                "variant `{}` has {has}, so its payload is not one value: use `match`",
                                name.name
                            ),
                            e.span,
                        );
                    }
                }
                _ => {}
            }
            self.rec.expr_ty(e.id, &next);
            Place { ty: next, ..lv }
        } else {
            self.rec.adjust(base.id, derefs);
            self.rec.expr_ty(e.id, &Ty::Error);
            if !matches!(t, Ty::Error) {
                let shown = self.show(&t);
                let mut d = weft_syntax::diag::Diagnostic::error(
                    Code::W0104,
                    format!("`{shown}` has no field `{}`", name.name),
                    e.span,
                );
                if crate::program::export_of(self.prog, &t, &name.name).is_some() {
                    d = d.note(format!(
                        "`{}` is an exported place: only a signature can name it, in `mut(..)` or after `in`",
                        name.name
                    ));
                }
                self.diags.push(d);
            }
            Place {
                ty: Ty::Error,
                ..lv
            }
        }
    }

    /// Reads the value at a place.
    fn place_value(&mut self, e: &Expr) -> Val {
        let Some(lv) = self.place_expr(e) else {
            return Val::error();
        };
        // The old lowering looks at the place of a field again, for the
        // references that the field holds.
        self.field_again(e);
        Val::of(lv.ty)
    }

    /// The second look of the old lowering at the place of the base of
    /// field expression `e` (`field_referents`): it records the same
    /// decisions again, and the dereference of the place goes away.
    pub(super) fn field_again(&mut self, e: &Expr) {
        let ExprKind::Field { base, .. } = &e.kind else {
            return;
        };
        if self.place_expr(base).is_none() {
            return;
        }
        self.rec.base_deref = None;
    }

    fn borrow(&mut self, inner: &Expr) -> Val {
        // `&x[]` and `&x.f` name places; `&value` borrows a temporary.
        let ty = match &inner.kind {
            ExprKind::Index { base, index: None } => {
                let lv = self.place_or_temp(base);
                self.rec_adjust(base.id, self.ref_depth(&lv.ty));
                let t = self.deref_ty(&lv.ty);
                let rt = self.inf.deep(&t);
                match elem_step(self.prog, &rt) {
                    Some((_, elem)) => {
                        let s = Ty::Slice(Box::new(elem));
                        self.rec.expr_ty(inner.id, &s);
                        s
                    }
                    None => lv.ty,
                }
            }
            _ => {
                if let Some(lv) = self.place_expr(inner) {
                    self.rec_adjust(inner.id, 0);
                    lv.ty
                } else {
                    let v = self.expr(inner);
                    v.ty
                }
            }
        };
        Val::of(Ty::Ref(Box::new(ty)))
    }

    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> Val {
        if matches!(op, BinOp::And | BinOp::Or) {
            let a = self.expr(lhs);
            self.rec_peel(lhs.id, &a.ty);
            let at = self.deref_ty(&a.ty);
            self.unify(&Ty::Bool, &at, lhs.span);
            self.live = true;
            let b = self.expr(rhs);
            self.rec_peel(rhs.id, &b.ty);
            let bt = self.deref_ty(&b.ty);
            self.unify(&Ty::Bool, &bt, rhs.span);
            self.live = true;
            return Val::of(Ty::Bool);
        }
        let a = self.expr(lhs);
        let b = self.expr(rhs);
        self.rec_peel(lhs.id, &a.ty);
        self.rec_peel(rhs.id, &b.ty);
        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let at = self.deref_ty(&a.ty);
                let bt = self.deref_ty(&b.ty);
                self.unify(&at, &bt, span);
                if !matches!(op, BinOp::Eq | BinOp::Ne) {
                    // `1 < fail("x")`: the type that is known gives the order.
                    let t = if matches!(at, Ty::Never) { bt } else { at };
                    self.operands(Oper::Bin(op), &t, span);
                }
                Val::of(Ty::Bool)
            }
            _ => {
                self.arith(Oper::Bin(op), &a.ty, &b.ty, span);
                Val::of(self.deref_ty(&a.ty))
            }
        }
    }

    fn struct_lit(
        &mut self,
        path: &[ast::Ident],
        fields: &[(ast::Ident, Expr)],
        span: Span,
    ) -> Val {
        let Some((adt, open)) = self.adt_by_path(path) else {
            self.err(
                Code::W0101,
                format!(
                    "unknown struct `{}`",
                    path.last().map_or("", |p| p.name.as_str())
                ),
                span,
            );
            return Val::error();
        };
        let prog = self.prog;
        let AdtKind::Struct(defs) = &prog.adts[adt].kind else {
            self.err(Code::W0102, "this type is not a struct", span);
            return Val::error();
        };
        let open = open && self.check_parts(adt, "make", span);
        let args = self.fresh_args(adt);
        let mut given: BTreeSet<&str> = BTreeSet::new();
        for (name, value) in fields {
            if !given.insert(&name.name) {
                self.err(
                    Code::W0107,
                    format!("field `{}` is given twice", name.name),
                    name.span,
                );
            }
            let def = prog.field_index(adt, &name.name).map(|k| &defs[k]);
            let expected = def.map(|d| crate::types::subst(&d.ty, &args));
            let v = self.expr_with(value, expected.as_ref());
            match def {
                Some(d) => {
                    let ft = crate::types::subst(&d.ty, &args);
                    self.unify(&ft, &v.ty, value.span);
                }
                None => self.err(Code::W0104, format!("no field `{}`", name.name), name.span),
            }
        }
        for d in defs {
            if open && d.place.is_none() && !given.contains(d.name.as_str()) {
                self.err(Code::W0115, format!("missing field `{}`", d.name), span);
            }
        }
        Val::of(Ty::Adt(adt, args))
    }

    /// Finds the type that a path names. Reports W0122 if it is private here:
    /// then the second part of the result is false.
    pub(super) fn adt_by_path(
        &mut self,
        path: &[ast::Ident],
    ) -> Option<(crate::types::AdtId, bool)> {
        let names: Vec<&str> = path.iter().map(|p| p.name.as_str()).collect();
        let found = self.prog.resolve_path(self.module, &names)?;
        let ItemRef::Adt(a) = found.item else {
            return None;
        };
        if let Some(i) = found.hidden {
            let d = self
                .prog
                .private_item(self.module, found.item, &names.join("."), path[i].span);
            self.diags.push(d);
        }
        Some((a, found.hidden.is_none()))
    }

    fn if_expr(&mut self, cond: &Expr, then: &ast::Block, else_: Option<&Expr>, span: Span) -> Val {
        let c = self.expr(cond);
        self.rec_peel(cond.id, &c.ty);
        let ct = self.deref_ty(&c.ty);
        self.unify(&Ty::Bool, &ct, cond.span);
        self.live = true;
        let a = self.block(then);
        let a_live = self.live;
        self.live = true;
        let b = else_.map_or_else(Val::default, |e| self.expr(e));
        self.live = a_live || self.live;
        if else_.is_none() {
            Val::of(Ty::Unit)
        } else if matches!(self.inf.shallow(&a.ty), Ty::Never) {
            b
        } else if matches!(self.inf.shallow(&b.ty), Ty::Never) {
            a
        } else {
            self.unify(&a.ty, &b.ty, span);
            self.join_val(&a, &b)
        }
    }

    fn match_expr(&mut self, scrut: &Expr, arms: &[ast::Arm], span: Span) -> Val {
        let errors = self.diags.len();
        let lv = self.place_expr(scrut);
        if lv.is_some() {
            self.rec_adjust(scrut.id, 0);
        }
        let (sty, by_ref, sval) = if let Some(lv) = lv {
            (lv.ty.clone(), lv.through_ref, Val::of(lv.ty))
        } else {
            let v = self.expr(scrut);
            (v.ty.clone(), false, v)
        };
        self.live = true;
        let result = self.inf.fresh();
        let mut reached = false;
        let mut joined: Option<Val> = None;
        for arm in arms {
            self.live = true;
            self.push_frame();
            self.check_binders(&arm.pat);
            self.match_pattern(&arm.pat, &sty, by_ref, &sval);
            let v = self.expr(&arm.body);
            if !matches!(self.inf.shallow(&v.ty), Ty::Never) {
                self.unify(&result, &v.ty, arm.body.span);
                joined = Some(match joined.take() {
                    Some(j) => self.join_val(&j, &v),
                    None => Val {
                        ty: v.ty.clone(),
                        summary: v.summary,
                        item: v.item,
                        fn_param: v.fn_param,
                        parts: v.parts.clone(),
                    },
                });
            }
            self.pop_frame();
            reached |= self.live;
        }
        self.live = reached;
        // A `match` with an error has no second error for its arms.
        if self.diags.len() == errors {
            let pats: Vec<&Pattern> = arms.iter().map(|a| &a.pat).collect();
            self.check_exhaustive(&pats, &sty, span);
        }
        match joined {
            Some(j) if self.has_fn(&j.ty) => j,
            _ => Val::of(result),
        }
    }

    fn match_pattern(&mut self, pat: &Pattern, ty: &Ty, by_ref: bool, sval: &Val) {
        let ty = &self.open_fns(ty);
        self.rec.pat_ty(pat.id, ty);
        let refs = self.ref_depth(ty);
        self.rec
            .pat_adjust(pat.id, std::iter::repeat_n(DerefKind::Ref, refs).collect());
        let t = self.deref_ty(ty);
        match &pat.kind {
            PatternKind::Wild(_) => {}
            PatternKind::Lit(l, s) => {
                self.lit_span = *s;
                let v = self.lit(l);
                self.unify(&t, &v.ty, *s);
            }
            PatternKind::Bind(id) => {
                // A copy payload binds by value.
                let by_ref = by_ref && !self.is_scalar(&t);
                let v = if by_ref {
                    Val::of(Ty::Ref(Box::new(t)))
                } else {
                    Val {
                        ty: ty.clone(),
                        ..sval.clone()
                    }
                };
                let l = self.new_local(&id.name, v.ty.clone());
                self.rec_bind(Binder::Pat(pat.id), l);
                self.assign_local(l, &v);
            }
            PatternKind::Tuple(ps, s) => {
                let rt = self.inf.deep(&t);
                let Ty::Tuple(ts) = rt else {
                    self.err(Code::W0102, "this value is not a tuple", *s);
                    return;
                };
                for (p, pt) in ps.iter().zip(&ts) {
                    let sub = Val {
                        ty: pt.clone(),
                        ..sval.clone()
                    };
                    self.match_pattern(p, pt, by_ref, &sub);
                }
            }
            PatternKind::Variant { path, fields, span } => {
                let name = &path[path.len() - 1].name;
                let rt = self.inf.deep(&t);
                let (adt, args) = match rt {
                    Ty::Adt(a, args) => (a, args),
                    Ty::Var(_) | Ty::Error => {
                        let Some((a, _)) = self.prog.variant_named(self.module, name) else {
                            self.err(Code::W0101, format!("unknown variant `{name}`"), *span);
                            return;
                        };
                        let args = self.fresh_args(a);
                        self.unify(&t, &Ty::Adt(a, args.clone()), *span);
                        (a, args)
                    }
                    _ => {
                        self.err(
                            Code::W0102,
                            format!("variant `{name}` does not match this type"),
                            *span,
                        );
                        return;
                    }
                };
                let prog = self.prog;
                let AdtKind::Enum(vs) = &prog.adts[adt].kind else {
                    self.err(Code::W0102, "this value is not an enum", *span);
                    return;
                };
                let Some(vi) = prog.variant_index(adt, name) else {
                    self.err(Code::W0101, format!("unknown variant `{name}`"), *span);
                    return;
                };
                self.check_enum(adt, name, *span);
                let ftys: Vec<Ty> = vs[vi]
                    .fields
                    .iter()
                    .map(|t| crate::types::subst(t, &args))
                    .collect();
                if ftys.len() != fields.len() {
                    self.err(
                        Code::W0103,
                        format!("variant `{name}` has {} fields", ftys.len()),
                        *span,
                    );
                    return;
                }
                for (p, ft) in fields.iter().zip(&ftys) {
                    let sub = Val {
                        ty: ft.clone(),
                        ..sval.clone()
                    };
                    self.match_pattern(p, ft, by_ref, &sub);
                }
            }
        }
    }

    // -----------------------------------------------------------------------
    // Closures
    // -----------------------------------------------------------------------

    /// Checks a closure literal and returns the closure value.
    pub(super) fn closure(
        &mut self,
        ce: &Expr,
        params: &[ast::Param],
        body: &Expr,
        expected: Option<&FnTy>,
    ) -> Val {
        self.closure_with(ce, params, body, expected, false)
    }

    /// Checks a closure literal whose result is `()` and returns the closure
    /// value. The value of the body is a discarded expression statement: the
    /// builder drops it (W0601 for a linear value, `docs/ir.md` 5.2). A
    /// `return` in the body gives `()`.
    pub(super) fn unit_closure(&mut self, ce: &Expr, params: &[ast::Param], body: &Expr) -> Val {
        let f = FnTy {
            params: Vec::new(),
            ret: Ty::Unit,
            effects: None,
            summary: None,
            item: None,
        };
        self.closure_with(ce, params, body, Some(&f), true)
    }

    /// Checks a closure literal. If `unit` is true, the result type is `()`
    /// and the value of the body is discarded.
    fn closure_with(
        &mut self,
        ce: &Expr,
        params: &[ast::Param],
        body: &Expr,
        expected: Option<&FnTy>,
        unit: bool,
    ) -> Val {
        self.rec.open.push(ce.id);
        // A jump in the closure stays in it.
        let saved_loops = std::mem::take(&mut self.loops);
        let si = self.bodies;
        self.bodies += 1;
        self.push_frame();
        let ret = match expected {
            _ if unit => Ty::Unit,
            Some(f) if !matches!(self.inf.shallow(&f.ret), Ty::Unit) => f.ret.clone(),
            _ => self.inf.fresh(),
        };
        self.jumps.push(Jump::Closure {
            ret: ret.clone(),
            returned: false,
        });
        self.live = true;
        let ptys = self.bind_closure_params(ce.id, params, expected, si);
        let v = match &body.kind {
            ExprKind::Block(b) => self.block(b),
            _ => self.expr(body),
        };
        self.rec.expr_ty(body.id, &v.ty);
        let falls = self.live;
        let stated = expected.is_some_and(|f| !matches!(self.inf.shallow(&f.ret), Ty::Unit));
        if stated {
            self.unify(&ret, &v.ty, body.span);
        }
        let returned = matches!(self.jumps.pop(), Some(Jump::Closure { returned: true, .. }));
        self.loops = saved_loops;
        // With a `return`, the result type is the type of the returns.
        let ret_ty = if unit {
            ret
        } else if returned {
            if falls && !stated {
                self.unify(&ret, &v.ty, expr_tail(body));
            }
            ret
        } else {
            v.ty
        };
        self.pop_frame();
        self.bodies -= 1;
        let id = self.closures.len();
        self.closures.push(Lite {
            members: BTreeSet::from([id]),
            items: BTreeSet::new(),
            literal: true,
        });
        let row = expected.and_then(|f| f.effects.clone());
        let binders = (0..params.len())
            .map(|i| Binder::ClosureParam(ce.id, idx(i)))
            .collect();
        self.rec.closure(ce.id, binders, &ret_ty, row);
        self.rec.open.pop();
        let ty = Ty::Fn(Arc::new(FnTy {
            params: ptys,
            ret: ret_ty,
            effects: None,
            summary: Some(id),
            item: None,
        }));
        self.rec.expr_ty(ce.id, &ty);
        // The old lowering adds the node of the closure after it.
        self.live = true;
        Val {
            ty,
            summary: Some(id),
            ..Val::default()
        }
    }

    /// Binds the parameters of closure `ce`. `expected` is the type that the
    /// context gives, and `si` the depth of the body. Returns the parameter
    /// types.
    fn bind_closure_params(
        &mut self,
        ce: ast::ExprId,
        params: &[ast::Param],
        expected: Option<&FnTy>,
        si: usize,
    ) -> Vec<Ty> {
        let mut ptys = Vec::new();
        for (i, p) in params.iter().enumerate() {
            if params[..i].iter().any(|q| q.name.name == p.name.name) {
                self.err(
                    Code::W0107,
                    format!("parameter `{}` is defined twice", p.name.name),
                    p.name.span,
                );
            }
            let ty = match (&p.ty, expected.and_then(|f| f.params.get(i))) {
                (Some(t), _) => self.local_ty(t),
                (None, Some(t)) => t.clone(),
                (None, None) => self.inf.fresh(),
            };
            ptys.push(ty.clone());
            let l = self.new_local(&p.name.name, ty.clone());
            self.rec_bind(Binder::ClosureParam(ce, idx(i)), l);
            let fn_param = matches!(self.inf.shallow(&ty), Ty::Fn(_)).then_some((si, i));
            self.assign_local(
                l,
                &Val {
                    ty,
                    fn_param,
                    ..Val::default()
                },
            );
            // A parameter whose type is not known yet can be a function value.
            if matches!(self.inf.shallow(&self.locals[l].ty), Ty::Var(_)) {
                self.locals[l].fn_param = Some((si, i));
            }
        }
        ptys
    }

    /// `return` in a closure: the value is the result of the closure.
    pub(super) fn closure_return(&mut self, v: &Val, span: Span) {
        let Some(Jump::Closure { ret, .. }) = self.jumps.last().cloned() else {
            return;
        };
        self.unify(&ret, &v.ty, span);
        if let Some(Jump::Closure { returned, .. }) = self.jumps.last_mut() {
            *returned = true;
        }
    }

    // -----------------------------------------------------------------------
    // Handlers
    // -----------------------------------------------------------------------

    /// Resolves the effect of a `handle`. Reports an unknown effect.
    fn handled_effect(&mut self, effect: &ast::EffectPath) -> Option<EffectId> {
        let eid = match effects::resolve(self.prog, self.module, effect) {
            Ok(names) if names.len() == 1 => effects::by_identity(self.prog, &names[0]),
            Ok(_) => None,
            Err(d) => {
                self.diags.push(d);
                return None;
            }
        };
        if eid.is_none() {
            self.err(
                Code::W0101,
                format!("unknown effect `{}`", effect.text()),
                effect.span,
            );
        }
        eid
    }

    fn handle(
        &mut self,
        effect: &ast::EffectPath,
        clauses: &[ast::HandlerClause],
        body: &Expr,
    ) -> Val {
        let Some(eid) = self.handled_effect(effect) else {
            return self.expr(body);
        };
        self.rec_handle(eid, clauses);
        let prog = self.prog;
        let def = &prog.effects[eid];
        self.bodies += 1;
        self.jumps.push(Jump::Fence);
        let v = if def.has_multi() && !resumes_at_most_once(clauses) {
            let mut out = Val::default();
            self.lower_loop(&mut |me: &mut Self| {
                out = me.expr(body);
            });
            out
        } else {
            self.expr(body)
        };
        self.jumps.pop();
        self.bodies -= 1;
        let mut vals = Vec::new();
        for (ci, c) in clauses.iter().enumerate() {
            self.rec.clause = idx(ci);
            self.lower_clause(c, def, &v.ty, &mut vals);
        }
        // The old lowering adds the node of the end of the `handle`.
        self.live = true;
        let mut out = v;
        for cv in vals {
            if !self.has_fn(&cv.ty) {
                continue;
            }
            out = self.join_val(&out, &cv);
        }
        out
    }

    /// Records the `handle` that the pass is in.
    fn rec_handle(&mut self, eid: EffectId, clauses: &[ast::HandlerClause]) {
        let Some(e) = self.rec.top() else {
            return;
        };
        let def = &self.prog.effects[eid];
        let info = crate::thir::HandleInfo {
            effect: weft_ir::EffectId(idx(eid.index())),
            identity: effects::identity(self.prog, eid),
            clauses: clauses
                .iter()
                .map(|c| {
                    def.ops
                        .iter()
                        .position(|o| o.name == c.op.name)
                        .and_then(|i| u32::try_from(i).ok())
                })
                .collect(),
            multi: def.has_multi(),
        };
        self.rec.handle(e, info);
        self.rec.effect(e, eid);
    }

    /// Checks clause `c` of a handler of effect `def`. `ty` is the type of
    /// the value of the `handle`. A clause that returns adds its value to
    /// `vals`.
    fn lower_clause(
        &mut self,
        c: &ast::HandlerClause,
        def: &EffectDef,
        ty: &Ty,
        vals: &mut Vec<Val>,
    ) {
        let Some(op) = def.ops.iter().find(|o| o.name == c.op.name) else {
            self.err(
                Code::W0104,
                format!("effect `{}` has no operation `{}`", def.name, c.op.name),
                c.op.span,
            );
            return;
        };
        if op.params.len() != c.params.len() {
            self.err(
                Code::W0103,
                format!(
                    "operation `{}` takes {} parameters",
                    op.name,
                    op.params.len()
                ),
                c.span,
            );
        }
        let si = self.bodies;
        self.bodies += 1;
        self.push_frame();
        self.live = true;
        let h = self.rec.top();
        for (i, (p, pt)) in c.params.iter().zip(&op.params).enumerate() {
            let l = self.new_local(&p.name.name, pt.clone());
            if let Some(h) = h {
                self.rec_bind(Binder::ClauseParam(h, self.rec.clause, idx(i)), l);
            }
            let fn_param = matches!(self.inf.shallow(pt), Ty::Fn(_)).then_some((si, i));
            self.assign_local(
                l,
                &Val {
                    ty: pt.clone(),
                    fn_param,
                    ..Val::default()
                },
            );
        }
        let kty = Ty::Cont(Box::new(op.ret.clone()), Box::new(ty.clone()));
        let k = self.new_local("resume", kty);
        if let Some(h) = h {
            self.rec_bind(Binder::Resume(h, self.rec.clause), k);
        }
        self.locals[k].cont = Some(Cont {
            arg: op.ret.clone(),
            ret: ty.clone(),
            mode: if def.is_std && def.name == "Fail" {
                OpMode::Fail
            } else if op.multi {
                OpMode::Multi
            } else {
                OpMode::Once
            },
        });
        self.jumps.push(Jump::Fence);
        let cv = self.block(&c.body);
        self.jumps.pop();
        let returns = !matches!(self.inf.shallow(&cv.ty), Ty::Never);
        if returns {
            self.unify(ty, &cv.ty, c.body.span);
        }
        self.pop_frame();
        self.bodies -= 1;
        if returns {
            vals.push(cv);
        }
    }

    // -----------------------------------------------------------------------
    // Scopes
    // -----------------------------------------------------------------------

    fn scope(&mut self, binder: &ast::Ident, body: &ast::Block) -> Val {
        self.push_frame();
        let l = self.new_local(&binder.name, Ty::Scope);
        if let Some(e) = self.rec.top() {
            self.rec_bind(Binder::Scope(e), l);
        }
        self.assign_local(l, &Val::of(Ty::Scope));
        self.push_frame();
        self.jumps.push(Jump::Fence);
        self.scopes += 1;
        let v = self.block_inner(body);
        self.scopes -= 1;
        self.jumps.pop();
        self.pop_frame();
        self.pop_frame();
        // The old lowering adds the node of the end of the scope.
        self.live = true;
        v
    }

    /// W0504: a use at `span` of the continuation of a clause of an
    /// operation of mode `mode` (a `resume`, or a name of the continuation).
    /// The verified decision `rejected_uses` rejects each use in a clause
    /// of `Fail.fail`: the operation has no continuation. `proofs/link`
    /// (`eff_link.rs`, `thm_w0504_hyp`) proves that a program that passes it
    /// keeps the rule of the effects model for the mode `Fail`.
    pub(super) fn cont_use(&mut self, mode: OpMode, span: Span) {
        for at in weft_verified::eff_embed::rejected_uses(mode, &[span]) {
            let d = weft_syntax::diag::Diagnostic::error(
                Code::W0504,
                "a clause of `fail` cannot resume the computation that failed",
                at,
            )
            .note("the code after a failure has no value to go on with; give the value of the `handle` instead");
            self.diags.push(d);
        }
    }

    /// The continuation of local `l`, if it is one.
    pub(super) fn cont_of(&self, l: usize) -> Option<(Ty, Ty, OpMode)> {
        self.locals[l]
            .cont
            .as_ref()
            .map(|k| (k.arg.clone(), k.ret.clone(), k.mode))
    }

    /// The value of a call of a function value with result type `ret`: a
    /// function value in it is a new value.
    pub(super) fn made_fn(&mut self, ret: &Ty) -> Val {
        if let Ty::Fn(rty) = self.inf.shallow(ret) {
            let s = self.new_summary(Lite::default());
            return Val {
                ty: Ty::Fn(Arc::new(FnTy {
                    summary: Some(s),
                    item: None,
                    ..(*rty).clone()
                })),
                summary: Some(s),
                ..Val::default()
            };
        }
        Val::of(ret.clone())
    }
}

/// Returns true if `e` is an integer literal, or a negation of one.
fn neg_literal(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(Lit::Int(_)) => true,
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => neg_literal(expr),
        _ => false,
    }
}

/// The number of fields of variant `name` of the enum type `t`, also behind
/// a `Box`; `None` if `t` is no such enum.
fn payload_fields(prog: &crate::Program, t: &Ty, name: &str) -> Option<usize> {
    match t {
        Ty::Adt(a, args) => match &prog.adts[*a].kind {
            AdtKind::Enum(vs) => vs.iter().find(|v| v.name == name).map(|v| v.fields.len()),
            AdtKind::Extern { deref: Some(d), .. } if *d != Deref::Group => {
                payload_fields(prog, args.first()?, name)
            }
            _ => None,
        },
        _ => None,
    }
}

/// Returns true if each clause of `clauses` resumes at most once each time
/// it runs (as the old lowering did).
fn resumes_at_most_once(clauses: &[ast::HandlerClause]) -> bool {
    clauses.iter().all(|c| {
        let mut seen = Resumes::default();
        for st in &c.body.stmts {
            seen.stmt(st, false);
        }
        seen.count <= 1 && !seen.again
    })
}

/// The names `resume` in a clause body.
#[derive(Default)]
struct Resumes {
    count: usize,
    again: bool,
}

impl Resumes {
    fn stmt(&mut self, st: &ast::Stmt, again: bool) {
        match &st.kind {
            ast::StmtKind::Let { init, .. } => {
                if let Some(e) = init {
                    self.expr(e, again);
                }
            }
            ast::StmtKind::Expr(e) | ast::StmtKind::Assert(e) => self.expr(e, again),
            ast::StmtKind::Assign { target, value, .. } => {
                self.expr(target, again);
                self.expr(value, again);
            }
            ast::StmtKind::Return(e) => {
                if let Some(e) = e {
                    self.expr(e, again);
                }
            }
            ast::StmtKind::Break | ast::StmtKind::Continue => {}
            ast::StmtKind::While { cond, body } => {
                self.expr(cond, true);
                self.block(body, true);
            }
            ast::StmtKind::For { iter, body, .. } => {
                self.expr(iter, again);
                self.block(body, true);
            }
            ast::StmtKind::Loop(body) => self.block(body, true),
        }
    }

    fn block(&mut self, b: &ast::Block, again: bool) {
        for st in &b.stmts {
            self.stmt(st, again);
        }
    }

    fn expr(&mut self, e: &Expr, again: bool) {
        match &e.kind {
            ExprKind::Lit(_) => {}
            ExprKind::Name(id) => {
                if id.name == "resume" {
                    self.count += 1;
                    self.again |= again;
                }
            }
            ExprKind::Field { base, .. } => self.expr(base, again),
            ExprKind::Index { base, index } => {
                self.expr(base, again);
                if let Some(i) = index {
                    self.expr(i, again);
                }
            }
            ExprKind::Call {
                callee,
                args,
                trailing,
            } => {
                self.expr(callee, again);
                for a in args {
                    self.expr(&a.value, again);
                }
                if let Some(t) = trailing {
                    self.expr(t, true);
                }
            }
            ExprKind::MethodCall {
                receiver,
                args,
                trailing,
                ..
            } => {
                self.expr(receiver, again);
                for a in args {
                    self.expr(&a.value, again);
                }
                if let Some(t) = trailing {
                    self.expr(t, true);
                }
            }
            ExprKind::Unary { expr, .. } => self.expr(expr, again),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, again);
                self.expr(rhs, again);
            }
            ExprKind::Range { lo, hi } => {
                self.expr(lo, again);
                self.expr(hi, again);
            }
            ExprKind::Tuple(es) | ExprKind::Array(es) => {
                for x in es {
                    self.expr(x, again);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, x) in fields {
                    self.expr(x, again);
                }
            }
            ExprKind::Closure { body, .. } => self.expr(body, true),
            ExprKind::Block(b) => self.block(b, again),
            ExprKind::If { cond, then, else_ } => {
                self.expr(cond, again);
                self.block(then, again);
                if let Some(x) = else_ {
                    self.expr(x, again);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee, again);
                for a in arms {
                    self.expr(&a.body, again);
                }
            }
            ExprKind::Handle { clauses, body, .. } => {
                for c in clauses {
                    self.block(&c.body, true);
                }
                self.expr(body, again);
            }
            ExprKind::Scope { body, .. } => self.block(body, again),
        }
    }
}

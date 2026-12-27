//! Calls: of function items, of function values, of continuations, of
//! constructors, of operations and of the built-ins.
//!
//! The order of the work follows the calls of the old lowering: the arguments are
//! checked in the order of the parameters, and each argument unifies with its
//! parameter type before the next argument.

use std::sync::Arc;

use weft_syntax::ast::{self, Arg, Expr, ExprKind, Span};
use weft_syntax::diag::{Code, Diagnostic};

use super::args::{slot_exprs, ParamNames};
use super::{PathRef, Tc, Val};
use crate::chain;
use crate::effects;
use crate::program::{AdtKind, EffectId, FnId, FnSig, ItemRef, OpDef, Owner};
use crate::thir::record::{RawCallee, RawRes};
use crate::thir::{Builtin, Recv, RecvMode};
use crate::types::{subst, AdtId, FnTy, IntTy, Ty};

/// A call of a function item.
struct ItemCall<'a> {
    f: FnId,
    /// 1 for a method call with a receiver, else 0.
    first: usize,
    sig: &'a FnSig,
    name: &'a str,
    /// The type of the item as a value, for a call through a local.
    inst: Option<&'a FnTy>,
    targs: Vec<Ty>,
    ptys: Vec<Ty>,
    span: Span,
}

impl Tc<'_> {
    pub(super) fn call(
        &mut self,
        callee: &Expr,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        if let ExprKind::Name(id) = &callee.kind {
            if let Some(l) = self.lookup_local(&id.name) {
                self.rec_callee_local(callee, l, args, trailing);
                if self.locals[l].cont.is_some() {
                    return self.resume(l, args, span);
                }
                return self.call_value(l, args, trailing, span);
            }
            match id.name.as_str() {
                "print" => {
                    self.rec_builtin(callee, Builtin::Print, args, None);
                    return self.print(args);
                }
                "fork" | chain::FAN | chain::FAN_LIST | chain::FAN_TREE => {
                    self.rec_builtin(callee, Builtin::Fork, args, trailing);
                    return self.fork(args, trailing, span);
                }
                _ => {}
            }
            match self.prog.lookup(self.module, &id.name) {
                Some(ItemRef::Fn(f)) => {
                    self.rec.callee_name = Some(callee.id);
                    return self.call_fn_as(f, None, None, args, trailing, span);
                }
                Some(ItemRef::Adt(a)) => {
                    self.rec.res(callee.id, RawRes::Struct(a));
                    return self.positional_struct((a, true), args, trailing, span);
                }
                _ => {}
            }
            if let Some((adt, vi)) = self.prog.variant_named(self.module, &id.name) {
                self.check_enum(adt, &id.name, id.span);
                self.rec.res(callee.id, RawRes::Variant(adt, vi));
                return self.variant_ctor(adt, vi, args, trailing, span);
            }
            let ops = self.prog.ops_named(self.module, &id.name);
            if let Some(&(e, op)) = ops.first() {
                if ops.len() > 1 {
                    self.ambiguous_op(&id.name, &ops, id.span);
                }
                self.rec.res(callee.id, RawRes::Op(e, op));
                self.rec.effect(callee.id, e);
                return self.perform_op(e, op, args, trailing, span);
            }
            self.err(
                Code::W0101,
                format!("unknown function `{}`", id.name),
                id.span,
            );
            for a in args {
                let _ = self.expr(&a.value);
            }
            return Val::error();
        }
        // The callee is still checked, for the diagnostics inside it.
        let _ = self.expr(callee);
        self.err(Code::W0105, "this expression cannot be called", callee.span);
        Val::error()
    }

    /// Records the call of the function value or the continuation in local
    /// `l`, named by `callee`.
    fn rec_callee_local(&mut self, callee: &Expr, l: usize, args: &[Arg], trailing: Option<&Expr>) {
        self.rec_local(callee, l, false);
        let var = self.locals[l].var;
        if self.locals[l].cont.is_some() {
            // `resume` takes no trailing block.
            self.rec.callee(RawCallee::Resume(var), args.len(), false);
        } else {
            self.rec_call(RawCallee::Value(var), args, trailing);
        }
    }

    /// Records the call of built-in `b`, named by `callee`.
    fn rec_builtin(&mut self, callee: &Expr, b: Builtin, args: &[Arg], trailing: Option<&Expr>) {
        self.rec.res(callee.id, RawRes::Builtin(b));
        self.rec_call(RawCallee::Builtin(b), args, trailing);
    }

    /// Records the callee of the call that the pass is in, with its
    /// arguments in their written order.
    fn rec_call(&mut self, c: RawCallee, args: &[Arg], trailing: Option<&Expr>) {
        self.rec.callee(c, args.len(), trailing.is_some());
    }

    /// Records how a method call gives its receiver of type `ty` to `self`.
    fn rec_recv(&mut self, mode: RecvMode, ty: &Ty) {
        let derefs = self.ref_depth(ty);
        self.rec.recv(Recv {
            mode,
            derefs: u32::try_from(derefs).unwrap_or(u32::MAX),
        });
        if let Some(e) = self.rec.recv_expr.take() {
            let more = if mode == RecvMode::Deref { derefs } else { 0 };
            self.rec_adjust(e, more);
        }
    }

    /// W0107: a bare call `name(...)` finds operations `ops` of more than one
    /// effect.
    fn ambiguous_op(&mut self, name: &str, ops: &[(EffectId, usize)], span: Span) {
        let paths: Vec<String> = ops
            .iter()
            .map(|&(e, _)| {
                let id = effects::identity(self.prog, e);
                let w = effects::written(self.prog, self.module, &id)
                    .unwrap_or_else(|| self.prog.effects[e].name.clone());
                format!("`{w}.{name}(...)`")
            })
            .collect();
        let msg = format!(
            "the call `{name}(...)` can perform the operation `{name}` of more than one effect"
        );
        let d = Diagnostic::error(Code::W0107, msg, span)
            .note(format!("write the effect name: {}", paths.join(" or ")));
        self.diags.push(d);
    }

    pub(super) fn method_call(
        &mut self,
        recv: &Expr,
        method: &ast::Ident,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        if let Some(pr) = self.path_ref(recv) {
            let open = self.rec_path(recv);
            return self.method_on_path((pr, open), method, args, trailing, span);
        }
        self.open_chain = None;
        let rv = match self.place_expr(recv) {
            Some(lv) => Val::of(lv.ty),
            None => self.expr(recv),
        };
        let open = self.open_chain.take().filter(|_| {
            matches!(&recv.kind, ExprKind::MethodCall { method: m, .. }
                if matches!(rv.ty, Ty::Error) && chain::in_chain(&m.name))
        });
        let (name, source) = chain::plain(&method.name);
        if let Some(d) = open {
            if chain::is_step(name) {
                if let Some(e) = chain::step_error(name, args, trailing) {
                    if let Some(d) = self.diags.get_mut(d) {
                        e.clone_into(&mut d.message);
                        d.span = method.span;
                    }
                }
                self.lost_args(args);
                self.open_chain = Some(d);
                return Val::error();
            }
            if let Some(d) = self.diags.get_mut(d) {
                d.message = format!("a parallel chain has no step `{name}`");
                d.span = method.span;
                self.lost_args(args);
                return Val::error();
            }
        }
        self.rec.recv_expr = Some(recv.id);
        let rty = self.deref_ty(&rv.ty);
        let rty = self.inf.resolve(&rty);
        match (&rty, method.name.as_str()) {
            (Ty::Scope, "spawn") => {
                self.rec_call(RawCallee::Builtin(Builtin::Spawn), args, trailing);
                self.rec_recv(RecvMode::Value, &rv.ty);
                return self.spawn(args, trailing, span);
            }
            (Ty::Adt(a, _), "join" | "detach") if Some(*a) == self.b.task => {
                let b = if method.name == "join" {
                    Builtin::Join
                } else {
                    Builtin::Detach
                };
                self.rec_call(RawCallee::Builtin(b), args, trailing);
                self.rec_recv(RecvMode::Value, &rv.ty);
                self.no_task_args(&method.name, args, trailing, span);
                self.live = true;
                if method.name == "join" {
                    let ret = match self.deref_ty(&rv.ty) {
                        Ty::Adt(_, targs) => targs.first().cloned().unwrap_or(Ty::Error),
                        _ => Ty::Error,
                    };
                    return Val::of(ret);
                }
                return Val::default();
            }
            _ => {}
        }
        let owner = match &rty {
            Ty::Adt(a, _) => Some(Owner::Adt(*a)),
            Ty::Slice(_) => Some(Owner::Slice),
            _ => None,
        };
        let Some(f) = owner.and_then(|a| self.prog.methods.get(&(a, name.to_string())).copied())
        else {
            return self.no_method(&rty, method, args);
        };
        if source != chain::Name::Source && self.prog.fns[f].is_std {
            if chain::is_source(name) {
                return self.open_chain(source, method.span, args);
            }
            if chain::is_hidden_method(name) {
                return self.no_method(&rty, method, args);
            }
        }
        self.check_visible(ItemRef::Fn(f), &self.prog.fns[f].path, method.span);
        self.call_fn_as(f, Some(rv), None, args, trailing, span)
    }

    /// Checks the arguments of a call whose types are not known, because of an
    /// error before it. The parameters of a closure get no second error.
    fn lost_args(&mut self, args: &[Arg]) {
        for a in args {
            if let ExprKind::MethodCall { receiver, .. } = &a.value.kind {
                // The other source of a `zip`: the chain has its error.
                if chain::is_full_source(&a.value) {
                    let _ = self.expr(receiver);
                    continue;
                }
            }
            let n = match &a.value.kind {
                ExprKind::Closure { params, .. } => params.len(),
                _ => 0,
            };
            let f = FnTy {
                params: vec![Ty::Error; n],
                ret: self.inf.fresh(),
                effects: None,
                summary: None,
                item: None,
            };
            let _ = self.expr_with(&a.value, Some(&Ty::Fn(Arc::new(f))));
        }
    }

    /// Reports a chain that `chain::expand` did not replace, at its source.
    fn open_chain(&mut self, source: chain::Name, span: Span, args: &[Arg]) -> Val {
        let d = if source == chain::Name::Deep {
            Diagnostic::error(
                Code::W0115,
                "a parallel chain can be inside at most 3 other parallel chains",
                span,
            )
            .note("move the inner chain to a function")
        } else {
            Diagnostic::error(Code::W0115, "this parallel chain does not end", span)
                .note("write the chain as one expression that ends in `for_each(f)`, `collect()` or `reduce(start, f)`")
                .note("between them it can have `map(f)`, `enumerate()` and `zip(other.par_iter())`")
        };
        let at = self.diags.len();
        self.diags.push(d);
        self.lost_args(args);
        self.open_chain = Some(at);
        Val::error()
    }

    /// Reports W0104 for a method that type `rty` does not have. The
    /// arguments are still checked.
    fn no_method(&mut self, rty: &Ty, method: &ast::Ident, args: &[Arg]) -> Val {
        if !matches!(rty, Ty::Error) {
            let shown = self.show(rty);
            self.err(
                Code::W0104,
                format!("`{shown}` has no method `{}`", chain::plain(&method.name).0),
                method.span,
            );
        }
        for a in args {
            let _ = self.expr(&a.value);
        }
        Val::error()
    }

    /// A call `M.f(...)` on a module, a type or an effect `pr`. `open` is false
    /// if the path to it has a private name: that is one error (W0122), so
    /// the member of it gets no second one.
    fn method_on_path(
        &mut self,
        (pr, open): (PathRef, bool),
        method: &ast::Ident,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        match pr {
            PathRef::Mod(m) => match self.prog.lookup_in(m, &method.name) {
                Some(ItemRef::Fn(f)) => {
                    let _ = open
                        && self.check_visible(ItemRef::Fn(f), &self.prog.fns[f].path, method.span);
                    if self.is_sim_run(f) {
                        return self.sim_run(f, args, trailing, span);
                    }
                    self.call_fn_as(f, None, None, args, trailing, span)
                }
                Some(r @ ItemRef::Adt(a)) => {
                    let open = open && self.check_visible(r, &method.name, method.span);
                    self.positional_struct((a, open), args, trailing, span)
                }
                _ => {
                    self.err(
                        Code::W0101,
                        format!("no function `{}` in this module", method.name),
                        method.span,
                    );
                    Val::error()
                }
            },
            PathRef::Adt(a) => {
                if let Some(&f) = self.prog.methods.get(&(Owner::Adt(a), method.name.clone())) {
                    let _ = open
                        && self.check_visible(ItemRef::Fn(f), &self.prog.fns[f].path, method.span);
                    return self.call_fn_as(f, None, None, args, trailing, span);
                }
                if let Some(vi) = self.prog.variant_index(a, &method.name) {
                    return self.variant_ctor(a, vi, args, trailing, span);
                }
                let n = self.prog.adts[a].name.clone();
                self.err(
                    Code::W0104,
                    format!("`{n}` has no function `{}`", method.name),
                    method.span,
                );
                Val::error()
            }
            PathRef::Effect(e) => {
                if let Some(op) = self.prog.effects[e]
                    .ops
                    .iter()
                    .position(|o| o.name == method.name)
                {
                    return self.perform_op(e, op, args, trailing, span);
                }
                let n = self.prog.effects[e].name.clone();
                self.err(
                    Code::W0104,
                    format!("effect `{n}` has no operation `{}`", method.name),
                    method.span,
                );
                Val::error()
            }
        }
    }

    /// Reports W0122 if item `r`, written `text`, is private to a module that
    /// this code is not in (ADR 0027). Then the result is false.
    pub(super) fn check_visible(&mut self, r: ItemRef, text: &str, span: Span) -> bool {
        let open = self.prog.visible(self.module, r);
        if !open {
            let d = self.prog.private_item(self.module, r, text, span);
            self.diags.push(d);
        }
        open
    }

    /// Reports W0122 if this code cannot name enum `a`, whose variant `name` it
    /// uses with no path or in a pattern.
    pub(super) fn check_enum(&mut self, a: AdtId, name: &str, span: Span) {
        let r = ItemRef::Adt(a);
        if !self.prog.reachable(self.module, r) {
            let text = format!("{}.{name}", self.prog.adts[a].name);
            let d = self.prog.private_item(self.module, r, &text, span);
            self.diags.push(d);
        }
    }

    /// Reports W0122 if struct `a` has a field that this code cannot name: then
    /// it cannot make the struct or take it apart, as `verb` says.
    pub(super) fn check_parts(&mut self, a: AdtId, verb: &str, span: Span) -> bool {
        let prog = self.prog;
        let hidden = prog.hidden_field(self.module, a);
        if let Some(f) = hidden {
            self.diags.push(prog.private_parts(a, f, verb, span));
        }
        hidden.is_none()
    }

    /// Calls a function item. `recv` is the checked receiver of a method
    /// call. `inst` is the type of the item as a value, for a call through a
    /// local: the call uses its parameter and result types.
    fn call_fn_as(
        &mut self,
        f: FnId,
        recv: Option<Val>,
        inst: Option<&FnTy>,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let (sigs, prog) = (self.sigs, self.prog);
        let sig = &sigs[f];
        let name = prog.fns[f].name.as_str();
        // Only a function with `self` as its first parameter takes a receiver.
        if recv.is_some() && sig.params.first().is_none_or(|p| p.name != "self") {
            return self.no_self(f, name, args, trailing, span);
        }
        let (targs, ptys) = self.item_call_types(sig, inst);
        let call = ItemCall {
            f,
            first: usize::from(recv.is_some()),
            sig,
            name,
            inst,
            targs,
            ptys,
            span,
        };
        let slots = self.item_arg_slots(&call, args, trailing);
        self.eval_item_args(&call, recv, &slots);
        // The old lowering adds the node of the call here.
        self.live = true;
        let ret = match inst {
            Some(t) => t.ret.clone(),
            None => subst(&sig.ret, &call.targs),
        };
        // A returned function value does what the callee states about it: a
        // call of it is a call of a value.
        if sig.effects.ret.is_some() && matches!(self.inf.shallow(&ret), Ty::Fn(_)) {
            return self.made_fn(&ret);
        }
        if self.generic_result(&call, &ret) {
            return self.made_fn(&ret);
        }
        Val::of(ret)
    }

    /// Returns true if a generic callee can return what a call of a function
    /// argument returns, as a function value of a type parameter
    /// (as `generic_result` of the old lowering): then the result is a new value.
    fn generic_result(&self, call: &ItemCall<'_>, ret: &Ty) -> bool {
        if !self.has_fn(ret) || !matches!(self.inf.shallow(ret), Ty::Fn(_)) {
            return false;
        }
        let sig = call.sig;
        sig.params.iter().enumerate().any(|(j, p)| {
            let Ty::Fn(ft) = &p.ty else {
                return false;
            };
            if matches!(ft.ret, Ty::Fn(_)) {
                return false;
            }
            let gs: Vec<u32> = (0..sig.generics.len())
                .filter_map(|g| u32::try_from(g).ok())
                .filter(|&g| mentions(&ft.ret, g))
                .collect();
            if gs.is_empty() {
                return false;
            }
            let held = match call.ptys.get(j).map(|t| self.inf.shallow(t)) {
                Some(Ty::Fn(it)) => self.has_fn(&it.ret),
                _ => false,
            };
            held && gs.iter().any(|&g| mentions(&sig.ret, g))
        })
    }

    /// Reports W0104 for a method call of function `f` with no `self`
    /// parameter. The arguments are still checked.
    fn no_self(
        &mut self,
        f: FnId,
        name: &str,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let owner = self.prog.fns[f]
            .owner
            .map_or_else(String::new, |o| format!("{}.", self.prog.owner_name(o)));
        self.err(
            Code::W0104,
            format!("`{name}` has no `self` parameter: call it as `{owner}{name}(...)`"),
            span,
        );
        for a in args.iter().map(|a| &a.value).chain(trailing) {
            let _ = self.expr(a);
        }
        Val::error()
    }

    /// Returns the type arguments and the parameter types of a call of a
    /// function with signature `sig`.
    fn item_call_types(&mut self, sig: &FnSig, inst: Option<&FnTy>) -> (Vec<Ty>, Vec<Ty>) {
        let targs: Vec<Ty> = sig.generics.iter().map(|_| self.inf.fresh()).collect();
        if let Some(t) = inst {
            for (p, it) in sig.params.iter().zip(&t.params) {
                let _ = self.inf.unify(&subst(&p.ty, &targs), it);
            }
            let _ = self.inf.unify(&subst(&sig.ret, &targs), &t.ret);
        }
        let ptys: Vec<Ty> = match inst {
            Some(t) if t.params.len() == sig.params.len() => t.params.clone(),
            _ => sig.params.iter().map(|p| subst(&p.ty, &targs)).collect(),
        };
        (targs, ptys)
    }

    /// Orders the explicit arguments of a call (ADR 0009). Returns the
    /// argument of each parameter.
    fn item_arg_slots<'e>(
        &mut self,
        call: &ItemCall<'_>,
        args: &'e [Arg],
        trailing: Option<&'e Expr>,
    ) -> Vec<Option<&'e Expr>> {
        let names = ParamNames {
            what: format!("`{}`", call.name),
            noun: "parameter",
            names: call.sig.params.iter().map(|p| p.name.as_str()).collect(),
            first: call.first,
        };
        // A call through a local is a call of the value (`rec_callee_local`).
        if call.inst.is_none() {
            self.rec_call(RawCallee::Item(call.f, call.targs.clone()), args, trailing);
            if let Some(c) = self.rec.callee_name.take() {
                self.rec.res(c, RawRes::Fn(call.f, call.targs.clone()));
            }
        }
        let order = self.order_args(&names, args, trailing, call.span);
        self.rec.args(order.get(call.first..).unwrap_or_default());
        slot_exprs(&order, args, trailing)
    }

    /// Checks the arguments of a call in the order of the parameters.
    fn eval_item_args(&mut self, call: &ItemCall<'_>, recv: Option<Val>, slots: &[Option<&Expr>]) {
        let (first, span) = (call.first, call.span);
        let mut recv = recv;
        for (i, slot) in slots.iter().enumerate() {
            let (val, aspan) = if let (0, Some(r)) = (i, recv.take()) {
                (r, span)
            } else if let Some(e) = *slot {
                let expected = match self.inf.shallow(&call.ptys[i]) {
                    Ty::Fn(f) => Some((*f).clone()),
                    _ => None,
                };
                let v = match (&e.kind, expected) {
                    (ExprKind::Closure { params, body }, Some(fty)) => {
                        self.closure(e, params, body, Some(&fty))
                    }
                    _ => self.expr(e),
                };
                (v, e.span)
            } else {
                (Val::error(), span)
            };
            let pt = call.ptys[i].clone();
            let is_ref_param = matches!(self.inf.shallow(&pt), Ty::Ref(_));
            let arg_is_ref = matches!(self.inf.shallow(&val.ty), Ty::Ref(_));
            if is_ref_param && !arg_is_ref && i == 0 && first == 1 {
                // `x.m()` borrows `x` when `m` takes `self` by reference.
                self.rec_recv(RecvMode::Borrow, &val.ty);
                if let Ty::Ref(inner) = self.inf.shallow(&pt) {
                    self.unify(&inner, &val.ty, aspan);
                }
                continue;
            }
            if i == 0 && first == 1 && arg_is_ref && !is_ref_param {
                // A method that takes `self` by value through a reference.
                self.rec_recv(RecvMode::Deref, &val.ty);
                let inner = self.deref_ty(&val.ty);
                self.unify(&pt, &inner, aspan);
                continue;
            }
            if i == 0 && first == 1 {
                let mode = if is_ref_param {
                    RecvMode::Ref
                } else {
                    RecvMode::Value
                };
                self.rec_recv(mode, &val.ty);
            }
            let through = self.unify_arg(&pt, &val, aspan);
            if let Some(x) = slot {
                self.rec_adjust(x.id, usize::from(through));
            }
        }
    }

    /// Unifies the type of argument `v` with parameter type `pt`. A copy
    /// value behind a reference goes to a parameter that is not a reference
    /// by value. Returns true if the argument follows its reference.
    fn unify_arg(&mut self, pt: &Ty, v: &Val, span: Span) -> bool {
        let p = self.inf.shallow(pt);
        if let (false, Ty::Ref(inner)) = (
            matches!(p, Ty::Ref(_) | Ty::Var(_)),
            self.inf.shallow(&v.ty),
        ) {
            if self.is_copy(&inner) {
                self.unify(pt, &inner, span);
                return true;
            }
        }
        self.unify(pt, &v.ty, span);
        false
    }

    /// A call of the function value in local `l`.
    fn call_value(&mut self, l: usize, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let Ty::Fn(fty) = self.inf.shallow(&self.locals[l].ty) else {
            let shown = self.show(&self.locals[l].ty.clone());
            let name = self.locals[l].name.clone();
            self.err(
                Code::W0105,
                format!("`{name}` has type `{shown}` and cannot be called"),
                span,
            );
            return Val::error();
        };
        let callee = self.local_fn_info(l);
        // A function item: the call is a call of the item.
        if let (None, Some(f), None) = (callee.summary, callee.item, callee.param) {
            return self.call_fn_as(f, None, Some(&fty), args, trailing, span);
        }
        // A closure, a function parameter and a join of values have no
        // parameter names: the arguments bind by position.
        let name = self.locals[l].name.clone();
        self.no_names(&format!("`{name}`"), args);
        let exprs: Vec<&Expr> = args.iter().map(|a| &a.value).chain(trailing).collect();
        if exprs.len() != fty.params.len() {
            self.err(
                Code::W0103,
                format!("`{name}` takes {} arguments", fty.params.len()),
                span,
            );
        }
        for (i, a) in exprs.iter().enumerate() {
            let v = match (&a.kind, fty.params.get(i).map(|t| self.inf.shallow(t))) {
                (ExprKind::Closure { params, body }, Some(Ty::Fn(f))) => {
                    self.closure(a, params, body, Some(&f))
                }
                _ => self.expr(a),
            };
            if let Some(pt) = fty.params.get(i) {
                let through = self.unify_arg(pt, &v, a.span);
                self.rec_adjust(a.id, usize::from(through));
            }
        }
        self.live = true;
        self.made_fn(&fty.ret)
    }

    /// `resume(v)` in a clause: the continuation in local `l`.
    fn resume(&mut self, l: usize, args: &[Arg], span: Span) -> Val {
        let Some((arg, ret, mode)) = self.cont_of(l) else {
            return Val::error();
        };
        if args.len() != 1 {
            self.err(Code::W0103, "`resume` takes one argument", span);
        }
        self.no_names("`resume`", args);
        self.cont_use(mode, span);
        for a in args {
            let v = self.expr(&a.value);
            self.unify(&arg, &v.ty, a.value.span);
        }
        self.live = true;
        Val::of(ret)
    }

    fn print(&mut self, args: &[Arg]) -> Val {
        self.no_names("`print`", args);
        for a in args {
            let _ = self.expr(&a.value);
        }
        self.live = true;
        Val::default()
    }

    fn positional_struct(
        &mut self,
        (a, open): (AdtId, bool),
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let prog = self.prog;
        let AdtKind::Struct(defs) = &prog.adts[a].kind else {
            self.err(Code::W0105, "this type has no constructor", span);
            return Val::error();
        };
        let open = open && self.check_parts(a, "make", span);
        let targs = self.fresh_args(a);
        self.rec_call(RawCallee::Struct(a, targs.clone()), args, trailing);
        // A named argument gives the field with its name (ADR 0009).
        let names = ParamNames {
            what: format!("`{}`", prog.adts[a].name),
            noun: "field",
            names: defs.iter().map(|d| d.name.as_str()).collect(),
            first: 0,
        };
        let before = self.diags.len();
        let order = self.order_args(&names, args, trailing, span);
        if !open {
            // The number of fields is not for this code to know.
            let mut i = 0;
            self.diags.retain(|d| {
                i += 1;
                i <= before || d.code != Code::W0103
            });
        }
        self.rec.args(&order);
        let given: Vec<(usize, &Expr)> = slot_exprs(&order, args, trailing)
            .into_iter()
            .enumerate()
            .filter_map(|(i, e)| e.map(|e| (i, e)))
            .collect();
        for (i, e) in given {
            let v = self.expr(e);
            let ft = subst(&defs[i].ty, &targs);
            self.unify(&ft, &v.ty, e.span);
        }
        Val::of(Ty::Adt(a, targs))
    }

    fn variant_ctor(
        &mut self,
        adt: AdtId,
        vi: usize,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let prog = self.prog;
        let AdtKind::Enum(vs) = &prog.adts[adt].kind else {
            return Val::error();
        };
        let targs = self.fresh_args(adt);
        self.rec_call(RawCallee::Variant(adt, vi, targs.clone()), args, trailing);
        let fields = &vs[vi].fields;
        // A variant has no field names: its arguments bind by position.
        self.no_names(&format!("variant `{}`", vs[vi].name), args);
        let exprs: Vec<&Expr> = args.iter().map(|a| &a.value).chain(trailing).collect();
        if fields.len() != exprs.len() {
            self.err(
                Code::W0103,
                format!("variant `{}` has {} fields", vs[vi].name, fields.len()),
                span,
            );
        }
        for (ft, e) in fields.iter().zip(&exprs) {
            let v = self.expr(e);
            let ft = subst(ft, &targs);
            self.unify(&ft, &v.ty, e.span);
        }
        Val::of(Ty::Adt(adt, targs))
    }

    /// Performs an effect operation.
    fn perform_op(
        &mut self,
        e: EffectId,
        op: usize,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let prog = self.prog;
        let o = &prog.effects[e].ops[op];
        self.rec_call(RawCallee::Op(e, op), args, trailing);
        let slots = self.op_slots(o, args, trailing, span);
        for (i, pt) in o.params.iter().enumerate() {
            let Some(x) = slots[i] else {
                continue;
            };
            let v = match (&x.kind, self.inf.shallow(pt)) {
                (ExprKind::Closure { params, body }, Ty::Fn(f)) => {
                    self.closure(x, params, body, Some(&f))
                }
                _ => self.expr(x),
            };
            self.unify(pt, &v.ty, x.span);
        }
        self.live = true;
        Val::of(o.ret.clone())
    }

    /// Orders the arguments of operation `o`.
    fn op_slots<'e>(
        &mut self,
        o: &OpDef,
        args: &'e [Arg],
        trailing: Option<&'e Expr>,
        span: Span,
    ) -> Vec<Option<&'e Expr>> {
        let names = ParamNames {
            what: format!("operation `{}`", o.name),
            noun: "parameter",
            names: o.param_names.iter().map(String::as_str).collect(),
            first: 0,
        };
        let order = self.order_args(&names, args, trailing, span);
        self.rec.args(&order);
        slot_exprs(&order, args, trailing)
    }

    // -----------------------------------------------------------------------
    // Tasks
    // -----------------------------------------------------------------------

    fn closure_arg(&mut self, e: &Expr, ret: Option<Ty>) -> Val {
        match &e.kind {
            ExprKind::Closure { params, body } => {
                let fty = FnTy {
                    params: Vec::new(),
                    ret: ret.unwrap_or_else(|| self.inf.fresh()),
                    effects: None,
                    summary: None,
                    item: None,
                };
                self.closure(e, params, body, Some(&fty))
            }
            _ => self.expr(e),
        }
    }

    fn spawn(&mut self, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let Some(e) = args.first().map(|a| &a.value).or(trailing) else {
            self.err(Code::W0103, "`spawn` takes a closure", span);
            return Val::error();
        };
        if args.len() + usize::from(trailing.is_some()) > 1 {
            self.err(Code::W0103, "`spawn` takes one closure", span);
        }
        self.no_names("`spawn`", args);
        let v = self.closure_arg(e, None);
        let Some(ret) = self.task_ret(&v, "spawn", e.span) else {
            return Val::error();
        };
        // The old lowering adds the node that starts the task.
        self.live = true;
        if self.scopes == 0 {
            self.err(Code::W0115, "`spawn` needs a `scope`", span);
        }
        Val::of(
            self.b
                .task
                .map_or(Ty::Error, |task| Ty::Adt(task, vec![ret])),
        )
    }

    /// Reports W0103 for an argument of `t.join` or `t.detach` (`name`).
    fn no_task_args(&mut self, name: &str, args: &[Arg], trailing: Option<&Expr>, span: Span) {
        if args.is_empty() && trailing.is_none() {
            return;
        }
        let what = format!("`{name}`");
        self.err(Code::W0103, format!("{what} takes no arguments"), span);
        self.no_names(&what, args);
        for e in args.iter().map(|a| &a.value).chain(trailing) {
            let _ = self.expr(e);
        }
    }

    /// Returns the result type of a task that runs `v`. Reports W0102 if `v`
    /// is not a function, and W0103 if it takes arguments.
    fn task_ret(&mut self, v: &Val, what: &str, span: Span) -> Option<Ty> {
        // A value whose type is not known yet is a function with no
        // parameters.
        if matches!(self.inf.shallow(&v.ty), Ty::Var(_)) {
            let f = Ty::Fn(Arc::new(FnTy {
                params: Vec::new(),
                ret: self.inf.fresh(),
                effects: None,
                summary: None,
                item: None,
            }));
            self.unify(&f, &v.ty, span);
        }
        let Ty::Fn(f) = self.inf.shallow(&v.ty) else {
            if !matches!(self.inf.shallow(&v.ty), Ty::Error) {
                let shown = self.show(&v.ty);
                let noun = if what == "fork" {
                    "closures"
                } else {
                    "a closure"
                };
                self.err(
                    Code::W0102,
                    format!("`{what}` takes {noun}, found `{shown}`"),
                    span,
                );
            }
            return None;
        };
        if !f.params.is_empty() {
            self.err(
                Code::W0103,
                format!("a closure of `{what}` takes no arguments"),
                span,
            );
        }
        Some(f.ret.clone())
    }

    fn fork(&mut self, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let mut rets = Vec::new();
        let branches: Vec<&Expr> = args.iter().map(|a| &a.value).chain(trailing).collect();
        if branches.len() < 2 {
            self.err(Code::W0103, "`fork` needs at least two closures", span);
        }
        self.no_names("`fork`", args);
        for e in branches {
            let v = self.closure_arg(e, None);
            rets.push(self.task_ret(&v, "fork", e.span).unwrap_or(Ty::Error));
        }
        self.live = true;
        Val::of(Ty::Tuple(rets))
    }

    /// `sim.run(seed: N) { body }`.
    fn sim_run(&mut self, f: FnId, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let names = ["seed", "workers"];
        let mut given = [false; 2];
        let mut pos = 0;
        self.rec_call(RawCallee::Item(f, Vec::new()), args, trailing);
        let mut order: [Option<usize>; 3] = [None, None, trailing.map(|_| args.len())];
        for (k, a) in args.iter().enumerate() {
            let v = self.expr(&a.value);
            self.rec_peel(a.value.id, &v.ty);
            let t = self.deref_ty(&v.ty);
            self.unify(&Ty::Int(IntTy::U64), &t, a.value.span);
            let ix = if let Some(n) = &a.name {
                names.iter().position(|x| *x == n.name)
            } else {
                while pos < names.len() && given[pos] {
                    pos += 1;
                }
                (pos < names.len()).then_some(pos)
            };
            match ix {
                Some(i) if !given[i] => {
                    given[i] = true;
                    order[i] = Some(k);
                }
                Some(i) => {
                    let msg = format!("argument `{}` is given twice", names[i]);
                    self.err(Code::W0103, msg, a.value.span);
                }
                None => match &a.name {
                    Some(n) => {
                        let msg = format!("`sim.run` has no parameter named `{}`", n.name);
                        self.err(Code::W0104, msg, n.span);
                    }
                    None => self.err(
                        Code::W0103,
                        "`sim.run` takes `seed` and `workers`",
                        a.value.span,
                    ),
                },
            }
        }
        self.rec.args(&order);
        if !given[0] {
            self.err(Code::W0103, "`sim.run` needs a `seed`", span);
        }
        let Some(body) = trailing else {
            self.err(Code::W0103, "`sim.run` takes a block", span);
            return Val::default();
        };
        // The body is a `fn()`: its value is a discarded expression
        // statement (W0601 for a linear value), as the body of a function
        // that returns `()`.
        let _ = match &body.kind {
            ExprKind::Closure { params, body: b } => self.unit_closure(body, params, b),
            _ => self.closure_arg(body, Some(Ty::Unit)),
        };
        self.live = true;
        Val::default()
    }
}

/// Returns true if type `t` names type parameter `j`.
fn mentions(t: &Ty, j: u32) -> bool {
    match t {
        Ty::Param(i) => *i == j,
        Ty::Tuple(ts) | Ty::Adt(_, ts) => ts.iter().any(|x| mentions(x, j)),
        Ty::Ref(x) | Ty::Slice(x) | Ty::Array(x, _) => mentions(x, j),
        Ty::Cont(a, b) => mentions(a, j) || mentions(b, j),
        Ty::Fn(f) => f.params.iter().any(|x| mentions(x, j)) || mentions(&f.ret, j),
        _ => false,
    }
}

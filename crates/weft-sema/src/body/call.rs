//! Calls: functions, methods, constructors, effect operations and built-ins.

use std::collections::BTreeSet;
use weft_syntax::diag::Code;

use weft_syntax::diag::Diagnostic;

use super::fnval::{Callee, Given};
use super::roots;
use super::{
    ast, effects, AdtId, AdtKind, Arc, Arg, CapId, ContInfo, EffectId, Expr, ExprKind, FnId, FnSig,
    FnTy, ItemRef, Lower, NodeId, PathRef, PlaceId, SigRoot, Span, TaskKind, Ty, Val, VarId,
    VarKind,
};
use crate::thir::record::{RawCallee, RawRes};
use crate::thir::{Builtin, Recv, RecvMode};

/// One evaluated argument.
struct ArgVal {
    val: Val,
    span: Span,
}

/// A call of a function item while it is lowered (`Lower::call_fn_as`).
struct ItemCall<'a> {
    /// The callee.
    f: FnId,
    /// The signature of the callee.
    sig: &'a FnSig,
    /// The name of the callee.
    name: &'a str,
    /// The type of the item as a value, for a call through a local.
    inst: Option<&'a FnTy>,
    /// The type arguments of the call.
    targs: Vec<Ty>,
    /// The parameter types of the call.
    ptys: Vec<Ty>,
    /// 1 for a method call: the first parameter gets the receiver. Else 0.
    first: usize,
    /// The location of the call.
    span: Span,
}

impl ItemCall<'_> {
    /// Returns true if parameter `i` has a function type: it gets a callback
    /// that the callee can call. A parameter of a type parameter gets a value
    /// that the callee can only keep.
    fn callback(&self, i: usize) -> bool {
        self.sig
            .params
            .get(i)
            .is_some_and(|p| matches!(p.ty, Ty::Fn(_)))
    }

    /// Returns the callee root index of parameter `i` (`Lower::sig_root`).
    fn root_of(&self, i: usize) -> u32 {
        Lower::sig_root(self.sig, i)
    }
}

/// A function value argument of a call of a function value: its position,
/// what it is, its row and the places that it points into.
type FnArgOf = (usize, super::FnInfo, Option<Vec<String>>, Vec<PlaceId>);

/// The arguments of a call of a function value after their evaluation
/// (`Lower::eval_value_args`), by position.
struct ValueArgs {
    /// The variables that hold the arguments until the call.
    held: Vec<VarId>,
    /// The places of the reference arguments.
    arg_places: Vec<Vec<PlaceId>>,
    /// The types of the arguments.
    arg_tys: Vec<Ty>,
    /// Each function value argument: its position, what it is, its row and
    /// the places that it points into.
    fns: Vec<FnArgOf>,
    /// The capabilities of the function value arguments.
    fn_caps: BTreeSet<super::caps::Held>,
    /// Each function value argument, by position.
    fn_vals: Vec<(usize, Val)>,
    /// The places that a by-value argument points into.
    value_refs: Vec<(usize, Vec<PlaceId>)>,
    /// The variables that hold the moved arguments until the call.
    taken: Vec<VarId>,
    /// Each argument that holds a function value in a field or an element.
    holders: Vec<(usize, Val, Span)>,
}

/// The arguments of a perform after their evaluation (`Lower::eval_op_args`),
/// by parameter.
#[derive(Default)]
struct OpArgs {
    /// The variables that hold the arguments until the perform.
    held: Vec<VarId>,
    /// The places of the reference arguments.
    arg_places: Vec<Vec<PlaceId>>,
    /// The places that a by-value argument points into.
    value_refs: Vec<(usize, Vec<PlaceId>)>,
    /// Each function value argument: its position, what it is and its row.
    fns: Vec<(usize, super::FnInfo, Option<Vec<String>>)>,
    /// Each argument that is a function value or holds one.
    fn_args: Vec<(usize, Val, Span)>,
    /// Each reference argument that points to a function value.
    ref_fns: Vec<(usize, Val, Span)>,
    /// The variables that hold the moved arguments until the perform.
    taken: Vec<VarId>,
}

/// The arguments of a call of a function item after their evaluation
/// (`Lower::eval_item_args`), by parameter.
struct ItemArgs {
    /// The arguments.
    vals: Vec<ArgVal>,
    /// The places of the reference arguments.
    arg_places: Vec<Vec<PlaceId>>,
    /// The places that a by-value argument points into.
    value_refs: Vec<(usize, Vec<PlaceId>)>,
    /// The variables that hold the arguments until the call node.
    held_vars: Vec<VarId>,
    /// The variables of the arguments that move before the call.
    taken: Vec<VarId>,
    /// The values that the callee can keep, for example in a container.
    kept_vals: Vec<Val>,
    /// The places of the `Rc` handles on the way to the receiver.
    recv_deps: Vec<PlaceId>,
    /// The closures at a parameter of a type parameter with a carrier
    /// (`Lower::carriers`). The call runs them, then they move into the
    /// callee: they move after the call node, so a second move of the same
    /// closure is still an error.
    after: Vec<(Val, Span)>,
}

/// The node of a call of a function item (`Lower::item_call_node`).
struct ItemNode {
    /// The node.
    n: NodeId,
    /// The split of the places of the call (`Lower::fresh_split`).
    split: u32,
    /// The places that the call mutates, with their callee root indexes.
    muts: Vec<(PlaceId, u32)>,
    /// The callee root index of each argument.
    roots: Vec<u32>,
    /// The length of `performs_at` before the call.
    performs_from: usize,
    /// The length of `escapes_at` before the call.
    escapes_from: usize,
}

/// The parts of one call that `Lower::call_flows` reads.
#[derive(Clone, Copy)]
struct Flows<'a> {
    /// The signature of the callee.
    sig: &'a FnSig,
    /// The arguments.
    vals: &'a [ArgVal],
    /// The places of the reference arguments, by position.
    arg_places: &'a [Vec<PlaceId>],
    /// The parameter types of the call.
    ptys: &'a [Ty],
    /// The places that the call mutates, with their callee root indexes.
    muts: &'a [(PlaceId, u32)],
    /// The callee has no body: a function of the prelude or a foreign function.
    no_body: bool,
}

impl Lower<'_> {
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
                    return self.print(args, span);
                }
                "fork" => {
                    self.rec_builtin(callee, Builtin::Fork, args, trailing);
                    return self.fork(args, trailing, span);
                }
                _ => {}
            }
            match self.prog.lookup(self.module, &id.name) {
                Some(ItemRef::Fn(f)) => {
                    self.rec.callee_name = Some(callee.id);
                    return self.call_fn(f, None, args, trailing, span);
                }
                Some(ItemRef::Adt(a)) => {
                    self.rec.res(callee.id, RawRes::Struct(a));
                    return self.positional_struct(a, args, trailing, span);
                }
                _ => {}
            }
            if let Some(&(adt, vi)) = self.prog.variants.get(&id.name).and_then(|v| v.first()) {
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
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        }
        // The callee is still lowered, for the diagnostics inside it.
        let _ = self.expr(callee);
        self.err(Code::W0105, "this expression cannot be called", callee.span);
        Val {
            ty: Ty::Error,
            ..Val::default()
        }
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

    /// Records the callee of the call that the lowering is in, with its
    /// arguments in their written order.
    fn rec_call(&mut self, c: RawCallee, args: &[Arg], trailing: Option<&Expr>) {
        self.rec.callee(c, args.len(), trailing.is_some());
    }

    /// Records how a method call gives its receiver of type `ty` to `self`.
    /// The receiver expression ([`crate::thir::record::Recorder::recv_expr`])
    /// gets its dereferences: the dereference of its place, and for `Deref`
    /// the references that the call follows.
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

    /// W0107: a bare call `name(...)` at `span` finds operations `ops` of more
    /// than one effect of one module. The effect path tells which one it is.
    fn ambiguous_op(&mut self, name: &str, ops: &[(crate::program::EffectId, usize)], span: Span) {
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
        // The receiver chain of a long method chain recurses through here, so the
        // rare paths are in functions of their own: this frame stays small.
        if let Some(pr) = self.path_ref(recv) {
            self.rec_path(recv);
            return self.method_on_path(pr, method, args, trailing, span);
        }
        // A method on a value.
        let rv = match self.place_expr(recv) {
            Some(lv) => {
                // A receiver that holds references points where they point.
                let refs = if lv.through_ref || !self.holds_refs(&lv.ty) {
                    Vec::new()
                } else {
                    self.held_refs(&lv.places)
                };
                let local = lv.owner;
                let var = local.map(|l| self.locals[l].var);
                let (tasks, summary) = local.map_or((BTreeSet::new(), None), |l| {
                    (self.locals[l].tasks.clone(), self.locals[l].summary)
                });
                Val {
                    ty: lv.ty.clone(),
                    refs,
                    var,
                    local,
                    place: Some(lv),
                    tasks,
                    summary,
                    ..Val::default()
                }
            }
            None => self.expr(recv),
        };
        self.rec.recv_expr = Some(recv.id);
        let rty = self.deref_ty(&rv.ty);
        let rty = self.inf.resolve(&rty);
        match (&rty, method.name.as_str()) {
            (Ty::Scope, "spawn") => {
                self.rec_call(RawCallee::Builtin(Builtin::Spawn), args, trailing);
                self.rec_recv(RecvMode::Value, &rv.ty);
                return self.spawn(&rv, args, trailing, span);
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
                return self.join(&rv, method.name == "join", span);
            }
            _ => {}
        }
        let owner = match &rty {
            Ty::Adt(a, _) => Some(*a),
            _ => None,
        };
        let Some(f) = owner.and_then(|a| self.prog.methods.get(&(a, method.name.clone())).copied())
        else {
            return self.no_method(&rty, method, args);
        };
        self.check_visible(f, method.span);
        self.note_via_call(recv, f, &method.name, span);
        self.call_fn(f, Some(rv), args, trailing, span)
    }

    /// Reports W0104 for a method that type `rty` does not have. The arguments
    /// are still lowered.
    fn no_method(&mut self, rty: &Ty, method: &ast::Ident, args: &[Arg]) -> Val {
        if !matches!(rty, Ty::Error) {
            let shown = self.show(rty);
            self.err(
                Code::W0104,
                format!("`{shown}` has no method `{}`", method.name),
                method.span,
            );
        }
        for a in args {
            let _ = self.expr(&a.value);
        }
        Val {
            ty: Ty::Error,
            ..Val::default()
        }
    }

    /// Records a call of method `f` (`name`) at `span` whose receiver is a part of
    /// a reference local with one reference, if the method changes only places of
    /// its receiver: it states no effect, takes no function value, runs no stored
    /// value, and each place that it mutates is in `self`. `finish_via_calls`
    /// then gives the call node `writes_via` if its mutations are below the
    /// local. The record keeps the places of the local now.
    fn note_via_call(&mut self, recv: &Expr, f: FnId, name: &str, span: Span) {
        let Some(l) = super::stmt::base_name(recv).and_then(|id| self.lookup_local(&id.name))
        else {
            return;
        };
        let sig = &self.sigs[f];
        let e = &sig.effects;
        let quiet = e.named.is_empty()
            && e.passthrough.is_empty()
            && e.lent.is_empty()
            && e.stores.is_empty()
            && !e.multi
            && !e.reaches
            && e.muts.iter().all(|m| m.root == SigRoot::Param(0))
            && !sig.params.iter().any(|p| self.has_fn(&p.ty));
        if !quiet || !self.one_ref_local(l) {
            return;
        }
        self.via_calls.push(super::ViaCall {
            var: self.locals[l].var,
            refs: self.locals[l].refs.clone(),
            from: self.facts.nodes.len(),
            span,
            label: name.to_string(),
        });
    }

    /// A call `M.f(...)` on a module, a type or an effect `pr`.
    fn method_on_path(
        &mut self,
        pr: PathRef,
        method: &ast::Ident,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let error = Val {
            ty: Ty::Error,
            ..Val::default()
        };
        match pr {
            PathRef::Mod(m) => match self.prog.lookup_in(m, &method.name) {
                Some(ItemRef::Fn(f)) => {
                    self.check_visible(f, method.span);
                    if self.is_sim_run(f) {
                        return self.sim_run(f, args, trailing, span);
                    }
                    self.call_fn(f, None, args, trailing, span)
                }
                Some(ItemRef::Adt(a)) => self.positional_struct(a, args, trailing, span),
                _ => {
                    self.err(
                        Code::W0101,
                        format!("no function `{}` in this module", method.name),
                        method.span,
                    );
                    error
                }
            },
            PathRef::Adt(a) => {
                if let Some(&f) = self.prog.methods.get(&(a, method.name.clone())) {
                    self.check_visible(f, method.span);
                    return self.call_fn(f, None, args, trailing, span);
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
                error
            }
            PathRef::Effect(e) => {
                // A path into another unit names only a `pub` effect.
                if !effects::visible(self.prog, self.module, e) {
                    let msg = format!(
                        "effect `{}` is private: it is not `pub` in its package",
                        effects::identity(self.prog, e)
                    );
                    self.err(Code::W0101, msg, method.span);
                }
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
                error
            }
        }
    }

    /// Reports W0101 if function `f` is private in another unit: the project
    /// can name only the `pub` functions of a dependency, and the reverse.
    pub(super) fn check_visible(&mut self, f: FnId, span: Span) {
        let def = &self.prog.fns[f];
        let (here, there) = (
            self.prog.mods[self.module].unit,
            self.prog.mods[def.module].unit,
        );
        if !def.is_pub && !def.is_std && here != there {
            let msg = format!("`{}` is private: it is not `pub` in its package", def.path);
            self.err(Code::W0101, msg, span);
        }
    }

    /// Calls a function item. `recv` is the evaluated receiver of a method call.
    pub(super) fn call_fn(
        &mut self,
        f: FnId,
        recv: Option<Val>,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        self.call_fn_as(f, recv, None, args, trailing, span)
    }

    /// Returns the callee root index of parameter `i`: a parameter with `in`
    /// shares the root of its place.
    fn sig_root(sig: &FnSig, i: usize) -> u32 {
        let mut i = i;
        for _ in 0..sig.params.len() {
            match sig
                .params
                .get(i)
                .and_then(|p| p.place.as_ref())
                .map(|pl| &pl.root)
            {
                Some(SigRoot::Param(j)) if *j != i => i = *j,
                _ => break,
            }
        }
        roots::param(i)
    }

    /// Calls a function item. `inst` is the type of the item as a value, for a call
    /// through a local: the call uses its parameter and result types.
    ///
    /// Each part of the call is a function of its own: the order of the
    /// arguments (`item_arg_slots`), their evaluation (`eval_item_args`), the call
    /// node (`item_call_node`), the places of the arguments
    /// (`check_arg_places`), the effects (`item_call_effects`), the function
    /// values that the callee gets (`item_fn_args`), what the callee keeps
    /// (`item_call_keeps`) and the result (`item_call_result`).
    pub(super) fn call_fn_as(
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
        let mut a = self.eval_item_args(&call, recv, &slots);
        let node = self.item_call_node(&call, &mut a);
        self.check_arg_places(&call, &a, &node);
        let abort = self.item_call_effects(&call, &a, &node);
        let fns = self.item_fn_args(&call, &a, &node);
        self.item_call_keeps(&call, &a, &node, abort);
        self.item_call_result(&call, a, &node, &fns)
    }

    /// Reports W0104 for a method call of function `f` with no `self`
    /// parameter. The arguments are still lowered.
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
            .map_or_else(String::new, |a| format!("{}.", self.prog.adts[a].name));
        self.err(
            Code::W0104,
            format!("`{name}` has no `self` parameter: call it as `{owner}{name}(...)`"),
            span,
        );
        for a in args.iter().map(|a| &a.value).chain(trailing) {
            let _ = self.expr(a);
        }
        Val {
            ty: Ty::Error,
            ..Val::default()
        }
    }

    /// Returns the type arguments and the parameter types of a call of a
    /// function with signature `sig`. The type of the value gives the type
    /// arguments of a call through a local (`inst`).
    fn item_call_types(&mut self, sig: &FnSig, inst: Option<&FnTy>) -> (Vec<Ty>, Vec<Ty>) {
        let targs: Vec<Ty> = sig.generics.iter().map(|_| self.inf.fresh()).collect();
        if let Some(t) = inst {
            for (p, it) in sig.params.iter().zip(&t.params) {
                let _ = self.inf.unify(&super::subst(&p.ty, &targs), it);
            }
            let _ = self.inf.unify(&super::subst(&sig.ret, &targs), &t.ret);
        }
        let ptys: Vec<Ty> = match inst {
            Some(t) if t.params.len() == sig.params.len() => t.params.clone(),
            _ => sig
                .params
                .iter()
                .map(|p| super::subst(&p.ty, &targs))
                .collect(),
        };
        (targs, ptys)
    }

    /// Orders the explicit arguments of a call: named arguments go to their
    /// parameter (ADR 0009). Returns the argument of each parameter.
    fn item_arg_slots<'e>(
        &mut self,
        call: &ItemCall<'_>,
        args: &'e [Arg],
        trailing: Option<&'e Expr>,
    ) -> Vec<Option<&'e Expr>> {
        let (first, span) = (call.first, call.span);
        let names = super::args::ParamNames {
            what: format!("`{}`", call.name),
            noun: "parameter",
            names: call.sig.params.iter().map(|p| p.name.as_str()).collect(),
            first,
        };
        // A call through a local is a call of the value (`rec_callee_local`).
        if call.inst.is_none() {
            self.rec_call(RawCallee::Item(call.f, call.targs.clone()), args, trailing);
            if let Some(c) = self.rec.callee_name.take() {
                self.rec.res(c, RawRes::Fn(call.f, call.targs.clone()));
            }
        }
        let order = self.order_args(&names, args, trailing, span);
        self.rec.args(order.get(first..).unwrap_or_default());
        // The interpreter does not know the callee of a method of a value or of
        // an item in a local when it compiles the call: it uses this order.
        if (first == 1 || call.inst.is_some()) && args.iter().any(|a| a.name.is_some()) {
            let given = order
                .iter()
                .skip(first)
                .map(|s| s.and_then(|k| u32::try_from(k).ok()))
                .collect();
            self.facts.arg_order.push((span, given));
        }
        super::args::slot_exprs(&order, args, trailing)
    }

    /// Evaluates the arguments of a call in the order of the parameters. `recv`
    /// is the evaluated receiver of a method call.
    fn eval_item_args(
        &mut self,
        call: &ItemCall<'_>,
        recv: Option<Val>,
        slots: &[Option<&Expr>],
    ) -> ItemArgs {
        let (f, sig, ptys, first, span) = (call.f, &call.sig, &call.ptys, call.first, call.span);
        let callback = |i: usize| call.callback(i);
        let mut value_refs: Vec<(usize, Vec<PlaceId>)> = Vec::new();
        let mut recv = recv;
        let mut recv_deps = Vec::new();
        let mut vals: Vec<ArgVal> = Vec::new();
        let mut arg_places: Vec<Vec<PlaceId>> = Vec::new();
        let mut held_vars = Vec::new();
        let mut taken = Vec::new();
        let mut kept_vals: Vec<Val> = Vec::new();
        let mut after = Vec::new();
        for i in 0..slots.len() {
            let later = slots[i + 1..].iter().any(Option::is_some);
            let mut av = if let (0, Some(r)) = (i, recv.take()) {
                ArgVal { val: r, span }
            } else if let Some(e) = slots[i] {
                let expected = match self.inf.shallow(&ptys[i]) {
                    Ty::Fn(f) => Some((*f).clone()),
                    _ => None,
                };
                let v = match (&e.kind, expected) {
                    (ExprKind::Closure { params, body }, Some(fty)) => {
                        self.closure(e, params, body, Some(&fty))
                    }
                    _ => self.expr(e),
                };
                ArgVal {
                    val: v,
                    span: e.span,
                }
            } else {
                ArgVal {
                    val: Val {
                        ty: Ty::Error,
                        ..Val::default()
                    },
                    span,
                }
            };
            let pt = ptys[i].clone();
            let is_ref_param = matches!(self.inf.shallow(&pt), Ty::Ref(_));
            let arg_is_ref = matches!(self.inf.shallow(&av.val.ty), Ty::Ref(_));
            if is_ref_param && !arg_is_ref && i == 0 && first == 1 {
                self.rec_recv(RecvMode::Borrow, &av.val.ty);
                // `x.m()` borrows `x` when `m` takes `self` by reference.
                let places = if let Some(lv) = av.val.place.as_ref() {
                    // The callee can read a place field: it needs a value (W0304).
                    let ps = lv.places.clone();
                    self.touch_unset(&ps);
                    ps
                } else {
                    // A temporary receiver goes away after the call.
                    let v = av.val.clone();
                    self.drop_value(&v, av.span);
                    vec![self.temp_root(av.span, &av.val.ty)]
                };
                recv_deps = av
                    .val
                    .place
                    .as_ref()
                    .map_or_else(Vec::new, |lv| lv.deps.clone());
                if let Ty::Ref(inner) = self.inf.shallow(&pt) {
                    self.unify(&inner, &av.val.ty, av.span);
                }
                if later {
                    // The borrow depends on the `Rc` handles on the way too.
                    let mut refs = places.clone();
                    refs.extend(recv_deps.iter().copied());
                    let borrow = Val {
                        ty: pt.clone(),
                        refs,
                        ..Val::default()
                    };
                    held_vars.extend(self.hold(&borrow, "receiver", av.span));
                }
                arg_places.push(places.clone());
                av.val.refs = places;
                vals.push(av);
                continue;
            }
            if i == 0 && first == 1 && arg_is_ref && !is_ref_param {
                self.rec_recv(RecvMode::Deref, &av.val.ty);
                // A method that takes `self` by value through a reference.
                let inner = self.deref_ty(&av.val.ty);
                self.unify(&pt, &inner, av.span);
                arg_places.push(Vec::new());
                vals.push(av);
                continue;
            }
            if i == 0 && first == 1 {
                let mode = if is_ref_param {
                    RecvMode::Ref
                } else {
                    RecvMode::Value
                };
                self.rec_recv(mode, &av.val.ty);
            }
            let through = self.unify_arg(&pt, &mut av.val, av.span);
            if let Some(x) = slots[i] {
                self.rec_adjust(x.id, usize::from(through));
            }
            if is_ref_param || arg_is_ref {
                // A reference argument stays valid until the call: hold it in a variable.
                arg_places.push(av.val.refs.clone());
                held_vars.extend(self.hold_operand(&av.val, later, av.span));
            } else {
                // A by-value parameter that holds references gets the places of the
                // argument: the callee can change what they point into.
                let declared = sig.params.get(i).map_or(Ty::Error, |p| p.ty.clone());
                if self.byval_refs(&declared) {
                    arg_places.push(av.val.refs.clone());
                } else {
                    arg_places.push(Vec::new());
                }
                // A by-value argument that holds references, for example a closure,
                // points into them until the call. An argument that moves before
                // the call is on its way to the callee while the later arguments run.
                // The callee runs a closure at a parameter of a function type, or
                // through a carrier (`Lower::carriers`): the run uses the closure,
                // and `give_fn` moves it at the call.
                let runs = callback(i) || !self.carriers(sig, i).is_empty();
                let consumed = (!runs || av.val.summary.is_none()) && self.moves_value(&av.val.ty);
                if consumed {
                    if later {
                        taken.extend(self.hold_moved(&av.val, "argument", av.span));
                    }
                } else if !av.val.refs.is_empty() {
                    held_vars.extend(self.hold_operand(&av.val, later, av.span));
                }
                if !av.val.refs.is_empty() && !self.byval_refs(&declared) {
                    value_refs.push((i, av.val.refs.clone()));
                }
                if !callback(i) {
                    // The callee keeps the value, for example in a container.
                    let v = av.val.clone();
                    self.escape_all(&v);
                    kept_vals.push(v);
                }
                if !runs || av.val.summary.is_none() {
                    let v = av.val.clone();
                    self.keep_modes(&v, &pt, av.span);
                    // A `!Move` value built here is built in place for a parameter of
                    // its own type. A type parameter lets the callee move it, as
                    // `Vec.push` does when its buffer grows.
                    let declared = sig.params.get(i).map_or(Ty::Error, |p| p.ty.clone());
                    if v.var.is_none()
                        && self.is_immovable(&v.ty)
                        && !self.is_immovable(&declared)
                        && !self.builds_in_place(f)
                    {
                        self.move_temp(&v.ty, av.span);
                    }
                    self.consume(&v, av.span);
                } else if !callback(i) {
                    // A closure with a carrier moves into the callee after the run.
                    let v = av.val.clone();
                    self.keep_modes(&v, &pt, av.span);
                    after.push((v, av.span));
                }
            }
            vals.push(av);
        }
        ItemArgs {
            vals,
            arg_places,
            value_refs,
            held_vars,
            taken,
            kept_vals,
            recv_deps,
            after,
        }
    }

    /// Emits the node of a call: what it mutates, reads and holds. It takes the
    /// variables that hold the arguments until the call.
    fn item_call_node(&mut self, call: &ItemCall<'_>, a: &mut ItemArgs) -> ItemNode {
        let (sig, name, ptys, first, span) =
            (&call.sig, call.name, &call.ptys, call.first, call.span);
        let (targs, root_of, callback) = (
            &call.targs,
            |i: usize| call.root_of(i),
            |i: usize| call.callback(i),
        );
        let held_vars = std::mem::take(&mut a.held_vars);
        let taken = std::mem::take(&mut a.taken);
        let (vals, arg_places, value_refs) = (&a.vals, &a.arg_places, &a.value_refs);
        let roots: Vec<u32> = (0..arg_places.len()).map(root_of).collect();
        // The call node.
        let split = self.fresh_split();
        let mut muts: Vec<(PlaceId, u32)> = Vec::new();
        for m in &sig.effects.muts {
            let idx = match &m.root {
                SigRoot::Param(i) => root_of(*i),
                SigRoot::Group(a) => roots::group(*a),
            };
            if let SigRoot::Param(i) = m.root {
                let by_ref = matches!(self.inf.shallow(&ptys[i]), Ty::Ref(_));
                let receiver = i == 0 && first == 1;
                let holds = sig.params.get(i).is_some_and(|p| self.byval_refs(&p.ty));
                if !by_ref && !receiver && !holds {
                    continue;
                }
            }
            for p in self.subst_place(m, arg_places, split) {
                muts.push((p, idx));
            }
        }
        let detail = {
            let mut parts = Vec::new();
            if !muts.is_empty() {
                let ps: Vec<&str> = muts
                    .iter()
                    .map(|(p, _)| self.facts.place(*p).display.as_str())
                    .collect();
                parts.push(format!("mut({})", ps.join(", ")));
            }
            parts.extend(sig.effects.named.iter().map(|n| effects::in_signature(n)));
            parts.join(", ")
        };
        let generic_held = self.hold_generic(sig, targs, vals, span);
        let n = self.emit(span, name, detail);
        self.release_generic(&generic_held, span);
        let performs_from = self.facts.performs_at.len();
        let escapes_from = self.facts.escapes_at.len();
        for v in held_vars {
            self.facts.uses.push((v, n));
        }
        self.take_held(&taken, n);
        self.callee_drops(name, sig, targs, vals, span);
        for (p, idx) in &muts {
            self.mutate(n, *p);
            self.facts.call_mut.push((n, *p, *idx));
        }
        for (i, ps) in arg_places.iter().enumerate() {
            for &p in ps {
                self.facts.reads_at.push((n, p));
                self.sum().reads.insert(p);
                self.facts.call_arg.push((n, p, root_of(i)));
            }
        }
        for (i, ps) in value_refs {
            // A function value inside the argument runs as a stored value.
            let carried = matches!(self.inf.shallow(&vals[*i].val.ty), Ty::Fn(_))
                && !self.carriers(sig, *i).is_empty();
            let root = if callback(*i) || carried {
                roots::fn_arg(*i)
            } else if self.has_fn(&vals[*i].val.ty) {
                roots::STORED
            } else {
                root_of(*i)
            };
            for &p in ps {
                self.facts.call_arg.push((n, p, root));
            }
        }
        ItemNode {
            n,
            split,
            muts,
            roots,
            performs_from,
            escapes_from,
        }
    }

    /// Gives the facts that the spec checks for the arguments of a call: the
    /// places of a reference argument and the places that its parameter states
    /// with `in` (`arg_at`, `param_in`, W0203), and the mode of the argument of
    /// a `@ uniq` parameter (`uniq_param`, `arg_aliased`, W0406).
    fn check_arg_places(&mut self, call: &ItemCall<'_>, a: &ItemArgs, node: &ItemNode) {
        let (sig, name, split, n) = (call.sig, call.name, node.split, node.n);
        let (vals, arg_places) = (&a.vals, &a.arg_places);
        // Arguments must point where the parameters say. A by-value argument is
        // the base of the places inside it.
        let bases: Vec<Vec<PlaceId>> = arg_places
            .iter()
            .zip(vals)
            .map(|(ps, av)| match (&av.val.place, ps.is_empty()) {
                (Some(lv), true) => lv.places.clone(),
                _ => ps.clone(),
            })
            .collect();
        for (i, p) in sig.params.iter().enumerate() {
            let index = u32::try_from(i).unwrap_or(u32::MAX);
            let mut needs = None;
            if let Some(pl) = &p.place {
                let allowed = self.subst_place(pl, &bases, split);
                let named: Vec<PlaceId> = arg_places[i]
                    .iter()
                    .copied()
                    .filter(|&r| !self.is_dep(r))
                    .collect();
                if !named.is_empty() {
                    self.facts
                        .param_in
                        .extend(allowed.iter().map(|&d| (n, index, d)));
                    self.facts
                        .arg_at
                        .extend(named.iter().map(|&r| (n, index, r)));
                    needs = Some(self.place_text(&allowed));
                }
            }
            let uniq = p.uniq && p.ty.is_ref();
            if uniq {
                self.facts.uniq_param.push((n, index));
                if !vals[i].val.uniq {
                    self.facts.arg_aliased.push((n, index));
                } else if let Some(l) = vals[i].val.local {
                    // A closure around the call that captures the local needs
                    // it to be `@ uniq` where the closure runs.
                    let need = super::UniqNeed {
                        callee: name.to_string(),
                        param: p.name.clone(),
                        local: self.locals[l].name.clone(),
                    };
                    self.note_cap_uniq(l, &need);
                }
            }
            if needs.is_some() || uniq {
                self.facts.arg_sites.push(weft_facts::ArgSite {
                    node: n,
                    index,
                    span: vals[i].span,
                    callee: name.to_string(),
                    param: p.name.clone(),
                    needs: needs.unwrap_or_default(),
                    via: None,
                });
            }
        }
    }

    /// The effects of a call: the operations that it performs, a failure that
    /// it raises, the tasks of the callee and the operations that the callee
    /// gives function values to. Returns true if the call can abort.
    fn item_call_effects(&mut self, call: &ItemCall<'_>, a: &ItemArgs, node: &ItemNode) -> bool {
        let (f, sig, span, n) = (call.f, &call.sig, call.span, node.n);
        let callback = |i: usize| call.callback(i);
        let (vals, arg_places, roots) = (&a.vals, &a.arg_places, &node.roots);
        // Effects. An operation of a local handler gets the reference arguments.
        let mut abort = false;
        let ref_args: Vec<(PlaceId, u32)> = arg_places
            .iter()
            .zip(roots)
            .flat_map(|(ps, &r)| ps.iter().map(move |&p| (p, r)))
            .collect();
        // `perform_at` marks a `multi` operation, and `abortive` below marks
        // the values of the function.
        for e in &sig.effects.named {
            self.perform_at(n, e, &ref_args);
            abort = true;
        }
        if sig.effects.raises {
            self.raise_here();
        }
        if sig.effects.pins {
            self.pin_calls.push(n);
        }
        self.check_callee_tasks(f, span);
        // A task of the callee can run a function value that an argument holds.
        // The value can be in a field or a container, or at a parameter of a type
        // parameter. Foreign code and `http.serve` can run it too.
        for (i, av) in vals.iter().enumerate() {
            if matches!(self.inf.shallow(&av.val.ty), Ty::Fn(_)) && callback(i) {
                continue;
            }
            if sig.effects.tasks.contains(&i) || self.item_runs_tasks(f) {
                let held = self.arg_held(&av.val, &arg_places[i]);
                self.check_task_value(&super::FnInfo::default(), None, &held, av.span);
            }
            for (_, e) in sig.effects.op_fns.iter().filter(|(p, _)| *p == i) {
                self.give_held_to_op(&av.val, &arg_places[i], e, av.span);
            }
        }
        self.callee_op_effects(&sig.effects.op_effects, span);
        abort
    }

    /// The function values that the callee gets: it can call them with the
    /// places that it lends to them, run them as tasks or more than once, and
    /// give them to operations. Returns the information and the effect row of
    /// each function argument, by position.
    fn item_fn_args(
        &mut self,
        call: &ItemCall<'_>,
        a: &ItemArgs,
        node: &ItemNode,
    ) -> Vec<Option<super::fnval::RowFn>> {
        let (f, sig, ptys, span) = (call.f, &call.sig, &call.ptys, call.span);
        let callback = |i: usize| call.callback(i);
        let (vals, arg_places) = (&a.vals, &a.arg_places);
        let (n, split, roots) = (node.n, node.split, &node.roots);
        // How the callee runs the function arguments as tasks, also the
        // arguments that hold function values (`arg_tasks`).
        let fn_pos: Vec<usize> = (0..vals.len())
            .filter(|&i| callback(i) || self.has_fn(&self.inf.shallow(&vals[i].val.ty)))
            .collect();
        let runs = self.callee_task_runs(f, &fn_pos);
        let mut arg_runs = Vec::new();
        // The `once` closures that the call gets at two callback parameters
        // (issue #136): the second one moves after the call node.
        let mut given_vars = BTreeSet::new();
        let mut again_given = Vec::new();
        // The callee can call a function argument with the places that it lends to it.
        let mut fns = Vec::new();
        for (i, av) in vals.iter().enumerate() {
            let Ty::Fn(fty) = self.inf.shallow(&av.val.ty) else {
                fns.push(None);
                continue;
            };
            let info = self.fn_info(&av.val);
            let row = fty.effects.clone();
            fns.push(Some((info.clone(), row.clone())));
            // The parameters through which the callee can call the value: the
            // parameter itself, or the carriers of a parameter of a type
            // parameter (`Lower::carriers`, issue #134).
            let via: Vec<usize> = if callback(i) {
                vec![i]
            } else {
                self.carriers(sig, i)
            };
            if via.is_empty() {
                continue;
            }
            let root = roots::fn_arg(i);
            // What the function argument performs: a closure, a function
            // item, or a function value whose type states a row, such as a
            // function parameter.
            let performed: Option<Vec<String>> = match (info.summary, info.item) {
                (Some(s), _) => Some(self.closures[s].escapes.iter().cloned().collect()),
                (None, Some(item)) => Some(self.sigs[item].effects.named.iter().cloned().collect()),
                (None, None) => row.clone(),
            };
            if let Some(performed) = performed {
                self.check_fn_arg_effects(&ptys[i], performed, n, i, av.span);
            }
            // The callee can give the argument to an operation.
            let to: Vec<(Option<CapId>, String)> = sig
                .effects
                .op_fns
                .iter()
                .filter(|(p, _)| via.contains(p))
                .map(|(_, e)| (None, e.clone()))
                .collect();
            self.give_to_ops(&av.val, &to, false, av.span);
            // A task of the callee can call the argument. Foreign code and
            // `http.serve` can call it on another thread.
            if via.iter().any(|j| sig.effects.tasks.contains(j)) || self.item_runs_tasks(f) {
                let held = self.val_caps(&av.val);
                self.check_task_value(&info, row.as_deref(), &held, av.span);
            }
            let mut given = Vec::new();
            for &j in &via {
                given.extend(self.lent_to(&Callee::Item(f), j, arg_places, roots));
            }
            if let Some(l) = av.val.local {
                self.note_cap_run(l, &given);
            }
            let from = self.place_marks();
            self.apply_value(n, &info, row.as_deref(), root, &given);
            // The callee can run the value as a task: what the run here writes
            // and reads (`arg_tasks`).
            if via
                .iter()
                .chain([&i])
                .any(|j| runs.contains_key(j) || runs.values().any(|r| r.with.contains(j)))
            {
                let s = self.value_summary(&info, row.as_deref());
                let (writes, reads) = self.arg_places(n, s, from);
                arg_runs.push(super::tasks::ArgRun {
                    pos: i,
                    info: info.clone(),
                    row: row.clone(),
                    writes,
                    reads,
                    span: av.span,
                    held: BTreeSet::new(),
                });
            }
            self.start_ret_spawns(n, &info);
            // The callee can run the value more than once, or the value runs a
            // value that it holds more than once.
            let repeats = if callback(i) {
                self.callee_repeats(&Callee::Item(f), i)
            } else {
                self.carried_repeats(f, sig, i, &via)
            } || self.runs_held_again(&info);
            let again = if repeats {
                self.note_repeat(n, &info, true);
                self.repeat_unknown(n, &info, &given, root);
                Some(self.run_again(n, &av.val))
            } else {
                None
            };
            let once = self.item_runs_once(f);
            if callback(i) {
                // Plan stage R0z AGGT: the callee runs the argument as plain code
                // at most one time, keeps no part of it, and gets back no
                // reference or function value from it. A stored value that the
                // closure runs is then a part of that one run (`apply_stored`).
                let task = sig.effects.tasks.contains(&i)
                    || self.item_runs_tasks(f)
                    || runs.contains_key(&i)
                    || runs.values().any(|r| r.with.contains(&i));
                let kept = sig.effects.stores.contains(&i)
                    || sig.effects.fn_stores.contains(&i)
                    || sig.effects.ret.is_some()
                    || sig.effects.op_fns.iter().any(|(p, _)| *p == i);
                let plain_ret = !self.holds_refs(&fty.ret) && !self.has_fn(&fty.ret);
                if !repeats && !task && !kept && plain_ret && self.prog.fns[f].decl.body.is_some() {
                    self.plain_runs.insert((n, root));
                }
                if self.once_again(&av.val, &mut given_vars) {
                    again_given.push((av.val.clone(), av.span));
                } else {
                    self.give_fn(n, &av.val, again, once);
                }
            }
        }
        self.item_arg_rets(call, a, node, &fns);
        for &j in &sig.effects.passthrough {
            if let Some((0, fp)) = vals.get(j).and_then(|v| v.val.fn_param) {
                self.sum().passthrough.insert(fp);
                self.param_nodes.push((n, fp));
            }
        }
        // A task of the callee can run a function argument, also one that an
        // argument holds: the checks of a spawn apply here (ADR 0006).
        for (i, av) in vals.iter().enumerate() {
            let wanted = runs.contains_key(&i) || runs.values().any(|r| r.with.contains(&i));
            let ty = self.inf.shallow(&av.val.ty);
            if wanted && !matches!(ty, Ty::Fn(_)) && self.has_fn(&ty) {
                let held = self.arg_held(&av.val, &arg_places[i]);
                let refs = self.made_refs(&av.val, &arg_places[i], &held);
                arg_runs.push(self.held_run(i, &held, &refs, av.span));
            }
        }
        let access = if self.item_runs_tasks(f) {
            Self::any_access(&runs, arg_places)
        } else {
            self.run_access(&runs, arg_places, split)
        };
        self.arg_tasks(&runs, &arg_runs, &access, span);
        for (v, sp) in a.after.iter().chain(&again_given) {
            self.consume(v, *sp);
        }
        fns
    }

    /// Returns true if `v` is a `once` closure that the call already gets at
    /// another callback parameter (issue #136). `given` has the variables of
    /// the `once` closures that the call gets.
    fn once_again(&self, v: &Val, given: &mut BTreeSet<VarId>) -> bool {
        let once = self
            .fn_info(v)
            .summary
            .is_some_and(|s| self.closure_once_now(s));
        match v.var {
            Some(x) if once => !given.insert(x),
            _ => false,
        }
    }

    /// The callee can run what a call of a function argument returns (issue
    /// #136): the body runs it (`EffectSig::ret_runs`), or a callee with no
    /// body can, or a generic body gives it to a function value as a value of
    /// a type parameter (`Lower::generic_rets`). The call runs it at its node.
    fn item_arg_rets(
        &mut self,
        call: &ItemCall<'_>,
        a: &ItemArgs,
        node: &ItemNode,
        fns: &[Option<super::fnval::RowFn>],
    ) {
        let (f, sig, ptys) = (call.f, &call.sig, &call.ptys);
        let (n, roots) = (node.n, &node.roots);
        let opaque = self.prog.fns[f].decl.body.is_none();
        let generic: Vec<usize> = self
            .generic_rets(sig, ptys)
            .into_iter()
            .filter(|(_, run, _)| *run)
            .map(|(j, ..)| j)
            .collect();
        for j in 0..a.vals.len() {
            let ret_fn = match ptys.get(j).map(|t| self.inf.shallow(t)) {
                Some(Ty::Fn(ft)) => self.has_fn(&ft.ret),
                _ => false,
            };
            let runs = sig.effects.ret_runs.contains(&j)
                || (opaque && call.callback(j) && ret_fn)
                || generic.contains(&j);
            if !runs {
                continue;
            }
            let given = Self::any_arg(&a.arg_places, roots);
            match self.arg_ret(fns, ptys, &a.arg_places, j) {
                Some(s) => self.apply_summary(n, s, roots::fn_arg(j), &given),
                None => self.call_unknown(n, &given, (BTreeSet::new(), roots::STORED)),
            }
        }
    }

    /// The function parameters of a generic callee (signature `sig`, parameter
    /// types `ptys` of the call) whose result the body sees as a value of a
    /// type parameter, as in `f: fn() -> T`, while the call gives a type that
    /// holds a function value (issue #136). The body cannot call that value
    /// itself. Each has the parameter, true if the body can give the value to
    /// a function value whose type names the type parameter (a carrier, as in
    /// `Lower::carriers`), and true if the result of the callee names it.
    pub(super) fn generic_rets(&self, sig: &FnSig, ptys: &[Ty]) -> Vec<(usize, bool, bool)> {
        let mut out = Vec::new();
        for (j, p) in sig.params.iter().enumerate() {
            let Ty::Fn(ft) = &p.ty else {
                continue;
            };
            if matches!(ft.ret, Ty::Fn(_)) {
                continue;
            }
            let gs: Vec<u32> = (0..sig.generics.len())
                .filter_map(|g| u32::try_from(g).ok())
                .filter(|&g| super::flow::mentions(&ft.ret, g))
                .collect();
            if gs.is_empty() {
                continue;
            }
            let held = match ptys.get(j).map(|t| self.inf.shallow(t)) {
                Some(Ty::Fn(it)) => self.has_fn(&it.ret),
                _ => false,
            };
            if !held {
                continue;
            }
            let names = |t: &Ty| gs.iter().any(|&g| super::flow::mentions(t, g));
            let run = ft.params.iter().any(&names)
                || sig
                    .params
                    .iter()
                    .enumerate()
                    .any(|(k, q)| k != j && self.has_fn(&q.ty) && names(&q.ty));
            out.push((j, run, names(&sig.ret)));
        }
        out
    }

    /// The carriers of parameter `i` of a callee with signature `sig`: the
    /// other parameters through which the callee can call a function value
    /// that it gets at `i` (issue #134).
    ///
    /// A parameter of a function type gets a callback, and has no carrier. A
    /// parameter whose type names a type parameter `T` gets a value that the
    /// generic body cannot call itself. But the body can give the value to a
    /// function value whose type names `T`, for example `f: fn(T)` in
    /// `fn run<T>(f: fn(T), a: T) { f(a) }`. A call with `T = fn()` then
    /// runs the argument at `a`. So each other parameter whose type holds a
    /// function value and names a type parameter of the type of `i` is a
    /// carrier of `i`.
    pub(super) fn carriers(&self, sig: &FnSig, i: usize) -> Vec<usize> {
        let Some(p) = sig.params.get(i) else {
            return Vec::new();
        };
        if matches!(p.ty, Ty::Fn(_)) || !super::flow::mentions_param(&p.ty) {
            return Vec::new();
        }
        let names = |t: &Ty| {
            (0..sig.generics.len())
                .filter_map(|g| u32::try_from(g).ok())
                .any(|g| super::flow::mentions(&p.ty, g) && super::flow::mentions(t, g))
        };
        sig.params
            .iter()
            .enumerate()
            .filter(|&(j, q)| j != i && self.has_fn(&q.ty) && names(&q.ty))
            .map(|(j, _)| j)
            .collect()
    }

    /// Returns true if callee `f` (signature `sig`) can run a value that it
    /// gets at parameter `i` more than once through the carriers `via`
    /// (`Lower::carriers`).
    ///
    /// The generic body does not know that a value of a type parameter is a
    /// copy type, so it can give one value to a carrier only once on a path.
    /// A carrier that runs more than once then runs each value once. Only a
    /// carrier that can get the value in another way, such as behind a
    /// reference (`fn(&T)`) or inside a struct, can run one value more than
    /// once. A callee with no body can do anything.
    fn carried_repeats(&self, f: FnId, sig: &FnSig, i: usize, via: &[usize]) -> bool {
        let def = &self.prog.fns[f];
        if def.decl.body.is_none() {
            return !via.is_empty();
        }
        let Some(p) = sig.params.get(i) else {
            return false;
        };
        let by_value = |t: &Ty| match t {
            Ty::Fn(ft) => ft.params.iter().all(|x| {
                matches!(x, Ty::Param(_))
                    || !(0..sig.generics.len())
                        .filter_map(|g| u32::try_from(g).ok())
                        .any(|g| super::flow::mentions(&p.ty, g) && super::flow::mentions(x, g))
            }),
            _ => false,
        };
        via.iter().any(|&j| {
            self.callee_repeats(&Callee::Item(f), j)
                && !sig.params.get(j).is_some_and(|q| by_value(&q.ty))
        })
    }

    /// What the callee can keep: a function argument that it stores, and a
    /// stored value that an argument holds and that it can run. A foreign
    /// function can do both. Then the abort and the `multi` resume of the call.
    fn item_call_keeps(&mut self, call: &ItemCall<'_>, a: &ItemArgs, node: &ItemNode, abort: bool) {
        let (f, sig) = (call.f, &call.sig);
        let (vals, arg_places) = (&a.vals, &a.arg_places);
        let (n, roots) = (node.n, &node.roots);
        // The callee can store a function argument, and it can run a stored one
        // that an argument holds. A foreign function can do both.
        let def = &self.prog.fns[f];
        let foreign = def.decl.body.is_none() && !def.is_std;
        let mut holds_fn = false;
        let into: Vec<PlaceId> = arg_places.iter().flatten().copied().collect();
        for (i, av) in vals.iter().enumerate() {
            let ty = self.inf.shallow(&av.val.ty);
            if matches!(ty, Ty::Fn(_)) {
                if foreign || sig.effects.stores.contains(&i) {
                    self.escape(&av.val);
                }
                // A callee with a body can store it only in what its reference
                // arguments point into. A foreign callee can store it anywhere.
                if foreign {
                    self.keep(&av.val, super::caps::KeptTo::Stored);
                } else if sig.effects.stores.contains(&i) && !into.is_empty() {
                    self.store_into(&av.val, &into);
                    self.note_fn_store(&into);
                }
            } else if self.has_fn(&ty) {
                holds_fn = true;
            }
        }
        if holds_fn {
            if let Some(given) = self.reach_of(f, arg_places, roots) {
                // A foreign callee can run a stored value any number of times.
                let again = foreign || self.sigs[f].effects.reach_repeats;
                self.reach(n, &given, again, (BTreeSet::new(), roots::STORED));
            }
        }
        // The callee can run a function value that a clause gives it (issue
        // #142). A local handler gives the values that its clauses resume
        // with: the handler resolves the call after its clauses. A value
        // that a handler of a caller gives can perform through each local
        // handler here.
        let (local, from_outer) = self.resumes_fns_to(f);
        for cap in local {
            self.resume_runs_pending.push(super::ResumeRun {
                node: n,
                cap,
                handlers: self.handlers.clone(),
            });
        }
        if from_outer {
            self.perform_all_local(n, &[]);
        }
        // A function value inside an argument at a parameter of a type
        // parameter, such as `Some(f)` for `a: T`, can go to a carrier of the
        // parameter (`Lower::carriers`). The carrier runs it as a stored value.
        let mut via = BTreeSet::new();
        for (i, av) in vals.iter().enumerate() {
            let ty = self.inf.shallow(&av.val.ty);
            if !matches!(ty, Ty::Fn(_)) && self.has_fn(&ty) {
                via.extend(self.carriers(sig, i));
            }
        }
        if !via.is_empty() {
            let mut given = Vec::new();
            let mut again = false;
            for &j in &via {
                given.extend(self.lent_to(&Callee::Item(f), j, arg_places, roots));
            }
            for (i, av) in vals.iter().enumerate() {
                let ty = self.inf.shallow(&av.val.ty);
                if !matches!(ty, Ty::Fn(_)) && self.has_fn(&ty) {
                    let carriers = self.carriers(sig, i);
                    again |= self.carried_repeats(f, sig, i, &carriers);
                }
            }
            self.reach(n, &given, again, (BTreeSet::new(), roots::STORED));
        }
        if abort {
            self.abortive(n);
        }
        // The callee calls a function value that this body does not see, and it can resume more than once.
        if sig.effects.multi {
            self.multi_node(n);
            self.unknown_multi = true;
        }
    }

    /// Returns, for callee `f`, the handlers that can give it a function
    /// value: it performs an effect whose operation returns a type that can
    /// hold a function value. The first part has the capabilities of the
    /// local handlers that take such an effect. The second part is true if a
    /// handler of a caller takes one: the body does not know the value
    /// (issue #142).
    fn resumes_fns_to(&self, f: FnId) -> (Vec<CapId>, bool) {
        let mut out = (Vec::new(), false);
        for e in &self.sigs[f].effects.named {
            let gives = super::effects::by_identity(self.prog, e).is_some_and(|id| {
                self.prog.effects[id]
                    .ops
                    .iter()
                    .any(|o| self.has_fn(&o.ret))
            });
            if !gives {
                continue;
            }
            // A call inside a closure or a clause of the handled body is
            // resolved now: its summary closes before the clauses of the
            // handler are lowered.
            match self.handlers.iter().rev().find(|h| &h.effect == e) {
                Some(h) if h.sums == self.sums.len() => out.0.push(h.cap),
                _ => out.1 = true,
            }
        }
        out
    }

    /// Resolves the calls of the handled body of the handler behind `cap`
    /// whose callee can run a value that a clause resumes with (issue #142).
    /// The clauses are lowered now: the effects of each value that they
    /// resume with go to the handlers around the call.
    pub(super) fn resolve_resume_runs(&mut self, cap: CapId) {
        let runs: Vec<super::ResumeRun> = self
            .resume_runs_pending
            .iter()
            .filter(|r| r.cap == cap)
            .cloned()
            .collect();
        self.resume_runs_pending.retain(|r| r.cap != cap);
        let fns = self.resumed_fns.get(&cap).cloned().unwrap_or_default();
        if runs.is_empty() || fns.is_empty() {
            return;
        }
        let mut u = super::Summary::default();
        for (info, row) in &fns {
            self.add_fn(&mut u, info, row.as_deref());
        }
        let mut named: BTreeSet<String> = u.escapes.iter().chain(&u.row).cloned().collect();
        for &f in &u.items {
            named.extend(self.sigs[f].effects.named.iter().cloned());
        }
        let caps: Vec<CapId> = u.performs.iter().copied().collect();
        for r in runs {
            let outer = std::mem::replace(&mut self.handlers, r.handlers);
            for e in &named {
                self.perform_effect(r.node, e);
            }
            for &c in &caps {
                self.facts.performs_at.push((r.node, c));
                self.sum().performs.insert(c);
            }
            if u.unknown {
                self.perform_all_local(r.node, &[]);
            }
            // A closure that a clause resumes with changes and reads its
            // captured places where it runs.
            for (info, _) in &fns {
                if let Some(s) = info.summary {
                    self.capture_access(r.node, s);
                }
            }
            self.handlers = outer;
        }
    }

    /// Node `n` runs closure `s` that a clause resumes with: it changes and
    /// reads the places of the body that the closure captures (issue #142).
    fn capture_access(&mut self, n: NodeId, s: usize) {
        let sum = self.closures[s].clone();
        for &m in &sum.muts {
            if matches!(self.rooted(&sum, m), super::fnval::Rooted::Outer) {
                self.mutate(n, m);
            }
        }
        for &r in &sum.reads {
            if matches!(self.rooted(&sum, r), super::fnval::Rooted::Outer) {
                self.facts.reads_at.push((n, r));
                self.sum().reads.insert(r);
            }
        }
    }

    /// Node `n` runs a function value that the body does not know, and whose
    /// effects it does not know: each local handler around the node can take
    /// an operation of it (issue #142). `args` are the places that the node
    /// gives to the value.
    pub(super) fn perform_all_local(&mut self, n: NodeId, args: &[(PlaceId, u32)]) {
        let effects: Vec<String> = self.handlers.iter().map(|h| h.effect.clone()).collect();
        for e in effects {
            self.perform_at(n, &e, args);
        }
    }

    /// Returns the result of a call: its type, the places that it points into,
    /// the function values in it and what they do.
    fn item_call_result(
        &mut self,
        call: &ItemCall<'_>,
        a: ItemArgs,
        node: &ItemNode,
        fns: &[Option<super::fnval::RowFn>],
    ) -> Val {
        let (f, sig, ptys, inst, span) = (call.f, &call.sig, &call.ptys, call.inst, call.span);
        let targs = &call.targs;
        let (n, muts) = (node.n, &node.muts);
        let (performs_from, escapes_from) = (node.performs_from, node.escapes_from);
        // The result.
        let ret = match inst {
            Some(t) => t.ret.clone(),
            None => super::subst(&sig.ret, targs),
        };
        // A value that the callee keeps can be in a reference argument or in the result.
        // A foreign callee can keep it anywhere.
        let mut out = Val {
            ty: ret.clone(),
            ..Val::default()
        };
        self.result_held(call, &a, node, &ret, &mut out);
        let ItemArgs {
            vals,
            arg_places,
            recv_deps,
            ..
        } = a;
        // A returned function value does what the callee states about it.
        if let (Some(rf), Ty::Fn(fty)) = (&sig.effects.ret, self.inf.shallow(&ret)) {
            let s = self.ret_summary(rf, &fty, &arg_places, (fns, ptys));
            out.summary = Some(s);
            out.ty = Ty::Fn(Arc::new(FnTy {
                summary: Some(s),
                item: None,
                ..(*fty).clone()
            }));
        }
        let generic = self.generic_result(call, &arg_places, fns, &ret, &mut out);
        self.result_places(call, &arg_places, recv_deps, node, &ret, &mut out);
        // A function value inside the result, in a tuple, a payload or a
        // field, does what the callee states about it. The body does not
        // follow it: a later call of a value that the body does not know can
        // run it (issue #140).
        if !matches!(self.inf.shallow(&ret), Ty::Fn(_)) {
            let rf = sig.effects.ret.clone();
            for fty in self.fn_slots(&ret) {
                if let Some(rf) = &rf {
                    let s = self.ret_summary(rf, &fty, &arg_places, (fns, ptys));
                    self.escape_made(s, &fty, &out.refs);
                }
                if let Some(sum) = &generic {
                    let s = self.closures.len();
                    let mut sum = sum.clone();
                    sum.rets.insert(s);
                    self.closures.push(sum);
                    self.escape_made(s, &fty, &out.refs);
                }
            }
        }
        let no_body = self.prog.fns[f].decl.body.is_none();
        let flows = Flows {
            sig,
            vals: &vals,
            arg_places: &arg_places,
            ptys,
            muts,
            no_body,
        };
        self.call_flows(&flows, &ret, &mut out, span);
        self.group_stores_of(f, sig, &vals, &arg_places, ptys, span);
        self.fn_stores_of(sig, &arg_places, span);
        // The callee can return what a handler of a caller resumes with, unless
        // its signature states the places of the result.
        let unstated = super::flow::count_refs(&sig.ret) > sig.ret_places.len()
            || super::flow::mentions_param(&sig.ret);
        if unstated
            && self.holds_refs(&ret)
            && self.facts.escapes_at[escapes_from..]
                .iter()
                .any(|(m, _)| *m == n)
        {
            let e = self.env_ref();
            out.refs.push(e);
        }
        // The callee can return what a clause of a local handler resumes with.
        if self.holds_refs(&ret) {
            let caps: Vec<CapId> = self.facts.performs_at[performs_from..]
                .iter()
                .filter(|(m, _)| *m == n)
                .map(|&(_, c)| c)
                .collect();
            for c in caps {
                let rs = self.op_result_refs(Some(c), None);
                out.refs.extend(rs);
            }
        }
        // A function value inside the result, for example in a field of a
        // struct, can be one that the callee makes. The body does not follow
        // it (`caps::MADE`, ADR 0006).
        let rt = self.inf.shallow(&ret);
        if !no_body && !matches!(rt, Ty::Fn(_)) && self.has_fn(&rt) {
            out.caps.insert(super::caps::MADE);
        }
        // A function value in the result can be one that a handler of a
        // caller gives the callee (issue #142). A call of it can perform
        // through each local handler at that call.
        if self.has_fn(&rt) && self.resumes_fns_to(f).1 {
            out.caps.insert(super::caps::OUTER_OP);
            out.caps.insert(super::caps::UNKNOWN_FN);
        }
        out
    }

    /// A generic callee can return what a call of a function argument returns
    /// as a value of a type parameter, as in `fn pick<T>(f: fn() -> T) -> T`
    /// (`Lower::generic_rets`, issue #136). A call of the result can run that
    /// value. The result also holds its capabilities.
    fn generic_result(
        &mut self,
        call: &ItemCall<'_>,
        arg_places: &[Vec<PlaceId>],
        fns: &[Option<super::fnval::RowFn>],
        ret: &Ty,
        out: &mut Val,
    ) -> Option<super::Summary> {
        let (sig, ptys) = (&call.sig, &call.ptys);
        let held: Vec<usize> = self
            .generic_rets(sig, ptys)
            .into_iter()
            .filter(|(.., in_ret)| *in_ret)
            .map(|(j, ..)| j)
            .collect();
        if held.is_empty() || !self.has_fn(ret) {
            return None;
        }
        let mut sum = super::Summary::default();
        for j in held {
            let Some(r) = self.arg_ret(fns, ptys, arg_places, j) else {
                sum.unknown = true;
                sum.may_abort = true;
                continue;
            };
            let ty = match ptys.get(j).map(|t| self.inf.shallow(t)) {
                Some(Ty::Fn(ft)) => ft.ret.clone(),
                _ => Ty::Error,
            };
            let v = Val {
                ty,
                summary: Some(r),
                ..Val::default()
            };
            out.caps.extend(self.val_caps(&v));
            let o = self.closures[r].clone();
            sum.union(&o);
        }
        // A result that holds the value inside, as in `Option<T>`: the caller
        // stores it where the body does not follow it (issue #140).
        let Ty::Fn(fty) = self.inf.shallow(ret) else {
            return Some(sum);
        };
        if let Some(s) = out.summary {
            self.closures[s].union(&sum);
        } else {
            // The result can also be another value of the type parameter:
            // a call of it can do anything that its type allows, as for a
            // result with no summary.
            sum.unknown = true;
            sum.may_abort = true;
            sum.multi |= self.may_be_multi(fty.effects.as_deref());
            sum.row.extend(fty.effects.iter().flatten().cloned());
            let r = self.closures.len();
            if sum.rets.is_empty() {
                sum.rets.insert(r);
            }
            self.closures.push(sum);
            out.summary = Some(r);
            out.ty = Ty::Fn(Arc::new(FnTy {
                summary: Some(r),
                item: None,
                ..(*fty).clone()
            }));
        }
        None
    }

    /// Adds to the result of a call the function values that it can hold: the
    /// values that the callee keeps or copies out of a reference argument, the
    /// function arguments, and the values that a clause resumes with. A value
    /// that the callee keeps can be in a reference argument or in the result. A
    /// foreign callee can keep it anywhere.
    fn result_held(
        &mut self,
        call: &ItemCall<'_>,
        a: &ItemArgs,
        node: &ItemNode,
        ret: &Ty,
        out: &mut Val,
    ) {
        let (f, sig, ptys) = (call.f, &call.sig, &call.ptys);
        let (kept_vals, vals, arg_places) = (&a.kept_vals, &a.vals, &a.arg_places);
        let (n, performs_from) = (node.n, node.performs_from);
        let def = &self.prog.fns[f];
        let foreign = def.decl.body.is_none() && !def.is_std;
        let into: Vec<PlaceId> = arg_places.iter().flatten().copied().collect();
        let ret_fn = self.has_fn(ret);
        for v in kept_vals {
            if foreign {
                self.keep(v, super::caps::KeptTo::Stored);
            } else if !into.is_empty() {
                self.store_into(v, &into);
                if self.has_fn(&v.ty) {
                    self.note_fn_store(&into);
                }
            }
            if ret_fn {
                out.caps.extend(self.val_caps(v));
            }
        }
        // The callee can copy a function value out of what a reference argument
        // points to. It can put the value behind another reference argument, or
        // in its result.
        let mut copied = std::collections::BTreeSet::new();
        for (i, ps) in arg_places.iter().enumerate() {
            if self.points_to_fn(&ptys[i]) {
                copied.extend(self.place_caps(ps));
                copied.extend(self.behind_ref_marks(ps));
            }
        }
        if foreign {
            self.keep_caps(copied.clone(), super::caps::KeptTo::Stored);
        }
        for (j, ps) in arg_places.iter().enumerate() {
            let changed = foreign || sig.effects.fn_stores.contains(&j);
            if changed && self.points_to_fn(&ptys[j]) {
                // The callee can put the value behind a reference that the
                // argument holds too.
                let mut into = ps.clone();
                if self.points_to_refs(&ptys[j]) {
                    let held = self.held_refs(ps);
                    into.extend(self.split_deps(&held).0);
                }
                self.store_caps_into(&copied, &into);
                self.note_fn_store(&into);
            }
        }
        if ret_fn {
            out.caps.extend(copied);
        }
        if ret_fn {
            // A result that is not a function value can hold a function argument,
            // for example in a tuple. The `ret` part covers a function result.
            if !matches!(self.inf.shallow(ret), Ty::Fn(_)) {
                for av in vals {
                    if matches!(self.inf.shallow(&av.val.ty), Ty::Fn(_)) {
                        out.caps.extend(self.val_caps(&av.val));
                    }
                }
            }
            // The callee can return what a clause of a local handler resumes with.
            out.caps.extend(self.resumed_at(n, performs_from));
            // A closure in the result can capture what an argument holds or points
            // to: a nonportable value, or a value that is not `many`.
            for av in vals {
                let held = self.val_caps(&av.val);
                if self.is_nonportable(&av.val.ty) || held.contains(&super::caps::NONPORTABLE) {
                    out.caps.insert(super::caps::NONPORTABLE);
                }
                if av.val.uniq || held.contains(&super::caps::NOT_MANY) {
                    out.caps.insert(super::caps::NOT_MANY);
                }
            }
        }
    }

    /// Gives the result of a call the places that the signature states
    /// (`FnSig::ret_places`), also for each part of a tuple.
    fn result_places(
        &mut self,
        call: &ItemCall<'_>,
        arg_places: &[Vec<PlaceId>],
        recv_deps: Vec<PlaceId>,
        node: &ItemNode,
        ret: &Ty,
        out: &mut Val,
    ) {
        let (sig, ptys, split) = (&call.sig, &call.ptys, node.split);
        if !sig.ret_places.is_empty() {
            let mut parts: Option<Vec<Val>> = match self.inf.deep(ret) {
                Ty::Tuple(ts) => Some(
                    ts.into_iter()
                        .map(|t| Val {
                            ty: t,
                            ..Val::default()
                        })
                        .collect(),
                ),
                _ => None,
            };
            for rp in &sig.ret_places {
                let mut places = self.subst_place(&rp.place, arg_places, split);
                if matches!(rp.place.root, SigRoot::Group(_)) {
                    // A group place stays valid only while the handles on the way do.
                    places.extend(self.group_arg_deps(arg_places, ptys));
                }
                match (rp.path.first(), parts.as_mut()) {
                    (Some(&i), Some(ps)) if i < ps.len() => {
                        ps[i].refs.extend(places.iter().copied());
                        ps[i].uniq = rp.uniq;
                    }
                    _ => {
                        out.refs.extend(places.iter().copied());
                        out.uniq = rp.uniq;
                    }
                }
                out.refs.extend(places);
            }
            out.refs.extend(recv_deps);
            out.parts = parts;
        }
    }

    /// Returns true if value `v` is not `many`. A copy of it would copy a value
    /// that can be used only once, such as a `once` closure or a `@ uniq` value,
    /// or a value that a `multi` resume cannot copy, also a temporary one.
    fn val_not_many(&self, v: &super::Val) -> bool {
        v.uniq
            || matches!(self.inf.shallow(&v.ty), Ty::Cont(..))
            || v.var.is_some_and(|x| self.facts.var(x).once)
            || self.ty_has_strict(&v.ty, crate::props::Prop::Resource)
            || v.summary.is_some_and(|s| self.closure_not_many(s))
            || self.val_caps(v).contains(&super::caps::NOT_MANY)
    }

    /// Returns true if function item `f` can put a function value behind a
    /// reference argument. A foreign function can, and so can a body with
    /// `fn_stores`.
    fn item_fn_stores(&self, f: FnId) -> bool {
        let def = &self.prog.fns[f];
        (def.decl.body.is_none() && !def.is_std) || !self.sigs[f].effects.fn_stores.is_empty()
    }

    /// Returns true if function item `f` builds its argument in place on the heap:
    /// `Box.new` and `Rc.new` of the prelude.
    fn builds_in_place(&self, f: FnId) -> bool {
        let def = &self.prog.fns[f];
        let owner = def.owner.map(|a| self.prog.adts[a].name.as_str());
        def.is_std && def.name == "new" && matches!(owner, Some("Box" | "Rc"))
    }

    /// A generic callee with signature `sig` can drop a value of each type
    /// parameter in its `drops` part. If the call gives a linear type there, the
    /// value goes away at the call (W0601). `finish` decides from the inferred
    /// type argument. The diagnostic names the argument of that type.
    fn callee_drops(
        &mut self,
        callee: &str,
        sig: &FnSig,
        targs: &[Ty],
        vals: &[ArgVal],
        span: Span,
    ) {
        for &j in &sig.effects.drops {
            let Some(t) = targs.get(j).cloned() else {
                continue;
            };
            if !self.may_be_linear(&t) {
                continue;
            }
            let (name, at) = self.generic_arg(sig, j, vals, span);
            match name {
                Some(name) => self.drop_linear(&name, &t, at),
                // An argument that the diagnostic cannot name: it names the callee.
                None => self.drop_linear_as(callee, VarKind::Dropped, &t, at),
            }
        }
    }

    /// Returns the name and the span of the argument that gives a value of type
    /// parameter `j` to a call. The diagnostic names the argument if only one
    /// parameter is of the type. The name is `None` if no argument has one.
    fn generic_arg(
        &self,
        sig: &FnSig,
        j: usize,
        vals: &[ArgVal],
        span: Span,
    ) -> (Option<String>, Span) {
        let param = u32::try_from(j).unwrap_or(u32::MAX);
        let args: Vec<usize> = (0..sig.params.len())
            .filter(|&i| super::flow::mentions(&sig.params[i].ty, param))
            .collect();
        match (args.as_slice(), args.first().and_then(|&i| vals.get(i))) {
            ([i], Some(av)) if sig.params[*i].ty == Ty::Param(param) => {
                (av.val.local.map(|l| self.locals[l].name.clone()), av.span)
            }
            (_, Some(av)) => (None, av.span),
            (_, None) => (None, span),
        }
    }

    /// A generic callee with signature `sig` can hold a value of each type
    /// parameter in its `holds` part. It holds it at a node that can abort or
    /// resume more than once. If the call gives a linear type there, a hidden
    /// variable holds a value of the type across the call node. So does a value
    /// that is not `many`, such as a `once` closure. The rules of W0602 and W0503
    /// then check the call.
    /// `finish` decides from the inferred type argument. Returns the variables;
    /// `release_generic` ends them after the call node.
    fn hold_generic(
        &mut self,
        sig: &FnSig,
        targs: &[Ty],
        vals: &[ArgVal],
        span: Span,
    ) -> Vec<VarId> {
        let mut out = Vec::new();
        if self.cur.is_none() {
            return out;
        }
        for &j in &sig.effects.holds {
            let Some(t) = targs.get(j).cloned() else {
                continue;
            };
            let param = u32::try_from(j).unwrap_or(u32::MAX);
            let once = (0..sig.params.len())
                .filter(|&i| super::flow::mentions(&sig.params[i].ty, param))
                .filter_map(|i| vals.get(i))
                .any(|av| self.val_not_many(&av.val));
            if !self.may_be_linear(&t) && !once {
                continue;
            }
            let (name, at) = self.generic_arg(sig, j, vals, span);
            let name = name.unwrap_or_else(|| "temporary".to_string());
            let mut info = self.var_info(&name, VarKind::Temp, at, &t, false);
            info.once |= once;
            let var = self.new_var(info, &t);
            out.push(var);
        }
        if !out.is_empty() {
            let n = self.emit(span, "held by the callee", String::new());
            for &v in &out {
                self.bind(v, n);
            }
        }
        out
    }

    /// Ends the variables of `hold_generic` after the call node: the callee gives
    /// the values back or consumes them.
    fn release_generic(&mut self, held: &[VarId], span: Span) {
        if held.is_empty() || self.cur.is_none() {
            return;
        }
        let n = self.emit(span, "given back by the callee", String::new());
        for &v in held {
            self.facts.uses.push((v, n));
            self.facts.moved_at.push((v, n));
        }
    }

    /// The references that a call passes on, for a callee with signature `sig`. A
    /// result that holds references, with no stated place for each of them,
    /// points where the arguments that can flow into it point. A reference
    /// argument whose pointee holds references and that the call mutates can get
    /// the references of the other arguments, as `v.push(&x)` does.
    ///
    /// A callee that can put a function value behind a reference argument
    /// (`fn_stores`, or no body) puts the closures of the other arguments there.
    /// A closure points into what it captures, so a place behind a reference
    /// parameter or in an `rc` object gets those places as for a reference. For
    /// a place that a local of this body owns, the stored closure has its own
    /// variable (`Lower::escape`).
    fn call_flows(&mut self, flows: &Flows<'_>, ret: &Ty, out: &mut Val, span: Span) {
        let Flows {
            sig,
            vals,
            arg_places,
            ptys,
            muts,
            no_body,
        } = *flows;
        // A reference of the result with no stated place can point anywhere
        // inside the reference arguments. A type parameter in the result passes
        // the values of the arguments on.
        let unstated = super::flow::count_refs(&sig.ret) > sig.ret_places.len();
        let derive = self.holds_refs(ret) && (unstated || super::flow::mentions_param(&sig.ret));
        let mut args: Vec<(Ty, Vec<PlaceId>, Option<Ty>)> = Vec::new();
        for (i, av) in vals.iter().enumerate() {
            let refs = match arg_places.get(i) {
                Some(ps) if !ps.is_empty() => ps.clone(),
                _ => av.val.refs.clone(),
            };
            let declared = sig.params.get(i).map_or(Ty::Error, |p| p.ty.clone());
            let pointee = match ptys.get(i).map(|t| self.inf.shallow(t)) {
                Some(Ty::Ref(inner)) => Some(*inner),
                _ => None,
            };
            args.push((declared, refs, pointee));
        }
        if derive {
            // One reference: a place of its own inside the arguments.
            let one = self.one_result(ret);
            for (declared, refs, pointee) in &args {
                let f = self.flow_refs(declared, refs, pointee.as_ref(), unstated, one);
                out.refs.extend(f);
            }
            out.refs.sort();
            out.refs.dedup();
        }
        // A function value in the result can capture what the arguments reach.
        // The body of the callee states the places in its parameters that it
        // captures (`ret_refs`). With no body, it can capture a place anywhere
        // inside a reference argument. It can also hold a function argument, so it
        // points where that argument points. A call of the result uses these places.
        if self.has_fn(ret) {
            let stated = sig.effects.ret_refs.clone();
            if let Some(rr) = &stated {
                let split = self.fresh_split();
                for sp in rr {
                    out.refs.extend(self.subst_place(sp, arg_places, split));
                }
            }
            for (declared, refs, pointee) in &args {
                if !declared.is_ref() && self.has_fn(declared) {
                    out.refs.extend(refs.iter().copied());
                } else if stated.is_none() {
                    let f = self.flow_refs(declared, refs, pointee.as_ref(), true, None);
                    out.refs.extend(f);
                }
            }
            out.refs.sort();
            out.refs.dedup();
        }
        // A mutated reference argument can keep a reference to any place inside the
        // other arguments, and the references in them.
        let mut flows: Option<Vec<Vec<PlaceId>>> = None;
        for (j, ps) in arg_places.iter().enumerate() {
            let holds = match ptys.get(j).map(|t| self.inf.shallow(t)) {
                Some(Ty::Ref(inner)) => self.pointee_refs(&inner),
                _ => false,
            };
            let fn_into = ptys.get(j).is_some_and(|t| self.points_to_fn(t))
                && (no_body || sig.effects.fn_stores.contains(&j));
            if !holds && !fn_into {
                continue;
            }
            let (named, _) = self.split_deps(ps);
            for &p in &named {
                let root = self.facts.place(p).root;
                if !muts.iter().any(|&(m, _)| self.facts.place(m).root == root) {
                    continue;
                }
                let owner = self.root_owner(root);
                let behind = self.param_of_root.get(&root).is_some_and(|&(d, _)| d == 0)
                    || self.held_of.contains_key(&root)
                    || self.facts.roots[root.index()].kind == weft_facts::RootKind::Group;
                if owner.is_none() && !behind {
                    continue;
                }
                let all = if let Some(f) = &flows {
                    f.clone()
                } else {
                    let f: Vec<Vec<PlaceId>> = args
                        .iter()
                        .map(|(d, r, t)| self.flow_refs(d, r, t.as_ref(), true, None))
                        .collect();
                    flows = Some(f.clone());
                    f
                };
                for (i, f) in all.iter().enumerate() {
                    if i == j {
                        continue;
                    }
                    // The callee can keep the function values that the argument
                    // holds or points to there too.
                    let fn_arg = vals.get(i).filter(|av| self.has_fn(&av.val.ty));
                    if let Some(av) = fn_arg {
                        let caps = self.val_caps(&av.val);
                        self.store_caps_into(&caps, &[p]);
                        if !caps.is_empty() {
                            self.note_fn_store(&[p]);
                        }
                    }
                    if holds {
                        match owner {
                            Some(l) => {
                                for &q in f {
                                    self.point_local(l, q);
                                }
                            }
                            // The place is behind a reference parameter: the caller keeps it.
                            None => self.note_stored_behind(p, f, span),
                        }
                    }
                    // A closure that the callee puts there points into its captures.
                    // A reference argument points into what it refers to: a
                    // function value that the callee copies out of it has its own
                    // captures (`Lower::escape`).
                    let by_value = |me: &Self, av: &ArgVal| {
                        !matches!(me.inf.shallow(&av.val.ty), Ty::Ref(_) | Ty::Slice(_))
                    };
                    let Some(av) = fn_arg.filter(|av| fn_into && by_value(self, av)) else {
                        continue;
                    };
                    let v = av.val.clone();
                    match owner {
                        // A place of a local: the stored closure has its own
                        // variable (`Lower::escape`). The local keeps the closure
                        // for a return.
                        Some(l) => self.held_fns.push((l, v)),
                        None => self.note_stored_fn(p, &v, span),
                    }
                }
            }
        }
    }

    /// The callee can put a reference that an argument gives into an `rc` object
    /// (`EffectSig::group_stores`). The object keeps it after the return, so it
    /// must not point into a local of this function (`check_stored_behind`). A
    /// foreign function that changes an `rc` type can put each argument there.
    fn group_stores_of(
        &mut self,
        f: FnId,
        sig: &FnSig,
        vals: &[ArgVal],
        arg_places: &[Vec<PlaceId>],
        ptys: &[Ty],
        span: Span,
    ) {
        let mut stores: Vec<(usize, AdtId)> = sig.effects.group_stores.iter().copied().collect();
        let def = &self.prog.fns[f];
        if def.decl.body.is_none() && !def.is_std {
            for m in &sig.effects.muts {
                if let SigRoot::Group(a) = m.root {
                    stores.extend((0..vals.len()).map(|i| (i, a)));
                }
            }
        }
        for (i, a) in stores {
            let Some(av) = vals.get(i) else {
                continue;
            };
            let refs = match arg_places.get(i) {
                Some(ps) if !ps.is_empty() => ps.clone(),
                _ => av.val.refs.clone(),
            };
            let declared = sig.params.get(i).map_or(Ty::Error, |p| p.ty.clone());
            // A function value points into what it captures.
            let closure = !declared.is_ref() && self.has_fn(&av.val.ty);
            if closure {
                let v = self.with_fn_refs(av.val.clone());
                if let Some(s) = self.fn_info(&v).summary {
                    self.late_stores.push((super::Behind::Group(a), s, span));
                }
                if !v.refs.is_empty() {
                    self.stored_behind.push(super::StoredRef {
                        behind: super::Behind::Group(a),
                        refs: v.refs,
                        span,
                        closure: true,
                    });
                }
                continue;
            }
            let pointee = match ptys.get(i).map(|t| self.inf.shallow(t)) {
                Some(Ty::Ref(inner)) => Some(*inner),
                _ => None,
            };
            let flows = self.flow_refs(&declared, &refs, pointee.as_ref(), true, None);
            if !flows.is_empty() {
                self.stored_behind.push(super::StoredRef {
                    behind: super::Behind::Group(a),
                    refs: flows,
                    span,
                    closure: false,
                });
            }
        }
    }

    /// The callee puts a closure behind reference argument `j` that points into
    /// places of the arguments (`EffectSig::fn_store_refs`). The argument points
    /// into them too, from the call on. A local that owns the place gets a
    /// hidden variable that points into them (`PartHolder`). A place behind a
    /// reference parameter or in an `rc` object keeps them for a caller.
    fn fn_stores_of(&mut self, sig: &FnSig, arg_places: &[Vec<PlaceId>], span: Span) {
        if sig.effects.fn_store_refs.is_empty() {
            return;
        }
        let split = self.fresh_split();
        for (j, sp) in &sig.effects.fn_store_refs {
            let places = self.subst_place(sp, arg_places, split);
            if places.is_empty() {
                continue;
            }
            let into = arg_places.get(*j).cloned().unwrap_or_default();
            let (named, _) = self.split_deps(&into);
            for p in named {
                match self.root_owner(self.facts.place(p).root) {
                    Some(l) => self.hold_in_part(l, p, &places, span),
                    None => self.note_stored_as(p, &places, span, true),
                }
            }
        }
    }

    /// Unifies an argument with a parameter type. A reference to a copy value
    /// passes as the value: the call reads through the reference.
    /// Returns true if the argument passes through its reference.
    fn unify_arg(&mut self, pt: &Ty, v: &mut Val, span: Span) -> bool {
        let p = self.inf.shallow(pt);
        if let (false, Ty::Ref(inner)) = (
            matches!(p, Ty::Ref(_) | Ty::Var(_)),
            self.inf.shallow(&v.ty),
        ) {
            if self.is_copy(&inner) {
                for &r in &v.refs.clone() {
                    self.read(r);
                }
                self.unify(pt, &inner, span);
                v.ty = (*inner).clone();
                v.refs = Vec::new();
                return true;
            }
        }
        self.unify(pt, &v.ty, span);
        false
    }

    /// A function argument of a parameter with a declared effect row must stay
    /// inside it (W0705). Gives the facts that the spec checks: what the
    /// argument performs (`fn_arg_effect`, the effects `performed`) and what
    /// the row allows (`param_effect`), for argument `i` of the call at node
    /// `n`.
    fn check_fn_arg_effects(
        &mut self,
        pt: &Ty,
        performed: Vec<String>,
        n: NodeId,
        i: usize,
        span: Span,
    ) {
        let Ty::Fn(f) = self.inf.shallow(pt) else {
            return;
        };
        let Some(allowed) = &f.effects else {
            return;
        };
        let index = u32::try_from(i).unwrap_or(u32::MAX);
        let allowed = effects::close(&allowed.iter().cloned().collect());
        if performed.is_empty() {
            return;
        }
        self.facts
            .param_effect
            .extend(allowed.into_iter().map(|e| (n, index, e)));
        self.facts
            .fn_arg_effect
            .extend(performed.into_iter().map(|e| (n, index, e)));
        self.facts.arg_sites.push(weft_facts::ArgSite {
            node: n,
            index,
            span,
            callee: String::new(),
            param: String::new(),
            needs: String::new(),
            via: None,
        });
    }

    /// W0705 at a receiving position of the old lowering (ADR 0014): a value
    /// `v` goes into a place whose declared type is `decl` (a field, a
    /// payload, a result, an operation argument, a resume value). The old
    /// lowering checks the top of the type: a function type with a row. It
    /// knows the values of a closure of the body (the effects that leave it),
    /// of a function item (its row) and the row of the type of the value.
    pub(super) fn check_flow_effects(&mut self, decl: &Ty, v: &Val, span: Span, what: String) {
        let Ty::Fn(f) = decl else { return };
        let Some(allowed) = &f.effects else { return };
        let Ty::Fn(fty) = self.inf.shallow(&v.ty) else {
            return;
        };
        let info = self.fn_info(v);
        let performed: Vec<String> = match (info.summary, info.item) {
            (Some(s), _) => self.closures[s].escapes.iter().cloned().collect(),
            (None, Some(item)) => self.sigs[item].effects.named.iter().cloned().collect(),
            (None, None) => fty.effects.clone().unwrap_or_default(),
        };
        let allowed = effects::close(&allowed.iter().cloned().collect());
        if performed.iter().all(|e| allowed.contains(e)) {
            return;
        }
        let n = self.facts.add_node(span, "flow", String::new());
        self.facts
            .flow_effect
            .extend(allowed.into_iter().map(|e| (n, 0, e)));
        self.facts
            .fn_flow_effect
            .extend(performed.into_iter().map(|e| (n, 0, e)));
        self.facts.flow_sites.push(weft_facts::FlowSite {
            node: n,
            index: 0,
            span,
            what,
            unknown: false,
        });
    }

    /// Calls a function value in a local: a closure, a function item, a function
    /// parameter, a join of these, or a value that the body does not know.
    fn call_value(&mut self, l: usize, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let loc = self.locals[l].clone();
        let Ty::Fn(fty) = self.inf.shallow(&loc.ty) else {
            let shown = self.show(&loc.ty);
            self.err(
                Code::W0105,
                format!("`{}` has type `{shown}` and cannot be called", loc.name),
                span,
            );
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        let callee = self.local_fn_info(l);
        // The call reads the variable of the function value (W0405).
        if let Some(c) = self.var_place(l) {
            self.read_var(c);
        }
        // A function item: the call is a call of the item, with its effects.
        if let (None, Some(f), None) = (callee.summary, callee.item, callee.param) {
            self.use_local(l);
            return self.call_fn_as(f, None, Some(&fty), args, trailing, span);
        }
        // A closure, a function parameter and a join of values have no
        // parameter names: the arguments bind by position.
        self.no_names(&format!("`{}`", loc.name), args);
        let exprs: Vec<&Expr> = args.iter().map(|a| &a.value).chain(trailing).collect();
        if exprs.len() != fty.params.len() {
            self.err(
                Code::W0103,
                format!("`{}` takes {} arguments", loc.name, fty.params.len()),
                span,
            );
        }
        let a = self.eval_value_args(&fty, &exprs);
        let ValueArgs {
            held,
            arg_places,
            arg_tys,
            fn_vals,
            value_refs,
            taken,
            ..
        } = &a;
        self.use_local(l);
        let n = self.emit(span, &loc.name, String::new());
        let performs_from = self.facts.performs_at.len();
        for &v in held {
            self.facts.uses.push((v, n));
        }
        self.take_held(taken, n);
        let roots: Vec<u32> = (0..arg_places.len()).map(roots::param).collect();
        let mut direct = Vec::new();
        for (i, ps) in arg_places.iter().enumerate() {
            for &p in ps {
                self.facts.reads_at.push((n, p));
                self.sum().reads.insert(p);
                self.facts.call_arg.push((n, p, roots[i]));
                direct.push(Given {
                    pos: Some(i),
                    place: p,
                    root: roots[i],
                });
            }
        }
        for (i, ps) in value_refs {
            // A function value inside the argument runs as a stored value.
            let root = if self.has_fn(&arg_tys[*i]) {
                roots::STORED
            } else {
                roots[*i]
            };
            for &p in ps {
                self.facts.call_arg.push((n, p, root));
                direct.push(Given {
                    pos: Some(*i),
                    place: p,
                    root,
                });
            }
        }
        // A closure that moves a capture runs once: the call takes the value. A
        // closure around this call that captures the value moves it too. So does
        // a closure that runs a captured function variable that runs once now.
        if callee.summary.is_some_and(|s| self.closure_once_now(s)) {
            self.facts.vars[loc.var.index()].once = true;
            self.move_var(loc.var, n);
        }
        // A closure around the node that captures the local runs its value
        // here: a node that runs that closure runs the value that the local has
        // there.
        self.note_cap_run(l, &direct);
        // The value runs with the arguments.
        self.apply_value(n, &callee, fty.effects.as_deref(), roots::STORED, &direct);
        // A value from an operation of a handler of a caller can perform
        // through each local handler here (issue #142).
        // A value that a local handler gives a closure or a clause of its
        // handled body is resolved here too: the summary of that closure or
        // clause closes before the clauses of the handler are lowered.
        let late = self.locals[l].caps.iter().any(|c| match c {
            super::caps::Held::Resumed(k) => self
                .handlers
                .iter()
                .any(|h| h.cap == *k && h.sums < self.sums.len()),
            _ => false,
        });
        if late || self.locals[l].caps.contains(&super::caps::OUTER_OP) {
            self.perform_all_local(n, &Given::args(&direct));
        }
        // A value that runs a function value that it holds more than once runs it
        // again right after.
        if callee.summary.is_some_and(|s| self.closures[s].repeat_runs) {
            let held = Val {
                var: Some(loc.var),
                ..Val::default()
            };
            let again = self.run_again(n, &held);
            if callee.summary.is_some_and(|s| self.closure_once_now(s)) {
                self.move_var(loc.var, again);
            }
        }
        // The value can give a function argument to an operation.
        if let Some(s) = callee.summary {
            let sum = self.closures[s].clone();
            for (i, v) in fn_vals {
                let to: Vec<(Option<CapId>, String)> = sum
                    .op_fns
                    .iter()
                    .filter(|(p, ..)| p == i)
                    .map(|(_, c, e)| (*c, e.clone()))
                    .collect();
                self.give_to_ops(v, &to, true, span);
                for &f in &sum.items {
                    let to: Vec<(Option<CapId>, String)> = self.sigs[f]
                        .effects
                        .op_fns
                        .iter()
                        .filter(|(p, _)| p == i)
                        .map(|(_, e)| (None, e.clone()))
                        .collect();
                    self.give_to_ops(v, &to, false, span);
                }
            }
        }
        self.value_fn_args(&callee, &a, &exprs, (n, span));
        self.value_call_result(&callee, &fty, a, n, performs_from)
    }

    /// Types, holds and moves each argument of a call of a function value of
    /// type `fty`, before the next one runs.
    fn eval_value_args(&mut self, fty: &FnTy, exprs: &[&Expr]) -> ValueArgs {
        let mut held = Vec::new();
        let mut arg_places: Vec<Vec<PlaceId>> = Vec::new();
        let mut arg_tys = Vec::new();
        let mut fns = Vec::new();
        let mut fn_caps = BTreeSet::new();
        let mut fn_vals: Vec<(usize, Val)> = Vec::new();
        let mut value_refs: Vec<(usize, Vec<PlaceId>)> = Vec::new();
        let mut taken = Vec::new();
        let mut holders: Vec<(usize, Val, Span)> = Vec::new();
        for (i, a) in exprs.iter().enumerate() {
            let later = i + 1 < exprs.len();
            let mut v = match (&a.kind, fty.params.get(i).map(|t| self.inf.shallow(t))) {
                (ExprKind::Closure { params, body }, Some(Ty::Fn(f))) => {
                    self.closure(a, params, body, Some(&f))
                }
                _ => self.expr(a),
            };
            if let Some(pt) = fty.params.get(i) {
                let through = self.unify_arg(pt, &mut v, a.span);
                self.rec_adjust(a.id, usize::from(through));
            }
            arg_tys.push(v.ty.clone());
            if !matches!(self.inf.shallow(&v.ty), Ty::Fn(_))
                && (self.has_fn(&v.ty) || self.points_to_fn(&v.ty))
            {
                holders.push((i, v.clone(), a.span));
            }
            if matches!(self.inf.shallow(&v.ty), Ty::Ref(_)) {
                arg_places.push(v.refs.clone());
                held.extend(self.hold_operand(&v, later, a.span));
            } else {
                arg_places.push(Vec::new());
                // An argument that moves before the call is on its way to the callee.
                if v.summary.is_none() && self.moves_value(&v.ty) {
                    if later {
                        taken.extend(self.hold_moved(&v, "argument", a.span));
                    }
                } else if !v.refs.is_empty() {
                    held.extend(self.hold_operand(&v, later, a.span));
                }
                if let Ty::Fn(f) = self.inf.shallow(&v.ty) {
                    fns.push((i, self.fn_info(&v), f.effects.clone(), v.refs.clone()));
                    fn_caps.extend(self.val_caps(&v));
                    fn_vals.push((i, v.clone()));
                } else if !v.refs.is_empty() {
                    // A by-value argument that holds references points into them.
                    value_refs.push((i, v.refs.clone()));
                }
                if self.has_fn(&v.ty) && !matches!(self.inf.shallow(&v.ty), Ty::Fn(_)) {
                    // The callee keeps the value: it can run a function value in it.
                    self.escape_all(&v);
                    self.keep(&v, super::caps::KeptTo::Given);
                }
            }
            // A closure argument is lent to the call, as in `call_fn`.
            if v.summary.is_none() {
                self.consume(&v, a.span);
            }
        }
        ValueArgs {
            held,
            arg_places,
            arg_tys,
            fns,
            fn_caps,
            fn_vals,
            value_refs,
            taken,
            holders,
        }
    }

    /// The function arguments of a call of a function value at node `n`: the
    /// value can call each one with the places that it lends to it, start a
    /// task that runs it, or run a stored function value that an argument
    /// holds.
    fn value_fn_args(
        &mut self,
        callee: &super::FnInfo,
        a: &ValueArgs,
        exprs: &[&Expr],
        (n, span): (NodeId, Span),
    ) {
        let ValueArgs {
            arg_places,
            arg_tys,
            fns,
            fn_vals,
            holders,
            ..
        } = a;
        let roots: Vec<u32> = (0..arg_places.len()).map(roots::param).collect();
        // The value can call a function argument with the places that it lends to it.
        let value = Callee::Value(callee.clone());
        let fn_pos: Vec<usize> = fns.iter().map(|f| f.0).collect();
        let runs = self.value_task_runs(callee, &fn_pos);
        let mut arg_runs = Vec::new();
        let mut given_vars = BTreeSet::new();
        let mut again_given = Vec::new();
        for (i, info, row, refs) in fns.clone() {
            // A value that the body does not know, or one that stores the argument, keeps it.
            if self.value_keeps(callee, i) {
                let kept = Val {
                    ty: arg_tys[i].clone(),
                    summary: info.summary,
                    ..Val::default()
                };
                self.keep(&kept, super::caps::KeptTo::Given);
            }
            // A task of the value can call the argument. A value that the body
            // does not know can start such a task too.
            let spawned = callee.param.is_some()
                || callee.summary.map_or_else(
                    || callee.item.is_none(),
                    |s| {
                        let sum = &self.closures[s];
                        sum.unknown
                            || !sum.params.is_empty()
                            || sum.tasks.contains(&i)
                            || sum
                                .items
                                .iter()
                                .any(|&f| self.sigs[f].effects.tasks.contains(&i))
                    },
                );
            if spawned {
                let span = exprs.get(i).map_or(span, |e| e.span);
                let held = fn_vals
                    .iter()
                    .find(|(j, _)| *j == i)
                    .map(|(_, v)| self.val_caps(v))
                    .unwrap_or_default();
                self.check_task_value(&info, row.as_deref(), &held, span);
            }
            let root = roots::fn_arg(i);
            for p in refs {
                self.facts.call_arg.push((n, p, root));
            }
            let given = self.lent_to(&value, i, arg_places, &roots);
            if let Some(l) = fn_vals
                .iter()
                .find(|(j, _)| *j == i)
                .and_then(|(_, v)| v.local)
            {
                self.note_cap_run(l, &given);
            }
            let from = self.place_marks();
            self.apply_value(n, &info, row.as_deref(), root, &given);
            if runs.contains_key(&i) || runs.values().any(|r| r.with.contains(&i)) {
                let s = self.value_summary(&info, row.as_deref());
                let (writes, reads) = self.arg_places(n, s, from);
                let span = exprs.get(i).map_or(span, |e| e.span);
                arg_runs.push(super::tasks::ArgRun {
                    pos: i,
                    info: info.clone(),
                    row: row.clone(),
                    writes,
                    reads,
                    span,
                    held: BTreeSet::new(),
                });
            }
            self.start_ret_spawns(n, &info);
            let repeats = self.callee_repeats(&value, i) || self.runs_held_again(&info);
            if repeats {
                self.note_repeat(n, &info, true);
                self.repeat_unknown(n, &info, &given, root);
            }
            if let Some((_, v)) = fn_vals.iter().find(|(j, _)| *j == i) {
                let v = v.clone();
                // A `once` closure at a second parameter moves after the
                // call node (issue #136).
                if self.once_again(&v, &mut given_vars) {
                    again_given.push((v, exprs.get(i).map_or(span, |e| e.span)));
                } else {
                    let again = repeats.then(|| self.run_again(n, &v));
                    self.give_fn(n, &v, again, false);
                }
            }
        }
        // A task of the value can run a function argument: the checks of a
        // spawn apply here (ADR 0006).
        let access = Self::any_access(&runs, arg_places);
        self.arg_tasks(&runs, &arg_runs, &access, span);
        for (v, sp) in &again_given {
            self.consume(v, *sp);
        }
        self.value_arg_rets(callee, a, n, &roots);
        // A value that the body does not know can start a task that runs a
        // function value that an argument holds.
        let unknown = callee.param.is_some()
            || callee.summary.map_or_else(
                || callee.item.is_none(),
                |s| self.closures[s].unknown || !self.closures[s].params.is_empty(),
            );
        if unknown {
            for (i, v, sp) in holders {
                let held = self.arg_held(v, &arg_places[*i]);
                self.check_task_value(&super::FnInfo::default(), None, &held, *sp);
            }
        }
        // The value can run a stored function value that an argument holds.
        if arg_tys
            .iter()
            .any(|t| !matches!(self.inf.shallow(t), Ty::Fn(_)) && self.has_fn(t))
        {
            let given = Self::any_arg(arg_places, &roots);
            // A closure passes on the nodes in its body (`apply_stored`). Another
            // value can run a stored value any number of times.
            let again = callee.summary.is_none_or(|s| {
                let sum = &self.closures[s];
                sum.unknown || !sum.params.is_empty()
            });
            self.reach(n, &given, again, (BTreeSet::new(), roots::STORED));
        }
    }

    /// A call of a function value can run what a call of a function argument
    /// returns (issue #136): a value that the body does not know can, and an
    /// item whose body does (`EffectSig::ret_runs`). The call runs it at node
    /// `n`.
    fn value_arg_rets(&mut self, callee: &super::FnInfo, a: &ValueArgs, n: NodeId, roots: &[u32]) {
        let unknown = callee.param.is_some()
            || callee.summary.map_or_else(
                || callee.item.is_none(),
                |s| self.closures[s].unknown || !self.closures[s].params.is_empty(),
            );
        let mut items: Vec<FnId> = callee.item.into_iter().collect();
        if let Some(s) = callee.summary {
            items.extend(self.closures[s].items.iter().copied());
        }
        let by_pos: Vec<Option<super::fnval::RowFn>> = (0..a.arg_places.len())
            .map(|i| {
                a.fns
                    .iter()
                    .find(|(j, ..)| *j == i)
                    .map(|(_, info, row, _)| (info.clone(), row.clone()))
            })
            .collect();
        for &(i, ..) in &a.fns {
            let ret_fn = match a.arg_tys.get(i).map(|t| self.inf.shallow(t)) {
                Some(Ty::Fn(ft)) => self.has_fn(&ft.ret),
                _ => false,
            };
            let runs = (unknown && ret_fn)
                || items.iter().any(|&f| {
                    self.sigs[f].effects.ret_runs.contains(&i)
                        || (self.prog.fns[f].decl.body.is_none() && ret_fn)
                });
            if !runs {
                continue;
            }
            let given = Self::any_arg(&a.arg_places, roots);
            match self.arg_ret(&by_pos, &a.arg_tys, &a.arg_places, i) {
                Some(s) => self.apply_summary(n, s, roots::fn_arg(i), &given),
                None => self.call_unknown(n, &given, (BTreeSet::new(), roots::STORED)),
            }
        }
    }

    /// The result of a call of a function value of type `fty` at node `n`: its
    /// type, the places that it points into, and its function values and tasks.
    fn value_call_result(
        &mut self,
        callee: &super::FnInfo,
        fty: &FnTy,
        a: ValueArgs,
        n: NodeId,
        performs_from: usize,
    ) -> Val {
        let ValueArgs {
            arg_places,
            arg_tys,
            fns,
            fn_caps,
            ..
        } = a;
        let arg_refs: Vec<PlaceId> = arg_places.iter().flatten().copied().collect();
        // The places of the result.
        let fn_refs: Vec<PlaceId> = fns.iter().flat_map(|f| f.3.iter().copied()).collect();
        let refs = self.value_call_refs(callee, fty, &arg_places, &arg_refs, &fn_refs);
        // A function value in the result does what the callee states about it.
        let by_pos: Vec<Option<super::fnval::RowFn>> = (0..arg_places.len())
            .map(|i| {
                fns.iter()
                    .find(|(j, ..)| *j == i)
                    .map(|(_, info, row, _)| (info.clone(), row.clone()))
            })
            .collect();
        let mut ty = fty.ret.clone();
        let summary = self.result_summary(callee, fty, &arg_places, &by_pos);
        if let (Some(s), Ty::Fn(rty)) = (summary, self.inf.shallow(&fty.ret)) {
            ty = Ty::Fn(Arc::new(FnTy {
                summary: Some(s),
                item: None,
                ..(*rty).clone()
            }));
        } else {
            // A function value inside the result, in a tuple, a payload or a
            // field: the body does not follow it, and a later call of a value
            // that the body does not know can run it (issue #140).
            for slot in self.ret_slots(fty) {
                let s = self.slot_summary(callee, fty, &slot, &arg_places, &by_pos);
                self.escape_made(s, &slot, &refs);
            }
        }
        // The function values and the task handle in the result.
        let (mut caps, tasks) = callee.summary.map_or_else(
            || (BTreeSet::new(), BTreeSet::new()),
            |s| {
                let sum = &self.closures[s];
                (sum.ret_caps.to_set(), sum.ret_tasks.to_set())
            },
        );
        // The value can copy a function value out of what a reference argument
        // points to: into what another one points to, or into its result. A
        // value that the body does not know can do it with each argument.
        let mut copied = std::collections::BTreeSet::new();
        for (i, ps) in arg_places.iter().enumerate() {
            if self.points_to_fn(&arg_tys[i]) {
                copied.extend(self.place_caps(ps));
            }
        }
        for (j, ps) in arg_places.iter().enumerate() {
            let changed = callee.summary.is_none_or(|s| {
                let sum = &self.closures[s];
                sum.unknown
                    || !sum.params.is_empty()
                    || sum.fn_stores.contains(&j)
                    || sum.items.iter().any(|&f| self.item_fn_stores(f))
            });
            if changed && self.points_to_fn(&arg_tys[j]) {
                self.store_caps_into(&copied, ps);
                self.note_fn_store(ps);
            }
        }
        if self.has_fn(&fty.ret) {
            // A result that is not a function value can hold a function argument.
            if !matches!(self.inf.shallow(&fty.ret), Ty::Fn(_)) {
                caps.extend(fn_caps);
            }
            caps.extend(self.resumed_at(n, performs_from));
            caps.extend(copied);
        }
        Val {
            ty,
            refs,
            summary,
            tasks,
            caps,
            ..Val::default()
        }
    }

    /// Returns the places that the result of a call of a function value points into.
    fn value_call_refs(
        &mut self,
        callee: &super::FnInfo,
        fty: &FnTy,
        arg_places: &[Vec<PlaceId>],
        arg_refs: &[PlaceId],
        fn_refs: &[PlaceId],
    ) -> Vec<PlaceId> {
        let (mut refs, items, unknown) = match callee.summary {
            Some(s) => {
                let sum = &self.closures[s];
                let items: Vec<FnId> = sum.items.iter().copied().collect();
                let unknown = sum.unknown || !sum.params.is_empty();
                (self.closure_call_refs(s, arg_places), items, unknown)
            }
            None => (
                Vec::new(),
                callee.item.into_iter().collect(),
                callee.item.is_none(),
            ),
        };
        let mut wild = unknown;
        let fn_ret = self.has_fn(&fty.ret);
        for f in items {
            let sigs = self.sigs;
            let sig = &sigs[f];
            let split = self.fresh_split();
            for rp in &sig.ret_places {
                refs.extend(self.subst_place(&rp.place, arg_places, split));
                if matches!(rp.place.root, SigRoot::Group(_)) {
                    refs.extend(self.group_arg_deps(arg_places, &fty.params));
                }
            }
            // A function value in the result of the item: what it captures.
            match (&sig.effects.ret_refs, fn_ret) {
                (Some(rr), true) => {
                    for sp in rr {
                        refs.extend(self.subst_place(sp, arg_places, split));
                    }
                }
                (None, true) => wild = true,
                _ => {}
            }
        }
        // An unknown function can return a reference to any place inside a
        // reference argument. One reference is a place of its own there.
        if unknown && self.holds_refs(&fty.ret) {
            let one = self.one_result(&fty.ret);
            for &p in arg_refs {
                let q = match one {
                    _ if self.is_dep(p) => p,
                    Some(k) => self.facts.wildcard_one(p, k),
                    None => self.facts.wildcard(p),
                };
                refs.push(q);
            }
        }
        // A function value in the result of a value that the body does not know
        // can capture a place anywhere inside a reference argument. A function
        // value in the result can hold a function argument.
        if fn_ret {
            if wild {
                for &p in arg_refs {
                    let q = if self.is_dep(p) {
                        p
                    } else {
                        self.facts.wildcard(p)
                    };
                    refs.push(q);
                }
            }
            refs.extend(fn_refs.iter().copied());
        }
        refs.sort();
        refs.dedup();
        refs
    }

    fn resume(&mut self, l: usize, args: &[Arg], span: Span) -> Val {
        let Some(ContInfo {
            arg,
            ret,
            multi,
            muts,
            frees,
            cap,
            depth,
            fail,
        }) = self.locals[l].cont.clone()
        else {
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        if args.len() != 1 {
            self.err(Code::W0103, "`resume` takes one argument", span);
        }
        self.no_names("`resume`", args);
        if fail {
            self.fail_resume(span);
        }
        for a in args {
            let v = self.expr(&a.value);
            // W0705 (ADR 0014): the declared result type of the operation.
            self.check_flow_effects(
                &arg,
                &v,
                a.value.span,
                "the type of the resume value".to_string(),
            );
            self.unify(&arg, &v.ty, a.value.span);
            // The handled computation gets the value: a handler inside the clause
            // ends before it runs. The value is the result of the operation there.
            self.keep_for_op(&v, depth);
            // The body does not follow the value: a call of the result runs it as
            // a stored value (`apply_stored`).
            if self.has_fn(&v.ty) {
                self.escape_all(&v);
                let mut held = Vec::new();
                self.val_fns(&v, &mut held);
                // A value that the body cannot follow, such as a function
                // value in a field of a struct, is unknown.
                if held.is_empty() {
                    held.push((super::FnInfo::default(), None));
                }
                self.resumed_fns.entry(cap).or_default().extend(held);
            }
            let caps = self.val_caps(&v);
            // A closure that resumes a continuation of a clause cannot go to the
            // handled computation: the computation can keep it after the clause.
            let conts: BTreeSet<CapId> = self.clause_conts.iter().map(|&(k, _)| k).collect();
            if self
                .expand_caps(&caps)
                .iter()
                .any(|c| c.cap().is_some_and(|k| conts.contains(&k)))
            {
                self.cont_to_body(a.value.span);
            } else {
                self.resumed.entry(cap).or_default().extend(caps);
            }
            if !v.refs.is_empty() {
                self.resume_refs_pending.push((cap, v.refs.clone()));
            }
            self.consume(&v, a.value.span);
        }
        let var = self.locals[l].var;
        self.use_local(l);
        let n = self.emit(span, "resume", "the handled computation runs".into());
        // A `once` continuation resumes at most once. A closure around the
        // resume that captures it moves it too, so the closure is `once`.
        if !multi {
            self.move_var(var, n);
        }
        // The resumed computation mutates these places. They are not the handler's footprint.
        for m in muts {
            self.facts.mutates_at.push((n, m));
        }
        // The resumed computation can move a local that the clause points into.
        for m in frees {
            self.facts.releases_at.push((n, m));
        }
        self.resumes.push((n, cap));
        // The resumed computation suspends at its own nodes: the values outside
        // the body meet those nodes. A value of the clause meets the resume.
        self.abortive_local(n);
        Val {
            ty: ret,
            ..Val::default()
        }
    }

    /// W0313: a `resume` gives the handled computation a closure that resumes a
    /// continuation of a clause. The computation can keep the closure after the
    /// clause ends: in the value of the `handle`, in a stored place or in a
    /// task. A later call would resume a continuation that the handler dropped
    /// (ADR 0005).
    fn cont_to_body(&mut self, span: Span) {
        let d = weft_syntax::diag::Diagnostic::error(
            Code::W0313,
            "a `resume` gives the handled computation a closure that resumes a continuation",
            span,
        )
        .note("the continuation lives only while its clause runs; call the closure in the clause instead");
        self.diags.push(d);
    }

    /// W0504: a clause of `Fail.fail` resumes, or names its continuation. A
    /// failure has no value to go on with: the runtime raises it where the code
    /// after it needs a value of another type. The effects proof models `fail`
    /// as an operation whose clause does not resume (ADR 0005).
    pub(super) fn fail_resume(&mut self, span: Span) {
        let d = weft_syntax::diag::Diagnostic::error(
            Code::W0504,
            "a clause of `fail` cannot resume the computation that failed",
            span,
        )
        .note("the code after a failure has no value to go on with; give the value of the `handle` instead");
        self.diags.push(d);
    }

    fn print(&mut self, args: &[Arg], span: Span) -> Val {
        self.no_names("`print`", args);
        // `print` reads what its reference arguments point to.
        let mut held = Vec::new();
        let mut vals = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let v = self.expr(&a.value);
            // `print` reads the whole value, also a place field in it (W0304).
            if let Some(lv) = &v.place {
                self.touch_unset(&lv.places);
            }
            for &p in &v.refs {
                self.read(p);
            }
            if i + 1 < args.len() {
                held.extend(self.hold_later(&v, "argument", a.value.span));
            }
            vals.push((v, a.value.span));
        }
        self.pend_uses.extend(held);
        let _ = self.emit(span, "print", String::new());
        // `print` only reads its arguments: a temporary goes away after it.
        for (v, s) in vals {
            self.drop_value(&v, s);
        }
        Val::default()
    }

    fn positional_struct(
        &mut self,
        a: AdtId,
        args: &[Arg],
        trailing: Option<&Expr>,
        span: Span,
    ) -> Val {
        let prog = self.prog;
        let AdtKind::Struct(defs) = &prog.adts[a].kind else {
            self.err(Code::W0105, "this type has no constructor", span);
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        let targs: Vec<Ty> = self.prog.adts[a]
            .generics
            .iter()
            .map(|_| self.inf.fresh())
            .collect();
        self.rec_call(RawCallee::Struct(a, targs.clone()), args, trailing);
        // A named argument gives the field with its name (ADR 0009).
        let names = super::args::ParamNames {
            what: format!("`{}`", self.prog.adts[a].name),
            noun: "field",
            names: defs.iter().map(|d| d.name.as_str()).collect(),
            first: 0,
        };
        let order = self.order_args(&names, args, trailing, span);
        self.rec.args(&order);
        let given: Vec<(usize, &Expr)> = super::args::slot_exprs(&order, args, trailing)
            .into_iter()
            .enumerate()
            .filter_map(|(i, e)| e.map(|e| (i, e)))
            .collect();
        let mut held = Vec::new();
        let mut taken = Vec::new();
        let mut caps = std::collections::BTreeSet::new();
        let mut refs = Vec::new();
        for (k, &(i, e)) in given.iter().enumerate() {
            let v = self.expr(e);
            let ft = super::subst(&defs[i].ty, &targs);
            self.unify(&ft, &v.ty, e.span);
            self.keep_modes(&v, &ft, e.span);
            self.escape(&v);
            caps.extend(self.val_caps(&v));
            self.consume(&v, e.span);
            if k + 1 < given.len() {
                self.hold_part(&v, "argument", e.span, &mut held, &mut taken);
            }
            refs.extend(v.refs.iter().copied());
        }
        self.pend_uses.extend(held);
        self.take_held_here(&taken, span);
        Val {
            ty: Ty::Adt(a, targs),
            caps,
            refs,
            ..Val::default()
        }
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
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        let targs: Vec<Ty> = self.prog.adts[adt]
            .generics
            .iter()
            .map(|_| self.inf.fresh())
            .collect();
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
        let mut refs = Vec::new();
        let mut held = Vec::new();
        let mut taken = Vec::new();
        let mut caps = std::collections::BTreeSet::new();
        let mut tasks = BTreeSet::new();
        for (i, (ft, e)) in fields.iter().zip(&exprs).enumerate() {
            let v = self.expr(e);
            // W0705 (ADR 0014): the declared type of the payload.
            let what = format!(
                "the type of the payload of `{}.{}`",
                prog.adts[adt].name, vs[vi].name
            );
            self.check_flow_effects(ft, &v, e.span, what);
            let ft = super::subst(ft, &targs);
            self.unify(&ft, &v.ty, e.span);
            self.keep_modes(&v, &ft, e.span);
            self.escape(&v);
            caps.extend(self.val_caps(&v));
            self.consume(&v, e.span);
            if i + 1 < exprs.len() {
                self.hold_part(&v, "argument", e.span, &mut held, &mut taken);
            }
            refs.extend(v.refs);
            // The variant holds the task handles of its payload (plan stage R0z AGGT).
            tasks.extend(v.tasks);
        }
        self.pend_uses.extend(held);
        self.take_held_here(&taken, span);
        Val {
            ty: Ty::Adt(adt, targs),
            refs,
            caps,
            tasks,
            ..Val::default()
        }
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
        let ident = effects::identity(self.prog, e);
        self.rec_call(RawCallee::Op(e, op), args, trailing);
        let slots = self.op_slots(o, args, trailing, span);
        let a = self.eval_op_args(o, &slots, &ident);
        self.pend_uses.extend(a.held.iter().copied());
        let n = self.emit(span, &o.name, effects::in_signature(&ident));
        self.take_held(&a.taken, n);
        self.perform_effect(n, &ident);
        let cap = self
            .handlers
            .iter()
            .rev()
            .find(|h| h.effect == ident)
            .map(|h| h.cap);
        if let Some(c) = cap {
            self.cap_calls.push((n, c));
            self.note_abort_ctx(n);
            for (i, v, sp) in a.fn_args.iter().chain(&a.ref_fns) {
                self.note_op_fn(c, (Some(op), Some(*i)), v, *sp);
            }
        } else {
            for (_, v, sp) in &a.ref_fns {
                self.give_held_to_op(v, &v.refs, &ident, *sp);
            }
        }
        self.op_arg_places(n, (cap, op), o, &a);
        self.op_fn_values(n, cap, span, a);
        self.op_suspends(n, cap, o);
        self.op_result(cap, op, o)
    }

    /// Evaluates the arguments of operation `o` in the order of its parameters
    /// (`slots`). A perform is a call: each reference argument stays valid
    /// until it.
    fn eval_op_args(
        &mut self,
        o: &crate::program::OpDef,
        slots: &[Option<&Expr>],
        ident: &str,
    ) -> OpArgs {
        let mut a = OpArgs::default();
        for (i, pt) in o.params.iter().enumerate() {
            let Some(x) = slots[i] else {
                a.arg_places.push(Vec::new());
                continue;
            };
            let later = slots[i + 1..].iter().any(Option::is_some);
            let v = match (&x.kind, self.inf.shallow(pt)) {
                (ExprKind::Closure { params, body }, Ty::Fn(f)) => {
                    self.closure(x, params, body, Some(&f))
                }
                _ => self.expr(x),
            };
            // W0705 (ADR 0014): the declared parameter type of the operation.
            self.check_flow_effects(
                pt,
                &v,
                x.span,
                format!("the type of the argument of `{}`", o.name),
            );
            self.unify(pt, &v.ty, x.span);
            let consumed = v.summary.is_none() && self.moves_value(&v.ty);
            if v.summary.is_none() {
                self.consume(&v, x.span);
            }
            if matches!(self.inf.shallow(&v.ty), Ty::Ref(_)) {
                a.arg_places.push(v.refs.clone());
                a.held.extend(self.hold_operand(&v, later, x.span));
                // The clause can copy a function value out of what the argument
                // points to: it can keep it or run it as a task.
                if self.points_to_fn(&v.ty) {
                    a.ref_fns.push((i, v.clone(), x.span));
                }
            } else {
                a.arg_places.push(Vec::new());
                // An argument that moves is on its way to the clause.
                if consumed {
                    if later {
                        a.taken.extend(self.hold_moved(&v, "argument", x.span));
                    }
                } else if later || !v.refs.is_empty() {
                    a.held.extend(self.hold_operand(&v, later, x.span));
                }
                // A by-value argument that holds references, for example a closure,
                // points into them until the perform.
                if !v.refs.is_empty() {
                    a.value_refs.push((i, v.refs.clone()));
                }
                if let Ty::Fn(f) = self.inf.shallow(&v.ty) {
                    a.fns.push((i, self.fn_info(&v), f.effects.clone()));
                    a.fn_args.push((i, v.clone(), x.span));
                } else if self.has_fn(&v.ty) {
                    self.escape_all(&v);
                    a.fn_args.push((i, v.clone(), x.span));
                }
                // The clause can keep a function value that it gets. It runs outside
                // its own handler, where only the handlers outside the `handle` live.
                self.give_to_op(&v, ident);
            }
        }
        a
    }

    /// The places of the arguments of the perform at node `n` of operation
    /// `op` (`o`), where `cap` is the local handler, if one is in scope. The
    /// clause gets the reference arguments. It pairs with the footprint of
    /// the handler in `call_mut` (W0312), and it can mutate through them.
    fn op_arg_places(
        &mut self,
        n: NodeId,
        (cap, op): (Option<CapId>, usize),
        o: &crate::program::OpDef,
        a: &OpArgs,
    ) {
        for (i, ps) in a.arg_places.iter().enumerate() {
            let root = roots::param(i);
            for &p in ps {
                self.facts.reads_at.push((n, p));
                self.sum().reads.insert(p);
                self.facts.call_arg.push((n, p, root));
                match cap {
                    Some(c) => self.give_op(n, c, Some(op), Some(i), p, root),
                    None => self.lend(n, p, root),
                }
            }
        }
        for (i, ps) in &a.value_refs {
            let root = roots::fn_arg(*i);
            for &p in ps {
                self.facts.call_arg.push((n, p, root));
                // The parameter of the clause points into what the argument holds.
                if let (Some(c), false) = (cap, self.has_fn(&o.params[*i])) {
                    self.give_op(n, c, Some(op), Some(*i), p, root);
                }
            }
        }
    }

    /// The function value arguments of the perform at node `n`, where `cap` is
    /// the local handler, if one is in scope. A clause can call each of them
    /// more than once, with any place inside the reference arguments.
    fn op_fn_values(&mut self, n: NodeId, cap: Option<CapId>, span: Span, a: OpArgs) {
        let roots: Vec<u32> = (0..a.arg_places.len()).map(roots::param).collect();
        let given = Self::any_arg(&a.arg_places, &roots);
        // A clause of a handler of a caller is code that the body does not know.
        // It can run each function argument as a task: on another thread, two
        // times at one time, and at the same time as the others (ADR 0006).
        let foreign_clause = cap.is_none();
        let mut arg_runs = Vec::new();
        for (i, info, row) in a.fns {
            let root = roots::fn_arg(i);
            let from = self.place_marks();
            self.apply_value(n, &info, row.as_deref(), root, &given);
            if foreign_clause {
                let s = self.value_summary(&info, row.as_deref());
                let (writes, reads) = self.arg_places(n, s, from);
                let span = a
                    .fn_args
                    .iter()
                    .find(|(j, ..)| *j == i)
                    .map_or(span, |(_, _, sp)| *sp);
                arg_runs.push(super::tasks::ArgRun {
                    pos: i,
                    info: info.clone(),
                    row: row.clone(),
                    writes,
                    reads,
                    span,
                    held: BTreeSet::new(),
                });
            }
            self.start_ret_spawns(n, &info);
            self.note_repeat(n, &info, true);
            self.repeat_unknown(n, &info, &given, root);
            if let Some((_, v, _)) = a.fn_args.iter().find(|(j, ..)| *j == i) {
                let again = self.run_again(n, v);
                self.give_fn(n, v, Some(again), false);
            }
        }
        if foreign_clause {
            // A value that holds function values, for example in a field.
            for (i, v, sp) in &a.fn_args {
                if !matches!(self.inf.shallow(&v.ty), Ty::Fn(_)) {
                    let held = self.val_caps(v);
                    let refs = self.made_refs(v, &[], &held);
                    arg_runs.push(self.held_run(*i, &held, &refs, *sp));
                }
            }
            let pos: Vec<usize> = arg_runs.iter().map(|a| a.pos).collect();
            let runs = Self::worst_runs(&pos);
            let access = Self::any_access(&runs, &a.arg_places);
            self.arg_tasks(&runs, &arg_runs, &access, span);
        }
    }

    /// What the perform at node `n` of operation `o` suspends. An operation of
    /// a local handler (`cap`) suspends the handled body only. A root handler
    /// of `sim.run` is the scheduler: it can cancel the task.
    fn op_suspends(&mut self, n: NodeId, cap: Option<CapId>, o: &crate::program::OpDef) {
        let local = cap
            .filter(|c| !self.root_caps.contains(c))
            .and_then(|c| self.handlers.iter().rposition(|h| h.cap == c));
        if let Some(hi) = local {
            if o.multi {
                self.multi_local(n);
            }
            self.abortive_local(n);
            let outside = self.outside_vars(hi);
            self.local_performs
                .push((n, self.handlers[hi].cap, outside));
        } else {
            if o.multi {
                self.multi_node(n);
            }
            self.abortive(n);
        }
    }

    /// The result of a perform of operation `op` (`o`): what a clause of the
    /// handler `cap` resumes with.
    fn op_result(&mut self, cap: Option<CapId>, op: usize, o: &crate::program::OpDef) -> Val {
        let mut caps = std::collections::BTreeSet::new();
        if self.has_fn(&o.ret) {
            // A clause of a handler of a caller gives a value that the body cannot
            // follow.
            caps.insert(cap.map_or(super::caps::UNKNOWN_FN, super::caps::resumed_cap));
            if cap.is_none() {
                caps.insert(super::caps::OUTER_OP);
            }
        }
        let refs = if self.holds_refs(&o.ret) {
            self.op_result_refs(cap, Some(op))
        } else {
            Vec::new()
        };
        Val {
            ty: o.ret.clone(),
            refs,
            caps,
            ..Val::default()
        }
    }

    /// Orders the arguments of operation `o`: a named argument goes to the
    /// parameter with its name, and the others fill the free parameters in order.
    /// A trailing block goes to the last free parameter, as in a call.
    fn op_slots<'e>(
        &mut self,
        o: &crate::program::OpDef,
        args: &'e [Arg],
        trailing: Option<&'e Expr>,
        span: Span,
    ) -> Vec<Option<&'e Expr>> {
        let names = super::args::ParamNames {
            what: format!("operation `{}`", o.name),
            noun: "parameter",
            names: o.param_names.iter().map(String::as_str).collect(),
            first: 0,
        };
        let order = self.order_args(&names, args, trailing, span);
        self.rec.args(&order);
        super::args::slot_exprs(&order, args, trailing)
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

    /// Starts a task for a function value at a new node. Returns the task.
    fn start_task(&mut self, kind: TaskKind, v: &Val, span: Span) -> (weft_facts::TaskId, NodeId) {
        let t = self.facts.add_task(kind, span);
        if let Some(var) = v.var {
            self.pend_uses.push(var);
        }
        let label = if kind == TaskKind::Fork {
            "fork branch"
        } else {
            "spawn"
        };
        let n = self.emit(span, label, String::new());
        self.facts.spawned_at.push((t, n));
        // The task takes the closure and runs it once.
        if let (Some(var), Some(s)) = (v.var, self.fn_info(v).summary) {
            if self.closure_once_now(s) {
                self.move_var(var, n);
            }
        }
        let info = self.fn_info(v);
        let row = match self.inf.shallow(&v.ty) {
            Ty::Fn(f) => f.effects.clone(),
            _ => None,
        };
        let held = self.val_caps(v);
        self.check_task_value(&info, row.as_deref(), &held, span);
        // A function item or parameter runs as a value with no captures.
        let s = self.value_summary(&info, row.as_deref());
        let sum = self.closures[s].clone();
        // A capture that the closure moves is in a cell of the closure, so the
        // task does not share it with the parent (ADR 0003).
        let moved = self.moved_capture_roots(s);
        let own = |me: &Self, p: PlaceId| {
            let r = me.facts.place(p).root;
            sum.own_roots.contains(&r) || moved.contains(&r)
        };
        // A place that the task lends can change as a mutation does.
        let mut writes: Vec<PlaceId> = sum.muts.iter().chain(&sum.lends).copied().collect();
        for &f in &sum.items {
            writes.extend(self.item_group_muts(f));
        }
        for &m in &writes {
            if !own(self, m) {
                self.facts.task_writes.push((t, m));
            }
        }
        for &r in &sum.reads {
            if !own(self, r) {
                self.facts.task_reads.push((t, r));
            }
        }
        self.task_captures(t, &sum, &writes);
        // The task also writes and reads what the new values of its captured
        // variables reach, here and while it runs (`late::finish_task_values`).
        let from = self.place_marks();
        self.apply_summary(n, s, roots::TASK, &[]);
        self.task_places_from(t, n, s, from);
        let held_params = Self::task_marks(&self.expand_caps(&held))
            .into_iter()
            .filter_map(|m| match m {
                super::caps::TaskMark::Param(p) => Some(p),
                _ => None,
            })
            .collect();
        self.note_task_run(t, n, s, held_params);
        // A value can run a function value that it holds more than once. Then
        // the task runs it again. A change of the first run can invalidate what
        // the value captures for the second run (W0301).
        if self.runs_held_again(&info) {
            let _ = self.run_again(n, v);
        }
        (t, n)
    }

    /// The `mut` places of function item `f` below `rc` groups: a call with no
    /// arguments mutates them.
    fn item_group_muts(&mut self, f: FnId) -> Vec<PlaceId> {
        let sigs = self.sigs;
        let sig = &sigs[f];
        let split = self.fresh_split();
        let mut out = Vec::new();
        for m in &sig.effects.muts {
            if matches!(m.root, SigRoot::Group(_)) {
                out.extend(self.subst_place(m, &[], split));
            }
        }
        out
    }

    /// Reports W0314 if a task that runs function value `info` can perform an
    /// operation of a handler on the stack of this task: a local handler, or the
    /// handler of a user effect, which only a caller can install. The root
    /// handlers of `sim.run` are not on a stack. `held` has the capabilities of
    /// the function values that the value holds or captures, for example in a
    /// field. A task of the body can call a function parameter: then the caller
    /// checks the value that it gives. A task that performs an effect through a
    /// handler of a caller is part of the `task_effects` of the function: the
    /// caller checks its handler.
    pub(super) fn check_task_value(
        &mut self,
        info: &super::fnval::FnInfo,
        row: Option<&[String]>,
        held: &std::collections::BTreeSet<super::caps::Held>,
        span: Span,
    ) {
        // Effects that go to a handler outside the function: of a row or of a
        // closure. A user effect has a handler on the stack of a caller.
        let mut outside: Vec<String> = row.into_iter().flatten().cloned().collect();
        // Effects of function items: they resolve against the handlers here.
        let mut here: Vec<String> = Vec::new();
        let mut items: Vec<FnId> = info.item.into_iter().collect();
        let mut params: Vec<(usize, usize)> = info.param.into_iter().collect();
        let mut own = std::collections::BTreeSet::new();
        let mut bad = false;
        if let Some(s) = info.summary {
            let sum = self.closures[s].clone();
            let own_caps = sum.own_caps.to_set();
            bad |= sum
                .performs
                .iter()
                .any(|c| self.cap_on_this_stack(*c, &own_caps));
            outside.extend(sum.escapes.iter().chain(&sum.row).cloned());
            items.extend(sum.items.iter().copied());
            params.extend(sum.params.iter().map(|&p| (0, p)));
            params.extend(sum.passthrough.iter().map(|&p| (0, p)));
            own = own_caps;
        }
        for f in items {
            let e = &self.sigs[f].effects;
            here.extend(e.named.iter().chain(&e.task_effects).cloned());
        }
        let held = self.expand_caps(held);
        bad |= held
            .iter()
            .filter_map(|c| c.cap())
            .any(|c| self.cap_on_this_stack(c, &own));
        // The marks of the values in a store that the task can run.
        for m in Self::task_marks(&held) {
            match m {
                super::caps::TaskMark::Escapes(id) => {
                    outside.push(effects::identity(self.prog, id));
                }
                super::caps::TaskMark::Param(p) => params.push((0, p)),
                super::caps::TaskMark::Unknown => bad = true,
            }
        }
        // A failure of a task goes to the task that joins it, not to a handler.
        for e in outside.into_iter().filter(|e| e != "Fail") {
            if self.is_user_effect(&e) {
                bad = true;
            } else {
                self.sums[0].task_effects.insert(e);
            }
        }
        for e in here.into_iter().filter(|e| e != "Fail") {
            if self.on_this_stack(&e) {
                bad = true;
            } else if !self.handlers.iter().any(|h| h.effect == e) {
                self.sums[0].task_effects.insert(e);
            }
        }
        for (d, p) in params {
            if let Some(sum) = self.sums.get_mut(d) {
                sum.tasks.insert(p);
            }
        }
        if bad
            && held
                .iter()
                .any(|c| c.cap().is_some_and(|k| self.cont_caps.contains(&k)))
        {
            self.err(
                Code::W0314,
                "a task cannot resume a continuation of this task: the rest of the handled body would run on another task",
                span,
            );
        } else if bad {
            self.err(
                Code::W0314,
                "a task cannot perform through a handler of this task: the handler runs on another task",
                span,
            );
        }
    }

    /// Reports W0314 if a task of callee `f` performs an effect through a handler on
    /// the stack of this task. An effect that no local handler handles goes to a
    /// handler of a caller: it is part of the `task_effects` of this function.
    pub(super) fn check_callee_tasks(&mut self, f: FnId, span: Span) {
        let effects = self.sigs[f].effects.task_effects.clone();
        let mut bad = false;
        for e in effects {
            match self.handlers.iter().rev().find(|h| h.effect == e) {
                Some(h) => bad |= !self.root_caps.contains(&h.cap),
                None => {
                    self.sums[0].task_effects.insert(e);
                }
            }
        }
        if bad {
            let name = self.prog.fns[f].name.clone();
            self.err(
                Code::W0314,
                format!("a task of `{name}` performs through a handler of this task: the handler runs on another task"),
                span,
            );
        }
    }

    /// Returns true if function item `f` can run each function argument on another
    /// thread: a foreign function, or `http.serve`.
    pub(super) fn item_runs_tasks(&self, f: FnId) -> bool {
        let def = &self.prog.fns[f];
        if def.decl.body.is_some() {
            return false;
        }
        !def.is_std || (def.path == "serve" && self.prog.mods[def.module].name == "http")
    }

    /// Returns true if effect `e` is a user effect: only a local handler of a caller handles it.
    fn is_user_effect(&self, e: &str) -> bool {
        effects::by_identity(self.prog, e).is_some_and(|id| !self.prog.effects[id].is_std)
    }

    /// Returns true if a task that performs through capability `c` reaches a
    /// handler on the stack of another task: not a root handler of `sim.run`, not a
    /// handler that the task installs (`own`), and not a handler of `Fail`.
    fn cap_on_this_stack(&self, c: CapId, own: &std::collections::BTreeSet<CapId>) -> bool {
        !self.root_caps.contains(&c)
            && !own.contains(&c)
            && self.cap_effects.get(&c).is_none_or(|e| e != "Fail")
    }

    /// Returns true if an operation of effect `e` that a task performs here goes to
    /// a handler on the stack of this task: a local handler that is not a root
    /// handler of `sim.run`, or the handler of a user effect.
    fn on_this_stack(&self, e: &str) -> bool {
        // A failure of a task goes to the task that joins it.
        if e == "Fail" {
            return false;
        }
        match self.handlers.iter().rev().find(|h| h.effect == e) {
            Some(h) => !self.root_caps.contains(&h.cap),
            None => self.is_user_effect(e),
        }
    }

    fn spawn(&mut self, recv: &Val, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        let Some(e) = args.first().map(|a| &a.value).or(trailing) else {
            self.err(Code::W0103, "`spawn` takes a closure", span);
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        if args.len() + usize::from(trailing.is_some()) > 1 {
            self.err(Code::W0103, "`spawn` takes one closure", span);
        }
        self.no_names("`spawn`", args);
        let v = self.closure_arg(e, None);
        let Some(ret) = self.task_ret(&v, "spawn", e.span) else {
            return Val {
                ty: Ty::Error,
                ..Val::default()
            };
        };
        let (t, n) = self.start_task(TaskKind::Spawn, &v, e.span);
        self.perform_effect(n, "Async");
        self.abortive(n);
        // The task joins at the end of the scope of the receiver. A receiver that
        // is not a scope binder of this body joins at the end of the outermost scope.
        let at = self
            .scopes
            .iter()
            .rposition(|(b, _)| Some(*b) == recv.local)
            .or_else(|| (!self.scopes.is_empty()).then_some(0));
        if let Some(i) = at {
            let binder = self.scopes[i].0;
            self.scopes[i].1.push(t);
            self.task_scope.insert(t, binder);
            // A closure or a clause between the scope and the spawn starts the
            // task where it runs. A body around it starts the task where it
            // runs this one (`apply_summary`).
            let depth = self.local_frame(binder);
            let body = self
                .frames
                .iter()
                .enumerate()
                .rev()
                .filter(|&(fi, _)| fi > depth)
                .find_map(|(_, f)| f.barrier);
            if let Some(si) = body {
                self.sums[si].spawns.insert(t);
            }
        } else {
            self.err(Code::W0115, "`spawn` needs a `scope`", span);
        }
        let ty = self
            .b
            .task
            .map_or(Ty::Error, |task| Ty::Adt(task, vec![ret]));
        Val {
            ty,
            tasks: BTreeSet::from([t]),
            ..Val::default()
        }
    }

    /// Reports W0103 for an argument of `t.join` or `t.detach` (`name`): they take
    /// none. A named argument is also W0104 (ADR 0009). The arguments are still
    /// lowered, so their moves and their effects are in the facts.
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

    fn join(&mut self, rv: &Val, join: bool, span: Span) -> Val {
        let label = if join { "join" } else { "detach" };
        let n = self.emit(span, label, String::new());
        if let Some(var) = rv.var {
            self.move_var(var, n);
        }
        let tasks = match rv.local {
            Some(l) if rv.tasks.is_empty() => self.locals[l].tasks.clone(),
            _ => rv.tasks.clone(),
        };
        let ret = match self.deref_ty(&rv.ty) {
            Ty::Adt(_, args) => args.first().cloned().unwrap_or(Ty::Error),
            _ => Ty::Error,
        };
        // A handle holds one task at run time. The join ends a task of its set
        // only if no other handle can hold that task: else the task that the
        // other handle holds can still run. A join of the whole local takes its
        // handle; a join of a part of it leaves the other parts. A local whose
        // type holds one task handle inline holds no handle after the join of
        // a part of it: that part is the handle (plan stage R0z AGGT).
        if let Some(l) = rv.local {
            let whole = rv.place.as_ref().is_none_or(|p| {
                self.locals[l]
                    .root
                    .is_some_and(|r| p.places == [r] && !p.through_ref)
            });
            let only = rv.place.as_ref().is_some_and(|p| !p.through_ref)
                && self.task_slots(&self.locals[l].ty.clone()) == 1;
            if whole || only {
                self.locals.set_tasks(l, BTreeSet::new());
            }
        }
        if join {
            let mut ended = Vec::new();
            for t in tasks {
                if !self.task_held(t) {
                    self.facts.joined_at.push((t, n));
                    ended.push(t);
                }
            }
            self.perform_effect(n, "Async");
            self.abortive(n);
            // A `join` of a failed task raises the failure.
            self.raise_here();
            self.end_tasks(&ended, span);
            return Val {
                ty: ret,
                ..Val::default()
            };
        }
        // `detach` drops the result of the task (ADR 0007).
        if self.may_be_linear(&ret) {
            self.drop_linear_as("detach", VarKind::Dropped, &ret, span);
        }
        Val::default()
    }

    /// Returns true if a local can hold a handle of task `t`.
    fn task_held(&self, t: weft_facts::TaskId) -> bool {
        self.locals
            .tasked()
            .iter()
            .any(|&l| self.locals[l].tasks.contains(&t))
    }

    /// Returns the result type of a task that runs `v`. Reports W0102 if `v` is not
    /// a function, and W0103 if it takes arguments: a task gets none.
    fn task_ret(&mut self, v: &Val, what: &str, span: Span) -> Option<Ty> {
        // A value whose type is not known yet, for example a closure parameter,
        // is a function with no parameters.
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
        let mut tasks = Vec::new();
        let mut rets = Vec::new();
        let branches: Vec<&Expr> = args.iter().map(|a| &a.value).chain(trailing).collect();
        if branches.len() < 2 {
            self.err(Code::W0103, "`fork` needs at least two closures", span);
        }
        self.no_names("`fork`", args);
        for e in branches {
            let v = self.closure_arg(e, None);
            let Some(ret) = self.task_ret(&v, "fork", e.span) else {
                rets.push(Ty::Error);
                continue;
            };
            rets.push(ret);
            let (t, _) = self.start_task(TaskKind::Fork, &v, e.span);
            tasks.push(t);
        }
        let n = self.emit(span, "fork join", String::new());
        for &t in &tasks {
            self.facts.joined_at.push((t, n));
        }
        self.perform_effect(n, "Par");
        self.abortive(n);
        // A failed branch raises its failure at the `fork`.
        self.raise_here();
        self.end_tasks(&tasks, span);
        // A `fork` gives a tuple of the branch values, also when each one is
        // `()`. A function that returns `()` can still end with a `fork`: the
        // value of its tail goes away.
        Val {
            ty: Ty::Tuple(rets),
            ..Val::default()
        }
    }

    /// Records that the body can run `sim.run` at `span` (`sim_run_at`). The node
    /// of the fact has no edges: only W0802 reads it, and it needs no path.
    pub(super) fn note_sim_run(&mut self, span: Span) {
        let n = self.facts.add_node(span, "sim.run", String::new());
        self.facts.sim_run_at.push(n);
    }

    /// `sim.run(seed: N) { body }`: the simulation handles every standard effect.
    fn sim_run(&mut self, f: FnId, args: &[Arg], trailing: Option<&Expr>, span: Span) -> Val {
        // A library cannot install the root handlers (W0802, `sim_in_lib`).
        self.note_sim_run(span);
        // `seed` and `workers`, by name or in this order. The number of
        // simulated workers has a default (ADR 0010).
        let names = ["seed", "workers"];
        let mut given = [false; 2];
        let mut pos = 0;
        self.rec_call(RawCallee::Item(f, Vec::new()), args, trailing);
        let mut order: [Option<usize>; 3] = [None, None, trailing.map(|_| args.len())];
        for (k, a) in args.iter().enumerate() {
            let v = self.expr(&a.value);
            self.rec_peel(a.value.id, &v.ty);
            let t = self.deref_ty(&v.ty);
            self.unify(&Ty::Int(super::IntTy::U64), &t, a.value.span);
            let idx = if let Some(n) = &a.name {
                names.iter().position(|x| *x == n.name)
            } else {
                while pos < names.len() && given[pos] {
                    pos += 1;
                }
                (pos < names.len()).then_some(pos)
            };
            match idx {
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
        // Every standard effect of the body is handled here.
        let caps: Vec<String> = effects::STD_EFFECTS
            .iter()
            .map(|s| (*s).to_string())
            .collect();
        let base = self.handlers.len();
        for e in &caps {
            let cap = self.facts.add_cap();
            self.cap_effects.insert(cap, e.clone());
            self.facts.handlers.push(weft_facts::HandlerInfo {
                effect: e.clone(),
                sim_root: true,
                span,
            });
            self.handlers.push(super::HandlerFrame {
                effect: e.clone(),
                cap,
                multi: false,
                frames: self.frames.len(),
                jumps: self.jumps.len(),
                sums: self.sums.len() + 1,
            });
            self.root_caps.insert(cap);
        }
        let v = self.closure_arg(body, Some(Ty::Unit));
        let n = self.emit(span, "sim.run", String::new());
        if let Some(s) = v.summary {
            self.apply_summary(n, s, roots::STORED, &[]);
        }
        self.handlers.truncate(base);
        Val::default()
    }
}

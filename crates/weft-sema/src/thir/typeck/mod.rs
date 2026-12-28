//! The standalone type pass (`docs/plan/core-ir.md`, stages R1 and R2).
//!
//! The pass infers the types of one body and fills the THIR tables
//! ([`super::Tables`]). It reads the syntax tree, the program and the final
//! signatures. It makes no facts and follows no values, but for one part: a
//! call of a local that holds one function item is a call of the item
//! ([`super::Callee::Item`] with the argument order of the item), and a call
//! of another function value is a call of the value. So the pass keeps what
//! each function value can be, as the old lowering did, with
//! the same joins (`Tc::unify`, `Tc::join_fn`) and the same loop passes
//! (`Tc::lower_loop`).
//!
//! The pass gives the diagnostics of `typeck`: the W01xx codes and W0504
//! (`docs/ir.md` 2.4). It writes its decisions into the recorder of the old
//! lowering (`super::record`), so the tables have the same form.
//!
//! The order of the work follows the old lowering, which plan stage R3
//! removed: the unifications happen in the same order, so the types, the
//! integer types and the diagnostics are the same as before. Test D0, part 2
//! compared the two until then.

mod args;
mod call;
mod exhaust;
mod expr;
mod stmt;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use weft_facts::VarId;
use weft_syntax::ast::{self, AssignOp, BinOp, Block, Expr, ExprKind, Span, Stmt, StmtKind};
use weft_syntax::diag::{Code, Diagnostic};

use super::record::Recorder;
use crate::program::{Builtins, FnId, FnSig, ModId, Program};
use crate::props::Prop;
use crate::types::{Display, FnTy, Infer, Ty};

/// The result of the type pass on one body.
#[derive(Clone, Debug)]
pub struct Typed {
    /// The decisions of the pass, with settled types.
    pub(crate) rec: Box<Recorder>,
    /// The diagnostics: W01xx and W0504.
    pub diags: Vec<Diagnostic>,
}

/// What a function value can be: a closure (or a join of values), a function
/// item, or a function parameter. Two values with equal parts are one value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct FnInfo {
    summary: Option<usize>,
    item: Option<FnId>,
    param: Option<(usize, usize)>,
}

/// A function value with its effect row.
type RowFn = (FnInfo, Option<Vec<String>>);

/// The part of a closure summary of the old lowering that the types read:
/// the closures and the items that a value of the summary can be, and if a
/// closure literal is one of them (then the value is not a copy value).
#[derive(Clone, Debug, Default)]
struct Lite {
    members: BTreeSet<usize>,
    items: BTreeSet<FnId>,
    literal: bool,
}

impl Lite {
    fn union(&mut self, o: &Self) {
        self.members.extend(o.members.iter().copied());
        self.items.extend(o.items.iter().copied());
        self.literal |= o.literal;
    }
}

/// The continuation `resume` of a clause.
#[derive(Clone, Debug)]
struct Cont {
    /// The type of the value that `resume` takes.
    arg: Ty,
    /// The type of the value of the `handle`.
    ret: Ty,
    /// The mode of the operation of the clause. A clause of `Fail.fail`
    /// has the mode `Fail`: it has no continuation (W0504).
    mode: weft_verified::eff_embed::OpMode,
}

/// A local of the body.
#[derive(Clone, Debug)]
struct Local {
    name: String,
    var: VarId,
    ty: Ty,
    summary: Option<usize>,
    fn_param: Option<(usize, usize)>,
    cont: Option<Cont>,
    bound: bool,
}

/// A value of an expression.
#[derive(Clone, Debug, Default)]
pub(super) struct Val {
    ty: Ty,
    summary: Option<usize>,
    item: Option<FnId>,
    fn_param: Option<(usize, usize)>,
    parts: Option<Vec<Self>>,
}

impl Val {
    fn of(ty: Ty) -> Self {
        Self {
            ty,
            ..Self::default()
        }
    }

    const fn error() -> Self {
        Self {
            ty: Ty::Error,
            summary: None,
            item: None,
            fn_param: None,
            parts: None,
        }
    }
}

/// A place: its type, and whether it is behind a reference.
#[derive(Clone, Debug)]
pub(super) struct Place {
    ty: Ty,
    through_ref: bool,
}

/// Where a jump goes.
#[derive(Clone, Debug)]
enum Jump {
    /// The function body.
    Function,
    /// A closure body, with its result type and whether a `return` leaves it.
    Closure { ret: Ty, returned: bool },
    /// A handled body, a clause or a scope body: no jump can leave it.
    Fence,
}

/// An open loop.
#[derive(Clone, Copy, Debug)]
struct LoopFrame {
    /// The depth of `jumps` at the loop.
    jumps: usize,
    /// A reachable `break` leaves the loop.
    left: bool,
}

/// A path that names something other than a value.
#[derive(Clone, Copy)]
enum PathRef {
    Mod(ModId),
    Adt(crate::types::AdtId),
    Effect(crate::program::EffectId),
}

/// An operator that takes only some types.
#[derive(Clone, Copy, Debug)]
pub(super) enum Oper {
    /// `-x`.
    Neg,
    /// An arithmetic operator or an order, also of a compound assignment.
    Bin(BinOp),
}

impl Oper {
    /// The operator of the compound assignment `op`.
    const fn assign(op: AssignOp) -> Self {
        Self::Bin(match op {
            // `x = v` has no operator and does not come here.
            AssignOp::Add | AssignOp::Assign => BinOp::Add,
            AssignOp::Sub => BinOp::Sub,
            AssignOp::Mul => BinOp::Mul,
        })
    }

    /// Returns true for `<`, `<=`, `>` and `>=`.
    const fn is_order(self) -> bool {
        matches!(
            self,
            Self::Bin(BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
        )
    }

    /// The operator as the source writes it.
    const fn text(self) -> &'static str {
        match self {
            Self::Neg => "-",
            Self::Bin(op) => op.text(),
        }
    }
}

/// The most passes of one loop.
const LOOP_PASSES: usize = 8;

/// The state of the type pass on one body.
pub(super) struct Tc<'p> {
    prog: &'p Program,
    sigs: &'p [FnSig],
    b: Builtins,
    module: ModId,
    inf: Infer,
    diags: Vec<Diagnostic>,
    rec: Box<Recorder>,
    locals: Vec<Local>,
    /// The names of each open frame.
    frames: Vec<Vec<(String, usize)>>,
    scope: BTreeMap<String, Vec<usize>>,
    vars: u32,
    closures: Vec<Lite>,
    /// The number of open bodies: the function, closures and clauses. A
    /// function value that a parameter of a body holds has this depth.
    bodies: usize,
    /// The diagnostic of the last chain that has no join: the next step can
    /// make it more precise.
    open_chain: Option<usize>,
    /// The current code can run: the old lowering has a current node.
    live: bool,
    jumps: Vec<Jump>,
    loops: Vec<LoopFrame>,
    /// The number of open `scope` bodies.
    scopes: usize,
    /// The rows of the functions with no stated effects are not known yet
    /// (the first pass of the row inference): the type of such an item as a
    /// value has no row.
    open_item_rows: bool,
    /// Each integer literal: its value, negated, its type and its span.
    int_lits: Vec<(u64, bool, Ty, Span)>,
    lit_span: Span,
    /// Each operator with an operand type that is not known where the operator
    /// is: the operator, the type and the span.
    late_ops: Vec<(Oper, Ty, Span)>,
    self_fn: Option<FnId>,
    ret_ty: Ty,
}

impl<'p> Tc<'p> {
    fn new(prog: &'p Program, sigs: &'p [FnSig], module: ModId) -> Self {
        Self {
            prog,
            sigs,
            b: prog.builtins(),
            module,
            inf: Infer::default(),
            diags: Vec::new(),
            rec: Box::default(),
            locals: Vec::new(),
            frames: vec![Vec::new()],
            scope: BTreeMap::new(),
            vars: 0,
            closures: Vec::new(),
            bodies: 0,
            open_chain: None,
            live: true,
            jumps: Vec::new(),
            loops: Vec::new(),
            scopes: 0,
            open_item_rows: false,
            int_lits: Vec::new(),
            lit_span: Span::default(),
            late_ops: Vec::new(),
            self_fn: None,
            ret_ty: Ty::Unit,
        }
    }

    /// Checks the body of function `f`.
    pub(super) fn check_fn(
        prog: &'p Program,
        sigs: &'p [FnSig],
        f: FnId,
        open_item_rows: bool,
    ) -> Typed {
        let def = &prog.fns[f];
        let mut me = Self::new(prog, sigs, def.module);
        me.open_item_rows = open_item_rows;
        let sig = &sigs[f];
        me.self_fn = Some(f);
        me.ret_ty = sig.ret.clone();
        let Some(body) = def.decl.body.as_ref() else {
            return me.finish();
        };
        me.bodies = 1;
        let mut params = Vec::new();
        for (i, p) in sig.params.iter().enumerate() {
            let l = me.new_local(&p.name, p.ty.clone());
            me.rec_bind(super::Binder::Param(idx(i)), l);
            params.push(l);
        }
        for (i, p) in sig.params.iter().enumerate() {
            let v = Val {
                ty: p.ty.clone(),
                fn_param: matches!(p.ty, Ty::Fn(_)).then_some((0, i)),
                ..Val::default()
            };
            me.assign_local(params[i], &v);
        }
        me.jumps.push(Jump::Function);
        me.push_frame();
        let v = me.block_inner(body);
        if me.live {
            me.finish_return(&v, body.stmts.last().map_or(body.span, |s| s.span));
        }
        me.pop_frame();
        me.jumps.pop();
        me.finish()
    }

    /// Checks a test body.
    pub(super) fn check_test(
        prog: &'p Program,
        sigs: &'p [FnSig],
        m: ModId,
        body: &Block,
        open_item_rows: bool,
    ) -> Typed {
        let mut me = Self::new(prog, sigs, m);
        me.open_item_rows = open_item_rows;
        me.bodies = 1;
        me.jumps.push(Jump::Function);
        let _ = me.block(body);
        me.finish()
    }

    /// The value `v` leaves the function.
    fn finish_return(&mut self, v: &Val, span: Span) {
        let ret = self.ret_ty.clone();
        if !matches!(ret, Ty::Unit) {
            self.unify(&ret, &v.ty, span);
        }
    }

    fn finish(mut self) -> Typed {
        self.check_int_lits();
        self.check_late_ops();
        self.rec.settle(&self.inf);
        // A diagnostic is in the unit of the body.
        let unit = self.prog.mods[self.module].unit;
        for d in &mut self.diags {
            d.unit = unit;
        }
        Typed {
            rec: self.rec,
            diags: self.diags,
        }
    }

    /// Reports W0102 for an integer literal that does not fit the type that
    /// the body infers for it. A literal with no other type is an `i64`.
    fn check_int_lits(&mut self) {
        let lits = std::mem::take(&mut self.int_lits);
        let mut seen = BTreeSet::new();
        for (n, neg, ty, span) in lits {
            let Ty::Int(it) = self.inf.resolve(&ty) else {
                continue;
            };
            if !seen.insert((span.lo, span.hi)) {
                continue;
            }
            let (min, max) = it.range();
            let value = if neg { -i128::from(n) } else { i128::from(n) };
            if value < min || value > max {
                let shown = if neg { format!("-{n}") } else { n.to_string() };
                self.err(
                    Code::W0102,
                    format!("`{shown}` does not fit in `{}`", it.name()),
                    span,
                );
            }
        }
    }

    /// Checks each operator with an operand type that was not known where the
    /// operator is, such as `a < b` in `|a, b| a < b`.
    fn check_late_ops(&mut self) {
        let mut seen = BTreeSet::new();
        for (op, ty, span) in std::mem::take(&mut self.late_ops) {
            // Two passes over a loop body give the same operator two times.
            if seen.insert((span.lo, span.hi, op.text())) {
                let ty = self.deref_ty(&ty);
                self.check_operands(op, &ty, span);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Diagnostics and unification
    // -----------------------------------------------------------------------

    fn err(&mut self, code: Code, msg: impl Into<String>, span: Span) {
        self.diags.push(Diagnostic::error(code, msg, span));
    }

    fn show(&self, t: &Ty) -> String {
        Display {
            ty: &self.inf.resolve(t),
            names: self.prog.adts.as_slice(),
        }
        .to_string()
    }

    fn unify(&mut self, a: &Ty, b: &Ty, span: Span) {
        let mut joins = Vec::new();
        self.fn_joins(a, b, &mut joins, (0, false));
        if !self.inf.unify(a, b) {
            let (x, y) = (self.show(a), self.show(b));
            self.err(
                Code::W0102,
                format!("type mismatch: expected `{x}`, found `{y}`"),
                span,
            );
            return;
        }
        // A type variable of a function type that gets another function
        // value, as the element of a `Vec` does: it can be each of them.
        for FnJoin {
            var: v,
            old,
            new,
            row,
        } in joins
        {
            let a = (
                FnInfo {
                    summary: old.summary,
                    item: old.item,
                    param: None,
                },
                old.effects.clone(),
            );
            let b = (
                FnInfo {
                    summary: new.summary,
                    item: new.item,
                    param: None,
                },
                new.effects.clone(),
            );
            let known = old.summary.is_some() || old.item.is_some();
            let info = if known && !self.fn_covers(&old, &new) {
                self.join_fn(&a, &b)
            } else {
                a.0
            };
            self.inf.rebind_fn(
                v,
                Arc::new(FnTy {
                    summary: info.summary,
                    item: info.item,
                    effects: if row {
                        join_rows(&old, &new)
                    } else {
                        old.effects.clone()
                    },
                    ..(*old).clone()
                }),
            );
        }
    }

    /// Finds the type variables in `a` and `b` that are bound to a function
    /// type where the other type has a function type with another function
    /// value.
    ///
    /// The value of `b` goes to the place of `a`: a function type of `a` gets
    /// the row of `b` too. With `both` (behind a reference, in a value that
    /// can be shared) a later store through one of them reaches the other,
    /// so a function type of `b` gets the row of `a`.
    fn fn_joins(&self, a: &Ty, b: &Ty, out: &mut Vec<FnJoin>, (depth, both): (usize, bool)) {
        if depth > 16 {
            return;
        }
        let (sa, sb) = (self.inf.shallow(a), self.inf.shallow(b));
        if let (Ty::Fn(fa), Ty::Fn(fb)) = (&sa, &sb) {
            for (var_side, other, goes) in [(a, fb, true), (b, fa, both)] {
                if let Some((var, old)) = self.inf.bound_fn(var_side) {
                    let known = old.summary.is_some() || old.item.is_some();
                    let row = goes && !row_covers(&old, other);
                    if row || (known && !self.fn_covers(&old, other)) {
                        out.push(FnJoin {
                            var,
                            old,
                            new: Arc::clone(other),
                            row,
                        });
                    }
                }
            }
            return;
        }
        match (&sa, &sb) {
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                for (x, y) in xs.iter().zip(ys) {
                    self.fn_joins(x, y, out, (depth + 1, both));
                }
            }
            (Ty::Adt(_, xs), Ty::Adt(_, ys)) => {
                for (x, y) in xs.iter().zip(ys) {
                    self.fn_joins(x, y, out, (depth + 1, true));
                }
            }
            (Ty::Ref(x), Ty::Ref(y)) | (Ty::Slice(x), Ty::Slice(y)) => {
                self.fn_joins(x, y, out, (depth + 1, true));
            }
            (Ty::Array(x, _), Ty::Array(y, _)) => self.fn_joins(x, y, out, (depth + 1, both)),
            _ => {}
        }
    }

    /// Returns true if function type `a` stands for each function value that
    /// `b` can be.
    fn fn_covers(&self, a: &FnTy, b: &FnTy) -> bool {
        if (a.summary, a.item) == (b.summary, b.item) {
            return true;
        }
        let Some(sa) = a.summary else {
            return false;
        };
        let Some(sum) = self.closures.get(sa) else {
            return false;
        };
        match (b.summary, b.item) {
            (Some(sb), _) => self.closures.get(sb).is_some_and(|o| {
                !o.members.is_empty() && o.members.iter().all(|x| sum.members.contains(x))
            }),
            (None, Some(f)) => sum.items.contains(&f),
            (None, None) => false,
        }
    }

    // -----------------------------------------------------------------------
    // Function values
    // -----------------------------------------------------------------------

    /// Returns what the function value `v` can be.
    fn fn_info(&self, v: &Val) -> FnInfo {
        let fty = match self.inf.shallow(&v.ty) {
            Ty::Fn(f) => Some(f),
            _ => None,
        };
        FnInfo {
            summary: v.summary.or_else(|| fty.as_ref().and_then(|f| f.summary)),
            item: v.item.or_else(|| fty.as_ref().and_then(|f| f.item)),
            param: v.fn_param,
        }
    }

    /// Returns what the function value in local `l` can be.
    fn local_fn_info(&self, l: usize) -> FnInfo {
        let loc = &self.locals[l];
        let fty = match self.inf.shallow(&loc.ty) {
            Ty::Fn(f) => Some(f),
            _ => None,
        };
        FnInfo {
            summary: loc.summary.or_else(|| fty.as_ref().and_then(|f| f.summary)),
            item: fty.as_ref().and_then(|f| f.item),
            param: loc.fn_param,
        }
    }

    /// Adds a new summary and returns its index.
    fn new_summary(&mut self, s: Lite) -> usize {
        self.closures.push(s);
        self.closures.len() - 1
    }

    /// Adds what a call of the function value `x` does to `m`.
    fn add_fn(&self, m: &mut Lite, x: &FnInfo) {
        if let Some(s) = x.summary {
            if let Some(o) = self.closures.get(s) {
                m.union(o);
            }
        } else if let Some(f) = x.item {
            m.items.insert(f);
        }
    }

    /// Joins two function values: a call of the result can call either.
    fn join_fn(&mut self, a: &RowFn, b: &RowFn) -> FnInfo {
        if a.0 == b.0 {
            return a.0.clone();
        }
        let mut m = Lite::default();
        self.add_fn(&mut m, &a.0);
        self.add_fn(&mut m, &b.0);
        FnInfo {
            summary: Some(self.new_summary(m)),
            ..FnInfo::default()
        }
    }

    /// The value of either `a` or `b`: the function values in them join.
    fn join_val(&mut self, a: &Val, b: &Val) -> Val {
        if let (Ty::Fn(fa), Ty::Fn(fb)) = (self.inf.shallow(&a.ty), self.inf.shallow(&b.ty)) {
            let ia = (self.fn_info(a), fa.effects.clone());
            let ib = (self.fn_info(b), fb.effects.clone());
            let info = self.join_fn(&ia, &ib);
            return Val {
                ty: self.open_fn(FnTy {
                    summary: info.summary,
                    item: info.item,
                    effects: join_rows(&fa, &fb),
                    ..(*fa).clone()
                }),
                summary: info.summary,
                item: info.item,
                fn_param: info.param,
                parts: None,
            };
        }
        let parts = match (&a.parts, &b.parts) {
            (Some(pa), Some(pb)) if pa.len() == pb.len() => {
                let mut out = Vec::new();
                for (x, y) in pa.iter().zip(pb) {
                    out.push(self.join_val(x, y));
                }
                Some(out)
            }
            _ => None,
        };
        let ty = if self.has_fn(&a.ty) || self.has_fn(&b.ty) {
            self.join_ty(&a.ty, &b.ty)
        } else {
            a.ty.clone()
        };
        Val {
            ty,
            parts,
            ..Val::default()
        }
    }

    /// Joins the function values inside two types of the same shape.
    fn join_ty(&mut self, a: &Ty, b: &Ty) -> Ty {
        match (self.inf.shallow(a), self.inf.shallow(b)) {
            (Ty::Fn(fa), Ty::Fn(fb)) => {
                let ia = FnInfo {
                    summary: fa.summary,
                    item: fa.item,
                    param: None,
                };
                let ib = FnInfo {
                    summary: fb.summary,
                    item: fb.item,
                    param: None,
                };
                let info = self.join_fn(&(ia, fa.effects.clone()), &(ib, fb.effects.clone()));
                self.open_fn(FnTy {
                    summary: info.summary,
                    item: info.item,
                    effects: join_rows(&fa, &fb),
                    ..(*fa).clone()
                })
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) if xs.len() == ys.len() => Ty::Tuple(
                xs.iter()
                    .zip(&ys)
                    .map(|(x, y)| self.join_ty(x, y))
                    .collect(),
            ),
            (Ty::Adt(i, xs), Ty::Adt(j, ys)) if i == j && xs.len() == ys.len() => Ty::Adt(
                i,
                xs.iter()
                    .zip(&ys)
                    .map(|(x, y)| self.join_ty(x, y))
                    .collect(),
            ),
            (Ty::Ref(x), Ty::Ref(y)) => Ty::Ref(Box::new(self.join_ty(&x, &y))),
            _ => a.clone(),
        }
    }

    // -----------------------------------------------------------------------
    // Locals and frames
    // -----------------------------------------------------------------------

    fn lookup_local(&self, name: &str) -> Option<usize> {
        self.scope.get(name).and_then(|ls| ls.last().copied())
    }

    /// Function type `f` as a bound type variable.
    ///
    /// A place of a local can get another function value later. The variable
    /// is one type for each use of the place, so the row of the type can
    /// grow then ([`Tc::unify`]).
    fn open_fn(&mut self, f: FnTy) -> Ty {
        let v = self.inf.fresh();
        self.inf.unify(&v, &Ty::Fn(Arc::new(f)));
        v
    }

    /// Type `t` with each function type in it as a bound type variable
    /// ([`Tc::open_fn`]). A type variable in `t` stays: it is the type of
    /// another place too.
    fn open_fns(&mut self, t: &Ty) -> Ty {
        match t {
            Ty::Fn(f) => self.open_fn((**f).clone()),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| self.open_fns(t)).collect()),
            Ty::Adt(i, ts) => Ty::Adt(*i, ts.iter().map(|t| self.open_fns(t)).collect()),
            Ty::Array(t, n) => Ty::Array(Box::new(self.open_fns(t)), *n),
            Ty::Ref(t) => Ty::Ref(Box::new(self.open_fns(t))),
            Ty::Slice(t) => Ty::Slice(Box::new(self.open_fns(t))),
            _ => t.clone(),
        }
    }

    fn new_local(&mut self, name: &str, ty: Ty) -> usize {
        let ty = self.open_fns(&ty);
        let var = VarId(self.vars);
        self.vars = self.vars.saturating_add(1);
        self.locals.push(Local {
            name: name.into(),
            var,
            ty,
            summary: None,
            fn_param: None,
            cont: None,
            bound: false,
        });
        let l = self.locals.len() - 1;
        if let Some(top) = self.frames.last_mut() {
            top.push((name.into(), l));
        }
        self.scope.entry(name.into()).or_default().push(l);
        l
    }

    /// Gives a local the value `v`.
    fn assign_local(&mut self, l: usize, v: &Val) {
        let info = self.fn_info(v);
        self.assign_known(l, v, info);
    }

    /// [`Tc::assign_local`] with what the function value of `v` can be
    /// (`info`): the type of `v` can have more values, if it joined the type
    /// of the local.
    fn assign_known(&mut self, l: usize, v: &Val, info: FnInfo) {
        // A function value. A new value of the local joins the old one: a
        // later call can call either.
        if let Ty::Fn(fty) = self.inf.shallow(&self.locals[l].ty) {
            let row = match self.inf.shallow(&v.ty) {
                Ty::Fn(f) => f.effects.clone(),
                _ => None,
            };
            let new = (info, row);
            let info = if self.locals[l].bound {
                let old = (self.local_fn_info(l), fty.effects.clone());
                self.join_fn(&old, &new)
            } else {
                new.0
            };
            self.locals[l].summary = info.summary;
            self.locals[l].fn_param = info.param;
        }
        self.locals[l].bound = true;
    }

    fn push_frame(&mut self) {
        self.frames.push(Vec::new());
    }

    fn pop_frame(&mut self) {
        let Some(f) = self.frames.pop() else { return };
        for (name, _) in f.iter().rev() {
            self.drop_name(name);
        }
    }

    fn drop_name(&mut self, name: &str) {
        if let Some(ls) = self.scope.get_mut(name) {
            ls.pop();
            if ls.is_empty() {
                self.scope.remove(name);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Loops
    // -----------------------------------------------------------------------

    /// Checks a loop body with `pass`. As in the old lowering, a pass that
    /// changes what a function value of an outer local can be runs again:
    /// the next pass sees the join of the values. The tables and the
    /// diagnostics keep the last pass.
    fn lower_loop(&mut self, pass: &mut dyn FnMut(&mut Self)) {
        let outer = self.locals.len();
        let mut passes = 0;
        loop {
            let head: Vec<Local> = self.locals[..outer].to_vec();
            let frames: Vec<usize> = self.frames.iter().map(Vec::len).collect();
            let (diags, lits, live) = (self.diags.len(), self.int_lits.len(), self.live);
            let late_ops = self.late_ops.len();
            let (jumps, loops) = (self.jumps.clone(), self.loops.clone());
            let shapes: Vec<Ty> = (0..outer).map(|l| self.shape(&self.locals[l].ty)).collect();
            // The keys now: the pass can change the function type of a local.
            let keys: Vec<_> = (0..outer)
                .map(|l| Self::fn_key(&self.local_fn_info(l)))
                .collect();
            pass(self);
            passes += 1;
            // A type of an outer local that the pass makes more known: the
            // old lowering runs the pass again, as the references of the
            // local change. The decisions of the next pass see the type.
            let resolved = (0..outer).any(|l| self.shape(&self.locals[l].ty) != shapes[l]);
            let changed: Vec<usize> = (0..outer)
                .filter(|&l| keys[l] != Self::fn_key(&self.local_fn_info(l)))
                .collect();
            if (changed.is_empty() && !resolved) || passes >= LOOP_PASSES {
                return;
            }
            // Rewind: the next pass starts at the head again.
            self.rec.next_pass();
            self.diags.truncate(diags);
            self.int_lits.truncate(lits);
            self.late_ops.truncate(late_ops);
            self.live = live;
            self.jumps = jumps;
            self.loops = loops;
            self.restore_frames(&frames);
            self.locals.truncate(outer);
            for (l, h) in head.into_iter().enumerate() {
                self.locals[l] = h;
            }
            for l in changed {
                let s = self.new_summary(Lite::default());
                self.locals[l].summary = Some(s);
            }
        }
    }

    /// The type `t` as it is known now, with no function values in it.
    fn shape(&self, t: &Ty) -> Ty {
        fn strip(t: &Ty) -> Ty {
            match t {
                Ty::Fn(f) => Ty::Fn(Arc::new(FnTy {
                    params: f.params.iter().map(strip).collect(),
                    ret: strip(&f.ret),
                    effects: f.effects.clone(),
                    summary: None,
                    item: None,
                })),
                Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(strip).collect()),
                Ty::Adt(a, ts) => Ty::Adt(*a, ts.iter().map(strip).collect()),
                Ty::Ref(x) => Ty::Ref(Box::new(strip(x))),
                Ty::Slice(x) => Ty::Slice(Box::new(strip(x))),
                Ty::Array(x, n) => Ty::Array(Box::new(strip(x)), *n),
                Ty::Cont(a, b) => Ty::Cont(Box::new(strip(a)), Box::new(strip(b))),
                t => t.clone(),
            }
        }
        strip(&self.inf.deep(t))
    }

    /// The part of a function value that decides a call: one function item,
    /// another value, or no value.
    const fn fn_key(x: &FnInfo) -> u8 {
        match (x.summary, x.item, x.param) {
            (None, None, None) => 0,
            (None, Some(_), None) => 1,
            _ => 2,
        }
    }

    /// Closes the frames that a pass opened, and removes the names that it
    /// added to the open frames.
    fn restore_frames(&mut self, names: &[usize]) {
        while self.frames.len() > names.len() {
            if let Some(f) = self.frames.pop() {
                for (name, _) in f.iter().rev() {
                    self.drop_name(name);
                }
            }
        }
        for i in 0..self.frames.len() {
            let n = names.get(i).copied().unwrap_or(0);
            let from = n.min(self.frames[i].len());
            let gone: Vec<(String, usize)> = self.frames[i].drain(from..).collect();
            for (name, _) in gone.iter().rev() {
                self.drop_name(name);
            }
        }
    }

    // -----------------------------------------------------------------------
    // Type properties
    // -----------------------------------------------------------------------

    /// Returns true if property `p` (`Fns` or `NotCopy`) holds for a value of
    /// type `t`.
    fn ty_has(&self, t: &Ty, p: Prop) -> bool {
        match self.inf.shallow(t) {
            Ty::Adt(a, args) => self.prog.props().get(a, p).is_some_and(|x| {
                x.always
                    || x.params
                        .iter()
                        .any(|&j| args.get(j).is_some_and(|y| self.ty_has(y, p)))
            }),
            Ty::Tuple(ts) => ts.iter().any(|x| self.ty_has(x, p)),
            Ty::Array(x, _) => p == Prop::NotCopy || self.ty_has(&x, p),
            Ty::Ref(x) => match p {
                Prop::Refs => true,
                Prop::Fns | Prop::Nonportable => self.ty_has(&x, p),
                _ => false,
            },
            Ty::Slice(x) => match p {
                Prop::Refs | Prop::NotCopy => true,
                Prop::Fns | Prop::Nonportable => self.ty_has(&x, p),
                _ => false,
            },
            Ty::Fn(f) => match p {
                Prop::Fns => true,
                Prop::NotCopy => f
                    .summary
                    .is_some_and(|s| self.closures.get(s).is_some_and(|x| x.literal)),
                _ => false,
            },
            Ty::Param(_) | Ty::Cont(..) => p == Prop::NotCopy,
            Ty::Scope => matches!(p, Prop::Nonportable | Prop::Resource),
            _ => false,
        }
    }

    /// Returns true if a type can hold a function value.
    fn has_fn(&self, t: &Ty) -> bool {
        self.ty_has(t, Prop::Fns)
    }

    /// Plain data is copied, not moved.
    fn is_copy(&self, t: &Ty) -> bool {
        !self.ty_has(t, Prop::NotCopy)
    }

    /// Scalars: integers, `bool`, unit, `String` and `Duration`. A loop or a
    /// match binds a scalar by value and other values by reference.
    fn is_scalar(&self, t: &Ty) -> bool {
        match self.inf.shallow(t) {
            Ty::Int(_) | Ty::IntVar(_) | Ty::Bool | Ty::Unit => true,
            Ty::Adt(a, _) => Some(a) == self.b.string || Some(a) == self.b.duration,
            _ => false,
        }
    }

    fn deref_ty(&self, t: &Ty) -> Ty {
        match self.inf.shallow(t) {
            Ty::Ref(inner) => self.deref_ty(&inner),
            t => t,
        }
    }

    /// The number of references that [`Tc::deref_ty`] follows in `t` now.
    fn ref_depth(&self, t: &Ty) -> usize {
        let mut n = 0;
        let mut t = self.inf.peek(t);
        while let Ty::Ref(inner) = t {
            n += 1;
            t = self.inf.peek(&inner);
        }
        n
    }

    // -----------------------------------------------------------------------
    // The recorder
    // -----------------------------------------------------------------------

    /// Records the dereferences of the value of expression `e`: the
    /// dereference of its place that the pass found, then `refs` more.
    fn rec_adjust(&mut self, e: ast::ExprId, refs: usize) {
        let mut steps: Vec<super::DerefKind> = self.rec.take_base(e).into_iter().collect();
        steps.extend(std::iter::repeat_n(super::DerefKind::Ref, refs));
        self.rec.adjust(e, steps);
    }

    /// Records that an operator or a condition follows the references of the
    /// value of expression `e`, of type `t`.
    fn rec_peel(&mut self, e: ast::ExprId, t: &Ty) {
        let n = self.ref_depth(t);
        self.rec_adjust(e, n);
    }

    /// Records the use of local `l` at name expression `e`.
    fn rec_local(&mut self, e: &Expr, l: usize, through: bool) {
        let (var, ty) = (self.locals[l].var, self.locals[l].ty.clone());
        self.rec.res(e.id, super::record::RawRes::Local(var));
        self.rec.expr_ty(e.id, &ty);
        if through {
            self.rec.base_deref = Some(e.id);
        }
    }

    /// Records a binding of local `l`.
    fn rec_bind(&mut self, b: super::Binder, l: usize) {
        let local = &self.locals[l];
        self.rec.bind(b, local.var, &local.name, &local.ty);
    }
}

/// A `u32` index.
fn idx(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// The span of the value of a block: its last statement.
fn block_tail(b: &Block) -> Span {
    match b.stmts.last() {
        Some(Stmt {
            kind: StmtKind::Expr(e),
            ..
        }) => expr_tail(e),
        Some(s) => s.span,
        None => b.span,
    }
}

/// The span of the value of an expression: the last statement of a block.
fn expr_tail(e: &Expr) -> Span {
    match &e.kind {
        ExprKind::Block(b) => block_tail(b),
        _ => e.span,
    }
}

/// Checks each body of `a` with the type pass, in the order of
/// [`crate::Analysis::bodies`]: the functions, then the tests.
///
/// With `open_item_rows`, the type of a function item with no stated effects
/// as a value has no row: its row is not known yet.
pub fn check_bodies(
    prog: &Program,
    sigs: &[FnSig],
    funcs: &[Option<FnId>],
    open_item_rows: bool,
) -> Vec<Typed> {
    let mut out = Vec::new();
    let mut tests = prog.tests.iter();
    for f in funcs {
        let typed = match f {
            Some(f) => Tc::check_fn(prog, sigs, *f, open_item_rows),
            None => match tests.next() {
                Some(t) => Tc::check_test(prog, sigs, t.module, &t.body, open_item_rows),
                None => continue,
            },
        };
        out.push(typed);
    }
    out
}

/// A type variable that is bound to a function type and gets another function
/// value ([`Tc::fn_joins`]).
struct FnJoin {
    /// The variable.
    var: u32,
    /// Its function type.
    old: Arc<FnTy>,
    /// The type of the other value.
    new: Arc<FnTy>,
    /// The variable gets the row of the other value too.
    row: bool,
}

/// The row of a value that is of function type `a` or of `b`: each effect of
/// the two rows, or no row if one of them has none.
fn join_rows(a: &FnTy, b: &FnTy) -> Option<Vec<String>> {
    let (Some(x), Some(y)) = (&a.effects, &b.effects) else {
        return None;
    };
    let all: std::collections::BTreeSet<&String> = x.iter().chain(y).collect();
    Some(all.into_iter().cloned().collect())
}

/// Returns true if the row of function type `a` has each effect of the row
/// of `b`.
fn row_covers(a: &FnTy, b: &FnTy) -> bool {
    match (&a.effects, &b.effects) {
        (None, _) => true,
        (Some(_), None) => false,
        (Some(x), Some(y)) => y.iter().all(|e| x.contains(e)),
    }
}

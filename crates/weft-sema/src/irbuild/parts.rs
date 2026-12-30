//! The types of the parts of a place and the function items that a program
//! uses as values, for the value flow of [`super::values`].
//!
//! The value flow keeps the properties of a whole local. A part of a local
//! can have fewer of them: in `p: (T, fn())` with a linear `T`, the part
//! `p.1` is no linear value if no closure in `p` is linear. So a read of a
//! part gets the properties of the type of the part, and for a part that can
//! hold a function value also the properties of the closures of the local.

use std::collections::BTreeSet;

use weft_ir::{
    Callee, Const, DerefKind, FnId, IterSource, Operand, Program, Proj, Rvalue, StmtKind, TermKind,
    Ty, TyId, TyTable,
};

use crate::thir::ValueProps;

/// The value properties of type `t`.
pub(super) fn type_props(tys: &TyTable, t: TyId) -> ValueProps {
    let p = crate::props::ir_props(tys, t);
    ValueProps {
        linear: p.linear,
        no_on_abort: p.linear && !p.on_abort,
        once: p.once,
        nonportable: p.nonportable,
    }
}

/// True if a value of type `t` can hold a function value: a part has a
/// function type or a type parameter.
pub(super) fn can_hold_fns(tys: &TyTable, t: TyId) -> bool {
    crate::props::ir_has_fns(tys, t) || tys.mentions_param(t)
}

/// The properties of `a` that are also in `mask`.
pub(super) const fn meet(a: ValueProps, mask: ValueProps) -> ValueProps {
    ValueProps {
        linear: a.linear && mask.linear,
        no_on_abort: a.no_on_abort && mask.no_on_abort,
        once: a.once && mask.once,
        nonportable: a.nonportable && mask.nonportable,
    }
}

/// Joins `o` into `a`.
pub(super) const fn add(a: &mut ValueProps, o: ValueProps) {
    a.linear |= o.linear;
    a.no_on_abort |= o.no_on_abort;
    a.once |= o.once;
    a.nonportable |= o.nonportable;
}

/// The type of the part `proj` of a local of type `t`. `None` if the
/// projections leave a payload with no type of its own, a field of a closure
/// environment, or a field whose type needs a substitution of a type
/// argument: the caller then uses the properties of the whole local.
pub(super) fn part_ty(tys: &TyTable, t: TyId, proj: &[Proj]) -> Option<TyId> {
    let mut t = t;
    let mut variant: Option<usize> = None;
    for pr in proj {
        let ty = tys.try_get(t)?;
        if variant.is_some() && !matches!(pr, Proj::Field(_)) {
            return None;
        }
        match (pr, ty) {
            (Proj::Deref(DerefKind::Ref), Ty::Ref(x))
            | (Proj::Index(_) | Proj::Elems, Ty::Array(x, _) | Ty::Slice(x)) => t = *x,
            (Proj::Deref(DerefKind::Box | DerefKind::Rc), Ty::Adt(_, args)) if args.len() == 1 => {
                t = args[0];
            }
            (Proj::Variant(v), Ty::Adt(..)) => variant = Some(v.index()),
            (Proj::Field(k), Ty::Tuple(ts)) if variant.is_none() => t = *ts.get(k.index())?,
            (Proj::Field(k), Ty::Adt(a, args)) => {
                let d = tys.adts().get(a.index())?;
                let ft = match (&d.kind, variant) {
                    (weft_ir::ty::AdtKind::Struct(fs), None) => fs.get(k.index()).map(|f| f.ty),
                    (weft_ir::ty::AdtKind::Enum(vs), Some(v)) => {
                        vs.get(v).and_then(|x| x.fields.get(k.index())).copied()
                    }
                    _ => None,
                }?;
                t = match tys.try_get(ft)? {
                    Ty::Param(j) => *args.get(*j as usize)?,
                    _ if !tys.mentions_param(ft) => ft,
                    _ => return None,
                };
                variant = None;
            }
            (Proj::Index(_) | Proj::Elems, Ty::Adt(..)) => match tys.lang(t) {
                Some((weft_ir::ty::Lang::Vec, [x])) => t = *x,
                _ => return None,
            },
            _ => return None,
        }
    }
    variant.is_none().then_some(t)
}

/// The function items that program `p` uses as values (a constant
/// operand), not only as the callee of a call. A caller of such a value can
/// be a call that the value flow does not see.
pub(super) fn fn_values(p: &Program) -> BTreeSet<FnId> {
    let mut out = BTreeSet::new();
    let mut see = |op: &Operand| {
        if let Operand::Const(Const::Fn(g, _)) = op {
            out.insert(*g);
        }
    };
    for body in &p.bodies {
        for blk in &body.blocks {
            for st in &blk.stmts {
                let StmtKind::Assign(_, rv) = &st.kind else {
                    continue;
                };
                match rv {
                    Rvalue::Use(a) | Rvalue::Unary(_, _, a) => see(a),
                    Rvalue::Binary(_, _, a, b) | Rvalue::Iter(IterSource::Range(a, b)) => {
                        see(a);
                        see(b);
                    }
                    Rvalue::Aggregate(_, ops) | Rvalue::Concat(ops) => {
                        ops.iter().for_each(&mut see);
                    }
                    _ => {}
                }
            }
            match &blk.term.kind {
                TermKind::Switch { on, .. } => see(on),
                TermKind::Call { callee, args, .. } => {
                    if let Callee::Value(v) = callee {
                        see(v);
                    }
                    args.iter().for_each(&mut see);
                }
                TermKind::Perform { args, .. } => args.iter().for_each(&mut see),
                TermKind::Resume { arg, .. } => see(arg),
                TermKind::Spawn { scope, task, .. } => {
                    see(scope);
                    see(task);
                }
                TermKind::Join { task, .. } | TermKind::Detach { task, .. } => see(task),
                TermKind::Fork { branches, .. } => branches.iter().for_each(&mut see),
                TermKind::Assert { cond, .. } => see(cond),
                _ => {}
            }
        }
    }
    out
}

/// The function items of program `p` that the runtime can call: the
/// `on abort` function of a type.
pub(super) fn runtime_fns(p: &Program, tys: &TyTable) -> BTreeSet<FnId> {
    let names: BTreeSet<&str> = tys
        .adts()
        .iter()
        .filter_map(|d| d.on_abort.as_deref())
        .collect();
    p.fns
        .iter()
        .enumerate()
        .filter(|(_, d)| {
            names.contains(d.name.as_str())
                || names.iter().any(|n| d.name.rsplit("::").next() == Some(*n))
        })
        .map(|(i, _)| FnId(super::id_of(i)))
        .collect()
}

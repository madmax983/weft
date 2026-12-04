//! # L2-K. The verified fact kernel at a B1 call
//!
//! Track P stage P2, part 2. The `Main` node of a call gets its facts from
//! two kinds of verified rules of `crates/weft-verified/src/factgen.rs`:
//! the `read` (or `mention`) fragment of each operand, and `call_main`,
//! which puts the summary parts after σ into `reads_at`, `mutates_at` and
//! `lends_mut`. The L2 theorem (`dataflow_link.rs`) reads the facts of a
//! B1 `Call` as `uses` (each argument) and `invalidated_at` (the call rule:
//! rule 3 from the group of a mutable argument).
//!
//! This file proves that the two agree on a B1 call
//! (`thm_call_kernel_b1`). It takes the B1 instance of the inputs of the
//! kernel: each argument is a reference variable `v`, so the access of its
//! operand has the variables `[v]`; and the callee changes all that it
//! reaches from a mutable argument, so the part `muts` after σ is the group
//! place of each mutable argument (`b1_changed`), with no other part. Then:
//!
//! * the uses of the node are the B1 `uses` of the call;
//! * the node invalidates a reference with the first and the fourth
//!   `invalidated_at` rule of `spec/weft.dl` (`spec_kills` of the kernel)
//!   exactly where the link definition `invalidated_at` holds.
//!
//! For B1+ (`Free { x }`, track P stage P5), `thm_free_kernel_b1` proves the
//! same for the kernel `end` of the variables of a local: the free rule of
//! `invalidated_at` on its facts is the L2-free `invalidated_at`.
//!
//! The proof uses only the spec functions that state the postconditions of
//! `read` and `call_main`. The instance of the inputs is a hypothesis about
//! the analysis (σ and the summaries), not a lemma: the kernel does not
//! compute σ.

use vstd::prelude::*;
use crate::factgen::{spec_call_mutates, spec_call_lends, spec_kills, spec_any_inv, lemma_call_kills, spec_end_scope, spec_end_unwound, spec_frees, lemma_end_frees};
use crate::model::{Instr, Group, Var, Local, Ret, strict_child};
use crate::dataflow_link::{gsteps, grp_invalidates, uses, invalidated_at, call_invalidates, arg_uses, fits, lemma_grp_invalidates};
use crate::places::{Step, spec_invalidates};

verus! {

/// The place of a group: its root and the weft path of its labels
/// (`gsteps`).
pub open spec fn gplace(g: Group) -> (Local, Seq<Step>) {
    (g.root, gsteps(g.path))
}

/// Rule 3 on the places of the link: the same root, then
/// `spec_invalidates` (`strict_prefix` and `crosses_unstable` of
/// `spec/weft.dl`).
pub open spec fn pinv(m: (Local, Seq<Step>), p: (Local, Seq<Step>)) -> bool {
    m.0 == p.0 && spec_invalidates(m.1, p.1)
}

/// `pinv` as a spec function value, for `spec_kills`.
pub open spec fn pinv_fn() -> spec_fn((Local, Seq<Step>), (Local, Seq<Step>)) -> bool {
    |m: (Local, Seq<Step>), p: (Local, Seq<Step>)| pinv(m, p)
}

/// The part `muts` of a B1 callee after σ: the group place of each mutable
/// argument, in the order of the arguments.
pub open spec fn b1_changed(g: Map<Var, Group>, args: Seq<(Var, bool)>) -> Seq<(Local, Seq<Step>)>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        b1_changed(g, args.drop_last()) + if args.last().1 {
            seq![gplace(g[args.last().0])]
        } else {
            Seq::empty()
        }
    }
}

/// The uses of the operands of a B1 call: the `read` fragment of argument
/// `k` has the uses `[args[k].0]` (the variables of its access), and the
/// node has the uses of each operand, in order.
pub open spec fn b1_arg_uses(args: Seq<(Var, bool)>) -> Seq<Var>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        b1_arg_uses(args.drop_last()) + seq![args.last().0]
    }
}

/// `pinv` on group places is `grp_invalidates`.
pub proof fn lemma_pinv_grp(m: Group, p: Group)
    ensures
        pinv(gplace(m), gplace(p)) == grp_invalidates(m, p),
{
}

/// The uses of the operands are the B1 argument uses.
pub proof fn lemma_b1_arg_uses(args: Seq<(Var, bool)>, v: Var)
    ensures
        b1_arg_uses(args).contains(v) == arg_uses(args, v),
    decreases args.len(),
{
    if args.len() > 0 {
        let init = args.drop_last();
        lemma_b1_arg_uses(init, v);
        let s = b1_arg_uses(init) + seq![args.last().0];
        assert(b1_arg_uses(args) == s);
        if s.contains(v) {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == v;
            if i < b1_arg_uses(init).len() {
                assert(b1_arg_uses(init).contains(v));
                let k = choose|k: int| 0 <= k < init.len() && #[trigger] init[k].0 == v;
                assert(args[k] == init[k]);
            } else {
                assert(args[args.len() - 1].0 == v);
            }
        }
        if arg_uses(args, v) {
            let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            if k < init.len() {
                assert(init[k] == args[k]);
                assert(arg_uses(init, v));
                let i = choose|i: int| 0 <= i < b1_arg_uses(init).len() && b1_arg_uses(init)[i] == v;
                assert(s[i] == v);
            } else {
                assert(s[s.len() - 1] == v);
            }
        }
    }
}

/// The part `muts` of a B1 callee invalidates a reference to `p` exactly
/// where the group place of some mutable argument does.
pub proof fn lemma_b1_changed(g: Map<Var, Group>, args: Seq<(Var, bool)>, p: (Local, Seq<Step>))
    ensures
        spec_any_inv(b1_changed(g, args), p, pinv_fn()) == (exists|k: int|
            0 <= k < args.len() && args[k].1 && #[trigger] pinv(gplace(g[args[k].0]), p)),
    decreases args.len(),
{
    if args.len() > 0 {
        let init = args.drop_last();
        let last = args.last();
        lemma_b1_changed(g, init, p);
        let tail: Seq<(Local, Seq<Step>)> = if last.1 {
            seq![gplace(g[last.0])]
        } else {
            Seq::empty()
        };
        assert(b1_changed(g, args) == b1_changed(g, init) + tail);
        crate::factgen::lemma_any_inv_concat(b1_changed(g, init), tail, p, pinv_fn());
        if spec_any_inv(tail, p, pinv_fn()) {
            let j = choose|j: int| 0 <= j < tail.len() && #[trigger] pinv_fn()(tail[j], p);
            assert(tail[j] == gplace(g[args[args.len() - 1].0]));
            assert(pinv(gplace(g[args[args.len() - 1].0]), p));
        }
        if spec_any_inv(b1_changed(g, init), p, pinv_fn()) {
            let k = choose|k: int| 0 <= k < init.len() && init[k].1 && #[trigger] pinv(gplace(g[init[k].0]), p);
            assert(args[k] == init[k]);
        }
        if exists|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] pinv(gplace(g[args[k].0]), p) {
            let k = choose|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] pinv(gplace(g[args[k].0]), p);
            if k < init.len() {
                assert(init[k] == args[k]);
                assert(pinv(gplace(g[init[k].0]), p));
            } else {
                assert(tail[0] == gplace(g[last.0]));
                assert(pinv_fn()(tail[0], p));
            }
        }
    }
}

/// **The kernel facts of a B1 call are the facts of L2.** Let the inputs of
/// the kernel at the `Main` node of `Call { args, ret }` be the B1 instance:
/// the `read` uses of each argument (`b1_arg_uses`), and for `call_main`
/// the part `muts` of `b1_changed` with no other part. Then the node uses
/// `v` exactly when L2 says that the call uses `v`, and the kernel facts
/// invalidate `v` (`spec_kills`, with the place of the group of `v`)
/// exactly when L2 says `invalidated_at(v, n)`.
pub proof fn thm_call_kernel_b1(g: Map<Var, Group>, args: Seq<(Var, bool)>, ret: Option<Ret>, v: Var)
    ensures
        b1_arg_uses(args).contains(v) == uses(Instr::Call { args, ret }, v),
        spec_kills(
            spec_call_mutates(Seq::empty(), b1_changed(g, args), Seq::empty()),
            spec_call_lends(Seq::empty(), Seq::empty()),
            gplace(g[v]),
            pinv_fn(),
        ) == invalidated_at(Instr::Call { args, ret }, g, v),
{
    lemma_b1_arg_uses(args, v);
    let e: Seq<(Local, Seq<Step>)> = Seq::empty();
    lemma_call_kills(e, b1_changed(g, args), e, e, e, gplace(g[v]), pinv_fn());
    lemma_b1_changed(g, args, gplace(g[v]));
    if call_invalidates(args, g, v) {
        let k = choose|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] grp_invalidates(g[args[k].0], g[v]);
        lemma_pinv_grp(g[args[k].0], g[v]);
        assert(pinv(gplace(g[args[k].0]), gplace(g[v])));
    }
    if exists|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] pinv(gplace(g[args[k].0]), gplace(g[v])) {
        let k = choose|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] pinv(gplace(g[args[k].0]), gplace(g[v]));
        lemma_pinv_grp(g[args[k].0], g[v]);
        assert(grp_invalidates(g[args[k].0], g[v]));
    }
}

/// Vacuity guard for `thm_call_kernel_b1`: a call with one mutable argument
/// `0` into group `x`. The kernel facts invalidate the variable `1` of the
/// child group `x.3[]`, and not the argument itself. Both agree with L2.
pub proof fn ex_call_kernel_kills()
    ensures ({
        let g = map![0nat => Group { root: 7, path: Seq::empty() }, 1nat => Group { root: 7, path: seq![3nat] }];
        let args = seq![(0nat, true)];
        let call = Instr::Call { args, ret: None };
        &&& b1_arg_uses(args).contains(0)
        &&& !b1_arg_uses(args).contains(1)
        &&& spec_kills(
            spec_call_mutates(Seq::empty(), b1_changed(g, args), Seq::empty()),
            spec_call_lends(Seq::empty(), Seq::empty()),
            gplace(g[1]),
            pinv_fn(),
        )
        &&& invalidated_at(call, g, 1)
        &&& !spec_kills(
            spec_call_mutates(Seq::empty(), b1_changed(g, args), Seq::empty()),
            spec_call_lends(Seq::empty(), Seq::empty()),
            gplace(g[0]),
            pinv_fn(),
        )
    }),
{
    let g = map![0nat => Group { root: 7, path: Seq::empty() }, 1nat => Group { root: 7, path: seq![3nat] }];
    let args = seq![(0nat, true)];
    let call = Instr::Call { args, ret: None };
    assert(args.drop_last() =~= Seq::<(Var, bool)>::empty());
    assert(b1_arg_uses(args.drop_last()) =~= Seq::<Var>::empty());
    assert(args.last().0 == 0nat);
    assert(b1_arg_uses(args) =~= seq![0nat]);
    assert(seq![0nat][0] == 0nat);
    assert(fits(g[0].path));
    assert(fits(g[1].path)) by {
        assert forall|i: int| 0 <= i < g[1].path.len() implies #[trigger] g[1].path[i] <= u32::MAX by {
            assert(g[1].path[i] == 3nat);
        }
    }
    lemma_grp_invalidates(g[0], g[1]);
    lemma_grp_invalidates(g[0], g[0]);
    assert(g[1].path.subrange(0, 0) =~= g[0].path);
    assert(strict_child(g[1], g[0]));
    assert(!strict_child(g[0], g[0]));
    assert(grp_invalidates(g[0], g[1]));
    assert(args[0].1 && grp_invalidates(g[args[0].0], g[1]));
    assert(call_invalidates(args, g, 1));
    thm_call_kernel_b1(g, args, None, 1);
    thm_call_kernel_b1(g, args, None, 0);
    assert(!call_invalidates(args, g, 0)) by {
        if call_invalidates(args, g, 0) {
            let k = choose|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] grp_invalidates(g[args[k].0], g[0]);
            assert(k == 0);
        }
    }
}

/// **The end of an owner frees its root on both paths.** For the facts of
/// the kernel `end` of the variables of a local, `frees_at(n, rt)` holds
/// on a normal path and on a cleanup path exactly when a variable of the
/// local owns `rt`.
pub proof fn lemma_end_frees_both(owner: Seq<((Local, Seq<Step>), Var)>, vars: Seq<Var>, rt: (Local, Seq<Step>))
    ensures
        spec_frees(owner, spec_end_scope(vars, false), spec_end_unwound(vars, false), rt) == spec_frees(
            owner,
            spec_end_scope(vars, true),
            spec_end_unwound(vars, true),
            rt,
        ),
{
    lemma_end_frees(owner, vars, false, rt);
    lemma_end_frees(owner, vars, true, rt);
}

/// `m` is a prefix of `p` (`prefix(M, Path)` of `spec/weft.dl`): the same
/// root, and the steps of `m` start the steps of `p`.
pub open spec fn pprefix(m: (Local, Seq<Step>), p: (Local, Seq<Step>)) -> bool {
    m.0 == p.0 && m.1.len() <= p.1.len() && p.1.subrange(0, m.1.len() as int) == m.1
}

/// The free rule of `invalidated_at` in `spec/weft.dl`
/// (`frees_at(P, M), prefix(M, Path)`) on the kernel facts of an end: some
/// root that the end frees is a prefix of `p`.
pub open spec fn end_kills(owner: Seq<((Local, Seq<Step>), Var)>, vars: Seq<Var>, cleanup: bool, p: (Local, Seq<Step>)) -> bool {
    exists|i: int|
        0 <= i < owner.len() && #[trigger] spec_frees(
            owner,
            spec_end_scope(vars, cleanup),
            spec_end_unwound(vars, cleanup),
            owner[i].0,
        ) && pprefix(owner[i].0, p)
}

/// **The kernel facts of a B1+ `Free` are the facts of L2-free.** Let the
/// inputs of the kernel `end` at the node of `Free { x }` be the B1+
/// instance: the variables `vars` of the local hold its variable `sx`,
/// and the relation `owner` has one row, the root place of `x` owned by
/// `sx`. Then, on a normal path and on a cleanup path, the kernel facts
/// invalidate a reference (the free rule of `spec/weft.dl`, with the place
/// of the group of `v`) exactly when L2 `invalidated_at(Free { x }, g, v)`.
pub proof fn thm_free_kernel_b1(g: Map<Var, Group>, x: Local, sx: Var, vars: Seq<Var>, cleanup: bool, v: Var)
    requires
        vars.contains(sx),
    ensures
        end_kills(seq![((x, Seq::<Step>::empty()), sx)], vars, cleanup, gplace(g[v])) == invalidated_at(
            Instr::Free { x },
            g,
            v,
        ),
{
    let owner = seq![((x, Seq::<Step>::empty()), sx)];
    let rt = (x, Seq::<Step>::empty());
    lemma_end_frees(owner, vars, cleanup, rt);
    assert(owner[0].0 == rt && vars.contains(owner[0].1));
    assert(spec_frees(owner, spec_end_scope(vars, cleanup), spec_end_unwound(vars, cleanup), owner[0].0));
    let p = gplace(g[v]);
    assert(p.1.subrange(0, 0) =~= Seq::<Step>::empty());
    if end_kills(owner, vars, cleanup, p) {
        let i = choose|i: int|
            0 <= i < owner.len() && #[trigger] spec_frees(
                owner,
                spec_end_scope(vars, cleanup),
                spec_end_unwound(vars, cleanup),
                owner[i].0,
            ) && pprefix(owner[i].0, p);
        assert(i == 0);
        assert(g[v].root == x);
    }
    if g[v].root == x {
        assert(pprefix(owner[0].0, p));
    }
}

} // verus!

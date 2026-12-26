//! The embedding check of the reference facts of an IR body (`docs/ir.md`
//! 9.1; track P stage P4, part 1: L2-IR). The design:
//! `docs/plan/p4-l2ir.md`.
//!
//! The check works on a small mirror of a body ([`EmbedBody`]): one node for
//! each fact node, with its successors, one instruction of the reference
//! fragment ([`EmbedInstr`], the table of `ir §9.1` with the two-node call),
//! and the facts of the checker at the node: the reference variables that it
//! rebinds (`rebound_at`), that it uses (`uses`) and that it invalidates
//! (`invalidated_at`). The mirror also gives the group of each variable
//! (`points_into`, as a root and a path of labels).
//!
//! [`embed_errors`] gives the broken rules. Its postcondition: if the result
//! is empty, `spec_embed_ok` and `spec_bound_ok` hold:
//!
//! - the nodes and their successors are well formed, and each variable has a
//!   group;
//! - the group of each binding is the group that the instruction gives it;
//! - the checker kills a variable only at a node that binds it, it has each
//!   use of the instruction, and it invalidates each variable whose group is
//!   below the group of a mutable argument of a call (rule 3, the B1 kill
//!   rule);
//! - each variable is unbound at the entry and along each edge of a node
//!   that does not bind it, and no node uses it where it can be unbound
//!   (`bound_before_use` of the link).
//!
//! The checker facts can have more uses and more invalidations than the
//! instructions (a free of an owner, a wildcard place): the checker is then
//! only stricter. `proofs/link` (`embed_link.rs`) proves that these rules
//! give the hypotheses of `thm_w0301_no_ub` for the B1 CFG of the mirror.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::dataflow::propagate;
use vstd::prelude::*;

verus! {

/// One instruction of the reference fragment (`docs/ir.md` 9.1). The
/// variables are indices of [`EmbedBody::groups`].
#[derive(Debug)]
pub enum EmbedInstr {
    /// `dst = &x`, with `x` a local that holds no reference.
    Borrow {
        /// The new reference.
        dst: usize,
        /// The local.
        x: usize,
    },
    /// `dst = &(*src).label[i]`.
    Child {
        /// The new reference.
        dst: usize,
        /// The reference below which `dst` points.
        src: usize,
        /// The label of the child group.
        label: u32,
    },
    /// `dst = copy src`, or the `Ret` node of a call that returns `src`.
    Copy {
        /// The new reference.
        dst: usize,
        /// The copied reference.
        src: usize,
    },
    /// A read of a scalar through `src`.
    Read {
        /// The reference.
        src: usize,
    },
    /// A write of a scalar through `src`.
    Write {
        /// The reference.
        src: usize,
    },
    /// The `Main` node of a call: each argument with its `is_mut` flag. The
    /// node binds nothing (the two-node call).
    Call {
        /// The arguments.
        args: Vec<(usize, bool)>,
    },
    /// A node that touches no reference of the fragment (a call with no
    /// arguments in B1).
    Nop,
    /// The `Main` node of a call that returns a reference: each argument
    /// with its `is_mut` flag, and where the result is. The node binds
    /// nothing. A [`EmbedInstr::Ret`] node of the call binds the result.
    CallRet {
        /// The arguments.
        args: Vec<(usize, bool)>,
        /// The argument (an index of `args`) below whose anchor the result is.
        arg: usize,
        /// The number of labels from the anchor down to the argument (the
        /// `in` form of ADR 0005). The anchor group is the group of the
        /// argument without its last `up` labels. The call must not
        /// invalidate the anchor group, but it can invalidate the argument.
        up: usize,
        /// The labels from the group of the argument down to the group of
        /// the result.
        path: Vec<u32>,
    },
    /// The `Ret` node of a call: `dst` gets the result of the
    /// [`EmbedInstr::CallRet`] at node `call`. The node uses no reference.
    Ret {
        /// The new reference.
        dst: usize,
        /// The node of the call.
        call: usize,
    },
    /// B1+: local `x` starts (a `Live`). `x` is a root of the groups.
    Alloc {
        /// The local.
        x: usize,
    },
    /// B1+: local `x` ends (a `Dead`): each reference with root `x` dies.
    Free {
        /// The local.
        x: usize,
    },
    /// B2: `clo = closure capturing caps`, each captured reference with its
    /// `is_mut` flag. `clo` is a closure value of [`EmbedBody::clos`].
    MkClosure {
        /// The new closure value.
        clo: usize,
        /// The captured references.
        caps: Vec<(usize, bool)>,
    },
    /// B2+: `dst = copy src` of a closure value.
    CopyClo {
        /// The new closure value.
        dst: usize,
        /// The copied closure value.
        src: usize,
    },
    /// B2: the `Main` node of a call of the closure value `clo`: a call
    /// whose arguments are `args`, then the captured references of `clo`.
    /// The node binds nothing (the two-node call).
    Invoke {
        /// The closure value.
        clo: usize,
        /// The explicit arguments.
        args: Vec<(usize, bool)>,
    },
    /// B2+: the `Main` node of a run of the closure value `clo` with no
    /// explicit argument that returns a reference (the join of a task that
    /// gives a value back). Its arguments are the captured references of
    /// `clo`, as for an [`EmbedInstr::Invoke`]. The result is below the
    /// anchor of the captured reference `arg`, as for a
    /// [`EmbedInstr::CallRet`]. The node binds nothing. A
    /// [`EmbedInstr::Ret`] node of the run binds the result.
    InvokeRet {
        /// The closure value.
        clo: usize,
        /// The captured reference (an index of the captured references of
        /// `clo`) below whose anchor the result is.
        arg: usize,
        /// The number of labels from the anchor down to the captured
        /// reference.
        up: usize,
        /// The labels from the group of the captured reference down to the
        /// group of the result.
        path: Vec<u32>,
    },
    /// B2+: the `Main` node of a call that also gets the closure values
    /// `clos`: its arguments are `args`, then the captured references of
    /// each closure value. The node binds nothing (the two-node call).
    CallClo {
        /// The explicit arguments.
        args: Vec<(usize, bool)>,
        /// The closure values.
        clos: Vec<usize>,
    },
    /// `dst = &x.p`, with `x` a local that holds no reference and `p` a
    /// place below it through the child groups `path` (`&v[i]`, `&x.f[i]`).
    /// The inline steps of `p` add no label (B1 with the layout of B3).
    BorrowPath {
        /// The new reference.
        dst: usize,
        /// The local.
        x: usize,
        /// The labels of the child groups.
        path: Vec<u32>,
    },
    /// B2+: `dst` holds the closure values `srcs` (a vector or a tuple of
    /// closures). It is a closure value whose captured references are the
    /// captured references of each closure value of `srcs`, one list after
    /// the other. A run of `dst` can run any of them, so it passes all.
    JoinClo {
        /// The new closure value.
        dst: usize,
        /// The closure values that it holds.
        srcs: Vec<usize>,
    },
    /// `dst = copy (*src).p`: a load of a reference that the referent of
    /// `src` holds (`copy (*r).V.0`, `copy (*r)[i]`). The variable `held`
    /// stands for the reference in that slot: the variable of the value of
    /// the referent, or a new parameter for a value of the caller. The load
    /// reads through `src` and copies `held`.
    Load {
        /// The new reference.
        dst: usize,
        /// The reference through which the node reads.
        src: usize,
        /// The reference that the slot holds.
        held: usize,
    },
}

/// The group of a reference variable: a root local and a path of labels.
///
/// A wildcard group (`wild`) stands for each group at or below it: the
/// reference can point into any of them (a wildcard place of the facts,
/// such as a place of a caller below a parameter, or an element of a
/// collection at a depth that the facts do not give).
#[derive(Debug)]
pub struct EmbedGroup {
    /// The root local.
    pub root: usize,
    /// The labels.
    pub path: Vec<u32>,
    /// The group stands for each group at or below it.
    pub wild: bool,
}

/// The kind of a variable of the mirror: `None` for a reference, the
/// captured references for a closure value ([`EmbedBody::clos`]).
pub type VarKind = Option<Vec<(usize, bool)>>;

/// One node of the mirror.
#[derive(Debug)]
pub struct EmbedNode {
    /// The instruction.
    pub instr: EmbedInstr,
    /// The successors (`cfg_edge`).
    pub succs: Vec<usize>,
    /// The variables that the checker rebinds here (`rebound_at`).
    pub kill: Vec<usize>,
    /// The variables that the checker uses here (`uses`).
    pub uses: Vec<usize>,
    /// The variables that the checker invalidates here (`invalidated_at`).
    pub gen: Vec<usize>,
}

/// The mirror of one body. Node 0 is the entry, and no edge goes into it.
#[derive(Debug)]
pub struct EmbedBody {
    /// The nodes.
    pub nodes: Vec<EmbedNode>,
    /// The possible groups of each reference variable: one group for each
    /// of its places (`points_into`). A run gives the variable one of them
    /// (B1m: a may-point-to set).
    pub groups: Vec<Vec<EmbedGroup>>,
    /// The reference parameters: the variables that are bound at the start,
    /// to their groups (the places of the caller). The checker kills them at
    /// the entry node.
    pub params: Vec<usize>,
    /// The number of locals (B1+): the roots `0..nl`.
    pub nl: usize,
    /// The locals that exist at each node (B1+): `live[n][x]` for each local
    /// `x` below `nl`. Each edge gives the locals after the instruction.
    pub live: Vec<Vec<bool>>,
    /// The kind of each variable (B2+): `None` for a reference, and
    /// `Some(caps)` for a closure value whose captured references have the
    /// groups of the reference variables of `caps`, with their `is_mut`
    /// flags. The group of a closure value in `groups` is not used.
    pub clos: Vec<Option<Vec<(usize, bool)>>>,
    /// The wide closure values (B2+): `wide[c]` for a closure value whose
    /// captured references cover the captured references of each value
    /// that it binds (a closure value that holds itself, `fs = Next(c,
    /// fs)`). Each captured reference of a value is in the list, with the
    /// same flag or a mutable one. A variable past the end is not wide.
    pub wide: Vec<bool>,
}

/// One broken rule.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EmbedError {
    /// The node has a successor or a variable out of range, or the body has
    /// no node.
    Shape {
        /// The node.
        node: usize,
    },
    /// The group of the variable that the node binds is not the group of
    /// the instruction.
    Group {
        /// The node.
        node: usize,
    },
    /// The instruction uses the variable, but the checker has no use.
    Use {
        /// The node.
        node: usize,
        /// The variable.
        var: usize,
    },
    /// A mutable argument invalidates the variable, but the checker does
    /// not.
    Gen {
        /// The node.
        node: usize,
        /// The variable.
        var: usize,
    },
    /// The `Ret` node does not fit its call: the call is not a
    /// `CallRet`, another node goes into the `Ret` node, the group of the
    /// result is not the group of the call, or the call invalidates the
    /// anchor group.
    Ret {
        /// The node.
        node: usize,
    },
    /// The locals of the node do not fit its instruction or its successors
    /// (B1+).
    Locals {
        /// The node.
        node: usize,
    },
    /// The node uses the variable where it can be unbound.
    Unbound {
        /// The node.
        node: usize,
        /// The variable.
        var: usize,
    },
}

/// The instruction gives `v` a new value.
pub open spec fn spec_binds(i: EmbedInstr, v: usize) -> bool {
    match i {
        EmbedInstr::Borrow { dst, .. } => dst == v,
        EmbedInstr::BorrowPath { dst, .. } => dst == v,
        EmbedInstr::Child { dst, .. } => dst == v,
        EmbedInstr::Copy { dst, .. } => dst == v,
        EmbedInstr::Ret { dst, .. } => dst == v,
        EmbedInstr::MkClosure { clo, .. } => clo == v,
        EmbedInstr::CopyClo { dst, .. } => dst == v,
        EmbedInstr::JoinClo { dst, .. } => dst == v,
        EmbedInstr::Load { dst, .. } => dst == v,
        _ => false,
    }
}

/// The instruction reads the reference `v`.
pub open spec fn spec_uses(i: EmbedInstr, v: usize) -> bool {
    match i {
        EmbedInstr::Child { src, .. } => src == v,
        EmbedInstr::Copy { src, .. } => src == v,
        EmbedInstr::Load { src, held, .. } => src == v || held == v,
        EmbedInstr::Read { src } => src == v,
        EmbedInstr::Write { src } => src == v,
        EmbedInstr::Call { args } => exists|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v,
        EmbedInstr::CallRet { args, .. } => exists|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v,
        EmbedInstr::MkClosure { caps, .. } => exists|k: int| 0 <= k < caps@.len() && #[trigger] caps@[k].0 == v,
        EmbedInstr::CopyClo { src, .. } => src == v,
        EmbedInstr::JoinClo { srcs, .. } => exists|k: int| 0 <= k < srcs@.len() && #[trigger] srcs@[k] == v,
        EmbedInstr::Invoke { clo, args } => clo == v || exists|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v,
        EmbedInstr::InvokeRet { clo, .. } => clo == v,
        EmbedInstr::CallClo { args, clos } => {
            ||| exists|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v
            ||| exists|k: int| 0 <= k < clos@.len() && #[trigger] clos@[k] == v
        },
        _ => false,
    }
}

/// B2+: `v` is a closure value.
pub open spec fn spec_is_clo(cl: Seq<Option<Vec<(usize, bool)>>>, v: usize) -> bool {
    v < cl.len() && cl[v as int] is Some
}

/// B2+: the captured references of the closure value `c` (empty for a
/// reference).
pub open spec fn spec_caps(cl: Seq<Option<Vec<(usize, bool)>>>, c: usize) -> Seq<(usize, bool)> {
    if spec_is_clo(cl, c) {
        cl[c as int]->0@
    } else {
        Seq::empty()
    }
}

/// B2+: the captured references of the closure values `cs`, one list after
/// the other.
pub open spec fn spec_cat_caps(cl: Seq<Option<Vec<(usize, bool)>>>, cs: Seq<usize>) -> Seq<(usize, bool)>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        spec_cat_caps(cl, cs.drop_last()) + spec_caps(cl, cs.last())
    }
}

/// The arguments that the instruction passes to a callee: the explicit
/// arguments, then the captured references of the invoked closure value or
/// of the closure arguments (B2: an invoke is a call).
pub open spec fn spec_eff_args(i: EmbedInstr, cl: Seq<Option<Vec<(usize, bool)>>>) -> Seq<(usize, bool)> {
    match i {
        EmbedInstr::Call { args } => args@,
        EmbedInstr::CallRet { args, .. } => args@,
        EmbedInstr::Invoke { clo, args } => args@ + spec_caps(cl, clo),
        EmbedInstr::InvokeRet { clo, .. } => spec_caps(cl, clo),
        EmbedInstr::CallClo { args, clos } => args@ + spec_cat_caps(cl, clos@),
        _ => Seq::empty(),
    }
}

/// Path `a` is a prefix of path `b` (or equal to it).
pub open spec fn spec_prefix(a: Seq<u32>, b: Seq<u32>) -> bool {
    a.len() <= b.len() && b.subrange(0, a.len() as int) == a
}

/// Rule 3 on the group `p` with the path `p` and the flag `wild`: a
/// mutation of a group of `m` invalidates a group of `p`. If `p` is not a
/// wildcard group, the path of `m` is a strict prefix of `p` (also when
/// `m` is a wildcard group: each group at or below `m` is at or below the
/// path of `m`). If `p` is a wildcard group, one path is a prefix of the
/// other: a group at or below `p` is then a strict child group of a group
/// of `m` (kill by overlap, as the wildcard rules of W0301).
pub open spec fn spec_below_at(m: EmbedGroup, root: usize, p: Seq<u32>, wild: bool) -> bool {
    &&& m.root == root
    &&& if wild {
        spec_prefix(m.path@, p) || spec_prefix(p, m.path@)
    } else {
        m.path@.len() < p.len() && p.subrange(0, m.path@.len() as int) == m.path@
    }
}

/// A mutation of a group of `m` invalidates a group of `p`
/// (`spec_below_at`). For groups that are not wildcard groups: `p` is a
/// strict child group of `m` (rule 3 on groups).
pub open spec fn spec_below(m: EmbedGroup, p: EmbedGroup) -> bool {
    spec_below_at(m, p.root, p.path@, p.wild)
}

/// One group of `ms` has `p` as a strict child group.
pub open spec fn spec_set_below(ms: Seq<EmbedGroup>, p: EmbedGroup) -> bool {
    exists|a: int| 0 <= a < ms.len() && #[trigger] spec_below(ms[a], p)
}

/// The number of explicit arguments of the instruction: the first items
/// of `spec_eff_args`.
pub open spec fn spec_explicit(i: EmbedInstr) -> int {
    match i {
        EmbedInstr::Call { args } => args@.len() as int,
        EmbedInstr::CallRet { args, .. } => args@.len() as int,
        EmbedInstr::Invoke { args, .. } => args@.len() as int,
        EmbedInstr::CallClo { args, .. } => args@.len() as int,
        _ => 0,
    }
}

/// Argument `k` of the instruction is the reference `own` itself: an
/// explicit argument. In each run it has the group of `own`, and a call
/// does not invalidate the group of its own mutable argument (rule 4 of
/// W0301: a change through a reference leaves that reference valid).
pub open spec fn spec_is_own(i: EmbedInstr, cl: Seq<Option<Vec<(usize, bool)>>>, own: Option<usize>, k: int) -> bool {
    k < spec_explicit(i) && own == Some(spec_eff_args(i, cl)[k].0)
}

/// The instruction invalidates the place of group `p` of the reference
/// `own` (`None` for a captured reference of a closure value): a mutable
/// argument of a call (rule 3) that is not `own` itself, with one possible
/// group above `p`, or a free of the root of `p`.
pub open spec fn spec_inv_group(
    i: EmbedInstr,
    gs: Seq<Vec<EmbedGroup>>,
    cl: Seq<Option<Vec<(usize, bool)>>>,
    own: Option<usize>,
    p: EmbedGroup,
) -> bool {
    match i {
        EmbedInstr::Free { x } => p.root == x,
        _ => exists|k: int|
            0 <= k < spec_eff_args(i, cl).len() && spec_eff_args(i, cl)[k].1 && !spec_is_own(i, cl, own, k)
                && #[trigger] spec_set_below(gs[spec_eff_args(i, cl)[k].0 as int]@, p),
    }
}

/// The instruction invalidates one group of the set `s` of `own`.
pub open spec fn spec_inv_set(
    i: EmbedInstr,
    gs: Seq<Vec<EmbedGroup>>,
    cl: Seq<Option<Vec<(usize, bool)>>>,
    own: Option<usize>,
    s: Seq<EmbedGroup>,
) -> bool {
    exists|q: int| 0 <= q < s.len() && #[trigger] spec_inv_group(i, gs, cl, own, s[q])
}

/// The instruction invalidates `v`: one possible group of a reference, or
/// one possible group of one captured reference of a closure value.
pub open spec fn spec_invalidates(i: EmbedInstr, gs: Seq<Vec<EmbedGroup>>, cl: Seq<Option<Vec<(usize, bool)>>>, v: usize) -> bool {
    if spec_is_clo(cl, v) {
        exists|j: int|
            0 <= j < spec_caps(cl, v).len() && #[trigger] spec_inv_set(i, gs, cl, None, gs[spec_caps(cl, v)[j].0 as int]@)
    } else {
        spec_inv_set(i, gs, cl, Some(v), gs[v as int]@)
    }
}

/// B1+: local `x` exists after instruction `i`, where `row` gives the
/// locals before it.
pub open spec fn spec_next_live(i: EmbedInstr, row: Seq<bool>, x: int) -> bool {
    match i {
        EmbedInstr::Alloc { x: y } => if x == y as int { true } else { row[x] },
        EmbedInstr::Free { x: y } => if x == y as int { false } else { row[x] },
        _ => row[x],
    }
}

/// B1+: a `Borrow` and a `Free` name a local that exists, an `Alloc` one
/// that does not.
pub open spec fn spec_instr_live_ok(i: EmbedInstr, row: Seq<bool>, nl: nat) -> bool {
    match i {
        EmbedInstr::Borrow { x, .. } => x < nl && row[x as int],
        EmbedInstr::BorrowPath { x, .. } => x < nl && row[x as int],
        EmbedInstr::Free { x } => x < nl && row[x as int],
        EmbedInstr::Alloc { x } => x < nl && !row[x as int],
        _ => true,
    }
}

/// B1+: the locals of each node fit its instruction, and each edge gives
/// the locals after the instruction (the two sides of a join agree).
pub open spec fn spec_locals_ok(b: EmbedBody) -> bool {
    let nn = b.nodes@.len();
    &&& b.live@.len() == nn
    &&& forall|n: int| 0 <= n < nn ==> (#[trigger] b.live@[n])@.len() == b.nl
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_instr_live_ok(b.nodes@[n].instr, b.live@[n]@, b.nl as nat)
    &&& forall|n: int, j: int, x: int|
        0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && 0 <= x < b.nl ==> #[trigger] b.live@[b.nodes@[n].succs@[
            j
        ] as int]@[x] == spec_next_live(b.nodes@[n].instr, b.live@[n]@, x)
}

/// Each variable of the instruction is a variable of the body.
pub open spec fn spec_instr_vars_ok(i: EmbedInstr, nv: nat) -> bool {
    match i {
        EmbedInstr::Borrow { dst, .. } => dst < nv,
        EmbedInstr::BorrowPath { dst, .. } => dst < nv,
        EmbedInstr::Child { dst, src, .. } => dst < nv && src < nv,
        EmbedInstr::Copy { dst, src } => dst < nv && src < nv,
        EmbedInstr::Load { dst, src, held } => dst < nv && src < nv && held < nv,
        EmbedInstr::Read { src } => src < nv,
        EmbedInstr::Write { src } => src < nv,
        EmbedInstr::Call { args } => forall|k: int| 0 <= k < args@.len() ==> #[trigger] args@[k].0 < nv,
        EmbedInstr::CallRet { args, arg, .. } => arg < args@.len() && forall|k: int|
            0 <= k < args@.len() ==> #[trigger] args@[k].0 < nv,
        EmbedInstr::Ret { dst, .. } => dst < nv,
        EmbedInstr::MkClosure { clo, caps } => clo < nv && forall|k: int| 0 <= k < caps@.len() ==> #[trigger] caps@[k].0 < nv,
        EmbedInstr::CopyClo { dst, src } => dst < nv && src < nv,
        EmbedInstr::JoinClo { dst, srcs } => dst < nv && forall|k: int| 0 <= k < srcs@.len() ==> #[trigger] srcs@[k] < nv,
        EmbedInstr::Invoke { clo, args } => clo < nv && forall|k: int| 0 <= k < args@.len() ==> #[trigger] args@[k].0 < nv,
        EmbedInstr::InvokeRet { clo, .. } => clo < nv,
        EmbedInstr::CallClo { args, clos } => {
            &&& forall|k: int| 0 <= k < args@.len() ==> #[trigger] args@[k].0 < nv
            &&& forall|k: int| 0 <= k < clos@.len() ==> #[trigger] clos@[k] < nv
        },
        _ => true,
    }
}

/// A mutation of one group of `ms` invalidates a group of the group with
/// root `root`, path `p` and the flag `wild` (`spec_below_at`).
pub open spec fn spec_set_below_at(ms: Seq<EmbedGroup>, root: usize, p: Seq<u32>, wild: bool) -> bool {
    exists|a: int| 0 <= a < ms.len() && #[trigger] spec_below_at(ms[a], root, p, wild)
}

/// The anchor of the result for the group `ga` of the argument survives
/// the call: `up` is at most the length of the path of `ga`, and no
/// possible group of a mutable argument invalidates the anchor group (`ga`
/// without its last `up` labels). For a wildcard group `ga`, the anchor
/// group is a wildcard group too: the anchor of a group below `ga` is at
/// or below it. An argument that is the reference `own` of `ga` itself
/// has the group `ga` in each run, and the anchor is above it: it does not
/// count.
pub open spec fn spec_anchor_one(args: Seq<(usize, bool)>, up: usize, gs: Seq<Vec<EmbedGroup>>, ga: EmbedGroup, own: usize) -> bool {
    &&& up <= ga.path@.len()
    &&& forall|k: int|
        0 <= k < args.len() && args[k].1 && args[k].0 != own ==> !#[trigger] spec_set_below_at(
            gs[args[k].0 as int]@,
            ga.root,
            ga.path@.subrange(0, ga.path@.len() - up),
            ga.wild,
        )
}

/// The anchor of the result of a call with the arguments `args` (the
/// `CallRet` fields `arg` and `up`) survives the call, for each possible
/// group of the argument (`spec_anchor_one`). This is `ret_ok` of B1m.
pub open spec fn spec_anchor_ok(args: Seq<(usize, bool)>, arg: usize, up: usize, gs: Seq<Vec<EmbedGroup>>) -> bool {
    let s = gs[args[arg as int].0 as int]@;
    forall|q: int| 0 <= q < s.len() ==> #[trigger] spec_anchor_one(args, up, gs, s[q], args[arg as int].0)
}

/// The anchor of the result for the group `ga` of a captured reference
/// survives a run with the arguments `caps` (the captured references of an
/// [`EmbedInstr::InvokeRet`]): `up` is at most the length of the path of
/// `ga`, and no possible group of a mutable captured reference invalidates
/// the anchor group. The run has no explicit argument, so no argument is
/// the reference of `ga` itself (rule 4 of W0301 does not apply).
pub open spec fn spec_anchor_cap_one(caps: Seq<(usize, bool)>, up: usize, gs: Seq<Vec<EmbedGroup>>, ga: EmbedGroup) -> bool {
    &&& up <= ga.path@.len()
    &&& forall|k: int|
        0 <= k < caps.len() && caps[k].1 ==> !#[trigger] spec_set_below_at(
            gs[caps[k].0 as int]@,
            ga.root,
            ga.path@.take(ga.path@.len() - up),
            ga.wild,
        )
}

/// The anchor of the result of an [`EmbedInstr::InvokeRet`] with the
/// captured references `caps` survives the run, for each possible group of
/// the captured reference `arg` (`spec_anchor_cap_one`).
pub open spec fn spec_anchor_caps(caps: Seq<(usize, bool)>, arg: usize, up: usize, gs: Seq<Vec<EmbedGroup>>) -> bool {
    let s = gs[caps[arg as int].0 as int]@;
    &&& arg < caps.len()
    &&& forall|q: int| 0 <= q < s.len() ==> #[trigger] spec_anchor_cap_one(caps, up, gs, s[q])
}

/// The group `g` of the set covers the group with the path `path` and the
/// flag `wild`: a wildcard group `g` covers each group at or below it, and
/// a group that is not a wildcard group covers only itself.
pub open spec fn spec_covers(g: EmbedGroup, path: Seq<u32>, wild: bool) -> bool {
    if g.wild {
        spec_prefix(g.path@, path)
    } else {
        !wild && g.path@ == path
    }
}

/// The set `s` covers the group with the root `root`, the path `path` and
/// the flag `wild` (`spec_covers`).
pub open spec fn spec_has(s: Seq<EmbedGroup>, root: usize, path: Seq<u32>, wild: bool) -> bool {
    exists|j: int| 0 <= j < s.len() && #[trigger] s[j].root == root && spec_covers(s[j], path, wild)
}

/// The path of group `g`, then `tail`. A wildcard group stays as it is: the
/// groups below it with `tail` are at or below it.
pub open spec fn spec_grow(g: EmbedGroup, tail: Seq<u32>) -> Seq<u32> {
    if g.wild {
        g.path@
    } else {
        g.path@ + tail
    }
}

/// Each group of `src`, then `tail`, is covered by `d` (`spec_grow`).
pub open spec fn spec_all_in(d: Seq<EmbedGroup>, src: Seq<EmbedGroup>, tail: Seq<u32>) -> bool {
    forall|q: int| 0 <= q < src.len() ==> spec_has(d, #[trigger] src[q].root, spec_grow(src[q], tail), src[q].wild)
}

/// The result of a call with the arguments `args` (the `CallRet` fields
/// `arg` and `path`) fits the groups `d` of the destination: for each
/// possible group of the argument, `d` covers that group, then `path`.
pub open spec fn spec_result_ok(args: Seq<(usize, bool)>, arg: usize, path: Seq<u32>, gs: Seq<Vec<EmbedGroup>>, d: Seq<EmbedGroup>) -> bool {
    spec_all_in(d, gs[args[arg as int].0 as int]@, path)
}

/// The anchor of each `CallRet` survives the call (`spec_anchor_ok`), and
/// the anchor of each `InvokeRet` survives the run (`spec_anchor_caps`). A
/// `Ret` node fits its call: the call is a `CallRet` or an `InvokeRet`
/// whose successors have the node, no other node goes into the node, and
/// the result fits the group of the destination (`spec_result_ok`, with the
/// captured references of an `InvokeRet` as its arguments).
pub open spec fn spec_ret_node_ok(b: EmbedBody, n: int) -> bool {
    match b.nodes@[n].instr {
        EmbedInstr::CallRet { args, arg, up, .. } => spec_anchor_ok(args@, arg, up, b.groups@),
        EmbedInstr::InvokeRet { clo, arg, up, .. } => spec_anchor_caps(spec_caps(b.clos@, clo), arg, up, b.groups@),
        EmbedInstr::Ret { dst, call } => {
            let nn = b.nodes@.len();
            &&& call < nn
            &&& b.nodes@[call as int].succs@.contains(n as usize)
            &&& forall|m: int, j: int|
                0 <= m < nn && 0 <= j < b.nodes@[m].succs@.len() && #[trigger] b.nodes@[m].succs@[j] == n as usize
                    ==> m == call as int
            &&& match b.nodes@[call as int].instr {
                EmbedInstr::CallRet { args, arg, path, .. } => spec_result_ok(
                    args@,
                    arg,
                    path@,
                    b.groups@,
                    b.groups@[dst as int]@,
                ),
                EmbedInstr::InvokeRet { clo, arg, path, .. } => arg < spec_caps(b.clos@, clo).len() && spec_result_ok(
                    spec_caps(b.clos@, clo),
                    arg,
                    path@,
                    b.groups@,
                    b.groups@[dst as int]@,
                ),
                _ => false,
            }
        },
        _ => true,
    }
}

/// Each argument is a reference.
pub open spec fn spec_refs(cl: Seq<Option<Vec<(usize, bool)>>>, args: Seq<(usize, bool)>) -> bool {
    forall|k: int| 0 <= k < args.len() ==> !spec_is_clo(cl, #[trigger] args[k].0)
}

/// B2+: the closure value `c` is wide (`EmbedBody::wide`).
pub open spec fn spec_is_wide(wd: Seq<bool>, c: usize) -> bool {
    (c as int) < wd.len() && wd[c as int]
}

/// B2+: the captured reference `x` is in the list `a`, with the same flag
/// or a mutable one.
pub open spec fn spec_cap_in(a: Seq<(usize, bool)>, x: (usize, bool)) -> bool {
    exists|j: int| 0 <= j < a.len() && #[trigger] a[j].0 == x.0 && (x.1 ==> a[j].1)
}

/// B2+: the list `a` of a closure value is the list `b` that an instruction
/// gives it, or covers it if the closure value is wide.
pub open spec fn spec_cap_sub(a: Seq<(usize, bool)>, b: Seq<(usize, bool)>, wide: bool) -> bool {
    if wide {
        forall|k: int| 0 <= k < b.len() ==> #[trigger] spec_cap_in(a, b[k])
    } else {
        a == b
    }
}

/// B2+: the reference operands of the instruction are references, its
/// closure operands are closure values, and a `MkClosure`, a `CopyClo` and a
/// `JoinClo` give the captured references of the closure value that they
/// bind: the same list, or a list that it covers if the closure value is
/// wide (`wd`). A closure value that is not wide gets no wide source, and an
/// `InvokeRet` runs no wide closure value (its result needs the item of its
/// captured reference).
pub open spec fn spec_kinds_ok(i: EmbedInstr, cl: Seq<Option<Vec<(usize, bool)>>>, wd: Seq<bool>) -> bool {
    match i {
        EmbedInstr::Borrow { dst, .. } => !spec_is_clo(cl, dst),
        EmbedInstr::BorrowPath { dst, .. } => !spec_is_clo(cl, dst),
        EmbedInstr::Child { dst, src, .. } => !spec_is_clo(cl, dst) && !spec_is_clo(cl, src),
        EmbedInstr::Copy { dst, src } => !spec_is_clo(cl, dst) && !spec_is_clo(cl, src),
        EmbedInstr::Load { dst, src, held } => !spec_is_clo(cl, dst) && !spec_is_clo(cl, src) && !spec_is_clo(cl, held),
        EmbedInstr::Read { src } => !spec_is_clo(cl, src),
        EmbedInstr::Write { src } => !spec_is_clo(cl, src),
        EmbedInstr::Call { args } => spec_refs(cl, args@),
        EmbedInstr::CallRet { args, .. } => spec_refs(cl, args@),
        EmbedInstr::Ret { dst, .. } => !spec_is_clo(cl, dst),
        EmbedInstr::MkClosure { clo, caps } => {
            &&& spec_is_clo(cl, clo)
            &&& spec_refs(cl, caps@)
            &&& spec_cap_sub(spec_caps(cl, clo), caps@, spec_is_wide(wd, clo))
        },
        EmbedInstr::CopyClo { dst, src } => {
            &&& spec_is_clo(cl, dst)
            &&& spec_is_clo(cl, src)
            &&& spec_cap_sub(spec_caps(cl, dst), spec_caps(cl, src), spec_is_wide(wd, dst))
            &&& (!spec_is_wide(wd, dst) ==> !spec_is_wide(wd, src))
        },
        EmbedInstr::Invoke { clo, args } => spec_is_clo(cl, clo) && spec_refs(cl, args@),
        EmbedInstr::InvokeRet { clo, .. } => spec_is_clo(cl, clo) && !spec_is_wide(wd, clo),
        EmbedInstr::CallClo { args, clos } => spec_refs(cl, args@) && forall|k: int|
            0 <= k < clos@.len() ==> spec_is_clo(cl, #[trigger] clos@[k]),
        EmbedInstr::JoinClo { dst, srcs } => {
            &&& spec_is_clo(cl, dst)
            &&& forall|k: int| 0 <= k < srcs@.len() ==> spec_is_clo(cl, #[trigger] srcs@[k])
            &&& spec_cap_sub(spec_caps(cl, dst), spec_cat_caps(cl, srcs@), spec_is_wide(wd, dst))
            &&& (!spec_is_wide(wd, dst) ==> forall|k: int| 0 <= k < srcs@.len() ==> !spec_is_wide(wd, #[trigger] srcs@[k]))
        },
        _ => true,
    }
}

/// B2+: one kind for each variable, and the captured references of each
/// closure value are references of the body.
pub open spec fn spec_clos_shape(b: EmbedBody) -> bool {
    let cl = b.clos@;
    &&& cl.len() == b.groups@.len()
    &&& forall|c: int, k: int|
        0 <= c < cl.len() && cl[c] is Some && 0 <= k < cl[c]->0@.len() ==> #[trigger] cl[c]->0@[k].0 < cl.len()
            && !spec_is_clo(cl, cl[c]->0@[k].0)
}

/// The possible groups of the binding include each group that the
/// instruction can give: the group of the place of a `Borrow` or a
/// `BorrowPath`, and each possible group of the source of a `Child` (with
/// the label) or a `Copy`.
pub open spec fn spec_group_ok(i: EmbedInstr, gs: Seq<Vec<EmbedGroup>>) -> bool {
    match i {
        EmbedInstr::Borrow { dst, x } => spec_has(gs[dst as int]@, x, Seq::empty(), false),
        EmbedInstr::BorrowPath { dst, x, path } => spec_has(gs[dst as int]@, x, path@, false),
        EmbedInstr::Child { dst, src, label } => spec_all_in(gs[dst as int]@, gs[src as int]@, seq![label]),
        EmbedInstr::Copy { dst, src } => spec_all_in(gs[dst as int]@, gs[src as int]@, Seq::empty()),
        EmbedInstr::Load { dst, held, .. } => spec_all_in(gs[dst as int]@, gs[held as int]@, Seq::empty()),
        _ => true,
    }
}

/// The node is well formed in a body with `nn` nodes and `nv` variables.
pub open spec fn spec_node_shape(d: EmbedNode, nn: nat, nv: nat) -> bool {
    &&& forall|j: int| 0 <= j < d.succs@.len() ==> #[trigger] d.succs@[j] < nn && d.succs@[j] != 0
    &&& forall|j: int| 0 <= j < d.kill@.len() ==> #[trigger] d.kill@[j] < nv
    &&& forall|j: int| 0 <= j < d.uses@.len() ==> #[trigger] d.uses@[j] < nv
    &&& forall|j: int| 0 <= j < d.gen@.len() ==> #[trigger] d.gen@[j] < nv
    &&& spec_instr_vars_ok(d.instr, nv)
}

/// The checker kills `v` at the node, but the instruction does not bind
/// it: the node ends `v` (an old version of a local). Then `v` must be
/// unbound from the node on (`spec_bound_ok`), so the kill hides no use.
pub open spec fn spec_ends(d: EmbedNode, v: usize) -> bool {
    d.kill@.contains(v) && !spec_binds(d.instr, v)
}

/// The facts of the checker at the node agree with the instruction. A kill
/// of a variable that the instruction does not bind is an end
/// (`spec_ends`), and `spec_bound_ok` covers it.
pub open spec fn spec_facts_ok(d: EmbedNode, gs: Seq<Vec<EmbedGroup>>, cl: Seq<Option<Vec<(usize, bool)>>>) -> bool {
    &&& forall|v: usize| #[trigger] spec_uses(d.instr, v) ==> d.uses@.contains(v)
    &&& forall|v: usize| v < gs.len() && #[trigger] spec_invalidates(d.instr, gs, cl, v) ==> d.gen@.contains(v)
}

/// The mirror is well formed and its facts are the facts of its
/// instructions.
pub open spec fn spec_embed_ok(b: EmbedBody) -> bool {
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    &&& 0 < nn <= usize::MAX
    &&& nv <= usize::MAX
    &&& forall|k: int| 0 <= k < b.params@.len() ==> #[trigger] b.params@[k] < nv
    &&& forall|k: int|
        0 <= k < b.params@.len() && !spec_is_clo(b.clos@, b.params@[k]) ==> b.groups@[#[trigger] b.params@[k] as int]@.len()
            > 0
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_node_shape(b.nodes@[n], nn, nv)
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_group_ok(b.nodes@[n].instr, b.groups@)
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_facts_ok(b.nodes@[n], b.groups@, b.clos@)
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_ret_node_ok(b, n)
    &&& spec_locals_ok(b)
    &&& spec_clos_shape(b)
    &&& forall|n: int| 0 <= n < nn ==> #[trigger] spec_kinds_ok(b.nodes@[n].instr, b.clos@, b.wide@)
}

/// `unb(v, n)`: variable `v` can be unbound at node `n`. It holds at the
/// entry (if `v` is not a parameter), at each node that ends `v` (but not at
/// the kill of a parameter at the entry), and along each edge of a node that
/// does not bind `v`. No node uses `v` where it holds.
pub open spec fn spec_bound_ok(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> bool {
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    &&& forall|v: int| 0 <= v < nv && !b.params@.contains(v as usize) ==> #[trigger] unb(v, 0)
    &&& forall|v: int, n: int|
        0 <= v < nv && 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], v as usize) && !(n == 0
            && b.params@.contains(v as usize)) ==> unb(v, n)
    &&& forall|v: int, n: int, j: int|
        #![trigger unb(v, n), b.nodes@[n].succs@[j]]
        0 <= v < nv && 0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && unb(v, n) && !spec_binds(
            b.nodes@[n].instr,
            v as usize,
        ) ==> unb(v, b.nodes@[n].succs@[j] as int)
    &&& forall|v: int, n: int|
        0 <= v < nv && 0 <= n < nn && #[trigger] unb(v, n) ==> !spec_uses(b.nodes@[n].instr, v as usize)
}

/// The successors of each node of the mirror.
pub open spec fn spec_succ_view(b: EmbedBody) -> Seq<Seq<usize>> {
    Seq::new(b.nodes@.len(), |n: int| b.nodes@[n].succs@)
}

/// The `gen` flags of the checker facts of the mirror for variable `v`.
pub open spec fn spec_gen_of(b: EmbedBody, v: usize) -> Seq<bool> {
    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len() && b.nodes@[n].gen@.contains(v))
}

/// The `kill` flags of the checker facts of the mirror for variable `v`.
pub open spec fn spec_kill_of(b: EmbedBody, v: usize) -> Seq<bool> {
    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len() && b.nodes@[n].kill@.contains(v))
}

/// The checker accepts the facts of the mirror: no node uses a variable in
/// the fixpoint of the `gen` and `kill` facts of the mirror. This is
/// `mirror_accepts` of `proofs/link` (`embed_link.rs`, `lemma_accepts`).
pub open spec fn spec_accepts(b: EmbedBody) -> bool {
    forall|n: int, v: usize|
        0 <= n < b.nodes@.len() && #[trigger] b.nodes@[n].uses@.contains(v) ==> !crate::dataflow::spec_in_lfp(
            spec_succ_view(b),
            spec_gen_of(b, v),
            spec_kill_of(b, v),
            n,
        )
}

/// A copy of `s`.
pub(crate) fn copy_of(s: &[usize]) -> (r: Vec<usize>)
    ensures
        r@ == s@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            r@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        r.push(s[i]);
        i += 1;
    }
    assert(r@ =~= s@);
    r
}

/// Decides `spec_accepts`: the checker accepts the facts of the mirror.
///
/// For each variable with a group, the fixpoint of its `gen` and `kill`
/// flags ([`crate::dataflow::propagate`]) must not hold at a node that uses
/// it. Returns false also when a successor is out of range or a node uses a
/// variable with no group. With [`embed_errors`], this gives each
/// hypothesis of `thm_ir_w0301_no_ub` on the mirror.
pub fn accepts(b: &EmbedBody) -> (r: bool)
    ensures
        r ==> spec_accepts(*b),
{
    let nn = b.nodes.len();
    let nv = b.groups.len();
    let mut succ: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < nn
        invariant
            nn == b.nodes@.len(),
            i <= nn,
            succ@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] succ@[k]@ == b.nodes@[k].succs@,
            forall|k: int, j: int|
                0 <= k < i && 0 <= j < succ@[k]@.len() ==> #[trigger] succ@[k]@[j] < nn,
            forall|k: int, j: int|
                0 <= k < i && 0 <= j < b.nodes@[k].uses@.len() ==> #[trigger] b.nodes@[k].uses@[j] < nv,
        decreases nn - i,
    {
        if !all_below(b.nodes[i].succs.as_slice(), nn) {
            return false;
        }
        if !all_below(b.nodes[i].uses.as_slice(), nv) {
            return false;
        }
        let c = copy_of(b.nodes[i].succs.as_slice());
        succ.push(c);
        assert(succ@[i as int]@ == b.nodes@[i as int].succs@);
        i += 1;
    }
    accepts_in(b, succ.as_slice())
}

/// [`accepts`] with the successors `succ` of the nodes of `b`.
fn accepts_in(b: &EmbedBody, succ: &[Vec<usize>]) -> (r: bool)
    requires
        succ@.len() == b.nodes@.len(),
        forall|k: int| 0 <= k < succ@.len() ==> #[trigger] succ@[k]@ == b.nodes@[k].succs@,
        forall|k: int, j: int|
            0 <= k < succ@.len() && 0 <= j < succ@[k]@.len() ==> #[trigger] succ@[k]@[j] < succ@.len(),
        forall|k: int, j: int|
            0 <= k < b.nodes@.len() && 0 <= j < b.nodes@[k].uses@.len() ==> #[trigger] b.nodes@[k].uses@[j] < b.groups@.len(),
    ensures
        r ==> spec_accepts(*b),
{
    let nn = b.nodes.len();
    let nv = b.groups.len();
    let ghost sv = spec_succ_view(*b);
    assert(crate::dataflow::spec_view(succ) =~= sv);
    let mut v: usize = 0;
    while v < nv
        invariant
            nn == b.nodes@.len(),
            nv == b.groups@.len(),
            v <= nv,
            succ@.len() == nn,
            crate::dataflow::spec_view(succ) == sv,
            sv == spec_succ_view(*b),
            forall|k: int, j: int|
                0 <= k < nn && 0 <= j < succ@[k]@.len() ==> #[trigger] succ@[k]@[j] < nn,
            forall|n: int, w: usize|
                0 <= n < nn && w < v && #[trigger] b.nodes@[n].uses@.contains(w) ==> !crate::dataflow::spec_in_lfp(
                    sv,
                    spec_gen_of(*b, w),
                    spec_kill_of(*b, w),
                    n,
                ),
        decreases nv - v,
    {
        let mut gen: Vec<bool> = Vec::new();
        let mut kill: Vec<bool> = Vec::new();
        let mut k: usize = 0;
        while k < nn
            invariant
                nn == b.nodes@.len(),
                nv == b.groups@.len(),
                v < nv,
                k <= nn,
                gen@.len() == k,
                kill@.len() == k,
                forall|m: int| 0 <= m < k ==> #[trigger] gen@[m] == spec_gen_of(*b, v)[m],
                forall|m: int| 0 <= m < k ==> #[trigger] kill@[m] == spec_kill_of(*b, v)[m],
            decreases nn - k,
        {
            gen.push(holds(b.nodes[k].gen.as_slice(), v));
            kill.push(holds(b.nodes[k].kill.as_slice(), v));
            k += 1;
        }
        assert(gen@ =~= spec_gen_of(*b, v));
        assert(kill@ =~= spec_kill_of(*b, v));
        let out = propagate(succ, gen.as_slice(), kill.as_slice());
        let mut n: usize = 0;
        while n < nn
            invariant
                nn == b.nodes@.len(),
                n <= nn,
                out@.len() == nn,
                forall|m: int| 0 <= m < nn ==> #[trigger] out@[m] == crate::dataflow::spec_in_lfp(
                    sv,
                    spec_gen_of(*b, v),
                    spec_kill_of(*b, v),
                    m,
                ),
                forall|m: int| 0 <= m < n && #[trigger] b.nodes@[m].uses@.contains(v) ==> !out@[m],
            decreases nn - n,
        {
            if out[n] && holds(b.nodes[n].uses.as_slice(), v) {
                return false;
            }
            n += 1;
        }
        v += 1;
    }
    proof {
        assert forall|n: int, w: usize|
            0 <= n < nn && #[trigger] b.nodes@[n].uses@.contains(w) implies !crate::dataflow::spec_in_lfp(
                sv,
                spec_gen_of(*b, w),
                spec_kill_of(*b, w),
                n,
            ) by {
            let j = choose|j: int| 0 <= j < b.nodes@[n].uses@.len() && b.nodes@[n].uses@[j] == w;
            assert(b.nodes@[n].uses@[j] < nv);
        }
    }
    true
}

/// `v` is an item of `s`.
pub(crate) fn holds(s: &[usize], v: usize) -> (r: bool)
    ensures
        r == s@.contains(v),
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> s@[j] != v,
        decreases s.len() - i,
    {
        if s[i] == v {
            return true;
        }
        i += 1;
    }
    false
}

/// Each item of `s` is less than `n`.
pub(crate) fn all_below(s: &[usize], n: usize) -> (r: bool)
    ensures
        r == forall|j: int| 0 <= j < s@.len() ==> #[trigger] s@[j] < n,
{
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] s@[j] < n,
        decreases s.len() - i,
    {
        if s[i] >= n {
            return false;
        }
        i += 1;
    }
    true
}

/// The instruction gives `v` a new value.
pub(crate) const fn binds_var(i: &EmbedInstr, v: usize) -> (r: bool)
    ensures
        r == spec_binds(*i, v),
{
    match i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::CopyClo { dst, .. }
        | EmbedInstr::JoinClo { dst, .. }
        | EmbedInstr::Load { dst, .. } => *dst == v,
        EmbedInstr::MkClosure { clo, .. } => *clo == v,
        _ => false,
    }
}

/// Appends the variable of each argument to `r`.
fn push_args(args: &[(usize, bool)], r: &mut Vec<usize>)
    ensures
        final(r)@.len() == old(r)@.len() + args@.len(),
        forall|j: int| 0 <= j < old(r)@.len() ==> final(r)@[j] == old(r)@[j],
        forall|j: int| #![trigger args@[j]] 0 <= j < args@.len() ==> final(r)@[old(r)@.len() + j] == args@[j].0,
{
    let ghost r0 = r@;
    let mut k: usize = 0;
    while k < args.len()
        invariant
            k <= args@.len(),
            r@.len() == r0.len() + k,
            forall|j: int| 0 <= j < r0.len() ==> r@[j] == r0[j],
            forall|j: int| #![trigger args@[j]] 0 <= j < k ==> r@[r0.len() + j] == args@[j].0,
        decreases args.len() - k,
    {
        r.push(args[k].0);
        k += 1;
    }
}

/// Appends each item of `s` to `r`.
fn push_ids(s: &[usize], r: &mut Vec<usize>)
    ensures
        final(r)@ == old(r)@ + s@,
{
    let ghost r0 = r@;
    let mut k: usize = 0;
    while k < s.len()
        invariant
            k <= s@.len(),
            r@ == r0 + s@.subrange(0, k as int),
        decreases s.len() - k,
    {
        r.push(s[k]);
        k += 1;
        proof {
            assert(r@ =~= r0 + s@.subrange(0, k as int));
        };
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    };
}

/// The variables that the instruction uses, as a list.
#[verifier::rlimit(30)]
fn used(i: &EmbedInstr) -> (r: Vec<usize>)
    ensures
        forall|v: usize| spec_uses(*i, v) <==> r@.contains(v),
{
    match i {
        EmbedInstr::Child { src, .. }
        | EmbedInstr::Copy { src, .. }
        | EmbedInstr::Read { src }
        | EmbedInstr::Write { src }
        | EmbedInstr::CopyClo { src, .. } => {
            let r = vec![*src];
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if v == *src {
                        assert(r@[0] == v);
                    }
                }
            }
            r
        },
        EmbedInstr::Load { src, held, .. } => {
            let r = vec![*src, *held];
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if v == *src {
                        assert(r@[0] == v);
                    }
                    if v == *held {
                        assert(r@[1] == v);
                    }
                }
            }
            r
        },
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } | EmbedInstr::MkClosure { caps: args, .. } => {
            let mut r: Vec<usize> = Vec::new();
            push_args(args.as_slice(), &mut r);
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if spec_uses(*i, v) {
                        let k = choose|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v;
                        assert(r@[0 + k] == v);
                    }
                    if r@.contains(v) {
                        let j = choose|j: int| 0 <= j < r@.len() && r@[j] == v;
                        assert(r@[0 + j] == args@[j].0);
                    }
                }
            }
            r
        },
        EmbedInstr::Invoke { clo, args } => {
            let mut r: Vec<usize> = vec![*clo];
            push_args(args.as_slice(), &mut r);
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if spec_uses(*i, v) {
                        if v == *clo {
                            assert(r@[0] == v);
                        } else {
                            let k = choose|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v;
                            assert(r@[1 + k] == v);
                        }
                    }
                    if r@.contains(v) {
                        let j = choose|j: int| 0 <= j < r@.len() && r@[j] == v;
                        if j > 0 {
                            assert(r@[1 + (j - 1)] == args@[j - 1].0);
                        }
                    }
                }
            }
            r
        },
        EmbedInstr::InvokeRet { clo, .. } => {
            let r: Vec<usize> = vec![*clo];
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if v == *clo {
                        assert(r@[0] == v);
                    }
                }
            }
            r
        },
        EmbedInstr::CallClo { args, clos } => {
            let mut r: Vec<usize> = Vec::new();
            push_args(args.as_slice(), &mut r);
            let ghost r1 = r@;
            push_ids(clos.as_slice(), &mut r);
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if spec_uses(*i, v) {
                        if exists|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v {
                            let k = choose|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v;
                            assert(r1[0 + k] == v);
                            assert(r@[k] == v);
                        } else {
                            let k = choose|k: int| 0 <= k < clos@.len() && #[trigger] clos@[k] == v;
                            assert(r@[r1.len() + k] == v);
                        }
                    }
                    if r@.contains(v) {
                        let j = choose|j: int| 0 <= j < r@.len() && r@[j] == v;
                        if j < r1.len() {
                            assert(r1[0 + j] == args@[j].0);
                        } else {
                            assert(clos@[j - r1.len()] == v);
                        }
                    }
                }
            }
            r
        },
        EmbedInstr::JoinClo { srcs, .. } => {
            let mut r: Vec<usize> = Vec::new();
            push_ids(srcs.as_slice(), &mut r);
            proof {
                assert(r@ =~= srcs@);
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {
                    if spec_uses(*i, v) {
                        let k = choose|k: int| 0 <= k < srcs@.len() && #[trigger] srcs@[k] == v;
                        assert(r@[k] == v);
                    }
                }
            }
            r
        },
        _ => {
            let r: Vec<usize> = Vec::new();
            proof {
                assert forall|v: usize| spec_uses(*i, v) <==> r@.contains(v) by {}
            }
            r
        },
    }
}

/// Each argument variable is less than `nv`.
fn args_below(args: &[(usize, bool)], nv: usize) -> (r: bool)
    ensures
        r == forall|k: int| 0 <= k < args@.len() ==> #[trigger] args@[k].0 < nv,
{
    let mut k: usize = 0;
    while k < args.len()
        invariant
            k <= args@.len(),
            forall|j: int| 0 <= j < k ==> #[trigger] args@[j].0 < nv,
        decreases args.len() - k,
    {
        if args[k].0 >= nv {
            return false;
        }
        k += 1;
    }
    true
}

/// Each variable of the instruction is less than `nv`.
fn instr_vars_ok(i: &EmbedInstr, nv: usize) -> (r: bool)
    ensures
        r == spec_instr_vars_ok(*i, nv as nat),
{
    match i {
        EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } | EmbedInstr::Ret { dst, .. } => {
            *dst < nv
        },
        EmbedInstr::InvokeRet { clo, .. } => *clo < nv,
        EmbedInstr::Child { dst, src, .. } | EmbedInstr::Copy { dst, src } | EmbedInstr::CopyClo { dst, src } => {
            *dst < nv && *src < nv
        },
        EmbedInstr::Load { dst, src, held } => *dst < nv && *src < nv && *held < nv,
        EmbedInstr::Read { src } | EmbedInstr::Write { src } => *src < nv,
        EmbedInstr::Call { args } => args_below(args.as_slice(), nv),
        EmbedInstr::MkClosure { clo, caps: args } | EmbedInstr::Invoke { clo, args } => {
            *clo < nv && args_below(args.as_slice(), nv)
        },
        EmbedInstr::CallRet { args, arg, .. } => {
            let ok = *arg < args.len() && args_below(args.as_slice(), nv);
            proof {
                if *arg < args.len() && !ok {
                    let j = choose|j: int| 0 <= j < args@.len() && !(#[trigger] args@[j].0 < nv);
                    assert(!(args@[j].0 < nv as nat));
                }
            }
            ok
        },
        EmbedInstr::CallClo { args, clos } => args_below(args.as_slice(), nv) && all_below(clos.as_slice(), nv),
        EmbedInstr::JoinClo { dst, srcs } => *dst < nv && all_below(srcs.as_slice(), nv),
        _ => true,
    }
}

/// The first `n` labels of `a` and `b` are the same.
fn same_upto(a: &[u32], b: &[u32], n: usize) -> (r: bool)
    requires
        n <= a@.len(),
        n <= b@.len(),
    ensures
        r == (a@.subrange(0, n as int) == b@.subrange(0, n as int)),
{
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n <= a@.len(),
            n <= b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            proof {
                assert(a@.subrange(0, n as int)[i as int] != b@.subrange(0, n as int)[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@.subrange(0, n as int) =~= b@.subrange(0, n as int));
    }
    true
}

/// A mutation of group `m` invalidates a group of `p` (`spec_below`).
fn below(m: &EmbedGroup, p: &EmbedGroup) -> (r: bool)
    ensures
        r == spec_below(*m, *p),
{
    let r = below_at(m, p.root, p.path.as_slice(), p.path.len(), p.wild);
    proof {
        assert(p.path@.subrange(0, p.path@.len() as int) =~= p.path@);
    }
    r
}

/// Path `a` is a prefix of path `b`, then path `c`.
fn prefix_cat(a: &[u32], b: &[u32], c: &[u32]) -> (r: bool)
    ensures
        r == spec_prefix(a@, b@ + c@),
{
    if a.len() > b.len() && a.len() - b.len() > c.len() {
        return false;
    }
    let ghost bc = b@ + c@;
    let mut j: usize = 0;
    while j < a.len()
        invariant
            a@.len() <= bc.len(),
            bc == b@ + c@,
            j <= a@.len(),
            forall|k: int| 0 <= k < j ==> a@[k] == bc[k],
        decreases a.len() - j,
    {
        let want = if j < b.len() { b[j] } else { c[j - b.len()] };
        proof {
            if j < b@.len() {
                assert(bc[j as int] == b@[j as int]);
            } else {
                assert(bc[j as int] == c@[j - b@.len()]);
            }
        }
        if a[j] != want {
            proof {
                assert(bc.subrange(0, a@.len() as int)[j as int] != a@[j as int]);
            }
            return false;
        }
        j += 1;
    }
    proof {
        assert(bc.subrange(0, a@.len() as int) =~= a@);
    }
    true
}

/// The set `s` covers the group with the root `root`, the path `p`, then
/// `c`, and the flag `wild` (`spec_has`).
fn has_group(s: &[EmbedGroup], root: usize, p: &[u32], c: &[u32], wild: bool) -> (r: bool)
    ensures
        r == spec_has(s@, root, p@ + c@, wild),
{
    let mut j: usize = 0;
    while j < s.len()
        invariant
            j <= s@.len(),
            forall|k: int| 0 <= k < j ==> !(#[trigger] s@[k].root == root && spec_covers(s@[k], p@ + c@, wild)),
        decreases s.len() - j,
    {
        if s[j].root == root {
            let ok = if s[j].wild {
                prefix_cat(s[j].path.as_slice(), p, c)
            } else {
                !wild && cat_is(s[j].path.as_slice(), p, c)
            };
            if ok {
                return true;
            }
        }
        j += 1;
    }
    false
}

/// Each group of `src`, then `tail`, is covered by `d` (`spec_all_in`).
fn all_in(d: &[EmbedGroup], src: &[EmbedGroup], tail: &[u32]) -> (r: bool)
    ensures
        r == spec_all_in(d@, src@, tail@),
{
    let e: Vec<u32> = Vec::new();
    let mut k: usize = 0;
    while k < src.len()
        invariant
            k <= src@.len(),
            e@ == Seq::<u32>::empty(),
            forall|j: int| 0 <= j < k ==> spec_has(d@, #[trigger] src@[j].root, spec_grow(src@[j], tail@), src@[j].wild),
        decreases src.len() - k,
    {
        let g = &src[k];
        let ok = if g.wild {
            has_group(d, g.root, g.path.as_slice(), e.as_slice(), true)
        } else {
            has_group(d, g.root, g.path.as_slice(), tail, false)
        };
        proof {
            assert(g.path@ + e@ =~= g.path@);
        }
        if !ok {
            return false;
        }
        k += 1;
    }
    true
}

/// The possible groups of the binding include each group that the
/// instruction can give.
#[verifier::loop_isolation(false)]
fn group_ok(i: &EmbedInstr, gs: &[Vec<EmbedGroup>]) -> (r: bool)
    requires
        spec_instr_vars_ok(*i, gs@.len()),
    ensures
        r == spec_group_ok(*i, gs@),
{
    let e: Vec<u32> = Vec::new();
    proof {
        assert(e@ + e@ =~= Seq::<u32>::empty());
    }
    match i {
        EmbedInstr::Borrow { dst, x } => has_group(gs[*dst].as_slice(), *x, e.as_slice(), e.as_slice(), false),
        EmbedInstr::BorrowPath { dst, x, path } => {
            let r = has_group(gs[*dst].as_slice(), *x, path.as_slice(), e.as_slice(), false);
            proof {
                assert(path@ + e@ =~= path@);
            }
            r
        },
        EmbedInstr::Child { dst, src, label } => {
            let t: Vec<u32> = vec![*label];
            proof {
                assert(t@ =~= seq![*label]);
            }
            all_in(gs[*dst].as_slice(), gs[*src].as_slice(), t.as_slice())
        },
        EmbedInstr::Copy { dst, src } => all_in(gs[*dst].as_slice(), gs[*src].as_slice(), e.as_slice()),
        EmbedInstr::Load { dst, held, .. } => all_in(gs[*dst].as_slice(), gs[*held].as_slice(), e.as_slice()),
        _ => true,
    }
}

/// B2+: `v` is a closure value.
fn is_clo(cl: &[Option<Vec<(usize, bool)>>], v: usize) -> (r: bool)
    ensures
        r == spec_is_clo(cl@, v),
{
    v < cl.len() && cl[v].is_some()
}

/// Each reference parameter has a possible group (a place of the caller).
fn params_ok(b: &EmbedBody) -> (r: bool)
    requires
        forall|k: int| 0 <= k < b.params@.len() ==> #[trigger] b.params@[k] < b.groups@.len(),
    ensures
        r == forall|k: int|
            0 <= k < b.params@.len() && !spec_is_clo(b.clos@, b.params@[k]) ==> b.groups@[#[trigger] b.params@[k] as int]@.len()
                > 0,
{
    let mut k: usize = 0;
    while k < b.params.len()
        invariant
            k <= b.params@.len(),
            forall|j: int| 0 <= j < b.params@.len() ==> #[trigger] b.params@[j] < b.groups@.len(),
            forall|j: int|
                0 <= j < k && !spec_is_clo(b.clos@, b.params@[j]) ==> b.groups@[#[trigger] b.params@[j] as int]@.len() > 0,
        decreases b.params.len() - k,
    {
        let p = b.params[k];
        if !is_clo(b.clos.as_slice(), p) && b.groups[p].is_empty() {
            return false;
        }
        k += 1;
    }
    true
}

/// B2+: no argument is a closure value.
fn refs_ok(cl: &[Option<Vec<(usize, bool)>>], args: &[(usize, bool)]) -> (r: bool)
    ensures
        r == spec_refs(cl@, args@),
{
    let mut k: usize = 0;
    while k < args.len()
        invariant
            k <= args@.len(),
            forall|j: int| 0 <= j < k ==> !spec_is_clo(cl@, #[trigger] args@[j].0),
        decreases args.len() - k,
    {
        if is_clo(cl, args[k].0) {
            return false;
        }
        k += 1;
    }
    true
}

/// Two argument lists are equal.
fn same_args(a: &[(usize, bool)], b: &[(usize, bool)]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i].0 != b[i].0 || a[i].1 != b[i].1 {
            proof {
                assert(a@[i as int] != b@[i as int]);
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// B2+: `spec_is_wide`.
fn is_wide(wd: &[bool], c: usize) -> (r: bool)
    ensures
        r == spec_is_wide(wd@, c),
{
    c < wd.len() && wd[c]
}

/// B2+: `spec_cap_in`.
fn cap_in(a: &[(usize, bool)], x: (usize, bool)) -> (r: bool)
    ensures
        r == spec_cap_in(a@, x),
{
    let mut j: usize = 0;
    while j < a.len()
        invariant
            j <= a@.len(),
            forall|i: int| 0 <= i < j ==> !(#[trigger] a@[i].0 == x.0 && (x.1 ==> a@[i].1)),
        decreases a.len() - j,
    {
        if a[j].0 == x.0 && (!x.1 || a[j].1) {
            proof {
                assert(0 <= j < a@.len() && a@[j as int].0 == x.0 && (x.1 ==> a@[j as int].1));
            }
            return true;
        }
        j += 1;
    }
    false
}

/// B2+: `spec_cap_sub`.
fn cap_sub(a: &[(usize, bool)], b: &[(usize, bool)], wide: bool) -> (r: bool)
    ensures
        r == spec_cap_sub(a@, b@, wide),
{
    if !wide {
        return same_args(a, b);
    }
    let mut k: usize = 0;
    while k < b.len()
        invariant
            wide,
            k <= b@.len(),
            forall|i: int| 0 <= i < k ==> #[trigger] spec_cap_in(a@, b@[i]),
        decreases b.len() - k,
    {
        if !cap_in(a, b[k]) {
            proof {
                assert(!spec_cap_in(a@, b@[k as int]));
            }
            return false;
        }
        k += 1;
    }
    true
}

/// B2+: the captured references of the closure value `c`.
fn cap_list(cl: &[Option<Vec<(usize, bool)>>], c: usize) -> (r: &[(usize, bool)])
    requires
        spec_is_clo(cl@, c),
    ensures
        r@ == spec_caps(cl@, c),
{
    match &cl[c] {
        Some(cs) => cs.as_slice(),
        None => &[],
    }
}

/// B2+: `spec_kinds_ok` of one instruction.
#[verifier::loop_isolation(false)]
fn kinds_ok(i: &EmbedInstr, cl: &[Option<Vec<(usize, bool)>>], wd: &[bool]) -> (r: bool)
    ensures
        r == spec_kinds_ok(*i, cl@, wd@),
{
    match i {
        EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } | EmbedInstr::Ret { dst, .. } => !is_clo(
            cl,
            *dst,
        ),
        EmbedInstr::Child { dst, src, .. } | EmbedInstr::Copy { dst, src } => !is_clo(cl, *dst) && !is_clo(cl, *src),
        EmbedInstr::Load { dst, src, held } => !is_clo(cl, *dst) && !is_clo(cl, *src) && !is_clo(cl, *held),
        EmbedInstr::Read { src } | EmbedInstr::Write { src } => !is_clo(cl, *src),
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => refs_ok(cl, args.as_slice()),
        EmbedInstr::MkClosure { clo, caps } => {
            if !(is_clo(cl, *clo) && refs_ok(cl, caps.as_slice())) {
                return false;
            }
            cap_sub(cap_list(cl, *clo), caps.as_slice(), is_wide(wd, *clo))
        },
        EmbedInstr::CopyClo { dst, src } => {
            if !(is_clo(cl, *dst) && is_clo(cl, *src)) {
                return false;
            }
            if !is_wide(wd, *dst) && is_wide(wd, *src) {
                return false;
            }
            cap_sub(cap_list(cl, *dst), cap_list(cl, *src), is_wide(wd, *dst))
        },
        EmbedInstr::Invoke { clo, args } => is_clo(cl, *clo) && refs_ok(cl, args.as_slice()),
        EmbedInstr::InvokeRet { clo, .. } => is_clo(cl, *clo) && !is_wide(wd, *clo),
        EmbedInstr::CallClo { args, clos } => {
            if !refs_ok(cl, args.as_slice()) {
                return false;
            }
            let mut k: usize = 0;
            while k < clos.len()
                invariant
                    k <= clos@.len(),
                    forall|j: int| 0 <= j < k ==> spec_is_clo(cl@, #[trigger] clos@[j]),
                decreases clos.len() - k,
            {
                if !is_clo(cl, clos[k]) {
                    proof {
                        assert(!spec_is_clo(cl@, clos@[k as int]));
                    }
                    return false;
                }
                k += 1;
            }
            true
        },
        EmbedInstr::JoinClo { dst, srcs } => {
            if !is_clo(cl, *dst) {
                return false;
            }
            let mut k: usize = 0;
            while k < srcs.len()
                invariant
                    k <= srcs@.len(),
                    forall|j: int| 0 <= j < k ==> spec_is_clo(cl@, #[trigger] srcs@[j]),
                decreases srcs.len() - k,
            {
                if !is_clo(cl, srcs[k]) {
                    proof {
                        assert(!spec_is_clo(cl@, srcs@[k as int]));
                    }
                    return false;
                }
                k += 1;
            }
            if !is_wide(wd, *dst) {
                let mut k: usize = 0;
                while k < srcs.len()
                    invariant
                        k <= srcs@.len(),
                        forall|j: int| 0 <= j < k ==> !spec_is_wide(wd@, #[trigger] srcs@[j]),
                    decreases srcs.len() - k,
                {
                    if is_wide(wd, srcs[k]) {
                        proof {
                            assert(spec_is_wide(wd@, srcs@[k as int]));
                        }
                        return false;
                    }
                    k += 1;
                }
            }
            let all = cat_caps(cl, srcs.as_slice());
            cap_sub(cap_list(cl, *dst), all.as_slice(), is_wide(wd, *dst))
        },
        _ => true,
    }
}

/// B2+: `spec_cat_caps` of the closure values `cs`.
fn cat_caps(cl: &[Option<Vec<(usize, bool)>>], cs: &[usize]) -> (r: Vec<(usize, bool)>)
    ensures
        r@ == spec_cat_caps(cl@, cs@),
{
    let mut r: Vec<(usize, bool)> = Vec::new();
    let mut k: usize = 0;
    while k < cs.len()
        invariant
            k <= cs@.len(),
            r@ == spec_cat_caps(cl@, cs@.subrange(0, k as int)),
        decreases cs.len() - k,
    {
        push_caps(cl, cs[k], &mut r);
        proof {
            let s1 = cs@.subrange(0, k + 1);
            assert(s1.drop_last() =~= cs@.subrange(0, k as int));
            assert(s1.last() == cs@[k as int]);
        }
        k += 1;
    }
    proof {
        assert(cs@.subrange(0, cs@.len() as int) =~= cs@);
    }
    r
}

/// B2+: `spec_clos_shape` of the body.
#[verifier::loop_isolation(false)]
fn clos_shape_ok(b: &EmbedBody) -> (r: bool)
    ensures
        r == spec_clos_shape(*b),
{
    let cl = b.clos.as_slice();
    if cl.len() != b.groups.len() {
        return false;
    }
    let mut c: usize = 0;
    while c < cl.len()
        invariant
            c <= cl@.len(),
            cl@ == b.clos@,
            cl@.len() == b.groups@.len(),
            forall|d: int, k: int|
                0 <= d < c && cl@[d] is Some && 0 <= k < cl@[d]->0@.len() ==> #[trigger] cl@[d]->0@[k].0 < cl@.len()
                    && !spec_is_clo(cl@, cl@[d]->0@[k].0),
        decreases cl.len() - c,
    {
        if let Some(caps) = &cl[c] {
            let mut k: usize = 0;
            while k < caps.len()
                invariant
                    c < cl@.len(),
                    cl@[c as int] is Some,
                    caps@ == cl@[c as int]->0@,
                    k <= caps@.len(),
                    forall|d: int, j: int|
                        0 <= d < c && cl@[d] is Some && 0 <= j < cl@[d]->0@.len() ==> #[trigger] cl@[d]->0@[j].0
                            < cl@.len() && !spec_is_clo(cl@, cl@[d]->0@[j].0),
                    forall|j: int| 0 <= j < k ==> #[trigger] caps@[j].0 < cl@.len() && !spec_is_clo(cl@, caps@[j].0),
                decreases caps.len() - k,
            {
                if caps[k].0 >= cl.len() || is_clo(cl, caps[k].0) {
                    proof {
                        assert(caps@[k as int] == cl@[c as int]->0@[k as int]);
                        assert(!(cl@[c as int]->0@[k as int].0 < cl@.len() && !spec_is_clo(
                            cl@,
                            cl@[c as int]->0@[k as int].0,
                        )));
                    }
                    return false;
                }
                k += 1;
            }
        }
        c += 1;
    }
    true
}

/// Appends the captured references of `c` to `r`.
fn push_caps(cl: &[Option<Vec<(usize, bool)>>], c: usize, r: &mut Vec<(usize, bool)>)
    ensures
        final(r)@ == old(r)@ + spec_caps(cl@, c),
{
    let ghost r0 = r@;
    if c < cl.len() {
        if let Some(caps) = &cl[c] {
            let mut k: usize = 0;
            while k < caps.len()
                invariant
                    k <= caps@.len(),
                    r@ == r0 + caps@.subrange(0, k as int),
                decreases caps.len() - k,
            {
                r.push(caps[k]);
                k += 1;
                proof {
                    assert(r@ =~= r0 + caps@.subrange(0, k as int));
                };
            }
            proof {
                assert(caps@.subrange(0, caps@.len() as int) =~= caps@);
            }
            return;
        }
    }
    proof {
        assert(r@ =~= r0 + spec_caps(cl@, c));
    };
}

/// The captured references of `c` (`spec_caps`), as a list.
pub(crate) fn caps_of(cl: &[Option<Vec<(usize, bool)>>], c: usize) -> (r: Vec<(usize, bool)>)
    ensures
        r@ == spec_caps(cl@, c),
{
    let mut r: Vec<(usize, bool)> = Vec::new();
    push_caps(cl, c, &mut r);
    proof {
        assert(r@ =~= spec_caps(cl@, c));
    }
    r
}

/// A copy of an argument list.
fn copy_args(args: &[(usize, bool)]) -> (r: Vec<(usize, bool)>)
    ensures
        r@ == args@,
{
    let mut r: Vec<(usize, bool)> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant
            k <= args@.len(),
            r@ == args@.subrange(0, k as int),
        decreases args.len() - k,
    {
        r.push(args[k]);
        k += 1;
        proof {
            assert(r@ =~= args@.subrange(0, k as int));
        };
    }
    proof {
        assert(args@.subrange(0, args@.len() as int) =~= args@);
    }
    r
}

/// `spec_eff_args` of the instruction.
pub(crate) fn eff_args(i: &EmbedInstr, cl: &[Option<Vec<(usize, bool)>>]) -> (r: Vec<(usize, bool)>)
    ensures
        r@ == spec_eff_args(*i, cl@),
{
    match i {
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => copy_args(args.as_slice()),
        EmbedInstr::Invoke { clo, args } => {
            let mut r = copy_args(args.as_slice());
            push_caps(cl, *clo, &mut r);
            r
        },
        EmbedInstr::InvokeRet { clo, .. } => {
            let mut r: Vec<(usize, bool)> = Vec::new();
            push_caps(cl, *clo, &mut r);
            proof {
                assert(r@ =~= spec_caps(cl@, *clo));
            }
            r
        },
        EmbedInstr::CallClo { args, clos } => {
            let mut r = copy_args(args.as_slice());
            let mut k: usize = 0;
            while k < clos.len()
                invariant
                    k <= clos@.len(),
                    r@ == args@ + spec_cat_caps(cl@, clos@.subrange(0, k as int)),
                decreases clos.len() - k,
            {
                let ghost r0 = r@;
                push_caps(cl, clos[k], &mut r);
                proof {
                    let s1 = clos@.subrange(0, k + 1);
                    assert(s1.drop_last() =~= clos@.subrange(0, k as int));
                    assert(s1.last() == clos@[k as int]);
                    assert(spec_cat_caps(cl@, s1) == spec_cat_caps(cl@, clos@.subrange(0, k as int)) + spec_caps(
                        cl@,
                        clos@[k as int],
                    ));
                    assert(r@ =~= args@ + spec_cat_caps(cl@, s1));
                }
                k += 1;
            }
            proof {
                assert(clos@.subrange(0, clos@.len() as int) =~= clos@);
            }
            r
        },
        _ => Vec::new(),
    }
}

/// The captured references of the closure values `cs` are variables below
/// `nv`.
proof fn lemma_cat_caps_below(cl: Seq<Option<Vec<(usize, bool)>>>, cs: Seq<usize>, nv: nat)
    requires
        forall|c: int, k: int|
            0 <= c < cl.len() && cl[c] is Some && 0 <= k < cl[c]->0@.len() ==> #[trigger] cl[c]->0@[k].0 < nv,
    ensures
        forall|k: int| 0 <= k < spec_cat_caps(cl, cs).len() ==> #[trigger] spec_cat_caps(cl, cs)[k].0 < nv,
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        lemma_cat_caps_below(cl, init, nv);
        let a = spec_cat_caps(cl, init);
        let b = spec_caps(cl, cs.last());
        assert forall|k: int| 0 <= k < (a + b).len() implies #[trigger] (a + b)[k].0 < nv by {
            if k < a.len() {
                assert((a + b)[k] == a[k]);
            } else {
                assert((a + b)[k] == b[k - a.len()]);
                assert(cl[cs.last() as int]->0@[k - a.len()].0 < nv);
            }
        }
    }
}

/// The arguments that the instruction passes are variables below `nv`.
proof fn lemma_eff_below(i: EmbedInstr, cl: Seq<Option<Vec<(usize, bool)>>>, nv: nat)
    requires
        spec_instr_vars_ok(i, nv),
        forall|c: int, k: int|
            0 <= c < cl.len() && cl[c] is Some && 0 <= k < cl[c]->0@.len() ==> #[trigger] cl[c]->0@[k].0 < nv,
    ensures
        forall|k: int| 0 <= k < spec_eff_args(i, cl).len() ==> #[trigger] spec_eff_args(i, cl)[k].0 < nv,
{
    let e = spec_eff_args(i, cl);
    match i {
        EmbedInstr::Invoke { clo, args } => {
            let b = spec_caps(cl, clo);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k].0 < nv by {
                if k < args@.len() {
                    assert(e[k] == args@[k]);
                } else {
                    assert(e[k] == b[k - args@.len()]);
                    assert(cl[clo as int]->0@[k - args@.len()].0 < nv);
                }
            }
        },
        EmbedInstr::InvokeRet { clo, .. } => {
            let b = spec_caps(cl, clo);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k].0 < nv by {
                assert(cl[clo as int]->0@[k].0 < nv);
            }
        },
        EmbedInstr::CallClo { args, clos } => {
            let b = spec_cat_caps(cl, clos@);
            lemma_cat_caps_below(cl, clos@, nv);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] e[k].0 < nv by {
                if k < args@.len() {
                    assert(e[k] == args@[k]);
                } else {
                    assert(e[k] == b[k - args@.len()]);
                }
            }
        },
        _ => {},
    }
}

/// A mutation of group `m` invalidates a group of the group with root
/// `root`, the first `len` labels of `p` and the flag `wild`
/// (`spec_below_at`).
fn below_at(m: &EmbedGroup, root: usize, p: &[u32], len: usize, wild: bool) -> (r: bool)
    requires
        len <= p@.len(),
    ensures
        r == spec_below_at(*m, root, p@.subrange(0, len as int), wild),
{
    let ghost q = p@.subrange(0, len as int);
    if m.root != root {
        return false;
    }
    let ml = m.path.len();
    let n = if ml < len { ml } else { len };
    let eq = same_upto(m.path.as_slice(), p, n);
    proof {
        assert(q.subrange(0, n as int) =~= p@.subrange(0, n as int));
        if ml <= len {
            assert(m.path@.subrange(0, n as int) =~= m.path@);
            if spec_prefix(q, m.path@) {
                assert(q.len() == m.path@.len());
                assert(q =~= m.path@.subrange(0, len as int));
                assert(q.subrange(0, ml as int) =~= q);
            }
        } else {
            assert(q.subrange(0, n as int) =~= q);
            assert(!spec_prefix(m.path@, q));
        }
    }
    if wild {
        eq
    } else {
        ml < len && eq
    }
}

/// Path `a` is path `b`, then path `c`.
fn cat_is(a: &[u32], b: &[u32], c: &[u32]) -> (r: bool)
    ensures
        r == (a@ == b@ + c@),
{
    if a.len() < b.len() || a.len() - b.len() != c.len() {
        proof {
            if a@ == b@ + c@ {
                assert(a@.len() == b@.len() + c@.len());
            }
        }
        return false;
    }
    let mut j: usize = 0;
    while j < a.len()
        invariant
            a@.len() == b@.len() + c@.len(),
            j <= a@.len(),
            forall|k: int| 0 <= k < j ==> a@[k] == (b@ + c@)[k],
        decreases a.len() - j,
    {
        let want = if j < b.len() { b[j] } else { c[j - b.len()] };
        if a[j] != want {
            proof {
                if j < b@.len() {
                    assert((b@ + c@)[j as int] == b@[j as int]);
                } else {
                    assert((b@ + c@)[j as int] == c@[j - b@.len()]);
                }
                assert(a@[j as int] != (b@ + c@)[j as int]);
            }
            return false;
        }
        j += 1;
    }
    proof {
        assert(a@ =~= b@ + c@);
    }
    true
}

/// The result of a `CallRet` fits the groups `d` (`spec_result_ok`).
fn result_ok(args: &[(usize, bool)], arg: usize, path: &[u32], gs: &[Vec<EmbedGroup>], d: &[EmbedGroup]) -> (r: bool)
    requires
        arg < args@.len(),
        forall|j: int| 0 <= j < args@.len() ==> #[trigger] args@[j].0 < gs@.len(),
    ensures
        r == spec_result_ok(args@, arg, path@, gs@, d@),
{
    all_in(d, gs[args[arg].0].as_slice(), path)
}

/// A mutation of one group of `ms` invalidates a group of the group
/// `(root, p, wild)`, with `p` the first `len` labels
/// (`spec_set_below_at`).
fn set_below_at(ms: &[EmbedGroup], root: usize, p: &[u32], len: usize, wild: bool) -> (r: bool)
    requires
        len <= p@.len(),
    ensures
        r == spec_set_below_at(ms@, root, p@.subrange(0, len as int), wild),
{
    let mut a: usize = 0;
    while a < ms.len()
        invariant
            len <= p@.len(),
            a <= ms@.len(),
            forall|k: int| 0 <= k < a ==> !#[trigger] spec_below_at(ms@[k], root, p@.subrange(0, len as int), wild),
        decreases ms.len() - a,
    {
        if below_at(&ms[a], root, p, len, wild) {
            return true;
        }
        a += 1;
    }
    false
}

/// The anchor of a `CallRet` survives the call for the group `ga` of the
/// argument (`spec_anchor_one`).
#[verifier::loop_isolation(false)]
fn anchor_one(args: &[(usize, bool)], up: usize, gs: &[Vec<EmbedGroup>], ga: &EmbedGroup, own: usize) -> (r: bool)
    requires
        forall|j: int| 0 <= j < args@.len() ==> #[trigger] args@[j].0 < gs@.len(),
    ensures
        r == spec_anchor_one(args@, up, gs@, *ga, own),
{
    if up > ga.path.len() {
        return false;
    }
    let len = ga.path.len() - up;
    let mut k: usize = 0;
    while k < args.len()
        invariant
            k <= args@.len(),
            up <= ga.path@.len(),
            len == ga.path@.len() - up,
            forall|i: int|
                0 <= i < k && args@[i].1 && args@[i].0 != own ==> !#[trigger] spec_set_below_at(
                    gs@[args@[i].0 as int]@,
                    ga.root,
                    ga.path@.subrange(0, len as int),
                    ga.wild,
                ),
        decreases args.len() - k,
    {
        if args[k].1 && args[k].0 != own && set_below_at(gs[args[k].0].as_slice(), ga.root, ga.path.as_slice(), len, ga.wild) {
            return false;
        }
        k += 1;
    }
    true
}

/// The anchor of a `CallRet` survives the call (`spec_anchor_ok`).
#[verifier::loop_isolation(false)]
fn anchor_ok(args: &[(usize, bool)], arg: usize, up: usize, gs: &[Vec<EmbedGroup>]) -> (r: bool)
    requires
        arg < args@.len(),
        forall|j: int| 0 <= j < args@.len() ==> #[trigger] args@[j].0 < gs@.len(),
    ensures
        r == spec_anchor_ok(args@, arg, up, gs@),
{
    let s = gs[args[arg].0].as_slice();
    let mut q: usize = 0;
    while q < s.len()
        invariant
            s@ == gs@[args@[arg as int].0 as int]@,
            q <= s@.len(),
            forall|k: int| 0 <= k < q ==> #[trigger] spec_anchor_one(args@, up, gs@, s@[k], args@[arg as int].0),
        decreases s.len() - q,
    {
        if !anchor_one(args, up, gs, &s[q], args[arg].0) {
            return false;
        }
        q += 1;
    }
    true
}

/// The anchor of an `InvokeRet` survives the run for the group `ga` of the
/// captured reference (`spec_anchor_cap_one`).
#[verifier::loop_isolation(false)]
fn anchor_cap_one(caps: &[(usize, bool)], up: usize, gs: &[Vec<EmbedGroup>], ga: &EmbedGroup) -> (r: bool)
    requires
        forall|j: int| 0 <= j < caps@.len() ==> #[trigger] caps@[j].0 < gs@.len(),
    ensures
        r == spec_anchor_cap_one(caps@, up, gs@, *ga),
{
    if up > ga.path.len() {
        return false;
    }
    let len = ga.path.len() - up;
    let mut k: usize = 0;
    while k < caps.len()
        invariant
            k <= caps@.len(),
            up <= ga.path@.len(),
            len == ga.path@.len() - up,
            forall|i: int|
                0 <= i < k && caps@[i].1 ==> !#[trigger] spec_set_below_at(
                    gs@[caps@[i].0 as int]@,
                    ga.root,
                    ga.path@.take(len as int),
                    ga.wild,
                ),
        decreases caps.len() - k,
    {
        if caps[k].1 && set_below_at(gs[caps[k].0].as_slice(), ga.root, ga.path.as_slice(), len, ga.wild) {
            return false;
        }
        k += 1;
    }
    true
}

/// The anchor of an `InvokeRet` with the captured references `caps`
/// survives the run (`spec_anchor_caps`).
#[verifier::loop_isolation(false)]
fn anchor_caps(caps: &[(usize, bool)], arg: usize, up: usize, gs: &[Vec<EmbedGroup>]) -> (r: bool)
    ensures
        r ==> spec_anchor_caps(caps@, arg, up, gs@),
{
    if arg >= caps.len() || !args_below(caps, gs.len()) {
        return false;
    }
    let s = gs[caps[arg].0].as_slice();
    let mut q: usize = 0;
    while q < s.len()
        invariant
            arg < caps@.len(),
            forall|j: int| 0 <= j < caps@.len() ==> #[trigger] caps@[j].0 < gs@.len(),
            s@ == gs@[caps@[arg as int].0 as int]@,
            q <= s@.len(),
            forall|k: int| 0 <= k < q ==> #[trigger] spec_anchor_cap_one(caps@, up, gs@, s@[k]),
        decreases s.len() - q,
    {
        if !anchor_cap_one(caps, up, gs, &s[q]) {
            return false;
        }
        q += 1;
    }
    true
}

/// Each `Ret` node fits its call (`spec_ret_node_ok`). Returns the first
/// node that does not.
#[verifier::loop_isolation(false)]
fn ret_missing(b: &EmbedBody) -> (r: Option<usize>)
    requires
        forall|n: int| 0 <= n < b.nodes@.len() ==> #[trigger] spec_node_shape(
            b.nodes@[n],
            b.nodes@.len() as nat,
            b.groups@.len() as nat,
        ),
    ensures
        r is None ==> forall|n: int| 0 <= n < b.nodes@.len() ==> #[trigger] spec_ret_node_ok(*b, n),
{
    let nn = b.nodes.len();
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            n <= nn,
            forall|k: int| 0 <= k < n ==> #[trigger] spec_ret_node_ok(*b, k),
        decreases nn - n,
    {
        if let EmbedInstr::CallRet { args, arg, up, .. } = &b.nodes[n].instr {
            proof {
                assert(spec_node_shape(b.nodes@[n as int], nn as nat, b.groups@.len() as nat));
            }
            if !anchor_ok(args.as_slice(), *arg, *up, b.groups.as_slice()) {
                return Some(n);
            }
        }
        if let EmbedInstr::InvokeRet { clo, arg, up, .. } = &b.nodes[n].instr {
            let caps = caps_of(b.clos.as_slice(), *clo);
            if !anchor_caps(caps.as_slice(), *arg, *up, b.groups.as_slice()) {
                return Some(n);
            }
        }
        if let EmbedInstr::Ret { dst, call } = &b.nodes[n].instr {
            let c = *call;
            if c >= nn || !holds(b.nodes[c].succs.as_slice(), n) {
                return Some(n);
            }
            // No other node goes into node `n`.
            let mut m: usize = 0;
            while m < nn
                invariant
                    nn == b.nodes@.len(),
                    m <= nn,
                    c < nn,
                    forall|mm: int, j: int|
                        0 <= mm < m && 0 <= j < b.nodes@[mm].succs@.len() && #[trigger] b.nodes@[mm].succs@[j]
                            == n ==> mm == c as int,
                decreases nn - m,
            {
                if m != c && holds(b.nodes[m].succs.as_slice(), n) {
                    return Some(n);
                }
                proof {
                    if m != c {
                        assert forall|j: int| 0 <= j < b.nodes@[m as int].succs@.len() implies b.nodes@[m as int].succs@[j] != n by {
                            if b.nodes@[m as int].succs@[j] == n {
                                assert(b.nodes@[m as int].succs@.contains(n));
                            }
                        }
                    }
                }
                m += 1;
            }
            let ok = match &b.nodes[c].instr {
                EmbedInstr::CallRet { args, arg, path, .. } => {
                    proof {
                        assert(spec_node_shape(b.nodes@[c as int], nn as nat, b.groups@.len() as nat));
                        assert(spec_node_shape(b.nodes@[n as int], nn as nat, b.groups@.len() as nat));
                    }
                    result_ok(args.as_slice(), *arg, path.as_slice(), b.groups.as_slice(), b.groups[*dst].as_slice())
                },
                EmbedInstr::InvokeRet { clo, arg, path, .. } => {
                    proof {
                        assert(spec_node_shape(b.nodes@[n as int], nn as nat, b.groups@.len() as nat));
                    }
                    let caps = caps_of(b.clos.as_slice(), *clo);
                    *arg < caps.len() && args_below(caps.as_slice(), b.groups.len()) && result_ok(
                        caps.as_slice(),
                        *arg,
                        path.as_slice(),
                        b.groups.as_slice(),
                        b.groups[*dst].as_slice(),
                    )
                },
                _ => false,
            };
            if !ok {
                return Some(n);
            }
            proof {
                assert(spec_ret_node_ok(*b, n as int));
            };
        }
        n += 1;
    }
    None
}

/// A mutation of one group of `ms` invalidates a group of `p`.
fn set_below(ms: &[EmbedGroup], p: &EmbedGroup) -> (r: bool)
    ensures
        r == spec_set_below(ms@, *p),
{
    let mut a: usize = 0;
    while a < ms.len()
        invariant
            a <= ms@.len(),
            forall|k: int| 0 <= k < a ==> !#[trigger] spec_below(ms@[k], *p),
        decreases ms.len() - a,
    {
        if below(&ms[a], p) {
            return true;
        }
        a += 1;
    }
    false
}

/// `spec_inv_group` of group `p`, with the arguments `eff` of the
/// instruction.
#[verifier::loop_isolation(false)]
fn inv_group(
    i: &EmbedInstr,
    eff: &[(usize, bool)],
    nexp: usize,
    own: Option<usize>,
    gs: &[Vec<EmbedGroup>],
    p: &EmbedGroup,
    Ghost(cl): Ghost<Seq<VarKind>>,
) -> (r: bool)
    requires
        eff@ == spec_eff_args(*i, cl),
        nexp as int == spec_explicit(*i),
        forall|k: int| 0 <= k < eff@.len() ==> #[trigger] eff@[k].0 < gs@.len(),
    ensures
        r == spec_inv_group(*i, gs@, cl, own, *p),
{
    if let EmbedInstr::Free { x } = i {
        return p.root == *x;
    }
    let mut k: usize = 0;
    while k < eff.len()
        invariant
            k <= eff@.len(),
            eff@ == spec_eff_args(*i, cl),
            nexp as int == spec_explicit(*i),
            forall|j: int| 0 <= j < eff@.len() ==> #[trigger] eff@[j].0 < gs@.len(),
            forall|j: int|
                0 <= j < k ==> !(eff@[j].1 && !spec_is_own(*i, cl, own, j) && #[trigger] spec_set_below(
                    gs@[eff@[j].0 as int]@,
                    *p,
                )),
        decreases eff.len() - k,
    {
        let mine = k < nexp && own == Some(eff[k].0);
        if eff[k].1 && !mine && set_below(gs[eff[k].0].as_slice(), p) {
            proof {
                assert(spec_eff_args(*i, cl)[k as int] == eff@[k as int]);
                assert(spec_set_below(gs@[spec_eff_args(*i, cl)[k as int].0 as int]@, *p));
            }
            return true;
        }
        k += 1;
    }
    false
}

/// The number of explicit arguments of the instruction (`spec_explicit`).
fn explicit(i: &EmbedInstr) -> (r: usize)
    ensures
        r as int == spec_explicit(*i),
{
    match i {
        EmbedInstr::Call { args }
        | EmbedInstr::CallRet { args, .. }
        | EmbedInstr::Invoke { args, .. }
        | EmbedInstr::CallClo { args, .. } => args.len(),
        _ => 0,
    }
}

/// `spec_inv_set` of the set `s`, with the arguments `eff` of the
/// instruction.
fn inv_set(
    i: &EmbedInstr,
    eff: &[(usize, bool)],
    nexp: usize,
    own: Option<usize>,
    gs: &[Vec<EmbedGroup>],
    s: &[EmbedGroup],
    Ghost(cl): Ghost<Seq<VarKind>>,
) -> (r: bool)
    requires
        eff@ == spec_eff_args(*i, cl),
        nexp as int == spec_explicit(*i),
        forall|k: int| 0 <= k < eff@.len() ==> #[trigger] eff@[k].0 < gs@.len(),
    ensures
        r == spec_inv_set(*i, gs@, cl, own, s@),
{
    let mut q: usize = 0;
    while q < s.len()
        invariant
            q <= s@.len(),
            eff@ == spec_eff_args(*i, cl),
            nexp as int == spec_explicit(*i),
            forall|k: int| 0 <= k < eff@.len() ==> #[trigger] eff@[k].0 < gs@.len(),
            forall|k: int| 0 <= k < q ==> !#[trigger] spec_inv_group(*i, gs@, cl, own, s@[k]),
        decreases s.len() - q,
    {
        if inv_group(i, eff, nexp, own, gs, &s[q], Ghost(cl)) {
            return true;
        }
        q += 1;
    }
    false
}

/// The checker invalidates each variable that the instruction
/// invalidates: a reference with a possible group below a possible group
/// of a mutable argument, a closure value with such a captured group, and
/// each one with a possible group with the root of a `Free`. Returns the
/// first variable that it misses.
#[verifier::loop_isolation(false)]
fn gen_missing(i: &EmbedInstr, gs: &[Vec<EmbedGroup>], cl: &[Option<Vec<(usize, bool)>>], gen: &[usize]) -> (r: Option<
    usize,
>)
    requires
        spec_instr_vars_ok(*i, gs@.len()),
        cl@.len() == gs@.len(),
        forall|c: int, k: int|
            0 <= c < cl@.len() && cl@[c] is Some && 0 <= k < cl@[c]->0@.len() ==> #[trigger] cl@[c]->0@[k].0
                < cl@.len() && !spec_is_clo(cl@, cl@[c]->0@[k].0),
    ensures
        r is None <==> forall|v: usize|
            v < gs@.len() && #[trigger] spec_invalidates(*i, gs@, cl@, v) ==> gen@.contains(v),
{
    let eff = eff_args(i, cl);
    let nexp = explicit(i);
    proof {
        lemma_eff_below(*i, cl@, gs@.len() as nat);
    }
    let mut v: usize = 0;
    while v < gs.len()
        invariant
            v <= gs@.len(),
            eff@ == spec_eff_args(*i, cl@),
            nexp as int == spec_explicit(*i),
            forall|k: int| 0 <= k < eff@.len() ==> #[trigger] eff@[k].0 < gs@.len(),
            forall|w: usize| w < v && #[trigger] spec_invalidates(*i, gs@, cl@, w) ==> gen@.contains(w),
        decreases gs.len() - v,
    {
        let hit = match &cl[v] {
            Some(caps) => {
                let mut found = false;
                let mut j: usize = 0;
                while j < caps.len()
                    invariant
                        cl@[v as int] is Some,
                        caps@ == cl@[v as int]->0@,
                        j <= caps@.len(),
                        found ==> exists|jj: int|
                            0 <= jj < caps@.len() && #[trigger] spec_inv_set(*i, gs@, cl@, None, gs@[caps@[jj].0 as int]@),
                        !found ==> forall|jj: int|
                            0 <= jj < j ==> !#[trigger] spec_inv_set(*i, gs@, cl@, None, gs@[caps@[jj].0 as int]@),
                    decreases caps.len() - j,
                {
                    proof {
                        assert(cl@[v as int]->0@[j as int].0 < cl@.len());
                    }
                    if !found && inv_set(i, eff.as_slice(), nexp, None, gs, gs[caps[j].0].as_slice(), Ghost(cl@)) {
                        found = true;
                    }
                    j += 1;
                }
                proof {
                    assert(spec_is_clo(cl@, v));
                    assert(spec_caps(cl@, v) == caps@);
                }
                found
            },
            None => inv_set(i, eff.as_slice(), nexp, Some(v), gs, gs[v].as_slice(), Ghost(cl@)),
        };
        proof {
            assert(hit == spec_invalidates(*i, gs@, cl@, v));
        }
        if hit && !holds(gen, v) {
            return Some(v);
        }
        v += 1;
    }
    None
}

/// B1+: `spec_next_live` of one local.
fn next_live(i: &EmbedInstr, row: &[bool], x: usize) -> (r: bool)
    requires
        x < row@.len(),
    ensures
        r == spec_next_live(*i, row@, x as int),
{
    match i {
        EmbedInstr::Alloc { x: y } => if x == *y { true } else { row[x] },
        EmbedInstr::Free { x: y } => if x == *y { false } else { row[x] },
        _ => row[x],
    }
}

/// B1+: the locals of the body fit `spec_locals_ok`.
#[verifier::loop_isolation(false)]
fn live_ok(b: &EmbedBody) -> (r: bool)
    requires
        forall|n: int| 0 <= n < b.nodes@.len() ==> #[trigger] spec_node_shape(
            b.nodes@[n],
            b.nodes@.len() as nat,
            b.groups@.len() as nat,
        ),
    ensures
        r ==> spec_locals_ok(*b),
{
    let nn = b.nodes.len();
    let nl = b.nl;
    if b.live.len() != nn {
        return false;
    }
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            nn == b.live@.len(),
            n <= nn,
            forall|k: int| 0 <= k < n ==> (#[trigger] b.live@[k])@.len() == nl,
        decreases nn - n,
    {
        if b.live[n].len() != nl {
            return false;
        }
        n += 1;
    }
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            nn == b.live@.len(),
            n <= nn,
            forall|k: int| 0 <= k < nn ==> (#[trigger] b.live@[k])@.len() == nl,
            forall|k: int| 0 <= k < n ==> #[trigger] spec_instr_live_ok(b.nodes@[k].instr, b.live@[k]@, nl as nat),
            forall|k: int, j: int, x: int|
                0 <= k < n && 0 <= j < b.nodes@[k].succs@.len() && 0 <= x < nl ==> #[trigger] b.live@[b.nodes@[k].succs@[
                    j
                ] as int]@[x] == spec_next_live(b.nodes@[k].instr, b.live@[k]@, x),
        decreases nn - n,
    {
        let d = &b.nodes[n];
        let row = &b.live[n];
        let ok = match &d.instr {
            EmbedInstr::Borrow { x, .. } | EmbedInstr::BorrowPath { x, .. } | EmbedInstr::Free { x } => *x < nl
                && row[*x],
            EmbedInstr::Alloc { x } => *x < nl && !row[*x],
            _ => true,
        };
        if !ok {
            return false;
        }
        proof {
            assert(spec_node_shape(b.nodes@[n as int], nn as nat, b.groups@.len() as nat));
        }
        let mut j: usize = 0;
        while j < d.succs.len()
            invariant
                j <= d.succs@.len(),
                forall|jj: int| 0 <= jj < d.succs@.len() ==> #[trigger] d.succs@[jj] < nn,
                forall|jj: int, x: int|
                    0 <= jj < j && 0 <= x < nl ==> #[trigger] b.live@[d.succs@[jj] as int]@[x] == spec_next_live(
                        d.instr,
                        row@,
                        x,
                    ),
            decreases d.succs.len() - j,
        {
            let m = d.succs[j];
            let next = &b.live[m];
            let mut x: usize = 0;
            while x < nl
                invariant
                    x <= nl,
                    next@.len() == nl,
                    row@.len() == nl,
                    forall|y: int| 0 <= y < x ==> #[trigger] next@[y] == spec_next_live(d.instr, row@, y),
                decreases nl - x,
            {
                if next[x] != next_live(&d.instr, row.as_slice(), x) {
                    return false;
                }
                x += 1;
            }
            j += 1;
        }
        n += 1;
    }
    true
}

/// The nodes where variable `v` can be unbound: the entry, each node that
/// ends `v`, and each node on a path from them whose nodes before do not
/// bind `v`. Returns the flags of the nodes.
fn unbound_nodes(b: &EmbedBody, v: usize, param: bool) -> (r: Vec<bool>)
    requires
        0 < b.nodes@.len(),
        forall|n: int| 0 <= n < b.nodes@.len() ==> #[trigger] spec_node_shape(
            b.nodes@[n],
            b.nodes@.len() as nat,
            b.groups@.len() as nat,
        ),
    ensures
        r@.len() == b.nodes@.len(),
        !param ==> r@[0],
        forall|n: int| 0 <= n < b.nodes@.len() && #[trigger] spec_ends(b.nodes@[n], v) && !(n == 0 && param) ==> r@[n],
        forall|n: int, j: int|
            #![trigger r@[n], b.nodes@[n].succs@[j]]
            0 <= n < b.nodes@.len() && 0 <= j < b.nodes@[n].succs@.len() && r@[n] && !spec_binds(
                b.nodes@[n].instr,
                v,
            ) ==> r@[b.nodes@[n].succs@[j] as int],
{
    let nn = b.nodes.len();
    let mut seen: Vec<bool> = Vec::new();
    let mut stack: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < nn
        invariant
            nn == b.nodes@.len(),
            i <= nn,
            seen@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] seen@[k] == (if k == 0 {
                !param
            } else {
                spec_ends(b.nodes@[k], v)
            }),
            forall|k: int| 0 <= k < stack@.len() ==> #[trigger] stack@[k] < i && seen@[stack@[k] as int],
            forall|k: int| 0 <= k < i && #[trigger] seen@[k] ==> stack@.contains(k as usize),
        decreases nn - i,
    {
        let start = if i == 0 {
            !param
        } else {
            holds(b.nodes[i].kill.as_slice(), v) && !binds_var(&b.nodes[i].instr, v)
        };
        seen.push(start);
        if start {
            let ghost st0 = stack@;
            stack.push(i);
            proof {
                assert(stack@[stack@.len() - 1] == i);
                assert forall|k: int| 0 <= k < i && #[trigger] seen@[k] implies stack@.contains(k as usize) by {
                    let m = choose|m: int| 0 <= m < st0.len() && st0[m] == k as usize;
                    assert(stack@[m] == k as usize);
                }
            };
        }
        proof {
            assert(seen@[i as int] == (if i == 0 {
                !param
            } else {
                spec_ends(b.nodes@[i as int], v)
            }));
        }
        i += 1;
    }
    // Each node goes on the stack at most once, so `nn + 1` pops are
    // enough. If the fuel ends first, each node counts as unbound.
    let mut fuel: usize = nn;
    let ghost mut done: Seq<bool> = Seq::new(nn as nat, |k: int| false);
    while !stack.is_empty()
        invariant
            nn == b.nodes@.len(),
            0 < nn,
            seen@.len() == nn,
            done.len() == nn,
            !param ==> seen@[0],
            forall|n: int| 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], v) && !(n == 0 && param) ==> seen@[n],
            forall|n: int| 0 <= n < nn ==> #[trigger] spec_node_shape(
                b.nodes@[n],
                nn as nat,
                b.groups@.len() as nat,
            ),
            forall|k: int| 0 <= k < stack@.len() ==> #[trigger] stack@[k] < nn && seen@[stack@[k] as int],
            forall|n: int| 0 <= n < nn && #[trigger] done[n] ==> seen@[n],
            forall|n: int| 0 <= n < nn && #[trigger] seen@[n] && !done[n] ==> stack@.contains(n as usize),
            forall|n: int, j: int|
                #![trigger done[n], b.nodes@[n].succs@[j]]
                0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && done[n] && !spec_binds(b.nodes@[n].instr, v)
                    ==> seen@[b.nodes@[n].succs@[j] as int],
        ensures
            stack@.len() == 0,
        decreases fuel,
    {
        if fuel == 0 {
            let mut all: Vec<bool> = Vec::new();
            let mut k: usize = 0;
            while k < nn
                invariant
                    k <= nn,
                    all@.len() == k,
                    forall|i: int| 0 <= i < k ==> #[trigger] all@[i],
                decreases nn - k,
            {
                all.push(true);
                k += 1;
            }
            proof {
                assert forall|n: int| 0 <= n < b.nodes@.len() && #[trigger] spec_ends(b.nodes@[n], v) && !(n == 0 && param) implies all@[n] by {}
                assert forall|n: int, j: int|
                    #![trigger all@[n], b.nodes@[n].succs@[j]]
                    0 <= n < b.nodes@.len() && 0 <= j < b.nodes@[n].succs@.len() && all@[n] && !spec_binds(
                        b.nodes@[n].instr,
                        v,
                    ) implies all@[b.nodes@[n].succs@[j] as int] by {
                    assert(spec_node_shape(b.nodes@[n], nn as nat, b.groups@.len() as nat));
                    assert(b.nodes@[n].succs@[j] < nn);
                }
            }
            return all;
        }
        fuel -= 1;
        let ghost st0 = stack@;
        let Some(p) = stack.pop() else { break };
        proof {
            assert(st0 == stack@.push(p));
            assert forall|n: int| 0 <= n < nn && seen@[n] && !done[n] && n != p as int implies stack@.contains(
                n as usize,
            ) by {
                assert(st0.contains(n as usize));
                let k = choose|k: int| 0 <= k < st0.len() && st0[k] == n as usize;
                if k < stack@.len() {
                    assert(stack@[k] == n as usize);
                }
            }
        }
        let ghost s0 = seen@;
        if !binds_var(&b.nodes[p].instr, v) {
            let succs = &b.nodes[p].succs;
            let mut j: usize = 0;
            while j < succs.len()
                invariant
                    nn == b.nodes@.len(),
                    p < nn,
                    done.len() == nn,
                    succs == b.nodes@[p as int].succs,
                    spec_node_shape(b.nodes@[p as int], nn as nat, b.groups@.len() as nat),
                    seen@.len() == nn,
                    j <= succs@.len(),
                    forall|k: int| 0 <= k < j ==> seen@[#[trigger] succs@[k] as int],
                    forall|n: int| 0 <= n < nn && #[trigger] s0[n] ==> seen@[n],
                    forall|k: int| 0 <= k < stack@.len() ==> #[trigger] stack@[k] < nn && seen@[stack@[k] as int],
                    forall|n: int| 0 <= n < nn && #[trigger] done[n] ==> seen@[n],
                    seen@[p as int],
                    forall|n: int|
                        0 <= n < nn && #[trigger] seen@[n] && !done[n] && n != p as int ==> stack@.contains(n as usize),
                decreases succs.len() - j,
            {
                let q = succs[j];
                proof {
                    assert(succs@[j as int] < nn);
                }
                if !seen[q] {
                    let ghost st1 = stack@;
                    seen.set(q, true);
                    stack.push(q);
                    proof {
                        assert(stack@[stack@.len() - 1] == q);
                        assert forall|n: int|
                            0 <= n < nn && #[trigger] seen@[n] && !done[n] && n != p as int implies stack@.contains(
                            n as usize,
                        ) by {
                            if n != q as int {
                                let k = choose|k: int| 0 <= k < st1.len() && st1[k] == n as usize;
                                assert(stack@[k] == n as usize);
                            }
                        }
                    };
                }
                j += 1;
            }
            proof {
                assert forall|k: int| 0 <= k < b.nodes@[p as int].succs@.len() implies seen@[
                    #[trigger] b.nodes@[p as int].succs@[k] as int] by {
                    assert(seen@[succs@[k] as int]);
                }
            };
        }
        proof {
            let ghost done0 = done;
            done = done.update(p as int, true);
            assert forall|n: int, j: int|
                #![trigger done[n], b.nodes@[n].succs@[j]]
                0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && done[n] && !spec_binds(b.nodes@[n].instr, v)
                    implies seen@[b.nodes@[n].succs@[j] as int] by {
                if n == p as int {
                    assert(!spec_binds(b.nodes@[p as int].instr, v));
                    assert(seen@[b.nodes@[p as int].succs@[j] as int]);
                } else {
                    assert(done0[n]);
                    assert(spec_node_shape(b.nodes@[n], nn as nat, b.groups@.len() as nat));
                    assert(b.nodes@[n].succs@[j] < nn);
                    assert(s0[b.nodes@[n].succs@[j] as int]);
                    assert(seen@[b.nodes@[n].succs@[j] as int]);
                }
            }
        };
    }
    proof {
        assert forall|n: int, j: int|
            #![trigger seen@[n], b.nodes@[n].succs@[j]]
            0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && seen@[n] && !spec_binds(b.nodes@[n].instr, v)
                implies seen@[b.nodes@[n].succs@[j] as int] by {
            if !done[n] {
                assert(stack@.contains(n as usize));
            }
        }
    }
    seen
}

/// The broken rules of body `b`. If the result is empty, the mirror is
/// well formed, its facts are the facts of its instructions, and each use
/// is at a node where the variable is bound.
#[verifier::loop_isolation(false)]
pub fn embed_errors(b: &EmbedBody) -> (r: Vec<EmbedError>)
    ensures
        r@.len() == 0 ==> spec_embed_ok(*b) && exists|unb: spec_fn(int, int) -> bool| spec_bound_ok(*b, unb),
{
    let nn = b.nodes.len();
    let nv = b.groups.len();
    let mut out: Vec<EmbedError> = Vec::new();
    if nn == 0 {
        out.push(EmbedError::Shape { node: 0 });
        return out;
    }
    if !all_below(b.params.as_slice(), nv) {
        out.push(EmbedError::Shape { node: 0 });
        return out;
    }
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            nv == b.groups@.len(),
            n <= nn,
            forall|k: int| 0 <= k < n ==> #[trigger] spec_node_shape(b.nodes@[k], nn as nat, nv as nat),
        decreases nn - n,
    {
        let d = &b.nodes[n];
        if !(all_below(d.succs.as_slice(), nn) && all_below(d.kill.as_slice(), nv) && all_below(
            d.uses.as_slice(),
            nv,
        ) && all_below(d.gen.as_slice(), nv) && instr_vars_ok(&d.instr, nv) && !holds(d.succs.as_slice(), 0)) {
            out.push(EmbedError::Shape { node: n });
            return out;
        }
        proof {
            assert forall|j: int| 0 <= j < d.succs@.len() implies #[trigger] d.succs@[j] != 0 by {
                assert(!d.succs@.contains(0));
                if d.succs@[j] == 0 {
                    assert(d.succs@.contains(d.succs@[j]));
                }
            }
        }
        n += 1;
    }
    if !clos_shape_ok(b) {
        out.push(EmbedError::Shape { node: 0 });
        return out;
    }
    if !params_ok(b) {
        out.push(EmbedError::Shape { node: 0 });
        return out;
    }
    let mut n: usize = 0;
    while n < nn
        invariant
            nn == b.nodes@.len(),
            nv == b.groups@.len(),
            n <= nn,
            spec_clos_shape(*b),
            forall|k: int| 0 <= k < nn ==> #[trigger] spec_node_shape(b.nodes@[k], nn as nat, nv as nat),
            out@.len() == 0 ==> forall|k: int| 0 <= k < n ==> #[trigger] spec_group_ok(b.nodes@[k].instr, b.groups@),
            out@.len() == 0 ==> forall|k: int| 0 <= k < n ==> #[trigger] spec_facts_ok(b.nodes@[k], b.groups@, b.clos@),
            out@.len() == 0 ==> forall|k: int| 0 <= k < n ==> #[trigger] spec_kinds_ok(b.nodes@[k].instr, b.clos@, b.wide@),
        decreases nn - n,
    {
        let d = &b.nodes[n];
        proof {
            assert(spec_node_shape(b.nodes@[n as int], nn as nat, nv as nat));
        }
        let gok = group_ok(&d.instr, b.groups.as_slice());
        if !gok {
            out.push(EmbedError::Group { node: n });
        }
        let kok = kinds_ok(&d.instr, b.clos.as_slice(), b.wide.as_slice());
        if !kok {
            out.push(EmbedError::Group { node: n });
        }
        let us = used(&d.instr);
        let ghost mid = out@.len();
        let mut j: usize = 0;
        while j < us.len()
            invariant
                j <= us@.len(),
                out@.len() >= mid,
                out@.len() == 0 ==> forall|k: int| 0 <= k < j ==> d.uses@.contains(#[trigger] us@[k]),
            decreases us.len() - j,
        {
            if !holds(d.uses.as_slice(), us[j]) {
                out.push(EmbedError::Use { node: n, var: us[j] });
            }
            j += 1;
        }
        if let Some(v) = gen_missing(&d.instr, b.groups.as_slice(), b.clos.as_slice(), d.gen.as_slice()) {
            out.push(EmbedError::Gen { node: n, var: v });
        }
        proof {
            if out@.len() == 0 {
                assert(gok);
                assert(spec_group_ok(b.nodes@[n as int].instr, b.groups@));
                assert forall|v: usize| #[trigger] spec_uses(d.instr, v) implies d.uses@.contains(v) by {
                    let k = choose|k: int| 0 <= k < us@.len() && us@[k] == v;
                    assert(d.uses@.contains(us@[k]));
                }
                assert(kok);
                assert(spec_facts_ok(*d, b.groups@, b.clos@));
            }
        }
        n += 1;
    }
    if !out.is_empty() {
        return out;
    }
    if let Some(n) = ret_missing(b) {
        out.push(EmbedError::Ret { node: n });
        return out;
    }
    if !live_ok(b) {
        out.push(EmbedError::Locals { node: 0 });
        return out;
    }
    let ghost mut vis: Seq<Seq<bool>> = Seq::empty();
    let mut v: usize = 0;
    while v < nv
        invariant
            nn == b.nodes@.len(),
            nv == b.groups@.len(),
            0 < nn,
            v <= nv,
            vis.len() == v,
            forall|k: int| 0 <= k < nn ==> #[trigger] spec_node_shape(b.nodes@[k], nn as nat, nv as nat),
            spec_embed_ok(*b),
            forall|w: int| 0 <= w < v ==> (#[trigger] vis[w]).len() == nn,
            forall|w: int| 0 <= w < v && !b.params@.contains(w as usize) ==> #[trigger] vis[w][0],
            forall|w: int, n: int|
                0 <= w < v && 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], w as usize) && !(n == 0
                    && b.params@.contains(w as usize)) ==> vis[w][n],
            forall|w: int, n: int, j: int|
                #![trigger vis[w][n], b.nodes@[n].succs@[j]]
                0 <= w < v && 0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && vis[w][n] && !spec_binds(
                    b.nodes@[n].instr,
                    w as usize,
                ) ==> vis[w][b.nodes@[n].succs@[j] as int],
            out@.len() == 0 ==> forall|w: int, n: int|
                0 <= w < v && 0 <= n < nn && #[trigger] vis[w][n] ==> !spec_uses(b.nodes@[n].instr, w as usize),
        decreases nv - v,
    {
        let param = holds(b.params.as_slice(), v);
        let u = unbound_nodes(b, v, param);
        let ghost o0 = out@.len();
        let mut n: usize = 0;
        while n < nn
            invariant
                out@.len() >= o0,
                nn == b.nodes@.len(),
                u@.len() == nn,
                n <= nn,
                out@.len() == 0 ==> forall|k: int| 0 <= k < n && #[trigger] u@[k] ==> !spec_uses(b.nodes@[k].instr, v),
            decreases nn - n,
        {
            if u[n] {
                let us = used(&b.nodes[n].instr);
                if holds(us.as_slice(), v) {
                    out.push(EmbedError::Unbound { node: n, var: v });
                } else {
                    proof {
                        assert(!us@.contains(v));
                        assert(!spec_uses(b.nodes@[n as int].instr, v));
                    };
                }
            }
            n += 1;
        }
        proof {
            let ghost vis0 = vis;
            vis = vis.push(u@);
            assert(vis[v as int] == u@);
            assert forall|w: int| 0 <= w < v + 1 implies (#[trigger] vis[w]).len() == nn by {
                if w < v {
                    assert(vis[w] == vis0[w]);
                }
            }
            assert forall|w: int| 0 <= w < v + 1 && !b.params@.contains(w as usize) implies #[trigger] vis[w][0] by {
                if w < v {
                    assert(vis[w] == vis0[w]);
                } else {
                    assert(w as usize == v);
                }
            }
            assert forall|w: int, n: int|
                0 <= w < v + 1 && 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], w as usize) && !(n == 0
                    && b.params@.contains(w as usize)) implies vis[w][n] by {
                if w < v {
                    assert(vis[w] == vis0[w]);
                } else {
                    assert(w as usize == v);
                }
            }
            assert forall|w: int, n: int, j: int|
                #![trigger vis[w][n], b.nodes@[n].succs@[j]]
                0 <= w < v + 1 && 0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && vis[w][n] && !spec_binds(
                    b.nodes@[n].instr,
                    w as usize,
                ) implies vis[w][b.nodes@[n].succs@[j] as int] by {
                if w < v {
                    assert(vis[w] == vis0[w]);
                    assert(vis0[w][n]);
                } else {
                    assert(u@[n]);
                }
            }
            if out@.len() == 0 {
                assert forall|w: int, n: int|
                    0 <= w < v + 1 && 0 <= n < nn && #[trigger] vis[w][n] implies !spec_uses(
                    b.nodes@[n].instr,
                    w as usize,
                ) by {
                    if w < v {
                        assert(vis[w] == vis0[w]);
                        assert(vis0[w][n]);
                    } else {
                        assert(w as usize == v);
                        assert(u@[n]);
                        assert(n < nn);
                        assert(!spec_uses(b.nodes@[n].instr, v));
                    }
                }
            }
        }
        v += 1;
    }
    proof {
        if out@.len() == 0 {
            let unb = |w: int, n: int| 0 <= w < nv && 0 <= n < nn && vis[w][n];
            assert forall|w: int| 0 <= w < nv && !b.params@.contains(w as usize) implies #[trigger] unb(w, 0) by {
                assert(vis[w][0]);
            }
            assert forall|w: int, n: int|
                0 <= w < nv && 0 <= n < nn && #[trigger] spec_ends(b.nodes@[n], w as usize) && !(n == 0
                    && b.params@.contains(w as usize)) implies unb(w, n) by {
                assert(vis[w][n]);
            }
            assert forall|w: int, n: int, j: int|
                #![trigger unb(w, n), b.nodes@[n].succs@[j]]
                0 <= w < nv && 0 <= n < nn && 0 <= j < b.nodes@[n].succs@.len() && unb(w, n) && !spec_binds(
                    b.nodes@[n].instr,
                    w as usize,
                ) implies unb(w, b.nodes@[n].succs@[j] as int) by {
                assert(vis[w][n]);
                assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
                assert(b.nodes@[n].succs@[j] < nn);
                assert(vis[w][b.nodes@[n].succs@[j] as int]);
            }
            assert forall|w: int, n: int| 0 <= w < nv && 0 <= n < nn && #[trigger] unb(w, n) implies !spec_uses(
                b.nodes@[n].instr,
                w as usize,
            ) by {
                assert(vis[w][n]);
            }
            assert(spec_bound_ok(*b, unb));
        }
    }
    out
}

} // verus!
#[cfg(test)]
mod tests {
    use super::*;

    /// A set with one group.
    fn group(root: usize, path: &[u32]) -> Vec<EmbedGroup> {
        vec![EmbedGroup {
            root,
            path: path.to_vec(),
            wild: false,
        }]
    }

    fn node(
        instr: EmbedInstr,
        succs: &[usize],
        kill: &[usize],
        uses: &[usize],
        gen: &[usize],
    ) -> EmbedNode {
        EmbedNode {
            instr,
            succs: succs.to_vec(),
            kill: kill.to_vec(),
            uses: uses.to_vec(),
            gen: gen.to_vec(),
        }
    }

    /// `r = &w; c = &(*r).0[i]; read c; call(mut r)` with the facts of the
    /// checker.
    fn good() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Borrow { dst: 0, x: 7 }, &[1], &[0], &[], &[]),
                node(
                    EmbedInstr::Child {
                        dst: 1,
                        src: 0,
                        label: 0,
                    },
                    &[2],
                    &[1],
                    &[0],
                    &[],
                ),
                node(EmbedInstr::Read { src: 1 }, &[3], &[], &[1], &[]),
                node(
                    EmbedInstr::Call {
                        args: vec![(0, true)],
                    },
                    &[],
                    &[],
                    &[0],
                    &[1],
                ),
            ],
            groups: vec![group(7, &[]), group(7, &[0])],
            params: Vec::new(),
            nl: 8,
            live: vec![vec![true; 8]; 4],
            clos: vec![None, None],
            wide: Vec::new(),
        }
    }

    #[test]
    fn a_good_mirror_has_no_error() {
        assert!(embed_errors(&good()).is_empty());
    }

    /// `accepts` (track P gap 1): the good mirror has no use after the
    /// invalidation of `c`. A read of `c` after the call is a use in the
    /// fixpoint, and a successor out of range is a refusal.
    #[test]
    fn accepts_sees_a_use_after_an_invalidation() {
        let b = good();
        assert!(accepts(&b));
        let mut b = good();
        b.nodes[3].succs.push(4);
        b.nodes
            .push(node(EmbedInstr::Read { src: 1 }, &[], &[], &[1], &[]));
        b.live.push(vec![true; 8]);
        assert!(embed_errors(&b).is_empty());
        assert!(!accepts(&b));
        let mut b = good();
        b.nodes[3].succs.push(9);
        assert!(!accepts(&b));
    }

    #[test]
    fn a_missing_fact_is_an_error() {
        let mut b = good();
        b.nodes[3].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 3, var: 1 }]);
        let mut b = good();
        b.nodes[2].uses.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Use { node: 2, var: 1 }]);
        let mut b = good();
        // Node 2 ends `r`, and node 3 uses it.
        b.nodes[2].kill.push(0);
        assert_eq!(
            embed_errors(&b),
            vec![EmbedError::Unbound { node: 3, var: 0 }]
        );
    }

    /// `load(r: &S)` with a held parameter `h` (the reference that `*r`
    /// holds, into local 5): `c = copy (*r).f; read c`.
    fn load() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Nop, &[1], &[0, 2], &[], &[]),
                node(
                    EmbedInstr::Load {
                        dst: 1,
                        src: 0,
                        held: 2,
                    },
                    &[2],
                    &[1],
                    &[0, 2],
                    &[],
                ),
                node(EmbedInstr::Read { src: 1 }, &[], &[], &[1], &[]),
            ],
            groups: vec![group(7, &[]), group(5, &[]), group(5, &[])],
            params: vec![0, 2],
            nl: 8,
            live: vec![vec![true; 8]; 3],
            clos: vec![None, None, None],
            wide: Vec::new(),
        }
    }

    /// A load uses its source and its held reference, and the destination
    /// has the groups of the held reference.
    #[test]
    fn a_load_reads_its_source_and_copies_the_held_reference() {
        let b = load();
        assert!(embed_errors(&b).is_empty());
        assert!(accepts(&b));
        let mut b = load();
        b.nodes[1].uses = vec![0];
        assert_eq!(embed_errors(&b), vec![EmbedError::Use { node: 1, var: 2 }]);
        let mut b = load();
        b.nodes[1].uses = vec![2];
        assert_eq!(embed_errors(&b), vec![EmbedError::Use { node: 1, var: 0 }]);
        let mut b = load();
        // The held reference is the source: the group of `r` is not a
        // group of `c`.
        b.nodes[1].instr = EmbedInstr::Load {
            dst: 1,
            src: 0,
            held: 0,
        };
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 1 }]);
    }

    /// `pick(a: &T)`: `r = &(*a)[i]; read r; r = &w; read r`. Node 3 binds
    /// the new version (1) of `r` and ends the old one (0).
    fn versions() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Nop, &[1], &[2], &[], &[]),
                node(
                    EmbedInstr::Child {
                        dst: 0,
                        src: 2,
                        label: 0,
                    },
                    &[2],
                    &[0],
                    &[2],
                    &[],
                ),
                node(EmbedInstr::Read { src: 0 }, &[3], &[], &[0], &[]),
                node(EmbedInstr::Borrow { dst: 1, x: 7 }, &[4], &[0, 1], &[], &[]),
                node(EmbedInstr::Read { src: 1 }, &[], &[], &[1], &[]),
            ],
            groups: vec![group(5, &[0]), group(7, &[]), group(5, &[])],
            params: vec![2],
            nl: 8,
            live: vec![vec![true; 8]; 5],
            clos: vec![None, None, None],
            wide: Vec::new(),
        }
    }

    #[test]
    fn a_parameter_and_the_end_of_a_version_are_no_error() {
        assert!(embed_errors(&versions()).is_empty());
    }

    #[test]
    fn a_use_after_the_end_of_a_version_is_an_error() {
        let mut b = versions();
        b.nodes[4] = node(EmbedInstr::Read { src: 0 }, &[], &[], &[0], &[]);
        assert_eq!(
            embed_errors(&b),
            vec![EmbedError::Unbound { node: 4, var: 0 }]
        );
    }

    #[test]
    fn a_parameter_that_is_not_bound_at_the_start_is_an_error() {
        let mut b = versions();
        b.params.clear();
        assert_eq!(
            embed_errors(&b),
            vec![EmbedError::Unbound { node: 1, var: 2 }]
        );
    }

    /// `r = &w; read r; free w`: node 2 frees the root of `r`.
    fn freed() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Borrow { dst: 0, x: 1 }, &[1], &[0], &[], &[]),
                node(EmbedInstr::Read { src: 0 }, &[2], &[], &[0], &[]),
                node(EmbedInstr::Free { x: 1 }, &[3], &[], &[], &[0]),
                node(EmbedInstr::Nop, &[], &[], &[], &[]),
            ],
            groups: vec![group(1, &[])],
            params: Vec::new(),
            nl: 2,
            live: vec![
                vec![true, true],
                vec![true, true],
                vec![true, true],
                vec![true, false],
            ],
            clos: vec![None],
            wide: Vec::new(),
        }
    }

    /// `r = &w; c = &(*r).0[i]; f = || change(r); h = f; apply(h); f();
    /// read r`: the call with the closure argument and the invoke change
    /// the place of `r`, so they invalidate `c`.
    fn closures() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Borrow { dst: 0, x: 7 }, &[1], &[0], &[], &[]),
                node(
                    EmbedInstr::Child {
                        dst: 1,
                        src: 0,
                        label: 0,
                    },
                    &[2],
                    &[1],
                    &[0],
                    &[],
                ),
                node(
                    EmbedInstr::MkClosure {
                        clo: 2,
                        caps: vec![(0, true)],
                    },
                    &[3],
                    &[2],
                    &[0],
                    &[],
                ),
                node(
                    EmbedInstr::CopyClo { dst: 3, src: 2 },
                    &[4],
                    &[3],
                    &[2],
                    &[],
                ),
                node(
                    EmbedInstr::CallClo {
                        args: Vec::new(),
                        clos: vec![3],
                    },
                    &[5],
                    &[],
                    &[3],
                    &[1],
                ),
                node(
                    EmbedInstr::Invoke {
                        clo: 2,
                        args: Vec::new(),
                    },
                    &[6],
                    &[],
                    &[2],
                    &[1],
                ),
                node(EmbedInstr::Read { src: 0 }, &[], &[], &[0], &[]),
            ],
            groups: vec![group(7, &[]), group(7, &[0]), group(7, &[]), group(7, &[])],
            params: Vec::new(),
            nl: 8,
            live: vec![vec![true; 8]; 7],
            clos: vec![None, None, Some(vec![(0, true)]), Some(vec![(0, true)])],
            wide: Vec::new(),
        }
    }

    /// `r = &w; fs = Stop; loop { c = || read(r); fs = Next(c, fs) }; run
    /// fs`: the list holds itself, so it is a wide closure value whose list
    /// `[r]` covers the captured references of each value.
    fn closure_list() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Borrow { dst: 0, x: 7 }, &[1], &[0], &[], &[]),
                node(
                    EmbedInstr::MkClosure {
                        clo: 2,
                        caps: Vec::new(),
                    },
                    &[2],
                    &[2],
                    &[],
                    &[],
                ),
                node(
                    EmbedInstr::MkClosure {
                        clo: 1,
                        caps: vec![(0, false)],
                    },
                    &[3],
                    &[1],
                    &[0],
                    &[],
                ),
                node(
                    EmbedInstr::JoinClo {
                        dst: 2,
                        srcs: vec![1, 2],
                    },
                    &[2, 4],
                    &[2],
                    &[1, 2],
                    &[],
                ),
                node(
                    EmbedInstr::Invoke {
                        clo: 2,
                        args: Vec::new(),
                    },
                    &[],
                    &[],
                    &[2],
                    &[],
                ),
            ],
            groups: vec![group(7, &[]), group(7, &[]), group(7, &[])],
            params: Vec::new(),
            nl: 8,
            live: vec![vec![true; 8]; 5],
            clos: vec![None, Some(vec![(0, false)]), Some(vec![(0, false)])],
            wide: vec![false, false, true],
        }
    }

    #[test]
    fn a_closure_list_that_holds_itself_is_wide() {
        assert_eq!(embed_errors(&closure_list()), Vec::new());
        // The list is not wide: its list is not the list of the join, and
        // not the list of the maker of `Stop`.
        let mut b = closure_list();
        b.wide.clear();
        assert_eq!(
            embed_errors(&b),
            vec![EmbedError::Group { node: 1 }, EmbedError::Group { node: 3 }]
        );
        // A wide list must cover each captured reference.
        let mut b = closure_list();
        b.clos[2] = Some(Vec::new());
        assert!(!embed_errors(&b).is_empty());
        // ... with a flag that is at least as strong.
        let mut b = closure_list();
        b.clos[1] = Some(vec![(0, true)]);
        b.nodes[2].instr = EmbedInstr::MkClosure {
            clo: 1,
            caps: vec![(0, true)],
        };
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 3 }]);
        // A join into a closure value that is not wide has no wide source.
        let mut b = closure_list();
        b.wide = vec![false, true, false];
        assert!(!embed_errors(&b).is_empty());
    }

    #[test]
    fn closure_values_with_their_facts_are_no_error() {
        assert_eq!(embed_errors(&closures()), Vec::new());
    }

    #[test]
    fn a_closure_argument_with_no_invalidation_is_an_error() {
        let mut b = closures();
        b.nodes[4].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 4, var: 1 }]);
    }

    #[test]
    fn a_closure_value_that_a_call_invalidates_needs_the_fact() {
        // `f` captures `c`: the call `apply(h)` changes `r`, so it
        // invalidates `f` too.
        let mut b = closures();
        b.clos[2] = Some(vec![(1, false)]);
        b.clos[3] = Some(vec![(0, true)]);
        b.nodes[2].instr = EmbedInstr::MkClosure {
            clo: 2,
            caps: vec![(1, false)],
        };
        b.nodes[2].uses = vec![1];
        b.nodes[3].instr = EmbedInstr::Nop;
        b.nodes[3].kill.clear();
        b.nodes[3].uses.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 4, var: 2 }]);
    }

    #[test]
    fn a_closure_operand_that_is_a_reference_is_an_error() {
        let mut b = closures();
        b.nodes[5].instr = EmbedInstr::Invoke {
            clo: 0,
            args: Vec::new(),
        };
        assert_eq!(
            embed_errors(&b).first(),
            Some(&EmbedError::Group { node: 5 })
        );
    }

    #[test]
    fn a_free_with_its_facts_is_no_error() {
        assert!(embed_errors(&freed()).is_empty());
    }

    #[test]
    fn a_free_with_no_invalidation_is_an_error() {
        let mut b = freed();
        b.nodes[2].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 2, var: 0 }]);
    }

    #[test]
    fn locals_that_do_not_follow_the_edges_are_an_error() {
        let mut b = freed();
        b.live[3][1] = true;
        assert_eq!(embed_errors(&b), vec![EmbedError::Locals { node: 0 }]);
        let mut b = freed();
        b.live[1][1] = false;
        assert_eq!(embed_errors(&b), vec![EmbedError::Locals { node: 0 }]);
        let mut b = freed();
        b.nl = 1;
        assert_eq!(embed_errors(&b), vec![EmbedError::Locals { node: 0 }]);
    }

    #[test]
    fn an_edge_into_the_entry_is_a_shape_error() {
        let mut b = versions();
        b.nodes[4].succs.push(0);
        assert_eq!(embed_errors(&b), vec![EmbedError::Shape { node: 4 }]);
    }

    #[test]
    fn a_wrong_group_is_an_error() {
        let mut b = good();
        b.groups[1] = group(7, &[3]);
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 1 }]);
    }

    #[test]
    fn a_use_before_the_binding_is_an_error() {
        let mut b = good();
        b.nodes[0] = node(EmbedInstr::Read { src: 0 }, &[1], &[], &[0], &[]);
        // Node 0 binds nothing, so `r` is unbound at each node.
        assert_eq!(
            embed_errors(&b),
            vec![
                EmbedError::Unbound { node: 0, var: 0 },
                EmbedError::Unbound { node: 1, var: 0 },
                EmbedError::Unbound { node: 3, var: 0 },
            ]
        );
    }

    /// `pick(w: &World, e: &Entity in w.entities[]) -> &Entity in
    /// w.entities[] / mut(w)` called as `r = pick(&w, x)` with
    /// `x = &w.entities[i]` (ADR 0005, the `in` form): the call invalidates
    /// `x`, and the result is found from the anchor `w` (`up` 1).
    fn in_form() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Borrow { dst: 0, x: 0 }, &[1], &[0], &[], &[]),
                node(
                    EmbedInstr::Child {
                        dst: 1,
                        src: 0,
                        label: 5,
                    },
                    &[2],
                    &[1],
                    &[0],
                    &[],
                ),
                node(
                    EmbedInstr::CallRet {
                        args: vec![(0, true), (1, false)],
                        arg: 1,
                        up: 1,
                        path: Vec::new(),
                    },
                    &[3],
                    &[],
                    &[0, 1],
                    &[1, 2],
                ),
                node(EmbedInstr::Ret { dst: 2, call: 2 }, &[4], &[2], &[], &[]),
                node(EmbedInstr::Read { src: 2 }, &[], &[], &[2], &[]),
            ],
            groups: vec![group(0, &[]), group(0, &[5]), group(0, &[5])],
            params: Vec::new(),
            nl: 1,
            live: vec![vec![true]; 5],
            clos: vec![None; 3],
            wide: Vec::new(),
        }
    }

    #[test]
    fn the_in_form_is_no_error() {
        assert!(embed_errors(&in_form()).is_empty());
    }

    #[test]
    fn a_result_from_an_invalidated_anchor_is_an_error() {
        let mut b = in_form();
        b.nodes[2].instr = EmbedInstr::CallRet {
            args: vec![(0, true), (1, false)],
            arg: 1,
            up: 0,
            path: Vec::new(),
        };
        assert_eq!(embed_errors(&b), vec![EmbedError::Ret { node: 2 }]);
    }

    #[test]
    fn a_ret_node_that_does_not_fit_its_call_is_an_error() {
        let mut b = in_form();
        b.groups[2] = group(0, &[]);
        assert_eq!(embed_errors(&b), vec![EmbedError::Ret { node: 3 }]);
        let mut b = in_form();
        b.nodes[1].succs.push(3);
        assert_eq!(embed_errors(&b), vec![EmbedError::Ret { node: 3 }]);
        let mut b = in_form();
        b.nodes[3].instr = EmbedInstr::Ret { dst: 2, call: 1 };
        assert_eq!(embed_errors(&b), vec![EmbedError::Ret { node: 3 }]);
    }

    #[test]
    fn a_call_with_a_result_needs_its_invalidations() {
        let mut b = in_form();
        b.nodes[2].gen = vec![2];
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 2, var: 1 }]);
    }

    /// `e = &w.items[i]; read e; call(mut w)`: a borrow of a path of a
    /// local. The call changes `w`, so it invalidates `e`.
    fn path() -> EmbedBody {
        EmbedBody {
            nodes: vec![
                node(
                    EmbedInstr::BorrowPath {
                        dst: 0,
                        x: 2,
                        path: vec![4],
                    },
                    &[1],
                    &[0],
                    &[],
                    &[],
                ),
                node(EmbedInstr::Read { src: 0 }, &[2], &[], &[0], &[]),
                node(EmbedInstr::Borrow { dst: 1, x: 2 }, &[3], &[1], &[], &[]),
                node(
                    EmbedInstr::Call {
                        args: vec![(1, true)],
                    },
                    &[],
                    &[],
                    &[1],
                    &[0],
                ),
            ],
            groups: vec![group(2, &[4]), group(2, &[])],
            params: Vec::new(),
            nl: 3,
            live: vec![vec![true; 3]; 4],
            clos: vec![None; 2],
            wide: Vec::new(),
        }
    }

    #[test]
    fn a_borrow_of_a_path_with_its_facts_is_no_error() {
        assert!(embed_errors(&path()).is_empty());
    }

    #[test]
    fn a_borrow_of_a_path_with_a_wrong_group_or_local_is_an_error() {
        let mut b = path();
        b.groups[0] = group(2, &[5]);
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 0 }]);
        let mut b = path();
        b.groups[0] = group(2, &[]);
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 0 }]);
        let mut b = path();
        b.live[0][2] = false;
        assert_eq!(embed_errors(&b), vec![EmbedError::Locals { node: 0 }]);
        let mut b = path();
        b.nodes[3].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 3, var: 0 }]);
    }

    #[test]
    fn a_bad_successor_is_a_shape_error() {
        let mut b = good();
        b.nodes[2].succs.push(9);
        assert_eq!(embed_errors(&b), vec![EmbedError::Shape { node: 2 }]);
    }

    /// `if .. { r = &a } else { r = &b }; read r; call(mut a)` with the
    /// facts of the checker: `r` has the groups `a` and `b` (B1m), `c` is a
    /// child of `r` with both groups below.
    fn joined() -> EmbedBody {
        let both = vec![
            EmbedGroup {
                root: 0,
                path: Vec::new(),
                wild: false,
            },
            EmbedGroup {
                root: 1,
                path: Vec::new(),
                wild: false,
            },
        ];
        let kids = vec![
            EmbedGroup {
                root: 1,
                path: vec![0],
                wild: false,
            },
            EmbedGroup {
                root: 0,
                path: vec![0],
                wild: false,
            },
        ];
        EmbedBody {
            nodes: vec![
                node(EmbedInstr::Nop, &[1, 2], &[], &[], &[]),
                node(EmbedInstr::Borrow { dst: 0, x: 0 }, &[3], &[0], &[], &[]),
                node(EmbedInstr::Borrow { dst: 0, x: 1 }, &[3], &[0], &[], &[]),
                node(
                    EmbedInstr::Child {
                        dst: 1,
                        src: 0,
                        label: 0,
                    },
                    &[4],
                    &[1],
                    &[0],
                    &[],
                ),
                node(
                    EmbedInstr::Call {
                        args: vec![(0, true)],
                    },
                    &[],
                    &[],
                    &[0],
                    &[1],
                ),
            ],
            groups: vec![both, kids],
            params: Vec::new(),
            nl: 2,
            live: vec![vec![true; 2]; 5],
            clos: vec![None, None],
            wide: Vec::new(),
        }
    }

    #[test]
    fn a_reference_with_two_groups_has_no_error() {
        assert!(embed_errors(&joined()).is_empty());
    }

    #[test]
    fn a_missing_group_of_a_join_is_an_error() {
        let mut b = joined();
        b.groups[0].remove(1);
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 2 }]);
        let mut b = joined();
        b.groups[1].remove(0);
        assert_eq!(embed_errors(&b), vec![EmbedError::Group { node: 3 }]);
    }

    #[test]
    fn a_change_of_one_group_must_invalidate() {
        let mut b = joined();
        b.nodes[4].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 4, var: 1 }]);
        // Only the second group of `c` is below the first group of `r`.
        let mut b = joined();
        b.groups[0].truncate(1);
        b.groups[1] = vec![
            EmbedGroup {
                root: 1,
                path: vec![0],
                wild: false,
            },
            EmbedGroup {
                root: 0,
                path: vec![0],
                wild: false,
            },
        ];
        b.nodes[2].instr = EmbedInstr::Borrow { dst: 0, x: 0 };
        b.nodes[4].gen.clear();
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 4, var: 1 }]);
    }

    #[test]
    fn a_free_of_one_group_must_invalidate() {
        let mut b = joined();
        b.nodes[4] = node(EmbedInstr::Free { x: 1 }, &[], &[], &[], &[0]);
        b.live[4] = vec![true, true];
        assert_eq!(embed_errors(&b), vec![EmbedError::Gen { node: 4, var: 1 }]);
        b.nodes[4].gen.push(1);
        assert!(embed_errors(&b).is_empty());
    }

    #[test]
    fn a_reference_parameter_with_no_group_is_a_shape_error() {
        let mut b = joined();
        b.groups.push(Vec::new());
        b.clos.push(None);
        b.params.push(2);
        assert_eq!(embed_errors(&b), vec![EmbedError::Shape { node: 0 }]);
    }
}

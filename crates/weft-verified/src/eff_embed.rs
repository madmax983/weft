//! L4 (track P stage P7): a mirror of the effects fragment of a program, and
//! a check of its annotation.
//!
//! The mirror ([`EffProg`]) has the effects (each operation `once`, `multi`
//! or `fail`: [`OpMode`]) and the blocks. A block has a signature ([`EffSig`]: the effect
//! of each capability, the returned capabilities, the mode of its
//! continuation and the linear parameters) and nodes ([`EffNode`]). A node
//! has one instruction of the fragment ([`EffInstr`]), its successors (the
//! CFG edges) and an annotation ([`EffAnn`]): the effects of the capabilities
//! in scope (`env`), the live linear slots with their `on abort` flags
//! (`lin`) and the flag `k` (the node can still resume the continuation of
//! the block). The glue fills `lin` from `live_linear` and `k` from `moved`
//! of the continuation. The annotation is the state before the node.
//!
//! A clause of a `fail` operation has no continuation: a `resume` there is
//! W0504. [`resume_allowed`] decides it. [`eff_check`] uses it at each
//! `resume` node, and the type pass uses it at each use of the continuation
//! of a clause ([`rejected_uses`]).
//!
//! [`eff_check`] checks the rules of the effects checker of
//! `proofs/effects/src/checker.rs` on the mirror. Its postcondition: if the
//! result is `Ok`, `spec_eff_ok` holds. `spec_eff_ok` is the rules on the
//! view of the mirror ([`VProg`]):
//!
//! - the main block exists and has the empty signature;
//! - each block has nodes, its returned capabilities are in its row, and its
//!   entry state flows into the first node;
//! - each node keeps the rules of its instruction (`v_instr_ok`), and the
//!   state after it (`v_post`) flows into each successor (`v_flows`: `env`
//!   and `lin` equal, `k` only if the state after the node has `k`). A
//!   `return` node has no successors that count.
//!
//! `proofs/link` (`eff_link.rs`) embeds the view in the effects model
//! (`embed_eff`) and proves that `spec_eff_ok` gives `check` of the
//! embedding. Then the theorems E1 to E5 of the model hold for it.
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The mirror
// ---------------------------------------------------------------------------

/// The mode of an operation: how often its clause can resume the
/// continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OpMode {
    /// At most one time.
    Once,
    /// Any number of times.
    Multi,
    /// Never: the clause has no continuation (`Fail.fail`, W0504).
    Fail,
}

/// A block signature.
#[derive(Debug)]
pub struct EffSig {
    /// The effect of each capability parameter (the effect row).
    pub caps: Vec<usize>,
    /// The parameters that the block returns. Each entry is an index into `caps`.
    pub rets: Vec<usize>,
    /// `Some(mode)` for a clause block: the mode of its continuation.
    pub kmode: Option<OpMode>,
    /// The `on abort` flag of each linear parameter. A call moves linear
    /// parameter `j` into slot `j`.
    pub lins: Vec<bool>,
    /// What a `resume` of a clause block passes up: `None` for each
    /// capability in scope, `Some(r)` for the capabilities `env[r[j]]`
    /// only. A clause with `Some` needs a handled body that is quiet after
    /// each perform (`v_quiet_body`).
    pub rups: Option<Vec<usize>>,
    /// The kept slots: slot `j` is kept if `j < kept.len()` and
    /// `kept[j]`. At a suspension point that passes up only stop
    /// capabilities, a value in a kept slot needs no `on abort`: an abort
    /// there stops at the handler of a stop capability, and the value goes
    /// back to its handle site.
    pub kept: Vec<bool>,
    /// The stop capabilities: capability parameter `j` is one if `j <
    /// stops.len()` and `stops[j]`. The clauses of its handler are inert
    /// (`v_inert`).
    pub stops: Vec<bool>,
    /// The block is the handled body of a handler whose clauses all start
    /// with `resume` (`v_near_clauses`). A once perform of the last
    /// capability (the own capability of that handler) then needs no abort
    /// rule: the clause resumes at once, and no abort can come there. No
    /// call can call such a block, and no clause can be one.
    pub near: bool,
}

/// One instruction of the effects fragment.
#[derive(Debug)]
pub enum EffInstr {
    /// Create a linear value in `slot`.
    Acquire {
        /// The slot.
        slot: usize,
        /// The type of the value declares `on abort`.
        on_abort: bool,
    },
    /// Consume the linear value in `slot`.
    Consume {
        /// The slot.
        slot: usize,
    },
    /// Call `block`. Capability parameter `j` is `env[caps[j]]`. The call
    /// moves the value in slot `moves[j]` into slot `j` of the callee.
    Call {
        /// The callee.
        block: usize,
        /// The capability arguments, as indices into `env`.
        caps: Vec<usize>,
        /// The moved slots.
        moves: Vec<usize>,
    },
    /// `handle eff { clauses } in body`. Clause `o` handles operation `o`.
    /// The handle moves the value in slot `moves[j]` into slot `j` of the
    /// body.
    Handle {
        /// The handled effect.
        eff: usize,
        /// The clause block of each operation.
        clauses: Vec<usize>,
        /// The body block.
        body: usize,
        /// The moved slots.
        moves: Vec<usize>,
    },
    /// Perform operation `op` through the capability `env[cap]`.
    Perform {
        /// The capability, as an index into `env`.
        cap: usize,
        /// The operation.
        op: usize,
    },
    /// Resume the continuation of the clause.
    Resume,
    /// Give the continuation of the clause to a value: a closure that can
    /// resume it (plan stage F16). The block keeps the record, so a return
    /// drops a fresh continuation as before. A `once` continuation cannot
    /// resume in the block after it.
    Capture,
    /// Return.
    Return,
}

/// The checker state before a node.
#[derive(Debug)]
pub struct EffAnn {
    /// The effect of each capability in scope.
    pub env: Vec<usize>,
    /// For each slot: `None` if no linear value is live in it, else its `on abort` flag.
    pub lin: Vec<Option<bool>>,
    /// The node can still resume the continuation of the block.
    pub k: bool,
}

/// A node of a block.
#[derive(Debug)]
pub struct EffNode {
    /// The instruction.
    pub instr: EffInstr,
    /// The successors (indices of nodes of the block).
    pub succ: Vec<usize>,
    /// The checker state before the node.
    pub ann: EffAnn,
}

/// A block: a signature and its nodes. Node 0 is the entry.
#[derive(Debug)]
pub struct EffBlock {
    /// The signature.
    pub sig: EffSig,
    /// The number of slots. Each `lin` of the annotation has this length.
    pub nslots: usize,
    /// The nodes.
    pub nodes: Vec<EffNode>,
}

/// The effects fragment of a program.
#[derive(Debug)]
pub struct EffProg {
    /// For each effect, the mode of each operation.
    pub effs: Vec<Vec<OpMode>>,
    /// The blocks.
    pub blocks: Vec<EffBlock>,
    /// The main block.
    pub main: usize,
}

/// Why [`eff_check`] rejects a mirror.
#[derive(Debug, PartialEq, Eq)]
pub enum EffError {
    /// The main block does not exist, or its signature is not empty.
    Main,
    /// A rule of the block fails: no nodes, a returned capability out of
    /// the row, or the entry state does not flow into node 0.
    Block {
        /// The block.
        block: usize,
    },
    /// A rule of the node fails.
    Node {
        /// The block.
        block: usize,
        /// The node.
        node: usize,
    },
}

// ---------------------------------------------------------------------------
// The view
// ---------------------------------------------------------------------------

/// The view of an [`EffSig`].
pub struct VSig {
    /// The effect of each capability parameter.
    pub caps: Seq<nat>,
    /// The returned capabilities.
    pub rets: Seq<nat>,
    /// The mode of the continuation of a clause.
    pub kmode: Option<OpMode>,
    /// The `on abort` flag of each linear parameter.
    pub lins: Seq<bool>,
    /// What a `resume` passes up.
    pub rups: Option<Seq<nat>>,
    /// The kept slots.
    pub kept: Seq<bool>,
    /// The stop capabilities.
    pub stops: Seq<bool>,
    /// See [`EffSig::near`].
    pub near: bool,
}

/// The view of an [`EffInstr`].
pub enum VInstr {
    /// See [`EffInstr::Acquire`].
    Acquire {
        /// The slot.
        slot: nat,
        /// The `on abort` flag.
        on_abort: bool,
    },
    /// See [`EffInstr::Consume`].
    Consume {
        /// The slot.
        slot: nat,
    },
    /// See [`EffInstr::Call`].
    Call {
        /// The callee.
        block: nat,
        /// The capability arguments.
        caps: Seq<nat>,
        /// The moved slots.
        moves: Seq<nat>,
    },
    /// See [`EffInstr::Handle`].
    Handle {
        /// The handled effect.
        eff: nat,
        /// The clauses.
        clauses: Seq<nat>,
        /// The body.
        body: nat,
        /// The moved slots.
        moves: Seq<nat>,
    },
    /// See [`EffInstr::Perform`].
    Perform {
        /// The capability.
        cap: nat,
        /// The operation.
        op: nat,
    },
    /// See [`EffInstr::Resume`].
    Resume,
    /// See [`EffInstr::Capture`].
    Capture,
    /// See [`EffInstr::Return`].
    Return,
}

/// The view of an [`EffAnn`].
pub struct VAnn {
    /// The effect of each capability in scope.
    pub env: Seq<nat>,
    /// The live slots with their `on abort` flags.
    pub lin: Seq<Option<bool>>,
    /// The flag `k`.
    pub k: bool,
}

/// The view of an [`EffNode`].
pub struct VNode {
    /// The instruction.
    pub instr: VInstr,
    /// The successors.
    pub succ: Seq<nat>,
    /// The annotation.
    pub ann: VAnn,
}

/// The view of an [`EffBlock`].
pub struct VBlock {
    /// The signature.
    pub sig: VSig,
    /// The number of slots.
    pub nslots: nat,
    /// The nodes.
    pub nodes: Seq<VNode>,
}

/// The view of an [`EffProg`].
pub struct VProg {
    /// The modes of the operations of each effect.
    pub effs: Seq<Seq<OpMode>>,
    /// The blocks.
    pub blocks: Seq<VBlock>,
    /// The main block.
    pub main: nat,
}

/// The items of `s` as `nat`.
pub open spec fn nats(s: Seq<usize>) -> Seq<nat> {
    s.map_values(|x: usize| x as nat)
}

impl View for EffSig {
    type V = VSig;

    open spec fn view(&self) -> VSig {
        VSig {
            caps: nats(self.caps@),
            rets: nats(self.rets@),
            kmode: self.kmode,
            lins: self.lins@,
            rups: match &self.rups {
                Some(r) => Some(nats(r@)),
                None => None,
            },
            kept: self.kept@,
            stops: self.stops@,
            near: self.near,
        }
    }
}

impl View for EffInstr {
    type V = VInstr;

    open spec fn view(&self) -> VInstr {
        match self {
            EffInstr::Acquire { slot, on_abort } => VInstr::Acquire { slot: *slot as nat, on_abort: *on_abort },
            EffInstr::Consume { slot } => VInstr::Consume { slot: *slot as nat },
            EffInstr::Call { block, caps, moves } => VInstr::Call {
                block: *block as nat,
                caps: nats(caps@),
                moves: nats(moves@),
            },
            EffInstr::Handle { eff, clauses, body, moves } => VInstr::Handle {
                eff: *eff as nat,
                clauses: nats(clauses@),
                body: *body as nat,
                moves: nats(moves@),
            },
            EffInstr::Perform { cap, op } => VInstr::Perform { cap: *cap as nat, op: *op as nat },
            EffInstr::Resume => VInstr::Resume,
            EffInstr::Capture => VInstr::Capture,
            EffInstr::Return => VInstr::Return,
        }
    }
}

impl View for EffAnn {
    type V = VAnn;

    open spec fn view(&self) -> VAnn {
        VAnn { env: nats(self.env@), lin: self.lin@, k: self.k }
    }
}

impl View for EffNode {
    type V = VNode;

    open spec fn view(&self) -> VNode {
        VNode { instr: self.instr@, succ: nats(self.succ@), ann: self.ann@ }
    }
}

impl View for EffBlock {
    type V = VBlock;

    open spec fn view(&self) -> VBlock {
        VBlock {
            sig: self.sig@,
            nslots: self.nslots as nat,
            nodes: self.nodes@.map_values(|n: EffNode| n@),
        }
    }
}

impl View for EffProg {
    type V = VProg;

    open spec fn view(&self) -> VProg {
        VProg {
            effs: self.effs@.map_values(|e: Vec<OpMode>| e@),
            blocks: self.blocks@.map_values(|b: EffBlock| b@),
            main: self.main as nat,
        }
    }
}

// ---------------------------------------------------------------------------
// The rules (the spec)
// ---------------------------------------------------------------------------

/// Effect `e` exists and has an operation of mode `m`.
pub open spec fn v_has_mode(p: VProg, e: nat, m: OpMode) -> bool {
    e < p.effs.len() && exists|o: int| 0 <= o < p.effs[e as int].len() && #[trigger] p.effs[e as int][o] == m
}

/// One of the effects `es` has an operation of mode `m`.
pub open spec fn v_any_mode(p: VProg, es: Seq<nat>, m: OpMode) -> bool {
    exists|j: int| 0 <= j < es.len() && #[trigger] v_has_mode(p, es[j], m)
}

/// W0504: a block with the continuation mode `kmode` can resume. It is a
/// clause (`Some`), and the operation of the clause is not a `fail`
/// operation (no continuation).
pub open spec fn v_resume_allowed(kmode: Option<OpMode>) -> bool {
    kmode is Some && kmode != Some(OpMode::Fail)
}

/// A linear value is live in slot `s`.
pub open spec fn v_live(lin: Seq<Option<bool>>, s: nat) -> bool {
    s < lin.len() && lin[s as int] is Some
}

/// Abort rule: each live linear value declares `on abort`.
pub open spec fn v_all_abortable(lin: Seq<Option<bool>>) -> bool {
    forall|s: int| 0 <= s < lin.len() ==> #[trigger] lin[s] != Some(false)
}

/// Slot `s` is a kept slot of a block with signature `sig`.
pub open spec fn v_is_kept(sig: VSig, s: int) -> bool {
    0 <= s < sig.kept.len() && sig.kept[s]
}

/// Capability parameter `j` of a block with signature `sig` is a stop
/// capability.
pub open spec fn v_is_stop(sig: VSig, j: int) -> bool {
    0 <= j < sig.stops.len() && sig.stops[j]
}

/// Abort rule at a point that passes up only stop capabilities: each live
/// linear value declares `on abort`, or is in a kept slot.
pub open spec fn v_kept_abortable(sig: VSig, lin: Seq<Option<bool>>) -> bool {
    forall|s: int| 0 <= s < lin.len() ==> #[trigger] lin[s] != Some(false) || v_is_kept(sig, s)
}

/// Each index of `caps` is a stop capability of `sig`.
pub open spec fn v_stops_only(sig: VSig, caps: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < caps.len() ==> v_is_stop(sig, #[trigger] caps[j] as int)
}

/// The abort rule: with `own`, [`v_kept_abortable`], else
/// [`v_all_abortable`].
pub open spec fn v_abort_rule(sig: VSig, lin: Seq<Option<bool>>, own: bool) -> bool {
    if own {
        v_kept_abortable(sig, lin)
    } else {
        v_all_abortable(lin)
    }
}

/// Block `b` cannot be captured: no `perform`, no `handle`, no `resume`,
/// and only calls that pass no capability. The clauses of the handler of a
/// stop capability must be inert.
pub open spec fn v_inert(p: VProg, b: nat) -> bool {
    &&& b < p.blocks.len()
    &&& forall|n: int| 0 <= n < p.blocks[b as int].nodes.len() ==> {
        let i = (#[trigger] p.blocks[b as int].nodes[n]).instr;
        &&& !(i is Perform)
        &&& !(i is Handle)
        &&& !(i is Resume)
        &&& i is Call ==> i->Call_caps.len() == 0
    }
}

/// No linear value is live.
pub open spec fn v_no_lin(lin: Seq<Option<bool>>) -> bool {
    forall|s: int| 0 <= s < lin.len() ==> #[trigger] lin[s] is None
}

/// Multi rule: no live linear value, and no `once` (or `fail`)
/// continuation that the node can still resume.
pub open spec fn v_all_many(sig: VSig, a: VAnn) -> bool {
    &&& v_no_lin(a.lin)
    &&& !(a.k && sig.kmode is Some && sig.kmode != Some(OpMode::Multi))
}

/// The rules at a suspension point that passes up the effects `ups`.
/// `own`: the point passes up only stop capabilities.
pub open spec fn v_susp_ok(p: VProg, sig: VSig, after: VAnn, ups: Seq<nat>, own: bool) -> bool {
    &&& v_any_mode(p, ups, OpMode::Once) ==> v_abort_rule(sig, after.lin, own)
    &&& v_any_mode(p, ups, OpMode::Fail) ==> v_abort_rule(sig, after.lin, own)
    &&& v_any_mode(p, ups, OpMode::Multi) ==> v_all_many(sig, after)
}

/// The effects of the capabilities that a callee returns.
pub open spec fn v_call_rets(p: VProg, env: Seq<nat>, block: nat, caps: Seq<nat>) -> Seq<nat> {
    let rets = p.blocks[block as int].sig.rets;
    Seq::new(rets.len(), |j: int| env[caps[rets[j] as int] as int])
}

/// The effects of the capabilities that a handle body returns.
pub open spec fn v_handle_rets(p: VProg, env: Seq<nat>, eff: nat, body: nat) -> Seq<nat> {
    let rets = p.blocks[body as int].sig.rets;
    Seq::new(rets.len(), |j: int| env.push(eff)[rets[j] as int])
}

/// `lin` without the slots `moves`.
pub open spec fn v_remove_moves(lin: Seq<Option<bool>>, moves: Seq<nat>) -> Seq<Option<bool>> {
    Seq::new(lin.len(), |s: int| if moves.contains(s as nat) { None } else { lin[s] })
}

/// The checker state after instruction `i`.
pub open spec fn v_post(p: VProg, sig: VSig, a: VAnn, i: VInstr) -> VAnn {
    match i {
        VInstr::Acquire { slot, on_abort } => VAnn { lin: a.lin.update(slot as int, Some(on_abort)), ..a },
        VInstr::Consume { slot } => VAnn { lin: a.lin.update(slot as int, None), ..a },
        VInstr::Call { block, caps, moves } => VAnn {
            env: a.env + v_call_rets(p, a.env, block, caps),
            lin: v_remove_moves(a.lin, moves),
            ..a
        },
        VInstr::Handle { eff, body, moves, .. } => VAnn {
            env: a.env + v_handle_rets(p, a.env, eff, body),
            lin: v_remove_moves(a.lin, moves),
            ..a
        },
        VInstr::Perform { .. } => a,
        VInstr::Resume => VAnn { k: if sig.kmode == Some(OpMode::Once) { false } else { a.k }, ..a },
        VInstr::Capture => VAnn { k: if sig.kmode == Some(OpMode::Once) { false } else { a.k }, ..a },
        VInstr::Return => a,
    }
}

/// The indices that `v_post` reads are in range, so the exec `post` gives
/// a result: the slot of an `acquire` or a `consume`, the callee or the
/// handled body, and the returned capabilities of a call or a handle.
pub open spec fn v_post_some(p: VProg, a: VAnn, i: VInstr) -> bool {
    match i {
        VInstr::Acquire { slot, .. } => slot < a.lin.len(),
        VInstr::Consume { slot } => slot < a.lin.len(),
        VInstr::Call { block, caps, .. } => block < p.blocks.len() && forall|j: int|
            0 <= j < p.blocks[block as int].sig.rets.len() ==> #[trigger] p.blocks[block as int].sig.rets[j] < caps.len()
                && caps[p.blocks[block as int].sig.rets[j] as int] < a.env.len(),
        VInstr::Handle { body, .. } => body < p.blocks.len() && forall|j: int|
            0 <= j < p.blocks[body as int].sig.rets.len() ==> #[trigger] p.blocks[body as int].sig.rets[j] <= a.env.len(),
        _ => true,
    }
}

/// Each returned capability of each block is one of its capability
/// parameters (a part of `v_block_ok`). The completeness of the rules of
/// a call needs it for the callee.
pub open spec fn v_rets_wf(p: VProg) -> bool {
    forall|b: int, j: int|
        0 <= b < p.blocks.len() && 0 <= j < p.blocks[b].sig.rets.len() ==> #[trigger] p.blocks[b].sig.rets[j]
            < p.blocks[b].sig.caps.len()
}

/// The state `a` flows into `b` on a CFG edge.
pub open spec fn v_flows(a: VAnn, b: VAnn) -> bool {
    &&& b.env == a.env
    &&& b.lin == a.lin
    &&& b.k ==> a.k
}

/// The signature of clause `o` of a handle of `eff` at a node with the effects `env`.
pub open spec fn v_clause_ok(p: VProg, env: Seq<nat>, eff: nat, c: nat, o: int) -> bool {
    &&& c < p.blocks.len()
    &&& p.blocks[c as int].sig.caps == env
    &&& p.blocks[c as int].sig.rets.len() == 0
    &&& p.blocks[c as int].sig.kmode == Some(p.effs[eff as int][o])
    &&& p.blocks[c as int].sig.lins.len() == 0
    &&& p.blocks[c as int].sig.stops.len() == 0
    &&& !p.blocks[c as int].sig.near
}

/// Block `b` starts with a `resume` node.
pub open spec fn v_resume_first(b: VBlock) -> bool {
    b.nodes.len() > 0 && b.nodes[0].instr is Resume
}

/// Each clause of a handle starts with `resume`.
pub open spec fn v_near_clauses(p: VProg, clauses: Seq<nat>) -> bool {
    forall|o: int|
        0 <= o < clauses.len() ==> #[trigger] clauses[o] < p.blocks.len() && v_resume_first(p.blocks[clauses[o] as int])
}

/// Capability `cap` is the own capability of a near block.
pub open spec fn v_near_cap(sig: VSig, cap: nat) -> bool {
    sig.near && cap + 1 == sig.caps.len()
}

/// The effects that a `resume` passes up: each effect of `env`, or
/// `env[r[j]]` for `rups` `Some(r)`.
pub open spec fn v_resume_ups(sig: VSig, env: Seq<nat>) -> Seq<nat> {
    match sig.rups {
        None => env,
        Some(r) => Seq::new(r.len(), |j: int| env[r[j] as int]),
    }
}

/// Each index of `rups` is in `env`.
pub open spec fn v_rups_in(sig: VSig, env: Seq<nat>) -> bool {
    match sig.rups {
        None => true,
        Some(r) => forall|j: int| 0 <= j < r.len() ==> #[trigger] r[j] < env.len(),
    }
}

/// Block `b` is quiet after each perform: each node is a `return`, or a
/// `perform` whose successors are all `return` nodes. So a continuation of
/// a perform of the block can only return.
pub open spec fn v_quiet_body(p: VProg, b: nat) -> bool {
    &&& b < p.blocks.len()
    &&& forall|n: int| 0 <= n < p.blocks[b as int].nodes.len() ==> #[trigger] v_quiet_node(p, b, n)
}

/// Node `n` of block `b` is a `return`, or a `perform` whose successors
/// are all `return` nodes (`v_quiet_body`).
pub open spec fn v_quiet_node(p: VProg, b: nat, n: int) -> bool {
    let nd = p.blocks[b as int].nodes[n];
    ||| nd.instr is Return
    ||| {
        &&& nd.instr is Perform
        &&& nd.succ.len() > 0
        &&& forall|i: int| 0 <= i < nd.succ.len() ==> #[trigger] nd.succ[i] < p.blocks[b as int].nodes.len()
            && p.blocks[b as int].nodes[nd.succ[i] as int].instr is Return
    }
}

/// A clause with `rups` needs a handled body that is quiet after each
/// perform.
pub open spec fn v_rups_quiet(p: VProg, clauses: Seq<nat>, body: nat) -> bool {
    forall|o: int|
        0 <= o < clauses.len() && clauses[o] < p.blocks.len() && (#[trigger] p.blocks[clauses[o] as int]).sig.rups is Some
            ==> v_quiet_body(p, body)
}

/// The rules of a call.
pub open spec fn v_call_ok(p: VProg, sig: VSig, a: VAnn, block: nat, caps: Seq<nat>, moves: Seq<nat>) -> bool {
    let cs = p.blocks[block as int].sig;
    &&& block < p.blocks.len()
    &&& cs.kmode is None
    &&& !cs.near
    &&& cs.stops.len() <= cs.caps.len()
    &&& caps.len() == cs.caps.len()
    &&& forall|j: int| 0 <= j < caps.len() && #[trigger] v_is_stop(cs, j) ==> v_is_stop(sig, caps[j] as int)
    &&& forall|j: int| 0 <= j < caps.len() ==> #[trigger] caps[j] < a.env.len() && a.env[caps[j] as int] == cs.caps[j]
    &&& moves.len() == cs.lins.len()
    &&& moves.no_duplicates()
    &&& forall|j: int| 0 <= j < moves.len() ==> v_live(a.lin, #[trigger] moves[j]) && a.lin[moves[j] as int] == Some(cs.lins[j])
    &&& v_susp_ok(p, sig, v_post(p, sig, a, VInstr::Call { block, caps, moves }), cs.caps, v_stops_only(sig, caps))
}

/// The rules of a handle.
pub open spec fn v_handle_ok(
    p: VProg,
    sig: VSig,
    a: VAnn,
    eff: nat,
    clauses: Seq<nat>,
    body: nat,
    moves: Seq<nat>,
) -> bool {
    let bs = p.blocks[body as int].sig;
    &&& eff < p.effs.len()
    &&& clauses.len() == p.effs[eff as int].len()
    &&& forall|o: int| 0 <= o < clauses.len() ==> #[trigger] v_clause_ok(p, a.env, eff, clauses[o], o)
    &&& body < p.blocks.len()
    &&& v_rups_quiet(p, clauses, body)
    &&& bs.near ==> v_near_clauses(p, clauses)
    &&& bs.stops.len() <= bs.caps.len()
    &&& forall|j: int| 0 <= j < a.env.len() && #[trigger] v_is_stop(bs, j) ==> v_is_stop(sig, j)
    &&& v_is_stop(bs, a.env.len() as int) ==> forall|o: int| 0 <= o < clauses.len() ==> #[trigger] v_inert(p, clauses[o])
    &&& bs.caps == a.env.push(eff)
    &&& bs.kmode is None
    &&& moves.len() == bs.lins.len()
    &&& moves.no_duplicates()
    &&& forall|j: int| 0 <= j < moves.len() ==> v_live(a.lin, #[trigger] moves[j]) && a.lin[moves[j] as int] == Some(bs.lins[j])
    &&& forall|j: int| 0 <= j < bs.rets.len() ==> #[trigger] bs.rets[j] < a.env.len()
    &&& v_susp_ok(p, sig, v_post(p, sig, a, VInstr::Handle { eff, clauses, body, moves }), a.env, false)
}

/// The rules of a perform.
pub open spec fn v_perform_ok(p: VProg, sig: VSig, a: VAnn, cap: nat, op: nat) -> bool {
    let e = a.env[cap as int];
    &&& cap < a.env.len()
    &&& e < p.effs.len()
    &&& op < p.effs[e as int].len()
    &&& p.effs[e as int][op as int] == OpMode::Once && !v_near_cap(sig, cap) ==> v_abort_rule(sig, a.lin, v_is_stop(sig, cap as int))
    &&& p.effs[e as int][op as int] == OpMode::Fail ==> v_abort_rule(sig, a.lin, v_is_stop(sig, cap as int))
    &&& p.effs[e as int][op as int] == OpMode::Multi ==> v_all_many(sig, a)
}

/// The rules of one instruction in a block with signature `sig`.
pub open spec fn v_instr_ok(p: VProg, sig: VSig, a: VAnn, i: VInstr) -> bool {
    match i {
        VInstr::Acquire { slot, .. } => slot < a.lin.len() && a.lin[slot as int] is None,
        VInstr::Consume { slot } => v_live(a.lin, slot),
        VInstr::Call { block, caps, moves } => v_call_ok(p, sig, a, block, caps, moves),
        VInstr::Handle { eff, clauses, body, moves } => v_handle_ok(p, sig, a, eff, clauses, body, moves),
        VInstr::Perform { cap, op } => v_perform_ok(p, sig, a, cap, op),
        VInstr::Resume => {
            &&& a.k
            &&& v_resume_allowed(sig.kmode)
            &&& v_rups_in(sig, a.env)
            &&& v_susp_ok(p, sig, v_post(p, sig, a, VInstr::Resume), v_resume_ups(sig, a.env), false)
        },
        VInstr::Capture => a.k && v_resume_allowed(sig.kmode),
        VInstr::Return => v_no_lin(a.lin),
    }
}

/// The checker state at the entry of block `b`.
pub open spec fn v_entry(b: VBlock) -> VAnn {
    VAnn {
        env: b.sig.caps,
        lin: Seq::new(b.nslots, |s: int| if s < b.sig.lins.len() { Some(b.sig.lins[s]) } else { None }),
        k: b.sig.kmode is Some,
    }
}

/// The rules of node `n` of block `b`.
pub open spec fn v_node_ok(p: VProg, b: VBlock, n: int) -> bool {
    let nd = b.nodes[n];
    &&& nd.ann.lin.len() == b.nslots
    &&& v_instr_ok(p, b.sig, nd.ann, nd.instr)
    &&& !(nd.instr is Return) ==> {
        &&& nd.succ.len() > 0
        &&& forall|i: int|
            0 <= i < nd.succ.len() ==> #[trigger] nd.succ[i] < b.nodes.len() && v_flows(
                v_post(p, b.sig, nd.ann, nd.instr),
                b.nodes[nd.succ[i] as int].ann,
            )
    }
}

/// The rules of block `b`.
pub open spec fn v_block_ok(p: VProg, b: VBlock) -> bool {
    &&& b.nodes.len() > 0
    &&& b.sig.lins.len() <= b.nslots
    &&& forall|j: int| 0 <= j < b.sig.rets.len() ==> #[trigger] b.sig.rets[j] < b.sig.caps.len()
    &&& v_flows(v_entry(b), b.nodes[0].ann)
    &&& forall|n: int| 0 <= n < b.nodes.len() ==> #[trigger] v_node_ok(p, b, n)
}

/// The mirror keeps the rules.
pub open spec fn spec_eff_ok(p: VProg) -> bool {
    &&& p.main < p.blocks.len()
    &&& p.blocks[p.main as int].sig.caps.len() == 0
    &&& p.blocks[p.main as int].sig.rets.len() == 0
    &&& p.blocks[p.main as int].sig.kmode is None
    &&& p.blocks[p.main as int].sig.lins.len() == 0
    &&& p.blocks[p.main as int].sig.rups is None
    &&& p.blocks[p.main as int].sig.kept.len() == 0
    &&& p.blocks[p.main as int].sig.stops.len() == 0
    &&& !p.blocks[p.main as int].sig.near
    &&& forall|b: int| 0 <= b < p.blocks.len() ==> #[trigger] v_block_ok(p, p.blocks[b])
}

// ---------------------------------------------------------------------------
// The check (exec)
// ---------------------------------------------------------------------------

/// A copy of `v`.
fn copy_vec<T: Copy>(v: &[T]) -> (r: Vec<T>)
    ensures
        r@ == v@,
{
    let mut r: Vec<T> = Vec::with_capacity(v.len());
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),
            r@ == v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
    }
    assert(r@ =~= v@);
    r
}

/// `a` and `b` are equal.
fn eq_usizes(a: &[usize], b: &[usize]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// `x` and `y` are equal.
const fn eq_opt(x: Option<bool>, y: Option<bool>) -> (r: bool)
    ensures
        r == (x == y),
{
    match (x, y) {
        (Some(u), Some(v)) => u == v,
        (None, None) => true,
        _ => false,
    }
}

/// `a` and `b` are equal.
fn eq_lins(a: &[Option<bool>], b: &[Option<bool>]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if !eq_opt(a[i], b[i]) {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// Two `nats` views are equal exactly when the sequences are equal.
proof fn lemma_nats_eq(a: Seq<usize>, b: Seq<usize>)
    ensures
        (nats(a) == nats(b)) == (a == b),
{
    if nats(a) == nats(b) {
        assert(a.len() == nats(a).len());
        assert forall|j: int| 0 <= j < a.len() implies a[j] == b[j] by {
            assert(nats(a)[j] == nats(b)[j]);
        }
        assert(a =~= b);
    }
}

/// `x` and `y` are equal.
const fn eq_mode(x: OpMode, y: OpMode) -> (r: bool)
    ensures
        r == (x == y),
{
    matches!((x, y), (OpMode::Once, OpMode::Once) | (OpMode::Multi, OpMode::Multi) | (OpMode::Fail, OpMode::Fail))
}

/// `x` and `y` are equal.
const fn eq_kmode(x: Option<OpMode>, y: Option<OpMode>) -> (r: bool)
    ensures
        r == (x == y),
{
    match (x, y) {
        (Some(u), Some(v)) => eq_mode(u, v),
        (None, None) => true,
        _ => false,
    }
}

/// W0504: a block with the continuation mode `kmode` can resume
/// (`v_resume_allowed`). The rule of `resume` in [`eff_check`] and the type
/// pass ([`rejected_uses`]) use it.
pub const fn resume_allowed(kmode: Option<OpMode>) -> (r: bool)
    ensures
        r == v_resume_allowed(kmode),
{
    match kmode {
        Some(OpMode::Once | OpMode::Multi) => true,
        Some(OpMode::Fail) | None => false,
    }
}

/// W0504 in the type pass: the uses of the continuation that the rule rejects.
///
/// `uses` are the uses of the continuation of a clause of an operation of
/// mode `mode`. A use is a `resume`, or a name of the continuation as a
/// value. The result is all the uses if the clause cannot resume (a `fail`
/// operation), else none.
pub fn rejected_uses<T: Copy>(mode: OpMode, uses: &[T]) -> (r: Vec<T>)
    ensures
        r@ == if v_resume_allowed(Some(mode)) {
            Seq::<T>::empty()
        } else {
            uses@
        },
{
    if resume_allowed(Some(mode)) {
        return Vec::new();
    }
    copy_vec(uses)
}

/// `v_has_mode`.
fn has_mode(p: &EffProg, e: usize, m: OpMode) -> (r: bool)
    ensures
        r == v_has_mode(p@, e as nat, m),
{
    if e >= p.effs.len() {
        return false;
    }
    let ops = &p.effs[e];
    assert(ops@ == p@.effs[e as int]);
    let mut o: usize = 0;
    while o < ops.len()
        invariant
            o <= ops.len(),
            e < p.effs.len(),
            ops@ == p@.effs[e as int],
            forall|o2: int| 0 <= o2 < o ==> ops@[o2] != m,
        decreases ops.len() - o,
    {
        if eq_mode(ops[o], m) {
            assert(p@.effs[e as int][o as int] == m);
            return true;
        }
        o += 1;
    }
    false
}

/// `v_any_mode`.
fn any_mode(p: &EffProg, es: &[usize], m: OpMode) -> (r: bool)
    ensures
        r == v_any_mode(p@, nats(es@), m),
{
    let mut j: usize = 0;
    while j < es.len()
        invariant
            j <= es.len(),
            forall|j2: int| 0 <= j2 < j ==> !#[trigger] v_has_mode(p@, nats(es@)[j2], m),
        decreases es.len() - j,
    {
        if has_mode(p, es[j], m) {
            assert(v_has_mode(p@, nats(es@)[j as int], m));
            return true;
        }
        j += 1;
    }
    false
}

/// `v_all_abortable`.
fn all_abortable(lin: &[Option<bool>]) -> (r: bool)
    ensures
        r == v_all_abortable(lin@),
{
    let mut s: usize = 0;
    while s < lin.len()
        invariant
            s <= lin.len(),
            forall|s2: int| 0 <= s2 < s ==> #[trigger] lin@[s2] != Some(false),
        decreases lin.len() - s,
    {
        if eq_opt(lin[s], Some(false)) {
            assert(lin@[s as int] == Some(false));
            return false;
        }
        s += 1;
    }
    true
}

/// `v_no_lin`.
fn no_lin(lin: &[Option<bool>]) -> (r: bool)
    ensures
        r == v_no_lin(lin@),
{
    let mut s: usize = 0;
    while s < lin.len()
        invariant
            s <= lin.len(),
            forall|s2: int| 0 <= s2 < s ==> #[trigger] lin@[s2] is None,
        decreases lin.len() - s,
    {
        if lin[s].is_some() {
            assert(!(lin@[s as int] is None));
            return false;
        }
        s += 1;
    }
    true
}

/// `v_all_many`.
fn all_many(sig: &EffSig, a: &EffAnn) -> (r: bool)
    ensures
        r == v_all_many(sig@, a@),
{
    no_lin(a.lin.as_slice()) && !(a.k && sig.kmode.is_some() && !eq_kmode(sig.kmode, Some(OpMode::Multi)))
}

/// `v_kept_abortable`.
fn kept_abortable(sig: &EffSig, lin: &[Option<bool>]) -> (r: bool)
    ensures
        r == v_kept_abortable(sig@, lin@),
{
    let mut s: usize = 0;
    while s < lin.len()
        invariant
            s <= lin.len(),
            forall|s2: int| 0 <= s2 < s ==> #[trigger] lin@[s2] != Some(false) || v_is_kept(sig@, s2),
        decreases lin.len() - s,
    {
        let kept = s < sig.kept.len() && sig.kept[s];
        if eq_opt(lin[s], Some(false)) && !kept {
            assert(lin@[s as int] == Some(false) && !v_is_kept(sig@, s as int));
            return false;
        }
        s += 1;
    }
    true
}

/// `v_abort_rule`.
fn abort_rule(sig: &EffSig, lin: &[Option<bool>], own: bool) -> (r: bool)
    ensures
        r == v_abort_rule(sig@, lin@, own),
{
    if own {
        kept_abortable(sig, lin)
    } else {
        all_abortable(lin)
    }
}

/// `v_is_stop`.
pub fn is_stop(sig: &EffSig, j: usize) -> (r: bool)
    ensures
        r == v_is_stop(sig@, j as int),
{
    j < sig.stops.len() && sig.stops[j]
}

/// Each index of `caps` is a stop capability of `sig` (`v_stops_only`).
pub fn stops_only(sig: &EffSig, caps: &[usize]) -> (r: bool)
    ensures
        r == v_stops_only(sig@, nats(caps@)),
{
    let mut j: usize = 0;
    while j < caps.len()
        invariant
            j <= caps.len(),
            forall|j2: int| 0 <= j2 < j ==> v_is_stop(sig@, #[trigger] nats(caps@)[j2] as int),
        decreases caps.len() - j,
    {
        if !is_stop(sig, caps[j]) {
            assert(!v_is_stop(sig@, nats(caps@)[j as int] as int));
            return false;
        }
        j += 1;
    }
    true
}

/// `v_inert`.
fn inert(p: &EffProg, b: usize) -> (r: bool)
    ensures
        r == v_inert(p@, b as nat),
{
    if b >= p.blocks.len() {
        return false;
    }
    let nodes = &p.blocks[b].nodes;
    assert(p@.blocks[b as int].nodes =~= nodes@.map_values(|n: EffNode| n@));
    let mut n: usize = 0;
    while n < nodes.len()
        invariant
            n <= nodes.len(),
            b < p.blocks.len(),
            nodes@.map_values(|x: EffNode| x@) == p@.blocks[b as int].nodes,
            forall|n2: int| 0 <= n2 < n ==> {
                let i = (#[trigger] p@.blocks[b as int].nodes[n2]).instr;
                &&& !(i is Perform)
                &&& !(i is Handle)
                &&& !(i is Resume)
                &&& i is Call ==> i->Call_caps.len() == 0
            },
        decreases nodes.len() - n,
    {
        let nd = &nodes[n];
        assert(p@.blocks[b as int].nodes[n as int] == nd@);
        let passes = match &nd.instr {
            EffInstr::Perform { .. } | EffInstr::Handle { .. } | EffInstr::Resume => true,
            EffInstr::Call { caps, .. } => !caps.is_empty(),
            _ => false,
        };
        if passes {
            return false;
        }
        n += 1;
    }
    true
}

/// `v_susp_ok`.
fn susp_ok(p: &EffProg, sig: &EffSig, after: &EffAnn, ups: &[usize], own: bool) -> (r: bool)
    ensures
        r == v_susp_ok(p@, sig@, after@, nats(ups@), own),
{
    let once_ok = !any_mode(p, ups, OpMode::Once) || abort_rule(sig, after.lin.as_slice(), own);
    let fail_ok = !any_mode(p, ups, OpMode::Fail) || abort_rule(sig, after.lin.as_slice(), own);
    let many_ok = !any_mode(p, ups, OpMode::Multi) || all_many(sig, after);
    once_ok && fail_ok && many_ok
}

/// Clears the slots `moves` of `lin` (`v_remove_moves`).
fn remove_moves(lin: &mut Vec<Option<bool>>, moves: &[usize])
    ensures
        final(lin)@ == v_remove_moves(old(lin)@, nats(moves@)),
{
    let ghost old_lin = lin@;
    let mut m: usize = 0;
    while m < moves.len()
        invariant
            m <= moves.len(),
            lin@.len() == old_lin.len(),
            forall|s: int|
                0 <= s < lin@.len() ==> #[trigger] lin@[s] == if nats(moves@).subrange(0, m as int).contains(
                    s as nat,
                ) {
                    None
                } else {
                    old_lin[s]
                },
        decreases moves.len() - m,
    {
        let ghost before = lin@;
        let mv = moves[m];
        if mv < lin.len() {
            lin.set(mv, None);
        }
        assert forall|s: int| 0 <= s < lin@.len() implies #[trigger] lin@[s] == if nats(moves@).subrange(
            0,
            m as int + 1,
        ).contains(s as nat) {
            None
        } else {
            old_lin[s]
        } by {
            let sub0 = nats(moves@).subrange(0, m as int);
            let sub1 = nats(moves@).subrange(0, m as int + 1);
            assert(sub1 =~= sub0.push(mv as nat));
            assert(sub1[m as int] == mv as nat);
            assert(before[s] == if sub0.contains(s as nat) {
                None
            } else {
                old_lin[s]
            });
            if s == mv as int {
                assert(sub1.contains(s as nat));
            } else {
                assert(lin@[s] == before[s]);
                if sub0.contains(s as nat) {
                    let w = choose|w: int| 0 <= w < sub0.len() && sub0[w] == s as nat;
                    assert(sub1[w] == s as nat);
                }
                if sub1.contains(s as nat) {
                    let w = choose|w: int| 0 <= w < sub1.len() && sub1[w] == s as nat;
                    assert(w != m as int);
                    assert(sub0[w] == s as nat);
                }
            }
        }
        m += 1;
    }
    assert(nats(moves@).subrange(0, m as int) =~= nats(moves@));
    assert(lin@ =~= v_remove_moves(old_lin, nats(moves@)));
}

/// `v_post`, when its indices are in range.
fn post(p: &EffProg, sig: &EffSig, a: &EffAnn, i: &EffInstr) -> (r: Option<EffAnn>)
    ensures
        r matches Some(x) ==> x@ == v_post(p@, sig@, a@, i@),
        r is Some == v_post_some(p@, a@, i@),
{
    let mut env = copy_vec(a.env.as_slice());
    let mut lin = copy_vec(a.lin.as_slice());
    assert(nats(env@) == a@.env);
    match i {
        EffInstr::Acquire { slot, on_abort } => {
            if *slot >= lin.len() {
                return None;
            }
            lin.set(*slot, Some(*on_abort));
        },
        EffInstr::Consume { slot } => {
            if *slot >= lin.len() {
                return None;
            }
            lin.set(*slot, None);
        },
        EffInstr::Call { block, caps, moves } => {
            if *block >= p.blocks.len() {
                return None;
            }
            let rets = &p.blocks[*block].sig.rets;
            assert(nats(rets@) == p@.blocks[*block as int].sig.rets);
            let ghost env0 = nats(a.env@);
            let ghost want = v_call_rets(p@, env0, *block as nat, nats(caps@));
            let mut j: usize = 0;
            while j < rets.len()
                invariant
                    j <= rets.len(),
                    *block < p.blocks.len(),
                    i@ == (VInstr::Call { block: *block as nat, caps: nats(caps@), moves: nats(moves@) }),
                    nats(rets@) == p@.blocks[*block as int].sig.rets,
                    forall|j2: int|
                        0 <= j2 < j ==> #[trigger] p@.blocks[*block as int].sig.rets[j2] < nats(caps@).len() && nats(
                            caps@,
                        )[p@.blocks[*block as int].sig.rets[j2] as int] < a@.env.len(),
                    env0 == nats(a.env@),
                    want == v_call_rets(p@, env0, *block as nat, nats(caps@)),
                    want.len() == rets.len(),
                    nats(env@) == env0 + want.subrange(0, j as int),
                decreases rets.len() - j,
            {
                let r = rets[j];
                assert(p@.blocks[*block as int].sig.rets[j as int] == r as nat);
                if r >= caps.len() {
                    proof {
                        assert(i@ == VInstr::Call { block: *block as nat, caps: nats(caps@), moves: nats(moves@) });
                        assert(!(p@.blocks[*block as int].sig.rets[j as int] < nats(caps@).len()));
                    }
                    return None;
                }
                let c = caps[r];
                assert(nats(caps@)[r as int] == c as nat);
                if c >= a.env.len() {
                    proof {
                        assert(i@ == VInstr::Call { block: *block as nat, caps: nats(caps@), moves: nats(moves@) });
                        assert(!(nats(caps@)[p@.blocks[*block as int].sig.rets[j as int] as int] < a@.env.len()));
                    }
                    return None;
                }
                let x = a.env[c];
                assert(want[j as int] == x as nat);
                let ghost old_env = env@;
                env.push(x);
                assert(nats(env@) =~= nats(old_env).push(x as nat));
                assert(want.subrange(0, j as int + 1) =~= want.subrange(0, j as int).push(want[j as int]));
                assert(nats(env@) =~= env0 + want.subrange(0, j as int + 1));
                j += 1;
            }
            assert(want.subrange(0, j as int) =~= want);
            remove_moves(&mut lin, moves.as_slice());
        },
        EffInstr::Handle { eff, body, moves, .. } => {
            if *body >= p.blocks.len() {
                return None;
            }
            let rets = &p.blocks[*body].sig.rets;
            assert(nats(rets@) == p@.blocks[*body as int].sig.rets);
            let ghost env0 = nats(a.env@);
            let ghost want = v_handle_rets(p@, env0, *eff as nat, *body as nat);
            let mut j: usize = 0;
            while j < rets.len()
                invariant
                    j <= rets.len(),
                    *body < p.blocks.len(),
                    i@ is Handle && i@->Handle_body == *body as nat,
                    nats(rets@) == p@.blocks[*body as int].sig.rets,
                    forall|j2: int| 0 <= j2 < j ==> #[trigger] p@.blocks[*body as int].sig.rets[j2] <= a@.env.len(),
                    env0 == nats(a.env@),
                    want == v_handle_rets(p@, env0, *eff as nat, *body as nat),
                    want.len() == rets.len(),
                    nats(env@) == env0 + want.subrange(0, j as int),
                decreases rets.len() - j,
            {
                let r = rets[j];
                assert(p@.blocks[*body as int].sig.rets[j as int] == r as nat);
                if r > a.env.len() {
                    proof {
                        assert(!(p@.blocks[*body as int].sig.rets[j as int] <= a@.env.len()));
                    }
                    return None;
                }
                let x = if r < a.env.len() {
                    a.env[r]
                } else {
                    *eff
                };
                assert(want[j as int] == x as nat);
                let ghost old_env = env@;
                env.push(x);
                assert(nats(env@) =~= nats(old_env).push(x as nat));
                assert(want.subrange(0, j as int + 1) =~= want.subrange(0, j as int).push(want[j as int]));
                assert(nats(env@) =~= env0 + want.subrange(0, j as int + 1));
                j += 1;
            }
            assert(want.subrange(0, j as int) =~= want);
            remove_moves(&mut lin, moves.as_slice());
        },
        EffInstr::Resume | EffInstr::Capture => {
            let k = if eq_kmode(sig.kmode, Some(OpMode::Once)) {
                false
            } else {
                a.k
            };
            return Some(EffAnn { env, lin, k });
        },
        EffInstr::Perform { .. } | EffInstr::Return => {},
    }
    let r = EffAnn { env, lin, k: a.k };
    proof {
        match i {
            EffInstr::Acquire { .. } => {
                assert(r@.lin =~= v_post(p@, sig@, a@, i@).lin);
            },
            EffInstr::Consume { .. } => {
                assert(r@.lin =~= v_post(p@, sig@, a@, i@).lin);
            },
            _ => {},
        }
    }
    Some(r)
}

/// `v_flows`.
fn flows(a: &EffAnn, b: &EffAnn) -> (r: bool)
    ensures
        r == v_flows(a@, b@),
{
    let e = eq_usizes(b.env.as_slice(), a.env.as_slice());
    proof {
        lemma_nats_eq(b.env@, a.env@);
    }
    e && eq_lins(b.lin.as_slice(), a.lin.as_slice()) && (!b.k || a.k)
}

/// The moved slots are live with the flags of the parameters, with no duplicate.
fn moves_ok(a: &EffAnn, moves: &[usize], lins: &[bool]) -> (r: bool)
    ensures
        r ==> moves.len() == lins.len(),
        r ==> nats(moves@).no_duplicates(),
        r ==> forall|j: int|
            0 <= j < moves.len() ==> v_live(a@.lin, #[trigger] nats(moves@)[j]) && a@.lin[nats(moves@)[j] as int]
                == Some(lins@[j]),
        !r ==> !(moves.len() == lins.len() && nats(moves@).no_duplicates() && forall|j: int|
            0 <= j < moves.len() ==> v_live(a@.lin, #[trigger] nats(moves@)[j]) && a@.lin[nats(moves@)[j] as int]
                == Some(lins@[j])),
{
    if moves.len() != lins.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < moves.len()
        invariant
            j <= moves.len(),
            moves.len() == lins.len(),
            forall|j2: int|
                0 <= j2 < j ==> v_live(a@.lin, #[trigger] nats(moves@)[j2]) && a@.lin[nats(moves@)[j2] as int]
                    == Some(lins@[j2]),
            forall|j2: int, j3: int| 0 <= j2 < j3 < j ==> moves@[j2] != moves@[j3],
        decreases moves.len() - j,
    {
        let m = moves[j];
        assert(nats(moves@)[j as int] == m as nat);
        if m >= a.lin.len() {
            assert(!v_live(a@.lin, nats(moves@)[j as int]));
            return false;
        }
        assert(a@.lin[m as int] == a.lin@[m as int]);
        match a.lin[m] {
            Some(f) => {
                if f != lins[j] {
                    assert(a@.lin[nats(moves@)[j as int] as int] != Some(lins@[j as int]));
                    return false;
                }
            },
            None => {
                assert(!v_live(a@.lin, nats(moves@)[j as int]));
                return false;
            },
        }
        let mut i: usize = 0;
        while i < j
            invariant
                i <= j,
                j < moves.len(),
                m == moves@[j as int],
                forall|i2: int| 0 <= i2 < i ==> moves@[i2] != m,
            decreases j - i,
        {
            if moves[i] == m {
                assert(nats(moves@)[i as int] == nats(moves@)[j as int]);
                return false;
            }
            i += 1;
        }
        j += 1;
    }
    proof {
        assert forall|j2: int, j3: int| 0 <= j2 < moves.len() && 0 <= j3 < moves.len() && j2 != j3 implies nats(
            moves@,
        )[j2] != nats(moves@)[j3] by {
            if j2 < j3 {
                assert(moves@[j2] != moves@[j3]);
            } else {
                assert(moves@[j3] != moves@[j2]);
            }
        }
    }
    true
}

/// The capability arguments of a call are in scope and have the effects of the row of the callee.
fn caps_ok(a: &EffAnn, caps: &[usize], row: &[usize]) -> (r: bool)
    ensures
        r ==> caps.len() == row.len(),
        r ==> forall|j: int|
            0 <= j < caps.len() ==> #[trigger] nats(caps@)[j] < a@.env.len() && a@.env[nats(caps@)[j] as int]
                == nats(row@)[j],
        !r ==> !(caps.len() == row.len() && forall|j: int|
            0 <= j < caps.len() ==> #[trigger] nats(caps@)[j] < a@.env.len() && a@.env[nats(caps@)[j] as int]
                == nats(row@)[j]),
{
    if caps.len() != row.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < caps.len()
        invariant
            j <= caps.len(),
            caps.len() == row.len(),
            forall|j2: int|
                0 <= j2 < j ==> #[trigger] nats(caps@)[j2] < a@.env.len() && a@.env[nats(caps@)[j2] as int]
                    == nats(row@)[j2],
        decreases caps.len() - j,
    {
        let c = caps[j];
        assert(nats(caps@)[j as int] == c as nat);
        if c >= a.env.len() || a.env[c] != row[j] {
            proof {
                if c < a.env.len() {
                    assert(a@.env[c as int] == a.env@[c as int] as nat);
                    assert(nats(row@)[j as int] == row@[j as int] as nat);
                }
            }
            return false;
        }
        j += 1;
    }
    true
}

/// The clauses of a handle of `eff` have the signatures of the rule.
fn clauses_ok(p: &EffProg, env: &[usize], eff: usize, clauses: &[usize]) -> (r: bool)
    requires
        eff < p.effs.len(),
    ensures
        r ==> clauses.len() == p@.effs[eff as int].len(),
        r ==> forall|o: int|
            0 <= o < clauses.len() ==> #[trigger] v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o], o),
        !r ==> !(clauses.len() == p@.effs[eff as int].len() && forall|o: int|
            0 <= o < clauses.len() ==> #[trigger] v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o], o)),
{
    let ops = &p.effs[eff];
    assert(ops@ == p@.effs[eff as int]);
    if clauses.len() != ops.len() {
        return false;
    }
    let mut o: usize = 0;
    while o < clauses.len()
        invariant
            o <= clauses.len(),
            eff < p.effs.len(),
            ops@ == p@.effs[eff as int],
            clauses.len() == ops.len(),
            forall|o2: int|
                0 <= o2 < o ==> #[trigger] v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o2], o2),
        decreases clauses.len() - o,
    {
        let c = clauses[o];
        assert(nats(clauses@)[o as int] == c as nat);
        if c >= p.blocks.len() {
            assert(!v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o as int], o as int));
            return false;
        }
        let cs = &p.blocks[c].sig;
        assert(cs@ == p@.blocks[c as int].sig);
        let same = eq_usizes(cs.caps.as_slice(), env);
        proof {
            lemma_nats_eq(cs.caps@, env@);
        }
        if !same || !cs.rets.is_empty() || !eq_kmode(cs.kmode, Some(ops[o])) || !cs.lins.is_empty() || !cs.stops.is_empty() || cs.near {
            assert(!v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o as int], o as int));
            return false;
        }
        assert(v_clause_ok(p@, nats(env@), eff as nat, nats(clauses@)[o as int], o as int));
        o += 1;
    }
    true
}

/// Each clause of a handle starts with `resume` (`v_near_clauses`).
fn near_clauses(p: &EffProg, clauses: &[usize]) -> (r: bool)
    ensures
        r == v_near_clauses(p@, nats(clauses@)),
{
    let mut o: usize = 0;
    while o < clauses.len()
        invariant
            o <= clauses.len(),
            forall|o2: int|
                0 <= o2 < o ==> #[trigger] nats(clauses@)[o2] < p@.blocks.len() && v_resume_first(
                    p@.blocks[nats(clauses@)[o2] as int],
                ),
        decreases clauses.len() - o,
    {
        let c = clauses[o];
        assert(nats(clauses@)[o as int] == c as nat);
        if c >= p.blocks.len() {
            return false;
        }
        let b = &p.blocks[c];
        assert(b@ == p@.blocks[c as int]);
        if b.nodes.is_empty() {
            assert(!v_resume_first(p@.blocks[nats(clauses@)[o as int] as int]));
            return false;
        }
        assert(b.nodes@[0]@ == b@.nodes[0]);
        match &b.nodes[0].instr {
            EffInstr::Resume => {},
            _ => {
                assert(!v_resume_first(p@.blocks[nats(clauses@)[o as int] as int]));
                return false;
            },
        }
        o += 1;
    }
    true
}

/// The effects that a `resume` passes up (`v_resume_ups`), or `None` if
/// an index of `rups` is not in `env`.
pub fn rups_effects(sig: &EffSig, env: &[usize]) -> (r: Option<Vec<usize>>)
    ensures
        r matches Some(v) ==> v_rups_in(sig@, nats(env@)) && nats(v@) == v_resume_ups(sig@, nats(env@)),
        r is None ==> !v_rups_in(sig@, nats(env@)),
{
    match &sig.rups {
        None => Some(copy_vec(env)),
        Some(rs) => {
            assert(sig@.rups == Some(nats(rs@)));
            let mut v: Vec<usize> = Vec::with_capacity(rs.len());
            let mut j: usize = 0;
            while j < rs.len()
                invariant
                    j <= rs.len(),
                    v.len() == j,
                    sig@.rups == Some(nats(rs@)),
                    forall|j2: int| 0 <= j2 < j ==> #[trigger] rs@[j2] < env.len() && v@[j2] == env@[rs@[j2] as int],
                decreases rs.len() - j,
            {
                if rs[j] >= env.len() {
                    proof {
                        let r = nats(rs@);
                        assert(sig@.rups == Some(r));
                        assert(r.len() == rs@.len());
                        assert(0 <= j < r.len());
                        assert(r[j as int] == rs@[j as int] as nat);
                        assert(nats(env@).len() == env@.len());
                        assert(!(r[j as int] < nats(env@).len()));
                        if v_rups_in(sig@, nats(env@)) {
                            let rr = sig@.rups->Some_0;
                            assert(rr == r);
                            assert(rr[j as int] < nats(env@).len());
                        }
                    }
                    return None;
                }
                v.push(env[rs[j]]);
                j += 1;
            }
            proof {
                assert(sig@.rups == Some(nats(rs@)));
                assert(nats(v@) =~= v_resume_ups(sig@, nats(env@)));
            }
            Some(v)
        },
    }
}

/// [`v_quiet_body`].
fn quiet_body(p: &EffProg, b: usize) -> (r: bool)
    ensures
        r == v_quiet_body(p@, b as nat),
{
    if b >= p.blocks.len() {
        return false;
    }
    let nodes = &p.blocks[b].nodes;
    assert(p@.blocks[b as int].nodes =~= nodes@.map_values(|n: EffNode| n@));
    let mut n: usize = 0;
    while n < nodes.len()
        invariant
            n <= nodes.len(),
            b < p.blocks.len(),
            nodes@.map_values(|x: EffNode| x@) == p@.blocks[b as int].nodes,
            forall|n2: int| 0 <= n2 < n ==> #[trigger] v_quiet_node(p@, b as nat, n2),
        decreases nodes.len() - n,
    {
        let nd = &nodes[n];
        assert(p@.blocks[b as int].nodes[n as int] == nd@);
        match &nd.instr {
            EffInstr::Return => {},
            EffInstr::Perform { .. } => {
                if nd.succ.is_empty() {
                    assert(!v_quiet_node(p@, b as nat, n as int));
                    return false;
                }
                let mut i: usize = 0;
                while i < nd.succ.len()
                    invariant
                        i <= nd.succ.len(),
                        nodes@.map_values(|x: EffNode| x@) == p@.blocks[b as int].nodes,
                        b < p.blocks.len(),
                        n < nodes.len(),
                        p@.blocks[b as int].nodes[n as int] == nd@,
                        nd@.instr is Perform,
                        forall|i2: int| 0 <= i2 < i ==> #[trigger] nats(nd.succ@)[i2] < p@.blocks[b as int].nodes.len()
                            && p@.blocks[b as int].nodes[nats(nd.succ@)[i2] as int].instr is Return,
                    decreases nd.succ.len() - i,
                {
                    let m = nd.succ[i];
                    assert(nats(nd.succ@)[i as int] == m as nat);
                    assert(nd@.succ == nats(nd.succ@));
                    if m >= nodes.len() {
                        assert(!v_quiet_node(p@, b as nat, n as int));
                        return false;
                    }
                    assert(p@.blocks[b as int].nodes[m as int] == nodes@[m as int]@);
                    if !matches!(nodes[m].instr, EffInstr::Return) {
                        assert(!(nodes@[m as int]@.instr is Return));
                        assert(!v_quiet_node(p@, b as nat, n as int));
                        return false;
                    }
                    i += 1;
                }
            },
            _ => {
                assert(!v_quiet_node(p@, b as nat, n as int));
                return false;
            },
        }
        n += 1;
    }
    true
}

/// [`v_rups_quiet`].
fn rups_quiet(p: &EffProg, clauses: &[usize], body: usize) -> (r: bool)
    ensures
        r == v_rups_quiet(p@, nats(clauses@), body as nat),
{
    let mut o: usize = 0;
    while o < clauses.len()
        invariant
            o <= clauses.len(),
            forall|o2: int| 0 <= o2 < o ==> nats(clauses@)[o2] < p@.blocks.len() ==> (#[trigger] p@.blocks[nats(clauses@)[o2] as int]).sig.rups is None,
        decreases clauses.len() - o,
    {
        let c = clauses[o];
        if c < p.blocks.len() && p.blocks[c].sig.rups.is_some() {
            assert(nats(clauses@)[o as int] == c as nat);
            assert(p@.blocks[c as int].sig == p.blocks@[c as int].sig@);
            return quiet_body(p, body);
        }
        proof {
            if c < p.blocks.len() {
                assert(p@.blocks[c as int].sig == p.blocks@[c as int].sig@);
            }
        }
        o += 1;
    }
    true
}

/// With `v_rets_wf`, the rules of an instruction give the indices that
/// `v_post` reads: the exec `post` then gives a result.
proof fn lemma_post_some(p: VProg, sig: VSig, a: VAnn, i: VInstr)
    requires
        v_rets_wf(p),
        v_instr_ok(p, sig, a, i),
    ensures
        v_post_some(p, a, i),
{
    if let VInstr::Call { block, caps, moves } = i {
        let cs = p.blocks[block as int].sig;
        assert forall|j: int| 0 <= j < cs.rets.len() implies #[trigger] p.blocks[block as int].sig.rets[j] < caps.len()
            && caps[p.blocks[block as int].sig.rets[j] as int] < a.env.len() by {
            assert(p.blocks[block as int].sig.rets[j] < p.blocks[block as int].sig.caps.len());
            let x = cs.rets[j] as int;
            assert(caps[x] < a.env.len());
        }
    }
}

/// `v_instr_ok`.
fn instr_ok(p: &EffProg, sig: &EffSig, a: &EffAnn, i: &EffInstr) -> (r: bool)
    ensures
        r ==> v_instr_ok(p@, sig@, a@, i@),
        v_rets_wf(p@) && v_instr_ok(p@, sig@, a@, i@) ==> r,
{
    match i {
        EffInstr::Acquire { slot, .. } => *slot < a.lin.len() && a.lin[*slot].is_none(),
        EffInstr::Consume { slot } => *slot < a.lin.len() && a.lin[*slot].is_some(),
        EffInstr::Call { block, caps, moves } => {
            if *block >= p.blocks.len() {
                return false;
            }
            let cs = &p.blocks[*block].sig;
            assert(cs@ == p@.blocks[*block as int].sig);
            if cs.kmode.is_some() || cs.near || cs.stops.len() > cs.caps.len() || !caps_ok(a, caps.as_slice(), cs.caps.as_slice()) || !moves_ok(a, moves.as_slice(), cs.lins.as_slice()) {
                return false;
            }
            let mut j: usize = 0;
            while j < caps.len()
                invariant
                    j <= caps.len(),
                    *block < p.blocks.len(),
                    i@ == (VInstr::Call { block: *block as nat, caps: nats(caps@), moves: nats(moves@) }),
                    cs@ == p@.blocks[*block as int].sig,
                    forall|j2: int| 0 <= j2 < j && #[trigger] v_is_stop(cs@, j2) ==> v_is_stop(sig@, nats(caps@)[j2] as int),
                decreases caps.len() - j,
            {
                if is_stop(cs, j) && !is_stop(sig, caps[j]) {
                    assert(nats(caps@)[j as int] == caps[j as int] as nat);
                    assert(v_is_stop(cs@, j as int) && !v_is_stop(sig@, nats(caps@)[j as int] as int));
                    return false;
                }
                j += 1;
            }
            let own = stops_only(sig, caps.as_slice());
            match post(p, sig, a, i) {
                Some(after) => susp_ok(p, sig, &after, cs.caps.as_slice(), own),
                None => {
                    proof {
                        if v_rets_wf(p@) && v_instr_ok(p@, sig@, a@, i@) {
                            lemma_post_some(p@, sig@, a@, i@);
                        }
                    }
                    false
                },
            }
        },
        EffInstr::Handle { eff, clauses, body, moves } => {
            if *eff >= p.effs.len() || *body >= p.blocks.len() {
                return false;
            }
            if !clauses_ok(p, a.env.as_slice(), *eff, clauses.as_slice()) || !rups_quiet(p, clauses.as_slice(), *body) {
                return false;
            }
            let bs = &p.blocks[*body].sig;
            assert(bs@ == p@.blocks[*body as int].sig);
            if bs.stops.len() > bs.caps.len() {
                return false;
            }
            if bs.near && !near_clauses(p, clauses.as_slice()) {
                return false;
            }
            let mut j: usize = 0;
            while j < a.env.len()
                invariant
                    j <= a.env.len(),
                    *body < p.blocks.len(),
                    i@ == (VInstr::Handle { eff: *eff as nat, clauses: nats(clauses@), body: *body as nat, moves: nats(moves@) }),
                    bs@ == p@.blocks[*body as int].sig,
                    forall|j2: int| 0 <= j2 < j && #[trigger] v_is_stop(bs@, j2) ==> v_is_stop(sig@, j2),
                decreases a.env.len() - j,
            {
                if is_stop(bs, j) && !is_stop(sig, j) {
                    assert(v_is_stop(bs@, j as int) && !v_is_stop(sig@, j as int));
                    return false;
                }
                j += 1;
            }
            if is_stop(bs, a.env.len()) {
                let mut o: usize = 0;
                while o < clauses.len()
                    invariant
                        o <= clauses.len(),
                        *body < p.blocks.len(),
                        i@ == (VInstr::Handle { eff: *eff as nat, clauses: nats(clauses@), body: *body as nat, moves: nats(moves@) }),
                        bs@ == p@.blocks[*body as int].sig,
                        v_is_stop(bs@, a@.env.len() as int),
                        forall|o2: int| 0 <= o2 < o ==> #[trigger] v_inert(p@, nats(clauses@)[o2]),
                    decreases clauses.len() - o,
                {
                    if !inert(p, clauses[o]) {
                        assert(nats(clauses@)[o as int] == clauses[o as int] as nat);
                        assert(!v_inert(p@, nats(clauses@)[o as int]));
                        return false;
                    }
                    o += 1;
                }
            }
            let mut want = copy_vec(a.env.as_slice());
            want.push(*eff);
            let same = eq_usizes(bs.caps.as_slice(), want.as_slice());
            proof {
                lemma_nats_eq(bs.caps@, want@);
                assert(nats(want@) =~= nats(a.env@).push(*eff as nat));
            }
            if !same || bs.kmode.is_some() || !moves_ok(a, moves.as_slice(), bs.lins.as_slice()) {
                return false;
            }
            let mut j: usize = 0;
            while j < bs.rets.len()
                invariant
                    j <= bs.rets.len(),
                    *body < p.blocks.len(),
                    i@ == (VInstr::Handle { eff: *eff as nat, clauses: nats(clauses@), body: *body as nat, moves: nats(moves@) }),
                    bs@ == p@.blocks[*body as int].sig,
                    forall|j2: int| 0 <= j2 < j ==> #[trigger] nats(bs.rets@)[j2] < a@.env.len(),
                decreases bs.rets.len() - j,
            {
                if bs.rets[j] >= a.env.len() {
                    assert(nats(bs.rets@)[j as int] == bs.rets[j as int] as nat);
                    assert(!(bs@.rets[j as int] < a@.env.len()));
                    return false;
                }
                j += 1;
            }
            match post(p, sig, a, i) {
                Some(after) => susp_ok(p, sig, &after, a.env.as_slice(), false),
                None => {
                    proof {
                        if v_rets_wf(p@) && v_instr_ok(p@, sig@, a@, i@) {
                            lemma_post_some(p@, sig@, a@, i@);
                        }
                    }
                    false
                },
            }
        },
        EffInstr::Perform { cap, op } => {
            if *cap >= a.env.len() {
                return false;
            }
            let e = a.env[*cap];
            if e >= p.effs.len() || *op >= p.effs[e].len() {
                return false;
            }
            assert(p.effs@[e as int]@ == p@.effs[e as int]);
            match p.effs[e][*op] {
                OpMode::Multi => all_many(sig, a),
                OpMode::Once if sig.near && *cap + 1 == sig.caps.len() => true,
                OpMode::Once | OpMode::Fail => abort_rule(sig, a.lin.as_slice(), is_stop(sig, *cap)),
            }
        },
        EffInstr::Resume => {
            if !a.k || !resume_allowed(sig.kmode) {
                return false;
            }
            let Some(ups) = rups_effects(sig, a.env.as_slice()) else {
                return false;
            };
            match post(p, sig, a, i) {
                Some(after) => susp_ok(p, sig, &after, ups.as_slice(), false),
                None => false,
            }
        },
        EffInstr::Capture => a.k && resume_allowed(sig.kmode),
        EffInstr::Return => no_lin(a.lin.as_slice()),
    }
}

/// The state at the entry of block `b`.
fn entry_ann(b: &EffBlock) -> (r: Option<EffAnn>)
    ensures
        r matches Some(x) ==> x@ == v_entry(b@),
        r is Some == (b.sig.lins.len() <= b.nslots),
{
    if b.sig.lins.len() > b.nslots {
        return None;
    }
    let mut lin: Vec<Option<bool>> = Vec::new();
    let mut s: usize = 0;
    while s < b.nslots
        invariant
            s <= b.nslots,
            b.sig.lins.len() <= b.nslots,
            lin@.len() == s,
            forall|s2: int|
                0 <= s2 < s ==> #[trigger] lin@[s2] == if s2 < b.sig.lins.len() {
                    Some(b.sig.lins@[s2])
                } else {
                    None
                },
        decreases b.nslots - s,
    {
        if s < b.sig.lins.len() {
            lin.push(Some(b.sig.lins[s]));
        } else {
            lin.push(None);
        }
        s += 1;
    }
    let r = EffAnn { env: copy_vec(b.sig.caps.as_slice()), lin, k: b.sig.kmode.is_some() };
    assert(r@.lin =~= v_entry(b@).lin);
    Some(r)
}

/// The rules of node `n` of block `bi`.
fn node_ok(p: &EffProg, bi: usize, n: usize) -> (r: bool)
    requires
        bi < p.blocks.len(),
        n < p.blocks[bi as int].nodes.len(),
    ensures
        r ==> v_node_ok(p@, p@.blocks[bi as int], n as int),
        v_rets_wf(p@) && v_node_ok(p@, p@.blocks[bi as int], n as int) ==> r,
{
    let b = &p.blocks[bi];
    let nd = &b.nodes[n];
    assert(b@ == p@.blocks[bi as int]);
    assert(nd@ == b@.nodes[n as int]);
    if nd.ann.lin.len() != b.nslots || !instr_ok(p, &b.sig, &nd.ann, &nd.instr) {
        return false;
    }
    if matches!(nd.instr, EffInstr::Return) {
        return true;
    }
    if nd.succ.is_empty() {
        return false;
    }
    let Some(after) = post(p, &b.sig, &nd.ann, &nd.instr) else {
        proof {
            if v_rets_wf(p@) {
                lemma_post_some(p@, b@.sig, nd@.ann, nd@.instr);
            }
        }
        return false;
    };
    let mut i: usize = 0;
    while i < nd.succ.len()
        invariant
            i <= nd.succ.len(),
            bi < p.blocks.len(),
            n < b.nodes.len(),
            b.nodes.len() == b@.nodes.len(),
            b@ == p@.blocks[bi as int],
            nd@ == b@.nodes[n as int],
            !(nd@.instr is Return),
            after@ == v_post(p@, b@.sig, nd@.ann, nd@.instr),
            forall|i2: int|
                0 <= i2 < i ==> #[trigger] nd@.succ[i2] < b@.nodes.len() && v_flows(after@, b@.nodes[nd@.succ[i2] as int].ann),
        decreases nd.succ.len() - i,
    {
        let m = nd.succ[i];
        assert(nd@.succ[i as int] == m as nat);
        assert(p@.blocks[bi as int].nodes[n as int].succ[i as int] == m as nat);
        if m >= b.nodes.len() {
            return false;
        }
        assert(b.nodes@[m as int]@ == b@.nodes[m as int]);
        if !flows(&after, &b.nodes[m].ann) {
            assert(!v_flows(after@, b@.nodes[nd@.succ[i as int] as int].ann));
            return false;
        }
        i += 1;
    }
    true
}

/// The rules of block `bi`.
fn block_ok(p: &EffProg, bi: usize) -> (r: Result<(), EffError>)
    requires
        bi < p.blocks.len(),
    ensures
        r is Ok ==> v_block_ok(p@, p@.blocks[bi as int]),
        v_rets_wf(p@) && v_block_ok(p@, p@.blocks[bi as int]) ==> r is Ok,
{
    let b = &p.blocks[bi];
    assert(b@ == p@.blocks[bi as int]);
    if b.nodes.is_empty() {
        return Err(EffError::Block { block: bi });
    }
    let mut j: usize = 0;
    while j < b.sig.rets.len()
        invariant
            j <= b.sig.rets.len(),
            bi < p.blocks.len(),
            b@ == p@.blocks[bi as int],
            forall|j2: int| 0 <= j2 < j ==> #[trigger] nats(b.sig.rets@)[j2] < b.sig.caps.len(),
        decreases b.sig.rets.len() - j,
    {
        if b.sig.rets[j] >= b.sig.caps.len() {
            assert(b@.sig.rets[j as int] == b.sig.rets@[j as int] as nat);
            return Err(EffError::Block { block: bi });
        }
        j += 1;
    }
    let Some(ent) = entry_ann(b) else {
        return Err(EffError::Block { block: bi });
    };
    assert(b.nodes@[0]@ == b@.nodes[0]);
    if !flows(&ent, &b.nodes[0].ann) {
        return Err(EffError::Block { block: bi });
    }
    let mut n: usize = 0;
    while n < b.nodes.len()
        invariant
            n <= b.nodes.len(),
            bi < p.blocks.len(),
            b@ == p@.blocks[bi as int],
            b.nodes.len() == p.blocks@[bi as int].nodes.len(),
            forall|n2: int| 0 <= n2 < n ==> #[trigger] v_node_ok(p@, p@.blocks[bi as int], n2),
        decreases b.nodes.len() - n,
    {
        if !node_ok(p, bi, n) {
            assert(!v_node_ok(p@, p@.blocks[bi as int], n as int) || !v_rets_wf(p@));
            return Err(EffError::Node { block: bi, node: n });
        }
        n += 1;
    }
    Ok(())
}

/// A mirror that keeps the rules has `v_rets_wf` (from `v_block_ok`).
proof fn lemma_rets_wf(p: VProg)
    requires
        spec_eff_ok(p),
    ensures
        v_rets_wf(p),
{
    assert forall|b: int, j: int|
        0 <= b < p.blocks.len() && 0 <= j < p.blocks[b].sig.rets.len() implies #[trigger] p.blocks[b].sig.rets[j]
            < p.blocks[b].sig.caps.len() by {
        assert(v_block_ok(p, p.blocks[b]));
    }
}

/// Checks the rules of the effects checker on the mirror `p`. It accepts
/// exactly the mirrors that keep the rules (`spec_eff_ok`).
pub fn eff_check(p: &EffProg) -> (r: Result<(), EffError>)
    ensures
        r is Ok == spec_eff_ok(p@),
{
    if p.main >= p.blocks.len() {
        return Err(EffError::Main);
    }
    let ms = &p.blocks[p.main].sig;
    assert(ms@ == p@.blocks[p.main as int].sig);
    if !ms.caps.is_empty() || !ms.rets.is_empty() || ms.kmode.is_some() || !ms.lins.is_empty() || ms.rups.is_some() || !ms.kept.is_empty() || !ms.stops.is_empty() || ms.near {
        return Err(EffError::Main);
    }
    proof {
        if spec_eff_ok(p@) {
            lemma_rets_wf(p@);
        }
    }
    let mut b: usize = 0;
    while b < p.blocks.len()
        invariant
            b <= p.blocks.len(),
            p.main < p.blocks.len(),
            ms@ == p@.blocks[p.main as int].sig,
            spec_eff_ok(p@) ==> v_rets_wf(p@),
            forall|b2: int| 0 <= b2 < b ==> #[trigger] v_block_ok(p@, p@.blocks[b2]),
        decreases p.blocks.len() - b,
    {
        let r = block_ok(p, b);
        if r.is_err() {
            assert(!spec_eff_ok(p@)) by {
                if spec_eff_ok(p@) {
                    assert(v_block_ok(p@, p@.blocks[b as int]));
                }
            }
            return r;
        }
        b += 1;
    }
    Ok(())
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn sig(caps: Vec<usize>, kmode: Option<OpMode>) -> EffSig {
        EffSig {
            caps,
            rets: Vec::new(),
            kmode,
            lins: Vec::new(),
            rups: None,
            kept: vec![],
            stops: vec![],
            near: false,
        }
    }

    fn ann(env: Vec<usize>, k: bool) -> EffAnn {
        EffAnn {
            env,
            lin: Vec::new(),
            k,
        }
    }

    fn node(instr: EffInstr, succ: Vec<usize>, a: EffAnn) -> EffNode {
        EffNode {
            instr,
            succ,
            ann: a,
        }
    }

    fn block(s: EffSig, nodes: Vec<EffNode>) -> EffBlock {
        EffBlock {
            sig: s,
            nslots: 0,
            nodes,
        }
    }

    /// The probe of `proofs/effects/src/dead_copy.rs`: the clause of `ask`
    /// performs `choose` with a dead `once` continuation. With `twin`, it
    /// resumes after `choose`.
    fn probe(twin: bool, k_at_perform: bool) -> EffProg {
        let mut ca = vec![node(
            EffInstr::Perform { cap: 0, op: 0 },
            vec![1],
            ann(vec![0], k_at_perform),
        )];
        if twin {
            ca.push(node(EffInstr::Resume, vec![2], ann(vec![0], k_at_perform)));
        }
        ca.push(node(EffInstr::Return, Vec::new(), ann(vec![0], false)));
        EffProg {
            effs: vec![vec![OpMode::Multi], vec![OpMode::Once]],
            blocks: vec![
                block(
                    sig(Vec::new(), None),
                    vec![
                        node(
                            EffInstr::Handle {
                                eff: 0,
                                clauses: vec![4],
                                body: 1,
                                moves: Vec::new(),
                            },
                            vec![1],
                            ann(Vec::new(), false),
                        ),
                        node(EffInstr::Return, Vec::new(), ann(Vec::new(), false)),
                    ],
                ),
                block(
                    sig(vec![0], None),
                    vec![
                        node(
                            EffInstr::Handle {
                                eff: 1,
                                clauses: vec![3],
                                body: 2,
                                moves: Vec::new(),
                            },
                            vec![1],
                            ann(vec![0], false),
                        ),
                        node(EffInstr::Return, Vec::new(), ann(vec![0], false)),
                    ],
                ),
                block(
                    sig(vec![0, 1], None),
                    vec![
                        node(
                            EffInstr::Perform { cap: 1, op: 0 },
                            vec![1],
                            ann(vec![0, 1], false),
                        ),
                        node(EffInstr::Return, Vec::new(), ann(vec![0, 1], false)),
                    ],
                ),
                block(sig(vec![0], Some(OpMode::Once)), ca),
                block(
                    sig(Vec::new(), Some(OpMode::Multi)),
                    vec![
                        node(EffInstr::Resume, vec![1], ann(Vec::new(), true)),
                        node(EffInstr::Resume, vec![2], ann(Vec::new(), true)),
                        node(EffInstr::Return, Vec::new(), ann(Vec::new(), true)),
                    ],
                ),
            ],
            main: 0,
        }
    }

    #[test]
    fn dead_once_copy_passes() {
        assert_eq!(eff_check(&probe(false, false)), Ok(()));
    }

    #[test]
    fn live_once_copy_fails() {
        // `k` at the perform breaks the multi rule.
        assert_eq!(
            eff_check(&probe(true, true)),
            Err(EffError::Node { block: 3, node: 0 })
        );
        // No `k` at the perform: the resume after it has no `k`.
        assert_eq!(
            eff_check(&probe(true, false)),
            Err(EffError::Node { block: 3, node: 1 })
        );
    }

    /// `handle E { op => clause } in body`, with `E.op` of mode `fail`.
    /// The body performs `E.op`. With `resumes`, the clause resumes.
    fn fail_prog(resumes: bool) -> EffProg {
        let mut clause = Vec::new();
        if resumes {
            clause.push(node(EffInstr::Resume, vec![1], ann(Vec::new(), true)));
        }
        clause.push(node(
            EffInstr::Return,
            Vec::new(),
            ann(Vec::new(), !resumes),
        ));
        EffProg {
            effs: vec![vec![OpMode::Fail]],
            blocks: vec![
                block(
                    sig(Vec::new(), None),
                    vec![
                        node(
                            EffInstr::Handle {
                                eff: 0,
                                clauses: vec![2],
                                body: 1,
                                moves: Vec::new(),
                            },
                            vec![1],
                            ann(Vec::new(), false),
                        ),
                        node(EffInstr::Return, Vec::new(), ann(Vec::new(), false)),
                    ],
                ),
                block(
                    sig(vec![0], None),
                    vec![
                        node(
                            EffInstr::Perform { cap: 0, op: 0 },
                            vec![1],
                            ann(vec![0], false),
                        ),
                        node(EffInstr::Return, Vec::new(), ann(vec![0], false)),
                    ],
                ),
                block(sig(Vec::new(), Some(OpMode::Fail)), clause),
            ],
            main: 0,
        }
    }

    #[test]
    fn a_clause_of_fail_cannot_resume() {
        assert_eq!(eff_check(&fail_prog(false)), Ok(()));
        assert_eq!(
            eff_check(&fail_prog(true)),
            Err(EffError::Node { block: 2, node: 0 })
        );
    }

    #[test]
    fn the_uses_of_the_continuation_of_fail_are_rejected() {
        assert!(resume_allowed(Some(OpMode::Once)));
        assert!(resume_allowed(Some(OpMode::Multi)));
        assert!(!resume_allowed(Some(OpMode::Fail)));
        assert!(!resume_allowed(None));
        assert_eq!(rejected_uses(OpMode::Fail, &[3, 7]), vec![3, 7]);
        assert!(rejected_uses(OpMode::Once, &[3, 7]).is_empty());
        assert!(rejected_uses::<u32>(OpMode::Multi, &[]).is_empty());
    }

    #[test]
    fn linear_values_follow_the_edges() {
        // acquire 0 ; consume 0 ; return
        let lin = |live: bool| if live { vec![Some(true)] } else { vec![None] };
        let ok = |leak: bool| EffProg {
            effs: Vec::new(),
            blocks: vec![EffBlock {
                sig: sig(Vec::new(), None),
                nslots: 1,
                nodes: vec![
                    node(
                        EffInstr::Acquire {
                            slot: 0,
                            on_abort: true,
                        },
                        vec![if leak { 2 } else { 1 }],
                        EffAnn {
                            env: Vec::new(),
                            lin: lin(false),
                            k: false,
                        },
                    ),
                    node(
                        EffInstr::Consume { slot: 0 },
                        vec![2],
                        EffAnn {
                            env: Vec::new(),
                            lin: lin(true),
                            k: false,
                        },
                    ),
                    node(
                        EffInstr::Return,
                        Vec::new(),
                        EffAnn {
                            env: Vec::new(),
                            lin: lin(false),
                            k: false,
                        },
                    ),
                ],
            }],
            main: 0,
        };
        assert_eq!(eff_check(&ok(false)), Ok(()));
        assert_eq!(
            eff_check(&ok(true)),
            Err(EffError::Node { block: 0, node: 0 })
        );
    }
}

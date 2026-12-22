//! # The static checker
//!
//! The checker gives each pc of a block a state (`SS`, an annotation). It holds
//! * `env`: the effect of each capability in scope (rule a),
//! * `lin`: the live linear slots, each with its `on abort` flag (rule c),
//! * `k`: the frame can still resume its continuation (rule b: `resume` needs
//!   `k`, and consumes a `once` `k`). `k` is true at the entry of a clause. An
//!   edge of a `goto` can drop it: the continuation is then dead on that path.
//!
//! The annotation of a block starts at `entry`. An instruction other than
//! `goto` goes on to the next pc, whose state is `post` of the instruction
//! (equal). A `goto` flows into each target (`flows`): `env` and `lin` are
//! equal on each edge, and `k` at the target is at most the conjunction of the
//! edges (track P stage P7, the join of `SS`). A block with no `goto` has
//! exactly one annotation (`ss_line`).
//!
//! Rules at suspension points (a call, a handle, a resume, a perform). A
//! suspension point "passes up" some capabilities: the frames above can
//! perform through them, and such a perform captures this frame.
//! * Abort rule: if a passed-up capability has a `once` or a `fail`
//!   operation, the continuation can abort, so each live linear value must
//!   declare `on abort`. A frame that passes up only stop capabilities
//!   (`Sig::stops`) needs no `on abort` for a value in a kept slot
//!   (`kept_abortable`): an abort there stops at the handler of a stop
//!   capability, and the value goes back to its handle site. The clauses of
//!   such a handler are inert.
//! * Multi rule: if a passed-up capability has a `multi` operation, the frame
//!   can be copied, so it must hold no linear value, and it must not resume its
//!   `once` continuation after the copy (`k` false). A fresh `once`
//!   continuation that is dead can be copied: the copies share it, and none of
//!   them resumes it (track P stage L4).
//! * A `resume` passes up the capabilities of the clause, or only those of
//!   `rups` (`Sig`). A clause with `rups` needs a handled body that is quiet
//!   after each perform (`quiet_body`): only that body runs above the
//!   clause frame, and it can only return.
//! * Escape rule (d): a handle body cannot return its own capability.
//! * No-continuation rule (W0504): a clause of a `fail` operation cannot
//!   resume (`Resume` needs a clause whose mode is not `Fail`).
//! * Near rule (track P, "near capabilities"): a handled body with
//!   `Sig::near` has a handler whose clauses each start with `resume`, for
//!   `once` operations only. A perform through its own capability from the
//!   body does not abort, so it needs no abort rule. No call starts such a
//!   body, and no clause is near.
//! * Capture rule (plan stage F16): `Capture` gives the continuation to a
//!   value. It needs `k`, as `Resume` does, and consumes a `once` `k`. It
//!   is not a suspension point.

use vstd::prelude::*;
use super::model::*;

verus! {

/// The checker state at one program point.
pub struct SS {
    pub env: Seq<EffId>,
    pub lin: Map<Slot, bool>,
    pub k: bool,
}

/// The checker state at the start of a block. Linear parameter `j` is live in slot `j`.
pub open spec fn entry(sig: Sig) -> SS {
    SS { env: sig.caps, lin: seq_map(sig.lins), k: sig.kmode is Some }
}

/// Effect `e` is declared and has an operation of mode `m`.
pub open spec fn has_mode(prog: Prog, e: EffId, m: Mode) -> bool {
    prog.effs.contains_key(e) && exists|o: int|
        0 <= o < prog.effs[e].len() && #[trigger] prog.effs[e][o] == m
}

/// One of the effects `es` has an operation of mode `m`.
pub open spec fn any_mode(prog: Prog, es: Seq<EffId>, m: Mode) -> bool {
    exists|j: int| 0 <= j < es.len() && #[trigger] has_mode(prog, es[j], m)
}

/// Abort rule: each live linear value declares `on abort`.
pub open spec fn all_abortable(ss: SS) -> bool {
    forall|sl: Slot| #[trigger] ss.lin.contains_key(sl) ==> ss.lin[sl]
}

/// Abort rule at a suspension point that passes up only stop capabilities:
/// each live linear value declares `on abort`, or is in a kept slot. An
/// abort there stops at the handler of a stop capability, and the value
/// goes back to its handle site (`step_unwind_keep`).
pub open spec fn kept_abortable(sig: Sig, ss: SS) -> bool {
    forall|sl: Slot| #[trigger] ss.lin.contains_key(sl) ==> ss.lin[sl] || is_kept(sig, sl)
}

/// Each index of `idxs` is a stop capability of `sig`.
pub open spec fn stops_only(sig: Sig, idxs: Seq<nat>) -> bool {
    forall|j: int| 0 <= j < idxs.len() ==> is_stop(sig, #[trigger] idxs[j] as int)
}

/// The stop capabilities of `sig` are capability parameters.
pub open spec fn stops_ok(sig: Sig) -> bool {
    sig.stops.len() <= sig.caps.len()
}

/// The abort rule: with `own` (the point passes up only stop
/// capabilities), `kept_abortable`, else `all_abortable`.
pub open spec fn abort_rule(sig: Sig, ss: SS, own: bool) -> bool {
    if own {
        kept_abortable(sig, ss)
    } else {
        all_abortable(ss)
    }
}

/// Capability parameter `cap` of a block with signature `sig` is its own
/// near capability: the block is the handled body of a handler whose
/// clauses resume first, and `cap` is the capability of that handler (the
/// last parameter). A perform through it from the block does not abort.
pub open spec fn near_cap(sig: Sig, cap: int) -> bool {
    sig.near && cap + 1 == sig.caps.len()
}

/// The clauses `clauses` of a handler resume first: each one starts with
/// `resume`. Only a `once` operation of such a handler is near
/// (`near_at`): the rules of `fail` and `multi` performs do not change.
pub open spec fn near_clauses(prog: Prog, clauses: Seq<BlockId>) -> bool {
    forall|o: int|
        0 <= o < clauses.len() ==> prog.blocks[#[trigger] clauses[o]].code.len() > 0
            && prog.blocks[clauses[o]].code[0] is Resume
}

/// Block `b` cannot be captured: no instruction passes up a capability.
/// It has no `perform`, no `handle`, no `resume`, and only calls that pass
/// no capability. The clauses of the handler of a stop capability are
/// inert: they cannot wait for an abort while they hold the continuation
/// of the body.
pub open spec fn inert(prog: Prog, b: BlockId) -> bool {
    let code = prog.blocks[b].code;
    forall|pc: int|
        0 <= pc < code.len() ==> !(#[trigger] code[pc] is Perform) && !(code[pc] is Handle) && !(code[pc] is Resume)
            && (code[pc] is Call ==> code[pc]->Call_caps.len() == 0)
}

/// Multi rule: no live linear value, and no `once` (or `fail`)
/// continuation that the frame can still resume.
pub open spec fn all_many(sig: Sig, ss: SS) -> bool {
    &&& forall|sl: Slot| !#[trigger] ss.lin.contains_key(sl)
    &&& !(ss.k && sig.kmode is Some && sig.kmode != Some(Mode::Multi))
}

/// The rules for a suspension point that passes up capabilities of effects
/// `ups`. `after` is the checker state while the frame is suspended. `own`:
/// the point passes up only stop capabilities.
pub open spec fn susp_ok(prog: Prog, sig: Sig, after: SS, ups: Seq<EffId>, own: bool) -> bool {
    &&& any_mode(prog, ups, Mode::Once) ==> abort_rule(sig, after, own)
    &&& any_mode(prog, ups, Mode::Fail) ==> abort_rule(sig, after, own)
    &&& any_mode(prog, ups, Mode::Multi) ==> all_many(sig, after)
}

/// The effects of the capabilities that a callee returns.
pub open spec fn call_ret_effs(prog: Prog, env: Seq<EffId>, block: BlockId, caps: Seq<nat>) -> Seq<EffId> {
    let rets = prog.blocks[block].sig.rets;
    Seq::new(rets.len(), |j: int| env[caps[rets[j] as int] as int])
}

/// The effects of the capabilities that a handle body returns.
pub open spec fn handle_ret_effs(prog: Prog, env: Seq<EffId>, eff: EffId, body: BlockId) -> Seq<EffId> {
    let rets = prog.blocks[body].sig.rets;
    Seq::new(rets.len(), |j: int| env.push(eff)[rets[j] as int])
}

/// The checker state after instruction `i`.
pub open spec fn post(prog: Prog, sig: Sig, ss: SS, i: Instr) -> SS {
    match i {
        Instr::Acquire { slot, on_abort } => SS { lin: ss.lin.insert(slot, on_abort), ..ss },
        Instr::Consume { slot } => SS { lin: ss.lin.remove(slot), ..ss },
        Instr::Call { block, caps, moves } => SS {
            env: ss.env + call_ret_effs(prog, ss.env, block, caps),
            lin: remove_all(ss.lin, moves),
            ..ss
        },
        Instr::Handle { eff, body, moves, .. } => SS {
            env: ss.env + handle_ret_effs(prog, ss.env, eff, body),
            lin: remove_all(ss.lin, moves),
            ..ss
        },
        Instr::Perform { .. } => ss,
        Instr::Resume => SS {
            k: if sig.kmode == Some(Mode::Once) {
                false
            } else {
                ss.k
            },
            ..ss
        },
        Instr::Capture => SS {
            k: if sig.kmode == Some(Mode::Once) {
                false
            } else {
                ss.k
            },
            ..ss
        },
        Instr::Return => ss,
        Instr::Goto { .. } => ss,
    }
}

/// The state `a` flows into `b` on an edge of a `goto`: `env` and `lin` are
/// equal, and `b` has `k` only if `a` has it.
pub open spec fn flows(a: SS, b: SS) -> bool {
    &&& b.env == a.env
    &&& b.lin == a.lin
    &&& b.k ==> a.k
}

/// The checker state before instruction `pc` of a block with no `goto`
/// (straight-line code). It is the one annotation of such a block (`line.rs`).
pub open spec fn ss_line(prog: Prog, b: BlockId, pc: nat) -> SS
    decreases pc,
{
    if pc == 0 {
        entry(prog.blocks[b].sig)
    } else {
        post(
            prog,
            prog.blocks[b].sig,
            ss_line(prog, b, (pc - 1) as nat),
            prog.blocks[b].code[pc - 1],
        )
    }
}

/// The signature of each clause of `handle eff { clauses }` at a site with
/// capability effects `env`. `rups` is free here: `rups_quiet` checks it.
pub open spec fn clause_sig_ok(prog: Prog, env: Seq<EffId>, eff: EffId, clauses: Seq<BlockId>) -> bool {
    forall|o: int|
        0 <= o < clauses.len() ==> prog.blocks.contains_key(#[trigger] clauses[o]) && {
            let sig = prog.blocks[clauses[o]].sig;
            &&& sig.caps == env
            &&& sig.rets == Seq::<nat>::empty()
            &&& sig.kmode == Some(prog.effs[eff][o])
            &&& sig.lins == Seq::<bool>::empty()
            &&& sig.stops == Seq::<bool>::empty()
            &&& !sig.near
        }
}

/// Pc `pc` of `code` can only return: it is a `return`, or a `goto` whose
/// targets are all `return`.
pub open spec fn quiet_at(code: Seq<Instr>, pc: int) -> bool {
    &&& 0 <= pc < code.len()
    &&& code[pc] is Return || (code[pc] is Goto && forall|i: int|
        0 <= i < code[pc]->Goto_targets.len() ==> #[trigger] code[pc]->Goto_targets[i] < code.len()
            && code[code[pc]->Goto_targets[i] as int] is Return)
}

/// The handled body `body` is quiet after each perform: each instruction
/// is a `perform`, a `goto` or a `return`, and the pc after a `perform`
/// can only return. So the continuation of a perform of the body can only
/// return.
pub open spec fn quiet_body(prog: Prog, body: BlockId) -> bool {
    let code = prog.blocks[body].code;
    forall|pc: int|
        0 <= pc < code.len() ==> (#[trigger] code[pc] is Perform && quiet_at(code, pc + 1)) || code[pc] is Goto
            || code[pc] is Return
}

/// A clause with `rups` (`Some`) needs a handled body that is quiet after
/// each perform.
pub open spec fn rups_quiet(prog: Prog, clauses: Seq<BlockId>, body: BlockId) -> bool {
    forall|o: int| 0 <= o < clauses.len() && (#[trigger] prog.blocks[clauses[o]]).sig.rups is Some ==> quiet_body(prog, body)
}

/// The effects that a `resume` of a block with signature `sig` passes up,
/// with the effects `env` in scope: all of them, or `env[r[j]]` for `rups`
/// `Some(r)`.
pub open spec fn resume_ups(sig: Sig, env: Seq<EffId>) -> Seq<EffId> {
    match sig.rups {
        None => env,
        Some(r) => Seq::new(r.len(), |j: int| env[r[j] as int]),
    }
}

/// Each index of `rups` is in `env`.
pub open spec fn rups_in(sig: Sig, env: Seq<EffId>) -> bool {
    match sig.rups {
        None => true,
        Some(r) => forall|j: int| 0 <= j < r.len() ==> #[trigger] r[j] < env.len(),
    }
}

/// The rules for one instruction in a block with signature `sig`.
pub open spec fn instr_ok(prog: Prog, sig: Sig, ss: SS, i: Instr) -> bool {
    match i {
        // (c) no overwrite of a live linear value
        Instr::Acquire { slot, .. } => !ss.lin.contains_key(slot),
        // (c) consume only a live linear value
        Instr::Consume { slot } => ss.lin.contains_key(slot),
        // (a) the callee's row is in scope; (c) each moved value is live, with
        // the type of the parameter; (c) and multi rule at the call
        Instr::Call { block, caps, moves } => {
            &&& prog.blocks.contains_key(block)
            &&& prog.blocks[block].sig.kmode is None
            &&& !prog.blocks[block].sig.near
            &&& stops_ok(prog.blocks[block].sig)
            &&& caps.len() == prog.blocks[block].sig.caps.len()
            &&& forall|j: int|
                0 <= j < caps.len() ==> #[trigger] caps[j] < ss.env.len() && ss.env[caps[j] as int]
                    == prog.blocks[block].sig.caps[j]
            &&& moves.len() == prog.blocks[block].sig.lins.len()
            &&& moves.no_duplicates()
            &&& forall|j: int|
                0 <= j < moves.len() ==> ss.lin.contains_key(#[trigger] moves[j]) && ss.lin[moves[j]]
                    == prog.blocks[block].sig.lins[j]
            &&& forall|j: int|
                0 <= j < caps.len() && #[trigger] is_stop(prog.blocks[block].sig, j) ==> is_stop(sig, caps[j] as int)
            &&& susp_ok(prog, sig, post(prog, sig, ss, i), prog.blocks[block].sig.caps, stops_only(sig, caps))
        },
        // (a) the handle adds a capability for `eff`; (d) the body cannot return
        // it; (c) each moved value is live, with the type of the parameter of
        // the body; (c) and multi rule at the handle for the values that stay;
        // a stop capability of the body is a stop capability of the site, or
        // the new one, and then the clauses are inert
        Instr::Handle { eff, clauses, body, moves } => {
            &&& prog.effs.contains_key(eff)
            &&& clauses.len() == prog.effs[eff].len()
            &&& clause_sig_ok(prog, ss.env, eff, clauses)
            &&& prog.blocks.contains_key(body)
            &&& rups_quiet(prog, clauses, body)
            &&& stops_ok(prog.blocks[body].sig)
            &&& forall|j: int| 0 <= j < ss.env.len() && #[trigger] is_stop(prog.blocks[body].sig, j) ==> is_stop(sig, j)
            &&& is_stop(prog.blocks[body].sig, ss.env.len() as int) ==> forall|o: int|
                0 <= o < clauses.len() ==> #[trigger] inert(prog, clauses[o])
            &&& prog.blocks[body].sig.caps == ss.env.push(eff)
            &&& prog.blocks[body].sig.kmode is None
            &&& prog.blocks[body].sig.near ==> near_clauses(prog, clauses)
            &&& moves.len() == prog.blocks[body].sig.lins.len()
            &&& moves.no_duplicates()
            &&& forall|j: int|
                0 <= j < moves.len() ==> ss.lin.contains_key(#[trigger] moves[j]) && ss.lin[moves[j]]
                    == prog.blocks[body].sig.lins[j]
            &&& forall|j: int|
                0 <= j < prog.blocks[body].sig.rets.len() ==> #[trigger] prog.blocks[body].sig.rets[j]
                    < ss.env.len()
            &&& susp_ok(prog, sig, post(prog, sig, ss, i), ss.env, false)
        },
        // (a) a capability for the effect is in scope; (c) and multi rule at
        // the perform (a kept value needs no `on abort` at a perform through
        // a stop capability, and no value needs it at a perform through the
        // own near capability: such a perform does not abort)
        Instr::Perform { cap, op } => {
            &&& cap < ss.env.len()
            &&& prog.effs.contains_key(ss.env[cap as int])
            &&& op < prog.effs[ss.env[cap as int]].len()
            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Once && !near_cap(sig, cap as int) ==> abort_rule(sig, ss, is_stop(sig, cap as int))
            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Fail ==> abort_rule(sig, ss, is_stop(sig, cap as int))
            &&& prog.effs[ss.env[cap as int]][op as int] == Mode::Multi ==> all_many(sig, ss)
        },
        // (b) the continuation is still usable; W0504: a clause of a `fail`
        // operation has no continuation; (c) and multi rule for what the
        // resume passes up (`rups`)
        Instr::Resume => {
            &&& ss.k
            &&& sig.kmode is Some
            &&& sig.kmode != Some(Mode::Fail)
            &&& rups_in(sig, ss.env)
            &&& susp_ok(prog, sig, post(prog, sig, ss, i), resume_ups(sig, ss.env), false)
        },
        // (b) a capture moves a usable continuation into a value: it is not
        // a suspension point (the value runs later, as a call of the value)
        Instr::Capture => {
            &&& ss.k
            &&& sig.kmode is Some
            &&& sig.kmode != Some(Mode::Fail)
        },
        // (c) every linear value is consumed on the normal path
        Instr::Return => forall|sl: Slot| !#[trigger] ss.lin.contains_key(sl),
        // a jump has a target
        Instr::Goto { targets } => targets.len() > 0,
    }
}

/// The annotation `a` of block `b`: it starts at `entry`, each instruction
/// keeps the rules, an instruction other than `goto` gives the state of the
/// next pc (`post`), and a `goto` flows into each target, which is in the block.
pub open spec fn ann_ok(prog: Prog, b: BlockId, a: Seq<SS>) -> bool {
    let blk = prog.blocks[b];
    &&& a.len() == blk.code.len()
    &&& a.len() > 0 ==> a[0] == entry(blk.sig)
    &&& forall|pc: int| 0 <= pc < a.len() ==> #[trigger] instr_ok(prog, blk.sig, a[pc], blk.code[pc])
    &&& forall|pc: int|
        0 <= pc < a.len() - 1 && !(blk.code[pc] is Goto) ==> #[trigger] a[pc + 1] == post(
            prog,
            blk.sig,
            a[pc],
            blk.code[pc],
        )
    &&& forall|pc: int, i: int|
        0 <= pc < a.len() && blk.code[pc] is Goto && 0 <= i < blk.code[pc]->Goto_targets.len()
            ==> #[trigger] blk.code[pc]->Goto_targets[i] < a.len() && flows(
            a[pc],
            a[blk.code[pc]->Goto_targets[i] as int],
        )
}

/// An annotation of each block of the program.
pub open spec fn anns_ok(prog: Prog, anns: Map<BlockId, Seq<SS>>) -> bool {
    forall|b: BlockId| #[trigger] prog.blocks.contains_key(b) ==> anns.contains_key(b) && ann_ok(prog, b, anns[b])
}

/// The annotation that the checker uses: one that keeps the rules, if one exists.
pub open spec fn the_anns(prog: Prog) -> Map<BlockId, Seq<SS>> {
    choose|anns: Map<BlockId, Seq<SS>>| anns_ok(prog, anns)
}

/// The checker state before instruction `pc` of block `b`.
pub open spec fn ss_at(prog: Prog, b: BlockId, pc: nat) -> SS {
    the_anns(prog)[b][pc as int]
}

/// The rules for one block, with the annotation `the_anns`.
pub open spec fn block_ok(prog: Prog, b: BlockId) -> bool {
    let blk = prog.blocks[b];
    &&& blk.code.len() > 0
    &&& blk.code.last() is Return
    &&& forall|j: int| 0 <= j < blk.sig.rets.len() ==> #[trigger] blk.sig.rets[j] < blk.sig.caps.len()
    &&& the_anns(prog).contains_key(b)
    &&& ann_ok(prog, b, the_anns(prog)[b])
}

/// The checker accepts the program: each block keeps the rules with the
/// annotation `the_anns` (so an annotation exists).
pub open spec fn check(prog: Prog) -> bool {
    &&& prog.blocks.contains_key(prog.main)
    &&& prog.blocks[prog.main].sig == (Sig {
        caps: Seq::empty(),
        rets: Seq::empty(),
        kmode: None,
        lins: Seq::empty(),
        rups: None,
        kept: Seq::empty(),
        stops: Seq::empty(),
        near: false,
    })
    &&& forall|b: BlockId| prog.blocks.contains_key(b) ==> #[trigger] block_ok(prog, b)
}

} // verus!
